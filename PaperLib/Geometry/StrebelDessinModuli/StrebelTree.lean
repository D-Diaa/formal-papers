module

public import PaperLib.Geometry.StrebelDessinModuli.StrebelWalk
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Analysis.Normed.Order.Lattice

/-!
# Quotient-Free Metric Universal Cover Tree and Translation Length

Constructs the quotient-free metric universal cover tree `TreePt G v₀` of a metric graph `G`,
proves it forms a `MetricSpace`, defines the isometric deck action `deckAct`, and establishes
the translation-length lower bound `G.walkLen W ≤ dist x (x.deckAct W _ _)` for any nonempty
cyclically reduced closed loop `W` at `v₀`.

## Main declarations

* `TauCeti.RiemannSurface.TreePt`, `TauCeti.RiemannSurface.TreePt.instMetricSpace`.
* `TauCeti.RiemannSurface.TreePt.isOpen_openEdge`.
* `TauCeti.RiemannSurface.TreePt.deckAct`, `TauCeti.RiemannSurface.TreePt.isometry_deckAct`,
  `TauCeti.RiemannSurface.TreePt.walkLen_le_dist_deck`.
-/

noncomputable section

open Metric

namespace TauCeti.RiemannSurface

/-! ### 3. Quotient-Free Metric Universal Cover Tree `TreePt` -/

/-- Points of the universal cover metric tree of `G` rooted at `v₀`, represented canonically
without quotients: every interior edge point uses the unique shorter endpoint `w` and outward
dart `d` with `w.darts ++ [d]` reduced. -/
public inductive TreePt (G : MetricGraph) (v₀ : G.V) where
  /-- A vertex of the universal cover tree. -/
  | vtx (w : ReducedWalk G v₀)
  /-- An interior point on the oriented edge from `w` to `w.snoc d` at distance `t` from `w`. -/
  | edge (w : ReducedWalk G v₀) (d : G.D)
      (hsrc : G.src d = w.tgt) (hred : G.IsReduced (w.darts ++ [d]))
      (t : ℝ) (ht0 : 0 < t) (ht1 : t < G.len d)

namespace TreePt

variable {G : MetricGraph} {v₀ : G.V}

/-- First endpoint vertex of a tree point (`w` for both `vtx w` and `edge w d t`). -/
public def endA : TreePt G v₀ → ReducedWalk G v₀
  | vtx w => w
  | edge w _ _ _ _ _ _ => w

/-- Second endpoint vertex of a tree point (`w` for `vtx w`, `w.snoc d` for `edge w d t`). -/
public def endB : TreePt G v₀ → ReducedWalk G v₀
  | vtx w => w
  | edge w d hsrc hred _ _ _ => w.snoc d hsrc hred

/-- Distance from a tree point to its first endpoint `endA`. -/
public def dA : TreePt G v₀ → ℝ
  | vtx _ => 0
  | edge _ _ _ _ t _ _ => t

/-- Distance from a tree point to its second endpoint `endB`. -/
public def dB : TreePt G v₀ → ℝ
  | vtx _ => 0
  | edge _ d _ _ t _ _ => G.len d - t

/-- `dA` is nonnegative. -/
public theorem dA_nonneg : ∀ x : TreePt G v₀, 0 ≤ x.dA
  | vtx _ => le_rfl
  | edge _ _ _ _ _ ht0 _ => ht0.le

/-- `dB` is nonnegative. -/
public theorem dB_nonneg : ∀ x : TreePt G v₀, 0 ≤ x.dB
  | vtx _ => le_rfl
  | edge _ _ _ _ _ _ ht1 => by simp only [dB]; linarith

/-- Sum of endpoint distances equals the distance between the two endpoints. -/
public theorem dA_add_dB : ∀ x : TreePt G v₀, x.dA + x.dB = ReducedWalk.vdist x.endA x.endB
  | vtx w => by simp [dA, dB, endA, endB]
  | edge w d hsrc hred t _ _ => by
    simp only [dA, dB, endA, endB, ReducedWalk.vdist_snoc]
    ring

/-- Distance from a tree point `x` to a vertex `u`. -/
public def distPtVtx (x : TreePt G v₀) (u : ReducedWalk G v₀) : ℝ :=
  min (x.dA + ReducedWalk.vdist x.endA u) (x.dB + ReducedWalk.vdist x.endB u)

/-- `distPtVtx` is nonnegative. -/
public theorem distPtVtx_nonneg (x : TreePt G v₀) (u : ReducedWalk G v₀) :
    0 ≤ x.distPtVtx u :=
  le_min (add_nonneg x.dA_nonneg (ReducedWalk.vdist_nonneg _ _))
    (add_nonneg x.dB_nonneg (ReducedWalk.vdist_nonneg _ _))

/-- Key tree triangle inequality: any tree point `y` lies on or off the geodesic between any two
vertices `u₁, u₂`, so `vdist u₁ u₂ ≤ distPtVtx y u₁ + distPtVtx y u₂`. -/
public theorem vdist_le_distPtVtx_add (y : TreePt G v₀) (u₁ u₂ : ReducedWalk G v₀) :
    ReducedWalk.vdist u₁ u₂ ≤ y.distPtVtx u₁ + y.distPtVtx u₂ := by
  cases y with
  | vtx w =>
    simp only [distPtVtx, dA, dB, endA, endB, zero_add, min_self]
    rw [ReducedWalk.vdist_symm w u₁]
    exact ReducedWalk.vdist_triangle u₁ w u₂
  | edge w d hsrc hred t ht0 ht1 =>
    simp only [distPtVtx, dA, dB, endA, endB]
    have h1 := ReducedWalk.vdist_triangle u₁ w u₂
    have h2 := ReducedWalk.vdist_triangle u₁ (w.snoc d hsrc hred) u₂
    have h3 : ReducedWalk.vdist u₁ u₂ ≤
        ReducedWalk.vdist u₁ w + G.len d + ReducedWalk.vdist (w.snoc d hsrc hred) u₂ := by
      have ha := ReducedWalk.vdist_triangle u₁ w (w.snoc d hsrc hred)
      have hb := ReducedWalk.vdist_triangle u₁ (w.snoc d hsrc hred) u₂
      rw [ReducedWalk.vdist_snoc] at ha
      linarith
    have h4 : ReducedWalk.vdist u₁ u₂ ≤
        ReducedWalk.vdist u₁ (w.snoc d hsrc hred) + G.len d + ReducedWalk.vdist w u₂ := by
      have ha := ReducedWalk.vdist_triangle u₁ (w.snoc d hsrc hred) w
      have hb := ReducedWalk.vdist_triangle u₁ w u₂
      rw [ReducedWalk.vdist_symm (w.snoc d hsrc hred) w, ReducedWalk.vdist_snoc] at ha
      linarith
    rw [ReducedWalk.vdist_symm u₁ w] at h1 h3
    rw [ReducedWalk.vdist_symm u₁ (w.snoc d hsrc hred)] at h2 h4
    rcases le_total (t + ReducedWalk.vdist w u₁)
        (G.len d - t + ReducedWalk.vdist (w.snoc d hsrc hred) u₁) with ha | ha <;>
      rcases le_total (t + ReducedWalk.vdist w u₂)
        (G.len d - t + ReducedWalk.vdist (w.snoc d hsrc hred) u₂) with hb | hb <;>
      simp only [min_eq_left, min_eq_right, ha, hb] <;>
      linarith

/-- On a single edge `(w, d)`, `distPtVtx` changes by at most `|t₁ - t₂|` when `t` moves. -/
public theorem distPtVtx_sameEdge_lip (w : ReducedWalk G v₀) (d : G.D)
    (hsrc : G.src d = w.tgt) (hred : G.IsReduced (w.darts ++ [d]))
    {t₁ t₂ : ℝ} (ht₁0 : 0 < t₁) (ht₁1 : t₁ < G.len d)
    (ht₂0 : 0 < t₂) (ht₂1 : t₂ < G.len d) (u : ReducedWalk G v₀) :
    (edge w d hsrc hred t₁ ht₁0 ht₁1).distPtVtx u ≤
      |t₁ - t₂| + (edge w d hsrc hred t₂ ht₂0 ht₂1).distPtVtx u := by
  simp only [distPtVtx, dA, dB, endA, endB]
  rcases ReducedWalk.vdist_edge_dichotomy w d hsrc hred u with h | h
  · have hmin1 : min (t₁ + ReducedWalk.vdist w u)
        (G.len d - t₁ + ReducedWalk.vdist (w.snoc d hsrc hred) u) =
        G.len d - t₁ + ReducedWalk.vdist (w.snoc d hsrc hred) u :=
      min_eq_right (by linarith)
    have hmin2 : min (t₂ + ReducedWalk.vdist w u)
        (G.len d - t₂ + ReducedWalk.vdist (w.snoc d hsrc hred) u) =
        G.len d - t₂ + ReducedWalk.vdist (w.snoc d hsrc hred) u :=
      min_eq_right (by linarith)
    rw [hmin1, hmin2]
    linarith [neg_le_abs (t₁ - t₂)]
  · have hmin1 : min (t₁ + ReducedWalk.vdist w u)
        (G.len d - t₁ + ReducedWalk.vdist (w.snoc d hsrc hred) u) =
        t₁ + ReducedWalk.vdist w u :=
      min_eq_left (by linarith)
    have hmin2 : min (t₂ + ReducedWalk.vdist w u)
        (G.len d - t₂ + ReducedWalk.vdist (w.snoc d hsrc hred) u) =
        t₂ + ReducedWalk.vdist w u :=
      min_eq_left (by linarith)
    rw [hmin1, hmin2]
    linarith [le_abs_self (t₁ - t₂)]

/-- Four-way endpoint distance formula between two tree points. -/
public def fourMin (x y : TreePt G v₀) : ℝ :=
  min (x.dA + y.distPtVtx x.endA) (x.dB + y.distPtVtx x.endB)

/-- Symmetry of `fourMin`. -/
public theorem fourMin_comm (x y : TreePt G v₀) : x.fourMin y = y.fourMin x := by
  unfold fourMin distPtVtx
  simp only [add_min, ReducedWalk.vdist_symm y.endA x.endA,
    ReducedWalk.vdist_symm y.endA x.endB, ReducedWalk.vdist_symm y.endB x.endA,
    ReducedWalk.vdist_symm y.endB x.endB]
  have h1 : x.dA + (y.dA + ReducedWalk.vdist x.endA y.endA) =
      y.dA + (x.dA + ReducedWalk.vdist x.endA y.endA) := by ring
  have h2 : x.dA + (y.dB + ReducedWalk.vdist x.endA y.endB) =
      y.dB + (x.dA + ReducedWalk.vdist x.endA y.endB) := by ring
  have h3 : x.dB + (y.dA + ReducedWalk.vdist x.endB y.endA) =
      y.dA + (x.dB + ReducedWalk.vdist x.endB y.endA) := by ring
  have h4 : x.dB + (y.dB + ReducedWalk.vdist x.endB y.endB) =
      y.dB + (x.dB + ReducedWalk.vdist x.endB y.endB) := by ring
  rw [h1, h2, h3, h4]
  simp only [min_assoc, min_left_comm]

/-- Triangle inequality for `fourMin` through any intermediate point `y`. -/
public theorem fourMin_triangle (x y z : TreePt G v₀) :
    x.fourMin z ≤ x.fourMin y + y.fourMin z := by
  rw [fourMin_comm y z]
  unfold fourMin
  have hAA : x.dA + z.distPtVtx x.endA ≤
      (x.dA + y.distPtVtx x.endA) + (z.dA + y.distPtVtx z.endA) := by
    have h := y.vdist_le_distPtVtx_add x.endA z.endA
    have hm : z.distPtVtx x.endA ≤ z.dA + ReducedWalk.vdist z.endA x.endA := min_le_left _ _
    rw [ReducedWalk.vdist_symm z.endA x.endA] at hm
    linarith
  have hAB : x.dA + z.distPtVtx x.endA ≤
      (x.dA + y.distPtVtx x.endA) + (z.dB + y.distPtVtx z.endB) := by
    have h := y.vdist_le_distPtVtx_add x.endA z.endB
    have hm : z.distPtVtx x.endA ≤ z.dB + ReducedWalk.vdist z.endB x.endA := min_le_right _ _
    rw [ReducedWalk.vdist_symm z.endB x.endA] at hm
    linarith
  have hBA : x.dB + z.distPtVtx x.endB ≤
      (x.dB + y.distPtVtx x.endB) + (z.dA + y.distPtVtx z.endA) := by
    have h := y.vdist_le_distPtVtx_add x.endB z.endA
    have hm : z.distPtVtx x.endB ≤ z.dA + ReducedWalk.vdist z.endA x.endB := min_le_left _ _
    rw [ReducedWalk.vdist_symm z.endA x.endB] at hm
    linarith
  have hBB : x.dB + z.distPtVtx x.endB ≤
      (x.dB + y.distPtVtx x.endB) + (z.dB + y.distPtVtx z.endB) := by
    have h := y.vdist_le_distPtVtx_add x.endB z.endB
    have hm : z.distPtVtx x.endB ≤ z.dB + ReducedWalk.vdist z.endB x.endB := min_le_right _ _
    rw [ReducedWalk.vdist_symm z.endB x.endB] at hm
    linarith
  rcases le_total (x.dA + y.distPtVtx x.endA) (x.dB + y.distPtVtx x.endB) with hx | hx <;>
    rcases le_total (z.dA + y.distPtVtx z.endA) (z.dB + y.distPtVtx z.endB) with hz | hz <;>
    simp only [min_eq_left, min_eq_right, hx, hz]
  · exact (min_le_left _ _).trans hAA
  · exact (min_le_left _ _).trans hAB
  · exact (min_le_right _ _).trans hBA
  · exact (min_le_right _ _).trans hBB

/-- Exact metric distance on `TreePt G v₀`. -/
public def treeDist : TreePt G v₀ → TreePt G v₀ → ℝ
  | edge w₁ d₁ hsrc₁ hred₁ t₁ ht₁0 ht₁1,
      edge w₂ d₂ hsrc₂ hred₂ t₂ ht₂0 ht₂1 =>
    if w₁.darts = w₂.darts ∧ d₁ = d₂ then |t₁ - t₂|
    else (edge w₁ d₁ hsrc₁ hred₁ t₁ ht₁0 ht₁1).fourMin
      (edge w₂ d₂ hsrc₂ hred₂ t₂ ht₂0 ht₂1)
  | x, y => x.fourMin y

/-- Self-distance vanishes. -/
public theorem treeDist_self : ∀ x : TreePt G v₀, x.treeDist x = 0
  | vtx w => by simp [treeDist, fourMin, distPtVtx, dA, dB, endA, endB]
  | edge w d hsrc hred t ht0 ht1 => by simp [treeDist]

/-- Symmetry of `treeDist`. -/
public theorem treeDist_comm (x y : TreePt G v₀) : x.treeDist y = y.treeDist x := by
  cases x with
  | vtx w₁ =>
    cases y with
    | vtx w₂ => exact fourMin_comm _ _
    | edge w₂ d₂ hsrc₂ hred₂ t₂ ht₂0 ht₂1 => exact fourMin_comm _ _
  | edge w₁ d₁ hsrc₁ hred₁ t₁ ht₁0 ht₁1 =>
    cases y with
    | vtx w₂ => exact fourMin_comm _ _
    | edge w₂ d₂ hsrc₂ hred₂ t₂ ht₂0 ht₂1 =>
      simp only [treeDist]
      split_ifs with h1 h2 h2
      · exact abs_sub_comm t₁ t₂
      · exact absurd ⟨h1.1.symm, h1.2.symm⟩ h2
      · exact absurd ⟨h2.1.symm, h2.2.symm⟩ h1
      · exact fourMin_comm _ _

/-- Two tree points at zero `treeDist` are equal. -/
public theorem eq_of_treeDist_eq_zero {x y : TreePt G v₀} (h : x.treeDist y = 0) : x = y := by
  cases x with
  | vtx w₁ =>
    cases y with
    | vtx w₂ =>
      simp only [treeDist, fourMin, distPtVtx, dA, dB, endA, endB, zero_add, min_self] at h
      exact congrArg vtx ((ReducedWalk.vdist_eq_zero_iff w₂ w₁).mp h).symm
    | edge w₂ d₂ hsrc₂ hred₂ t₂ ht₂0 ht₂1 =>
      simp only [treeDist, fourMin, distPtVtx, dA, dB, endA, endB, zero_add, min_self] at h
      have hpos : 0 < min (t₂ + ReducedWalk.vdist w₂ w₁)
          (G.len d₂ - t₂ + ReducedWalk.vdist (w₂.snoc d₂ hsrc₂ hred₂) w₁) :=
        lt_min (by linarith [ReducedWalk.vdist_nonneg w₂ w₁])
          (by linarith [ReducedWalk.vdist_nonneg (w₂.snoc d₂ hsrc₂ hred₂) w₁])
      linarith
  | edge w₁ d₁ hsrc₁ hred₁ t₁ ht₁0 ht₁1 =>
    cases y with
    | vtx w₂ =>
      rw [treeDist_comm] at h
      simp only [treeDist, fourMin, distPtVtx, dA, dB, endA, endB, zero_add, min_self] at h
      have hpos : 0 < min (t₁ + ReducedWalk.vdist w₁ w₂)
          (G.len d₁ - t₁ + ReducedWalk.vdist (w₁.snoc d₁ hsrc₁ hred₁) w₂) :=
        lt_min (by linarith [ReducedWalk.vdist_nonneg w₁ w₂])
          (by linarith [ReducedWalk.vdist_nonneg (w₁.snoc d₁ hsrc₁ hred₁) w₂])
      linarith
    | edge w₂ d₂ hsrc₂ hred₂ t₂ ht₂0 ht₂1 =>
      simp only [treeDist] at h
      split_ifs at h with hsame
      · have hw : w₁ = w₂ := ReducedWalk.ext hsame.1
        have hd : d₁ = d₂ := hsame.2
        have ht : t₁ = t₂ := sub_eq_zero.mp (abs_eq_zero.mp h)
        subst hw; subst hd; subst ht; rfl
      · unfold fourMin distPtVtx at h
        simp only [dA, dB, endA, endB] at h
        have hnn1 := ReducedWalk.vdist_nonneg w₂ w₁
        have hnn2 := ReducedWalk.vdist_nonneg (w₂.snoc d₂ hsrc₂ hred₂) w₁
        have hnn3 := ReducedWalk.vdist_nonneg w₂ (w₁.snoc d₁ hsrc₁ hred₁)
        have hnn4 := ReducedWalk.vdist_nonneg (w₂.snoc d₂ hsrc₂ hred₂)
          (w₁.snoc d₁ hsrc₁ hred₁)
        have hpos : 0 < min (t₁ + min (t₂ + ReducedWalk.vdist w₂ w₁)
              (G.len d₂ - t₂ + ReducedWalk.vdist (w₂.snoc d₂ hsrc₂ hred₂) w₁))
            (G.len d₁ - t₁ + min (t₂ +
                ReducedWalk.vdist w₂ (w₁.snoc d₁ hsrc₁ hred₁))
              (G.len d₂ - t₂ + ReducedWalk.vdist
                (w₂.snoc d₂ hsrc₂ hred₂) (w₁.snoc d₁ hsrc₁ hred₁))) := by
          refine lt_min ?_ ?_
          · have : 0 ≤ min (t₂ + ReducedWalk.vdist w₂ w₁)
                (G.len d₂ - t₂ + ReducedWalk.vdist (w₂.snoc d₂ hsrc₂ hred₂) w₁) :=
              le_min (by linarith) (by linarith)
            linarith
          · have : 0 ≤ min (t₂ + ReducedWalk.vdist w₂ (w₁.snoc d₁ hsrc₁ hred₁))
                (G.len d₂ - t₂ + ReducedWalk.vdist
                  (w₂.snoc d₂ hsrc₂ hred₂) (w₁.snoc d₁ hsrc₁ hred₁)) :=
              le_min (by linarith) (by linarith)
            linarith
        linarith

private theorem abs_sub_le_fourMin_add (w : ReducedWalk G v₀) (d : G.D)
    (hsrc : G.src d = w.tgt) (hred : G.IsReduced (w.darts ++ [d]))
    {t₁ t₃ : ℝ} (ht₁0 : 0 < t₁) (ht₁1 : t₁ < G.len d)
    (ht₃0 : 0 < t₃) (ht₃1 : t₃ < G.len d) (y : TreePt G v₀) :
    |t₁ - t₃| ≤
      (edge w d hsrc hred t₁ ht₁0 ht₁1).fourMin y +
        y.fourMin (edge w d hsrc hred t₃ ht₃0 ht₃1) := by
  rw [fourMin_comm y]
  unfold fourMin
  simp only [dA, dB, endA, endB]
  have h0w := y.distPtVtx_nonneg w
  have h0s := y.distPtVtx_nonneg (w.snoc d hsrc hred)
  have hv := y.vdist_le_distPtVtx_add w (w.snoc d hsrc hred)
  rw [ReducedWalk.vdist_snoc] at hv
  rcases le_total (t₁ + y.distPtVtx w) (G.len d - t₁ + y.distPtVtx (w.snoc d hsrc hred)) with
      h1 | h1 <;>
    rcases le_total (t₃ + y.distPtVtx w) (G.len d - t₃ + y.distPtVtx (w.snoc d hsrc hred)) with
      h3 | h3 <;>
    simp only [min_eq_left, min_eq_right, h1, h3] <;>
    rw [abs_le] <;>
    constructor <;>
    linarith

private theorem fourMin_sameEdge_lip (w : ReducedWalk G v₀) (d : G.D)
    (hsrc : G.src d = w.tgt) (hred : G.IsReduced (w.darts ++ [d]))
    {t₁ t₂ : ℝ} (ht₁0 : 0 < t₁) (ht₁1 : t₁ < G.len d)
    (ht₂0 : 0 < t₂) (ht₂1 : t₂ < G.len d) (z : TreePt G v₀) :
    (edge w d hsrc hred t₁ ht₁0 ht₁1).fourMin z ≤
      |t₁ - t₂| + (edge w d hsrc hred t₂ ht₂0 ht₂1).fourMin z := by
  rw [fourMin_comm _ z, fourMin_comm _ z]
  unfold fourMin
  have hA := distPtVtx_sameEdge_lip w d hsrc hred ht₁0 ht₁1 ht₂0 ht₂1 z.endA
  have hB := distPtVtx_sameEdge_lip w d hsrc hred ht₁0 ht₁1 ht₂0 ht₂1 z.endB
  rcases le_total (z.dA + (edge w d hsrc hred t₂ ht₂0 ht₂1).distPtVtx z.endA)
      (z.dB + (edge w d hsrc hred t₂ ht₂0 ht₂1).distPtVtx z.endB) with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by linarith)

/-- Exact triangle inequality for `treeDist`. -/
public theorem treeDist_triangle (x y z : TreePt G v₀) :
    x.treeDist z ≤ x.treeDist y + y.treeDist z := by
  cases x with
  | vtx w₁ =>
    cases y with
    | vtx w₂ => exact fourMin_triangle _ _ _
    | edge w₂ d₂ hsrc₂ hred₂ t₂ ht₂0 ht₂1 =>
      cases z with
      | vtx w₃ => exact fourMin_triangle _ _ _
      | edge w₃ d₃ hsrc₃ hred₃ t₃ ht₃0 ht₃1 =>
        simp only [treeDist]
        split_ifs with h23
        · have hw := ReducedWalk.ext h23.1; have hd := h23.2; subst hw; subst hd
          rw [fourMin_comm (vtx w₁), fourMin_comm (vtx w₁), add_comm]
          exact (fourMin_sameEdge_lip w₂ d₂ hsrc₂ hred₂ ht₃0 ht₃1 ht₂0 ht₂1
            (vtx w₁)).trans_eq (by rw [abs_sub_comm])
        · exact fourMin_triangle _ _ _
  | edge w₁ d₁ hsrc₁ hred₁ t₁ ht₁0 ht₁1 =>
    cases y with
    | vtx w₂ =>
      cases z with
      | vtx w₃ => exact fourMin_triangle _ _ _
      | edge w₃ d₃ hsrc₃ hred₃ t₃ ht₃0 ht₃1 =>
        simp only [treeDist]
        split_ifs with h13
        · have hw := ReducedWalk.ext h13.1; have hd := h13.2; subst hw; subst hd
          exact abs_sub_le_fourMin_add w₁ d₁ hsrc₁ hred₁ ht₁0 ht₁1 ht₃0 ht₃1
            (vtx w₂)
        · exact fourMin_triangle _ _ _
    | edge w₂ d₂ hsrc₂ hred₂ t₂ ht₂0 ht₂1 =>
      cases z with
      | vtx w₃ =>
        simp only [treeDist]
        split_ifs with h12
        · have hw := ReducedWalk.ext h12.1; have hd := h12.2; subst hw; subst hd
          exact fourMin_sameEdge_lip w₁ d₁ hsrc₁ hred₁ ht₁0 ht₁1 ht₂0 ht₂1
            (vtx w₃)
        · exact fourMin_triangle _ _ _
      | edge w₃ d₃ hsrc₃ hred₃ t₃ ht₃0 ht₃1 =>
        simp only [treeDist]
        by_cases h13 : w₁.darts = w₃.darts ∧ d₁ = d₃ <;>
          by_cases h12 : w₁.darts = w₂.darts ∧ d₁ = d₂ <;>
          by_cases h23 : w₂.darts = w₃.darts ∧ d₂ = d₃ <;>
          simp only [h13, h12, h23, and_self, ↓reduceIte]
        · exact abs_sub_le t₁ t₂ t₃
        · exact absurd ⟨h12.1.symm.trans h13.1, h12.2.symm.trans h13.2⟩ h23
        · exact absurd ⟨h13.1.trans h23.1.symm, h13.2.trans h23.2.symm⟩ h12
        · have hw := ReducedWalk.ext h13.1; have hd := h13.2; subst hw; subst hd
          simp only [h12, ↓reduceIte]
          exact abs_sub_le_fourMin_add w₁ d₁ hsrc₁ hred₁ ht₁0 ht₁1 ht₃0 ht₃1 _
        · exact absurd ⟨h12.1.trans h23.1, h12.2.trans h23.2⟩ h13
        · have hw := ReducedWalk.ext h12.1; have hd := h12.2; subst hw; subst hd
          exact fourMin_sameEdge_lip w₁ d₁ hsrc₁ hred₁ ht₁0 ht₁1 ht₂0 ht₂1 _
        · have hw := ReducedWalk.ext h23.1; have hd := h23.2; subst hw; subst hd
          rw [fourMin_comm _ (edge w₂ d₂ hsrc₂ hred₂ t₃ ht₃0 ht₃1),
            fourMin_comm _ (edge w₂ d₂ hsrc₂ hred₂ t₂ ht₂0 ht₂1), add_comm]
          exact (fourMin_sameEdge_lip w₂ d₂ hsrc₂ hred₂ ht₃0 ht₃1 ht₂0
            ht₂1 _).trans_eq (by rw [abs_sub_comm])
        · exact fourMin_triangle _ _ _

/-- `TreePt G v₀` is a metric space under `treeDist`. -/
public instance instMetricSpace : MetricSpace (TreePt G v₀) where
  dist := treeDist
  dist_self := treeDist_self
  dist_comm := treeDist_comm
  dist_triangle := treeDist_triangle
  eq_of_dist_eq_zero := eq_of_treeDist_eq_zero

/-- Distance between two vertices in `TreePt G v₀` equals `ReducedWalk.vdist`. -/
@[simp] public theorem dist_vtx_vtx (w₁ w₂ : ReducedWalk G v₀) :
    dist (vtx w₁) (vtx w₂) = ReducedWalk.vdist w₁ w₂ := by
  change (vtx w₁).treeDist (vtx w₂) = ReducedWalk.vdist w₁ w₂
  simp [treeDist, fourMin, distPtVtx, dA, dB, endA, endB, ReducedWalk.vdist_symm]

/-- Distance between two points on the same edge equals `|t₁ - t₂|`. -/
public theorem dist_edge_same (w : ReducedWalk G v₀) (d : G.D)
    (hsrc : G.src d = w.tgt) (hred : G.IsReduced (w.darts ++ [d]))
    {t₁ t₂ : ℝ} (ht₁0 : 0 < t₁) (ht₁1 : t₁ < G.len d)
    (ht₂0 : 0 < t₂) (ht₂1 : t₂ < G.len d) :
    dist (edge w d hsrc hred t₁ ht₁0 ht₁1)
      (edge w d hsrc hred t₂ ht₂0 ht₂1) = |t₁ - t₂| := by
  change (edge w d hsrc hred t₁ ht₁0 ht₁1).treeDist
    (edge w d hsrc hred t₂ ht₂0 ht₂1) = |t₁ - t₂|
  simp [treeDist]

/-- Distance from an interior edge point `edge w d t` to its first endpoint `vtx w` is `t`. -/
public theorem dist_edge_vtx_left (w : ReducedWalk G v₀) (d : G.D)
    (hsrc : G.src d = w.tgt) (hred : G.IsReduced (w.darts ++ [d]))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < G.len d) :
    dist (edge w d hsrc hred t ht0 ht1) (vtx w) = t := by
  change (edge w d hsrc hred t ht0 ht1).treeDist (vtx w) = t
  simp only [treeDist, fourMin, distPtVtx, dA, dB, endA, endB, zero_add, min_self,
    ReducedWalk.vdist_self, add_zero, ReducedWalk.vdist_snoc]
  exact min_eq_left (by linarith)

/-- Distance from an interior edge point `edge w d t` to its second endpoint `vtx (w.snoc d)` is
`G.len d - t`. -/
public theorem dist_edge_vtx_right (w : ReducedWalk G v₀) (d : G.D)
    (hsrc : G.src d = w.tgt) (hred : G.IsReduced (w.darts ++ [d]))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < G.len d) :
    dist (edge w d hsrc hred t ht0 ht1) (vtx (w.snoc d hsrc hred)) = G.len d - t := by
  change (edge w d hsrc hred t ht0 ht1).treeDist (vtx (w.snoc d hsrc hred)) = G.len d - t
  simp only [treeDist, fourMin, distPtVtx, dA, dB, endA, endB, zero_add, min_self,
    ReducedWalk.vdist_self, add_zero, ReducedWalk.vdist_symm (w.snoc d hsrc hred) w,
    ReducedWalk.vdist_snoc]
  exact min_eq_right (by linarith)

/-- Distance from an interior edge point `edge w d t` to any vertex `vtx w₀`. -/
public theorem dist_edge_vtx (w : ReducedWalk G v₀) (d : G.D)
    (hsrc : G.src d = w.tgt) (hred : G.IsReduced (w.darts ++ [d]))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < G.len d) (w₀ : ReducedWalk G v₀) :
    dist (edge w d hsrc hred t ht0 ht1) (vtx w₀) =
      min (t + ReducedWalk.vdist w w₀)
        ((G.len d - t) + ReducedWalk.vdist (w.snoc d hsrc hred) w₀) := by
  change (edge w d hsrc hred t ht0 ht1).treeDist (vtx w₀) = _
  simp only [treeDist, fourMin, distPtVtx, dA, dB, endA, endB, zero_add, min_self,
    ReducedWalk.vdist_symm w₀]

/-- Every open edge set `{edge w d t | 0 < t < len d}` is open in `TreePt G v₀`. -/
public theorem isOpen_openEdge (w : ReducedWalk G v₀) (d : G.D)
    (hsrc : G.src d = w.tgt) (hred : G.IsReduced (w.darts ++ [d])) :
    IsOpen {x : TreePt G v₀ | ∃ t ht0 ht1, x = edge w d hsrc hred t ht0 ht1} := by
  rw [Metric.isOpen_iff]
  rintro x ⟨t, ht0, ht1, rfl⟩
  refine ⟨min t (G.len d - t), lt_min ht0 (by linarith), fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_comm] at hy
  cases y with
  | vtx w₂ =>
    change (edge w d hsrc hred t ht0 ht1).fourMin (vtx w₂) < min t (G.len d - t) at hy
    unfold fourMin distPtVtx at hy
    simp only [dA, dB, endA, endB, zero_add, min_self] at hy
    have h1 : t ≤ t + ReducedWalk.vdist w₂ w := by linarith [ReducedWalk.vdist_nonneg w₂ w]
    have h2 : G.len d - t ≤ G.len d - t + ReducedWalk.vdist w₂ (w.snoc d hsrc hred) := by
      linarith [ReducedWalk.vdist_nonneg w₂ (w.snoc d hsrc hred)]
    have h3 : min t (G.len d - t) ≤ min (t + ReducedWalk.vdist w₂ w)
        (G.len d - t + ReducedWalk.vdist w₂ (w.snoc d hsrc hred)) := min_le_min h1 h2
    linarith
  | edge w₂ d₂ hsrc₂ hred₂ t₂ ht₂0 ht₂1 =>
    change (edge w d hsrc hred t ht0 ht1).treeDist
      (edge w₂ d₂ hsrc₂ hred₂ t₂ ht₂0 ht₂1) < min t (G.len d - t) at hy
    simp only [treeDist] at hy
    split_ifs at hy with hsame
    · have hw := ReducedWalk.ext hsame.1; have hd := hsame.2; subst hw; subst hd
      exact ⟨t₂, ht₂0, ht₂1, rfl⟩
    · unfold fourMin at hy
      simp only [dA, dB, endA, endB] at hy
      have h1 : t ≤ t + (edge w₂ d₂ hsrc₂ hred₂ t₂ ht₂0 ht₂1).distPtVtx w := by
        linarith [(edge w₂ d₂ hsrc₂ hred₂ t₂ ht₂0 ht₂1).distPtVtx_nonneg w]
      have h2 : G.len d - t ≤ G.len d - t +
          (edge w₂ d₂ hsrc₂ hred₂ t₂ ht₂0 ht₂1).distPtVtx (w.snoc d hsrc hred) := by
        linarith [(edge w₂ d₂ hsrc₂ hred₂ t₂ ht₂0 ht₂1).distPtVtx_nonneg
          (w.snoc d hsrc hred)]
      have h3 : min t (G.len d - t) ≤
          min (t + (edge w₂ d₂ hsrc₂ hred₂ t₂ ht₂0 ht₂1).distPtVtx w)
            (G.len d - t +
              (edge w₂ d₂ hsrc₂ hred₂ t₂ ht₂0 ht₂1).distPtVtx (w.snoc d hsrc hred)) :=
        min_le_min h1 h2
      linarith

/-! ### 4. Deck Transformations and Translation Length Lower Bound -/

private theorem edge_mk_eq {w₁ w₂ : ReducedWalk G v₀} {d₁ d₂ : G.D}
    {hs₁ : G.src d₁ = w₁.tgt} {hr₁ : G.IsReduced (w₁.darts ++ [d₁])}
    {t₁ : ℝ} {h10 : 0 < t₁} {h11 : t₁ < G.len d₁}
    {hs₂ : G.src d₂ = w₂.tgt} {hr₂ : G.IsReduced (w₂.darts ++ [d₂])}
    {t₂ : ℝ} {h20 : 0 < t₂} {h21 : t₂ < G.len d₂}
    (hw : w₁ = w₂) (hd : d₁ = d₂) (ht : t₁ = t₂) :
    edge w₁ d₁ hs₁ hr₁ t₁ h10 h11 = edge w₂ d₂ hs₂ hr₂ t₂ h20 h21 := by
  subst hw; subst hd; subst ht; rfl

private theorem deckVtx_snoc_append_rev (g : List G.D) (hg_w : G.IsWalkFrom v₀ g)
    (hg_c : G.walkTgt v₀ g = v₀) (w : ReducedWalk G v₀) (d : G.D)
    (hsrc : G.src d = w.tgt) (hred : G.IsReduced (w.darts ++ [d]))
    (hlast : (w.deckVtx g hg_w hg_c).darts.getLast? = some (G.rev d)) :
    ((w.snoc d hsrc hred).deckVtx g hg_w hg_c).darts ++ [G.rev d] =
      (w.deckVtx g hg_w hg_c).darts := by
  let a := w.deckVtx g hg_w hg_c
  have hlast' : a.darts.getLast? = some (G.rev d) := hlast
  have hne_nil : a.darts ≠ [] := by intro h; rw [h] at hlast'; simp at hlast'
  have hdrop : a.darts.dropLast ++ [G.rev d] = a.darts := by
    have h1 := List.dropLast_append_getLast hne_nil
    have h2 : a.darts.getLast hne_nil = G.rev d :=
      Option.some.inj ((List.getLast?_eq_some_getLast hne_nil).symm.trans hlast')
    rwa [h2] at h1
  have hb_darts : ((w.snoc d hsrc hred).deckVtx g hg_w hg_c).darts = a.darts.dropLast := by
    simp only [ReducedWalk.deckVtx_darts, ReducedWalk.snoc_darts]
    rw [← List.append_assoc, ← G.reduce_append_left,
      ← ReducedWalk.deckVtx_darts g hg_w hg_c w]
    change G.reduce (a.darts ++ [d]) = a.darts.dropLast
    conv_lhs => rw [← hdrop]
    rw [List.append_assoc, ← G.reduce_append_right]
    have hcan : G.reduce ([G.rev d] ++ [d]) = [] := by
      simpa [MetricGraph.revWalk_singleton] using G.reduce_revWalk_cancel_left [d]
    rw [hcan, List.append_nil]
    exact G.reduce_of_isReduced (G.isReduced_append_left (hdrop.symm ▸ a.reduced))
  rw [hb_darts, hdrop]

/-- Action of a closed loop `g` at `v₀` on the universal cover tree `TreePt G v₀`. -/
public def deckAct (g : List G.D) (hg_w : G.IsWalkFrom v₀ g) (hg_c : G.walkTgt v₀ g = v₀) :
    TreePt G v₀ → TreePt G v₀
  | vtx w => vtx (w.deckVtx g hg_w hg_c)
  | edge w d hsrc hred t ht0 ht1 =>
    let a := w.deckVtx g hg_w hg_c
    if ha : a.darts.getLast? ≠ some (G.rev d) then
      edge a d (by rw [ReducedWalk.tgt_deckVtx]; exact hsrc)
        ((G.isReduced_append_singleton_iff a.reduced).mpr ha) t ht0 ht1
    else
      let b := (w.snoc d hsrc hred).deckVtx g hg_w hg_c
      have hb_eq : b.darts ++ [G.rev d] = a.darts :=
        deckVtx_snoc_append_rev g hg_w hg_c w d hsrc hred (not_not.mp ha)
      have hsrc' : G.src (G.rev d) = b.tgt := by
        rw [G.src_rev, ReducedWalk.tgt_deckVtx, ReducedWalk.snoc_tgt]
      edge b (G.rev d) hsrc' (hb_eq.symm ▸ a.reduced) (G.len d - t)
        (by linarith) (by rw [G.len_rev]; linarith)

private theorem deckAct_edge_eq_edge (g : List G.D) (hg_w : G.IsWalkFrom v₀ g)
    (hg_c : G.walkTgt v₀ g = v₀) (w : ReducedWalk G v₀) (d : G.D)
    (hsrc : G.src d = w.tgt) (hred : G.IsReduced (w.darts ++ [d]))
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < G.len d) :
    ∃ (w' : ReducedWalk G v₀) (d' : G.D) (hs' : G.src d' = w'.tgt)
      (hr' : G.IsReduced (w'.darts ++ [d'])) (t' : ℝ) (h0' : 0 < t') (h1' : t' < G.len d'),
      (edge w d hsrc hred t ht0 ht1).deckAct g hg_w hg_c =
        edge w' d' hs' hr' t' h0' h1' := by
  by_cases ha : (w.deckVtx g hg_w hg_c).darts.getLast? ≠ some (G.rev d)
  · refine ⟨w.deckVtx g hg_w hg_c, d, by rw [ReducedWalk.tgt_deckVtx]; exact hsrc,
      (G.isReduced_append_singleton_iff (w.deckVtx g hg_w hg_c).reduced).mpr ha, t, ht0, ht1, ?_⟩
    simp only [deckAct, dite_eq_left ha]
  · have hb_eq := deckVtx_snoc_append_rev g hg_w hg_c w d hsrc hred (not_not.mp ha)
    refine ⟨(w.snoc d hsrc hred).deckVtx g hg_w hg_c, G.rev d,
      by rw [G.src_rev, ReducedWalk.tgt_deckVtx, ReducedWalk.snoc_tgt],
      hb_eq.symm ▸ (w.deckVtx g hg_w hg_c).reduced, G.len d - t,
      by linarith, by rw [G.len_rev]; linarith, ?_⟩
    simp only [deckAct, dite_eq_right ha]

/-- `deckAct` on `vtx (ReducedWalk.nil G v₀)` for a reduced closed loop `W`. -/
public theorem deckAct_vtx_nil (W : List G.D) (hW_w : G.IsWalkFrom v₀ W)
    (hW_c : G.walkTgt v₀ W = v₀) (hW_red : G.IsReduced W) :
    (vtx (ReducedWalk.nil G v₀)).deckAct W hW_w hW_c = vtx ⟨W, hW_w, hW_red⟩ := by
  simp only [deckAct]
  congr 1
  apply ReducedWalk.ext
  simp only [ReducedWalk.deckVtx_darts, ReducedWalk.nil_darts, List.append_nil,
    G.reduce_of_isReduced hW_red]

/-- `deckAct` on a vertex acts by `ReducedWalk.deckVtx`. -/
@[simp] public theorem deckAct_vtx (g : List G.D) (hg_w : G.IsWalkFrom v₀ g)
    (hg_c : G.walkTgt v₀ g = v₀) (w : ReducedWalk G v₀) :
    (vtx w).deckAct g hg_w hg_c = vtx (w.deckVtx g hg_w hg_c) := by rfl

/-- `deckAct` maps an edge point `edge w d t` either to an edge point on `d` at `t` or to an edge
point on `G.rev d` at `G.len d - t`. -/
public theorem deckAct_edge_cases (g : List G.D) (hg_w : G.IsWalkFrom v₀ g)
    (hg_c : G.walkTgt v₀ g = v₀) (w : ReducedWalk G v₀) (d : G.D)
    (hsrc : G.src d = w.tgt) (hred : G.IsReduced (w.darts ++ [d]))
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < G.len d) :
    (∃ (w' : ReducedWalk G v₀) (hs' : G.src d = w'.tgt) (hr' : G.IsReduced (w'.darts ++ [d])),
      (edge w d hsrc hred t ht0 ht1).deckAct g hg_w hg_c = edge w' d hs' hr' t ht0 ht1) ∨
    (∃ (w' : ReducedWalk G v₀) (hs' : G.src (G.rev d) = w'.tgt)
      (hr' : G.IsReduced (w'.darts ++ [G.rev d]))
      (h0' : 0 < G.len d - t) (h1' : G.len d - t < G.len (G.rev d)),
      (edge w d hsrc hred t ht0 ht1).deckAct g hg_w hg_c =
        edge w' (G.rev d) hs' hr' (G.len d - t) h0' h1') := by
  by_cases ha : (w.deckVtx g hg_w hg_c).darts.getLast? ≠ some (G.rev d)
  · left
    refine ⟨w.deckVtx g hg_w hg_c, by rw [ReducedWalk.tgt_deckVtx]; exact hsrc,
      (G.isReduced_append_singleton_iff (w.deckVtx g hg_w hg_c).reduced).mpr ha, ?_⟩
    simp only [deckAct, dite_eq_left ha]
  · right
    have hb_eq := deckVtx_snoc_append_rev g hg_w hg_c w d hsrc hred (not_not.mp ha)
    refine ⟨(w.snoc d hsrc hred).deckVtx g hg_w hg_c,
      by rw [G.src_rev, ReducedWalk.tgt_deckVtx, ReducedWalk.snoc_tgt],
      hb_eq.symm ▸ (w.deckVtx g hg_w hg_c).reduced,
      by linarith, by rw [G.len_rev]; linarith, ?_⟩
    simp only [deckAct, dite_eq_right ha]

/-- Endpoints of `deckAct g x` match the `deckVtx g`-images of endpoints of `x` (up to swap). -/
public theorem endpoints_deckAct (g : List G.D) (hg_w : G.IsWalkFrom v₀ g)
    (hg_c : G.walkTgt v₀ g = v₀) (x : TreePt G v₀) :
    ((x.deckAct g hg_w hg_c).endA = x.endA.deckVtx g hg_w hg_c ∧
      (x.deckAct g hg_w hg_c).dA = x.dA ∧
      (x.deckAct g hg_w hg_c).endB = x.endB.deckVtx g hg_w hg_c ∧
      (x.deckAct g hg_w hg_c).dB = x.dB) ∨
    ((x.deckAct g hg_w hg_c).endA = x.endB.deckVtx g hg_w hg_c ∧
      (x.deckAct g hg_w hg_c).dA = x.dB ∧
      (x.deckAct g hg_w hg_c).endB = x.endA.deckVtx g hg_w hg_c ∧
      (x.deckAct g hg_w hg_c).dB = x.dA) := by
  cases x with
  | vtx w => left; simp [deckAct, endA, endB, dA, dB]
  | edge w d hsrc hred t ht0 ht1 =>
    by_cases ha : (w.deckVtx g hg_w hg_c).darts.getLast? ≠ some (G.rev d)
    · simp only [deckAct, dite_eq_left ha]
      left
      refine ⟨rfl, rfl, ?_, rfl⟩
      apply ReducedWalk.ext
      simp only [endB, ReducedWalk.snoc_darts, ReducedWalk.deckVtx_darts]
      conv_rhs => rw [← List.append_assoc, ← G.reduce_append_left]
      rw [← ReducedWalk.deckVtx_darts g hg_w hg_c w]
      exact (G.reduce_of_isReduced
        ((G.isReduced_append_singleton_iff (w.deckVtx g hg_w hg_c).reduced).mpr ha)).symm
    · simp only [deckAct, dite_eq_right ha]
      right
      refine ⟨rfl, rfl, ?_, by simp [dA, dB, G.len_rev]⟩
      apply ReducedWalk.ext
      simp only [endA, endB, ReducedWalk.snoc_darts]
      exact deckVtx_snoc_append_rev g hg_w hg_c w d hsrc hred (not_not.mp ha)

/-- `deckAct` by `G.revWalk g` is left inverse to `deckAct` by `g`. -/
public theorem deckAct_revWalk_cancel (g : List G.D) (hg_w : G.IsWalkFrom v₀ g)
    (hg_c : G.walkTgt v₀ g = v₀) (x : TreePt G v₀) :
    (x.deckAct g hg_w hg_c).deckAct (G.revWalk g)
      (hg_c ▸ (G.isWalkFrom_revWalk hg_w).1)
      (by simpa [hg_c] using (G.isWalkFrom_revWalk hg_w).2) = x := by
  let g' := G.revWalk g
  have hg'_w : G.IsWalkFrom v₀ g' := hg_c ▸ (G.isWalkFrom_revWalk hg_w).1
  have hg'_c : G.walkTgt v₀ g' = v₀ := by simpa [hg_c] using (G.isWalkFrom_revWalk hg_w).2
  cases x with
  | vtx w =>
    simp only [deckAct]
    exact congrArg vtx (ReducedWalk.deckVtx_revWalk_cancel g hg_w hg_c w)
  | edge w d hsrc hred t ht0 ht1 =>
    have hinv_a := ReducedWalk.deckVtx_revWalk_cancel g hg_w hg_c w
    have hinv_b := ReducedWalk.deckVtx_revWalk_cancel g hg_w hg_c (w.snoc d hsrc hred)
    by_cases ha : (w.deckVtx g hg_w hg_c).darts.getLast? ≠ some (G.rev d)
    · simp only [deckAct, dite_eq_left ha]
      have hb : ((w.deckVtx g hg_w hg_c).deckVtx g' hg'_w hg'_c).darts.getLast? ≠
          some (G.rev d) := by
        rw [hinv_a]
        exact (G.isReduced_append_singleton_iff w.reduced).mp hred
      rw [dite_eq_left hb]
      exact edge_mk_eq hinv_a rfl rfl
    · simp only [deckAct, dite_eq_right ha]
      have hb : ¬ (((w.snoc d hsrc hred).deckVtx g hg_w hg_c).deckVtx
          g' hg'_w hg'_c).darts.getLast? ≠ some (G.rev (G.rev d)) := by
        rw [hinv_b, G.rev_rev]
        simp [ReducedWalk.snoc_darts]
      rw [dite_eq_right hb]
      have hs_rev : G.src (G.rev d) = ((w.snoc d hsrc hred).deckVtx g hg_w hg_c).tgt := by
        rw [G.src_rev, ReducedWalk.tgt_deckVtx, ReducedWalk.snoc_tgt]
      have hr_rev :
          G.IsReduced (((w.snoc d hsrc hred).deckVtx g hg_w hg_c).darts ++ [G.rev d]) := by
        rw [deckVtx_snoc_append_rev g hg_w hg_c w d hsrc hred (not_not.mp ha)]
        exact (w.deckVtx g hg_w hg_c).reduced
      have ha_eq : ((w.snoc d hsrc hred).deckVtx g hg_w hg_c).snoc (G.rev d) hs_rev hr_rev =
          w.deckVtx g hg_w hg_c := by
        apply ReducedWalk.ext
        simp only [ReducedWalk.snoc_darts]
        exact deckVtx_snoc_append_rev g hg_w hg_c w d hsrc hred (not_not.mp ha)
      have hfin : ((((w.snoc d hsrc hred).deckVtx g hg_w hg_c).snoc (G.rev d) hs_rev hr_rev).deckVtx
          g' hg'_w hg'_c) = w := by
        rw [ha_eq]; exact hinv_a
      exact edge_mk_eq hfin (G.rev_rev d) (by rw [G.len_rev]; ring)

/-- `fourMin` is invariant under `deckAct`. -/
public theorem fourMin_deckAct (g : List G.D) (hg_w : G.IsWalkFrom v₀ g)
    (hg_c : G.walkTgt v₀ g = v₀) (x y : TreePt G v₀) :
    (x.deckAct g hg_w hg_c).fourMin (y.deckAct g hg_w hg_c) = x.fourMin y := by
  have hdv : ∀ u : ReducedWalk G v₀,
      (y.deckAct g hg_w hg_c).distPtVtx (u.deckVtx g hg_w hg_c) = y.distPtVtx u := by
    intro u
    unfold distPtVtx
    rcases endpoints_deckAct g hg_w hg_c y with ⟨hA, hdA, hB, hdB⟩ | ⟨hA, hdA, hB, hdB⟩
    · rw [hA, hdA, hB, hdB, ReducedWalk.vdist_deckVtx, ReducedWalk.vdist_deckVtx]
    · rw [hA, hdA, hB, hdB, ReducedWalk.vdist_deckVtx, ReducedWalk.vdist_deckVtx, min_comm]
  unfold fourMin
  rcases endpoints_deckAct g hg_w hg_c x with ⟨hA, hdA, hB, hdB⟩ | ⟨hA, hdA, hB, hdB⟩
  · rw [hA, hdA, hB, hdB, hdv, hdv]
  · rw [hA, hdA, hB, hdB, hdv, hdv, min_comm]

/-- Every deck transformation is an exact isometry of `TreePt G v₀`. -/
public theorem isometry_deckAct (g : List G.D) (hg_w : G.IsWalkFrom v₀ g)
    (hg_c : G.walkTgt v₀ g = v₀) : Isometry (deckAct g hg_w hg_c) := by
  rw [isometry_iff_dist_eq]
  intro x y
  change (x.deckAct g hg_w hg_c).treeDist (y.deckAct g hg_w hg_c) = x.treeDist y
  cases x with
  | vtx w₁ =>
    cases y with
    | vtx w₂ => exact fourMin_deckAct g hg_w hg_c _ _
    | edge w₂ d₂ hsrc₂ hred₂ t₂ ht₂0 ht₂1 =>
      have : (vtx w₁).deckAct g hg_w hg_c = vtx (w₁.deckVtx g hg_w hg_c) := rfl
      rw [this]
      change (vtx (w₁.deckVtx g hg_w hg_c)).fourMin _ =
        (vtx w₁).fourMin (edge w₂ d₂ hsrc₂ hred₂ t₂ ht₂0 ht₂1)
      exact fourMin_deckAct g hg_w hg_c (vtx w₁)
        (edge w₂ d₂ hsrc₂ hred₂ t₂ ht₂0 ht₂1)
  | edge w₁ d₁ hsrc₁ hred₁ t₁ ht₁0 ht₁1 =>
    cases y with
    | vtx w₂ =>
      have : (vtx w₂).deckAct g hg_w hg_c = vtx (w₂.deckVtx g hg_w hg_c) := rfl
      rw [this, treeDist_comm, treeDist_comm (edge _ _ _ _ _ _ _)]
      change (vtx (w₂.deckVtx g hg_w hg_c)).fourMin _ =
        (vtx w₂).fourMin (edge w₁ d₁ hsrc₁ hred₁ t₁ ht₁0 ht₁1)
      exact fourMin_deckAct g hg_w hg_c (vtx w₂)
        (edge w₁ d₁ hsrc₁ hred₁ t₁ ht₁0 ht₁1)
    | edge w₂ d₂ hsrc₂ hred₂ t₂ ht₂0 ht₂1 =>
      by_cases hsame : w₁.darts = w₂.darts ∧ d₁ = d₂
      · have hw := ReducedWalk.ext hsame.1; have hd := hsame.2; subst hw; subst hd
        simp only [deckAct]
        split_ifs with ha
        · simp [treeDist]
        · simp only [treeDist, and_self, ↓reduceIte]
          rw [show (G.len d₁ - t₁) - (G.len d₁ - t₂) = -(t₁ - t₂) by ring, abs_neg]
      · have hdiff : ∀ {w₁' w₂' : ReducedWalk G v₀} {d₁' d₂' : G.D}
            {hs₁ hr₁ t₁' h10 h11 hs₂ hr₂ t₂' h20 h21},
            (edge w₁ d₁ hsrc₁ hred₁ t₁ ht₁0 ht₁1).deckAct g hg_w hg_c =
              edge w₁' d₁' hs₁ hr₁ t₁' h10 h11 →
            (edge w₂ d₂ hsrc₂ hred₂ t₂ ht₂0 ht₂1).deckAct g hg_w hg_c =
              edge w₂' d₂' hs₂ hr₂ t₂' h20 h21 →
            ¬ (w₁'.darts = w₂'.darts ∧ d₁' = d₂') := by
          intro w₁' w₂' d₁' d₂' hs₁ hr₁ t₁' h10 h11 hs₂ hr₂ t₂' h20 h21
            he1 he2 hsame'
          have hw' := ReducedWalk.ext hsame'.1; have hd' := hsame'.2; subst hw'; subst hd'
          have hinv1 :=
            deckAct_revWalk_cancel g hg_w hg_c (edge w₁ d₁ hsrc₁ hred₁ t₁ ht₁0 ht₁1)
          have hinv2 :=
            deckAct_revWalk_cancel g hg_w hg_c (edge w₂ d₂ hsrc₂ hred₂ t₂ ht₂0 ht₂1)
          rw [he1] at hinv1
          rw [he2] at hinv2
          simp only [deckAct] at hinv1 hinv2
          split_ifs at hinv1 hinv2 with ha'
          · injection hinv1 with hw1 hd1
            injection hinv2 with hw2 hd2
            exact hsame ⟨by rw [← hw1, ← hw2], hd1.symm.trans hd2⟩
          · injection hinv1 with hw1 hd1
            injection hinv2 with hw2 hd2
            exact hsame ⟨by rw [← hw1, ← hw2], hd1.symm.trans hd2⟩
        obtain ⟨w₁', d₁', hs₁, hr₁, t₁', h10, h11, heq1⟩ :=
          deckAct_edge_eq_edge g hg_w hg_c w₁ d₁ hsrc₁ hred₁ t₁ ht₁0 ht₁1
        obtain ⟨w₂', d₂', hs₂, hr₂, t₂', h20, h21, heq2⟩ :=
          deckAct_edge_eq_edge g hg_w hg_c w₂ d₂ hsrc₂ hred₂ t₂ ht₂0 ht₂1
        have hns := hdiff heq1 heq2
        rw [heq1, heq2]
        simp only [treeDist, hns, hsame, ↓reduceIte]
        rw [← heq1, ← heq2]
        exact fourMin_deckAct g hg_w hg_c _ _

/-- Continuity of `deckAct`. -/
public theorem continuous_deckAct (g : List G.D) (hg_w : G.IsWalkFrom v₀ g)
    (hg_c : G.walkTgt v₀ g = v₀) : Continuous (deckAct g hg_w hg_c) :=
  (isometry_deckAct g hg_w hg_c).continuous

/-- Translation length lower bound for vertices under a nonempty cyclically reduced loop `W`. -/
public theorem walkLen_le_vdist_deck {W : List G.D}
    (hW_w : G.IsWalkFrom v₀ W) (hW_c : G.walkTgt v₀ W = v₀)
    (hW_ne : W ≠ []) (hW_cyc : G.IsReduced (W ++ W)) (w : ReducedWalk G v₀) :
    G.walkLen W ≤ ReducedWalk.vdist w (w.deckVtx W hW_w hW_c) := by
  rw [ReducedWalk.vdist_def, ReducedWalk.deckVtx_darts, G.reduce_append_right,
    ← List.append_assoc]
  exact G.walkLen_le_reduce_conj hW_ne hW_cyc w.reduced

/-- Translation length lower bound on the entire metric tree `TreePt G v₀`: for any nonempty
cyclically reduced loop `W` at `v₀` and any point `x : TreePt G v₀`,
`G.walkLen W ≤ dist x (x.deckAct W hW_w hW_c)`. -/
public theorem walkLen_le_dist_deck {W : List G.D}
    (hW_w : G.IsWalkFrom v₀ W) (hW_c : G.walkTgt v₀ W = v₀)
    (hW_ne : W ≠ []) (hW_cyc : G.IsReduced (W ++ W)) (x : TreePt G v₀) :
    G.walkLen W ≤ dist x (x.deckAct W hW_w hW_c) := by
  have hfour : G.walkLen W ≤ x.fourMin (x.deckAct W hW_w hW_c) := by
    have hA_tr := walkLen_le_vdist_deck hW_w hW_c hW_ne hW_cyc x.endA
    have hB_tr := walkLen_le_vdist_deck hW_w hW_c hW_ne hW_cyc x.endB
    have hAB_len : x.dA + x.dB = ReducedWalk.vdist x.endA x.endB := x.dA_add_dB
    have hAB_deck : ReducedWalk.vdist (x.endA.deckVtx W hW_w hW_c) (x.endB.deckVtx W hW_w hW_c) =
        x.dA + x.dB := by rw [ReducedWalk.vdist_deckVtx, hAB_len]
    have htri1 := ReducedWalk.vdist_triangle x.endA (x.endB.deckVtx W hW_w hW_c)
      (x.endA.deckVtx W hW_w hW_c)
    rw [ReducedWalk.vdist_symm (x.endB.deckVtx W hW_w hW_c), hAB_deck] at htri1
    have htri2 := ReducedWalk.vdist_triangle x.endB (x.endA.deckVtx W hW_w hW_c)
      (x.endB.deckVtx W hW_w hW_c)
    rw [hAB_deck] at htri2
    have hterm : ∀ (a b : ReducedWalk G v₀) (da db : ℝ),
        (a = x.endA ∧ da = x.dA ∨ a = x.endB ∧ da = x.dB) →
        (b = x.endA.deckVtx W hW_w hW_c ∧ db = x.dA ∨
          b = x.endB.deckVtx W hW_w hW_c ∧ db = x.dB) →
        G.walkLen W ≤ da + (db + ReducedWalk.vdist b a) := by
      intro a b da db ha hb
      rw [ReducedWalk.vdist_symm b a]
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · linarith [x.dA_nonneg]
      · linarith
      · linarith
      · linarith [x.dB_nonneg]
    have hAA := hterm x.endA (x.endA.deckVtx W hW_w hW_c) x.dA x.dA
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    have hAB := hterm x.endA (x.endB.deckVtx W hW_w hW_c) x.dA x.dB
      (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
    have hBA := hterm x.endB (x.endA.deckVtx W hW_w hW_c) x.dB x.dA
      (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    have hBB := hterm x.endB (x.endB.deckVtx W hW_w hW_c) x.dB x.dB
      (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
    unfold fourMin distPtVtx
    rcases endpoints_deckAct W hW_w hW_c x with
        ⟨heA, hdA, heB, hdB⟩ | ⟨heA, hdA, heB, hdB⟩ <;>
      rw [heA, hdA, heB, hdB, add_min, add_min]
    · exact le_min (le_min hAA hAB) (le_min hBA hBB)
    · exact le_min (le_min hAB hAA) (le_min hBB hBA)
  cases x with
  | vtx w => exact hfour
  | edge w d hsrc hred t ht0 ht1 =>
    have hnot_same : ∀ {w' : ReducedWalk G v₀} {d' : G.D} {hs' hr' t' h0' h1'},
        (edge w d hsrc hred t ht0 ht1).deckAct W hW_w hW_c = edge w' d' hs' hr' t' h0' h1' →
        ¬ (w.darts = w'.darts ∧ d = d') := by
      intro w' d' hs' hr' t' h0' h1' heq hsame
      have hw := ReducedWalk.ext hsame.1; have hd := hsame.2; subst hw; subst hd
      have hpos := G.walkLen_pos_of_ne_nil hW_ne
      rcases endpoints_deckAct W hW_w hW_c (edge w d hsrc hred t ht0 ht1) with h | h
      · have h1 := h.1
        rw [heq] at h1
        simp only [endA] at h1
        have htr := walkLen_le_vdist_deck hW_w hW_c hW_ne hW_cyc w
        rw [← h1, ReducedWalk.vdist_self] at htr
        linarith
      · have h1 := h.1
        have h2 := h.2.2.1
        rw [heq] at h1 h2
        simp only [endA, endB] at h1 h2
        have hWW_w : G.IsWalkFrom v₀ (W ++ W) :=
          G.isWalkFrom_append.mpr ⟨hW_w, hW_c.symm ▸ hW_w⟩
        have hWW_c : G.walkTgt v₀ (W ++ W) = v₀ := by rw [G.walkTgt_append, hW_c, hW_c]
        have hWW_ne : W ++ W ≠ [] := List.append_ne_nil_of_left_ne_nil hW_ne W
        have hWW_cyc : G.IsReduced ((W ++ W) ++ (W ++ W)) := by
          rw [G.isReduced_append_iff]
          refine ⟨hW_cyc, hW_cyc, fun d₁ d₂ hlast hhead ↦ ?_⟩
          rw [List.getLast?_append_of_ne_nil _ hW_ne] at hlast
          rw [List.head?_append_of_ne_nil _ hW_ne] at hhead
          exact (G.isReduced_append_iff.mp hW_cyc).2.2 d₁ d₂ hlast hhead
        have hfix : w.deckVtx (W ++ W) hWW_w hWW_c = w := by
          apply ReducedWalk.ext
          rw [ReducedWalk.deckVtx_darts, List.append_assoc, ← G.reduce_append_right]
          rw [← ReducedWalk.deckVtx_darts W hW_w hW_c w, ← h2]
          rw [← ReducedWalk.deckVtx_darts W hW_w hW_c (w.snoc d hsrc hred), ← h1]
        have htr := walkLen_le_vdist_deck hWW_w hWW_c hWW_ne hWW_cyc w
        rw [hfix, ReducedWalk.vdist_self, G.walkLen_append] at htr
        linarith
    obtain ⟨w', d', hs', hr', t', h0', h1', heq⟩ :=
      deckAct_edge_eq_edge W hW_w hW_c w d hsrc hred t ht0 ht1
    have hns := hnot_same heq
    change G.walkLen W ≤ (edge w d hsrc hred t ht0 ht1).treeDist
      ((edge w d hsrc hred t ht0 ht1).deckAct W hW_w hW_c)
    rw [heq]
    simp only [treeDist, hns, ↓reduceIte]
    exact heq ▸ hfour

end TreePt

end TauCeti.RiemannSurface
