/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.JordanCurve.PlanarGraph.DiscDrawing

import PaperLib.Topology.JordanCurve.PlanarGraph.DiscMap
import PaperLib.Topology.Path.Arc

/-!
# Constructive Gluing and Boundary-Fan Insertion for Closed-Disc Drawings

Under standard Lean axioms, this module provides constructive topological surgery operations for
boundary-ordered closed-disc drawings (`PaperLib.SimpleGraph.HasBoundaryDiscDrawing`):

1. **Two-chart gluing along a boundary pair**
   (`PaperLib.SimpleGraph.HasBoundaryDiscDrawing.glue_two_halves`):
   given `V = S₁ ∪ S₂` with `u, v ∈ S₁ ∩ S₂` and `S₁ ∩ S₂ ⊆ {u, v}`, every edge of `G` having both
   endpoints in `S₁` or both in `S₂`, and boundary-ordered closed-disc drawings of
   `(G.deleteEdges {s(u, v)}).induce S₁` on `[u] ++ L₁ ++ [v]` and
   `(G.deleteEdges {s(u, v)}).induce S₂` on `[v] ++ L₂ ++ [u]`, constructs a closed-disc drawing of
   `G` with boundary `[u] ++ L₁ ++ [v] ++ L₂` (even if `G` also contains the chord `u ~ v`, drawn as
   the real diameter `[-1, 1]`).
2. **Boundary-fan insertion**
   (`PaperLib.SimpleGraph.HasBoundaryDiscDrawing.insert_boundary_fan`):
   given a nodup list `M : List V` of vertices whose neighbors in `G` lie in `{v}` and a
   boundary-ordered closed-disc drawing of `(G.deleteEdges {s(a, v), s(b, v)}).induce {x | x ∉ M}`
   with boundary `[a, v, b] ++ R`, pinches `v` into the origin `0 ∈ Metric.ball (0 : ℂ) 1` via
   `Circle.exists_homeomorph_leftHalfDisc`, pushes all remaining non-`M` vertices and open edge
   interiors into `{Re < 0}`, places `M` in order along the open right semicircle `{Re > 0}`, and
   draws the fan edges `a ~ v`, `b ~ v`, and `m ~ v` (`m ∈ M`) as radial segments in `{Re ≥ 0}`,
   producing a closed-disc drawing of `G` with boundary `[a] ++ M ++ [b] ++ R`.

## Main results

- `PaperLib.SimpleGraph.HasBoundaryDiscDrawing.glue_two_halves`: constructive two-chart gluing of
  boundary-ordered closed-disc drawings along a boundary cut-pair.
- `PaperLib.SimpleGraph.HasBoundaryDiscDrawing.insert_boundary_fan`: constructive insertion of a
  degree-one boundary fan attached to a single boundary vertex.

## References

* B. Mohar and C. Thomassen, *Graphs on Surfaces*, Johns Hopkins University Press, 2001,
  doi:10.56021/9780801866890.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017,
  doi:10.1007/978-3-662-53622-3.

## Tags

planar graph, closed-disc drawing, two-chart gluing, boundary fan
-/

public section

namespace PaperLib

namespace SimpleGraph

open _root_.SimpleGraph Complex Function Set

section GluingAndFan

/-! ### Elementary circle, segment, list, and `Sym2` helpers -/

private lemma circle_exp_pi_coe : ((Circle.exp Real.pi : Circle) : ℂ) = -1 := by
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]

private lemma circle_exp_im (θ : ℝ) : ((Circle.exp θ : Circle) : ℂ).im = Real.sin θ := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

private lemma circle_exp_re (θ : ℝ) : ((Circle.exp θ : Circle) : ℂ).re = Real.cos θ := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

private lemma segment_mem_closedBall {x y : ℂ} (hx : x ∈ Metric.closedBall (0 : ℂ) 1)
    (hy : y ∈ Metric.closedBall (0 : ℂ) 1) (t : unitInterval) :
    _root_.Path.segment x y t ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  exact convex_closedBall (0 : ℂ) 1 hx hy (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)

private lemma segment_one_neg_one_interior {z₁ z₂ : ℂ}
    (hpair : (z₁ = 1 ∧ z₂ = -1) ∨ (z₁ = -1 ∧ z₂ = 1)) {t : unitInterval}
    (ht : t ∈ Ioo (0 : unitInterval) 1) :
    (_root_.Path.segment z₁ z₂ t).im = 0 ∧
      _root_.Path.segment z₁ z₂ t ∈ Metric.ball (0 : ℂ) 1 := by
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, mem_ball_zero_iff]
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show (1 - (t : ℝ)) • (1 : ℂ) + (t : ℝ) • (-1 : ℂ) = ((1 - 2 * (t : ℝ) : ℝ) : ℂ) by
      rw [Complex.real_smul, Complex.real_smul]; push_cast; ring,
      Complex.ofReal_im, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨rfl, by linarith, by linarith⟩
  · rw [show (1 - (t : ℝ)) • (-1 : ℂ) + (t : ℝ) • (1 : ℂ) = ((2 * (t : ℝ) - 1 : ℝ) : ℂ) by
      rw [Complex.real_smul, Complex.real_smul]; push_cast; ring,
      Complex.ofReal_im, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨rfl, by linarith, by linarith⟩

private lemma list_map_getElem_eq {α β : Type*} {f : α → β} {B : List α} {L : List β}
    (h : B.map f = L) {i : ℕ} (hiB : i < B.length) (hiL : i < L.length) : f B[i] = L[i] := by
  have hq := congrArg (fun l ↦ l[i]?) h
  rw [List.getElem?_map, List.getElem?_eq_getElem hiB, Option.map_some,
    List.getElem?_eq_getElem hiL, Option.some.injEq] at hq
  exact hq

private lemma list_map_getElem_ofFn_map {W α β : Type*} {ν : W → β} {g : α → β} {B : List W}
    {n : ℕ} {f : Fin n → α} (h : B.map ν = (List.ofFn f).map g)
    {i : ℕ} (hiB : i < B.length) (hin : i < n) : ν B[i] = g (f ⟨i, hin⟩) := by
  simpa using list_map_getElem_eq h hiB (by simp [hin])

private lemma sym2_subtype_ne_of_val_ne {V : Type*} {S : Set V} {x y x' y' : S}
    (hne : s((x : V), (y : V)) ≠ s((x' : V), (y' : V))) : s(x, y) ≠ s(x', y') :=
  fun hs ↦ hne (by simpa using congrArg (Sym2.map Subtype.val) hs)

/-! ### Semicircle and two-semicircle angle sequences -/

private noncomputable def semicircleAngle (base : ℝ) (k : ℕ) (i : Fin (k + 2)) : ℝ :=
  base + Real.pi * ((i : ℝ) / ((k : ℝ) + 1))

private lemma semicircleAngle_strictMono (base : ℝ) (k : ℕ) :
    StrictMono (semicircleAngle base k) := fun _ _ hij ↦ by
  dsimp only [semicircleAngle]
  exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (show (0 : ℝ) < (k : ℝ) + 1 by positivity))
    Real.pi_pos)

private lemma semicircleAngle_zero (base : ℝ) (k : ℕ) :
    semicircleAngle base k 0 = base := by
  simp [semicircleAngle]

private lemma semicircleAngle_last (base : ℝ) (k : ℕ) :
    semicircleAngle base k ⟨k + 1, by omega⟩ = base + Real.pi := by
  have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
  simp [semicircleAngle, hne]

private lemma semicircleAngle_mem_Icc (base : ℝ) (k : ℕ) (i : Fin (k + 2)) :
    semicircleAngle base k i ∈ Icc base (base + Real.pi) :=
  ⟨le_of_eq_of_le (semicircleAngle_zero base k).symm
      ((semicircleAngle_strictMono base k).monotone (Fin.zero_le i)),
   le_of_le_of_eq ((semicircleAngle_strictMono base k).monotone
      (Fin.le_def.mpr (Nat.le_of_lt_succ i.isLt))) (semicircleAngle_last base k)⟩

private lemma semicircleAngle_mem_Ico (base : ℝ) (k : ℕ) (i : Fin (k + 2)) :
    semicircleAngle base k i ∈ Ico base (base + 2 * Real.pi) :=
  ⟨(semicircleAngle_mem_Icc base k i).1,
   by linarith [(semicircleAngle_mem_Icc base k i).2, Real.pi_pos]⟩

private lemma semicircleAngle_lt_last (base : ℝ) (k : ℕ) {i : Fin (k + 2)}
    (hi : (i : ℕ) < k + 1) : semicircleAngle base k i < base + Real.pi :=
  lt_of_lt_of_eq (semicircleAngle_strictMono base k (Fin.lt_def.mpr hi))
    (semicircleAngle_last base k)

private lemma semicircleAngle_mem_Ioo (base : ℝ) (k : ℕ) {i : Fin (k + 2)}
    (hi0 : 0 < (i : ℕ)) (hik : (i : ℕ) < k + 1) :
    semicircleAngle base k i ∈ Ioo base (base + Real.pi) :=
  ⟨lt_of_eq_of_lt (semicircleAngle_zero base k).symm
      (semicircleAngle_strictMono base k (show (0 : Fin (k + 2)) < i from Fin.lt_def.mpr hi0)),
   semicircleAngle_lt_last base k hik⟩

private lemma semicircleAngle_isStrictCyclicList (base : ℝ) (k : ℕ) :
    PaperLib.Circle.IsStrictCyclicList (List.ofFn fun i : Fin (k + 2) ↦
      Circle.exp (semicircleAngle base k i)) :=
  PaperLib.Circle.isStrictCyclicList_of_strictMono_exp (a := base)
    (semicircleAngle_strictMono base k) (semicircleAngle_mem_Ico base k)

private noncomputable def twoSemicircleAngle (base : ℝ) (k₁ k₂ : ℕ)
    (i : Fin (k₁ + k₂ + 2)) : ℝ :=
  if h : (i : ℕ) < k₁ + 1 then semicircleAngle base k₁ ⟨i, by omega⟩
  else semicircleAngle (base + Real.pi) k₂ ⟨(i : ℕ) - (k₁ + 1), by omega⟩

private lemma twoSemicircleAngle_eq_left {base : ℝ} {k₁ k₂ : ℕ}
    {i : Fin (k₁ + k₂ + 2)} (hi : (i : ℕ) < k₁ + 2) :
    twoSemicircleAngle base k₁ k₂ i = semicircleAngle base k₁ ⟨i, hi⟩ := by
  dsimp only [twoSemicircleAngle]
  split_ifs with h
  · rfl
  · have h1 : (⟨(i : ℕ) - (k₁ + 1), by omega⟩ : Fin (k₂ + 2)) = 0 := by ext; dsimp; omega
    have h2 : (⟨i, hi⟩ : Fin (k₁ + 2)) = ⟨k₁ + 1, by omega⟩ := by ext; dsimp; omega
    rw [h1, h2, semicircleAngle_zero, semicircleAngle_last]

private lemma twoSemicircleAngle_strictMono (base : ℝ) (k₁ k₂ : ℕ) :
    StrictMono (twoSemicircleAngle base k₁ k₂) := by
  intro i j hij
  have hi_lt : (i : ℕ) < j := hij
  dsimp only [twoSemicircleAngle]
  split_ifs with hi hj
  · exact semicircleAngle_strictMono base k₁ (Fin.lt_def.mpr hi_lt)
  · linarith [semicircleAngle_lt_last base k₁ (i := ⟨i, by omega⟩) hi,
      (semicircleAngle_mem_Icc (base + Real.pi) k₂ ⟨(j : ℕ) - (k₁ + 1), by omega⟩).1]
  · omega
  · exact semicircleAngle_strictMono (base + Real.pi) k₂
      (Fin.lt_def.mpr (show (i : ℕ) - (k₁ + 1) < (j : ℕ) - (k₁ + 1) by omega))

private lemma twoSemicircleAngle_isStrictCyclicList (base : ℝ) (k₁ k₂ : ℕ) :
    PaperLib.Circle.IsStrictCyclicList (List.ofFn fun i : Fin (k₁ + k₂ + 2) ↦
      Circle.exp (twoSemicircleAngle base k₁ k₂ i)) := by
  refine PaperLib.Circle.isStrictCyclicList_of_strictMono_exp (a := base)
    (twoSemicircleAngle_strictMono base k₁ k₂) fun i ↦ ?_
  dsimp only [twoSemicircleAngle]
  split_ifs with hi
  · exact semicircleAngle_mem_Ico base k₁ ⟨i, by omega⟩
  · have hge := (semicircleAngle_mem_Icc (base + Real.pi) k₂ ⟨(i : ℕ) - (k₁ + 1), by omega⟩).1
    have hlt := semicircleAngle_lt_last (base + Real.pi) k₂
      (i := ⟨(i : ℕ) - (k₁ + 1), by omega⟩) (by dsimp; omega)
    exact ⟨by linarith [Real.pi_pos], by linarith⟩

private noncomputable def leftFanBaseAngle (r : ℕ) (i : Fin (r + 3)) : ℝ :=
  if (i : ℕ) = 0 then -(Real.pi / 2)
  else if (i : ℕ) = 1 then 0
  else semicircleAngle (Real.pi / 2) r ⟨(i : ℕ) - 2, by omega⟩

private lemma leftFanBaseAngle_strictMono (r : ℕ) : StrictMono (leftFanBaseAngle r) := by
  intro i j hij
  have : (i : ℕ) < j := hij
  dsimp only [leftFanBaseAngle]
  split_ifs <;> try omega
  · linarith [Real.pi_pos]
  · linarith [(semicircleAngle_mem_Icc (Real.pi / 2) r ⟨(j : ℕ) - 2, by omega⟩).1, Real.pi_pos]
  · linarith [(semicircleAngle_mem_Icc (Real.pi / 2) r ⟨(j : ℕ) - 2, by omega⟩).1, Real.pi_pos]
  · exact semicircleAngle_strictMono (Real.pi / 2) r
      (Fin.lt_def.mpr (show (i : ℕ) - 2 < (j : ℕ) - 2 by omega))

private lemma leftFanBaseAngle_isStrictCyclicList (r : ℕ) :
    PaperLib.Circle.IsStrictCyclicList (List.ofFn fun i : Fin (r + 3) ↦
      Circle.exp (leftFanBaseAngle r i)) := by
  refine PaperLib.Circle.isStrictCyclicList_of_strictMono_exp (a := -(Real.pi / 2))
    (leftFanBaseAngle_strictMono r) fun i ↦ ?_
  dsimp only [leftFanBaseAngle]
  split_ifs
  · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
  · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · have hge := (semicircleAngle_mem_Icc (Real.pi / 2) r ⟨(i : ℕ) - 2, by omega⟩).1
    have hlt := semicircleAngle_lt_last (Real.pi / 2) r
      (i := ⟨(i : ℕ) - 2, by omega⟩) (by dsimp; omega)
    exact ⟨by linarith [Real.pi_pos], by linarith⟩

private lemma leftFanBaseAngle_re_nonpos {r : ℕ} {i : Fin (r + 3)} (hi1 : (i : ℕ) ≠ 1) :
    ((Circle.exp (leftFanBaseAngle r i) : Circle) : ℂ).re ≤ 0 := by
  rw [circle_exp_re]; dsimp only [leftFanBaseAngle]
  split_ifs with h0
  · rw [Real.cos_neg, Real.cos_pi_div_two]
  · have hm := semicircleAngle_mem_Icc (Real.pi / 2) r ⟨(i : ℕ) - 2, by omega⟩
    rw [← neg_nonneg, ← Real.sin_sub_pi_div_two]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hm.1]) (by linarith [hm.2])

private lemma leftFanBaseAngle_re_neg {r : ℕ} {i : Fin (r + 3)} (hi : 2 < (i : ℕ)) :
    ((Circle.exp (leftFanBaseAngle r i) : Circle) : ℂ).re < 0 := by
  rw [circle_exp_re, show leftFanBaseAngle r i =
    semicircleAngle (Real.pi / 2) r ⟨(i : ℕ) - 2, by omega⟩ by
      simp [leftFanBaseAngle, show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega]]
  have hm := semicircleAngle_mem_Ioo (Real.pi / 2) r
    (i := ⟨(i : ℕ) - 2, by omega⟩) (by dsimp; omega) (by dsimp; omega)
  rw [← neg_pos, ← Real.sin_sub_pi_div_two]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hm.1]) (by linarith [hm.2])

/-! ### Interiorization and half-disc normalization -/

private lemma isClosedDiscDrawing_interiorize_compose {W : Type*} {H : SimpleGraph W}
    {B : List W} (hH : HasBoundaryDiscDrawing H B) {L : List Circle}
    (hL : PaperLib.Circle.IsStrictCyclicList L) (hlen : B.length = L.length) {Ψ : ℂ ≃ₜ ℂ}
    (hΨ_maps : MapsTo Ψ (Metric.closedBall (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1))
    {P : ℂ → Prop}
    (hΨ_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, Ψ z ∈ Metric.ball (0 : ℂ) 1 ∧ P (Ψ z)) :
    ∃ (ν : W → ℂ) (γ : ∀ ⦃u v : W⦄, H.Adj u v → _root_.Path (ν u) (ν v)),
      IsClosedDiscDrawing H ν γ ∧
      B.map ν = L.map (fun z : Circle ↦ Ψ (z : ℂ)) ∧
      (∀ u : W, u ∉ B → P (ν u)) ∧
      ∀ ⦃u v : W⦄ (h : H.Adj u v) ⦃z : ℂ⦄, z ∈ γ h '' Ioo (0 : unitInterval) 1 → P z := by
  obtain ⟨ν₀, γ₀, hD₀, hmap₀⟩ := hH.exists_isBoundaryDiscDrawing_eq hL hlen
  obtain ⟨Φ, hΦ_maps, hΦ_fix, hΦ_ball⟩ :=
    Circle.exists_homeomorph_closedBall_avoiding_subset_ball L
  let Θ : ℂ ≃ₜ ℂ := Φ.trans Ψ
  let ν : W → ℂ := Θ ∘ ν₀
  let γ : ∀ ⦃u v : W⦄, H.Adj u v → _root_.Path (ν u) (ν v) :=
    fun _ _ h ↦ (γ₀ h).map Θ.continuous
  refine ⟨ν, γ, hD₀.map_homeomorph Θ (hΨ_maps.comp hΦ_maps), ?_, ?_, ?_⟩
  · rw [show B.map ν = (B.map ν₀).map Θ from List.map_map.symm, hmap₀, List.map_map]
    exact List.map_congr_left fun z hz ↦ by
      change Ψ (Φ (z : ℂ)) = Ψ (z : ℂ); rw [hΦ_fix z hz]
  · intro u hu
    have hnot : ∀ z ∈ L, ν₀ u ≠ (z : ℂ) := fun z hz heq ↦ by
      have hmem : ν₀ u ∈ B.map ν₀ := by rw [hmap₀, heq]; exact List.mem_map_of_mem hz
      obtain ⟨w', hw'B, hw'eq⟩ := List.mem_map.mp hmem
      exact hu (hD₀.isPlanarDrawing.injective_vertex hw'eq ▸ hw'B)
    exact (hΨ_ball _ (hΦ_ball (ν₀ u) (hD₀.vertex_mem_closedBall u) hnot)).2
  · rintro u v h _ ⟨t, ht, rfl⟩
    have hnot : ∀ z ∈ L, γ₀ h t ≠ (z : ℂ) := fun z hz heq ↦ by
      obtain ⟨w, -, hwz⟩ : ∃ w ∈ B, ν₀ w = (z : ℂ) := by
        simpa using List.mem_map.mp (hmap₀ ▸ List.mem_map_of_mem hz)
      exact hD₀.isPlanarDrawing.vertex_notMem_image_Ioo h w ⟨t, ht, heq.trans hwz.symm⟩
    exact (hΨ_ball _ (hΦ_ball (γ₀ h t) (hD₀.range_subset_closedBall h (mem_range_self t)) hnot)).2

private lemma exists_semicircle_drawing {V : Type*} {S : Set V} {H : SimpleGraph S}
    {p q : V} (hp : p ∈ S) (hq : q ∈ S) {B : List S} {L : List V}
    (hB_val : B.map Subtype.val = [p] ++ L ++ [q]) (hD : HasBoundaryDiscDrawing H B)
    {base : ℝ} {P : ℂ → Prop} {Ψ : ℂ ≃ₜ ℂ}
    (hΨ_maps : MapsTo Ψ (Metric.closedBall (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1))
    (hΨ_fix : ∀ i : Fin (L.length + 2),
      Ψ (Circle.exp (semicircleAngle base L.length i) : ℂ) =
        (Circle.exp (semicircleAngle base L.length i) : ℂ))
    (hΨ_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, Ψ z ∈ Metric.ball (0 : ℂ) 1 ∧ P (Ψ z))
    (hP_inner : ∀ i : Fin (L.length + 2), 0 < (i : ℕ) → (i : ℕ) < L.length + 1 →
      P (Circle.exp (semicircleAngle base L.length i) : ℂ)) :
    ∃ (ν : S → ℂ) (γ : ∀ ⦃x y : S⦄, H.Adj x y → _root_.Path (ν x) (ν y)),
      IsClosedDiscDrawing H ν γ ∧
      B.map ν = (List.ofFn (fun i : Fin (L.length + 2) ↦
        Circle.exp (semicircleAngle base L.length i))).map (fun z : Circle ↦ (z : ℂ)) ∧
      ν ⟨p, hp⟩ = (Circle.exp base : ℂ) ∧ ν ⟨q, hq⟩ = (Circle.exp (base + Real.pi) : ℂ) ∧
      (∀ x : S, (x : V) ≠ p → (x : V) ≠ q → P (ν x)) ∧
      ∀ ⦃x y : S⦄ (h : H.Adj x y) ⦃z : ℂ⦄, z ∈ γ h '' Ioo (0 : unitInterval) 1 → P z := by
  have hlenB : B.length = L.length + 2 := by
    have h := congrArg List.length hB_val; simp at h; omega
  obtain ⟨ν, γ, hCD, hmap_raw, hint_v, hint_e⟩ := isClosedDiscDrawing_interiorize_compose hD
    (semicircleAngle_isStrictCyclicList base L.length) (hlenB.trans List.length_ofFn.symm)
    hΨ_maps hΨ_ball
  have hmap : B.map ν = (List.ofFn (fun i : Fin (L.length + 2) ↦
      Circle.exp (semicircleAngle base L.length i))).map (fun z : Circle ↦ (z : ℂ)) :=
    hmap_raw.trans <| List.map_congr_left fun z hz ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz; exact hΨ_fix i
  have hB_p : (⟨p, hp⟩ : S) = B[0]'(by omega) := Subtype.ext <| by
    simpa using (list_map_getElem_eq hB_val (i := 0) (by omega) (by simp)).symm
  have hB_q : (⟨q, hq⟩ : S) = B[L.length + 1]'(by omega) := Subtype.ext <| by
    have hq' := list_map_getElem_eq hB_val (i := L.length + 1) (by omega) (by simp)
    rw [List.getElem_append_right (by simp)] at hq'; simpa using hq'.symm
  refine ⟨ν, γ, hCD, hmap, ?_, ?_, ?_, hint_e⟩
  · rw [hB_p, list_map_getElem_ofFn_map hmap (by omega) (by omega)]
    exact congrArg (fun x ↦ (Circle.exp x : ℂ)) (semicircleAngle_zero base L.length)
  · rw [hB_q, list_map_getElem_ofFn_map hmap (by omega) (by omega), semicircleAngle_last]
  · intro x hxp hxq
    by_cases hxB : x ∈ B
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxB
      have hi_lt : i < L.length + 2 := hlenB ▸ hi
      have hi0 : i ≠ 0 := fun h ↦ by subst h; exact hxp (congrArg Subtype.val hB_p.symm)
      have hik : i ≠ L.length + 1 := fun h ↦ by subst h; exact hxq (congrArg Subtype.val hB_q.symm)
      rw [list_map_getElem_ofFn_map hmap hi hi_lt]
      exact hP_inner ⟨i, hi_lt⟩ (Nat.pos_of_ne_zero hi0) (by dsimp; omega)
    · exact hint_v x hxB

/-! ### Two-chart gluing helpers and main theorem -/

private lemma glue_vertex_injective {V : Type*} {S₁ S₂ : Set V} {u v : V}
    (hcov : ∀ x : V, x ∈ S₁ ∨ x ∈ S₂) (hu₁ : u ∈ S₁) (hv₁ : v ∈ S₁)
    {ν : V → ℂ} {ν₁ : S₁ → ℂ} {ν₂ : S₂ → ℂ}
    (hν_S₁ : ∀ {x : V} (hx : x ∈ S₁), ν x = ν₁ ⟨x, hx⟩)
    (hν_S₂ : ∀ {x : V} (hx : x ∈ S₂), ν x = ν₂ ⟨x, hx⟩)
    (hν_u : ν u = 1) (hν_v : ν v = -1) (hν₁_inj : Injective ν₁) (hν₂_inj : Injective ν₂)
    (him_pos₁ : ∀ x : S₁, (x : V) ≠ u → (x : V) ≠ v → 0 < (ν₁ x).im)
    (him_neg₂ : ∀ x : S₂, (x : V) ≠ u → (x : V) ≠ v → (ν₂ x).im < 0) : Injective ν := by
  have hnonneg : ∀ x ∈ S₁, 0 ≤ (ν x).im := fun x hx1 ↦ by
    by_cases hxu : x = u
    · subst hxu; simp [hν_u]
    · by_cases hxv : x = v
      · subst hxv; simp [hν_v]
      · rw [hν_S₁ hx1]; exact (him_pos₁ ⟨x, hx1⟩ hxu hxv).le
  have hneg : ∀ x ∉ S₁, (ν x).im < 0 := fun x hx1 ↦ by
    have hx2 : x ∈ S₂ := (hcov x).resolve_left hx1
    rw [hν_S₂ hx2]
    exact him_neg₂ ⟨x, hx2⟩ (fun h : x = u ↦ hx1 (h ▸ hu₁)) (fun h : x = v ↦ hx1 (h ▸ hv₁))
  intro x y hxy
  by_cases hx1 : x ∈ S₁ <;> by_cases hy1 : y ∈ S₁
  · rw [hν_S₁ hx1, hν_S₁ hy1] at hxy; exact congrArg Subtype.val (hν₁_inj hxy)
  · linarith [hnonneg x hx1, hneg y hy1, congrArg Complex.im hxy]
  · linarith [hneg x hx1, hnonneg y hy1, congrArg Complex.im hxy]
  · rw [hν_S₂ ((hcov x).resolve_left hx1), hν_S₂ ((hcov y).resolve_left hy1)] at hxy
    exact congrArg Subtype.val (hν₂_inj hxy)

private lemma glue_isClosedDiscDrawing {V : Type*} {G : SimpleGraph V} {S₁ S₂ : Set V} {u v : V}
    (hcov : ∀ x : V, x ∈ S₁ ∨ x ∈ S₂) (hu₁ : u ∈ S₁) (hv₁ : v ∈ S₁) (hu₂ : u ∈ S₂) (hv₂ : v ∈ S₂)
    (hadj_split : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ S₁ ∧ y ∈ S₁) ∨ (x ∈ S₂ ∧ y ∈ S₂))
    {ν : V → ℂ} {ν₁ : S₁ → ℂ} {ν₂ : S₂ → ℂ}
    {γ₁ : ∀ ⦃x y : S₁⦄, ((G.deleteEdges {s(u, v)}).induce S₁).Adj x y → _root_.Path (ν₁ x) (ν₁ y)}
    {γ₂ : ∀ ⦃x y : S₂⦄, ((G.deleteEdges {s(u, v)}).induce S₂).Adj x y → _root_.Path (ν₂ x) (ν₂ y)}
    (hCD₁ : IsClosedDiscDrawing ((G.deleteEdges {s(u, v)}).induce S₁) ν₁ γ₁)
    (hCD₂ : IsClosedDiscDrawing ((G.deleteEdges {s(u, v)}).induce S₂) ν₂ γ₂)
    (hν_S₁ : ∀ {x : V} (hx : x ∈ S₁), ν x = ν₁ ⟨x, hx⟩)
    (hν_S₂ : ∀ {x : V} (hx : x ∈ S₂), ν x = ν₂ ⟨x, hx⟩)
    (hν_u : ν u = 1) (hν_v : ν v = -1) (hν_inj : Injective ν)
    (him_pos₁ : ∀ x : S₁, (x : V) ≠ u → (x : V) ≠ v → 0 < (ν₁ x).im)
    (him_neg₂ : ∀ x : S₂, (x : V) ≠ u → (x : V) ≠ v → (ν₂ x).im < 0)
    (hint_e₁ : ∀ ⦃x y : S₁⦄ (h : ((G.deleteEdges {s(u, v)}).induce S₁).Adj x y) ⦃z : ℂ⦄,
      z ∈ γ₁ h '' Ioo (0 : unitInterval) 1 → 0 < z.im)
    (hint_e₂ : ∀ ⦃x y : S₂⦄ (h : ((G.deleteEdges {s(u, v)}).induce S₂).Adj x y) ⦃z : ℂ⦄,
      z ∈ γ₂ h '' Ioo (0 : unitInterval) 1 → z.im < 0) :
    ∃ γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y), IsClosedDiscDrawing G ν γ := by
  classical
  have hadj_H {S : Set V} {x y : V} (h : G.Adj x y) (hp : s(x, y) ≠ s(u, v))
      (hx : x ∈ S) (hy : y ∈ S) : ((G.deleteEdges {s(u, v)}).induce S).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
    change (G.deleteEdges {s(u, v)}).Adj x y; rw [deleteEdges_adj, Set.mem_singleton_iff]
    exact ⟨h, hp⟩
  let γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y) := fun x y h ↦
    if hpair : s(x, y) = s(u, v) then _root_.Path.segment (ν x) (ν y)
    else if h1 : x ∈ S₁ ∧ y ∈ S₁ then
      (γ₁ (hadj_H h hpair h1.1 h1.2)).cast (hν_S₁ h1.1) (hν_S₁ h1.2)
    else
      let h2 := (hadj_split h).resolve_left h1
      (γ₂ (hadj_H h hpair h2.1 h2.2)).cast (hν_S₂ h2.1) (hν_S₂ h2.2)
  have hγ_pair {x y : V} (h : G.Adj x y) (hp : s(x, y) = s(u, v)) :
      γ h = _root_.Path.segment (ν x) (ν y) := dite_eq_left hp
  have hγ_S₁ {x y : V} (h : G.Adj x y) (hp : s(x, y) ≠ s(u, v)) (h1 : x ∈ S₁ ∧ y ∈ S₁) :
      γ h = (γ₁ (hadj_H h hp h1.1 h1.2)).cast (hν_S₁ h1.1) (hν_S₁ h1.2) := by
    dsimp only [γ]; rw [dite_eq_right hp, dite_eq_left h1]
  have hγ_S₂ {x y : V} (h : G.Adj x y) (hp : s(x, y) ≠ s(u, v)) (hn1 : ¬ (x ∈ S₁ ∧ y ∈ S₁))
      (h2 : x ∈ S₂ ∧ y ∈ S₂) :
      γ h = (γ₂ (hadj_H h hp h2.1 h2.2)).cast (hν_S₂ h2.1) (hν_S₂ h2.2) := by
    dsimp only [γ]; rw [dite_eq_right hp, dite_eq_right hn1]
  have hγ_im_pair {x y : V} (h : G.Adj x y) (hp : s(x, y) = s(u, v)) {z : ℂ}
      (hz : z ∈ γ h '' Ioo (0 : unitInterval) 1) : z.im = 0 ∧ z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [hγ_pair h hp] at hz; obtain ⟨t, ht, rfl⟩ := hz
    refine segment_one_neg_one_interior ?_ ht
    rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hν_u, hν_v⟩
    · exact Or.inr ⟨hν_v, hν_u⟩
  have hγ_im_S₁ {x y : V} (h : G.Adj x y) (hp : s(x, y) ≠ s(u, v)) (h1 : x ∈ S₁ ∧ y ∈ S₁) {z : ℂ}
      (hz : z ∈ γ h '' Ioo (0 : unitInterval) 1) : 0 < z.im := by
    rw [hγ_S₁ h hp h1, _root_.Path.cast_coe] at hz; exact hint_e₁ _ hz
  have hγ_im_S₂ {x y : V} (h : G.Adj x y) (hp : s(x, y) ≠ s(u, v)) (hn1 : ¬ (x ∈ S₁ ∧ y ∈ S₁))
      {z : ℂ} (hz : z ∈ γ h '' Ioo (0 : unitInterval) 1) : z.im < 0 := by
    rw [hγ_S₂ h hp hn1 ((hadj_split h).resolve_left hn1), _root_.Path.cast_coe] at hz
    exact hint_e₂ _ hz
  have hν_cb : ∀ x : V, ν x ∈ Metric.closedBall (0 : ℂ) 1 := fun x ↦ by
    by_cases hx1 : x ∈ S₁
    · rw [hν_S₁ hx1]; exact hCD₁.vertex_mem_closedBall _
    · rw [hν_S₂ ((hcov x).resolve_left hx1)]; exact hCD₂.vertex_mem_closedBall _
  refine ⟨γ, isClosedDiscDrawing_iff.mpr ⟨isPlanarDrawing_iff.mpr ⟨hν_inj, ?_, ?_, ?_, ?_⟩,
    hν_cb, ?_⟩⟩
  · -- Step 1: Injectivity of each edge path
    intro x y h
    by_cases hp : s(x, y) = s(u, v)
    · rw [hγ_pair h hp]; exact _root_.Path.segment_injective_of_ne (hν_inj.ne h.ne)
    · by_cases h1 : x ∈ S₁ ∧ y ∈ S₁
      · rw [hγ_S₁ h hp h1, _root_.Path.injective_cast_iff]
        exact hCD₁.isPlanarDrawing.injective_arc _
      · rw [hγ_S₂ h hp h1 ((hadj_split h).resolve_left h1), _root_.Path.injective_cast_iff]
        exact hCD₂.isPlanarDrawing.injective_arc _
  · -- Step 2: Reversal symmetry of edge ranges
    intro x y h
    by_cases hp : s(x, y) = s(u, v)
    · rw [hγ_pair h hp, hγ_pair h.symm (Sym2.eq_swap.trans hp),
        ← _root_.Path.segment_symm, _root_.Path.symm_range]
    · have hp' : s(y, x) ≠ s(u, v) := Sym2.eq_swap ▸ hp
      by_cases h1 : x ∈ S₁ ∧ y ∈ S₁
      · rw [hγ_S₁ h hp h1, hγ_S₁ h.symm hp' ⟨h1.2, h1.1⟩,
          _root_.Path.cast_coe, _root_.Path.cast_coe]
        exact hCD₁.isPlanarDrawing.range_symm _
      · have h1' : ¬ (y ∈ S₁ ∧ x ∈ S₁) := fun ⟨hy, hx⟩ ↦ h1 ⟨hx, hy⟩
        have h2 := (hadj_split h).resolve_left h1
        rw [hγ_S₂ h hp h1 h2, hγ_S₂ h.symm hp' h1' ⟨h2.2, h2.1⟩,
          _root_.Path.cast_coe, _root_.Path.cast_coe]
        exact hCD₂.isPlanarDrawing.range_symm _
  · -- Step 3: No vertex lies on any open edge interior
    intro x y h w hmem
    by_cases hp : s(x, y) = s(u, v)
    · obtain ⟨hw_im, hw_ball⟩ := hγ_im_pair h hp hmem
      by_cases hwu : w = u
      · subst hwu; rw [hν_u] at hw_ball; simp at hw_ball
      · by_cases hwv : w = v
        · subst hwv; rw [hν_v] at hw_ball; simp at hw_ball
        · rcases hcov w with hw1 | hw2
          · linarith [hν_S₁ hw1 ▸ him_pos₁ ⟨w, hw1⟩ hwu hwv]
          · linarith [hν_S₂ hw2 ▸ him_neg₂ ⟨w, hw2⟩ hwu hwv]
    · by_cases h1 : x ∈ S₁ ∧ y ∈ S₁
      · by_cases hw1 : w ∈ S₁
        · rw [hγ_S₁ h hp h1, _root_.Path.cast_coe, hν_S₁ hw1] at hmem
          exact hCD₁.isPlanarDrawing.vertex_notMem_image_Ioo _ ⟨w, hw1⟩ hmem
        · have hw2 := (hcov w).resolve_left hw1
          linarith [hγ_im_S₁ h hp h1 hmem, hν_S₂ hw2 ▸ him_neg₂ ⟨w, hw2⟩
            (fun e : w = u ↦ hw1 (e ▸ hu₁)) (fun e : w = v ↦ hw1 (e ▸ hv₁))]
      · by_cases hw2 : w ∈ S₂
        · rw [hγ_S₂ h hp h1 ((hadj_split h).resolve_left h1),
            _root_.Path.cast_coe, hν_S₂ hw2] at hmem
          exact hCD₂.isPlanarDrawing.vertex_notMem_image_Ioo _ ⟨w, hw2⟩ hmem
        · have hw1 := (hcov w).resolve_right hw2
          linarith [hγ_im_S₂ h hp h1 hmem, hν_S₁ hw1 ▸ him_pos₁ ⟨w, hw1⟩
            (fun e : w = u ↦ hw2 (e ▸ hu₂)) (fun e : w = v ↦ hw2 (e ▸ hv₂))]
  · -- Step 4: Pairwise disjointness of open edge interiors
    intro x y x' y' h h' hne
    refine Set.disjoint_left.mpr fun z hz hz' ↦ ?_
    by_cases hp : s(x, y) = s(u, v) <;> by_cases hp' : s(x', y') = s(u, v)
    · exact hne (hp.trans hp'.symm)
    · by_cases h1' : x' ∈ S₁ ∧ y' ∈ S₁
      · linarith [(hγ_im_pair h hp hz).1, hγ_im_S₁ h' hp' h1' hz']
      · linarith [(hγ_im_pair h hp hz).1, hγ_im_S₂ h' hp' h1' hz']
    · by_cases h1 : x ∈ S₁ ∧ y ∈ S₁
      · linarith [hγ_im_S₁ h hp h1 hz, (hγ_im_pair h' hp' hz').1]
      · linarith [hγ_im_S₂ h hp h1 hz, (hγ_im_pair h' hp' hz').1]
    · by_cases h1 : x ∈ S₁ ∧ y ∈ S₁ <;> by_cases h1' : x' ∈ S₁ ∧ y' ∈ S₁
      · rw [hγ_S₁ h hp h1, _root_.Path.cast_coe] at hz
        rw [hγ_S₁ h' hp' h1', _root_.Path.cast_coe] at hz'
        exact Set.disjoint_left.mp
          (hCD₁.isPlanarDrawing.disjoint_image_Ioo _ _ (sym2_subtype_ne_of_val_ne hne)) hz hz'
      · linarith [hγ_im_S₁ h hp h1 hz, hγ_im_S₂ h' hp' h1' hz']
      · linarith [hγ_im_S₂ h hp h1 hz, hγ_im_S₁ h' hp' h1' hz']
      · rw [hγ_S₂ h hp h1 ((hadj_split h).resolve_left h1), _root_.Path.cast_coe] at hz
        rw [hγ_S₂ h' hp' h1' ((hadj_split h').resolve_left h1'), _root_.Path.cast_coe] at hz'
        exact Set.disjoint_left.mp
          (hCD₂.isPlanarDrawing.disjoint_image_Ioo _ _ (sym2_subtype_ne_of_val_ne hne)) hz hz'
  · -- Step 5: Containment of edge ranges in the closed unit disc
    rintro x y h _ ⟨t, rfl⟩
    by_cases hp : s(x, y) = s(u, v)
    · rw [hγ_pair h hp]; exact segment_mem_closedBall (hν_cb x) (hν_cb y) t
    · by_cases h1 : x ∈ S₁ ∧ y ∈ S₁
      · rw [hγ_S₁ h hp h1, _root_.Path.cast_coe]
        exact hCD₁.range_subset_closedBall _ (mem_range_self t)
      · rw [hγ_S₂ h hp h1 ((hadj_split h).resolve_left h1), _root_.Path.cast_coe]
        exact hCD₂.range_subset_closedBall _ (mem_range_self t)

private lemma glue_boundary_map {V : Type*} {S₁ S₂ : Set V} {u v : V}
    {B₁ : List S₁} {B₂ : List S₂} {L₁ L₂ : List V}
    (hB₁_val : B₁.map Subtype.val = [u] ++ L₁ ++ [v])
    (hB₂_val : B₂.map Subtype.val = [v] ++ L₂ ++ [u])
    {ν : V → ℂ} {ν₁ : S₁ → ℂ} {ν₂ : S₂ → ℂ}
    (hν_S₁ : ∀ {x : V} (hx : x ∈ S₁), ν x = ν₁ ⟨x, hx⟩)
    (hν_S₂ : ∀ {x : V} (hx : x ∈ S₂), ν x = ν₂ ⟨x, hx⟩)
    (hmap₁ : B₁.map ν₁ = (List.ofFn (fun i : Fin (L₁.length + 2) ↦
      Circle.exp (semicircleAngle 0 L₁.length i))).map (fun z : Circle ↦ (z : ℂ)))
    (hmap₂ : B₂.map ν₂ = (List.ofFn (fun i : Fin (L₂.length + 2) ↦
      Circle.exp (semicircleAngle Real.pi L₂.length i))).map (fun z : Circle ↦ (z : ℂ))) :
    ([u] ++ L₁ ++ [v] ++ L₂).map ν =
      (List.ofFn (fun i : Fin (L₁.length + L₂.length + 2) ↦
        Circle.exp (twoSemicircleAngle 0 L₁.length L₂.length i))).map
        (fun z : Circle ↦ (z : ℂ)) := by
  have hlen₁ : B₁.length = L₁.length + 2 := by
    have h := congrArg List.length hB₁_val
    simp only [List.length_map, List.length_append, List.length_cons, List.length_nil] at h
    omega
  have hlen₂ : B₂.length = L₂.length + 2 := by
    have h := congrArg List.length hB₂_val
    simp only [List.length_map, List.length_append, List.length_cons, List.length_nil] at h
    omega
  have hlen_all : ([u] ++ L₁ ++ [v] ++ L₂).length = L₁.length + L₂.length + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  refine List.ext_getElem (by simp only [List.length_map, List.length_ofFn, hlen_all])
    fun i hi₁ hi₂ ↦ ?_
  have hi_raw : i < ([u] ++ L₁ ++ [v] ++ L₂).length := by simpa using hi₁
  have : i < L₁.length + L₂.length + 2 := hlen_all ▸ hi_raw
  simp only [List.getElem_map, List.getElem_ofFn]
  by_cases hi1 : i < L₁.length + 2
  · have hB_eq : ([u] ++ L₁ ++ [v] ++ L₂)[i]'hi_raw = ([u] ++ L₁ ++ [v])[i]'(by simp; omega) :=
      List.getElem_append_left _
    have hval := list_map_getElem_eq hB₁_val (i := i) (hlen₁ ▸ hi1) (by simp; omega)
    rw [hB_eq, ← hval, hν_S₁ (B₁[i]'(hlen₁ ▸ hi1)).2,
      list_map_getElem_ofFn_map hmap₁ (hlen₁ ▸ hi1) hi1, twoSemicircleAngle_eq_left hi1]
  · let j := i - (L₁.length + 1)
    have hj_lt : j < L₂.length + 2 := by omega
    have h1 : ([u] ++ L₁ ++ [v] ++ L₂)[i]'hi_raw = L₂[i - (L₁.length + 2)]'(by omega) := by
      rw [List.getElem_append_right (by simp; omega)]; congr 1; simp
    have h2 : ([v] ++ L₂ ++ [u])[j]'(by simp; omega) = L₂[j - 1]'(by omega) := by
      rw [List.getElem_append_left (by simp; omega)]
      rcases Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega) with ⟨j', hj'⟩; simp [hj']
    have hB_eq : ([u] ++ L₁ ++ [v] ++ L₂)[i]'hi_raw = ([v] ++ L₂ ++ [u])[j]'(by simp; omega) := by
      rw [h1, h2]; congr 1
    have hval := list_map_getElem_eq hB₂_val (i := j) (hlen₂ ▸ hj_lt) (by simp; omega)
    rw [hB_eq, ← hval, hν_S₂ (B₂[j]'(hlen₂ ▸ hj_lt)).2,
      list_map_getElem_ofFn_map hmap₂ (hlen₂ ▸ hj_lt) hj_lt]
    simp [twoSemicircleAngle, show ¬ (i < L₁.length + 1) by omega, j]

/-- **Two-chart gluing along a boundary pair `(u, v)`**: suppose `V = S₁ ∪ S₂` with
`u, v ∈ S₁ ∩ S₂` and `S₁ ∩ S₂ ⊆ {u, v}`, every edge of `G` has both endpoints in `S₁` or both in
`S₂`, `(G.deleteEdges {s(u, v)}).induce S₁` admits a closed-disc drawing with boundary
`[u] ++ L₁ ++ [v]` (mapped by `Subtype.val`), and `(G.deleteEdges {s(u, v)}).induce S₂` admits a
closed-disc drawing with boundary `[v] ++ L₂ ++ [u]`. Then `G` admits a closed-disc drawing with
boundary `[u] ++ L₁ ++ [v] ++ L₂` (even if `G` also contains the chord `u ~ v`). -/
theorem HasBoundaryDiscDrawing.glue_two_halves {V : Type*} {G : SimpleGraph V}
    {S₁ S₂ : Set V} {u v : V}
    (hcov : ∀ x : V, x ∈ S₁ ∨ x ∈ S₂)
    (hu₁ : u ∈ S₁) (hv₁ : v ∈ S₁) (hu₂ : u ∈ S₂) (hv₂ : v ∈ S₂)
    (hinter : ∀ x : V, x ∈ S₁ → x ∈ S₂ → x = u ∨ x = v)
    (hadj_split : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ S₁ ∧ y ∈ S₁) ∨ (x ∈ S₂ ∧ y ∈ S₂))
    {B₁ : List S₁} {B₂ : List S₂} {L₁ L₂ : List V}
    (hB₁_val : B₁.map Subtype.val = [u] ++ L₁ ++ [v])
    (hB₂_val : B₂.map Subtype.val = [v] ++ L₂ ++ [u])
    (hD₁ : HasBoundaryDiscDrawing ((G.deleteEdges {s(u, v)}).induce S₁) B₁)
    (hD₂ : HasBoundaryDiscDrawing ((G.deleteEdges {s(u, v)}).induce S₂) B₂) :
    HasBoundaryDiscDrawing G ([u] ++ L₁ ++ [v] ++ L₂) := by
  classical
  -- Step 1: Place upper and lower half-disc drawings on the upper and lower semicircles
  obtain ⟨Ψ₁, hΨ₁_maps, -, hΨ₁_fix_sph, hΨ₁_ball⟩ := Circle.exists_homeomorph_upperHalfDisc
  obtain ⟨ν₁, γ₁, hCD₁, hmap₁, hν₁_u', hν₁_v', him_pos₁, hint_e₁⟩ :=
    exists_semicircle_drawing (base := 0) (P := fun w ↦ 0 < w.im) hu₁ hv₁ hB₁_val hD₁ hΨ₁_maps
      (fun i ↦ hΨ₁_fix_sph _ (Circle.exp _).2 <| by
        rw [circle_exp_im]; have hm := semicircleAngle_mem_Icc 0 L₁.length i
        exact Real.sin_nonneg_of_nonneg_of_le_pi hm.1 (by linarith [hm.2]))
      hΨ₁_ball
      (fun i hi0 hik ↦ by
        rw [circle_exp_im]; have hm := semicircleAngle_mem_Ioo 0 L₁.length hi0 hik
        exact Real.sin_pos_of_pos_of_lt_pi hm.1 (by linarith [hm.2]))
  obtain ⟨Ψ₂, hΨ₂_maps, -, hΨ₂_fix_sph, hΨ₂_ball⟩ := Circle.exists_homeomorph_lowerHalfDisc
  obtain ⟨ν₂, γ₂, hCD₂, hmap₂, hν₂_v', hν₂_u', him_neg₂', hint_e₂⟩ :=
    exists_semicircle_drawing (base := Real.pi) (P := fun w ↦ w.im < 0) hv₂ hu₂ hB₂_val hD₂
      hΨ₂_maps
      (fun i ↦ hΨ₂_fix_sph _ (Circle.exp _).2 <| by
        rw [circle_exp_im, ← neg_nonneg, ← Real.sin_sub_pi]
        have hm := semicircleAngle_mem_Icc Real.pi L₂.length i
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hm.1]) (by linarith [hm.2]))
      hΨ₂_ball
      (fun i hi0 hik ↦ by
        rw [circle_exp_im, ← neg_pos, ← Real.sin_sub_pi]
        have hm := semicircleAngle_mem_Ioo Real.pi L₂.length hi0 hik
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hm.1]) (by linarith [hm.2]))
  -- Step 2: Glue vertex placements across `S₁ ∪ S₂` and establish injectivity
  have him_neg₂ : ∀ x : S₂, (x : V) ≠ u → (x : V) ≠ v → (ν₂ x).im < 0 :=
    fun x hxu hxv ↦ him_neg₂' x hxv hxu
  have hν₁_u : ν₁ ⟨u, hu₁⟩ = 1 := by simpa using hν₁_u'
  have hν₁_v : ν₁ ⟨v, hv₁⟩ = -1 := by simpa [circle_exp_pi_coe] using hν₁_v'
  have hν₂_v : ν₂ ⟨v, hv₂⟩ = -1 := by simpa [circle_exp_pi_coe] using hν₂_v'
  have hν₂_u : ν₂ ⟨u, hu₂⟩ = 1 := by rw [hν₂_u', ← two_mul, Circle.exp_two_pi]; rfl
  let ν : V → ℂ := fun x ↦
    if hx1 : x ∈ S₁ then ν₁ ⟨x, hx1⟩ else ν₂ ⟨x, (hcov x).resolve_left hx1⟩
  have hν_S₁ {x : V} (hx1 : x ∈ S₁) : ν x = ν₁ ⟨x, hx1⟩ := by simp [ν, hx1]
  have hν_u : ν u = 1 := (hν_S₁ hu₁).trans hν₁_u
  have hν_v : ν v = -1 := (hν_S₁ hv₁).trans hν₁_v
  have hν_S₂ {x : V} (hx2 : x ∈ S₂) : ν x = ν₂ ⟨x, hx2⟩ := by
    by_cases hx1 : x ∈ S₁
    · rcases hinter x hx1 hx2 with rfl | rfl
      · rw [hν_u, hν₂_u]
      · rw [hν_v, hν₂_v]
    · simp [ν, hx1]
  have hν_inj : Injective ν :=
    glue_vertex_injective hcov hu₁ hv₁ hν_S₁ hν_S₂ hν_u hν_v
      hCD₁.isPlanarDrawing.injective_vertex hCD₂.isPlanarDrawing.injective_vertex
      him_pos₁ him_neg₂
  -- Step 3: Assemble the glued closed-disc drawing and verify the cyclic boundary map
  obtain ⟨γ, hCD⟩ := glue_isClosedDiscDrawing hcov hu₁ hv₁ hu₂ hv₂ hadj_split hCD₁ hCD₂
    hν_S₁ hν_S₂ hν_u hν_v hν_inj him_pos₁ him_neg₂ hint_e₁ hint_e₂
  exact hasBoundaryDiscDrawing_iff.mpr ⟨ν, γ, isBoundaryDiscDrawing_iff.mpr
    ⟨hCD, _, twoSemicircleAngle_isStrictCyclicList 0 L₁.length L₂.length,
      glue_boundary_map hB₁_val hB₂_val hν_S₁ hν_S₂ hmap₁ hmap₂⟩⟩

/-! ### Boundary-fan insertion helpers and main theorem -/

private lemma exists_leftHalfDisc_fan_base {V : Type*} {M R : List V} {a v b : V}
    {H : SimpleGraph {x : V // x ∉ M}} {B₀ : List {x : V // x ∉ M}}
    (haS : a ∉ M) (hvS : v ∉ M) (hbS : b ∉ M)
    (hB₀_val : B₀.map Subtype.val = [a, v, b] ++ R) (hD₀ : HasBoundaryDiscDrawing H B₀) :
    ∃ (ν₀ : {x : V // x ∉ M} → ℂ)
      (γ₀ : ∀ ⦃x y : {x : V // x ∉ M}⦄, H.Adj x y → _root_.Path (ν₀ x) (ν₀ y)),
      IsClosedDiscDrawing H ν₀ γ₀ ∧
      ν₀ ⟨a, haS⟩ = -Complex.I ∧ ν₀ ⟨v, hvS⟩ = 0 ∧ ν₀ ⟨b, hbS⟩ = Complex.I ∧
      (∀ (j : ℕ) (hj : j < R.length) (hjB : j + 3 < B₀.length),
        ν₀ B₀[j + 3] =
          (Circle.exp (semicircleAngle (Real.pi / 2) R.length ⟨j + 1, by omega⟩) : ℂ)) ∧
      (∀ x : {x : V // x ∉ M}, (x : V) ≠ a → (x : V) ≠ v → (x : V) ≠ b → (ν₀ x).re < 0) ∧
      ∀ ⦃x y : {x : V // x ∉ M}⦄ (h : H.Adj x y) ⦃z : ℂ⦄,
        z ∈ γ₀ h '' Ioo (0 : unitInterval) 1 → z.re < 0 := by
  have hlen₀ : B₀.length = R.length + 3 := by
    have h := congrArg List.length hB₀_val; simp at h; omega
  obtain ⟨Ψ, hΨ_maps, hΨ_one, hΨ_fix_left, hΨ_ball⟩ := Circle.exists_homeomorph_leftHalfDisc
  obtain ⟨ν₀, γ₀, hCD₀, hmap₀, hint_v₀, hint_e₀⟩ := isClosedDiscDrawing_interiorize_compose
    (P := fun w ↦ w.re < 0) hD₀ (leftFanBaseAngle_isStrictCyclicList R.length)
    (hlen₀.trans List.length_ofFn.symm) hΨ_maps hΨ_ball
  have hν₀_get (i : ℕ) (hi : i < R.length + 3) :
      ν₀ (B₀[i]'(hlen₀ ▸ hi)) = Ψ (Circle.exp (leftFanBaseAngle R.length ⟨i, hi⟩) : ℂ) :=
    list_map_getElem_ofFn_map hmap₀ (hlen₀ ▸ hi) hi
  have hν₀_get_ne1 {i : ℕ} (hi : i < R.length + 3) (hi1 : i ≠ 1) :
      ν₀ (B₀[i]'(hlen₀ ▸ hi)) = (Circle.exp (leftFanBaseAngle R.length ⟨i, hi⟩) : ℂ) := by
    rw [hν₀_get i hi]; exact hΨ_fix_left _ (Circle.exp _).2 (leftFanBaseAngle_re_nonpos hi1)
  have hB₀_get (i : ℕ) (hi : i < R.length + 3) :
      (B₀[i]'(hlen₀ ▸ hi) : V) = ([a, v, b] ++ R)[i]'(by simp; omega) :=
    list_map_getElem_eq hB₀_val (hlen₀ ▸ hi) (by simp; omega)
  have hB₀_a : (⟨a, haS⟩ : {x : V // x ∉ M}) = B₀[0]'(by omega) :=
    Subtype.ext (by simpa using (hB₀_get 0 (by omega)).symm)
  have hB₀_v : (⟨v, hvS⟩ : {x : V // x ∉ M}) = B₀[1]'(by omega) :=
    Subtype.ext (by simpa using (hB₀_get 1 (by omega)).symm)
  have hB₀_b : (⟨b, hbS⟩ : {x : V // x ∉ M}) = B₀[2]'(by omega) :=
    Subtype.ext (by simpa using (hB₀_get 2 (by omega)).symm)
  refine ⟨ν₀, γ₀, hCD₀, ?_, ?_, ?_, ?_, ?_, hint_e₀⟩
  · rw [hB₀_a, hν₀_get_ne1 (by omega) Nat.zero_ne_one]; simp [leftFanBaseAngle]
  · rw [hB₀_v, hν₀_get 1 (by omega)]; simpa [leftFanBaseAngle] using hΨ_one
  · rw [hB₀_b, hν₀_get_ne1 (by omega) (by omega)]
    simp [leftFanBaseAngle, semicircleAngle_zero]
  · intro j hj _
    rw [hν₀_get_ne1 (by omega) (by omega), show leftFanBaseAngle R.length ⟨j + 3, by omega⟩ =
      semicircleAngle (Real.pi / 2) R.length ⟨j + 1, by omega⟩ by simp [leftFanBaseAngle]]
  · intro x hxa hxv hxb
    by_cases hxB : x ∈ B₀
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxB
      have hi_lt : i < R.length + 3 := hlen₀ ▸ hi
      have hi0 : i ≠ 0 := fun h ↦ by subst h; exact hxa (congrArg Subtype.val hB₀_a.symm)
      have hi1 : i ≠ 1 := fun h ↦ by subst h; exact hxv (congrArg Subtype.val hB₀_v.symm)
      have hi2 : i ≠ 2 := fun h ↦ by subst h; exact hxb (congrArg Subtype.val hB₀_b.symm)
      rw [hν₀_get_ne1 hi_lt hi1]; exact leftFanBaseAngle_re_neg (by dsimp; omega)
    · exact hint_v₀ x hxB

private lemma fan_ray_mem_Ioo_repr {V : Type*} {ν : V → ℂ} {v x y w : V} {z : ℂ}
    (hν_v : ν v = 0) (hw_pair : x = v ∧ y = w ∨ x = w ∧ y = v)
    (hz : z ∈ _root_.Path.segment (ν x) (ν y) '' Ioo (0 : unitInterval) 1)
    (hw_sph : ν w ∈ Metric.sphere (0 : ℂ) 1) (hw_re : 0 ≤ (ν w).re) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ z = r • ν w ∧ ‖z‖ = r ∧ 0 ≤ z.re := by
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨r, hr0, hr1, hseg⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      _root_.Path.segment (ν x) (ν y) t = r • ν w := by
    rcases hw_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(t : ℝ), ht.1, ht.2, by
        rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, hν_v, smul_zero, zero_add]⟩
    · exact ⟨1 - (t : ℝ), sub_pos.mpr ht.2, sub_lt_self 1 ht.1, by
        rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, hν_v, smul_zero, add_zero]⟩
  refine ⟨r, hr0, hr1, hseg, ?_, ?_⟩
  · rw [hseg, norm_smul, norm_eq_of_mem_sphere ⟨ν w, hw_sph⟩, mul_one, Real.norm_of_nonneg hr0.le]
  · rw [hseg, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact mul_nonneg hr0.le hw_re

private lemma fan_vertex_injective {V : Type*} [DecidableEq V] {M : List V} {a v b : V}
    {ν : V → ℂ} {ν₀ : {x : V // x ∉ M} → ℂ}
    (hν_M : ∀ {x : V} (hx : x ∈ M),
      ν x = (Circle.exp (semicircleAngle (-(Real.pi / 2)) M.length
        ⟨M.idxOf x + 1, by have := List.idxOf_lt_length_iff.mpr hx; omega⟩) : ℂ))
    (hν_M_re_pos : ∀ {x : V}, x ∈ M → 0 < (ν x).re)
    (hν_S : ∀ {x : V} (hx : x ∉ M), ν x = ν₀ ⟨x, hx⟩)
    (hν_a : ν a = -Complex.I) (hν_v : ν v = 0) (hν_b : ν b = Complex.I)
    (hν₀_inj : Injective ν₀)
    (hν₀_re_neg : ∀ x : {x : V // x ∉ M}, (x : V) ≠ a → (x : V) ≠ v → (x : V) ≠ b → (ν₀ x).re < 0) :
    Injective ν := by
  have hre_nonpos : ∀ {x : V}, x ∉ M → (ν x).re ≤ 0 := fun {x} hxM ↦ by
    by_cases hxa : x = a
    · subst hxa; simp [hν_a]
    · by_cases hxv : x = v
      · subst hxv; simp [hν_v]
      · by_cases hxb : x = b
        · subst hxb; simp [hν_b]
        · rw [hν_S hxM]; exact (hν₀_re_neg ⟨x, hxM⟩ hxa hxv hxb).le
  intro x y hxy
  by_cases hxM : x ∈ M <;> by_cases hyM : y ∈ M
  · rw [hν_M hxM, hν_M hyM] at hxy
    have hfin := (semicircleAngle_strictMono (-(Real.pi / 2)) M.length).injective
      (Circle.exp_injOn_Ico (by linarith [Real.two_pi_pos])
        (semicircleAngle_mem_Ico (-(Real.pi / 2)) M.length _)
        (semicircleAngle_mem_Ico (-(Real.pi / 2)) M.length _) (Subtype.ext hxy))
    have hidx : M.idxOf x = M.idxOf y := by
      have := congrArg Fin.val hfin; dsimp at this; omega
    rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hxM),
      ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hyM)]
    congr 1
  · linarith [hν_M_re_pos hxM, hre_nonpos hyM, congrArg Complex.re hxy]
  · linarith [hre_nonpos hxM, hν_M_re_pos hyM, congrArg Complex.re hxy]
  · rw [hν_S hxM, hν_S hyM] at hxy; exact congrArg Subtype.val (hν₀_inj hxy)

private lemma fan_isClosedDiscDrawing {V : Type*} {G : SimpleGraph V} {a v b : V} {M : List V}
    (hM_deg : ∀ m ∈ M, ∀ w : V, G.Adj m w → w = v)
    {ν : V → ℂ} {ν₀ : {x : V // x ∉ M} → ℂ}
    {γ₀ : ∀ ⦃x y : {x : V // x ∉ M}⦄,
      ((G.deleteEdges ({s(a, v), s(b, v)} : Set (Sym2 V))).induce {x : V | x ∉ M}).Adj x y →
        _root_.Path (ν₀ x) (ν₀ y)}
    (hCD₀ : IsClosedDiscDrawing
      ((G.deleteEdges ({s(a, v), s(b, v)} : Set (Sym2 V))).induce {x : V | x ∉ M}) ν₀ γ₀)
    (hν_S : ∀ {x : V} (hx : x ∉ M), ν x = ν₀ ⟨x, hx⟩)
    (hν_a : ν a = -Complex.I) (hν_v : ν v = 0) (hν_b : ν b = Complex.I)
    (hν_M_sph : ∀ {x : V}, x ∈ M → ν x ∈ Metric.sphere (0 : ℂ) 1)
    (hν_M_re_pos : ∀ {x : V}, x ∈ M → 0 < (ν x).re) (hν_inj : Injective ν)
    (hν₀_re_neg : ∀ x : {x : V // x ∉ M}, (x : V) ≠ a → (x : V) ≠ v → (x : V) ≠ b → (ν₀ x).re < 0)
    (hγ₀_re_neg : ∀ ⦃x y : {x : V // x ∉ M}⦄
      (h : ((G.deleteEdges ({s(a, v), s(b, v)} : Set (Sym2 V))).induce {x : V | x ∉ M}).Adj x y)
      ⦃z : ℂ⦄, z ∈ γ₀ h '' Ioo (0 : unitInterval) 1 → z.re < 0) :
    ∃ γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y), IsClosedDiscDrawing G ν γ := by
  classical
  let isFan (x y : V) : Prop := x ∈ M ∨ y ∈ M ∨ s(x, y) = s(a, v) ∨ s(x, y) = s(b, v)
  have hisFan_symm {x y : V} : isFan x y ↔ isFan y x := by
    dsimp only [isFan]; rw [Sym2.eq_swap]; tauto
  have hadj_H₀ {x y : V} (h : G.Adj x y) (hf : ¬ isFan x y) :
      ((G.deleteEdges ({s(a, v), s(b, v)} : Set (Sym2 V))).induce {x : V | x ∉ M}).Adj
        ⟨x, fun hm ↦ hf (Or.inl hm)⟩ ⟨y, fun hm ↦ hf (Or.inr (Or.inl hm))⟩ := by
    change (G.deleteEdges ({s(a, v), s(b, v)} : Set (Sym2 V))).Adj x y
    rw [deleteEdges_adj]; refine ⟨h, fun hmem ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hmem with h1 | h2
    · exact hf (Or.inr (Or.inr (Or.inl h1)))
    · exact hf (Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.mp h2))))
  let γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y) := fun x y h ↦
    if hf : isFan x y then _root_.Path.segment (ν x) (ν y)
    else (γ₀ (hadj_H₀ h hf)).cast
      (hν_S fun hm ↦ hf (Or.inl hm)) (hν_S fun hm ↦ hf (Or.inr (Or.inl hm)))
  have hγ_fan {x y : V} (h : G.Adj x y) (hf : isFan x y) :
      γ h = _root_.Path.segment (ν x) (ν y) := dite_eq_left hf
  have hγ_nonfan {x y : V} (h : G.Adj x y) (hf : ¬ isFan x y) :
      γ h = (γ₀ (hadj_H₀ h hf)).cast
        (hν_S fun hm ↦ hf (Or.inl hm)) (hν_S fun hm ↦ hf (Or.inr (Or.inl hm))) := dite_eq_right hf
  have hfan_end {x y : V} (h : G.Adj x y) (hf : isFan x y) :
      ∃ w : V, (x = v ∧ y = w ∨ x = w ∧ y = v) ∧
        ν w ∈ Metric.sphere (0 : ℂ) 1 ∧ 0 ≤ (ν w).re := by
    rcases hf with hxM | hyM | hav | hbv
    · exact ⟨x, Or.inr ⟨rfl, hM_deg x hxM y h⟩, hν_M_sph hxM, (hν_M_re_pos hxM).le⟩
    · exact ⟨y, Or.inl ⟨hM_deg y hyM x h.symm, rfl⟩, hν_M_sph hyM, (hν_M_re_pos hyM).le⟩
    · exact ⟨a, (Sym2.eq_iff.mp hav).symm, by simp [hν_a], by simp [hν_a]⟩
    · exact ⟨b, (Sym2.eq_iff.mp hbv).symm, by simp [hν_b], by simp [hν_b]⟩
  have hfan_re_nonneg {x y : V} (h : G.Adj x y) (hf : isFan x y) {z : ℂ}
      (hz : z ∈ γ h '' Ioo (0 : unitInterval) 1) : 0 ≤ z.re := by
    rw [hγ_fan h hf] at hz
    obtain ⟨w, hw_pair, hw_sph, hw_re⟩ := hfan_end h hf
    exact (fan_ray_mem_Ioo_repr hν_v hw_pair hz hw_sph hw_re).choose_spec.2.2.2.2
  have hν_cb : ∀ x : V, ν x ∈ Metric.closedBall (0 : ℂ) 1 := fun x ↦ by
    by_cases hxM : x ∈ M
    · exact Metric.sphere_subset_closedBall (hν_M_sph hxM)
    · rw [hν_S hxM]; exact hCD₀.vertex_mem_closedBall _
  refine ⟨γ, isClosedDiscDrawing_iff.mpr ⟨isPlanarDrawing_iff.mpr ⟨hν_inj, ?_, ?_, ?_, ?_⟩,
    hν_cb, ?_⟩⟩
  · -- Step 1: Injectivity of each edge path
    intro x y h
    by_cases hf : isFan x y
    · rw [hγ_fan h hf]; exact _root_.Path.segment_injective_of_ne (hν_inj.ne h.ne)
    · rw [hγ_nonfan h hf, _root_.Path.injective_cast_iff]
      exact hCD₀.isPlanarDrawing.injective_arc _
  · -- Step 2: Reversal symmetry of edge ranges
    intro x y h
    by_cases hf : isFan x y
    · rw [hγ_fan h hf, hγ_fan h.symm (hisFan_symm.mp hf),
        ← _root_.Path.segment_symm, _root_.Path.symm_range]
    · have hf' : ¬ isFan y x := fun h' ↦ hf (hisFan_symm.mpr h')
      rw [hγ_nonfan h hf, hγ_nonfan h.symm hf', _root_.Path.cast_coe, _root_.Path.cast_coe]
      exact hCD₀.isPlanarDrawing.range_symm _
  · -- Step 3: No vertex lies on any open edge interior
    intro x y h u hmem
    by_cases hf : isFan x y
    · rw [hγ_fan h hf] at hmem
      obtain ⟨w, hw_pair, hw_sph, hw_re⟩ := hfan_end h hf
      obtain ⟨r, hr0, hr1, -, hnorm, hre⟩ := fan_ray_mem_Ioo_repr hν_v hw_pair hmem hw_sph hw_re
      by_cases huM : u ∈ M
      · linarith [mem_sphere_zero_iff_norm.mp (hν_M_sph huM)]
      · by_cases hua : u = a
        · subst hua; rw [hν_a] at hnorm; simp at hnorm; linarith
        · by_cases huv : u = v
          · subst huv; rw [hν_v] at hnorm; simp at hnorm; linarith
          · by_cases hub : u = b
            · subst hub; rw [hν_b] at hnorm; simp at hnorm; linarith
            · linarith [hν_S huM ▸ hν₀_re_neg ⟨u, huM⟩ hua huv hub]
    · rw [hγ_nonfan h hf, _root_.Path.cast_coe] at hmem
      by_cases huM : u ∈ M
      · linarith [hν_M_re_pos huM, hγ₀_re_neg _ hmem]
      · rw [hν_S huM] at hmem
        exact hCD₀.isPlanarDrawing.vertex_notMem_image_Ioo _ ⟨u, huM⟩ hmem
  · -- Step 4: Pairwise disjointness of open edge interiors
    intro x y x' y' h h' hne
    refine Set.disjoint_left.mpr fun z hz hz' ↦ ?_
    by_cases hf : isFan x y <;> by_cases hf' : isFan x' y'
    · rw [hγ_fan h hf] at hz; rw [hγ_fan h' hf'] at hz'
      obtain ⟨w, hw_pair, hw_sph, hw_re⟩ := hfan_end h hf
      obtain ⟨w', hw_pair', hw_sph', hw_re'⟩ := hfan_end h' hf'
      obtain ⟨r, hr0, -, hzr, hnorm, -⟩ := fan_ray_mem_Ioo_repr hν_v hw_pair hz hw_sph hw_re
      obtain ⟨r', -, -, hzr', hnorm', -⟩ := fan_ray_mem_Ioo_repr hν_v hw_pair' hz' hw_sph' hw_re'
      obtain rfl : r = r' := hnorm.symm.trans hnorm'
      obtain rfl : w = w' := hν_inj ((smul_right_inj hr0.ne').mp (hzr.symm.trans hzr'))
      apply hne
      rcases hw_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hw_pair' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap]
    · rw [hγ_nonfan h' hf', _root_.Path.cast_coe] at hz'
      linarith [hfan_re_nonneg h hf hz, hγ₀_re_neg _ hz']
    · rw [hγ_nonfan h hf, _root_.Path.cast_coe] at hz
      linarith [hfan_re_nonneg h' hf' hz', hγ₀_re_neg _ hz]
    · rw [hγ_nonfan h hf, _root_.Path.cast_coe] at hz
      rw [hγ_nonfan h' hf', _root_.Path.cast_coe] at hz'
      exact Set.disjoint_left.mp
        (hCD₀.isPlanarDrawing.disjoint_image_Ioo _ _ (sym2_subtype_ne_of_val_ne hne)) hz hz'
  · -- Step 5: Containment of edge ranges in the closed unit disc
    rintro x y h _ ⟨t, rfl⟩
    by_cases hf : isFan x y
    · rw [hγ_fan h hf]; exact segment_mem_closedBall (hν_cb x) (hν_cb y) t
    · rw [hγ_nonfan h hf, _root_.Path.cast_coe]
      exact hCD₀.range_subset_closedBall _ (mem_range_self t)

private lemma fan_boundary_map {V : Type*} [DecidableEq V] {a v b : V} {M R : List V}
    (hM_nodup : M.Nodup) {B₀ : List {x : V // x ∉ M}}
    (hB₀_val : B₀.map Subtype.val = [a, v, b] ++ R) {ν : V → ℂ} {ν₀ : {x : V // x ∉ M} → ℂ}
    (hν_M : ∀ {x : V} (hx : x ∈ M),
      ν x = (Circle.exp (semicircleAngle (-(Real.pi / 2)) M.length
        ⟨M.idxOf x + 1, by have := List.idxOf_lt_length_iff.mpr hx; omega⟩) : ℂ))
    (hν_S : ∀ {x : V} (hx : x ∉ M), ν x = ν₀ ⟨x, hx⟩)
    (hν_a : ν a = -Complex.I) (hν_b : ν b = Complex.I)
    (hν₀_R : ∀ (j : ℕ) (hj : j < R.length) (hjB : j + 3 < B₀.length),
      ν₀ B₀[j + 3] =
        (Circle.exp (semicircleAngle (Real.pi / 2) R.length ⟨j + 1, by omega⟩) : ℂ)) :
    ([a] ++ M ++ [b] ++ R).map ν =
      (List.ofFn (fun i : Fin (M.length + R.length + 2) ↦
        Circle.exp (twoSemicircleAngle (-(Real.pi / 2)) M.length R.length i))).map
        (fun z : Circle ↦ (z : ℂ)) := by
  have hlen₀ : B₀.length = R.length + 3 := by
    have h := congrArg List.length hB₀_val
    simp only [List.length_map, List.length_append, List.length_cons, List.length_nil] at h
    omega
  have hlen_fan : ([a] ++ M ++ [b] ++ R).length = M.length + R.length + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  refine List.ext_getElem (by simp only [List.length_map, List.length_ofFn, hlen_fan])
    fun i hi₁ hi₂ ↦ ?_
  have hi_raw : i < ([a] ++ M ++ [b] ++ R).length := by simpa using hi₁
  have : i < M.length + R.length + 2 := hlen_fan ▸ hi_raw
  simp only [List.getElem_map, List.getElem_ofFn]
  by_cases hi0 : i = 0
  · subst hi0
    rw [show ([a] ++ M ++ [b] ++ R)[0]'hi_raw = a by simp, hν_a]
    simp [twoSemicircleAngle, semicircleAngle_zero]
  · by_cases him : i < M.length + 1
    · have hB : ([a] ++ M ++ [b] ++ R)[i]'hi_raw = M[i - 1]'(by omega) := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
        rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨k, rfl⟩; simp
      rw [hB, hν_M (List.getElem_mem _)]
      simp only [twoSemicircleAngle, him, dite_true, List.Nodup.idxOf_getElem hM_nodup (i - 1) _]
      rw [show (⟨i - 1 + 1, by omega⟩ : Fin (M.length + 2)) = ⟨i, by omega⟩ by ext; dsimp; omega]
    · by_cases him1 : i = M.length + 1
      · subst him1
        have hB : ([a] ++ M ++ [b] ++ R)[M.length + 1]'hi_raw = b := by
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
        rw [hB, hν_b]
        simp only [twoSemicircleAngle, lt_irrefl, dite_false]
        rw [show (⟨M.length + 1 - (M.length + 1), by omega⟩ : Fin (R.length + 2)) = 0 by
            ext; simp, semicircleAngle_zero, show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring]
        simp
      · let j := i - (M.length + 2)
        have hj : j < R.length := by omega
        have hB_R : ([a] ++ M ++ [b] ++ R)[i]'hi_raw = R[j]'hj := by
          rw [List.getElem_append_right (by simp; omega)]; congr 1; simp [j]
        have hB₀_R : (B₀[j + 3]'(by omega) : V) = R[j]'hj := by
          simpa using list_map_getElem_eq hB₀_val (i := j + 3) (by omega) (by simp; omega)
        rw [hB_R, ← hB₀_R, hν_S (B₀[j + 3]'(by omega)).2, hν₀_R j hj (by omega)]
        simp only [twoSemicircleAngle, him, dite_false]
        rw [show (⟨i - (M.length + 1), by omega⟩ : Fin (R.length + 2)) = ⟨j + 1, by omega⟩ by
            ext; dsimp [j]; omega, show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring]

/-- **Boundary-fan insertion**: suppose `M : List V` is nodup and every `m ∈ M` has neighbors in
`G` contained in `{v}` (`∀ w, G.Adj m w → w = v`), let `S = {x : V | x ∉ M}`, and suppose
`(G.deleteEdges {s(a, v), s(b, v)}).induce S` admits a closed-disc drawing with boundary `B₀`
satisfying `B₀.map Subtype.val = [a, v, b] ++ R`. Then `G` admits a closed-disc drawing with
boundary `[a] ++ M ++ [b] ++ R`. -/
theorem HasBoundaryDiscDrawing.insert_boundary_fan {V : Type*} {G : SimpleGraph V}
    {a v b : V} {M R : List V} (hM_nodup : M.Nodup)
    (hM_deg : ∀ m ∈ M, ∀ w : V, G.Adj m w → w = v)
    {B₀ : List {x : V // x ∉ M}}
    (hB₀_val : B₀.map Subtype.val = [a, v, b] ++ R)
    (hD₀ : HasBoundaryDiscDrawing
      ((G.deleteEdges ({s(a, v), s(b, v)} : Set (Sym2 V))).induce {x : V | x ∉ M}) B₀) :
    HasBoundaryDiscDrawing G ([a] ++ M ++ [b] ++ R) := by
  classical
  -- Step 1: Squeeze the base drawing into the left half-disc with `v` mapped to `0`
  have hmem_S {x : V} (hx : x ∈ [a, v, b] ++ R) : x ∉ M := by
    obtain ⟨y, -, hy⟩ := List.mem_map.mp (hB₀_val ▸ hx); exact hy ▸ y.2
  have haS : a ∉ M := hmem_S (by simp)
  have hvS : v ∉ M := hmem_S (by simp)
  have hbS : b ∉ M := hmem_S (by simp)
  obtain ⟨ν₀, γ₀, hCD₀, hν₀_a, hν₀_v, hν₀_b, hν₀_R, hν₀_re_neg, hγ₀_re_neg⟩ :=
    exists_leftHalfDisc_fan_base haS hvS hbS hB₀_val hD₀
  -- Step 2: Place `M` in order on the open right semicircle and prove vertex injectivity
  let ν : V → ℂ := fun x ↦
    if hxM : x ∈ M then
      (Circle.exp (semicircleAngle (-(Real.pi / 2)) M.length
        ⟨M.idxOf x + 1, by have := List.idxOf_lt_length_iff.mpr hxM; omega⟩) : ℂ)
    else ν₀ ⟨x, hxM⟩
  have hν_M {x : V} (hxM : x ∈ M) :
      ν x = (Circle.exp (semicircleAngle (-(Real.pi / 2)) M.length
        ⟨M.idxOf x + 1, by have := List.idxOf_lt_length_iff.mpr hxM; omega⟩) : ℂ) := by
    simp [ν, hxM]
  have hν_S {x : V} (hxS : x ∉ M) : ν x = ν₀ ⟨x, hxS⟩ := by simp [ν, hxS]
  have hν_a : ν a = -Complex.I := (hν_S haS).trans hν₀_a
  have hν_v : ν v = 0 := (hν_S hvS).trans hν₀_v
  have hν_b : ν b = Complex.I := (hν_S hbS).trans hν₀_b
  have hν_M_re_pos {x : V} (hxM : x ∈ M) : 0 < (ν x).re := by
    rw [hν_M hxM, circle_exp_re]
    have hlt := List.idxOf_lt_length_iff.mpr hxM
    have hm := semicircleAngle_mem_Ioo (-(Real.pi / 2)) M.length
      (i := ⟨M.idxOf x + 1, by omega⟩) (by dsimp; omega) (by dsimp; omega)
    exact Real.cos_pos_of_mem_Ioo ⟨hm.1, by linarith [hm.2]⟩
  have hν_inj : Injective ν :=
    fan_vertex_injective hν_M hν_M_re_pos hν_S hν_a hν_v hν_b
      hCD₀.isPlanarDrawing.injective_vertex hν₀_re_neg
  -- Step 3: Draw fan edges as radial segments in `{Re ≥ 0}` and verify the cyclic boundary map
  obtain ⟨γ, hCD⟩ := fan_isClosedDiscDrawing hM_deg hCD₀ hν_S hν_a hν_v hν_b
    (fun hxM ↦ by rw [hν_M hxM]; exact (Circle.exp _).2) hν_M_re_pos hν_inj hν₀_re_neg hγ₀_re_neg
  exact hasBoundaryDiscDrawing_iff.mpr ⟨ν, γ, isBoundaryDiscDrawing_iff.mpr
    ⟨hCD, _, twoSemicircleAngle_isStrictCyclicList (-(Real.pi / 2)) M.length R.length,
      fan_boundary_map hM_nodup hB₀_val hν_M hν_S hν_a hν_b hν₀_R⟩⟩

end GluingAndFan

end SimpleGraph

end PaperLib

end
