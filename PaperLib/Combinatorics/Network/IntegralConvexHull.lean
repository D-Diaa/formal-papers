/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Network.Rounding

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.Network.Excess

/-!
# Integral Convex Hull of Single-Commodity Flow Polytopes

Given an explicit finite directed multigraph `Q : V → V → Type v` on a finite vertex type `V`,
a real arrow assignment `x : TauCeti.Assignment Q ℝ`, and an integer excess vector `b : V → ℤ`,
consider the set `Combinatorics.Network.integralRoundingSet x b` of integer-valued assignments
`y : TauCeti.Assignment Q ℝ` having the same excess `b` and lying arrowwise between `⌊x e⌋` and
`⌈x e⌉`. Its real convex hull `Combinatorics.Network.integralRoundingHull x b` is the integral
rounding polytope anchored at `x`.

Whenever `x` itself has integer excess `b` at every vertex, `x` lies in
`Combinatorics.Network.integralRoundingHull x b` and therefore decomposes as an explicit finite
convex combination of bounded integer assignments of excess `b`. In particular, nonnegativity and
integer interval bounds `lo ≤ x ≤ hi` are inherited by every vertex of the decomposition, showing
that every fractional flow in a single-commodity integer-bounded flow polytope lies in the convex
hull of its integer points.

The proof proceeds by strong induction on the number of arrows on which `x` takes a non-integer
value. While at least one fractional arrow exists, integrality of all vertex excesses forces the
fractional support either to contain a self-loop or to have minimum incident degree at least two,
yielding an undirected simple cycle of fractional arrows. Orienting the cycle gives a nonzero
`{-1, 0, 1}`-valued circulation supported on the fractional arrows; shifting `x` to the first
integer breakpoints in both directions strictly reduces the fractional support and expresses `x`
as a convex combination of two shifted assignments.

## Main declarations

* `Combinatorics.Network.integralRoundingSet`,
  `Combinatorics.Network.integralRoundingSet_def`,
  `Combinatorics.Network.mem_integralRoundingSet_iff`,
  `Combinatorics.Network.integralRoundingSet_mono`:
  the set of bounded integer roundings of `x` with excess `b`, its characterization, and
  monotonicity under nested floor-ceiling intervals.
* `Combinatorics.Network.nonneg_of_mem_integralRoundingSet`,
  `Combinatorics.Network.mem_Icc_of_mem_integralRoundingSet`:
  preservation of nonnegativity and integer interval bounds on integral roundings.
* `Combinatorics.Network.integralRoundingHull`,
  `Combinatorics.Network.integralRoundingHull_def`,
  `Combinatorics.Network.mem_integralRoundingHull_iff`,
  `Combinatorics.Network.integralRoundingSet_subset_integralRoundingHull`,
  `Combinatorics.Network.convex_integralRoundingHull`,
  `Combinatorics.Network.excessAt_eq_of_mem_integralRoundingHull`:
  the real convex hull of bounded integral roundings and its basic properties.
* `Combinatorics.Network.mem_convexHull_int_rounding_of_excessAt_eq`,
  `Combinatorics.Network.mem_integralRoundingHull_self_iff`,
  `Combinatorics.Network.exists_convex_comb_int_rounding_of_excessAt_eq`:
  membership of any real assignment with integer excess in its integral rounding hull and explicit
  finite convex combination decomposition into integer assignments.
* `Combinatorics.Network.mem_convexHull_int_rounding_of_nonneg`,
  `Combinatorics.Network.exists_convex_comb_int_rounding_of_nonneg`,
  `Combinatorics.Network.exists_convex_comb_int_rounding_mem_Icc`:
  nonnegative and integer-interval-bounded specializations for flow polytopes.
* `Combinatorics.Network.exists_nontrivial_integralRoundingHull`,
  `Combinatorics.Network.exists_not_mem_integralRoundingHull_nonint_excess`:
  nontrivial positive and negative witnesses on `Fin 2`.
-/

public section

namespace Combinatorics.Network

open Finset

universe u v

/-! ### Integral rounding sets and their convex hulls -/

section RoundingSets

variable {V : Type u} {Q : V → V → Type v} [Fintype V] [∀ x y, Fintype (Q x y)]

/-- The set of real-cast integer arrow assignments with prescribed integer excess `b` that lie
arrowwise between the floor and ceiling of a given real assignment `x`. -/
@[expose]
def integralRoundingSet (x : TauCeti.Assignment Q ℝ) (b : V → ℤ) :
    Set (TauCeti.Assignment Q ℝ) :=
  {y | (∀ v, TauCeti.excessAt y v = (b v : ℝ)) ∧
    ∀ ⦃u v : V⦄ (e : Q u v), ∃ z : ℤ, y e = (z : ℝ) ∧ ⌊x e⌋ ≤ z ∧ z ≤ ⌈x e⌉}

/-- Definitional unfolding of `integralRoundingSet`. -/
theorem integralRoundingSet_def (x : TauCeti.Assignment Q ℝ) (b : V → ℤ) :
    integralRoundingSet x b =
      {y | (∀ v, TauCeti.excessAt y v = (b v : ℝ)) ∧
        ∀ ⦃u v : V⦄ (e : Q u v), ∃ z : ℤ, y e = (z : ℝ) ∧ ⌊x e⌋ ≤ z ∧ z ≤ ⌈x e⌉} :=
  rfl

/-- Membership characterization for `integralRoundingSet`. -/
theorem mem_integralRoundingSet_iff (x : TauCeti.Assignment Q ℝ) (b : V → ℤ)
    (y : TauCeti.Assignment Q ℝ) :
    y ∈ integralRoundingSet x b ↔
      (∀ v, TauCeti.excessAt y v = (b v : ℝ)) ∧
        ∀ ⦃u v : V⦄ (e : Q u v), ∃ z : ℤ, y e = (z : ℝ) ∧ ⌊x e⌋ ≤ z ∧ z ≤ ⌈x e⌉ :=
  Iff.rfl

/-- If every arrow value of `y` lies in the closed interval `[⌊x e⌋, ⌈x e⌉]`, then every
bounded integer rounding of `y` is also a bounded integer rounding of `x`. -/
theorem integralRoundingSet_mono {x y : TauCeti.Assignment Q ℝ} (b : V → ℤ)
    (hxy : ∀ ⦃u v : V⦄ (e : Q u v), (⌊x e⌋ : ℝ) ≤ y e ∧ y e ≤ (⌈x e⌉ : ℝ)) :
    integralRoundingSet y b ⊆ integralRoundingSet x b := by
  intro w hw
  rw [mem_integralRoundingSet_iff] at hw ⊢
  refine ⟨hw.1, fun u v e ↦ ?_⟩
  obtain ⟨z, hz, hlo, hhi⟩ := hw.2 e
  refine ⟨z, hz, ?_, ?_⟩
  · exact (Int.le_floor.mpr (hxy e).1).trans hlo
  · exact hhi.trans (Int.ceil_le.mpr (hxy e).2)

/-- Every bounded integer rounding of a nonnegative assignment is nonnegative. -/
theorem nonneg_of_mem_integralRoundingSet {x : TauCeti.Assignment Q ℝ} {b : V → ℤ}
    (hx0 : 0 ≤ x) {y : TauCeti.Assignment Q ℝ} (hy : y ∈ integralRoundingSet x b) :
    0 ≤ y := by
  intro u v e
  obtain ⟨z, hz, hlo, _⟩ := (mem_integralRoundingSet_iff x b y).1 hy |>.2 e
  have hfloor : (0 : ℤ) ≤ ⌊x e⌋ := Int.floor_nonneg.mpr (hx0 u v e)
  have hz0 : (0 : ℤ) ≤ z := hfloor.trans hlo
  have hz_real : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz0
  simpa [Pi.zero_apply, hz] using hz_real

/-- Bounded integer roundings preserve integer lower and upper bounds respected by `x`. -/
theorem mem_Icc_of_mem_integralRoundingSet {lo hi : TauCeti.Assignment Q ℤ}
    {x : TauCeti.Assignment Q ℝ} {b : V → ℤ}
    (hx : x ∈ Set.Icc (lo.map (Int.castAddHom ℝ)) (hi.map (Int.castAddHom ℝ)))
    {y : TauCeti.Assignment Q ℝ} (hy : y ∈ integralRoundingSet x b) :
    y ∈ Set.Icc (lo.map (Int.castAddHom ℝ)) (hi.map (Int.castAddHom ℝ)) := by
  have hy2 := (mem_integralRoundingSet_iff x b y).1 hy |>.2
  constructor <;> intro u v e
  · obtain ⟨z, hz, hlo, _⟩ := hy2 e
    have hle : lo e ≤ ⌊x e⌋ := Int.le_floor.mpr (by simpa using hx.1 u v e)
    have hlez : lo e ≤ z := hle.trans hlo
    simpa [hz] using (Int.cast_le (R := ℝ)).mpr hlez
  · obtain ⟨z, hz, _, hhi⟩ := hy2 e
    have hle : ⌈x e⌉ ≤ hi e := Int.ceil_le.mpr (by simpa using hx.2 u v e)
    have hzle : z ≤ hi e := hhi.trans hle
    simpa [hz] using (Int.cast_le (R := ℝ)).mpr hzle

/-- The real convex hull of the bounded integer roundings of `x` with prescribed excess `b`. -/
@[expose]
def integralRoundingHull (x : TauCeti.Assignment Q ℝ) (b : V → ℤ) :
    Set (TauCeti.Assignment Q ℝ) :=
  convexHull ℝ (integralRoundingSet x b)

/-- Definitional unfolding of `integralRoundingHull`. -/
theorem integralRoundingHull_def (x : TauCeti.Assignment Q ℝ) (b : V → ℤ) :
    integralRoundingHull x b = convexHull ℝ (integralRoundingSet x b) :=
  rfl

/-- Membership characterization for `integralRoundingHull`. -/
@[simp, grind =]
theorem mem_integralRoundingHull_iff (x : TauCeti.Assignment Q ℝ) (b : V → ℤ)
    (y : TauCeti.Assignment Q ℝ) :
    y ∈ integralRoundingHull x b ↔ y ∈ convexHull ℝ (integralRoundingSet x b) :=
  Iff.rfl

/-- Every bounded integer rounding lies in the integral rounding hull. -/
theorem integralRoundingSet_subset_integralRoundingHull (x : TauCeti.Assignment Q ℝ)
    (b : V → ℤ) :
    integralRoundingSet x b ⊆ integralRoundingHull x b :=
  subset_convexHull ℝ (integralRoundingSet x b)

/-- The integral rounding hull is convex over `ℝ`. -/
theorem convex_integralRoundingHull (x : TauCeti.Assignment Q ℝ) (b : V → ℤ) :
    Convex ℝ (integralRoundingHull x b) :=
  convex_convexHull ℝ (integralRoundingSet x b)

/-- Every element of `integralRoundingHull x b` has excess `b` at every vertex. -/
theorem excessAt_eq_of_mem_integralRoundingHull {x : TauCeti.Assignment Q ℝ} {b : V → ℤ}
    {y : TauCeti.Assignment Q ℝ} (hy : y ∈ integralRoundingHull x b) (v : V) :
    TauCeti.excessAt y v = (b v : ℝ) := by
  let S : Set (TauCeti.Assignment Q ℝ) := {w | ∀ u, TauCeti.excessAt w u = (b u : ℝ)}
  have hS_conv : Convex ℝ S := by
    intro w₁ hw₁ w₂ hw₂ a b₁ _ _ hab u
    have hsmul1 : TauCeti.excessAt (a • w₁) u = a * TauCeti.excessAt w₁ u := by
      simp only [TauCeti.excessAt_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_sub]
    have hsmul2 : TauCeti.excessAt (b₁ • w₂) u = b₁ * TauCeti.excessAt w₂ u := by
      simp only [TauCeti.excessAt_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_sub]
    rw [TauCeti.excessAt_add, hsmul1, hsmul2, hw₁ u, hw₂ u]
    calc
      a * (b u : ℝ) + b₁ * (b u : ℝ) = (a + b₁) * (b u : ℝ) := by ring
      _ = 1 * (b u : ℝ) := by rw [hab]
      _ = (b u : ℝ) := one_mul _
  have hsub : integralRoundingSet x b ⊆ S :=
    fun w hw ↦ (mem_integralRoundingSet_iff x b w).1 hw |>.1
  exact convexHull_min hsub hS_conv hy v

end RoundingSets

/-! ### Cycle circulations on fractional arrow support -/

section CycleCirculation

variable {V : Type u} {Q : V → V → Type v}

private theorem excessAt_smul [Fintype V] [∀ x y, Fintype (Q x y)]
    (c : ℝ) (f : TauCeti.Assignment Q ℝ) (v : V) :
    TauCeti.excessAt (c • f) v = c * TauCeti.excessAt f v := by
  simp only [TauCeti.excessAt_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_sub]

private theorem sum_assignment_apply {ι : Type*} (s : Finset ι)
    (f : ι → TauCeti.Assignment Q ℝ) {u v : V} (e : Q u v) :
    (∑ i ∈ s, f i) e = ∑ i ∈ s, f i e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp only [Finset.sum_insert hi, Pi.add_apply, ih]

private noncomputable def nonIntArrows [Fintype V] [∀ x y, Fintype (Q x y)]
    (x : TauCeti.Assignment Q ℝ) : Finset (Σ u v, Q u v) := by
  classical
  exact Finset.univ.filter fun a : Σ u v, Q u v ↦ (⌊x a.2.2⌋ : ℝ) ≠ x a.2.2

private theorem mem_nonIntArrows_iff [Fintype V] [∀ x y, Fintype (Q x y)]
    (x : TauCeti.Assignment Q ℝ) (a : Σ u v, Q u v) :
    a ∈ nonIntArrows x ↔ (⌊x a.2.2⌋ : ℝ) ≠ x a.2.2 := by
  rw [nonIntArrows, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ a, h⟩⟩

/-- Oriented copies of arrows in a chosen arrow subset `F`, allowing walks to traverse
fractional arrows in either direction. -/
private inductive SymArrow (F : Finset (Σ x y, Q x y)) : V → V → Type v
  | fwd {u v : V} (e : Q u v) (he : (⟨u, v, e⟩ : Σ x y, Q x y) ∈ F) : SymArrow F u v
  | bwd {u v : V} (e : Q v u) (he : (⟨v, u, e⟩ : Σ x y, Q x y) ∈ F) : SymArrow F u v

private def SymArrow.base {F : Finset (Σ x y, Q x y)} :
    ∀ {u v : V}, SymArrow F u v → Σ x y, Q x y
  | u, v, .fwd e _ => ⟨u, v, e⟩
  | u, v, .bwd e _ => ⟨v, u, e⟩

private theorem SymArrow.base_mem {F : Finset (Σ x y, Q x y)} {u v : V}
    (s : SymArrow F u v) : s.base ∈ F := by
  cases s with
  | fwd _ he => exact he
  | bwd _ he => exact he

private theorem SymArrow.endpoints {F : Finset (Σ x y, Q x y)} {u v : V}
    (s : SymArrow F u v) :
    (u = s.base.1 ∧ v = s.base.2.1) ∨ (v = s.base.1 ∧ u = s.base.2.1) := by
  cases s with
  | fwd _ _ => exact Or.inl ⟨rfl, rfl⟩
  | bwd _ _ => exact Or.inr ⟨rfl, rfl⟩

private theorem SymArrow.endpoints_eq_of_base_eq {F : Finset (Σ x y, Q x y)}
    {u₁ v₁ u₂ v₂ : V} {s₁ : SymArrow F u₁ v₁} {s₂ : SymArrow F u₂ v₂}
    (h : s₁.base = s₂.base) :
    (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  cases s₁ <;> cases s₂ <;> simp only [SymArrow.base] at h
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨rfl, _⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
    exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨rfl, _⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
    exact Or.inr ⟨rfl, rfl⟩
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨rfl, _⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
    exact Or.inr ⟨rfl, rfl⟩
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨rfl, _⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
    exact Or.inl ⟨rfl, rfl⟩

private def SymArrow.toResidual {F : Finset (Σ x y, Q x y)} :
    ∀ {u v : V}, SymArrow F u v → TauCeti.ResidualHom Q u v
  | _, _, .fwd e _ => Sum.inl e
  | _, _, .bwd e _ => Sum.inr e

private theorem sigma_toResidual_injective {F : Finset (Σ x y, Q x y)} :
    Function.Injective
      (fun a : Σ x y, SymArrow F x y ↦
        (⟨a.1, a.2.1, a.2.2.toResidual⟩ : Σ x y, TauCeti.ResidualHom Q x y)) := by
  rintro ⟨u₁, v₁, s₁⟩ ⟨u₂, v₂, s₂⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
  have hres : s₁.toResidual = s₂.toResidual := eq_of_heq h
  cases s₁ with
  | fwd e₁ h₁ =>
    cases s₂ with
    | fwd e₂ h₂ =>
      simp only [SymArrow.toResidual, Sum.inl.injEq] at hres
      subst hres
      rfl
    | bwd e₂ h₂ => simp [SymArrow.toResidual] at hres
  | bwd e₁ h₁ =>
    cases s₂ with
    | fwd e₂ h₂ => simp [SymArrow.toResidual] at hres
    | bwd e₂ h₂ =>
      simp only [SymArrow.toResidual, Sum.inr.injEq] at hres
      subst hres
      rfl

private def SymArrow.toResidualWalk {F : Finset (Σ x y, Q x y)} :
    ∀ {s t : V}, TauCeti.ArrowWalk (SymArrow F) s t →
      TauCeti.ArrowWalk (TauCeti.ResidualHom Q) s t
  | s, _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil s
  | _, _, @Quiver.Path.cons _ .(_) _ _ _ p e => (SymArrow.toResidualWalk p).cons e.toResidual

private theorem arrows_toResidualWalk {F : Finset (Σ x y, Q x y)} :
    ∀ {s t : V} (p : TauCeti.ArrowWalk (SymArrow F) s t),
      (SymArrow.toResidualWalk p).arrows =
        p.arrows.map (fun a ↦ ⟨a.1, a.2.1, a.2.2.toResidual⟩)
  | s, _, @Quiver.Path.nil _ .(_) _ => by simp [SymArrow.toResidualWalk]
  | _, _, @Quiver.Path.cons _ .(_) _ _ _ p e => by
    simp [SymArrow.toResidualWalk, TauCeti.ArrowWalk.arrows_cons, arrows_toResidualWalk p]

private theorem target_mem_vertices_of_mem_arrows {R : V → V → Type*} {s t x y : V}
    (p : TauCeti.ArrowWalk R s t) {e : R x y} (he : ⟨x, y, e⟩ ∈ p.arrows) :
    y ∈ p.vertices := by
  have hmem : y ∈ p.vertices.tail := by
    rw [← TauCeti.ArrowWalk.map_target_arrows p]
    exact List.mem_map_of_mem (f := fun a : Σ a b, R a b ↦ a.2.1) he
  exact List.tail_subset _ hmem

private theorem nodup_map_base_of_isPath {F : Finset (Σ x y, Q x y)} {s : V} :
    ∀ {t : V} {p : TauCeti.ArrowWalk (SymArrow F) s t},
      p.IsPath → (p.arrows.map (fun a ↦ a.2.2.base)).Nodup := by
  intro t p hp
  induction p with
  | nil => simp
  | @cons w z q e ih =>
    change TauCeti.ArrowWalk (SymArrow F) s w at q
    change SymArrow F w z at e
    have hq : q.IsPath := TauCeti.ArrowWalk.IsPath.of_cons hp
    rw [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨ih hq, List.nodup_singleton _, fun b hb b' hb' heq ↦ ?_⟩
    simp only [List.mem_singleton] at hb'
    subst hb'
    subst heq
    rw [List.mem_map] at hb
    obtain ⟨⟨u, v, e'⟩, he', hbase⟩ := hb
    dsimp only at hbase
    have hnot : z ∉ q.vertices := TauCeti.ArrowWalk.IsPath.target_notMem_vertices_of_cons hp
    rcases SymArrow.endpoints_eq_of_base_eq hbase.symm with ⟨_, hzv⟩ | ⟨_, hzu⟩
    · rw [hzv] at hnot
      exact hnot (target_mem_vertices_of_mem_arrows q he')
    · rw [hzu] at hnot
      exact hnot (TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows q he')

private theorem nodup_map_base_cycle_cons {F : Finset (Σ x y, Q x y)} {s w t : V}
    {q : TauCeti.ArrowWalk (SymArrow F) s w} {eLast : SymArrow F w t}
    (hp : (q.cons eLast).IsPath) {e : SymArrow F t s} (hne : e.base ≠ eLast.base) :
    (((q.cons eLast).cons e).arrows.map (fun a ↦ a.2.2.base)).Nodup := by
  have hp_nodup := nodup_map_base_of_isPath hp
  rw [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton, List.nodup_append]
  refine ⟨hp_nodup, List.nodup_singleton _, fun b hb b' hb' heq ↦ ?_⟩
  simp only [List.mem_singleton] at hb'
  subst hb'
  subst heq
  rw [List.mem_map] at hb
  obtain ⟨⟨u, v, e'⟩, he', hbase⟩ := hb
  dsimp only at hbase
  rcases SymArrow.endpoints_eq_of_base_eq hbase.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hp.source_ne_target_of_mem_arrows he' rfl
  · rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at he'
    rcases he' with heq | he_last
    · exact hp.target_notMem_vertices_of_cons (target_mem_vertices_of_mem_arrows q heq)
    · obtain ⟨rfl, he_eq⟩ := Sigma.mk.inj_iff.1 he_last
      obtain ⟨_, he_eq⟩ := Sigma.mk.inj_iff.1 (eq_of_heq he_eq)
      have he_eq' : e' = eLast := eq_of_heq he_eq
      exact hne (hbase.symm.trans (congrArg SymArrow.base he_eq'))

private theorem exists_two_incident_of_nonIntArrows [Fintype V] [∀ x y, Fintype (Q x y)]
    {x : TauCeti.Assignment Q ℝ} {b : V → ℤ}
    (hx : ∀ v, TauCeti.excessAt x v = (b v : ℝ))
    (hno_loop : ∀ a ∈ nonIntArrows x, a.1 ≠ a.2.1)
    {a : Σ u v, Q u v} (ha : a ∈ nonIntArrows x) {v : V} (hv : v = a.1 ∨ v = a.2.1) :
    ∃ a' ∈ nonIntArrows x, a' ≠ a ∧ (v = a'.1 ∨ v = a'.2.1) := by
  classical
  by_contra! huniq
  let xFloor : TauCeti.Assignment Q ℤ := fun _ _ e ↦ ⌊x e⌋
  let xFrac : TauCeti.Assignment Q ℝ := x - xFloor.map (Int.castAddHom ℝ)
  have hxFrac_zero : ∀ ⦃u w : V⦄ (e : Q u w),
      (⟨u, w, e⟩ : Σ a b, Q a b) ∉ nonIntArrows x → xFrac e = 0 := by
    intro u w e hnot
    have heq : (⌊x e⌋ : ℝ) = x e := by
      by_contra hne
      exact hnot ((mem_nonIntArrows_iff x ⟨u, w, e⟩).2 hne)
    simp [xFrac, xFloor, heq]
  have hxFrac_bounds : ∀ ⦃u w : V⦄ (e : Q u w),
      (⟨u, w, e⟩ : Σ a b, Q a b) ∈ nonIntArrows x → 0 < xFrac e ∧ xFrac e < 1 := by
    intro u w e hmem
    have hne : (⌊x e⌋ : ℝ) ≠ x e := (mem_nonIntArrows_iff x ⟨u, w, e⟩).1 hmem
    have hlt1 : (⌊x e⌋ : ℝ) < x e := lt_of_le_of_ne (Int.floor_le (x e)) hne
    have hlt2 : x e < (⌊x e⌋ : ℝ) + 1 := Int.lt_floor_add_one (x e)
    constructor <;> simp only [xFrac, xFloor, Pi.sub_apply, TauCeti.Assignment.map_apply,
      Int.coe_castAddHom] <;> linarith
  have hex_int : ∀ u,
      TauCeti.excessAt xFrac u = ((b u - TauCeti.excessAt xFloor u : ℤ) : ℝ) := by
    intro u
    have hmap : ((TauCeti.excessAt xFloor u : ℤ) : ℝ) =
        TauCeti.excessAt (xFloor.map (Int.castAddHom ℝ)) u :=
      TauCeti.map_excessAt (Int.castAddHom ℝ) xFloor u
    rw [TauCeti.excessAt_sub, hx u, ← hmap, Int.cast_sub]
  obtain ⟨u₀, w₀, e₀⟩ := a
  have hno_loop_a : u₀ ≠ w₀ := hno_loop ⟨u₀, w₀, e₀⟩ ha
  have ha_bounds := hxFrac_bounds e₀ ha
  rcases hv with hvu | hvw
  · have hin_zero : ∀ (w : V) (e : Q w u₀), xFrac e = 0 := fun w e ↦ by
      apply hxFrac_zero
      intro hmem
      have hne : (⟨w, u₀, e⟩ : Σ a b, Q a b) ≠ ⟨u₀, w₀, e₀⟩ := by
        intro heq
        obtain ⟨hwu, heq'⟩ := Sigma.mk.inj_iff.1 heq
        subst w
        exact hno_loop_a (Sigma.mk.inj_iff.1 (eq_of_heq heq')).1
      exact (huniq _ hmem hne).2 hvu
    have hout_eq : ∀ (w : V) (e : Q u₀ w),
        (⟨u₀, w, e⟩ : Σ a b, Q a b) ≠ ⟨u₀, w₀, e₀⟩ → xFrac e = 0 := fun w e hne ↦ by
      apply hxFrac_zero
      intro hmem
      exact (huniq _ hmem hne).1 hvu
    have hsum_in : ∑ w, ∑ e : Q w u₀, xFrac e = 0 :=
      Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun e _ ↦ hin_zero w e
    have hsum_out : ∑ w, ∑ e : Q u₀ w, xFrac e = xFrac e₀ := by
      rw [Fintype.sum_eq_single w₀ (fun w hw ↦ Finset.sum_eq_zero fun e _ ↦
          hout_eq w e fun heq ↦ hw (Sigma.mk.inj_iff.1 (eq_of_heq
            (Sigma.mk.inj_iff.1 heq).2)).1),
        Fintype.sum_eq_single e₀ (fun e he ↦ hout_eq w₀ e fun heq ↦ by
          apply he
          obtain ⟨_, heq'⟩ := Sigma.mk.inj_iff.1 heq
          obtain ⟨_, heq''⟩ := Sigma.mk.inj_iff.1 (eq_of_heq heq')
          exact eq_of_heq heq'')]
    have hex_eq : TauCeti.excessAt xFrac u₀ = -xFrac e₀ := by
      rw [TauCeti.excessAt_def, hsum_in, hsum_out, zero_sub]
    rw [hex_int u₀] at hex_eq
    have hk1 : (-1 : ℤ) < b u₀ - TauCeti.excessAt xFloor u₀ := by
      exact_mod_cast (by linarith : (-1 : ℝ) < ((b u₀ - TauCeti.excessAt xFloor u₀ : ℤ) : ℝ))
    have hk2 : b u₀ - TauCeti.excessAt xFloor u₀ < 0 := by
      exact_mod_cast (by linarith : ((b u₀ - TauCeti.excessAt xFloor u₀ : ℤ) : ℝ) < 0)
    omega
  · have hout_zero : ∀ (w : V) (e : Q w₀ w), xFrac e = 0 := fun w e ↦ by
      apply hxFrac_zero
      intro hmem
      have hne : (⟨w₀, w, e⟩ : Σ a b, Q a b) ≠ ⟨u₀, w₀, e₀⟩ := fun heq ↦
        hno_loop_a (Sigma.mk.inj_iff.1 heq).1.symm
      exact (huniq _ hmem hne).1 hvw
    have hin_eq : ∀ (w : V) (e : Q w w₀),
        (⟨w, w₀, e⟩ : Σ a b, Q a b) ≠ ⟨u₀, w₀, e₀⟩ → xFrac e = 0 := fun w e hne ↦ by
      apply hxFrac_zero
      intro hmem
      exact (huniq _ hmem hne).2 hvw
    have hsum_out : ∑ w, ∑ e : Q w₀ w, xFrac e = 0 :=
      Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun e _ ↦ hout_zero w e
    have hsum_in : ∑ w, ∑ e : Q w w₀, xFrac e = xFrac e₀ := by
      rw [Fintype.sum_eq_single u₀ (fun w hw ↦ Finset.sum_eq_zero fun e _ ↦
          hin_eq w e fun heq ↦ hw (Sigma.mk.inj_iff.1 heq).1),
        Fintype.sum_eq_single e₀ (fun e he ↦ hin_eq u₀ e fun heq ↦ by
          apply he
          obtain ⟨_, heq'⟩ := Sigma.mk.inj_iff.1 heq
          obtain ⟨_, heq''⟩ := Sigma.mk.inj_iff.1 (eq_of_heq heq')
          exact eq_of_heq heq'')]
    have hex_eq : TauCeti.excessAt xFrac w₀ = xFrac e₀ := by
      rw [TauCeti.excessAt_def, hsum_in, hsum_out, sub_zero]
    rw [hex_int w₀] at hex_eq
    have hk1 : (0 : ℤ) < b w₀ - TauCeti.excessAt xFloor w₀ := by
      exact_mod_cast (by linarith : (0 : ℝ) < ((b w₀ - TauCeti.excessAt xFloor w₀ : ℤ) : ℝ))
    have hk2 : b w₀ - TauCeti.excessAt xFloor w₀ < 1 := by
      exact_mod_cast (by linarith : ((b w₀ - TauCeti.excessAt xFloor w₀ : ℤ) : ℝ) < 1)
    omega

private theorem exists_symCycle_of_degree_ge_two [Finite V]
    {F : Finset (Σ x y, Q x y)} (hF : F.Nonempty)
    (hno_loop : ∀ a ∈ F, a.1 ≠ a.2.1)
    (hdeg : ∀ a ∈ F, ∀ v, v = a.1 ∨ v = a.2.1 →
      ∃ a' ∈ F, a' ≠ a ∧ (v = a'.1 ∨ v = a'.2.1)) :
    ∃ (s : V) (c : TauCeti.ArrowWalk (SymArrow F) s s),
      0 < c.length ∧ (c.arrows.map (fun a ↦ a.2.2.base)).Nodup := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  have hrec : ∀ (n : ℕ), ∀ {v₀ w z : V} (q : TauCeti.ArrowWalk (SymArrow F) v₀ w)
      (eLast : SymArrow F w z), (q.cons eLast).IsPath →
      Fintype.card V - (q.cons eLast).vertices.length = n →
      ∃ (s : V) (c : TauCeti.ArrowWalk (SymArrow F) s s),
        0 < c.length ∧ (c.arrows.map (fun a ↦ a.2.2.base)).Nodup := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v₀ w z q eLast hp hn
      have hz_ep : z = eLast.base.1 ∨ z = eLast.base.2.1 := by
        rcases eLast.endpoints with ⟨_, hz⟩ | ⟨hz, _⟩
        · exact Or.inr hz
        · exact Or.inl hz
      obtain ⟨a', ha', hne_base, hv_a'⟩ := hdeg eLast.base eLast.base_mem z hz_ep
      obtain ⟨u', v', e'⟩ := a'
      dsimp only at hv_a'
      have he_next : ∃ (z' : V) (eNext : SymArrow F z z'), eNext.base = ⟨u', v', e'⟩ := by
        rcases hv_a' with hzu | hzv
        · subst u'
          exact ⟨v', SymArrow.fwd e' ha', rfl⟩
        · subst v'
          exact ⟨u', SymArrow.bwd e' ha', rfl⟩
      obtain ⟨z', eNext, heNext⟩ := he_next
      have hne_last : eNext.base ≠ eLast.base := by
        rw [heNext]
        exact hne_base
      have hz_ne_z' : z ≠ z' := by
        intro heq
        apply hno_loop eNext.base eNext.base_mem
        rcases eNext.endpoints with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · exact h1.symm.trans (heq.trans h2)
        · exact h2.symm.trans (heq.symm.trans h1)
      by_cases hz' : z' ∈ (q.cons eLast).vertices
      · have hz'_q : z' ∈ q.vertices := by
          rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
            List.mem_singleton] at hz'
          exact hz'.elim id (fun h ↦ absurd h hz_ne_z'.symm)
        obtain ⟨q₁, q₂, hq⟩ :=
          @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨SymArrow F⟩ _ _ q _ hz'_q
        have hq' : q = TauCeti.ArrowWalk.comp (Q := SymArrow F) q₁ q₂ := hq
        subst hq'
        have hcomp :
            TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.comp (Q := SymArrow F) q₁ q₂) eLast =
              TauCeti.ArrowWalk.comp (Q := SymArrow F) q₁
                (TauCeti.ArrowWalk.cons q₂ eLast) := rfl
        have hp₂ : (TauCeti.ArrowWalk.cons q₂ eLast).IsPath := by
          rw [hcomp] at hp
          exact hp.of_comp_right
        refine ⟨z', (TauCeti.ArrowWalk.cons q₂ eLast).cons eNext, ?_, ?_⟩
        · simp [TauCeti.ArrowWalk.length]
        · exact nodup_map_base_cycle_cons hp₂ hne_last
      · have hp' : ((q.cons eLast).cons eNext).IsPath := by
          rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
            List.concat_eq_append]
          exact ((TauCeti.ArrowWalk.isPath_def _).1 hp).append (List.nodup_singleton z')
            (List.disjoint_singleton.2 hz')
        have hlen_eq : ((q.cons eLast).cons eNext).vertices.length =
            (q.cons eLast).vertices.length + 1 := by
          rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.length_append,
            List.length_singleton]
        have hlen_le : (q.cons eLast).vertices.length + 1 ≤ Fintype.card V := by
          rw [← hlen_eq]
          exact List.Nodup.length_le_card ((TauCeti.ArrowWalk.isPath_def _).1 hp')
        have hn' : Fintype.card V - ((q.cons eLast).cons eNext).vertices.length < n := by
          rw [hlen_eq, ← hn]
          omega
        exact ih _ hn' (q.cons eLast) eNext hp' rfl
  obtain ⟨⟨u₀, v₀, e₀⟩, ha₀⟩ := hF
  have hu₀v₀ : u₀ ≠ v₀ := hno_loop ⟨u₀, v₀, e₀⟩ ha₀
  have hp₀ : ((TauCeti.ArrowWalk.nil u₀).cons (SymArrow.fwd e₀ ha₀)).IsPath := by
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_nil, List.concat_eq_append, List.singleton_append,
      List.nodup_cons, List.mem_singleton]
    exact ⟨hu₀v₀, List.nodup_singleton v₀⟩
  exact hrec _ (TauCeti.ArrowWalk.nil u₀) (SymArrow.fwd e₀ ha₀) hp₀ rfl

private theorem exists_circulation_supported_on_nonIntArrows [Fintype V]
    [∀ x y, Fintype (Q x y)] {x : TauCeti.Assignment Q ℝ} {b : V → ℤ}
    (hx : ∀ v, TauCeti.excessAt x v = (b v : ℝ)) (hF : (nonIntArrows x).Nonempty) :
    ∃ χ : TauCeti.Assignment Q ℝ,
      TauCeti.IsCirculation χ ∧
      (∀ ⦃u v : V⦄ (e : Q u v), χ e = 0 ∨ χ e = 1 ∨ χ e = -1) ∧
      (∀ ⦃u v : V⦄ (e : Q u v), (⟨u, v, e⟩ : Σ a b, Q a b) ∉ nonIntArrows x → χ e = 0) ∧
      ∃ a ∈ nonIntArrows x, χ a.2.2 ≠ 0 := by
  classical
  by_cases hloop : ∃ a ∈ nonIntArrows x, a.1 = a.2.1
  · obtain ⟨⟨u, v, e⟩, ha, heq⟩ := hloop
    dsimp only at heq
    subst heq
    refine ⟨TauCeti.Assignment.single e (1 : ℝ), ?_, ?_, ?_, ⟨u, u, e⟩, ha, ?_⟩
    · rw [TauCeti.isCirculation_iff]
      intro w
      simp [TauCeti.excessAt_single]
    · intro u' v' e'
      rw [TauCeti.Assignment.single_apply]
      split_ifs <;> simp
    · intro u' v' e' hnot
      apply TauCeti.Assignment.single_apply_of_ne
      intro heq
      rw [heq] at hnot
      exact hnot ha
    · simp
  · push Not at hloop
    have hdeg : ∀ a ∈ nonIntArrows x, ∀ v, v = a.1 ∨ v = a.2.1 →
        ∃ a' ∈ nonIntArrows x, a' ≠ a ∧ (v = a'.1 ∨ v = a'.2.1) :=
      fun a ha v hv ↦ exists_two_incident_of_nonIntArrows hx hloop ha hv
    obtain ⟨s, c, hclen, hcnodup⟩ :=
      exists_symCycle_of_degree_ge_two hF hloop hdeg
    let rc : TauCeti.ArrowWalk (TauCeti.ResidualHom Q) s s := SymArrow.toResidualWalk c
    let w : TauCeti.Assignment (TauCeti.ResidualHom Q) ℝ := TauCeti.walkAssignment rc (1 : ℝ)
    let χ : TauCeti.Assignment Q ℝ := TauCeti.residualNet w
    have hrc_arrows : rc.arrows = c.arrows.map (fun a ↦ ⟨a.1, a.2.1, a.2.2.toResidual⟩) :=
      arrows_toResidualWalk c
    have hc_nodup : c.arrows.Nodup := List.Nodup.of_map (fun a ↦ a.2.2.base) hcnodup
    have hrc_nodup : rc.arrows.Nodup := by
      rw [hrc_arrows]
      exact hc_nodup.map sigma_toResidual_injective
    have hin_mem : ∀ ⦃u v : V⦄ (e : Q u v),
        (⟨u, v, Sum.inl e⟩ : Σ a b, TauCeti.ResidualHom Q a b) ∈ rc.arrows →
        ∃ he : (⟨u, v, e⟩ : Σ a b, Q a b) ∈ nonIntArrows x,
          (⟨u, v, SymArrow.fwd e he⟩ : Σ a b, SymArrow (nonIntArrows x) a b) ∈ c.arrows := by
      intro u v e hmem
      rw [hrc_arrows, List.mem_map] at hmem
      obtain ⟨⟨u', v', s'⟩, hs', heq⟩ := hmem
      obtain ⟨rfl, heq⟩ := Sigma.mk.inj_iff.1 heq
      obtain ⟨rfl, heq⟩ := Sigma.mk.inj_iff.1 (eq_of_heq heq)
      have hres : s'.toResidual = Sum.inl e := eq_of_heq heq
      cases s' with
      | fwd e' h' =>
        simp only [SymArrow.toResidual, Sum.inl.injEq] at hres
        subst hres
        exact ⟨h', hs'⟩
      | bwd e' h' => simp [SymArrow.toResidual] at hres
    have hout_mem : ∀ ⦃u v : V⦄ (e : Q u v),
        (⟨v, u, Sum.inr e⟩ : Σ a b, TauCeti.ResidualHom Q a b) ∈ rc.arrows →
        ∃ he : (⟨u, v, e⟩ : Σ a b, Q a b) ∈ nonIntArrows x,
          (⟨v, u, SymArrow.bwd e he⟩ : Σ a b, SymArrow (nonIntArrows x) a b) ∈ c.arrows := by
      intro u v e hmem
      rw [hrc_arrows, List.mem_map] at hmem
      obtain ⟨⟨u', v', s'⟩, hs', heq⟩ := hmem
      obtain ⟨rfl, heq⟩ := Sigma.mk.inj_iff.1 heq
      obtain ⟨rfl, heq⟩ := Sigma.mk.inj_iff.1 (eq_of_heq heq)
      have hres : s'.toResidual = Sum.inr e := eq_of_heq heq
      cases s' with
      | fwd e' h' => simp [SymArrow.toResidual] at hres
      | bwd e' h' =>
        simp only [SymArrow.toResidual, Sum.inr.injEq] at hres
        subst hres
        exact ⟨h', hs'⟩
    have hnot_both : ∀ ⦃u v : V⦄ (e : Q u v),
        ¬((⟨u, v, Sum.inl e⟩ : Σ a b, TauCeti.ResidualHom Q a b) ∈ rc.arrows ∧
          (⟨v, u, Sum.inr e⟩ : Σ a b, TauCeti.ResidualHom Q a b) ∈ rc.arrows) := by
      intro u v e ⟨h1, h2⟩
      obtain ⟨he1, hc1⟩ := hin_mem e h1
      obtain ⟨he2, hc2⟩ := hout_mem e h2
      have hdiff : (⟨u, v, SymArrow.fwd e he1⟩ : Σ a b, SymArrow (nonIntArrows x) a b) ≠
          ⟨v, u, SymArrow.bwd e he2⟩ := by
        intro heq
        obtain ⟨huv, heq'⟩ := Sigma.mk.inj_iff.1 heq
        subst huv
        obtain ⟨_, heq''⟩ := Sigma.mk.inj_iff.1 (eq_of_heq heq')
        cases eq_of_heq heq''
      have hsame :
          (⟨u, v, SymArrow.fwd e he1⟩ : Σ a b, SymArrow (nonIntArrows x) a b).2.2.base =
            (⟨v, u, SymArrow.bwd e he2⟩ :
              Σ a b, SymArrow (nonIntArrows x) a b).2.2.base := rfl
      exact hdiff (((List.nodup_map_iff_inj_on hc_nodup).1 hcnodup) _ hc1 _ hc2 hsame)
    have hχ_cases : ∀ ⦃u v : V⦄ (e : Q u v),
        ((⟨u, v, Sum.inl e⟩ : Σ a b, TauCeti.ResidualHom Q a b) ∈ rc.arrows ∧ χ e = 1) ∨
        ((⟨v, u, Sum.inr e⟩ : Σ a b, TauCeti.ResidualHom Q a b) ∈ rc.arrows ∧ χ e = -1) ∨
        (χ e = 0) := by
      intro u v e
      have hχ_def : χ e = w (Sum.inl e) - w (Sum.inr e) := TauCeti.residualNet_apply w e
      by_cases h1 : (⟨u, v, Sum.inl e⟩ : Σ a b, TauCeti.ResidualHom Q a b) ∈ rc.arrows
      · have h2 : (⟨v, u, Sum.inr e⟩ : Σ a b, TauCeti.ResidualHom Q a b) ∉ rc.arrows :=
          fun h2 ↦ hnot_both e ⟨h1, h2⟩
        have hw1 : w (Sum.inl e) = 1 := TauCeti.walkAssignment_eq_of_mem hrc_nodup (1 : ℝ) h1
        have hw2 : w (Sum.inr e) = 0 := TauCeti.walkAssignment_eq_zero_of_notMem rc (1 : ℝ) h2
        exact Or.inl ⟨h1, by rw [hχ_def, hw1, hw2, sub_zero]⟩
      · have hw1 : w (Sum.inl e) = 0 := TauCeti.walkAssignment_eq_zero_of_notMem rc (1 : ℝ) h1
        by_cases h2 : (⟨v, u, Sum.inr e⟩ : Σ a b, TauCeti.ResidualHom Q a b) ∈ rc.arrows
        · have hw2 : w (Sum.inr e) = 1 := TauCeti.walkAssignment_eq_of_mem hrc_nodup (1 : ℝ) h2
          exact Or.inr (Or.inl ⟨h2, by rw [hχ_def, hw1, hw2, zero_sub]⟩)
        · have hw2 : w (Sum.inr e) = 0 := TauCeti.walkAssignment_eq_zero_of_notMem rc (1 : ℝ) h2
          exact Or.inr (Or.inr (by rw [hχ_def, hw1, hw2, sub_zero]))
    refine ⟨χ, ?_, ?_, ?_, ?_⟩
    · rw [TauCeti.isCirculation_iff]
      intro v
      rw [TauCeti.excessAt_residualNet]
      exact (TauCeti.isCirculation_iff w).1 (TauCeti.isCirculation_walkAssignment rc (1 : ℝ)) v
    · intro u v e
      rcases hχ_cases e with ⟨_, h⟩ | ⟨_, h⟩ | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    · intro u v e hnot
      rcases hχ_cases e with ⟨h1, _⟩ | ⟨h2, _⟩ | h0
      · exact absurd (hin_mem e h1).1 hnot
      · exact absurd (hout_mem e h2).1 hnot
      · exact h0
    · have hne_arrows : c.arrows ≠ [] := by
        intro hnil
        rw [TauCeti.ArrowWalk.arrows_eq_nil_iff] at hnil
        omega
      obtain ⟨⟨u₀, v₀, s₀⟩, hs₀⟩ := List.exists_mem_of_ne_nil c.arrows hne_arrows
      cases s₀ with
      | fwd e₀ he₀ =>
        have hmem_rc : (⟨u₀, v₀, Sum.inl e₀⟩ : Σ a b, TauCeti.ResidualHom Q a b) ∈ rc.arrows := by
          rw [hrc_arrows, List.mem_map]
          exact ⟨⟨u₀, v₀, SymArrow.fwd e₀ he₀⟩, hs₀, rfl⟩
        refine ⟨⟨u₀, v₀, e₀⟩, he₀, ?_⟩
        have hw1 : w (Sum.inl e₀) = 1 :=
          TauCeti.walkAssignment_eq_of_mem hrc_nodup (1 : ℝ) hmem_rc
        have hw2 : w (Sum.inr e₀) = 0 :=
          TauCeti.walkAssignment_eq_zero_of_notMem rc (1 : ℝ)
            fun h2 ↦ hnot_both e₀ ⟨hmem_rc, h2⟩
        have hval : χ e₀ = 1 := by
          dsimp only [χ]
          rw [TauCeti.residualNet_apply, hw1, hw2, sub_zero]
        rw [hval]
        exact one_ne_zero
      | bwd e₀ he₀ =>
        have hmem_rc : (⟨u₀, v₀, Sum.inr e₀⟩ : Σ a b, TauCeti.ResidualHom Q a b) ∈ rc.arrows := by
          rw [hrc_arrows, List.mem_map]
          exact ⟨⟨u₀, v₀, SymArrow.bwd e₀ he₀⟩, hs₀, rfl⟩
        refine ⟨⟨v₀, u₀, e₀⟩, he₀, ?_⟩
        have hw1 : w (Sum.inl e₀) = 0 :=
          TauCeti.walkAssignment_eq_zero_of_notMem rc (1 : ℝ)
            fun h1 ↦ hnot_both e₀ ⟨h1, hmem_rc⟩
        have hw2 : w (Sum.inr e₀) = 1 :=
          TauCeti.walkAssignment_eq_of_mem hrc_nodup (1 : ℝ) hmem_rc
        have hval : χ e₀ = -1 := by
          dsimp only [χ]
          rw [TauCeti.residualNet_apply, hw1, hw2, zero_sub]
        rw [hval]
        norm_num

end CycleCirculation

/-! ### Main integral convex hull theorems -/

section MainTheorems

variable {V : Type u} {Q : V → V → Type v} [Fintype V] [∀ x y, Fintype (Q x y)]

private theorem mem_convexHull_int_rounding_aux :
    ∀ (n : ℕ) (x : TauCeti.Assignment Q ℝ) (b : V → ℤ),
      (nonIntArrows x).card ≤ n →
      (∀ v, TauCeti.excessAt x v = (b v : ℝ)) →
      x ∈ integralRoundingHull x b := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x b hcard hx
    by_cases hF : (nonIntArrows x).Nonempty
    · obtain ⟨χ, hχ_circ, hχ_vals, hχ_supp, a₀, ha₀_mem, ha₀_ne⟩ :=
        exists_circulation_supported_on_nonIntArrows hx hF
      let S : Finset (Σ u v, Q u v) := (nonIntArrows x).filter fun a ↦ χ a.2.2 ≠ 0
      have hS_ne : S.Nonempty := ⟨a₀, Finset.mem_filter.2 ⟨ha₀_mem, ha₀_ne⟩⟩
      let dPlus : (Σ u v, Q u v) → ℝ := fun a ↦
        if χ a.2.2 = 1 then (⌈x a.2.2⌉ : ℝ) - x a.2.2 else x a.2.2 - (⌊x a.2.2⌋ : ℝ)
      let dMinus : (Σ u v, Q u v) → ℝ := fun a ↦
        if χ a.2.2 = 1 then x a.2.2 - (⌊x a.2.2⌋ : ℝ) else (⌈x a.2.2⌉ : ℝ) - x a.2.2
      have hbounds_nonInt : ∀ a ∈ nonIntArrows x,
          (⌊x a.2.2⌋ : ℝ) < x a.2.2 ∧ x a.2.2 < (⌈x a.2.2⌉ : ℝ) := by
        intro a ha
        have hne : (⌊x a.2.2⌋ : ℝ) ≠ x a.2.2 := (mem_nonIntArrows_iff x a).1 ha
        have hlt_fl : (⌊x a.2.2⌋ : ℝ) < x a.2.2 := lt_of_le_of_ne (Int.floor_le _) hne
        have hle_ce : x a.2.2 ≤ (⌈x a.2.2⌉ : ℝ) := Int.le_ceil _
        have hne_ce : x a.2.2 ≠ (⌈x a.2.2⌉ : ℝ) := by
          intro hceq
          apply hne
          rw [hceq]
          norm_cast
          exact Int.floor_intCast _
        exact ⟨hlt_fl, lt_of_le_of_ne hle_ce hne_ce⟩
      have hdPlus_pos : ∀ a ∈ S, 0 < dPlus a := by
        intro a ha
        have hF_a : a ∈ nonIntArrows x := (Finset.mem_filter.1 ha).1
        have hbd := hbounds_nonInt a hF_a
        dsimp only [dPlus]
        split_ifs <;> linarith
      have hdMinus_pos : ∀ a ∈ S, 0 < dMinus a := by
        intro a ha
        have hF_a : a ∈ nonIntArrows x := (Finset.mem_filter.1 ha).1
        have hbd := hbounds_nonInt a hF_a
        dsimp only [dMinus]
        split_ifs <;> linarith
      obtain ⟨aPlus, haPlus_mem, haPlus_min⟩ := S.exists_min_image dPlus hS_ne
      obtain ⟨aMinus, haMinus_mem, haMinus_min⟩ := S.exists_min_image dMinus hS_ne
      let tPlus : ℝ := dPlus aPlus
      let tMinus : ℝ := dMinus aMinus
      have htPlus_pos : 0 < tPlus := hdPlus_pos aPlus haPlus_mem
      have htMinus_pos : 0 < tMinus := hdMinus_pos aMinus haMinus_mem
      let xPlus : TauCeti.Assignment Q ℝ := x + tPlus • χ
      let xMinus : TauCeti.Assignment Q ℝ := x - tMinus • χ
      have hxPlus_ex : ∀ v, TauCeti.excessAt xPlus v = (b v : ℝ) := by
        intro v
        rw [TauCeti.excessAt_add, excessAt_smul, (TauCeti.isCirculation_iff χ).1 hχ_circ v,
          mul_zero, add_zero, hx v]
      have hxMinus_ex : ∀ v, TauCeti.excessAt xMinus v = (b v : ℝ) := by
        intro v
        rw [TauCeti.excessAt_sub, excessAt_smul, (TauCeti.isCirculation_iff χ).1 hχ_circ v,
          mul_zero, sub_zero, hx v]
      have hxPlus_bounds : ∀ ⦃u v : V⦄ (e : Q u v),
          (⌊x e⌋ : ℝ) ≤ xPlus e ∧ xPlus e ≤ (⌈x e⌉ : ℝ) := by
        intro u v e
        have hfl := Int.floor_le (x e)
        have hce := Int.le_ceil (x e)
        rcases hχ_vals e with h0 | h1 | hn1
        · simp only [xPlus, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero, add_zero]
          exact ⟨hfl, hce⟩
        · have haS : (⟨u, v, e⟩ : Σ a b, Q a b) ∈ S := by
            refine Finset.mem_filter.2 ⟨?_, by rw [h1]; exact one_ne_zero⟩
            by_contra hnot
            have hz := hχ_supp e hnot
            linarith
          have hle : tPlus ≤ (⌈x e⌉ : ℝ) - x e := by
            have hmin := haPlus_min ⟨u, v, e⟩ haS
            simpa only [dPlus, h1, ↓reduceIte] using hmin
          simp only [xPlus, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, mul_one]
          exact ⟨by linarith, by linarith⟩
        · have haS : (⟨u, v, e⟩ : Σ a b, Q a b) ∈ S := by
            refine Finset.mem_filter.2 ⟨?_, by rw [hn1]; norm_num⟩
            by_contra hnot
            have hz := hχ_supp e hnot
            linarith
          have hle : tPlus ≤ x e - (⌊x e⌋ : ℝ) := by
            have hmin := haPlus_min ⟨u, v, e⟩ haS
            have hne1 : χ e ≠ 1 := by rw [hn1]; norm_num
            simpa only [dPlus, hne1, ↓reduceIte] using hmin
          simp only [xPlus, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hn1, mul_neg, mul_one]
          exact ⟨by linarith, by linarith⟩
      have hxMinus_bounds : ∀ ⦃u v : V⦄ (e : Q u v),
          (⌊x e⌋ : ℝ) ≤ xMinus e ∧ xMinus e ≤ (⌈x e⌉ : ℝ) := by
        intro u v e
        have hfl := Int.floor_le (x e)
        have hce := Int.le_ceil (x e)
        rcases hχ_vals e with h0 | h1 | hn1
        · simp only [xMinus, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero, sub_zero]
          exact ⟨hfl, hce⟩
        · have haS : (⟨u, v, e⟩ : Σ a b, Q a b) ∈ S := by
            refine Finset.mem_filter.2 ⟨?_, by rw [h1]; exact one_ne_zero⟩
            by_contra hnot
            have hz := hχ_supp e hnot
            linarith
          have hle : tMinus ≤ x e - (⌊x e⌋ : ℝ) := by
            have hmin := haMinus_min ⟨u, v, e⟩ haS
            simpa only [dMinus, h1, ↓reduceIte] using hmin
          simp only [xMinus, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, mul_one]
          exact ⟨by linarith, by linarith⟩
        · have haS : (⟨u, v, e⟩ : Σ a b, Q a b) ∈ S := by
            refine Finset.mem_filter.2 ⟨?_, by rw [hn1]; norm_num⟩
            by_contra hnot
            have hz := hχ_supp e hnot
            linarith
          have hle : tMinus ≤ (⌈x e⌉ : ℝ) - x e := by
            have hmin := haMinus_min ⟨u, v, e⟩ haS
            have hne1 : χ e ≠ 1 := by rw [hn1]; norm_num
            simpa only [dMinus, hne1, ↓reduceIte] using hmin
          simp only [xMinus, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hn1, mul_neg, mul_one]
          exact ⟨by linarith, by linarith⟩
      have hxPlus_sub : nonIntArrows xPlus ⊂ nonIntArrows x := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨aPlus, (Finset.mem_filter.1 haPlus_mem).1, fun hmem ↦ ?_⟩
          have hne : (⌊xPlus aPlus.2.2⌋ : ℝ) ≠ xPlus aPlus.2.2 :=
            (mem_nonIntArrows_iff xPlus aPlus).1 hmem
          have haPlus_ne0 : χ aPlus.2.2 ≠ 0 := (Finset.mem_filter.1 haPlus_mem).2
          rcases hχ_vals aPlus.2.2 with h0 | h1 | hn1
          · exact haPlus_ne0 h0
          · have hval : xPlus aPlus.2.2 = (⌈x aPlus.2.2⌉ : ℝ) := by
              dsimp only [xPlus, tPlus, dPlus, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), h1, mul_one]
              ring
            apply hne
            rw [hval]
            norm_cast
            exact Int.floor_intCast _
          · have hval : xPlus aPlus.2.2 = (⌊x aPlus.2.2⌋ : ℝ) := by
              dsimp only [xPlus, tPlus, dPlus, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), hn1, mul_neg, mul_one]
              ring
            apply hne
            rw [hval]
            norm_cast
            exact Int.floor_intCast _
        · intro a ha
          by_contra hnot
          have hzx := hχ_supp a.2.2 hnot
          have heq_x : (⌊x a.2.2⌋ : ℝ) = x a.2.2 := by
            by_contra hne
            exact hnot ((mem_nonIntArrows_iff x a).2 hne)
          have hxp : xPlus a.2.2 = x a.2.2 := by simp [xPlus, hzx]
          exact (mem_nonIntArrows_iff xPlus a).1 ha (by rw [hxp]; exact heq_x)
      have hxMinus_sub : nonIntArrows xMinus ⊂ nonIntArrows x := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨aMinus, (Finset.mem_filter.1 haMinus_mem).1, fun hmem ↦ ?_⟩
          have hne : (⌊xMinus aMinus.2.2⌋ : ℝ) ≠ xMinus aMinus.2.2 :=
            (mem_nonIntArrows_iff xMinus aMinus).1 hmem
          have haMinus_ne0 : χ aMinus.2.2 ≠ 0 := (Finset.mem_filter.1 haMinus_mem).2
          rcases hχ_vals aMinus.2.2 with h0 | h1 | hn1
          · exact haMinus_ne0 h0
          · have hval : xMinus aMinus.2.2 = (⌊x aMinus.2.2⌋ : ℝ) := by
              dsimp only [xMinus, tMinus, dMinus, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), h1, mul_one]
              ring
            apply hne
            rw [hval]
            norm_cast
            exact Int.floor_intCast _
          · have hval : xMinus aMinus.2.2 = (⌈x aMinus.2.2⌉ : ℝ) := by
              dsimp only [xMinus, tMinus, dMinus, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), hn1, mul_neg, mul_one]
              ring
            apply hne
            rw [hval]
            norm_cast
            exact Int.floor_intCast _
        · intro a ha
          by_contra hnot
          have hzx := hχ_supp a.2.2 hnot
          have heq_x : (⌊x a.2.2⌋ : ℝ) = x a.2.2 := by
            by_contra hne
            exact hnot ((mem_nonIntArrows_iff x a).2 hne)
          have hxm : xMinus a.2.2 = x a.2.2 := by simp [xMinus, hzx]
          exact (mem_nonIntArrows_iff xMinus a).1 ha (by rw [hxm]; exact heq_x)
      have hcardPlus : (nonIntArrows xPlus).card < n :=
        (Finset.card_lt_card hxPlus_sub).trans_le hcard
      have hcardMinus : (nonIntArrows xMinus).card < n :=
        (Finset.card_lt_card hxMinus_sub).trans_le hcard
      have hxPlus_hull : xPlus ∈ integralRoundingHull x b := by
        have hmem := ih (nonIntArrows xPlus).card hcardPlus xPlus b le_rfl hxPlus_ex
        exact convexHull_mono (integralRoundingSet_mono b hxPlus_bounds) hmem
      have hxMinus_hull : xMinus ∈ integralRoundingHull x b := by
        have hmem := ih (nonIntArrows xMinus).card hcardMinus xMinus b le_rfl hxMinus_ex
        exact convexHull_mono (integralRoundingSet_mono b hxMinus_bounds) hmem
      have hsum_pos : 0 < tPlus + tMinus := add_pos htPlus_pos htMinus_pos
      let α : ℝ := tMinus / (tPlus + tMinus)
      let β : ℝ := tPlus / (tPlus + tMinus)
      have hα_nonneg : 0 ≤ α := div_nonneg htMinus_pos.le hsum_pos.le
      have hβ_nonneg : 0 ≤ β := div_nonneg htPlus_pos.le hsum_pos.le
      have hαβ : α + β = 1 := by
        dsimp only [α, β]
        rw [← add_div, add_comm tMinus tPlus, div_self hsum_pos.ne']
      have hcomb : α • xPlus + β • xMinus = x := by
        funext u v e
        dsimp only [α, β, xPlus, xMinus, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hne : tPlus + tMinus ≠ 0 := hsum_pos.ne'
        field_simp [hne]
        ring
      have hmem_comb : α • xPlus + β • xMinus ∈ integralRoundingHull x b :=
        (convex_integralRoundingHull x b) hxPlus_hull hxMinus_hull hα_nonneg hβ_nonneg hαβ
      rwa [hcomb] at hmem_comb
    · rw [Finset.not_nonempty_iff_eq_empty] at hF
      apply integralRoundingSet_subset_integralRoundingHull
      rw [mem_integralRoundingSet_iff]
      refine ⟨hx, fun u v e ↦ ⟨⌊x e⌋, ?_, le_rfl, Int.floor_le_ceil (x e)⟩⟩
      by_contra hne
      have hmem : (⟨u, v, e⟩ : Σ a b, Q a b) ∈ nonIntArrows x :=
        (mem_nonIntArrows_iff x ⟨u, v, e⟩).2 (Ne.symm hne)
      rw [hF] at hmem
      exact Finset.notMem_empty _ hmem

/-- **Integral Convex Hull Membership Theorem**: any real arrow assignment `x` whose vertex
excesses all match an integer vector `b` lies in the convex hull of its bounded integer roundings
with excess `b`. -/
theorem mem_convexHull_int_rounding_of_excessAt_eq (x : TauCeti.Assignment Q ℝ) (b : V → ℤ)
    (hx : ∀ v, TauCeti.excessAt x v = (b v : ℝ)) :
    x ∈ integralRoundingHull x b :=
  mem_convexHull_int_rounding_aux (nonIntArrows x).card x b le_rfl hx

/-- A real assignment lies in its own integral rounding hull at `b` if and only if its excess
equals `b` at every vertex. -/
theorem mem_integralRoundingHull_self_iff (x : TauCeti.Assignment Q ℝ) (b : V → ℤ) :
    x ∈ integralRoundingHull x b ↔ ∀ v, TauCeti.excessAt x v = (b v : ℝ) :=
  ⟨fun hx v ↦ excessAt_eq_of_mem_integralRoundingHull hx v,
    mem_convexHull_int_rounding_of_excessAt_eq x b⟩

/-- **Explicit Finite Convex Combination Decomposition**: any real arrow assignment `x` with
integer excess `b` decomposes as a finite convex combination of integer assignments with excess
`b` lying arrowwise between `⌊x e⌋` and `⌈x e⌉`. -/
theorem exists_convex_comb_int_rounding_of_excessAt_eq :
    ∀ (x : TauCeti.Assignment Q ℝ) (b : V → ℤ),
      (∀ v, TauCeti.excessAt x v = (b v : ℝ)) →
      ∃ (m : ℕ) (w : Fin m → ℝ) (y : Fin m → TauCeti.Assignment Q ℤ),
        (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧
        (∀ k v, TauCeti.excessAt (y k) v = b v) ∧
        (∀ k ⦃u v : V⦄ (e : Q u v), ⌊x e⌋ ≤ y k e ∧ y k e ≤ ⌈x e⌉) ∧
        (∀ ⦃u v : V⦄ (e : Q u v), ∑ k, w k * (y k e : ℝ) = x e) := by
  intro x b hx
  have hmem := mem_convexHull_int_rounding_of_excessAt_eq x b hx
  rw [integralRoundingHull_def, mem_convexHull_iff_exists_fintype] at hmem
  obtain ⟨ι, hfin, w, z, hw0, hw1, hz_mem, hsum⟩ := hmem
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let w' : Fin (Fintype.card ι) → ℝ := fun k ↦ w (e k)
  let y : Fin (Fintype.card ι) → TauCeti.Assignment Q ℤ := fun k _ _ a ↦ ⌊z (e k) a⌋
  have hz_cast : ∀ (k : Fin (Fintype.card ι)) ⦃u v : V⦄ (a : Q u v),
      (y k a : ℝ) = z (e k) a := by
    intro k u v a
    obtain ⟨n, hn, _, _⟩ := (mem_integralRoundingSet_iff x b (z (e k))).1 (hz_mem (e k)) |>.2 a
    have hy_eq : y k a = n := by
      dsimp only [y]
      rw [hn]
      exact Int.floor_intCast n
    rw [hy_eq, ← hn]
  refine ⟨Fintype.card ι, w', y, fun k ↦ hw0 (e k), ?_, ?_, ?_, ?_⟩
  · simpa only [w'] using (Equiv.sum_comp e w).trans hw1
  · intro k v
    apply Int.cast_injective (α := ℝ)
    have hmap : (y k).map (Int.castAddHom ℝ) = z (e k) := by
      funext u w₁ a
      exact hz_cast k a
    calc
      ((TauCeti.excessAt (y k) v : ℤ) : ℝ)
          = TauCeti.excessAt ((y k).map (Int.castAddHom ℝ)) v :=
        TauCeti.map_excessAt (Int.castAddHom ℝ) (y k) v
      _ = TauCeti.excessAt (z (e k)) v := by rw [hmap]
      _ = (b v : ℝ) := (mem_integralRoundingSet_iff x b (z (e k))).1 (hz_mem (e k)) |>.1 v
  · intro k u v a
    obtain ⟨n, hn, hlo, hhi⟩ :=
      (mem_integralRoundingSet_iff x b (z (e k))).1 (hz_mem (e k)) |>.2 a
    have hy_eq : y k a = n := by
      dsimp only [y]
      rw [hn]
      exact Int.floor_intCast n
    rw [hy_eq]
    exact ⟨hlo, hhi⟩
  · intro u v a
    have hstep : ∀ k : Fin (Fintype.card ι),
        w' k * (y k a : ℝ) = w (e k) * z (e k) a := fun k ↦ by
      rw [hz_cast k a]
    simp_rw [hstep]
    rw [Equiv.sum_comp e (fun i ↦ w i * z i a)]
    have hsmul : (∑ i : ι, w i • z i) a = ∑ i : ι, w i * z i a := by
      rw [sum_assignment_apply Finset.univ (fun i ↦ w i • z i) a]
      rfl
    rw [← hsmul, hsum]

/-- **Nonnegative Integral Convex Hull Membership**: a nonnegative real assignment with integer
excess `b` lies in the convex hull of its nonnegative bounded integer roundings. -/
theorem mem_convexHull_int_rounding_of_nonneg (x : TauCeti.Assignment Q ℝ) (b : V → ℤ)
    (hx0 : 0 ≤ x) (hx : ∀ v, TauCeti.excessAt x v = (b v : ℝ)) :
    x ∈ convexHull ℝ {y ∈ integralRoundingSet x b | 0 ≤ y} := by
  have heq : {y ∈ integralRoundingSet x b | 0 ≤ y} = integralRoundingSet x b := by
    ext y
    exact ⟨fun hy ↦ hy.1, fun hy ↦ ⟨hy, nonneg_of_mem_integralRoundingSet hx0 hy⟩⟩
  rw [heq]
  exact mem_convexHull_int_rounding_of_excessAt_eq x b hx

/-- **Nonnegative Explicit Finite Convex Combination**: a nonnegative real assignment `x` with
integer excess `b` decomposes as a finite convex combination of nonnegative integer assignments
with excess `b` lying between `⌊x e⌋` and `⌈x e⌉`. -/
theorem exists_convex_comb_int_rounding_of_nonneg (x : TauCeti.Assignment Q ℝ) (b : V → ℤ)
    (hx0 : 0 ≤ x) (hx : ∀ v, TauCeti.excessAt x v = (b v : ℝ)) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (y : Fin m → TauCeti.Assignment Q ℤ),
      (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧
      (∀ k v, TauCeti.excessAt (y k) v = b v) ∧
      (∀ k ⦃u v : V⦄ (e : Q u v), ⌊x e⌋ ≤ y k e ∧ y k e ≤ ⌈x e⌉) ∧
      (∀ k, 0 ≤ y k) ∧
      (∀ ⦃u v : V⦄ (e : Q u v), ∑ k, w k * (y k e : ℝ) = x e) := by
  obtain ⟨m, w, y, hw0, hw1, hy_ex, hy_bd, hsum⟩ :=
    exists_convex_comb_int_rounding_of_excessAt_eq x b hx
  refine ⟨m, w, y, hw0, hw1, hy_ex, hy_bd, fun k u v e ↦ ?_, hsum⟩
  have hfl : (0 : ℤ) ≤ ⌊x e⌋ := Int.floor_nonneg.mpr (hx0 u v e)
  exact hfl.trans (hy_bd k e).1

/-- **Integer-Bounded Flow Polytope Convex Combination**: any real assignment `x` lying between
integer bounds `lo` and `hi` with integer excess `b` decomposes as a finite convex combination of
integer assignments in `[lo, hi]` with excess `b`. -/
theorem exists_convex_comb_int_rounding_mem_Icc (lo hi : TauCeti.Assignment Q ℤ)
    (x : TauCeti.Assignment Q ℝ) (b : V → ℤ)
    (hx_mem : x ∈ Set.Icc (lo.map (Int.castAddHom ℝ)) (hi.map (Int.castAddHom ℝ)))
    (hx : ∀ v, TauCeti.excessAt x v = (b v : ℝ)) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (y : Fin m → TauCeti.Assignment Q ℤ),
      (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧
      (∀ k v, TauCeti.excessAt (y k) v = b v) ∧
      (∀ k, y k ∈ Set.Icc lo hi) ∧
      (∀ k ⦃u v : V⦄ (e : Q u v), ⌊x e⌋ ≤ y k e ∧ y k e ≤ ⌈x e⌉) ∧
      (∀ ⦃u v : V⦄ (e : Q u v), ∑ k, w k * (y k e : ℝ) = x e) := by
  obtain ⟨m, w, y, hw0, hw1, hy_ex, hy_bd, hsum⟩ :=
    exists_convex_comb_int_rounding_of_excessAt_eq x b hx
  refine ⟨m, w, y, hw0, hw1, hy_ex, fun k ↦ ⟨fun u v e ↦ ?_, fun u v e ↦ ?_⟩, hy_bd, hsum⟩
  · have hle : lo e ≤ ⌊x e⌋ := Int.le_floor.mpr (by simpa using hx_mem.1 u v e)
    exact hle.trans (hy_bd k e).1
  · have hle : ⌈x e⌉ ≤ hi e := Int.ceil_le.mpr (by simpa using hx_mem.2 u v e)
    exact (hy_bd k e).2.trans hle

end MainTheorems

/-! ### Nontrivial positive and negative witnesses on `Fin 2` -/

section Witnesses

/-- Positive witness on `Fin 2` with two parallel arcs `0 → 1`: a half-unit flow on each parallel
arc has integer excess `![-1, 1]`, is strictly non-integral itself, and lies in its nonnegative
integral rounding hull. -/
theorem exists_nontrivial_integralRoundingHull :
    let Q : Fin 2 → Fin 2 → Type := fun u v ↦ {_a : Bool // u = 0 ∧ v = 1}
    ∃ (x : TauCeti.Assignment Q ℝ) (b : Fin 2 → ℤ),
      0 ≤ x ∧
      (∀ v, TauCeti.excessAt x v = (b v : ℝ)) ∧
      x ∉ integralRoundingSet x b ∧
      x ∈ convexHull ℝ {y ∈ integralRoundingSet x b | 0 ≤ y} := by
  dsimp only
  let Q : Fin 2 → Fin 2 → Type := fun u v ↦ {_a : Bool // u = 0 ∧ v = 1}
  let x : TauCeti.Assignment Q ℝ := fun _ _ _ ↦ (1 : ℝ) / 2
  let b : Fin 2 → ℤ := ![-1, 1]
  have hx_nonneg : 0 ≤ x := fun _ _ _ ↦ by dsimp only [x, Pi.zero_apply]; norm_num
  have h00 : Fintype.card (Q 0 0) = 0 := by decide
  have h01 : Fintype.card (Q 0 1) = 2 := by decide
  have h10 : Fintype.card (Q 1 0) = 0 := by decide
  have h11 : Fintype.card (Q 1 1) = 0 := by decide
  have hx_ex : ∀ v, TauCeti.excessAt x v = (b v : ℝ) := by
    intro v
    fin_cases v <;>
      simp [TauCeti.excessAt_def, Fin.sum_univ_two, x, b, h00, h01, h10, h11]
  refine ⟨x, b, hx_nonneg, hx_ex, ?_, mem_convexHull_int_rounding_of_nonneg x b hx_nonneg hx_ex⟩
  intro hmem
  let e0 : Q 0 1 := ⟨true, rfl, rfl⟩
  obtain ⟨z, hz, _, _⟩ := (mem_integralRoundingSet_iff x b x).1 hmem |>.2 e0
  have hx0 : x e0 = (1 : ℝ) / 2 := rfl
  rw [hx0] at hz
  have h2z : 2 * z = 1 := by
    exact_mod_cast (by push_cast; linarith : ((2 * z : ℤ) : ℝ) = 1)
  omega

/-- Negative witness on `Fin 2`: a nonnegative flow of value `1 / 2` on a single arc `0 → 1`
has non-integral excess at vertex `1` and therefore does not belong to `integralRoundingHull x b`
for any integer excess vector `b : Fin 2 → ℤ`. -/
theorem exists_not_mem_integralRoundingHull_nonint_excess :
    let Q : Fin 2 → Fin 2 → Type := fun u v ↦ {_a : Unit // u = 0 ∧ v = 1}
    ∃ x : TauCeti.Assignment Q ℝ,
      0 ≤ x ∧ ∀ b : Fin 2 → ℤ, x ∉ integralRoundingHull x b := by
  dsimp only
  let Q : Fin 2 → Fin 2 → Type := fun u v ↦ {_a : Unit // u = 0 ∧ v = 1}
  let x : TauCeti.Assignment Q ℝ := fun _ _ _ ↦ (1 : ℝ) / 2
  have h01 : Fintype.card (Q 0 1) = 1 := by decide
  have h10 : Fintype.card (Q 1 0) = 0 := by decide
  have h11 : Fintype.card (Q 1 1) = 0 := by decide
  refine ⟨x, fun _ _ _ ↦ by dsimp only [x, Pi.zero_apply]; norm_num, fun b hmem ↦ ?_⟩
  have hex := excessAt_eq_of_mem_integralRoundingHull hmem 1
  have hcalc : TauCeti.excessAt x 1 = (1 : ℝ) / 2 := by
    simp [TauCeti.excessAt_def, Fin.sum_univ_two, x, h01, h10, h11]
  rw [hcalc] at hex
  have h2b : 2 * b 1 = 1 := by
    exact_mod_cast (by push_cast; linarith : ((2 * b 1 : ℤ) : ℝ) = 1)
  omega

end Witnesses

end Combinatorics.Network
