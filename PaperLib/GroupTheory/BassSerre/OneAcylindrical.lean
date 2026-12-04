module

public import PaperLib.GroupTheory.BassSerre.Axis
public import PaperLib.GroupTheory.BassSerre.SegmentSplitting
public import TauCeti.GroupTheory.TrivialIntersection

import Mathlib.Data.Int.Interval
import TauCeti.GroupTheory.FreeGroup.PingPong
import TauCeti.GroupTheory.GTree.FixedPoint

/-!
# 1-Acylindrical Group Actions on Serre Trees

This module develops the Bass–Serre geometry of **1-acylindrical** group actions on Serre trees
(`TauCeti.GTree`), i.e., inversion-free tree actions in which every nonidentity element fixes at
most one geometric edge.

1. **Definition and functoriality**: `TauCeti.GTree.IsOneAcylindrical`, its geometric-edge
   characterization, its local adjacent-dart criterion (`IsOneAcylindrical.of_adjacent_darts`),
   and stability under injective pullbacks (`comap`) and subgroup restriction (`restrictSubgroup`).
2. **Fixed-point bounds and hyperbolicity**: in a 1-acylindrical tree, every nonidentity element
   fixes at most two vertices (at distance at most `1`), so every non-elliptic subgroup contains a
   hyperbolic element; finite-order elements (in particular involutions) are elliptic on any tree.
3. **Axis-intersection dichotomy**: two hyperbolic elements in a 1-acylindrical tree either share
   the same translation axis or admit positive powers freely generating a rank-2 free group via the
   ping-pong lemma.
4. **Axis stabilizers**: the setwise axis stabilizer `TauCeti.GTree.axisStabilizer` of a hyperbolic
   element in a 1-acylindrical tree acts faithfully on the axis; when the group has no elements of
   order `2`, it embeds into `Multiplicative ℤ` by axis translations, is cyclic and commutative,
   consists (away from `1`) of hyperbolic elements sharing the axis, and is a trivial-intersection
   (malnormal) subgroup (`TauCeti.IsTISubgroup`).

## Main declarations

* `TauCeti.GTree.IsOneAcylindrical`, `TauCeti.GTree.isOneAcylindrical_def`,
  `TauCeti.GTree.isOneAcylindrical_iff`, `TauCeti.GTree.isOneAcylindrical_iff_geomEdge`,
  `TauCeti.GTree.IsOneAcylindrical.of_adjacent_darts`, `TauCeti.GTree.IsOneAcylindrical.comap`,
  `TauCeti.GTree.IsOneAcylindrical.restrictSubgroup`.
* `TauCeti.GTree.IsOneAcylindrical.dist_le_one_of_mem_fixedBy`,
  `TauCeti.GTree.IsOneAcylindrical.eq_or_eq_or_eq_of_mem_fixedBy`,
  `TauCeti.GTree.IsOneAcylindrical.finite_fixedBy`,
  `TauCeti.GTree.IsOneAcylindrical.exists_isHyperbolic_of_not_isEllipticSubgroup`,
  `TauCeti.GTree.IsElliptic.of_isOfFinOrder`, `TauCeti.GTree.IsElliptic.of_sq_eq_one`.
* `TauCeti.GTree.IsOneAcylindrical.eq_minSet_or_exists_injective_freeGroup_fin_two`.
* `TauCeti.GTree.axisStabilizer`, `TauCeti.GTree.axisStabilizer_def`,
  `TauCeti.GTree.mem_axisStabilizer_iff`,
  `TauCeti.GTree.IsOneAcylindrical.eq_one_of_fixes_minSet`,
  `TauCeti.GTree.IsOneAcylindrical.eq_one_of_isElliptic_of_commute`,
  `TauCeti.GTree.IsOneAcylindrical.exists_injective_hom_axisStabilizer_int`,
  `TauCeti.GTree.IsOneAcylindrical.isCyclic_axisStabilizer`,
  `TauCeti.GTree.IsOneAcylindrical.isMulCommutative_axisStabilizer`,
  `TauCeti.GTree.IsOneAcylindrical.isHyperbolic_of_mem_axisStabilizer`,
  `TauCeti.GTree.IsOneAcylindrical.isTISubgroup_axisStabilizer`.
* `TauCeti.GTree.isOneAcylindrical_line`,
  `TauCeti.GTree.not_isOneAcylindrical_comap_one_line`.
-/

public section

open scoped Pointwise

universe u v w w'

namespace TauCeti.GTree

open SerreGraph _root_.MulAction

/-! ### Definition and basic properties of 1-acylindricity -/

section Definition

variable {G : Type w} [Group G] (T : GTree.{u, v} G)

/-- A `G`-tree `T` is **1-acylindrical** if every nonidentity element of `G` fixes at most one
geometric edge. -/
def IsOneAcylindrical : Prop :=
  ∀ ⦃g : G⦄ ⦃e₁ e₂ : T.E⦄, g ≠ 1 → g • e₁ = e₁ → g • e₂ = e₂ →
    T.toGeomEdge e₁ = T.toGeomEdge e₂

/-- Definitional unfolding of `TauCeti.GTree.IsOneAcylindrical`. -/
theorem isOneAcylindrical_def :
    T.IsOneAcylindrical = ∀ ⦃g : G⦄ ⦃e₁ e₂ : T.E⦄, g ≠ 1 → g • e₁ = e₁ → g • e₂ = e₂ →
      T.toGeomEdge e₁ = T.toGeomEdge e₂ := (rfl)

/-- Unfolding equivalence for `TauCeti.GTree.IsOneAcylindrical`. -/
theorem isOneAcylindrical_iff :
    T.IsOneAcylindrical ↔ ∀ ⦃g : G⦄ ⦃e₁ e₂ : T.E⦄, g ≠ 1 → g • e₁ = e₁ → g • e₂ = e₂ →
      T.toGeomEdge e₁ = T.toGeomEdge e₂ := Iff.rfl

/-- A `G`-tree is 1-acylindrical if and only if every nonidentity element fixes at most one
geometric edge in `T.GeomEdge`. -/
theorem isOneAcylindrical_iff_geomEdge :
    T.IsOneAcylindrical ↔ ∀ ⦃g : G⦄ ⦃y₁ y₂ : T.GeomEdge⦄, g ≠ 1 → g • y₁ = y₁ → g • y₂ = y₂ →
      y₁ = y₂ := by
  refine ⟨fun h g y₁ y₂ hg hy₁ hy₂ ↦ ?_, fun h g e₁ e₂ hg he₁ he₂ ↦ ?_⟩
  · obtain ⟨e₁, rfl⟩ := T.toGeomEdge_surjective y₁
    obtain ⟨e₂, rfl⟩ := T.toGeomEdge_surjective y₂
    have he₁ : g • e₁ = e₁ := mem_stabilizer_iff.mp ((stabilizer_toGeomEdge e₁).symm ▸ hy₁)
    have he₂ : g • e₂ = e₂ := mem_stabilizer_iff.mp ((stabilizer_toGeomEdge e₂).symm ▸ hy₂)
    exact h hg he₁ he₂
  · exact h hg (by rw [smul_toGeomEdge_def, he₁]) (by rw [smul_toGeomEdge_def, he₂])

variable {T}

private theorem of_adjacent_darts_aux
    (h : ∀ ⦃g : G⦄ ⦃e₁ e₂ : T.E⦄, g ≠ 1 → T.src e₁ = T.src e₂ → g • e₁ = e₁ → g • e₂ = e₂ →
      e₁ = e₂)
    {g : G} (hg : g ≠ 1) {e₁ e₂ : T.E} (he₁ : g • e₁ = e₁) (he₂ : g • e₂ = e₂)
    {a b : T.V} (ha : a = T.src e₁) (hb : b = T.src e₂)
    (p : T.Path a b) (hp : Path.IsReduced T.toSerreGraph p) :
    T.toGeomEdge e₁ = T.toGeomEdge e₂ := by
  have hga : T.action g • a = a := by rw [ha, ← smul_vertex_def, ← T.src_smul, he₁]
  have hgb : T.action g • b = b := by rw [hb, ← smul_vertex_def, ← T.src_smul, he₂]
  cases p with
  | nil =>
    have hsrc : T.src e₁ = T.src e₂ := ha.symm.trans hb
    exact congrArg T.toGeomEdge (h hg hsrc he₁ he₂)
  | @cons c _ q f =>
    cases q with
    | nil =>
      have hf : g • f.1 = f.1 :=
        Aut.smul_eq_of_mem_darts T.isTree.isAcyclic (T.action g) hga hgb hp (by simp)
      have he₁f : e₁ = f.1 := h hg (ha.symm.trans f.2.1.symm) he₁ hf
      have hrevf : g • T.rev f.1 = T.rev f.1 := by rw [← T.rev_smul, hf]
      have hsrc₂ : T.src e₂ = T.src (T.rev f.1) := by rw [T.src_rev, f.2.2, hb]
      have he₂f : e₂ = T.rev f.1 := h hg hsrc₂ he₂ hrevf
      rw [he₁f, he₂f, T.toGeomEdge_rev]
    | @cons d _ r f₁ =>
      have hf₁ : g • f₁.1 = f₁.1 :=
        Aut.smul_eq_of_mem_darts T.isTree.isAcyclic (T.action g) hga hgb hp (by simp)
      have hf₂ : g • f.1 = f.1 :=
        Aut.smul_eq_of_mem_darts T.isTree.isAcyclic (T.action g) hga hgb hp (by simp)
      have hrev₁ : g • T.rev f₁.1 = T.rev f₁.1 := by rw [← T.rev_smul, hf₁]
      have hsrc : T.src f.1 = T.src (T.rev f₁.1) := by rw [T.src_rev, f₁.2.2, f.2.1]
      exact absurd (h hg hsrc hf₂ hrev₁) ((Path.isReduced_cons_cons T.toSerreGraph r f₁ f).mp hp).2

/-- Local criterion for 1-acylindricity: it suffices that no nonidentity element fixes two distinct
darts sharing a common source vertex. -/
theorem IsOneAcylindrical.of_adjacent_darts
    (h : ∀ ⦃g : G⦄ ⦃e₁ e₂ : T.E⦄, g ≠ 1 → T.src e₁ = T.src e₂ → g • e₁ = e₁ → g • e₂ = e₂ →
      e₁ = e₂) : T.IsOneAcylindrical :=
  fun _ _ _ hg he₁ he₂ ↦
    of_adjacent_darts_aux h hg he₁ he₂ rfl rfl (T.isTree.reducedPath _ _)
      (T.isTree.reducedPath_isReduced _ _)

/-- Pulling back a 1-acylindrical `G`-tree along an injective group homomorphism preserves
1-acylindricity. -/
theorem IsOneAcylindrical.comap {H : Type w'} [Group H] (hT : T.IsOneAcylindrical)
    {φ : H →* G} (hφ : Function.Injective φ) : (T.comap φ).IsOneAcylindrical :=
  fun _ _ _ hh he₁ he₂ ↦
    hT (fun h0 ↦ hh (hφ (h0.trans (map_one φ).symm))) he₁ he₂

/-- Restricting a 1-acylindrical `G`-tree to any subgroup preserves 1-acylindricity. -/
theorem IsOneAcylindrical.restrictSubgroup (hT : T.IsOneAcylindrical) (H : Subgroup G) :
    (T.restrictSubgroup H).IsOneAcylindrical :=
  fun _ _ _ hh he₁ he₂ ↦
    hT (fun h0 ↦ hh (Subtype.ext h0)) he₁ he₂

end Definition

/-! ### Fixed-point bounds and the elliptic/hyperbolic dichotomy -/

section FixedPoints

variable {G : Type w} [Group G] {T : GTree.{u, v} G}

private theorem length_le_one_of_fixed_endpoints (hT : T.IsOneAcylindrical) {g : G} (hg : g ≠ 1)
    {u v : T.V} (hu : T.action g • u = u) (hv : T.action g • v = v)
    (p : T.Path u v) (hp : Path.IsReduced T.toSerreGraph p) : p.length ≤ 1 := by
  cases p with
  | nil => exact Nat.zero_le 1
  | @cons c _ q f =>
    cases q with
    | nil => exact le_rfl
    | @cons d _ r f₁ =>
      have hf₁ : g • f₁.1 = f₁.1 :=
        Aut.smul_eq_of_mem_darts T.isTree.isAcyclic (T.action g) hu hv hp (by simp)
      have hf₂ : g • f.1 = f.1 :=
        Aut.smul_eq_of_mem_darts T.isTree.isAcyclic (T.action g) hu hv hp (by simp)
      rcases T.toGeomEdge_eq_toGeomEdge_iff.mp (hT hg hf₁ hf₂) with heq | hrev
      · exact absurd ((congrArg T.src heq.symm).trans (f.2.1.trans f₁.2.2.symm))
          (T.isTree.isAcyclic.src_ne_tgt f₁.1)
      · exact absurd hrev ((Path.isReduced_cons_cons T.toSerreGraph r f₁ f).mp hp).2

/-- In a 1-acylindrical tree, any two vertices fixed by a nonidentity element lie at distance at
most `1`. -/
theorem IsOneAcylindrical.dist_le_one_of_mem_fixedBy (hT : T.IsOneAcylindrical) {g : G}
    (hg : g ≠ 1) {u v : T.V} (hu : u ∈ fixedBy T.V g) (hv : v ∈ fixedBy T.V g) :
    T.dist u v ≤ 1 := by
  rw [← T.isTree.length_reducedPath_eq_dist]
  exact length_le_one_of_fixed_endpoints hT hg (mem_fixedBy.mp hu) (mem_fixedBy.mp hv)
    (T.isTree.reducedPath u v) (T.isTree.reducedPath_isReduced u v)

private theorem exists_fixed_dart_of_ne_of_mem_fixedBy (hT : T.IsOneAcylindrical) {g : G}
    (hg : g ≠ 1) {u v : T.V} (huv : u ≠ v) (hu : u ∈ fixedBy T.V g) (hv : v ∈ fixedBy T.V g) :
    ∃ e : T.E, T.src e = u ∧ T.tgt e = v ∧ g • e = e := by
  have hlen : (T.isTree.reducedPath u v).length ≤ 1 :=
    length_le_one_of_fixed_endpoints hT hg (mem_fixedBy.mp hu) (mem_fixedBy.mp hv)
      (T.isTree.reducedPath u v) (T.isTree.reducedPath_isReduced u v)
  have aux : ∀ (p : T.Path u v), Path.IsReduced T.toSerreGraph p → p.length ≤ 1 →
      ∃ e : T.E, T.src e = u ∧ T.tgt e = v ∧ g • e = e := by
    intro p hp hpl
    cases p with
    | nil => exact absurd rfl huv
    | @cons c _ q f =>
      cases q with
      | nil =>
        refine ⟨f.1, f.2.1, f.2.2,
          Aut.smul_eq_of_mem_darts T.isTree.isAcyclic (T.action g) (mem_fixedBy.mp hu)
            (mem_fixedBy.mp hv) hp (by simp)⟩
      | cons _ _ => simp only [Quiver.Path.length_cons] at hpl; omega
  exact aux (T.isTree.reducedPath u v) (T.isTree.reducedPath_isReduced u v) hlen

/-- In a 1-acylindrical tree, a nonidentity element fixes at most two vertices: any three fixed
vertices include a pair of equal ones. -/
theorem IsOneAcylindrical.eq_or_eq_or_eq_of_mem_fixedBy (hT : T.IsOneAcylindrical) {g : G}
    (hg : g ≠ 1) {u v w : T.V} (hu : u ∈ fixedBy T.V g) (hv : v ∈ fixedBy T.V g)
    (hw : w ∈ fixedBy T.V g) : u = v ∨ u = w ∨ v = w := by
  by_contra h
  push Not at h
  obtain ⟨huv, huw, hvw⟩ := h
  obtain ⟨e₁, hs₁, ht₁, hf₁⟩ := exists_fixed_dart_of_ne_of_mem_fixedBy hT hg huv hu hv
  obtain ⟨e₂, hs₂, ht₂, hf₂⟩ := exists_fixed_dart_of_ne_of_mem_fixedBy hT hg huw hu hw
  rcases T.toGeomEdge_eq_toGeomEdge_iff.mp (hT hg hf₁ hf₂) with heq | hrev
  · exact hvw (ht₁.symm.trans ((congrArg T.tgt heq.symm).trans ht₂))
  · exact huv (hs₂.symm.trans ((congrArg T.src hrev).trans ((T.src_rev e₁).trans ht₁)))

/-- In a 1-acylindrical tree, the fixed-point set of every nonidentity element is finite. -/
theorem IsOneAcylindrical.finite_fixedBy (hT : T.IsOneAcylindrical) {g : G} (hg : g ≠ 1) :
    (fixedBy T.V g).Finite := by
  by_cases hne : (fixedBy T.V g).Nonempty
  · obtain ⟨u, hu⟩ := hne
    by_cases h2 : ∃ v ∈ fixedBy T.V g, u ≠ v
    · obtain ⟨v, hv, huv⟩ := h2
      refine ((Set.finite_singleton u).union (Set.finite_singleton v)).subset fun w hw ↦ ?_
      rcases hT.eq_or_eq_or_eq_of_mem_fixedBy hg hu hv hw with h | h | h
      · exact absurd h huv
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · push Not at h2
      exact (Set.finite_singleton u).subset fun w hw ↦ (h2 w hw).symm
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

/-- In a 1-acylindrical tree, every non-elliptic subgroup contains a hyperbolic element. -/
theorem IsOneAcylindrical.exists_isHyperbolic_of_not_isEllipticSubgroup (hT : T.IsOneAcylindrical)
    {M : Subgroup G} (hM : ¬ T.IsEllipticSubgroup M) : ∃ h ∈ M, T.IsHyperbolic h := by
  by_contra hno
  push Not at hno
  have hall : ∀ h ∈ M, T.IsElliptic h := fun h hh ↦ not_isHyperbolic_iff.mp (hno h hh)
  have hM_ne : M ≠ ⊥ := fun hbot ↦ hM (hbot ▸ T.isEllipticSubgroup_bot)
  obtain ⟨⟨g, hgM⟩, hg1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hM_ne
  have hg_ne : g ≠ 1 := fun h0 ↦ hg1 (Subtype.ext h0)
  obtain ⟨u, hu⟩ := isElliptic_iff.mp (hall g hgM)
  have hu_fix : u ∈ fixedBy T.V g := mem_fixedBy.mpr hu
  have hex_not_fix : ∀ x : T.V, ∃ a ∈ M, a • x ≠ x := fun x ↦ by
    by_contra h
    push Not at h
    exact hM (isEllipticSubgroup_iff_forall.mpr ⟨x, h⟩)
  obtain ⟨a, haM, hau⟩ := hex_not_fix u
  by_cases h2 : ∃ v ∈ fixedBy T.V g, u ≠ v
  · obtain ⟨v, hv_fix, huv⟩ := h2
    have hsub : ∀ w ∈ fixedBy T.V g, w = u ∨ w = v := fun w hw ↦ by
      rcases hT.eq_or_eq_or_eq_of_mem_fixedBy hg_ne hu_fix hv_fix hw with h | h | h
      · exact absurd h huv
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    obtain ⟨b, hbM, hbv⟩ := hex_not_fix v
    by_cases hav : a • v = v
    · by_cases hbu : b • u = u
      · have hab_disj : Disjoint (fixedBy T.V g) (fixedBy T.V (a * b)) :=
          Set.disjoint_left.mpr fun w hwg hwab ↦ by
            rcases hsub w hwg with rfl | rfl
            · rw [mem_fixedBy, mul_smul, hbu] at hwab
              exact hau hwab
            · rw [mem_fixedBy, mul_smul] at hwab
              exact hbv (smul_left_cancel a (hwab.trans hav.symm))
        exact hno (g * (a * b)) (M.mul_mem hgM (M.mul_mem haM hbM))
          (isHyperbolic_mul_of_disjoint (hall g hgM) (hall (a * b) (M.mul_mem haM hbM)) hab_disj)
      · have hb_disj : Disjoint (fixedBy T.V g) (fixedBy T.V b) :=
          Set.disjoint_left.mpr fun w hwg hwb ↦
            (hsub w hwg).elim (fun h ↦ hbu (h ▸ mem_fixedBy.mp hwb))
              (fun h ↦ hbv (h ▸ mem_fixedBy.mp hwb))
        exact hno (g * b) (M.mul_mem hgM hbM)
          (isHyperbolic_mul_of_disjoint (hall g hgM) (hall b hbM) hb_disj)
    · have ha_disj : Disjoint (fixedBy T.V g) (fixedBy T.V a) :=
        Set.disjoint_left.mpr fun w hwg hwa ↦
          (hsub w hwg).elim (fun h ↦ hau (h ▸ mem_fixedBy.mp hwa))
            (fun h ↦ hav (h ▸ mem_fixedBy.mp hwa))
      exact hno (g * a) (M.mul_mem hgM haM)
        (isHyperbolic_mul_of_disjoint (hall g hgM) (hall a haM) ha_disj)
  · push Not at h2
    have ha_disj : Disjoint (fixedBy T.V g) (fixedBy T.V a) :=
      Set.disjoint_left.mpr fun w hwg hwa ↦ hau (h2 w hwg ▸ mem_fixedBy.mp hwa)
    exact hno (g * a) (M.mul_mem hgM haM)
      (isHyperbolic_mul_of_disjoint (hall g hgM) (hall a haM) ha_disj)

/-- Every element of finite order acts elliptically on any `G`-tree. -/
theorem IsElliptic.of_isOfFinOrder {g : G} (hg : IsOfFinOrder g) : T.IsElliptic g :=
  not_isHyperbolic_iff.mp fun hhyp ↦ hhyp.not_isOfFinOrder hg

/-- Every element satisfying `g ^ 2 = 1` acts elliptically on any `G`-tree. -/
theorem IsElliptic.of_sq_eq_one {g : G} (hg : g ^ 2 = 1) : T.IsElliptic g :=
  IsElliptic.of_isOfFinOrder (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hg⟩)

end FixedPoints

/-! ### Axis-intersection dichotomy and Ping-Pong -/

section AxisDichotomy

variable {G : Type w} [Group G] {T : GTree.{u, v} G}

private theorem mem_convex_of_dist_eq_add {C : Set T.V} (hC : T.IsConvex C) {a b c : T.V}
    (ha : a ∈ C) (hb : b ∈ C) (hd : T.dist a b = T.dist a c + T.dist c b) : c ∈ C := by
  have hca := T.isTree.dist_eq_add_dist_proj hC ⟨a, ha⟩ c a ha
  have hcb := T.isTree.dist_eq_add_dist_proj hC ⟨a, ha⟩ c b hb
  have htri := dist_triangle (T.nonempty_path a (T.isTree.proj hC ⟨a, ha⟩ c))
    (T.nonempty_path (T.isTree.proj hC ⟨a, ha⟩ c) b)
  rw [dist_comm c a, dist_comm (T.isTree.proj hC ⟨a, ha⟩ c) a] at hca
  have hcp : T.dist c (T.isTree.proj hC ⟨a, ha⟩ c) = 0 := by omega
  exact ((dist_eq_zero_iff (T.nonempty_path _ _)).mp hcp).symm ▸ T.isTree.proj_mem hC ⟨a, ha⟩ c

private theorem dist_eq_add_of_proj_ne {C : Set T.V} (hC : T.IsConvex C) (hne : C.Nonempty)
    {v y : T.V} (hpr : T.isTree.proj hC hne v ≠ T.isTree.proj hC hne y) :
    T.dist v y = T.dist v (T.isTree.proj hC hne v) + T.dist (T.isTree.proj hC hne v) y := by
  set p := T.isTree.proj hC hne v
  set r := T.isTree.proj hC hne y
  have hpy_comp :
      (T.isTree.reducedPath p r).comp (T.isTree.reducedPath r y) = T.isTree.reducedPath p y := by
    have hrev := T.isTree.reducedPath_proj_comp hC hne y (T.isTree.proj_mem hC hne v)
    have h := congrArg Quiver.Path.reverse hrev
    simpa only [Quiver.Path.reverse_comp, T.isTree.reducedPath_reverse] using h
  have hred : Path.IsReduced T.toSerreGraph
      ((T.isTree.reducedPath v p).comp (T.isTree.reducedPath p y)) := by
    refine (Path.isReduced_comp_iff _ _ _).mpr
      ⟨T.isTree.reducedPath_isReduced v p, T.isTree.reducedPath_isReduced p y,
        fun e he f hf hfe ↦ ?_⟩
    rw [← hpy_comp, Path.darts_comp] at hf
    have hne_pr : Path.darts T.toSerreGraph (T.isTree.reducedPath p r) ≠ [] :=
      fun hnil ↦ hpr (Path.eq_of_darts_eq_nil _ _ hnil)
    rw [List.head?_append_of_ne_nil _ hne_pr] at hf
    have hfC : T.tgt f ∈ C :=
      hC.tgt_mem (T.isTree.proj_mem hC hne v) (T.isTree.proj_mem hC hne y)
        (T.isTree.reducedPath_isReduced p r) (List.mem_of_mem_head? hf)
    rw [hfe, T.tgt_rev] at hfC
    exact T.isTree.src_notMem_of_mem_darts_reducedPath_proj hC hne v
      (List.mem_of_mem_getLast? he) hfC
  have hlen := T.isTree.isAcyclic.dist_eq_length hred
  simpa only [Quiver.Path.length_comp, T.isTree.length_reducedPath_eq_dist] using hlen

private theorem finite_proj_image_of_finite_inter {C₁ C₂ : Set T.V} (hC₁ : T.IsConvex C₁)
    (hC₂ : T.IsConvex C₂) (hne₁ : C₁.Nonempty) (hne₂ : C₂.Nonempty)
    (hfin : (C₁ ∩ C₂).Finite) : ((T.isTree.proj hC₁ hne₁) '' C₂).Finite := by
  by_cases hd : Disjoint C₁ C₂
  · obtain ⟨⟨c₁, c₂⟩, ⟨hc₁, hc₂, hdist⟩, _⟩ :=
      T.isTree.existsUnique_bridge_pair hd hC₁ hC₂ hne₁ hne₂
    dsimp only at hc₁ hc₂ hdist
    refine (Set.finite_singleton c₁).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    exact T.isTree.proj_left_eq_of_bridge hd hC₁ hC₂ hne₁ hne₂ hc₁ hc₂ hdist hy
  · rw [Set.not_disjoint_iff] at hd
    obtain ⟨w, hw₁, hw₂⟩ := hd
    refine hfin.subset ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨T.isTree.proj_mem hC₁ hne₁ y,
      mem_convex_of_dist_eq_add hC₂ hy hw₂ (T.isTree.dist_eq_add_dist_proj hC₁ hne₁ y w hw₁)⟩

private theorem zpow_smul_projMinSet (g : G) (k : ℤ) (x : T.V) :
    g ^ k • T.projMinSet g x = T.projMinSet g (g ^ k • x) := by
  have hinv : T.action (g ^ k) • T.minSet g = T.minSet g := by
    ext v
    simp only [Set.mem_smul_set]
    refine ⟨?_, fun hv ↦ ⟨g ^ (-k) • v, ?_, by
      rw [← T.smul_vertex_def, ← mul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]⟩⟩
    · rintro ⟨w, hw, rfl⟩
      exact (smul_mem_minSet_iff (Commute.zpow_right (Commute.refl g) k)).mpr hw
    · exact (smul_mem_minSet_iff (Commute.zpow_right (Commute.refl g) (-k))).mpr hv
  rw [T.projMinSet_def, T.projMinSet_def, T.smul_vertex_def, T.smul_vertex_def]
  exact (T.isTree.proj_aut_smul_of_invariant (T.action (g ^ k)) (T.isConvex_minSet g)
    (T.minSet_nonempty g) hinv x).symm

private theorem nat_isometry_int_form {f : ℕ → ℤ}
    (hf : ∀ a b : ℕ, (f a - f b).natAbs = ((a : ℤ) - b).natAbs) :
    (∀ t : ℕ, f t = f 0 + t) ∨ (∀ t : ℕ, f t = f 0 - t) := by
  rcases Int.natAbs_eq_iff.mp (hf 1 0) with h1 | h1
  · left
    intro t
    have h0 := hf t 0
    have h1' := hf t 1
    rcases Int.natAbs_eq_iff.mp h0 with _ | _ <;>
      rcases Int.natAbs_eq_iff.mp h1' with _ | _ <;> omega
  · right
    intro t
    have h0 := hf t 0
    have h1' := hf t 1
    rcases Int.natAbs_eq_iff.mp h0 with _ | _ <;>
      rcases Int.natAbs_eq_iff.mp h1' with _ | _ <;> omega

private theorem eq_minSet_of_infinite_inter (hT : T.IsOneAcylindrical) {h₁ h₂ : G}
    (hh₁ : T.IsHyperbolic h₁) (hh₂ : T.IsHyperbolic h₂)
    (hinf : (T.minSet h₁ ∩ T.minSet h₂).Infinite) : T.minSet h₁ = T.minSet h₂ := by
  let α₁ := hh₁.axisEquiv
  let α₂ := hh₂.axisEquiv
  let S : Set ℤ := {k : ℤ | (α₁ k).1 ∈ T.minSet h₂}
  have hS_inf : S.Infinite := by
    intro hS_fin
    refine hinf ((hS_fin.image fun k : ℤ ↦ (α₁ k).1).subset fun v hv ↦ ?_)
    refine ⟨α₁.symm ⟨v, hv.1⟩, ?_, by simp [α₁]⟩
    change (α₁ (α₁.symm ⟨v, hv.1⟩)).1 ∈ T.minSet h₂
    simpa [α₁] using hv.2
  have hS_conv : ∀ {a b c : ℤ}, a ∈ S → b ∈ S → a ≤ c → c ≤ b → c ∈ S := by
    intro a b c ha hb hac hcb
    refine mem_convex_of_dist_eq_add (T.isConvex_minSet h₂) ha hb ?_
    rw [hh₁.dist_axisEquiv, hh₁.dist_axisEquiv, hh₁.dist_axisEquiv]
    omega
  have hray : ∃ (s N : ℤ), (s = 1 ∨ s = -1) ∧ ∀ t : ℕ, (α₁ (N + s * t)).1 ∈ T.minSet h₂ := by
    obtain ⟨N, hN⟩ := hS_inf.nonempty
    by_cases hub : ∃ B : ℤ, ∀ k ∈ S, k ≤ B
    · obtain ⟨B, hB⟩ := hub
      have hnotlb : ¬ ∃ A : ℤ, ∀ k ∈ S, A ≤ k := by
        rintro ⟨A, hA⟩
        exact hS_inf ((Set.finite_Icc A B).subset fun k hk ↦ ⟨hA k hk, hB k hk⟩)
      push Not at hnotlb
      refine ⟨-1, N, Or.inr rfl, fun t ↦ ?_⟩
      obtain ⟨a, haS, ha_lt⟩ := hnotlb (N + (-1) * t)
      exact hS_conv haS hN ha_lt.le (by omega)
    · push Not at hub
      refine ⟨1, N, Or.inl rfl, fun t ↦ ?_⟩
      obtain ⟨b, hbS, hb_gt⟩ := hub (N + 1 * t)
      exact hS_conv hN hbS (by omega) hb_gt.le
  obtain ⟨s, N, hs, hray⟩ := hray
  let f : ℕ → ℤ := fun t ↦ α₂.symm ⟨(α₁ (N + s * t)).1, hray t⟩
  have hf_iso : ∀ a b : ℕ, (f a - f b).natAbs = ((a : ℤ) - b).natAbs := fun a b ↦ by
    have h1 := hh₂.dist_axisEquiv (f a) (f b)
    simp only [f, α₂, Equiv.apply_symm_apply] at h1
    rw [← h1, hh₁.dist_axisEquiv]
    rcases hs with rfl | rfl <;> omega
  have hε : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℕ, f t = f 0 + ε * t := by
    rcases nat_isometry_int_form hf_iso with h | h
    · exact ⟨1, Or.inl rfl, fun t ↦ by simpa using h t⟩
    · exact ⟨-1, Or.inr rfl, fun t ↦ by simpa [sub_eq_add_neg] using h t⟩
  obtain ⟨ε, hε, hf_form⟩ := hε
  let g₁ : G := if s = 1 then h₁ else h₁⁻¹
  let g₂ : G := if ε = 1 then h₂ else h₂⁻¹
  have hg₁_act : ∀ t : ℕ,
      g₁ • (α₁ (N + s * t)).1 = (α₁ (N + s * ((t + T.translationLength h₁ : ℕ) : ℤ))).1 := by
    intro t
    rcases hs with rfl | rfl
    · simp only [g₁, ↓reduceIte, α₁, hh₁.smul_axisEquiv]
      congr 2; push_cast; ring
    · simp only [g₁, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, α₁]
      rw [← zpow_neg_one, hh₁.zpow_smul_axisEquiv]
      congr 2; push_cast; ring
  have hg₂_act : ∀ t : ℕ,
      g₂ • (α₁ (N + s * t)).1 = (α₁ (N + s * ((t + T.translationLength h₂ : ℕ) : ℤ))).1 := by
    intro t
    have hα₂_eq : ∀ k : ℕ, (α₂ (f k)).1 = (α₁ (N + s * k)).1 := fun k ↦ by
      simp [f]
    rw [← hα₂_eq t, ← hα₂_eq (t + T.translationLength h₂)]
    rcases hε with rfl | rfl
    · simp only [g₂, ↓reduceIte, α₂, hh₂.smul_axisEquiv]
      congr 2; rw [hf_form t, hf_form (t + T.translationLength h₂)]; push_cast; ring
    · simp only [g₂, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, α₂]
      rw [← zpow_neg_one, hh₂.zpow_smul_axisEquiv]
      congr 2; rw [hf_form t, hf_form (t + T.translationLength h₂)]; push_cast; ring
  let c : G := (g₁ * g₂)⁻¹ * (g₂ * g₁)
  have hc_fix : ∀ t : ℕ, c • (α₁ (N + s * t)).1 = (α₁ (N + s * t)).1 := fun t ↦ by
    dsimp only [c]
    rw [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul, hg₁_act, hg₂_act, hg₂_act, hg₁_act,
      add_right_comm]
  have hc1 : c = 1 := by
    by_contra hne
    have hle := hT.dist_le_one_of_mem_fixedBy hne (mem_fixedBy.mpr (hc_fix 0))
      (mem_fixedBy.mpr (hc_fix 2))
    rw [hh₁.dist_axisEquiv] at hle
    rcases hs with rfl | rfl <;> omega
  have hcomm_g : Commute g₁ g₂ := by
    change g₁ * g₂ = g₂ * g₁
    exact inv_mul_eq_one.mp hc1
  have hcomm : Commute h₁ h₂ := by
    dsimp only [g₁, g₂] at hcomm_g
    rcases hs with rfl | rfl <;> rcases hε with rfl | rfl
    · simpa using hcomm_g
    · simpa using hcomm_g
    · simpa using hcomm_g
    · simpa using hcomm_g
  exact hh₂.eq_minSet_of_isometric_int
    (fun n v hv ↦ (smul_mem_minSet_iff (hcomm.zpow_right n)).mpr hv)
    hh₁.axisEquiv hh₁.dist_axisEquiv

private theorem exists_injective_freeGroup_of_finite_inter {h₁ h₂ : G}
    (hh₁ : T.IsHyperbolic h₁) (hh₂ : T.IsHyperbolic h₂)
    (hfin : (T.minSet h₁ ∩ T.minSet h₂).Finite) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ Function.Injective (FreeGroup.lift ![h₁ ^ m, h₂ ^ n]) := by
  classical
  let α₁ := hh₁.axisEquiv
  let α₂ := hh₂.axisEquiv
  let coord₁ : T.V → ℤ := fun v ↦ α₁.symm ⟨T.projMinSet h₁ v, T.projMinSet_mem h₁ v⟩
  let coord₂ : T.V → ℤ := fun v ↦ α₂.symm ⟨T.projMinSet h₂ v, T.projMinSet_mem h₂ v⟩
  have hfin₁ : (T.projMinSet h₁ '' T.minSet h₂).Finite := by
    simpa only [show T.projMinSet h₁ = T.isTree.proj (T.isConvex_minSet h₁) (T.minSet_nonempty h₁)
      from funext (T.projMinSet_def h₁)] using
      finite_proj_image_of_finite_inter (T.isConvex_minSet h₁) (T.isConvex_minSet h₂)
        (T.minSet_nonempty h₁) (T.minSet_nonempty h₂) hfin
  have hfin₂ : (T.projMinSet h₂ '' T.minSet h₁).Finite := by
    simpa only [show T.projMinSet h₂ = T.isTree.proj (T.isConvex_minSet h₂) (T.minSet_nonempty h₂)
      from funext (T.projMinSet_def h₂)] using
      finite_proj_image_of_finite_inter (T.isConvex_minSet h₂) (T.isConvex_minSet h₁)
        (T.minSet_nonempty h₂) (T.minSet_nonempty h₁) (Set.inter_comm (T.minSet h₁) _ ▸ hfin)
  let B₁ : Set ℕ :=
    (fun x : T.V ↦ if hx : x ∈ T.minSet h₁ then (α₁.symm ⟨x, hx⟩).natAbs else 0) ''
      (T.projMinSet h₁ '' T.minSet h₂)
  let B₂ : Set ℕ :=
    (fun x : T.V ↦ if hx : x ∈ T.minSet h₂ then (α₂.symm ⟨x, hx⟩).natAbs else 0) ''
      (T.projMinSet h₂ '' T.minSet h₁)
  have hB₁_fin : B₁.Finite := hfin₁.image _
  have hB₂_fin : B₂.Finite := hfin₂.image _
  let K₁ : ℕ := hB₁_fin.toFinset.sup id
  let K₂ : ℕ := hB₂_fin.toFinset.sup id
  have hK₁ : ∀ y ∈ T.minSet h₂, (coord₁ y).natAbs ≤ K₁ := fun y hy ↦ by
    have hmem : (coord₁ y).natAbs ∈ B₁ :=
      ⟨T.projMinSet h₁ y, ⟨y, hy, rfl⟩, dite_eq_left (T.projMinSet_mem h₁ y)⟩
    exact Finset.le_sup (f := id) (hB₁_fin.mem_toFinset.mpr hmem)
  have hK₂ : ∀ x ∈ T.minSet h₁, (coord₂ x).natAbs ≤ K₂ := fun x hx ↦ by
    have hmem : (coord₂ x).natAbs ∈ B₂ :=
      ⟨T.projMinSet h₂ x, ⟨x, hx, rfl⟩, dite_eq_left (T.projMinSet_mem h₂ x)⟩
    exact Finset.le_sup (f := id) (hB₂_fin.mem_toFinset.mpr hmem)
  let X : Set T.V := {v : T.V | K₁ < (coord₁ v).natAbs}
  let Y : Set T.V := {v : T.V | K₂ < (coord₂ v).natAbs}
  have hX_ne : X.Nonempty := by
    refine ⟨(α₁ (K₁ + 1 : ℤ)).1, ?_⟩
    have hproj : T.projMinSet h₁ (α₁ (K₁ + 1 : ℤ)).1 = (α₁ (K₁ + 1 : ℤ)).1 :=
      projMinSet_eq_self_iff.mpr (α₁ (K₁ + 1 : ℤ)).2
    have hc : coord₁ (α₁ (K₁ + 1 : ℤ)).1 = (K₁ + 1 : ℤ) := by
      dsimp only [coord₁]
      rw [show (⟨T.projMinSet h₁ (α₁ (K₁ + 1 : ℤ)).1, _⟩ : ↥(T.minSet h₁)) = α₁ (K₁ + 1 : ℤ) from
        Subtype.ext hproj, Equiv.symm_apply_apply]
    change K₁ < (coord₁ (α₁ (K₁ + 1 : ℤ)).1).natAbs
    rw [hc]; omega
  have hXY : Disjoint X Y := Set.disjoint_left.mpr fun v hvX hvY ↦ by
    set p := T.projMinSet h₁ v
    set q := T.projMinSet h₂ p
    have hdist_vp : ∀ y ∈ T.minSet h₂, T.dist v y = T.dist v p + T.dist p y := fun y hy ↦ by
      have hne : T.projMinSet h₁ v ≠ T.projMinSet h₁ y := fun heq ↦ by
        have hceq : coord₁ v = coord₁ y := by
          dsimp only [coord₁]; congr 1; exact Subtype.ext heq
        have hle := hK₁ y hy
        change K₁ < (coord₁ v).natAbs at hvX
        omega
      rw [T.projMinSet_def, T.projMinSet_def] at hne
      simpa only [p, T.projMinSet_def] using
        dist_eq_add_of_proj_ne (T.isConvex_minSet h₁) (T.minSet_nonempty h₁) hne
    have hq_eq : q = T.projMinSet h₂ v := by
      rw [T.projMinSet_def]
      refine (T.isTree.eq_proj_iff_gate (T.isConvex_minSet h₂) (T.minSet_nonempty h₂)).mpr
        ⟨T.projMinSet_mem h₂ p, fun y hy ↦ ?_⟩
      have hpy := T.isTree.dist_eq_add_dist_proj (T.isConvex_minSet h₂) (T.minSet_nonempty h₂)
        p y hy
      rw [← T.projMinSet_def h₂ p] at hpy
      rw [hdist_vp y hy, hdist_vp q (T.projMinSet_mem h₂ p), hpy, add_assoc]
    have hle : (coord₂ v).natAbs ≤ K₂ := by
      have hceq : coord₂ v = coord₂ p := by
        dsimp only [coord₂]; congr 1; exact Subtype.ext hq_eq.symm
      rw [hceq]
      exact hK₂ p (T.projMinSet_mem h₁ v)
    change K₂ < (coord₂ v).natAbs at hvY
    omega
  have hcoord₁_zpow : ∀ (r : ℤ) (v : T.V),
      coord₁ (h₁ ^ r • v) = coord₁ v + r * T.translationLength h₁ := fun r v ↦ by
    apply α₁.injective
    apply Subtype.ext
    have h1 : (α₁ (coord₁ (h₁ ^ r • v))).1 = T.projMinSet h₁ (h₁ ^ r • v) := by simp [coord₁]
    have h2 : (α₁ (coord₁ v)).1 = T.projMinSet h₁ v := by simp [coord₁]
    rw [h1, ← zpow_smul_projMinSet h₁ r v, ← h2, hh₁.zpow_smul_axisEquiv]
  have hcoord₂_zpow : ∀ (r : ℤ) (v : T.V),
      coord₂ (h₂ ^ r • v) = coord₂ v + r * T.translationLength h₂ := fun r v ↦ by
    apply α₂.injective
    apply Subtype.ext
    have h1 : (α₂ (coord₂ (h₂ ^ r • v))).1 = T.projMinSet h₂ (h₂ ^ r • v) := by simp [coord₂]
    have h2 : (α₂ (coord₂ v)).1 = T.projMinSet h₂ v := by simp [coord₂]
    rw [h1, ← zpow_smul_projMinSet h₂ r v, ← h2, hh₂.zpow_smul_axisEquiv]
  have hshift : ∀ (K L : ℕ) (c k : ℤ), 0 < L → c.natAbs ≤ K → k ≠ 0 →
      K < (c + ((2 * K + 1 : ℕ) : ℤ) * k * L).natAbs := fun K L c k hL hc hk ↦ by
    have hk_ge : 1 ≤ k.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk)
    have hmul : 2 * K + 1 ≤ (((2 * K + 1 : ℕ) : ℤ) * k * L).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      calc 2 * K + 1 = (2 * K + 1) * 1 * 1 := by ring
        _ ≤ (2 * K + 1) * k.natAbs * L :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hk_ge) hL
    omega
  refine ⟨2 * K₁ + 1, 2 * K₂ + 1, Nat.succ_pos _, Nat.succ_pos _,
    FreeGroup.injective_lift_of_ping_pong_pair (α := T.V) hX_ne hXY ?_ ?_⟩
  · intro k hk
    rintro _ ⟨y, hyY, rfl⟩
    have hy_notX : y ∉ X := Set.disjoint_right.mp hXY hyY
    have hy_le : (coord₁ y).natAbs ≤ K₁ := Nat.le_of_not_lt hy_notX
    change K₁ < (coord₁ ((h₁ ^ (2 * K₁ + 1)) ^ k • y)).natAbs
    rw [← zpow_natCast h₁, ← zpow_mul, hcoord₁_zpow]
    exact hshift K₁ (T.translationLength h₁) (coord₁ y) k (translationLength_pos_iff.mpr hh₁)
      hy_le hk
  · intro k hk
    rintro _ ⟨x, hxX, rfl⟩
    have hx_notY : x ∉ Y := Set.disjoint_left.mp hXY hxX
    have hx_le : (coord₂ x).natAbs ≤ K₂ := Nat.le_of_not_lt hx_notY
    change K₂ < (coord₂ ((h₂ ^ (2 * K₂ + 1)) ^ k • x)).natAbs
    rw [← zpow_natCast h₂, ← zpow_mul, hcoord₂_zpow]
    exact hshift K₂ (T.translationLength h₂) (coord₂ x) k (translationLength_pos_iff.mpr hh₂)
      hx_le hk

/-- **Axis-intersection dichotomy**: in a 1-acylindrical `G`-tree, any two hyperbolic elements
either share the same translation axis or admit positive powers freely generating a free group of
rank two. -/
theorem IsOneAcylindrical.eq_minSet_or_exists_injective_freeGroup_fin_two
    (hT : T.IsOneAcylindrical) {h₁ h₂ : G} (hh₁ : T.IsHyperbolic h₁) (hh₂ : T.IsHyperbolic h₂) :
    T.minSet h₁ = T.minSet h₂ ∨
      ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ Function.Injective (FreeGroup.lift ![h₁ ^ m, h₂ ^ n]) := by
  rcases Set.finite_or_infinite (T.minSet h₁ ∩ T.minSet h₂) with hfin | hinf
  · exact Or.inr (exists_injective_freeGroup_of_finite_inter hh₁ hh₂ hfin)
  · exact Or.inl (eq_minSet_of_infinite_inter hT hh₁ hh₂ hinf)

end AxisDichotomy

/-! ### Axis stabilizers in 1-acylindrical trees -/

section AxisStabilizer

variable {G : Type w} [Group G] (T : GTree.{u, v} G)

/-- The setwise stabilizer of the minimal displacement set `T.minSet h` in `G`. -/
def axisStabilizer (h : G) : Subgroup G where
  carrier := {g : G | g • T.minSet h = T.minSet h}
  mul_mem' {a b} ha hb := by
    change (a * b) • T.minSet h = T.minSet h
    rw [mul_smul, hb, ha]
  one_mem' := one_smul G (T.minSet h)
  inv_mem' {a} ha := by
    change a⁻¹ • T.minSet h = T.minSet h
    calc a⁻¹ • T.minSet h = a⁻¹ • (a • T.minSet h) := by rw [ha]
      _ = T.minSet h := inv_smul_smul a (T.minSet h)

/-- Definitional unfolding of the carrier of `TauCeti.GTree.axisStabilizer`. -/
theorem axisStabilizer_def (h : G) :
    (T.axisStabilizer h : Set G) = {g : G | g • T.minSet h = T.minSet h} := (rfl)

variable {T}

/-- Membership characterization for `TauCeti.GTree.axisStabilizer`. -/
@[simp, grind =] theorem mem_axisStabilizer_iff {h g : G} :
    g ∈ T.axisStabilizer h ↔ g • T.minSet h = T.minSet h := Iff.rfl

/-- Every element `h` belongs to `T.axisStabilizer h`. -/
theorem self_mem_axisStabilizer (h : G) : h ∈ T.axisStabilizer h :=
  T.smul_minSet_self h

/-- Any element commuting with `h` belongs to `T.axisStabilizer h`. -/
theorem mem_axisStabilizer_of_commute {h g : G} (hcomm : Commute g h) :
    g ∈ T.axisStabilizer h := by
  rw [mem_axisStabilizer_iff, ← T.minSet_conj h g, hcomm.eq, mul_inv_cancel_right]

/-- In a 1-acylindrical tree, an element fixing every vertex of a hyperbolic translation axis is
trivial. -/
theorem IsOneAcylindrical.eq_one_of_fixes_minSet (hT : T.IsOneAcylindrical) {h g : G}
    (hh : T.IsHyperbolic h) (hfix : ∀ v ∈ T.minSet h, g • v = v) : g = 1 := by
  by_contra hg
  have hle := hT.dist_le_one_of_mem_fixedBy hg
    (mem_fixedBy.mpr (hfix _ (hh.axisEquiv 0).2))
    (mem_fixedBy.mpr (hfix _ (hh.axisEquiv 2).2))
  rw [hh.dist_axisEquiv] at hle
  omega

/-- In a 1-acylindrical tree, an elliptic element commuting with a hyperbolic element is trivial. -/
theorem IsOneAcylindrical.eq_one_of_isElliptic_of_commute (hT : T.IsOneAcylindrical) {h g : G}
    (hh : T.IsHyperbolic h) (hcomm : Commute g h) (hg : T.IsElliptic g) : g = 1 := by
  by_contra hg1
  obtain ⟨v, hv⟩ := isElliptic_iff.mp hg
  have hv2 : g • (h ^ 2 • v) = h ^ 2 • v := by
    rw [← mul_smul, (hcomm.pow_right 2).eq, mul_smul, hv]
  have hle := hT.dist_le_one_of_mem_fixedBy hg1 (mem_fixedBy.mpr hv) (mem_fixedBy.mpr hv2)
  have hge := T.translationLength_le (h ^ 2) v
  rw [T.translationLength_pow] at hge
  have hpos := translationLength_pos_iff.mpr hh
  omega

private theorem int_isometry_form {f : ℤ → ℤ}
    (hf : ∀ m n : ℤ, (f m - f n).natAbs = (m - n).natAbs) :
    (∀ m : ℤ, f m = m + f 0) ∨ (∀ m : ℤ, f m = f 0 - m) := by
  rcases Int.natAbs_eq_iff.mp (hf 1 0) with h1 | h1
  · left
    intro m
    rcases Int.natAbs_eq_iff.mp (hf m 0) with _ | _ <;>
      rcases Int.natAbs_eq_iff.mp (hf m 1) with _ | _ <;> omega
  · right
    intro m
    rcases Int.natAbs_eq_iff.mp (hf m 0) with _ | _ <;>
      rcases Int.natAbs_eq_iff.mp (hf m 1) with _ | _ <;> omega

/-- If `T` is 1-acylindrical, `h` is hyperbolic, and `G` has no elements of order `2`, then
`T.axisStabilizer h` embeds into `Multiplicative ℤ` as pure translations along `hh.axisEquiv`. -/
theorem IsOneAcylindrical.exists_injective_hom_axisStabilizer_int (hT : T.IsOneAcylindrical)
    {h : G} (hh : T.IsHyperbolic h) (hnoinv : ∀ x : G, x ^ 2 = 1 → x = 1) :
    ∃ φ : ↥(T.axisStabilizer h) →* Multiplicative ℤ, Function.Injective φ ∧
      ∀ (x : T.axisStabilizer h) (m : ℤ),
        (x : G) • (hh.axisEquiv m).1 = (hh.axisEquiv (m + Multiplicative.toAdd (φ x))).1 := by
  let α := hh.axisEquiv
  have hmem : ∀ (x : T.axisStabilizer h) (m : ℤ), (x : G) • (α m).1 ∈ T.minSet h := fun x m ↦
    Eq.mp (congrArg ((x : G) • (α m).1 ∈ ·) (mem_axisStabilizer_iff.mp x.2))
      (Set.mem_smul_set.mpr ⟨(α m).1, (α m).2, rfl⟩)
  let f : T.axisStabilizer h → ℤ → ℤ := fun x m ↦ α.symm ⟨(x : G) • (α m).1, hmem x m⟩
  have hf_val : ∀ (x : T.axisStabilizer h) (m : ℤ), (α (f x m)).1 = (x : G) • (α m).1 :=
    fun x m ↦ by simp [f]
  have hf_iso : ∀ (x : T.axisStabilizer h) (m n : ℤ), (f x m - f x n).natAbs = (m - n).natAbs :=
    fun x m n ↦ by
      rw [← hh.dist_axisEquiv, hf_val, hf_val, dist_smul, hh.dist_axisEquiv]
  have hf_trans : ∀ (x : T.axisStabilizer h) (m : ℤ), f x m = m + f x 0 := fun x ↦ by
    rcases int_isometry_form (hf_iso x) with htr | hrefl
    · exact htr
    · exfalso
      have hsq_fix : ∀ v ∈ T.minSet h, (x : G) ^ 2 • v = v := fun v hv ↦ by
        obtain ⟨m, rfl⟩ : ∃ m : ℤ, (α m).1 = v := ⟨α.symm ⟨v, hv⟩, by simp [α]⟩
        rw [sq, mul_smul, ← hf_val x m, ← hf_val x (f x m), hrefl (f x m), hrefl m]
        congr 2; omega
      have hx1 : (x : G) = 1 := hnoinv (x : G) (hT.eq_one_of_fixes_minSet hh hsq_fix)
      have hf0 : f x 0 = 0 := by
        apply α.injective; apply Subtype.ext; rw [hf_val, hx1, one_smul]
      have hf1 : f x 1 = 1 := by
        apply α.injective; apply Subtype.ext; rw [hf_val, hx1, one_smul]
      have h1 := hrefl 1
      omega
  let φ : ↥(T.axisStabilizer h) →* Multiplicative ℤ :=
    { toFun := fun x ↦ Multiplicative.ofAdd (f x 0)
      map_one' := by
        have h0 : f 1 0 = 0 := by
          apply α.injective; apply Subtype.ext; rw [hf_val]; simp
        simp [h0]
      map_mul' := fun x y ↦ by
        have hmul : f (x * y) 0 = f x 0 + f y 0 := by
          apply α.injective; apply Subtype.ext
          rw [hf_val, Subgroup.coe_mul, mul_smul, ← hf_val y 0, ← hf_val x (f y 0),
            hf_trans x (f y 0), add_comm]
        rw [hmul, ofAdd_add] }
  have hact : ∀ (x : T.axisStabilizer h) (m : ℤ),
      (x : G) • (α m).1 = (α (m + Multiplicative.toAdd (φ x))).1 := fun x m ↦ by
    rw [← hf_val x m, hf_trans x m]; rfl
  refine ⟨φ, (injective_iff_map_eq_one φ).mpr fun x hx ↦ ?_, hact⟩
  apply Subtype.ext
  refine hT.eq_one_of_fixes_minSet hh fun v hv ↦ ?_
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, (α m).1 = v := ⟨α.symm ⟨v, hv⟩, by simp [α]⟩
  rw [hact x m, hx, toAdd_one, add_zero]

/-- Under 1-acylindricity and absence of order-`2` elements, the axis stabilizer of a hyperbolic
element is cyclic. -/
theorem IsOneAcylindrical.isCyclic_axisStabilizer (hT : T.IsOneAcylindrical) {h : G}
    (hh : T.IsHyperbolic h) (hnoinv : ∀ x : G, x ^ 2 = 1 → x = 1) :
    IsCyclic ↥(T.axisStabilizer h) := by
  obtain ⟨φ, hφ_inj, -⟩ := hT.exists_injective_hom_axisStabilizer_int hh hnoinv
  have hcyc_range : IsCyclic φ.range := Subgroup.isCyclic φ.range
  let e := MulEquiv.ofBijective φ.rangeRestrict
    ⟨fun a b hab ↦ hφ_inj (congrArg Subtype.val hab), φ.rangeRestrict_surjective⟩
  exact isCyclic_of_surjective e.symm e.symm.surjective

/-- Under 1-acylindricity and absence of order-`2` elements, the axis stabilizer of a hyperbolic
element is commutative. -/
theorem IsOneAcylindrical.isMulCommutative_axisStabilizer (hT : T.IsOneAcylindrical) {h : G}
    (hh : T.IsHyperbolic h) (hnoinv : ∀ x : G, x ^ 2 = 1 → x = 1) :
    IsMulCommutative ↥(T.axisStabilizer h) := by
  obtain ⟨φ, hφ_inj, -⟩ := hT.exists_injective_hom_axisStabilizer_int hh hnoinv
  exact ⟨⟨fun x y ↦ hφ_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩

/-- Under 1-acylindricity and absence of order-`2` elements, every nonidentity element of
`T.axisStabilizer h` is hyperbolic with the same translation axis `T.minSet h`. -/
theorem IsOneAcylindrical.isHyperbolic_of_mem_axisStabilizer (hT : T.IsOneAcylindrical) {h x : G}
    (hh : T.IsHyperbolic h) (hnoinv : ∀ y : G, y ^ 2 = 1 → y = 1)
    (hx : x ∈ T.axisStabilizer h) (hx1 : x ≠ 1) :
    T.IsHyperbolic x ∧ T.minSet x = T.minSet h := by
  have hcomm_sub := hT.isMulCommutative_axisStabilizer hh hnoinv
  have hcomm : Commute x h := by
    have hmul := hcomm_sub.is_comm.comm ⟨x, hx⟩ ⟨h, self_mem_axisStabilizer h⟩
    exact congrArg Subtype.val hmul
  have hx_hyp : T.IsHyperbolic x := by
    by_contra hnot
    exact hx1 (hT.eq_one_of_isElliptic_of_commute hh hcomm (not_isHyperbolic_iff.mp hnot))
  have hmin : T.minSet h = T.minSet x :=
    hx_hyp.eq_minSet_of_isometric_int
      (fun n v hv ↦ by
        have hxn : x ^ n ∈ T.axisStabilizer h := (T.axisStabilizer h).zpow_mem hx n
        rw [← mem_axisStabilizer_iff.mp hxn]
        exact Set.mem_smul_set.mpr ⟨v, hv, rfl⟩)
      hh.axisEquiv hh.dist_axisEquiv
  exact ⟨hx_hyp, hmin.symm⟩

/-- Under 1-acylindricity and absence of order-`2` elements, the axis stabilizer of a hyperbolic
element is a trivial-intersection (malnormal) subgroup of `G`. -/
theorem IsOneAcylindrical.isTISubgroup_axisStabilizer (hT : T.IsOneAcylindrical) {h : G}
    (hh : T.IsHyperbolic h) (hnoinv : ∀ y : G, y ^ 2 = 1 → y = 1) :
    TauCeti.IsTISubgroup (T.axisStabilizer h) := by
  refine TauCeti.isTISubgroup_iff.mpr fun g x hg hx hgx ↦ ?_
  by_contra hx1
  have hgx1 : g * x * g⁻¹ ≠ 1 := fun h0 ↦ hx1 (mul_eq_left.mp (mul_inv_eq_one.mp h0))
  have hmin_x := (hT.isHyperbolic_of_mem_axisStabilizer hh hnoinv hx hx1).2
  have hmin_gx := (hT.isHyperbolic_of_mem_axisStabilizer hh hnoinv hgx hgx1).2
  refine hg (mem_axisStabilizer_iff.mpr ?_)
  calc g • T.minSet h = g • T.minSet x := by rw [hmin_x]
    _ = T.minSet (g * x * g⁻¹) := (T.minSet_conj x g).symm
    _ = T.minSet h := hmin_gx

end AxisStabilizer

/-! ### Examples -/

section Examples

/-- `GTree.line` is a 1-acylindrical tree on `Multiplicative ℤ`. -/
theorem isOneAcylindrical_line : GTree.line.IsOneAcylindrical := by
  intro k e₁ _ hk he₁ _
  exact absurd (Subgroup.mem_bot.mp ((line_stabilizer_dart e₁) ▸ mem_stabilizer_iff.mpr he₁)) hk

/-- Pulling back `GTree.line` along the trivial homomorphism on `Multiplicative ℤ` yields a
`G`-tree that is not 1-acylindrical. -/
theorem not_isOneAcylindrical_comap_one_line :
    ¬ (GTree.line.comap (1 : Multiplicative ℤ →* Multiplicative ℤ)).IsOneAcylindrical := by
  intro h
  let T₀ := GTree.line.comap (1 : Multiplicative ℤ →* Multiplicative ℤ)
  let e₁ : T₀.E := ((0 : ℤ), true)
  let e₂ : T₀.E := ((1 : ℤ), true)
  have hge : T₀.toGeomEdge e₁ = T₀.toGeomEdge e₂ :=
    h (g := Multiplicative.ofAdd (1 : ℤ)) (by decide)
      (by rw [comap_smul_dart, MonoidHom.one_apply, one_smul])
      (by rw [comap_smul_dart, MonoidHom.one_apply, one_smul])
  rcases T₀.toGeomEdge_eq_toGeomEdge_iff.mp hge with h1 | h2
  · exact absurd (congrArg Prod.fst h1) (by decide)
  · have h2' : ((1 : ℤ), true) = SerreGraph.line.rev ((0 : ℤ), true) := h2
    rw [SerreGraph.line_rev] at h2'
    exact absurd (congrArg Prod.fst h2') (by decide)

end Examples

end TauCeti.GTree
