module

public import PaperLib.Combinatorics.GraphConvexity.Geodesic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs

import Mathlib.Tactic.FinCases

/-!
# Weakly Modular, Meshed, Pseudo-Modular, Helly, Bridged, and Weakly Bridged Graphs

This module develops metric graph classes on canonical `SimpleGraph V` carriers following
Bandelt–Mulder (1986), Farber–Jamison (1987), Soltan–Chepoi (1983), Chepoi (1989), Osajda (2013),
and Chepoi–Osajda (2015):

- **Metric balls and spheres**: `SimpleGraph.closedBall`, `SimpleGraph.sphere`, and
  `SimpleGraph.setClosedBall` with reachability-guarded distance characterizations.
- **Weakly modular and meshed graphs**: triangle condition `SimpleGraph.IsTriangleCond`,
  quadrangle condition `SimpleGraph.IsQuadrangleCond`, `SimpleGraph.IsWeaklyModular`, and
  `SimpleGraph.IsMeshed` (weak quadrangle condition `(QC⁻)`), proving `(QC⁻) → (TC)`,
  `IsWeaklyModular → IsMeshed`, and Chepoi's local-to-global convexity equivalence
  `SimpleGraph.IsMeshed.isConvexSet_iff_isLocallyGeodesicConvex`.
- **Pseudo-modular and Helly graphs**: `SimpleGraph.IsPseudoModular` and `SimpleGraph.IsHelly`,
  proving `IsHelly → IsPseudoModular → IsWeaklyModular → IsMeshed`.
- **Witnesses**: concrete non-vacuity and sharpness witnesses on `pathGraph 3` and `cycleGraph 5`.

## Main declarations

- `SimpleGraph.closedBall`, `SimpleGraph.sphere`, `SimpleGraph.setClosedBall`
- `SimpleGraph.IsTriangleCondAt`, `SimpleGraph.IsTriangleCond`, `SimpleGraph.IsQuadrangleCondAt`,
  `SimpleGraph.IsQuadrangleCond`, `SimpleGraph.IsWeaklyModularAt`, `SimpleGraph.IsWeaklyModular`,
  `SimpleGraph.IsMeshed`, `SimpleGraph.IsMeshed.isTriangleCond`,
  `SimpleGraph.IsWeaklyModular.isMeshed`,
  `SimpleGraph.IsMeshed.isConvexSet_iff_isLocallyGeodesicConvex`
- `SimpleGraph.IsPseudoModular`, `SimpleGraph.IsHelly`, `SimpleGraph.IsHelly.isPseudoModular`,
  `SimpleGraph.IsPseudoModular.isWeaklyModular`, `SimpleGraph.IsPseudoModular.isMeshed`
- `SimpleGraph.isHelly_pathGraph_three`, `SimpleGraph.isPseudoModular_pathGraph_three`,
  `SimpleGraph.not_isWeaklyModular_cycleGraph_five`
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Metric Balls, Spheres, and Set Neighborhoods -/

section BallsAndSpheres

variable {V : Type*} (G : SimpleGraph V)

/-- The closed ball `B_k(v)` of radius `k : ℕ` centered at `v` in `G`. -/
def closedBall (v : V) (k : ℕ) : Set V :=
  {x : V | G.Reachable v x ∧ G.dist v x ≤ k}

theorem closedBall_def (v : V) (k : ℕ) :
    G.closedBall v k = {x : V | G.Reachable v x ∧ G.dist v x ≤ k} := rfl

variable {G}

@[simp, grind =] theorem mem_closedBall_iff {v x : V} {k : ℕ} :
    x ∈ G.closedBall v k ↔ G.Reachable v x ∧ G.dist v x ≤ k := Iff.rfl

theorem mem_closedBall_iff_edist {v x : V} {k : ℕ} :
    x ∈ G.closedBall v k ↔ G.edist v x ≤ k := by
  rw [mem_closedBall_iff]
  refine ⟨fun ⟨hr, hd⟩ ↦ ?_, fun hed ↦ ?_⟩
  · rw [← hr.coe_dist_eq_edist]; exact Nat.cast_le.mpr hd
  · have hr : G.Reachable v x := edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (by simp) hed)
    refine ⟨hr, ENat.natCast_le_natCast.mp ?_⟩
    rw [hr.coe_dist_eq_edist]; exact hed

theorem mem_closedBall_self (G : SimpleGraph V) (v : V) (k : ℕ) :
    v ∈ G.closedBall v k := ⟨.rfl, by simp⟩

@[simp] theorem closedBall_zero (G : SimpleGraph V) (v : V) : G.closedBall v 0 = {v} := by
  ext x; simp only [mem_closedBall_iff, Nat.le_zero, Set.mem_singleton_iff]
  exact ⟨fun ⟨hr, hd⟩ ↦ (hr.dist_eq_zero_iff.mp hd).symm, fun h ↦ h ▸ ⟨.rfl, by simp⟩⟩

theorem closedBall_mono (v : V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    G.closedBall v k₁ ⊆ G.closedBall v k₂ :=
  fun _ ⟨hr, hd⟩ ↦ ⟨hr, hd.trans hk⟩

/-- The metric sphere `S_k(v)` of radius `k : ℕ` centered at `v` in `G`. -/
def sphere (G : SimpleGraph V) (v : V) (k : ℕ) : Set V :=
  {x : V | G.Reachable v x ∧ G.dist v x = k}

theorem sphere_def (G : SimpleGraph V) (v : V) (k : ℕ) :
    G.sphere v k = {x : V | G.Reachable v x ∧ G.dist v x = k} := rfl

@[simp, grind =] theorem mem_sphere_iff {v x : V} {k : ℕ} :
    x ∈ G.sphere v k ↔ G.Reachable v x ∧ G.dist v x = k := Iff.rfl

theorem mem_sphere_iff_edist {v x : V} {k : ℕ} :
    x ∈ G.sphere v k ↔ G.edist v x = k := by
  rw [mem_sphere_iff]
  refine ⟨fun ⟨hr, hd⟩ ↦ by rw [← hr.coe_dist_eq_edist, hd], fun hed ↦ ?_⟩
  have hr : G.Reachable v x := edist_ne_top_iff_reachable.mp (by rw [hed]; simp)
  refine ⟨hr, ENat.natCast_inj.mp ?_⟩
  rw [hr.coe_dist_eq_edist, hed]

theorem sphere_subset_closedBall (G : SimpleGraph V) (v : V) (k : ℕ) :
    G.sphere v k ⊆ G.closedBall v k :=
  fun _ ⟨hr, hd⟩ ↦ ⟨hr, hd.le⟩

/-- The closed `k`-ball `B_k(X)` around a vertex set `X : Set V`. -/
def setClosedBall (G : SimpleGraph V) (X : Set V) (k : ℕ) : Set V :=
  {v : V | ∃ x ∈ X, G.Reachable x v ∧ G.dist x v ≤ k}

theorem setClosedBall_def (G : SimpleGraph V) (X : Set V) (k : ℕ) :
    G.setClosedBall X k = {v : V | ∃ x ∈ X, G.Reachable x v ∧ G.dist x v ≤ k} := rfl

@[simp, grind =] theorem mem_setClosedBall_iff {X : Set V} {v : V} {k : ℕ} :
    v ∈ G.setClosedBall X k ↔ ∃ x ∈ X, G.Reachable x v ∧ G.dist x v ≤ k := Iff.rfl

@[simp] theorem setClosedBall_singleton (G : SimpleGraph V) (x : V) (k : ℕ) :
    G.setClosedBall {x} k = G.closedBall x k := by
  ext v; simp

@[simp] theorem setClosedBall_zero (G : SimpleGraph V) (X : Set V) :
    G.setClosedBall X 0 = X := by
  ext v; simp only [mem_setClosedBall_iff, Nat.le_zero]
  exact ⟨fun ⟨x, hx, hr, hd⟩ ↦ (hr.dist_eq_zero_iff.mp hd) ▸ hx,
    fun hv ↦ ⟨v, hv, .rfl, by simp⟩⟩

@[simp] theorem setClosedBall_empty (G : SimpleGraph V) (k : ℕ) :
    G.setClosedBall ∅ k = ∅ := by
  ext v; simp

theorem subset_setClosedBall (G : SimpleGraph V) (X : Set V) (k : ℕ) :
    X ⊆ G.setClosedBall X k :=
  fun x hx ↦ ⟨x, hx, .rfl, by simp⟩

theorem setClosedBall_mono {X Y : Set V} (hXY : X ⊆ Y) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    G.setClosedBall X k₁ ⊆ G.setClosedBall Y k₂ :=
  fun _ ⟨x, hx, hr, hd⟩ ↦ ⟨x, hXY hx, hr, hd.trans hk⟩

theorem setClosedBall_succ_eq (G : SimpleGraph V) (X : Set V) (k : ℕ) :
    G.setClosedBall X (k + 1) = G.setClosedBall (G.setClosedBall X k) 1 := by
  ext v; simp only [mem_setClosedBall_iff]
  constructor
  · rintro ⟨x, hx, hr, hd⟩
    by_cases hle : G.dist x v ≤ k
    · exact ⟨v, ⟨x, hx, hr, hle⟩, .rfl, by simp⟩
    · have heq : G.dist x v = k + 1 := by omega
      obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      let w := p.getVert k
      have hlt : k < p.length := by omega
      have hwv : G.Adj w v := by
        have hstep := p.adj_getVert_succ hlt
        have hlast : p.getVert (k + 1) = v := by
          rw [show k + 1 = p.length by omega, Walk.getVert_length]
        rwa [hlast] at hstep
      have hxw : G.Reachable x w := ⟨p.take k⟩
      have hdxw : G.dist x w ≤ k := (dist_le (p.take k)).trans (by simp [Walk.take_length, hlt.le])
      exact ⟨w, ⟨x, hx, hxw, hdxw⟩, hwv.reachable, (dist_eq_one_iff_adj.mpr hwv).le⟩
  · rintro ⟨w, ⟨x, hx, hxw, hdxw⟩, hwv, hdwv⟩
    exact ⟨x, hx, hxw.trans hwv, (hxw.dist_triangle_left v).trans (by omega)⟩

end BallsAndSpheres

/-! ### 2. Weakly Modular and Meshed Graphs -/

section WeaklyModularAndMeshed

variable {V : Type*} (G : SimpleGraph V)

/-- The **triangle condition** `TC(u)` at base vertex `u`: for every edge `v ~ w` with
`d(u, v) = d(u, w) > 1`, there is a common neighbor `x` of `v` and `w` with `d(u, x) + 1 = d(u, v)`.
-/
def IsTriangleCondAt (u : V) : Prop :=
  ∀ ⦃v w : V⦄, G.Adj v w → G.Reachable u v → 1 < G.dist u v → G.dist u v = G.dist u w →
    ∃ x : V, G.Adj x v ∧ G.Adj x w ∧ G.Reachable u x ∧ G.dist u x + 1 = G.dist u v

/-- A simple graph `G` satisfies the **triangle condition** `(TC)` if `TC(u)` holds for every
vertex `u`. -/
def IsTriangleCond : Prop := ∀ u : V, G.IsTriangleCondAt u

/-- The **quadrangle condition** `QC(u)` at base vertex `u`: for every `2`-path `v ~ z ~ w` with
`v ≠ w`, `v ≁ w`, and `2 ≤ d(u, v) = d(u, w) = d(u, z) - 1`, there is a common neighbor `x` of
`v` and `w` with `d(u, x) + 1 = d(u, v)`. -/
def IsQuadrangleCondAt (u : V) : Prop :=
  ∀ ⦃v w z : V⦄, G.Adj v z → G.Adj z w → v ≠ w → ¬ G.Adj v w →
    G.Reachable u z → 2 ≤ G.dist u v → G.dist u v = G.dist u w → G.dist u v + 1 = G.dist u z →
    ∃ x : V, G.Adj x v ∧ G.Adj x w ∧ G.Reachable u x ∧ G.dist u x + 1 = G.dist u v

/-- A simple graph `G` satisfies the **quadrangle condition** `(QC)` if `QC(u)` holds for every
vertex `u`. -/
def IsQuadrangleCond : Prop := ∀ u : V, G.IsQuadrangleCondAt u

/-- A simple graph `G` is **weakly modular with respect to `u`** if it satisfies `TC(u)` and
`QC(u)`. -/
def IsWeaklyModularAt (u : V) : Prop := G.IsTriangleCondAt u ∧ G.IsQuadrangleCondAt u

/-- A simple graph `G` is **weakly modular** if it satisfies `(TC)` and `(QC)` at every vertex. -/
def IsWeaklyModular : Prop := ∀ u : V, G.IsWeaklyModularAt u

/-- A simple graph `G` is **meshed** if it satisfies Chepoi's weak quadrangle condition `(QC⁻)`:
for any vertices `u, v, w` with `d(v, w) = 2`, there exists a common neighbor `x` of `v` and `w`
such that `2 * d(u, x) ≤ d(u, v) + d(u, w)`. -/
def IsMeshed : Prop :=
  ∀ ⦃u v w : V⦄, G.Reachable v w → G.dist v w = 2 → G.Reachable u v →
    ∃ x : V, G.Adj x v ∧ G.Adj x w ∧ 2 * G.dist u x ≤ G.dist u v + G.dist u w

variable {G}

theorem IsWeaklyModular.isTriangleCond (h : G.IsWeaklyModular) : G.IsTriangleCond :=
  fun u ↦ (h u).1

theorem IsWeaklyModular.isQuadrangleCond (h : G.IsWeaklyModular) : G.IsQuadrangleCond :=
  fun u ↦ (h u).2

private lemma exists_adj_dist_pred {u v : V} (hr : G.Reachable u v) (hpos : 0 < G.dist u v) :
    ∃ v' : V, G.Adj v' v ∧ G.Reachable u v' ∧ G.dist u v' + 1 = G.dist u v := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  let k := G.dist u v - 1
  have hlt : k < p.length := by omega
  have hwv : G.Adj (p.getVert k) v := by
    have hstep := p.adj_getVert_succ hlt
    have hlast : p.getVert (k + 1) = v := by
      rw [show k + 1 = p.length by omega, Walk.getVert_length]
    rwa [hlast] at hstep
  have hruw : G.Reachable u (p.getVert k) := ⟨p.take k⟩
  have hle : G.dist u (p.getVert k) ≤ k :=
    (dist_le (p.take k)).trans (by simp [Walk.take_length, hlt.le])
  have htri : G.dist u v ≤ G.dist u (p.getVert k) + 1 :=
    (hruw.dist_triangle_left v).trans (by rw [dist_eq_one_iff_adj.mpr hwv])
  exact ⟨p.getVert k, hwv, hruw, by omega⟩

private lemma dist_eq_two_of_not_adj {v w : V} (hne : v ≠ w) (hnadj : ¬ G.Adj v w)
    (hvw : G.Reachable v w) (hle : G.dist v w ≤ 2) : G.dist v w = 2 := by
  have h0 : G.dist v w ≠ 0 := fun h ↦ hne (hvw.dist_eq_zero_iff.mp h)
  have h1 : G.dist v w ≠ 1 := fun h ↦ hnadj (dist_eq_one_iff_adj.mp h)
  omega

/-- Every meshed graph satisfies the triangle condition `(TC)`. -/
theorem IsMeshed.isTriangleCond (hG : G.IsMeshed) : G.IsTriangleCond := by
  suffices h : ∀ (k : ℕ) (u v w : V), G.Adj v w → G.Reachable u v →
      G.dist u v = k → 1 < k → G.dist u w = k →
      ∃ x : V, G.Adj x v ∧ G.Adj x w ∧ G.Reachable u x ∧ G.dist u x + 1 = k from
    fun u v w hvw hruv hgt heq ↦ h (G.dist u v) u v w hvw hruv rfl hgt heq.symm
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u v w hvw hruv hduv hk hduw
    have hruw : G.Reachable u w := hruv.trans hvw.reachable
    by_cases hk2 : k = 2
    · subst hk2
      obtain ⟨x, hxu, hxv, hle⟩ := hG hruv hduv hruw.symm
      have hdxu : G.dist u x = 1 := dist_eq_one_iff_adj.mpr hxu.symm
      have hdxw : G.dist w x ≤ 1 := by
        rw [dist_comm (u := w) (v := u), hduw, dist_comm (u := w) (v := v),
          dist_eq_one_iff_adj.mpr hvw] at hle
        omega
      have hne : w ≠ x := fun h ↦ by subst h; omega
      have hrxw : G.Reachable w x := hruw.symm.trans hxu.symm.reachable
      have hxw : G.Adj x w :=
        (dist_eq_one_iff_adj.mp (by have := hrxw.dist_eq_zero_iff.not.mpr hne; omega)).symm
      exact ⟨x, hxv, hxw, hxu.symm.reachable, by omega⟩
    · obtain ⟨v', hv'v, hruv', hdv'⟩ := exists_adj_dist_pred hruv (by omega)
      by_cases hv'w : G.Adj v' w
      · exact ⟨v', hv'v, hv'w, hruv', by omega⟩
      · have hnev'w : v' ≠ w := fun h ↦ by subst h; omega
        have hrv'w : G.Reachable v' w := hv'v.reachable.trans hvw.reachable
        have hdv'w : G.dist v' w = 2 := dist_eq_two_of_not_adj hnev'w hv'w hrv'w
          ((hv'v.reachable.dist_triangle_left w).trans
            (by rw [dist_eq_one_iff_adj.mpr hv'v, dist_eq_one_iff_adj.mpr hvw]))
        obtain ⟨y, hyv', hyw, hle1⟩ := hG hrv'w hdv'w hruv'
        have hruy : G.Reachable u y := hruv'.trans hyv'.symm.reachable
        have hduy_le : G.dist u y ≤ k - 1 := by omega
        have hduy_ge : k ≤ G.dist u y + 1 :=
          hduw ▸ (hruy.dist_triangle_left w).trans (by rw [dist_eq_one_iff_adj.mpr hyw])
        have hduy : G.dist u y = k - 1 := by omega
        obtain ⟨z, hzy, hzv', hruz, hdz⟩ := ih (k - 1) (by omega) u y v' hyv' hruy hduy (by omega)
          (by omega)
        have hnzw : ¬ G.Adj z w := fun hzw ↦ by
          have := (hruz.dist_triangle_left w).trans (by rw [dist_eq_one_iff_adj.mpr hzw]); omega
        have hnezw : z ≠ w := fun h ↦ by subst h; omega
        have hrzw : G.Reachable z w := hzy.reachable.trans hyw.reachable
        have hdzw : G.dist z w = 2 := dist_eq_two_of_not_adj hnezw hnzw hrzw
          ((hzy.reachable.dist_triangle_left w).trans
            (by rw [dist_eq_one_iff_adj.mpr hzy, dist_eq_one_iff_adj.mpr hyw]))
        obtain ⟨x, hxz, hxw, hle2⟩ := hG hrzw hdzw (hv'v.symm.reachable.trans hzv'.symm.reachable)
        have hdvz : G.dist v z ≤ 2 := (hv'v.symm.reachable.dist_triangle_left z).trans
          (by rw [dist_eq_one_iff_adj.mpr hv'v.symm, dist_eq_one_iff_adj.mpr hzv'.symm])
        have hdvw : G.dist v w = 1 := dist_eq_one_iff_adj.mpr hvw
        have hdvx_le : G.dist v x ≤ 1 := by omega
        have hrux : G.Reachable u x := hruz.trans hxz.symm.reachable
        have hdux_le : G.dist u x ≤ k - 1 := (hruz.dist_triangle_left x).trans
          (by rw [dist_eq_one_iff_adj.mpr hxz.symm]; omega)
        have hnev_x : v ≠ x := fun h ↦ by subst h; omega
        have hrvx : G.Reachable v x := hruv.symm.trans hrux
        have hxv : G.Adj x v :=
          (dist_eq_one_iff_adj.mp (by have := hrvx.dist_eq_zero_iff.not.mpr hnev_x; omega)).symm
        have hdux_ge : k ≤ G.dist u x + 1 :=
          hduv ▸ (hrux.dist_triangle_left v).trans (by rw [dist_eq_one_iff_adj.mpr hxv])
        exact ⟨x, hxv, hxw, hrux, by omega⟩

/-- Every weakly modular graph is meshed. -/
theorem IsWeaklyModular.isMeshed (hG : G.IsWeaklyModular) : G.IsMeshed := by
  intro u v w hvw hdv_w hruv
  obtain ⟨p, hp⟩ := hvw.exists_walk_length_eq_dist
  rw [hdv_w] at hp
  have hlt1 : 1 < p.length := by omega
  let z := p.getVert 1
  have hvz : G.Adj v z := by
    have h0 := p.adj_getVert_succ (i := 0) (by omega)
    simpa [z] using h0
  have hzw : G.Adj z w := by
    have h1 := p.adj_getVert_succ (i := 1) (by omega)
    have h2 : p.getVert 2 = w := by rw [← hp, Walk.getVert_length]
    rwa [h2] at h1
  have hnev_w : v ≠ w := fun h ↦ by subst h; simp at hdv_w
  have hnav_w : ¬ G.Adj v w := fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at hdv_w; omega
  have hruz : G.Reachable u z := hruv.trans hvz.reachable
  have hruw : G.Reachable u w := hruz.trans hzw.reachable
  have hd_vz : G.dist v z = 1 := dist_eq_one_iff_adj.mpr hvz
  have hd_zw : G.dist z w = 1 := dist_eq_one_iff_adj.mpr hzw
  have h1 : G.dist u v ≤ G.dist u z + 1 :=
    (hruz.dist_triangle_left v).trans (by rw [dist_comm (u := z) (v := v), hd_vz])
  have h2 : G.dist u z ≤ G.dist u v + 1 :=
    (hruv.dist_triangle_left z).trans (by rw [hd_vz])
  have h3 : G.dist u w ≤ G.dist u z + 1 :=
    (hruz.dist_triangle_left w).trans (by rw [hd_zw])
  have h4 : G.dist u z ≤ G.dist u w + 1 :=
    (hruw.dist_triangle_left z).trans (by rw [dist_comm (u := w) (v := z), hd_zw])
  by_cases hle : 2 * G.dist u z ≤ G.dist u v + G.dist u w
  · exact ⟨z, hvz.symm, hzw, hle⟩
  · by_cases heq_vw : G.dist u v = G.dist u w
    · have hdz_gt : G.dist u v + 1 = G.dist u z := by omega
      by_cases h1v : G.dist u v ≤ 1
      · have h0v : G.dist u v ≠ 0 := fun h ↦ by
          have huv := hruv.dist_eq_zero_iff.mp h; subst huv; omega
        have huv : G.Adj u v := dist_eq_one_iff_adj.mp (by omega)
        have huw : G.Adj u w := dist_eq_one_iff_adj.mp (by omega)
        exact ⟨u, huv, huw, by simp⟩
      · obtain ⟨x, hxv, hxw, _, hdx⟩ :=
          (hG u).2 hvz hzw hnev_w hnav_w hruz (by omega) heq_vw hdz_gt
        exact ⟨x, hxv, hxw, by omega⟩
    · suffices h_asym : ∀ (a b : V), G.Adj a z → G.Adj z b → a ≠ b → ¬ G.Adj a b →
          G.Reachable u a → G.dist u a + 1 = G.dist u z → G.dist u b = G.dist u z →
          ∃ x : V, G.Adj x a ∧ G.Adj x b ∧ 2 * G.dist u x ≤ G.dist u a + G.dist u b by
        by_cases hlt_vw : G.dist u v < G.dist u w
        · exact h_asym v w hvz hzw hnev_w hnav_w hruv (by omega) (by omega)
        · obtain ⟨x, hxw, hxv, hle'⟩ :=
            h_asym w v hzw.symm hvz.symm hnev_w.symm (fun h ↦ hnav_w h.symm)
              hruw (by omega) (by omega)
          exact ⟨x, hxv, hxw, by omega⟩
      intro a b haz hzb hab hnab hrua hda hdb
      have hrub : G.Reachable u b := hruz.trans hzb.reachable
      have h0a : G.dist u a ≠ 0 := fun h ↦ by
        have hua := hrua.dist_eq_zero_iff.mp h; subst hua
        have hdz1 : G.dist u z = 1 := dist_eq_one_iff_adj.mpr haz
        have hdb2 : G.dist u b = 2 := dist_eq_two_of_not_adj hab hnab hrub
          ((haz.reachable.dist_triangle_left b).trans
            (by rw [hdz1, dist_eq_one_iff_adj.mpr hzb]))
        rw [hdz1, hdb2] at hdb
        contradiction
      have hdz_gt : 1 < G.dist u z := by omega
      obtain ⟨y, hyz, hyb, hruy, hdy⟩ := (hG u).1 hzb hruz hdz_gt hdb.symm
      by_cases hya : G.Adj y a
      · exact ⟨y, hya, hyb, by omega⟩
      · have hneya : y ≠ a := fun h ↦ by subst h; exact hnab hyb
        by_cases h1a : G.dist u a = 1
        · have hua : G.Adj u a := dist_eq_one_iff_adj.mp h1a
          have huy : G.Adj u y := dist_eq_one_iff_adj.mp (by omega)
          have hbu : G.dist b u = 2 := by rw [dist_comm]; omega
          have hba : G.dist b a = 2 := dist_eq_two_of_not_adj hab.symm (fun h ↦ hnab h.symm)
            (hrub.symm.trans hrua) ((hzb.symm.reachable.dist_triangle_left a).trans
              (by rw [dist_eq_one_iff_adj.mpr hzb.symm, dist_eq_one_iff_adj.mpr haz.symm]))
          obtain ⟨x, hxu, hxa, _, hdx_b⟩ := (hG b).1 hua hrub.symm (by omega) (by omega)
          have hxb : G.Adj x b := (dist_eq_one_iff_adj.mp (by omega)).symm
          have hdux : G.dist u x = 1 := dist_eq_one_iff_adj.mpr hxu.symm
          exact ⟨x, hxa, hxb, by omega⟩
        · obtain ⟨x, hxz, hxa, hrux, hdx⟩ :=
            (hG u).2 hyz haz.symm hneya hya hruz (by omega) (by omega) hdy
          by_cases hxb : G.Adj x b
          · exact ⟨x, hxa, hxb, by omega⟩
          · have hnexb : x ≠ b := fun h ↦ by subst h; omega
            have hrbx : G.Reachable b x := hrub.symm.trans hrux
            have hdbx : G.dist b x = 2 := dist_eq_two_of_not_adj hnexb.symm (fun h ↦ hxb h.symm)
              hrbx ((hyb.symm.reachable.dist_triangle_left x).trans
                (by rw [dist_eq_one_iff_adj.mpr hyb.symm, dist_comm (u := y) (v := x),
                  dist_eq_one_iff_adj.mpr hxz]))
            have hdb_a : G.dist b a = 2 := dist_eq_two_of_not_adj hab.symm (fun h ↦ hnab h.symm)
              (hrub.symm.trans hrua) ((hzb.symm.reachable.dist_triangle_left a).trans
                (by rw [dist_eq_one_iff_adj.mpr hzb.symm, dist_eq_one_iff_adj.mpr haz.symm]))
            obtain ⟨x', hx'x, hx'a, _, hdx'b⟩ :=
              (hG b).1 hxa hrbx (by omega) (by omega)
            have hx'b : G.Adj x' b := (dist_eq_one_iff_adj.mp (by omega)).symm
            have hrux' : G.Reachable u x' := hrux.trans hx'x.symm.reachable
            have hdux'_le : G.dist u x' ≤ G.dist u a := (hrux.dist_triangle_left x').trans
              (by rw [dist_comm (u := x) (v := x'), dist_eq_one_iff_adj.mpr hx'x]; omega)
            exact ⟨x', hx'a, hx'b, by omega⟩

private lemma mem_geodesicInterval_of_dist_add {u v w : V} (huw : G.Reachable u w)
    (hwv : G.Reachable w v) (hd : G.dist u w + G.dist w v = G.dist u v) :
    w ∈ geodesicInterval G u v :=
  mem_geodesicInterval_iff_dist.mpr ⟨huw, hwv, hd⟩

/-- **Chepoi's local-to-global convexity theorem**: in a meshed graph `G`, a connected induced
subgraph `S : Set V` is geodesically convex if and only if it is locally geodesically convex. -/
theorem IsMeshed.isConvexSet_iff_isLocallyGeodesicConvex (hG : G.IsMeshed) {S : Set V}
    (hconn : (G.induce S).Connected) :
    IsConvexSet G S ↔ G.IsLocallyGeodesicConvex S := by
  refine ⟨IsConvexSet.isLocallyGeodesicConvex, fun hloc ↦ ?_⟩
  rw [isConvexSet_iff_geodesicInterval_subset]
  suffices hL : ∀ (L : ℕ) (u v : V) (hu : u ∈ S) (hv : v ∈ S),
      (G.induce S).dist ⟨u, hu⟩ ⟨v, hv⟩ = L →
      G.dist u v = L ∧ geodesicInterval G u v ⊆ S from
    fun u v hu hv ↦ (hL ((G.induce S).dist ⟨u, hu⟩ ⟨v, hv⟩) u v hu hv rfl).2
  have h_dist_le : ∀ {a b : S}, (G.induce S).Reachable a b →
      G.dist a.1 b.1 ≤ (G.induce S).dist a b := by
    intro a b hr
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    exact (dist_le (p.map (Embedding.induce S).toHom)).trans (by rw [Walk.length_map, hp])
  intro L; induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro u v hu hv hdSL
    have hrS : (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := hconn ⟨u, hu⟩ ⟨v, hv⟩
    have hruv : G.Reachable u v := hrS.map (Embedding.induce S).toHom
    rcases eq_or_ne L 0 with rfl | hL0
    · obtain huv_eq := hrS.dist_eq_zero_iff.mp hdSL
      obtain rfl : u = v := congrArg Subtype.val huv_eq
      exact ⟨by simp, by simp [hu]⟩
    · rcases eq_or_ne L 1 with rfl | hL1
      · have hadjS : (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ := dist_eq_one_iff_adj.mp hdSL
        have hadj : G.Adj u v := hadjS
        refine ⟨dist_eq_one_iff_adj.mpr hadj, ?_⟩
        rw [geodesicInterval_of_adj hadj]; rintro z (rfl | rfl) <;> assumption
      · rcases eq_or_ne L 2 with rfl | hL2
        · have hne : u ≠ v := fun h ↦ by
            have : (⟨u, hu⟩ : S) = ⟨v, hv⟩ := Subtype.ext h
            rw [this, dist_self] at hdSL; omega
          have hna : ¬ G.Adj u v := fun hadj ↦ by
            have hadjS : (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
            rw [dist_eq_one_iff_adj.mpr hadjS] at hdSL; omega
          have hduv2 : G.dist u v = 2 := dist_eq_two_of_not_adj hne hna hruv
            ((h_dist_le hrS).trans hdSL.le)
          exact ⟨hduv2, hloc hu hv (by rw [← hruv.coe_dist_eq_edist, hduv2]; rfl)⟩
        · have hL3 : 3 ≤ L := by omega
          obtain ⟨p₀, hp₀⟩ := hrS.exists_walk_length_eq_dist
          rw [hdSL] at hp₀
          let s := p₀.getVert (L - 1)
          have hsvS : (G.induce S).Adj s ⟨v, hv⟩ := by
            have hs := p₀.adj_getVert_succ (i := L - 1) (by omega)
            have hl : p₀.getVert (L - 1 + 1) = ⟨v, hv⟩ := by
              rw [show L - 1 + 1 = p₀.length by omega, Walk.getVert_length]
            rwa [hl] at hs
          have hsv : G.Adj s.1 v := hsvS
          have hdsS : (G.induce S).dist ⟨u, hu⟩ s = L - 1 := by
            have h1 : (G.induce S).dist ⟨u, hu⟩ s ≤ L - 1 :=
              (dist_le (p₀.take (L - 1))).trans (by simp [Walk.take_length, hp₀])
            have h2 : L ≤ (G.induce S).dist ⟨u, hu⟩ s + 1 :=
              hdSL ▸ ((p₀.take (L - 1)).reachable.dist_triangle_left ⟨v, hv⟩).trans
                (by rw [dist_eq_one_iff_adj.mpr hsvS])
            omega
          obtain ⟨hdus, hIs⟩ := ih (L - 1) (by omega) u s.1 hu s.2 hdsS
          have hrus : G.Reachable u s.1 := hruv.trans hsv.symm.reachable
          have hduv_cases : G.dist u v = L - 2 ∨ G.dist u v = L - 1 ∨ G.dist u v = L := by
            have h1 := (hrus.dist_triangle_left v).trans (by rw [dist_eq_one_iff_adj.mpr hsv])
            have h2 := (hruv.dist_triangle_left s.1).trans
              (by rw [dist_comm (u := v) (v := s.1), dist_eq_one_iff_adj.mpr hsv])
            omega
          rcases hduv_cases with hduv_m2 | hduv_m1 | hduv_eq
          · exfalso
            obtain ⟨gw, hgw⟩ := hruv.exists_walk_length_eq_dist
            have hgw_all : ∀ z ∈ gw.support, z ∈ S := fun z hz ↦ by
              obtain ⟨t, rfl, _⟩ := Walk.mem_support_iff_exists_getVert.mp hz
              obtain ⟨hruz, hrzv, hsum_z⟩ := mem_geodesicInterval_iff_dist.mp
                (mem_geodesicInterval_iff_exists_walk_length_eq_dist.mpr
                  ⟨gw, hgw, gw.getVert_mem_support t⟩)
              have h1 := (hrzv.dist_triangle_left s.1).trans
                (by rw [dist_comm (u := v) (v := s.1), dist_eq_one_iff_adj.mpr hsv])
              have h2 := hruz.dist_triangle_left s.1
              exact hIs (mem_geodesicInterval_of_dist_add hruz (hrzv.trans hsv.symm.reachable)
                (by omega))
            let gwS : (G.induce S).Walk ⟨u, hu⟩ ⟨v, hv⟩ := gw.induce S hgw_all
            have hgwS_len : gwS.length = gw.length := by
              have h_aux : ∀ {a b : V} (q : G.Walk a b) (hq : ∀ z ∈ q.support, z ∈ S),
                  (q.induce S hq).length = q.length := by
                intro a b q; induction q with
                | nil => intro _; rfl
                | cons _ _ ihq => intro hq; simp [Walk.induce, ihq]
              exact h_aux gw hgw_all
            have hle := (dist_le gwS).trans (by omega : gwS.length ≤ L - 2)
            omega
          · exfalso
            obtain ⟨x, hxs, hxv, hrux, hdx⟩ :=
              hG.isTriangleCond u hsv hrus (by omega) (hdus.trans hduv_m1.symm)
            have hxIs : x ∈ geodesicInterval G u s.1 :=
              mem_geodesicInterval_of_dist_add hrux hxs.reachable
                (by rw [dist_eq_one_iff_adj.mpr hxs]; omega)
            have hxS : x ∈ S := hIs hxIs
            obtain ⟨qx, hqx⟩ := hrux.exists_walk_length_eq_dist
            have hqx_all : ∀ z ∈ qx.support, z ∈ S := fun z hz ↦ by
              obtain ⟨t, rfl, _⟩ := Walk.mem_support_iff_exists_getVert.mp hz
              obtain ⟨hruz, hrzx, hsum_z⟩ := mem_geodesicInterval_iff_dist.mp
                (mem_geodesicInterval_iff_exists_walk_length_eq_dist.mpr
                  ⟨qx, hqx, qx.getVert_mem_support t⟩)
              have h1 := (hrzx.dist_triangle_left s.1).trans
                (by rw [dist_eq_one_iff_adj.mpr hxs])
              have h2 := hruz.dist_triangle_left s.1
              exact hIs (mem_geodesicInterval_of_dist_add hruz (hrzx.trans hxs.reachable)
                (by omega))
            let qxS : (G.induce S).Walk ⟨u, hu⟩ ⟨x, hxS⟩ := qx.induce S hqx_all
            have hqxS_len : qxS.length = qx.length := by
              have h_aux : ∀ {a b : V} (q : G.Walk a b) (hq : ∀ z ∈ q.support, z ∈ S),
                  (q.induce S hq).length = q.length := by
                intro a b q; induction q with
                | nil => intro _; rfl
                | cons _ _ ihq => intro hq; simp [Walk.induce, ihq]
              exact h_aux qx hqx_all
            have hdxS_le : (G.induce S).dist ⟨u, hu⟩ ⟨x, hxS⟩ ≤ L - 2 :=
              (dist_le qxS).trans (by omega)
            have hxvS : (G.induce S).Adj ⟨x, hxS⟩ ⟨v, hv⟩ := hxv
            have h2 := ((hconn ⟨u, hu⟩ ⟨x, hxS⟩).dist_triangle_left ⟨v, hv⟩).trans
              (by rw [dist_eq_one_iff_adj.mpr hxvS])
            omega
          · refine ⟨hduv_eq, fun z hz ↦ ?_⟩
            rcases eq_or_ne z v with rfl | hzv
            · exact hv
            · obtain ⟨hr_uz, hr_zv, hsum⟩ := mem_geodesicInterval_iff_dist.mp hz
              obtain ⟨y, hyv, hruy_z, hdyz⟩ :=
                exists_adj_dist_pred hr_zv
                  (Nat.pos_of_ne_zero (hr_zv.dist_eq_zero_iff.not.mpr hzv))
              have hruy : G.Reachable u y := hr_uz.trans hruy_z
              have hduy : G.dist u y = L - 1 := by
                have hle1 : G.dist u y ≤ L - 1 := (hr_uz.dist_triangle_left y).trans (by omega)
                have hle2 : L ≤ G.dist u y + 1 :=
                  hduv_eq ▸ (hruy.dist_triangle_left v).trans (by rw [dist_eq_one_iff_adj.mpr hyv])
                omega
              have h_distS_of_sub : ∀ {a b : V} (ha : a ∈ S) (hb : b ∈ S),
                  G.Reachable a b → geodesicInterval G a b ⊆ S →
                  (G.induce S).dist ⟨a, ha⟩ ⟨b, hb⟩ ≤ G.dist a b := by
                intro a b ha hb hrab hIab
                obtain ⟨q₀, hq₀⟩ := hrab.exists_walk_length_eq_dist
                have hq₀_all : ∀ z' ∈ q₀.support, z' ∈ S := fun z' hz' ↦
                  hIab (mem_geodesicInterval_iff_exists_walk_length_eq_dist.mpr ⟨q₀, hq₀, hz'⟩)
                let q₀S : (G.induce S).Walk ⟨a, ha⟩ ⟨b, hb⟩ := q₀.induce S hq₀_all
                have hq₀S_len : q₀S.length = q₀.length := by
                  have h_aux : ∀ {c d : V} (q : G.Walk c d) (hq : ∀ z' ∈ q.support, z' ∈ S),
                      (q.induce S hq).length = q.length := by
                    intro c d q; induction q with
                    | nil => intro _; rfl
                    | cons _ _ ihq => intro hq; simp [Walk.induce, ihq]
                  exact h_aux q₀ hq₀_all
                exact (dist_le q₀S).trans (by omega)
              have h_sub_s : ∀ {w : V}, w ∈ geodesicInterval G u s.1 →
                  geodesicInterval G u w ⊆ S := by
                intro w hw z' hz'
                obtain ⟨hruw, hrws, hsum_w⟩ := mem_geodesicInterval_iff_dist.mp hw
                obtain ⟨hruz', hrz'w, hsum_z'⟩ := mem_geodesicInterval_iff_dist.mp hz'
                have htri := hrws.dist_triangle_right z'
                have htri2 := (hrz'w.trans hrws).dist_triangle_right u
                exact hIs (mem_geodesicInterval_of_dist_add hruz' (hrz'w.trans hrws) (by omega))
              obtain ⟨hyS, hdyS_le⟩ : ∃ hyS : y ∈ S,
                  (G.induce S).dist ⟨u, hu⟩ ⟨y, hyS⟩ ≤ L - 1 := by
                by_cases hys : y = s.1
                · obtain rfl := hys
                  exact ⟨s.2, hdsS.le⟩
                · by_cases hadj_ys : G.Adj y s.1
                  · obtain ⟨w, hwy, hws, hruw, hdw⟩ :=
                      hG.isTriangleCond u hadj_ys hruy (by omega) (hduy.trans hdus.symm)
                    have hwIs : w ∈ geodesicInterval G u s.1 :=
                      mem_geodesicInterval_of_dist_add hruw hws.reachable
                        (by rw [dist_eq_one_iff_adj.mpr hws]; omega)
                    have hwS : w ∈ S := hIs hwIs
                    have hdwv : G.dist w v = 2 := dist_eq_two_of_not_adj
                      (fun h ↦ by subst h; omega)
                      (fun hwv ↦ by
                        have := (hruw.dist_triangle_left v).trans
                          (by rw [dist_eq_one_iff_adj.mpr hwv]); omega)
                      (hruw.symm.trans hruv)
                      ((hwy.reachable.dist_triangle_left v).trans
                        (by rw [dist_eq_one_iff_adj.mpr hwy, dist_eq_one_iff_adj.mpr hyv]))
                    have hyS : y ∈ S := hloc hwS hv
                      (by rw [← (hruw.symm.trans hruv).coe_dist_eq_edist, hdwv]; rfl)
                      (mem_geodesicInterval_of_dist_add hwy.reachable hyv.reachable
                        (by rw [dist_eq_one_iff_adj.mpr hwy, dist_eq_one_iff_adj.mpr hyv, hdwv]))
                    have hwyS : (G.induce S).Adj ⟨w, hwS⟩ ⟨y, hyS⟩ := hwy
                    have h1 := hwyS.symm.reachable.dist_triangle_left ⟨u, hu⟩
                    have hc1 : (G.induce S).dist ⟨u, hu⟩ ⟨y, hyS⟩ =
                        (G.induce S).dist ⟨y, hyS⟩ ⟨u, hu⟩ := dist_comm
                    have hc2 : (G.induce S).dist ⟨u, hu⟩ ⟨w, hwS⟩ =
                        (G.induce S).dist ⟨w, hwS⟩ ⟨u, hu⟩ := dist_comm
                    rw [← hc1, ← hc2, dist_eq_one_iff_adj.mpr hwyS.symm] at h1
                    have h2 := h_distS_of_sub hu hwS hruw (h_sub_s hwIs)
                    exact ⟨hyS, by omega⟩
                  · have hrys : G.Reachable y s.1 := hyv.reachable.trans hsv.symm.reachable
                    have hdys : G.dist y s.1 = 2 := dist_eq_two_of_not_adj hys hadj_ys hrys
                      ((hyv.reachable.dist_triangle_left s.1).trans
                        (by rw [dist_eq_one_iff_adj.mpr hyv,
                          dist_comm (u := v) (v := s.1), dist_eq_one_iff_adj.mpr hsv]))
                    obtain ⟨x, hxy, hxs, hle_x⟩ := hG hrys hdys hruy
                    have hrux : G.Reachable u x := hruy.trans hxy.symm.reachable
                    have hdux_ge : L - 2 ≤ G.dist u x := by
                      have := (hrux.dist_triangle_left s.1).trans
                        (by rw [dist_eq_one_iff_adj.mpr hxs]); omega
                    by_cases hdux_eq : G.dist u x = L - 2
                    · have hxIs : x ∈ geodesicInterval G u s.1 :=
                        mem_geodesicInterval_of_dist_add hrux hxs.reachable
                          (by rw [dist_eq_one_iff_adj.mpr hxs]; omega)
                      have hxS : x ∈ S := hIs hxIs
                      have hdxv : G.dist x v = 2 := dist_eq_two_of_not_adj
                        (fun h ↦ by subst h; omega)
                        (fun hxv ↦ by
                          have := (hrux.dist_triangle_left v).trans
                            (by rw [dist_eq_one_iff_adj.mpr hxv]); omega)
                        (hrux.symm.trans hruv)
                        ((hxy.reachable.dist_triangle_left v).trans
                          (by rw [dist_eq_one_iff_adj.mpr hxy, dist_eq_one_iff_adj.mpr hyv]))
                      have hyS : y ∈ S := hloc hxS hv
                        (by rw [← (hrux.symm.trans hruv).coe_dist_eq_edist, hdxv]; rfl)
                        (mem_geodesicInterval_of_dist_add hxy.reachable hyv.reachable
                          (by rw [dist_eq_one_iff_adj.mpr hxy, dist_eq_one_iff_adj.mpr hyv, hdxv]))
                      have hxyS : (G.induce S).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := hxy
                      have h1 := hxyS.symm.reachable.dist_triangle_left ⟨u, hu⟩
                      have hc1 : (G.induce S).dist ⟨u, hu⟩ ⟨y, hyS⟩ =
                          (G.induce S).dist ⟨y, hyS⟩ ⟨u, hu⟩ := dist_comm
                      have hc2 : (G.induce S).dist ⟨u, hu⟩ ⟨x, hxS⟩ =
                          (G.induce S).dist ⟨x, hxS⟩ ⟨u, hu⟩ := dist_comm
                      rw [← hc1, ← hc2, dist_eq_one_iff_adj.mpr hxyS.symm] at h1
                      have h2 := h_distS_of_sub hu hxS hrux (h_sub_s hxIs)
                      exact ⟨hyS, by omega⟩
                    · have hdux : G.dist u x = L - 1 := by omega
                      obtain ⟨x', hx'x, hx's, hrux', hdx'⟩ :=
                        hG.isTriangleCond u hxs hrux (by omega) (by omega)
                      have hx'Is : x' ∈ geodesicInterval G u s.1 :=
                        mem_geodesicInterval_of_dist_add hrux' hx's.reachable
                          (by rw [dist_eq_one_iff_adj.mpr hx's]; omega)
                      have hx'S : x' ∈ S := hIs hx'Is
                      have hdx'v : G.dist x' v = 2 := dist_eq_two_of_not_adj
                        (fun h ↦ by subst h; omega)
                        (fun hx'v ↦ by
                          have := (hrux'.dist_triangle_left v).trans
                            (by rw [dist_eq_one_iff_adj.mpr hx'v]); omega)
                        (hrux'.symm.trans hruv)
                        ((hx's.reachable.dist_triangle_left v).trans
                          (by rw [dist_eq_one_iff_adj.mpr hx's, dist_eq_one_iff_adj.mpr hsv]))
                      by_cases hx'y : G.Adj x' y
                      · have hyS : y ∈ S := hloc hx'S hv
                          (by rw [← (hrux'.symm.trans hruv).coe_dist_eq_edist, hdx'v]; rfl)
                          (mem_geodesicInterval_of_dist_add hx'y.reachable hyv.reachable
                            (by rw [dist_eq_one_iff_adj.mpr hx'y,
                              dist_eq_one_iff_adj.mpr hyv, hdx'v]))
                        have hx'yS : (G.induce S).Adj ⟨x', hx'S⟩ ⟨y, hyS⟩ := hx'y
                        have h1 := hx'yS.symm.reachable.dist_triangle_left ⟨u, hu⟩
                        have hc1 : (G.induce S).dist ⟨u, hu⟩ ⟨y, hyS⟩ =
                            (G.induce S).dist ⟨y, hyS⟩ ⟨u, hu⟩ := dist_comm
                        have hc2 : (G.induce S).dist ⟨u, hu⟩ ⟨x', hx'S⟩ =
                            (G.induce S).dist ⟨x', hx'S⟩ ⟨u, hu⟩ := dist_comm
                        rw [← hc1, ← hc2, dist_eq_one_iff_adj.mpr hx'yS.symm] at h1
                        have h2 := h_distS_of_sub hu hx'S hrux' (h_sub_s hx'Is)
                        exact ⟨hyS, by omega⟩
                      · have hnex'y : x' ≠ y := fun h ↦ by subst h; omega
                        have hrx'y : G.Reachable x' y := hx'x.reachable.trans hxy.reachable
                        have hdx'y : G.dist x' y = 2 := dist_eq_two_of_not_adj hnex'y hx'y hrx'y
                          ((hx'x.reachable.dist_triangle_left y).trans
                            (by rw [dist_eq_one_iff_adj.mpr hx'x, dist_eq_one_iff_adj.mpr hxy]))
                        obtain ⟨q, hqx', hqy, hle_q⟩ :=
                          hG hrx'y hdx'y (hrux'.symm.trans hruv).symm
                        have hdvx' : G.dist v x' = 2 := by rw [dist_comm]; exact hdx'v
                        have hdvy : G.dist v y = 1 := by
                          rw [dist_comm]; exact dist_eq_one_iff_adj.mpr hyv
                        have hdvq_le : G.dist v q ≤ 1 := by omega
                        have hneqv : v ≠ q := fun h ↦ by
                          subst h; rw [dist_eq_one_iff_adj.mpr hqx'] at hdvx'; contradiction
                        have hrqv : G.Reachable q v := hqx'.reachable.trans
                          (hrux'.symm.trans hruv)
                        have hqv : G.Adj q v := (dist_eq_one_iff_adj.mp
                          (by have := hrqv.symm.dist_eq_zero_iff.not.mpr hneqv; omega)).symm
                        have hruq : G.Reachable u q := hrux'.trans hqx'.symm.reachable
                        have hduq : G.dist u q = L - 1 := by
                          have h1 := (hrux'.dist_triangle_left q).trans
                            (by rw [dist_comm (u := x') (v := q), dist_eq_one_iff_adj.mpr hqx'])
                          have h2 : L ≤ G.dist u q + 1 :=
                            hduv_eq ▸ (hruq.dist_triangle_left v).trans
                              (by rw [dist_eq_one_iff_adj.mpr hqv])
                          omega
                        have hqS : q ∈ S := hloc hx'S hv
                          (by rw [← (hrux'.symm.trans hruv).coe_dist_eq_edist, hdx'v]; rfl)
                          (mem_geodesicInterval_of_dist_add hqx'.symm.reachable hqv.reachable
                            (by rw [dist_eq_one_iff_adj.mpr hqx'.symm,
                              dist_eq_one_iff_adj.mpr hqv, hdx'v]))
                        have hdqS : (G.induce S).dist ⟨u, hu⟩ ⟨q, hqS⟩ = L - 1 := by
                          have hx'qS : (G.induce S).Adj ⟨x', hx'S⟩ ⟨q, hqS⟩ := hqx'.symm
                          have h1 := hx'qS.symm.reachable.dist_triangle_left ⟨u, hu⟩
                          have hc1 : (G.induce S).dist ⟨u, hu⟩ ⟨q, hqS⟩ =
                              (G.induce S).dist ⟨q, hqS⟩ ⟨u, hu⟩ := dist_comm
                          have hc2 : (G.induce S).dist ⟨u, hu⟩ ⟨x', hx'S⟩ =
                              (G.induce S).dist ⟨x', hx'S⟩ ⟨u, hu⟩ := dist_comm
                          rw [← hc1, ← hc2, dist_eq_one_iff_adj.mpr hx'qS.symm] at h1
                          have h2 := h_distS_of_sub hu hx'S hrux' (h_sub_s hx'Is)
                          have h3 := h_dist_le (hconn ⟨u, hu⟩ ⟨q, hqS⟩)
                          dsimp at h3
                          omega
                        have hIq : geodesicInterval G u q ⊆ S :=
                          (ih (L - 1) (by omega) u q hu hqS hdqS).2
                        obtain ⟨w₁, hw₁q, hw₁y, hruw₁, hdw₁⟩ :=
                          hG.isTriangleCond u hqy hruq (by omega) (hduq.trans hduy.symm)
                        have hw₁Iq : w₁ ∈ geodesicInterval G u q :=
                          mem_geodesicInterval_of_dist_add hruw₁ hw₁q.reachable
                            (by rw [dist_eq_one_iff_adj.mpr hw₁q]; omega)
                        have hw₁S : w₁ ∈ S := hIq hw₁Iq
                        have h_sub_q : geodesicInterval G u w₁ ⊆ S := by
                          intro z' hz'
                          obtain ⟨hruz', hrz'w₁, hsum_z'⟩ := mem_geodesicInterval_iff_dist.mp hz'
                          have htri := hw₁q.reachable.dist_triangle_right z'
                          have htri2 := (hrz'w₁.trans hw₁q.reachable).dist_triangle_right u
                          have h1 := dist_eq_one_iff_adj.mpr hw₁q
                          exact hIq (mem_geodesicInterval_of_dist_add hruz'
                            (hrz'w₁.trans hw₁q.reachable) (by omega))
                        have hdw₁v : G.dist w₁ v = 2 := dist_eq_two_of_not_adj
                          (fun h ↦ by subst h; omega)
                          (fun hw₁v ↦ by
                            have := (hruw₁.dist_triangle_left v).trans
                              (by rw [dist_eq_one_iff_adj.mpr hw₁v]); omega)
                          (hruw₁.symm.trans hruv)
                          ((hw₁y.reachable.dist_triangle_left v).trans
                            (by rw [dist_eq_one_iff_adj.mpr hw₁y, dist_eq_one_iff_adj.mpr hyv]))
                        have hyS : y ∈ S := hloc hw₁S hv
                          (by rw [← (hruw₁.symm.trans hruv).coe_dist_eq_edist, hdw₁v]; rfl)
                          (mem_geodesicInterval_of_dist_add hw₁y.reachable hyv.reachable
                            (by rw [dist_eq_one_iff_adj.mpr hw₁y, dist_eq_one_iff_adj.mpr hyv,
                              hdw₁v]))
                        have hw₁yS : (G.induce S).Adj ⟨w₁, hw₁S⟩ ⟨y, hyS⟩ := hw₁y
                        have h1 := hw₁yS.symm.reachable.dist_triangle_left ⟨u, hu⟩
                        have hc1 : (G.induce S).dist ⟨u, hu⟩ ⟨y, hyS⟩ =
                            (G.induce S).dist ⟨y, hyS⟩ ⟨u, hu⟩ := dist_comm
                        have hc2 : (G.induce S).dist ⟨u, hu⟩ ⟨w₁, hw₁S⟩ =
                            (G.induce S).dist ⟨w₁, hw₁S⟩ ⟨u, hu⟩ := dist_comm
                        rw [← hc1, ← hc2, dist_eq_one_iff_adj.mpr hw₁yS.symm] at h1
                        have h2 := h_distS_of_sub hu hw₁S hruw₁ h_sub_q
                        exact ⟨hyS, by omega⟩
              have hdyS : (G.induce S).dist ⟨u, hu⟩ ⟨y, hyS⟩ = L - 1 := by
                have h2 := h_dist_le (hconn ⟨u, hu⟩ ⟨y, hyS⟩)
                dsimp at h2
                omega
              exact (ih (L - 1) (by omega) u y hu hyS hdyS).2
                (mem_geodesicInterval_of_dist_add hr_uz hruy_z (by rw [hduv_eq, hduy] at *; omega))

end WeaklyModularAndMeshed

/-! ### 3. Pseudo-Modular and Helly Graphs -/

section PseudoModularAndHelly

variable {V : Type*} (G : SimpleGraph V)

/-- A simple graph `G` is **pseudo-modular** (Bandelt–Mulder 1986) if for any three vertices
`u, v, w` with `1 ≤ d(v, w) ≤ 2` and `d(u, v) = d(u, w) = k ≥ 2`, there exists a common neighbor
`x` of `v` and `w` with `d(u, x) = k - 1`. -/
def IsPseudoModular : Prop :=
  ∀ ⦃u v w : V⦄, G.Reachable v w → 1 ≤ G.dist v w → G.dist v w ≤ 2 →
    G.Reachable u v → 2 ≤ G.dist u v → G.dist u v = G.dist u w →
    ∃ x : V, G.Adj x v ∧ G.Adj x w ∧ G.Reachable u x ∧ G.dist u x + 1 = G.dist u v

/-- A simple graph `G` is a **Helly graph** if every family of pairwise intersecting closed balls
in `G` has a nonempty common intersection. -/
def IsHelly : Prop :=
  ∀ (F : Set (V × ℕ)),
    (∀ p ∈ F, ∀ q ∈ F, (G.closedBall p.1 p.2 ∩ G.closedBall q.1 q.2).Nonempty) →
    (⋂ p ∈ F, G.closedBall p.1 p.2).Nonempty

variable {G}

/-- Every pseudo-modular graph is weakly modular. -/
theorem IsPseudoModular.isWeaklyModular (hG : G.IsPseudoModular) : G.IsWeaklyModular := by
  intro u
  refine ⟨fun v w hvw hruv hgt heq ↦ ?_, fun v w z hvz hzw hnev_w hnav_w hruz h2 heq hdz ↦ ?_⟩
  · have hdvw : G.dist v w = 1 := dist_eq_one_iff_adj.mpr hvw
    exact hG hvw.reachable (by omega) (by omega) hruv (by omega) heq
  · have hrvw : G.Reachable v w := hvz.reachable.trans hzw.reachable
    have hdvw : G.dist v w = 2 := dist_eq_two_of_not_adj hnev_w hnav_w hrvw
      ((hvz.reachable.dist_triangle_left w).trans
        (by rw [dist_eq_one_iff_adj.mpr hvz, dist_eq_one_iff_adj.mpr hzw]))
    exact hG hrvw (by omega) (by omega) (hruz.trans hvz.symm.reachable) h2 heq

/-- Every pseudo-modular graph is meshed. -/
theorem IsPseudoModular.isMeshed (hG : G.IsPseudoModular) : G.IsMeshed :=
  hG.isWeaklyModular.isMeshed

/-- **Bandelt–Mulder lemma**: every Helly graph is pseudo-modular. -/
theorem IsHelly.isPseudoModular (hG : G.IsHelly) : G.IsPseudoModular := by
  intro u v w hrvw h1vw h2vw hruv h2u hequ
  let k := G.dist u v
  have hruw : G.Reachable u w := hruv.trans hrvw
  let F : Set (V × ℕ) := {(v, 1), (w, 1), (u, k - 1)}
  have hpair : ∀ p ∈ F, ∀ q ∈ F, (G.closedBall p.1 p.2 ∩ G.closedBall q.1 q.2).Nonempty := by
    have hvw_int : (G.closedBall v 1 ∩ G.closedBall w 1).Nonempty := by
      obtain ⟨p, hp⟩ := hrvw.exists_walk_length_eq_dist
      rcases eq_or_ne (G.dist v w) 1 with hd1 | hd2
      · have hadj : G.Adj v w := dist_eq_one_iff_adj.mp hd1
        exact ⟨v, mem_closedBall_self G v 1, hadj.symm.reachable,
          (dist_eq_one_iff_adj.mpr hadj.symm).le⟩
      · have hd2' : G.dist v w = 2 := by omega
        have hvz : G.Adj v (p.getVert 1) := by
          simpa using p.adj_getVert_succ (i := 0) (by omega)
        have hzw : G.Adj (p.getVert 1) w := by
          have hs := p.adj_getVert_succ (i := 1) (by omega)
          have hl : p.getVert 2 = w := by rw [show 2 = p.length by omega, Walk.getVert_length]
          rwa [hl] at hs
        exact ⟨p.getVert 1, ⟨hvz.reachable, (dist_eq_one_iff_adj.mpr hvz).le⟩,
          ⟨hzw.symm.reachable, (dist_eq_one_iff_adj.mpr hzw.symm).le⟩⟩
    have huv_int : (G.closedBall v 1 ∩ G.closedBall u (k - 1)).Nonempty := by
      obtain ⟨z, hzv, hruz, hdz⟩ := exists_adj_dist_pred hruv (by omega)
      exact ⟨z, ⟨hzv.symm.reachable, (dist_eq_one_iff_adj.mpr hzv.symm).le⟩, ⟨hruz, by omega⟩⟩
    have huw_int : (G.closedBall w 1 ∩ G.closedBall u (k - 1)).Nonempty := by
      obtain ⟨z, hzw, hruz, hdz⟩ := exists_adj_dist_pred hruw (by omega)
      exact ⟨z, ⟨hzw.symm.reachable, (dist_eq_one_iff_adj.mpr hzw.symm).le⟩, ⟨hruz, by omega⟩⟩
    intro p hp q hq
    simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · exact ⟨v, mem_closedBall_self G v 1, mem_closedBall_self G v 1⟩
    · exact hvw_int
    · exact huv_int
    · exact Set.inter_comm _ _ ▸ hvw_int
    · exact ⟨w, mem_closedBall_self G w 1, mem_closedBall_self G w 1⟩
    · exact huw_int
    · exact Set.inter_comm _ _ ▸ huv_int
    · exact Set.inter_comm _ _ ▸ huw_int
    · exact ⟨u, mem_closedBall_self G u (k - 1), mem_closedBall_self G u (k - 1)⟩
  obtain ⟨x, hx⟩ := hG F hpair
  simp only [F, Set.mem_iInter, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, mem_closedBall_iff] at hx
  obtain ⟨⟨hrvx, hdvx⟩, ⟨hrwx, hdwx⟩, ⟨hrux, hdux⟩⟩ := hx
  have hxv : G.Adj x v := by
    have hne : v ≠ x := fun h ↦ by subst h; omega
    exact (dist_eq_one_iff_adj.mp (by have := hrvx.dist_eq_zero_iff.not.mpr hne; omega)).symm
  have hxw : G.Adj x w := by
    have hne : w ≠ x := fun h ↦ by subst h; omega
    exact (dist_eq_one_iff_adj.mp (by have := hrwx.dist_eq_zero_iff.not.mpr hne; omega)).symm
  have hdux_ge : k ≤ G.dist u x + 1 :=
    (hrux.dist_triangle_left v).trans (by rw [dist_eq_one_iff_adj.mpr hxv])
  exact ⟨x, hxv, hxw, hrux, by omega⟩

end PseudoModularAndHelly

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The `3`-vertex path `pathGraph 3` is Helly. -/
theorem isHelly_pathGraph_three : (pathGraph 3).IsHelly := by
  intro F hpair
  by_cases h0 : ∀ p ∈ F, (0 : Fin 3) ∈ (pathGraph 3).closedBall p.1 p.2
  · exact ⟨0, Set.mem_iInter₂.mpr h0⟩
  · by_cases h2 : ∀ p ∈ F, (2 : Fin 3) ∈ (pathGraph 3).closedBall p.1 p.2
    · exact ⟨2, Set.mem_iInter₂.mpr h2⟩
    · refine ⟨1, Set.mem_iInter₂.mpr fun p hp ↦ ?_⟩
      push Not at h0 h2
      obtain ⟨q, hqF, hq0⟩ := h0
      obtain ⟨r, hrF, hr2⟩ := h2
      have hconn3 : (pathGraph 3).Connected := connected_pathGraph_add_one (n := 2)
      rcases p with ⟨v, k⟩
      cases k with
      | zero =>
        fin_cases v
        · obtain ⟨z, hz1, hz2⟩ := hpair ((0 : Fin 3), 0) hp q hqF
          rw [closedBall_zero, Set.mem_singleton_iff] at hz1; subst hz1; exact absurd hz2 hq0
        · exact mem_closedBall_self (pathGraph 3) 1 0
        · obtain ⟨z, hz1, hz2⟩ := hpair ((2 : Fin 3), 0) hp r hrF
          rw [closedBall_zero, Set.mem_singleton_iff] at hz1; subst hz1; exact absurd hz2 hr2
      | succ k' =>
        refine ⟨hconn3.preconnected _ _, ?_⟩
        have h01 : (pathGraph 3).dist 0 1 = 1 := dist_eq_one_iff_adj.mpr (by decide)
        have h21 : (pathGraph 3).dist 2 1 = 1 := dist_eq_one_iff_adj.mpr (by decide)
        fin_cases v <;> simp only [Fin.zero_eta, Fin.mk_one] <;> simp [h01, h21]

/-- The `3`-vertex path `pathGraph 3` is pseudo-modular. -/
theorem isPseudoModular_pathGraph_three : (pathGraph 3).IsPseudoModular :=
  isHelly_pathGraph_three.isPseudoModular

/-- The `5`-cycle `cycleGraph 5` is not weakly modular (its triangle condition fails). -/
theorem not_isWeaklyModular_cycleGraph_five : ¬ (cycleGraph 5).IsWeaklyModular := by
  intro hwm
  have hconn5 : (cycleGraph 5).Connected := connected_cycleGraph_add_one (n := 4)
  have h02 : (cycleGraph 5).dist 0 2 = 2 := dist_eq_two_of_not_adj (by decide) (by decide)
    (hconn5.preconnected 0 2)
    ((hconn5.preconnected 0 1).dist_triangle_left 2 |>.trans
      (by rw [dist_eq_one_iff_adj.mpr (by decide : (cycleGraph 5).Adj 0 1),
        dist_eq_one_iff_adj.mpr (by decide : (cycleGraph 5).Adj 1 2)]))
  have h03 : (cycleGraph 5).dist 0 3 = 2 := dist_eq_two_of_not_adj (by decide) (by decide)
    (hconn5.preconnected 0 3)
    ((hconn5.preconnected 0 4).dist_triangle_left 3 |>.trans
      (by rw [dist_eq_one_iff_adj.mpr (by decide : (cycleGraph 5).Adj 0 4),
        dist_eq_one_iff_adj.mpr (by decide : (cycleGraph 5).Adj 4 3)]))
  obtain ⟨x, hx2, hx3, _, _⟩ := (hwm 0).1 (v := 2) (w := 3)
    (by decide) (hconn5.preconnected 0 2) (by simp [h02]) (by simp [h02, h03])
  fin_cases x <;> revert hx2 hx3 <;> decide

end Witnesses

end SimpleGraph
