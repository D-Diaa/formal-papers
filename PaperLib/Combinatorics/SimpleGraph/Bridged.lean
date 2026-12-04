module

public import PaperLib.Combinatorics.SimpleGraph.WeaklyModular

import Mathlib.Tactic.FinCases

/-!
# Bridged Graphs, Weakly Bridged Graphs, and Simple Descent

This module develops bridged graphs, weakly bridged graphs, and Osajda's simple descent property
`k-SD` on canonical `SimpleGraph V` carriers following Soltan–Chepoi (1983), Farber–Jamison (1987),
Chepoi (1989), Osajda (2013), and Chepoi–Osajda (2015):

- **Definitions**: `SimpleGraph.IsBridged` (weakly modular and free of induced `C₄` and `C₅`),
  `SimpleGraph.IsWeaklyBridged` (weakly modular with geodesically convex closed metric balls),
  and `SimpleGraph.HasKSimpleDescent` (`k-SD`).
- **Farber–Jamison / Soltan–Chepoi theorems**:
  `SimpleGraph.isBridged_iff_isConvexSet_setClosedBall_one` (`G` is bridged iff `N[X]` is
  geodesically convex for every geodesically convex `X`) and
  `SimpleGraph.isBridged_iff_forall_isConvexSet_setClosedBall` (`G` is bridged iff `B_k(X)` is
  geodesically convex for every geodesically convex `X` and every `k : ℕ`).
- **Weakly bridged hierarchy & Osajda's `k-SD` theorem**:
  `SimpleGraph.IsBridged.isWeaklyBridged`, `SimpleGraph.IsWeaklyBridged.no_cycleGraph_four`, and
  `SimpleGraph.IsWeaklyBridged.hasKSimpleDescent`.
- **Witnesses**: concrete non-vacuity and sharpness witnesses on `pathGraph 3`, `cycleGraph 4`,
  and `cycleGraph 5`.

## Main declarations

- `SimpleGraph.IsBridged`, `SimpleGraph.IsWeaklyBridged`, `SimpleGraph.HasKSimpleDescent`
- `SimpleGraph.IsBridged.isWeaklyModular`, `SimpleGraph.IsBridged.no_cycleGraph_four`,
  `SimpleGraph.IsBridged.no_cycleGraph_five`
- `SimpleGraph.IsWeaklyBridged.isWeaklyModular`, `SimpleGraph.IsWeaklyBridged.isMeshed`,
  `SimpleGraph.IsWeaklyBridged.isConvexSet_closedBall`,
  `SimpleGraph.IsWeaklyBridged.no_cycleGraph_four`
- `SimpleGraph.isBridged_iff_isConvexSet_setClosedBall_one`
- `SimpleGraph.isBridged_iff_forall_isConvexSet_setClosedBall`
- `SimpleGraph.IsBridged.isWeaklyBridged`
- `SimpleGraph.IsWeaklyBridged.hasKSimpleDescent`
- `SimpleGraph.isBridged_pathGraph_three`, `SimpleGraph.not_isBridged_cycleGraph_four`,
  `SimpleGraph.not_isBridged_cycleGraph_five`, `SimpleGraph.not_isWeaklyBridged_cycleGraph_four`
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Bridged Graphs, Weakly Bridged Graphs, and Property `k-SD` -/

section Defs

variable {V : Type*} (G : SimpleGraph V)

/-- A simple graph `G` is **bridged** (Chepoi 1989) if it is weakly modular and contains no
induced `4`-cycle `cycleGraph 4` or `5`-cycle `cycleGraph 5`. -/
def IsBridged : Prop :=
  G.IsWeaklyModular ∧ IsEmpty (cycleGraph 4 ↪g G) ∧ IsEmpty (cycleGraph 5 ↪g G)

/-- A simple graph `G` is **weakly bridged** (Osajda 2013; Chepoi–Osajda 2015) if it is weakly
modular and every closed metric ball `G.closedBall v k` is geodesically convex. -/
def IsWeaklyBridged : Prop :=
  G.IsWeaklyModular ∧ ∀ (v : V) (k : ℕ), IsConvexSet G (G.closedBall v k)

/-- Property `k-SD` (**simple descent** on balls for cliques of size at most `k`): for every
center `v`, radius `i : ℕ`, and nonempty finite clique `A ⊆ G.sphere v (i + 1)` with `A.card ≤ k`,
there exists `w ∈ G.sphere v i` adjacent to every vertex of `A`. -/
def HasKSimpleDescent (k : ℕ) : Prop :=
  ∀ (v : V) (i : ℕ) (A : Finset V), A.Nonempty → (A : Set V) ⊆ G.sphere v (i + 1) →
    G.IsClique (A : Set V) → A.card ≤ k →
    ∃ w ∈ G.sphere v i, ∀ a ∈ A, G.Adj w a

@[simp] lemma isBridged_iff :
    G.IsBridged ↔
      G.IsWeaklyModular ∧ IsEmpty (cycleGraph 4 ↪g G) ∧ IsEmpty (cycleGraph 5 ↪g G) := Iff.rfl

@[simp] lemma isWeaklyBridged_iff :
    G.IsWeaklyBridged ↔
      G.IsWeaklyModular ∧ ∀ (v : V) (k : ℕ), IsConvexSet G (G.closedBall v k) := Iff.rfl

@[simp] lemma hasKSimpleDescent_iff (k : ℕ) :
    G.HasKSimpleDescent k ↔
      ∀ (v : V) (i : ℕ) (A : Finset V), A.Nonempty → (A : Set V) ⊆ G.sphere v (i + 1) →
        G.IsClique (A : Set V) → A.card ≤ k →
        ∃ w ∈ G.sphere v i, ∀ a ∈ A, G.Adj w a := Iff.rfl

variable {G}

theorem IsBridged.isWeaklyModular (h : G.IsBridged) : G.IsWeaklyModular := h.1

theorem IsBridged.no_cycleGraph_four (h : G.IsBridged) : IsEmpty (cycleGraph 4 ↪g G) := h.2.1

theorem IsBridged.no_cycleGraph_five (h : G.IsBridged) : IsEmpty (cycleGraph 5 ↪g G) := h.2.2

theorem IsWeaklyBridged.isWeaklyModular (h : G.IsWeaklyBridged) : G.IsWeaklyModular := h.1

theorem IsWeaklyBridged.isMeshed (h : G.IsWeaklyBridged) : G.IsMeshed :=
  h.isWeaklyModular.isMeshed

theorem IsWeaklyBridged.isConvexSet_closedBall (h : G.IsWeaklyBridged) (v : V) (k : ℕ) :
    IsConvexSet G (G.closedBall v k) := h.2 v k

end Defs

/-! ### 2. Induced-Cycle Helpers & Farber–Jamison / Soltan–Chepoi Theorems -/

section FarberJamison

variable {V : Type*} {G : SimpleGraph V}

private lemma not_four_cycle_of_isEmpty {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hda : G.Adj d a) (hne_ac : a ≠ c) (hne_bd : b ≠ d)
    (hno4 : IsEmpty (cycleGraph 4 ↪g G)) : G.Adj a c ∨ G.Adj b d := by
  by_contra hnot; push Not at hnot
  let ι : Fin 4 → V | 0 => a | 1 => b | 2 => c | 3 => d
  have hinj : Function.Injective ι := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp only [ι] at hij <;>
      first | rfl | exact absurd hij hab.ne | exact absurd hij hab.symm.ne |
        exact absurd hij hbc.ne | exact absurd hij hbc.symm.ne |
        exact absurd hij hcd.ne | exact absurd hij hcd.symm.ne |
        exact absurd hij hda.ne | exact absurd hij hda.symm.ne |
        exact absurd hij hne_ac | exact absurd hij hne_ac.symm |
        exact absurd hij hne_bd | exact absurd hij hne_bd.symm
  have hca : ¬ G.Adj c a := fun h ↦ hnot.1 h.symm
  have hdb : ¬ G.Adj d b := fun h ↦ hnot.2 h.symm
  refine hno4.false ⟨⟨ι, hinj⟩, fun {i j} ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp only [ι, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Function.Embedding.coeFn_mk, SimpleGraph.irrefl, false_iff, true_iff,
      hab, hab.symm, hbc, hbc.symm, hcd, hcd.symm, hda, hda.symm, hnot.1, hca, hnot.2, hdb] <;>
    decide

private lemma not_five_cycle_of_isEmpty {a b c d e : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hde : G.Adj d e) (hea : G.Adj e a)
    (hne : a ≠ c ∧ a ≠ d ∧ b ≠ d ∧ b ≠ e ∧ c ≠ e)
    (hno5 : IsEmpty (cycleGraph 5 ↪g G)) :
    G.Adj a c ∨ G.Adj a d ∨ G.Adj b d ∨ G.Adj b e ∨ G.Adj c e := by
  by_contra hnot; push Not at hnot
  rcases hne with ⟨hac_ne, had_ne, hbd_ne, hbe_ne, hce_ne⟩
  rcases hnot with ⟨hac, had, hbd, hbe, hce⟩
  let ι : Fin 5 → V | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e
  have hinj : Function.Injective ι := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp only [ι] at hij <;>
      first | rfl | exact absurd hij hab.ne | exact absurd hij hab.symm.ne |
        exact absurd hij hbc.ne | exact absurd hij hbc.symm.ne |
        exact absurd hij hcd.ne | exact absurd hij hcd.symm.ne |
        exact absurd hij hde.ne | exact absurd hij hde.symm.ne |
        exact absurd hij hea.ne | exact absurd hij hea.symm.ne |
        exact absurd hij hac_ne | exact absurd hij hac_ne.symm |
        exact absurd hij had_ne | exact absurd hij had_ne.symm |
        exact absurd hij hbd_ne | exact absurd hij hbd_ne.symm |
        exact absurd hij hbe_ne | exact absurd hij hbe_ne.symm |
        exact absurd hij hce_ne | exact absurd hij hce_ne.symm
  have hca : ¬ G.Adj c a := fun h ↦ hac h.symm
  have hda : ¬ G.Adj d a := fun h ↦ had h.symm
  have hdb : ¬ G.Adj d b := fun h ↦ hbd h.symm
  have heb : ¬ G.Adj e b := fun h ↦ hbe h.symm
  have hec : ¬ G.Adj e c := fun h ↦ hce h.symm
  refine hno5.false ⟨⟨ι, hinj⟩, fun {i j} ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp only [ι, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Function.Embedding.coeFn_mk, SimpleGraph.irrefl, false_iff, true_iff,
      hab, hab.symm, hbc, hbc.symm, hcd, hcd.symm, hde, hde.symm, hea, hea.symm,
      hac, hca, had, hda, hbd, hdb, hbe, heb, hce, hec] <;>
    decide

private lemma exists_adj_dist_pred' {u v : V} (hr : G.Reachable u v) (hpos : 0 < G.dist u v) :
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

private lemma mem_geodesicInterval_of_dist_add' {u v w : V} (huw : G.Reachable u w)
    (hwv : G.Reachable w v) (hd : G.dist u w + G.dist w v = G.dist u v) :
    w ∈ geodesicInterval G u v :=
  mem_geodesicInterval_iff_dist.mpr ⟨huw, hwv, hd⟩

private lemma dist_eq_two_of_not_adj' {u v : V} (hne : u ≠ v) (hna : ¬ G.Adj u v)
    (hr : G.Reachable u v) (hle : G.dist u v ≤ 2) : G.dist u v = 2 := by
  have h0 : G.dist u v ≠ 0 := hr.dist_eq_zero_iff.not.mpr hne
  have h1 : G.dist u v ≠ 1 := fun h ↦ hna (dist_eq_one_iff_adj.mp h)
  omega

/-- Every weakly bridged graph contains no induced `4`-cycle `cycleGraph 4`. -/
theorem IsWeaklyBridged.no_cycleGraph_four (hG : G.IsWeaklyBridged) :
    IsEmpty (cycleGraph 4 ↪g G) := by
  refine ⟨fun f ↦ ?_⟩
  have h01 : G.Adj (f 0) (f 1) := f.map_adj_iff.mpr (by decide)
  have h12 : G.Adj (f 1) (f 2) := f.map_adj_iff.mpr (by decide)
  have h23 : G.Adj (f 2) (f 3) := f.map_adj_iff.mpr (by decide)
  have h03 : G.Adj (f 0) (f 3) := f.map_adj_iff.mpr (by decide)
  have hna02 : ¬ G.Adj (f 0) (f 2) := fun h ↦ absurd (f.map_adj_iff.mp h) (by decide)
  have hna13 : ¬ G.Adj (f 1) (f 3) := fun h ↦ absurd (f.map_adj_iff.mp h) (by decide)
  have hne02 : f 0 ≠ f 2 := f.injective.ne (by decide)
  have hne13 : f 1 ≠ f 3 := f.injective.ne (by decide)
  have h02 : G.dist (f 0) (f 2) = 2 := dist_eq_two_of_not_adj' hne02 hna02
    (h01.reachable.trans h12.reachable) ((h01.reachable.dist_triangle_left (f 2)).trans
      (by rw [dist_eq_one_iff_adj.mpr h01, dist_eq_one_iff_adj.mpr h12]))
  have h13 : G.dist (f 1) (f 3) = 2 := dist_eq_two_of_not_adj' hne13 hna13
    (h12.reachable.trans h23.reachable) ((h12.reachable.dist_triangle_left (f 3)).trans
      (by rw [dist_eq_one_iff_adj.mpr h12, dist_eq_one_iff_adj.mpr h23]))
  have hmem : f 2 ∈ G.closedBall (f 0) 1 :=
    IsConvexSet.geodesicInterval_subset (hG.isConvexSet_closedBall (f 0) 1)
      ⟨h01.reachable, (dist_eq_one_iff_adj.mpr h01).le⟩
      ⟨h03.reachable, (dist_eq_one_iff_adj.mpr h03).le⟩
      (mem_geodesicInterval_of_dist_add' h12.reachable h23.reachable
        (by rw [dist_eq_one_iff_adj.mpr h12, dist_eq_one_iff_adj.mpr h23, h13]))
  have hle := hmem.2; omega

private lemma bridged_setClosedBall_one_mem_of_two_path (hG : G.IsBridged) {X : Set V}
    (hX : IsConvexSet G X) {x y z : V} (hx : x ∈ G.setClosedBall X 1)
    (hy : y ∈ G.setClosedBall X 1) (hxz : G.Adj x z) (hzy : G.Adj z y)
    (hne_xy : x ≠ y) (hna_xy : ¬ G.Adj x y) : z ∈ G.setClosedBall X 1 := by
  by_contra hzN1
  have hzX : z ∉ X := fun h ↦ hzN1 (G.subset_setClosedBall X 1 h)
  have hxX : x ∉ X := fun h ↦ hzN1 ⟨x, h, hxz.reachable, (dist_eq_one_iff_adj.mpr hxz).le⟩
  have hyX : y ∉ X := fun h ↦ hzN1 ⟨y, h, hzy.symm.reachable, (dist_eq_one_iff_adj.mpr hzy.symm).le⟩
  obtain ⟨a, haX, hrax, hdax⟩ := hx
  obtain ⟨b, hbX, hrby, hdby⟩ := hy
  have hax : G.Adj a x := dist_eq_one_iff_adj.mp (by
    have := hrax.dist_eq_zero_iff.not.mpr (fun h ↦ hxX (h ▸ haX)); omega)
  have hby : G.Adj b y := dist_eq_one_iff_adj.mp (by
    have := hrby.dist_eq_zero_iff.not.mpr (fun h ↦ hyX (h ▸ hbX)); omega)
  have hd_ge2 : ∀ w ∈ X, G.Reachable w z → 2 ≤ G.dist w z := by
    intro w hw hrw
    by_contra hlt; exact hzN1 ⟨w, hw, hrw, by omega⟩
  have hraz : G.Reachable a z := hax.reachable.trans hxz.reachable
  have hrbz : G.Reachable b z := hby.reachable.trans hzy.symm.reachable
  have hdaz : G.dist a z = 2 := by
    have hle := (hax.reachable.dist_triangle_left z).trans
      (by rw [dist_eq_one_iff_adj.mpr hax, dist_eq_one_iff_adj.mpr hxz])
    have hge := hd_ge2 a haX hraz; omega
  have hdbz : G.dist b z = 2 := by
    have hle := (hby.reachable.dist_triangle_left z).trans
      (by rw [dist_eq_one_iff_adj.mpr hby, dist_eq_one_iff_adj.mpr hzy.symm])
    have hge := hd_ge2 b hbX hrbz; omega
  have hna_az : ¬ G.Adj a z := fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at hdaz; omega
  have hna_bz : ¬ G.Adj b z := fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at hdbz; omega
  have hne_az : a ≠ z := fun h ↦ hzX (h ▸ haX)
  have hne_bz : b ≠ z := fun h ↦ hzX (h ▸ hbX)
  have hne_ab : a ≠ b := by
    rintro rfl
    rcases not_four_cycle_of_isEmpty hax hxz hzy hby.symm hne_az hne_xy hG.no_cycleGraph_four with
      h | h
    · exact hna_az h
    · exact hna_xy h
  have hrab : G.Reachable a b := hraz.trans hrbz.symm
  have hdab_le : G.dist a b ≤ 4 :=
    (hraz.dist_triangle_left b).trans (by rw [hdaz, dist_comm, hdbz])
  have hdab_pos : 1 ≤ G.dist a b :=
    Nat.one_le_iff_ne_zero.mpr (hrab.dist_eq_zero_iff.not.mpr hne_ab)
  rcases (by omega : G.dist a b = 1 ∨ G.dist a b = 2 ∨ G.dist a b = 3 ∨ G.dist a b = 4) with
    hd1 | hd2 | hd3 | hd4
  · -- `d(a, b) = 1`: `a - x - z - y - b - a` is a `5`-cycle
    have hab : G.Adj a b := dist_eq_one_iff_adj.mp hd1
    have hna_ay : ¬ G.Adj a y := fun hay ↦ by
      rcases not_four_cycle_of_isEmpty hay hzy.symm hxz.symm hax.symm
        hne_az hne_xy.symm hG.no_cycleGraph_four with h | h
      · exact hna_az h
      · exact hna_xy h.symm
    have hna_bx : ¬ G.Adj b x := fun hbx ↦ by
      rcases not_four_cycle_of_isEmpty hbx hxz hzy hby.symm
        hne_bz hne_xy hG.no_cycleGraph_four with h | h
      · exact hna_bz h
      · exact hna_xy h
    rcases not_five_cycle_of_isEmpty hax hxz hzy hby.symm hab.symm
      ⟨hne_az, fun h ↦ hyX (h ▸ haX), hne_xy, fun h ↦ hxX (h ▸ hbX), hne_bz.symm⟩
      hG.no_cycleGraph_five with h | h | h | h | h
    · exact hna_az h
    · exact hna_ay h
    · exact hna_xy h
    · exact hna_bx h.symm
    · exact hna_bz h.symm
  · -- `d(a, b) = 2`: pick `c ∈ I(a, b) ⊆ X`
    obtain ⟨p, hp⟩ := hrab.exists_walk_length_eq_dist
    let c := p.getVert 1
    have hac : G.Adj a c := by simpa using p.adj_getVert_succ (i := 0) (by omega)
    have hcb : G.Adj c b := by
      have hs := p.adj_getVert_succ (i := 1) (by omega)
      have hl : p.getVert 2 = b := by rw [show 2 = p.length by omega, Walk.getVert_length]
      rwa [hl] at hs
    have hcX : c ∈ X := IsConvexSet.geodesicInterval_subset hX haX hbX
      (mem_geodesicInterval_of_dist_add' hac.reachable hcb.reachable
        (by rw [dist_eq_one_iff_adj.mpr hac, dist_eq_one_iff_adj.mpr hcb, hd2]))
    have hrcz : G.Reachable c z := hac.symm.reachable.trans hraz
    have hdcz_ge : 2 ≤ G.dist c z := hd_ge2 c hcX hrcz
    have hdcz_le : G.dist c z ≤ 3 :=
      (hac.symm.reachable.dist_triangle_left z).trans
        (by rw [dist_eq_one_iff_adj.mpr hac.symm, hdaz])
    have hna_ab : ¬ G.Adj a b := fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at hd2; omega
    have hna_cz : ¬ G.Adj c z := fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at hdcz_ge; omega
    rcases (by omega : G.dist c z = 2 ∨ G.dist c z = 3) with hdcz2 | hdcz3
    · -- `d(c, z) = 2`: apply `TC(z)` to `a ~ c`
      obtain ⟨w, hwa, hwc, hrzw, hdzw⟩ := (hG.isWeaklyModular z).1 hac
        hraz.symm (by rw [dist_comm, hdaz]; omega) (by rw [dist_comm, hdaz, dist_comm, hdcz2])
      have hwz : G.Adj w z := dist_eq_one_iff_adj.mp (by
        rw [dist_comm (u := z) (v := a), hdaz] at hdzw; rw [dist_comm]; omega)
      have hne_wx : w ≠ x := fun h ↦ by
        rw [h] at hwc
        have hna_cy : ¬ G.Adj c y := fun hcy ↦ by
          rcases not_four_cycle_of_isEmpty hcy hzy.symm hxz.symm hwc
            (fun h0 ↦ hzX (h0 ▸ hcX)) hne_xy.symm hG.no_cycleGraph_four with h0 | h0
          · exact hna_cz h0
          · exact hna_xy h0.symm
        have hna_bx : ¬ G.Adj b x := fun hbx ↦ by
          rcases not_four_cycle_of_isEmpty hbx hxz hzy hby.symm
            hne_bz hne_xy hG.no_cycleGraph_four with h0 | h0
          · exact hna_bz h0
          · exact hna_xy h0
        rcases not_five_cycle_of_isEmpty hwc hcb hby hzy.symm hxz.symm
          ⟨fun h0 ↦ hxX (h0 ▸ hbX), hne_xy, fun h0 ↦ hyX (h0 ▸ hcX),
            fun h0 ↦ hzX (h0 ▸ hcX), hne_bz⟩ hG.no_cycleGraph_five with h0 | h0 | h0 | h0 | h0
        · exact hna_bx h0.symm
        · exact hna_xy h0
        · exact hna_cy h0
        · exact hna_cz h0
        · exact hna_bz h0
      have hwx : G.Adj w x := by
        rcases not_four_cycle_of_isEmpty hwa hax hxz hwz.symm hne_wx hne_az
          hG.no_cycleGraph_four with h | h
        · exact h
        · exact absurd h hna_az
      have hna_wb : ¬ G.Adj w b := fun hwb ↦ by
        have hwX : w ∈ X := IsConvexSet.geodesicInterval_subset hX haX hbX
          (mem_geodesicInterval_of_dist_add' hwa.symm.reachable hwb.reachable
            (by rw [dist_eq_one_iff_adj.mpr hwa.symm, dist_eq_one_iff_adj.mpr hwb, hd2]))
        exact hzN1 ⟨w, hwX, hwz.reachable, (dist_eq_one_iff_adj.mpr hwz).le⟩
      have hna_cy : ¬ G.Adj c y := fun hcy ↦ by
        have hna_ay : ¬ G.Adj a y := fun hay ↦ by
          rcases not_four_cycle_of_isEmpty hay hzy.symm hxz.symm hax.symm
            hne_az hne_xy.symm hG.no_cycleGraph_four with h0 | h0
          · exact hna_az h0
          · exact hna_xy h0.symm
        have hna_cx : ¬ G.Adj c x := fun hcx ↦ by
          rcases not_four_cycle_of_isEmpty hcx hxz hzy hcy.symm
            (fun h0 ↦ hzX (h0 ▸ hcX)) hne_xy hG.no_cycleGraph_four with h0 | h0
          · exact hna_cz h0
          · exact hna_xy h0
        rcases not_five_cycle_of_isEmpty hac hcy hzy.symm hxz.symm hax.symm
          ⟨fun h0 ↦ hyX (h0 ▸ haX), hne_az, fun h0 ↦ hzX (h0 ▸ hcX),
            fun h0 ↦ hxX (h0 ▸ hcX), hne_xy.symm⟩ hG.no_cycleGraph_five with h0 | h0 | h0 | h0 | h0
        · exact hna_ay h0
        · exact hna_az h0
        · exact hna_cz h0
        · exact hna_cx h0
        · exact hna_xy h0.symm
      have hna_wy : ¬ G.Adj w y := fun hwy ↦ by
        rcases not_four_cycle_of_isEmpty hwy hby.symm hcb.symm hwc.symm
          (fun h ↦ by subst h; exact hzN1 ⟨w, hbX, hwz.reachable, (dist_eq_one_iff_adj.mpr hwz).le⟩)
          (fun h ↦ hyX (h ▸ hcX)) hG.no_cycleGraph_four with h | h
        · exact hna_wb h
        · exact hna_cy h.symm
      rcases not_five_cycle_of_isEmpty hwc hcb hby hzy.symm hwz.symm
        ⟨fun h ↦ by subst h; exact hzN1 ⟨w, hbX, hwz.reachable, (dist_eq_one_iff_adj.mpr hwz).le⟩,
          fun h ↦ hna_cy (h ▸ hwc.symm),
          fun h ↦ hyX (h ▸ hcX), fun h ↦ hzX (h ▸ hcX), hne_bz⟩
        hG.no_cycleGraph_five with h | h | h | h | h
      · exact hna_wb h
      · exact hna_wy h
      · exact hna_cy h
      · exact hna_cz h
      · exact hna_bz h
    · -- `d(c, z) = 3`: apply `QC(z)` to `a ~ c ~ b`
      obtain ⟨w, hwa, hwb, hrzw, hdzw⟩ := (hG.isWeaklyModular z).2 hac hcb hne_ab hna_ab
        hrcz.symm (by rw [dist_comm, hdaz]) (by rw [dist_comm, hdaz, dist_comm, hdbz])
        (by rw [dist_comm, hdaz, dist_comm, hdcz3])
      have hwz : G.Adj w z := dist_eq_one_iff_adj.mp (by
        rw [dist_comm (u := z) (v := a), hdaz] at hdzw; rw [dist_comm]; omega)
      have hwX : w ∈ X := IsConvexSet.geodesicInterval_subset hX haX hbX
        (mem_geodesicInterval_of_dist_add' hwa.symm.reachable hwb.reachable
          (by rw [dist_eq_one_iff_adj.mpr hwa.symm, dist_eq_one_iff_adj.mpr hwb, hd2]))
      exact hzN1 ⟨w, hwX, hwz.reachable, (dist_eq_one_iff_adj.mpr hwz).le⟩
  · -- `d(a, b) = 3`: `a - c₁ - c₂ - b` in `X`
    obtain ⟨p, hp⟩ := hrab.exists_walk_length_eq_dist
    let c₁ := p.getVert 1
    let c₂ := p.getVert 2
    have hac₁ : G.Adj a c₁ := by simpa using p.adj_getVert_succ (i := 0) (by omega)
    have hc₁c₂ : G.Adj c₁ c₂ := p.adj_getVert_succ (i := 1) (by omega)
    have hc₂b : G.Adj c₂ b := by
      have hs := p.adj_getVert_succ (i := 2) (by omega)
      have hl : p.getVert 3 = b := by rw [show 3 = p.length by omega, Walk.getVert_length]
      rwa [hl] at hs
    have hdac₂ : G.dist a c₂ = 2 := by
      have hle := (hac₁.reachable.dist_triangle_left c₂).trans
        (by rw [dist_eq_one_iff_adj.mpr hac₁, dist_eq_one_iff_adj.mpr hc₁c₂])
      have htri := (hac₁.reachable.trans hc₁c₂.reachable).dist_triangle_left b
      rw [dist_eq_one_iff_adj.mpr hc₂b, hd3] at htri; omega
    have hdbc₁ : G.dist b c₁ = 2 := by
      have hle := (hc₂b.symm.reachable.dist_triangle_left c₁).trans
        (by rw [dist_eq_one_iff_adj.mpr hc₂b.symm, dist_eq_one_iff_adj.mpr hc₁c₂.symm])
      have htri := hac₁.reachable.dist_triangle_left b
      have hsym1 := dist_comm (G := G) (u := b) (v := a)
      have hsym2 := dist_comm (G := G) (u := c₁) (v := b)
      rw [dist_eq_one_iff_adj.mpr hac₁] at htri; omega
    have hc₁X : c₁ ∈ X := IsConvexSet.geodesicInterval_subset hX haX hbX
      (mem_geodesicInterval_of_dist_add' hac₁.reachable (hc₁c₂.reachable.trans hc₂b.reachable)
        (by rw [dist_eq_one_iff_adj.mpr hac₁, dist_comm, hdbc₁, hd3]))
    have hc₂X : c₂ ∈ X := IsConvexSet.geodesicInterval_subset hX haX hbX
      (mem_geodesicInterval_of_dist_add' (hac₁.reachable.trans hc₁c₂.reachable) hc₂b.reachable
        (by rw [hdac₂, dist_eq_one_iff_adj.mpr hc₂b, hd3]))
    have hrc₁z : G.Reachable c₁ z := hac₁.symm.reachable.trans hraz
    have hrc₂z : G.Reachable c₂ z := hc₂b.reachable.trans hrbz
    have hdc₁z_ge : 2 ≤ G.dist c₁ z := hd_ge2 c₁ hc₁X hrc₁z
    have hdc₂z_ge : 2 ≤ G.dist c₂ z := hd_ge2 c₂ hc₂X hrc₂z
    have hdc₁z_le : G.dist c₁ z ≤ 3 :=
      (hac₁.symm.reachable.dist_triangle_left z).trans
        (by rw [dist_eq_one_iff_adj.mpr hac₁.symm, hdaz])
    have hdc₂z_le : G.dist c₂ z ≤ 3 :=
      (hc₂b.reachable.dist_triangle_left z).trans
        (by rw [dist_eq_one_iff_adj.mpr hc₂b, hdbz])
    have hdbx : G.dist b x = 3 := by
      have hle1 := hby.reachable.dist_triangle_left x
      have hle2 := hzy.symm.reachable.dist_triangle_left x
      rw [dist_eq_one_iff_adj.mpr hby] at hle1
      rw [dist_eq_one_iff_adj.mpr hzy.symm, dist_eq_one_iff_adj.mpr hxz.symm] at hle2
      by_contra hlt
      have hnot : G.dist b x ≠ 3 := hlt
      have htri := hax.reachable.dist_triangle_left b
      rw [dist_eq_one_iff_adj.mpr hax, dist_comm (u := x) (v := b), hd3] at htri
      exact hxX (IsConvexSet.geodesicInterval_subset hX haX hbX
        (mem_geodesicInterval_of_dist_add' hax.reachable
          (hxz.reachable.trans (hzy.reachable.trans hby.symm.reachable))
          (by rw [dist_eq_one_iff_adj.mpr hax, dist_comm (u := x) (v := b), hd3]; omega)))
    rcases (by omega : G.dist c₁ z = 2 ∨ G.dist c₁ z = 3) with hdc₁2 | hdc₁3 <;>
      rcases (by omega : G.dist c₂ z = 2 ∨ G.dist c₂ z = 3) with hdc₂2 | hdc₂3
    · -- `d(c₁, z) = 2` and `d(c₂, z) = 2`: `TC(z)` on `c₁ ~ c₂`
      obtain ⟨w, hwc₁, hwc₂, hrzw, hdzw⟩ := (hG.isWeaklyModular z).1 hc₁c₂
        hrc₁z.symm (by rw [dist_comm, hdc₁2]; omega) (by rw [dist_comm, hdc₁2, dist_comm, hdc₂2])
      have hwz : G.Adj w z := dist_eq_one_iff_adj.mp (by
        rw [dist_comm (u := z) (v := c₁), hdc₁2] at hdzw; rw [dist_comm]; omega)
      have hna_wa : ¬ G.Adj w a := fun hwa ↦
        hzN1 ⟨w, IsConvexSet.geodesicInterval_subset hX haX hc₂X
          (mem_geodesicInterval_of_dist_add' hwa.symm.reachable hwc₂.reachable
            (by rw [dist_eq_one_iff_adj.mpr hwa.symm, dist_eq_one_iff_adj.mpr hwc₂, hdac₂])),
          hwz.reachable, (dist_eq_one_iff_adj.mpr hwz).le⟩
      have hna_wb : ¬ G.Adj w b := fun hwb ↦
        hzN1 ⟨w, IsConvexSet.geodesicInterval_subset hX hc₁X hbX
          (mem_geodesicInterval_of_dist_add' hwc₁.symm.reachable hwb.reachable
            (by
              rw [dist_eq_one_iff_adj.mpr hwc₁.symm, dist_eq_one_iff_adj.mpr hwb, dist_comm,
                hdbc₁])),
          hwz.reachable, (dist_eq_one_iff_adj.mpr hwz).le⟩
      have hna_c₂z : ¬ G.Adj c₂ z := fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at hdc₂2; omega
      have hna_c₂y : ¬ G.Adj c₂ y := fun hc₂y ↦ by
        have hday : G.dist a y = 3 := by
          have hle1 := hax.reachable.dist_triangle_left y
          have hle2 := hxz.reachable.dist_triangle_left y
          rw [dist_eq_one_iff_adj.mpr hax] at hle1
          rw [dist_eq_one_iff_adj.mpr hxz, dist_eq_one_iff_adj.mpr hzy] at hle2
          by_contra hlt
          have hnot : G.dist a y ≠ 3 := hlt
          have htri :=
            (hax.reachable.trans (hxz.reachable.trans hzy.reachable)).dist_triangle_left b
          rw [dist_eq_one_iff_adj.mpr hby.symm, hd3] at htri
          exact hyX (IsConvexSet.geodesicInterval_subset hX haX hbX
            (mem_geodesicInterval_of_dist_add'
              (hax.reachable.trans (hxz.reachable.trans hzy.reachable))
              hby.symm.reachable (by rw [dist_eq_one_iff_adj.mpr hby.symm, hd3]; omega)))
        have hdc₁y : G.dist c₁ y = 2 := by
          have hle := (hc₁c₂.reachable.dist_triangle_left y).trans
            (by rw [dist_eq_one_iff_adj.mpr hc₁c₂, dist_eq_one_iff_adj.mpr hc₂y])
          have htri := hac₁.reachable.dist_triangle_left y
          rw [dist_eq_one_iff_adj.mpr hac₁, hday] at htri; omega
        have hwy : G.Adj w y := by
          rcases not_four_cycle_of_isEmpty hwc₂ hc₂y hzy.symm hwz.symm
            (fun h ↦ by rw [h] at hwc₁; rw [dist_eq_one_iff_adj.mpr hwc₁.symm] at hdc₁y; omega)
            (fun h ↦ hzX (h ▸ hc₂X)) hG.no_cycleGraph_four with h | h
          · exact h
          · exact absurd h hna_c₂z
        have hna_c₁z : ¬ G.Adj c₁ z := fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at hdc₁2; omega
        have hna_c₁y : ¬ G.Adj c₁ y := fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at hdc₁y; omega
        have hna_xc₂ : ¬ G.Adj x c₂ := fun hxc₂ ↦ by
          have htri := hc₂b.symm.reachable.dist_triangle_left x
          rw [dist_eq_one_iff_adj.mpr hc₂b.symm, dist_eq_one_iff_adj.mpr hxc₂.symm] at htri; omega
        have hc₁x : G.Adj c₁ x := by
          rcases not_five_cycle_of_isEmpty hwc₁ hac₁.symm hax hxz hwz.symm
            ⟨fun h ↦ by rw [h] at hwz; exact hna_az hwz,
              fun h ↦ by rw [h] at hwy; exact hna_xy hwy,
              fun h ↦ hxX (h ▸ hc₁X),
              fun h ↦ hzX (h ▸ hc₁X),
              hne_az⟩ hG.no_cycleGraph_five with h | h | h | h | h
          · exact absurd h hna_wa
          · rcases not_four_cycle_of_isEmpty h hax.symm hac₁ hwc₁.symm
              (fun h0 ↦ by rw [h0] at hwz; exact hna_az hwz) (fun h0 ↦ hxX (h0 ▸ hc₁X))
              hG.no_cycleGraph_four with h' | h'
            · exact absurd h' hna_wa
            · exact h'.symm
          · exact h
          · exact absurd h hna_c₁z
          · exact absurd h hna_az
        rcases not_five_cycle_of_isEmpty hc₁x hxz hzy hc₂y.symm hc₁c₂.symm
          ⟨fun h ↦ hzX (h ▸ hc₁X), fun h ↦ hyX (h ▸ hc₁X), hne_xy,
            fun h ↦ hxX (h ▸ hc₂X), fun h ↦ hzX (h ▸ hc₂X)⟩ hG.no_cycleGraph_five with
          h | h | h | h | h
        · exact hna_c₁z h
        · exact hna_c₁y h
        · exact hna_xy h
        · exact hna_xc₂ h
        · exact hna_c₂z h.symm
      have hna_wy : ¬ G.Adj w y := fun hwy ↦ by
        rcases not_four_cycle_of_isEmpty hwy hby.symm hc₂b.symm hwc₂.symm
          (fun h ↦ by subst h; exact hzN1 ⟨w, hbX, hwz.reachable, (dist_eq_one_iff_adj.mpr hwz).le⟩)
          (fun h ↦ hyX (h ▸ hc₂X)) hG.no_cycleGraph_four with h | h
        · exact hna_wb h
        · exact hna_c₂y h.symm
      rcases not_five_cycle_of_isEmpty hwc₂ hc₂b hby hzy.symm hwz.symm
        ⟨fun h ↦ by subst h; exact hzN1 ⟨w, hbX, hwz.reachable, (dist_eq_one_iff_adj.mpr hwz).le⟩,
          fun h ↦ hna_c₂y (h ▸ hwc₂.symm),
          fun h ↦ hyX (h ▸ hc₂X), fun h ↦ hzX (h ▸ hc₂X), hne_bz⟩
        hG.no_cycleGraph_five with h | h | h | h | h
      · exact hna_wb h
      · exact hna_wy h
      · exact hna_c₂y h
      · exact hna_c₂z h
      · exact hna_bz h
    · -- `d(c₁, z) = 2` and `d(c₂, z) = 3`: `QC(z)` on `b ~ c₂ ~ c₁`
      have hna_bc₁ : ¬ G.Adj b c₁ := fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at hdbc₁; omega
      obtain ⟨w, hwb, hwc₁, hrzw, hdzw⟩ := (hG.isWeaklyModular z).2 hc₂b.symm hc₁c₂.symm
        (fun h ↦ by rw [h] at hdbc₁; simp at hdbc₁) hna_bc₁ hrc₂z.symm
        (by rw [dist_comm, hdbz]) (by rw [dist_comm, hdbz, dist_comm, hdc₁2])
        (by rw [dist_comm, hdbz, dist_comm, hdc₂3])
      have hwz : G.Adj w z := dist_eq_one_iff_adj.mp (by
        rw [dist_comm (u := z) (v := b), hdbz] at hdzw; rw [dist_comm]; omega)
      exact hzN1 ⟨w, IsConvexSet.geodesicInterval_subset hX hc₁X hbX
        (mem_geodesicInterval_of_dist_add' hwc₁.symm.reachable hwb.reachable
          (by
            rw [dist_eq_one_iff_adj.mpr hwc₁.symm, dist_eq_one_iff_adj.mpr hwb, dist_comm, hdbc₁])),
        hwz.reachable, (dist_eq_one_iff_adj.mpr hwz).le⟩
    · -- `d(c₁, z) = 3` and `d(c₂, z) = 2`: `QC(z)` on `a ~ c₁ ~ c₂`
      have hna_ac₂ : ¬ G.Adj a c₂ := fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at hdac₂; omega
      obtain ⟨w, hwa, hwc₂, hrzw, hdzw⟩ := (hG.isWeaklyModular z).2 hac₁ hc₁c₂
        (fun h ↦ by rw [h] at hdac₂; simp at hdac₂) hna_ac₂ hrc₁z.symm
        (by rw [dist_comm, hdaz]) (by rw [dist_comm, hdaz, dist_comm, hdc₂2])
        (by rw [dist_comm, hdaz, dist_comm, hdc₁3])
      have hwz : G.Adj w z := dist_eq_one_iff_adj.mp (by
        rw [dist_comm (u := z) (v := a), hdaz] at hdzw; rw [dist_comm]; omega)
      exact hzN1 ⟨w, IsConvexSet.geodesicInterval_subset hX haX hc₂X
        (mem_geodesicInterval_of_dist_add' hwa.symm.reachable hwc₂.reachable
          (by rw [dist_eq_one_iff_adj.mpr hwa.symm, dist_eq_one_iff_adj.mpr hwc₂, hdac₂])),
        hwz.reachable, (dist_eq_one_iff_adj.mpr hwz).le⟩
    · -- `d(c₁, z) = 3` and `d(c₂, z) = 3`: `TC(z)` on `c₁ ~ c₂` and `4`-cycle `a - w - u - c₁ - a`
      obtain ⟨u, huc₁, huc₂, hrzu, hdzu⟩ := (hG.isWeaklyModular z).1 hc₁c₂
        hrc₁z.symm (by rw [dist_comm, hdc₁3]; omega) (by rw [dist_comm, hdc₁3, dist_comm, hdc₂3])
      have hne_au : a ≠ u := fun h ↦ by
        subst h; exact absurd hdac₂ (by rw [dist_eq_one_iff_adj.mpr huc₂]; omega)
      have hna_au : ¬ G.Adj a u := by
        intro hau
        obtain ⟨w, hwa, hwu, hrzw, hdzw⟩ := (hG.isWeaklyModular z).1 hau
          hraz.symm (by rw [dist_comm, hdaz]; omega)
          (by rw [dist_comm (u := z) (v := c₁), hdc₁3] at hdzu; rw [dist_comm, hdaz]; omega)
        have hwz : G.Adj w z := dist_eq_one_iff_adj.mp (by
          rw [dist_comm (u := z) (v := a), hdaz] at hdzw; rw [dist_comm]; omega)
        have hna_wb : ¬ G.Adj w b := fun hwb ↦ by
          have htri := hwa.symm.reachable.dist_triangle_left b
          rw [dist_eq_one_iff_adj.mpr hwa.symm, dist_eq_one_iff_adj.mpr hwb, hd3] at htri; omega
        have hna_wy : ¬ G.Adj w y := fun hwy ↦
          hzN1 ⟨w, IsConvexSet.geodesicInterval_subset hX haX hbX
            (mem_geodesicInterval_of_dist_add'
              hwa.symm.reachable (hwy.reachable.trans hby.symm.reachable)
              (by
                have htri := hwy.reachable.dist_triangle_left b
                rw [dist_eq_one_iff_adj.mpr hwy, dist_eq_one_iff_adj.mpr hby.symm] at htri
                have hdwb : G.dist w b = 2 := dist_eq_two_of_not_adj'
                  (fun h ↦ by subst h; exact hna_bz hwz) hna_wb
                  (hwy.reachable.trans hby.symm.reachable) (by omega)
                rw [dist_eq_one_iff_adj.mpr hwa.symm, hdwb, hd3])),
            hwz.reachable, (dist_eq_one_iff_adj.mpr hwz).le⟩
        have hna_uz : ¬ G.Adj u z := fun h ↦ by
          rw [dist_comm, dist_eq_one_iff_adj.mpr h, dist_comm (u := z), hdc₁3] at hdzu; omega
        have hne_uz : u ≠ z := fun h ↦ by
          rw [h] at hdzu; simp only [dist_self] at hdzu
          rw [dist_comm (u := z) (v := c₁), hdc₁3] at hdzu; omega
        have hna_uy : ¬ G.Adj u y := fun huy ↦ by
          rcases not_four_cycle_of_isEmpty huy hzy.symm hwz.symm hwu
            hne_uz (fun h ↦ by rw [← h] at hna_wb; exact hna_wb hby.symm)
            hG.no_cycleGraph_four with h | h
          · exact hna_uz h
          · exact hna_wy h.symm
        by_cases hbu : G.Adj b u
        · rcases not_five_cycle_of_isEmpty hwu hbu.symm hby hzy.symm hwz.symm
            ⟨fun h ↦ by rw [h] at hwz; exact hna_bz hwz,
              fun h ↦ by rw [h] at hwu; exact hna_uy hwu.symm,
              fun h ↦ by rw [h] at hwu; exact hna_wy hwu,
              hne_uz,
              hne_bz⟩ hG.no_cycleGraph_five with h | h | h | h | h
          · exact hna_wb h
          · exact hna_wy h
          · exact hna_uy h
          · exact hna_uz h
          · exact hna_bz h
        · have hne_bu : b ≠ u := fun h ↦ by rw [← h] at hna_uy; exact hna_uy hby
          have hdbu : G.dist b u = 2 := dist_eq_two_of_not_adj' hne_bu hbu
            (hc₂b.symm.reachable.trans huc₂.symm.reachable)
            ((hc₂b.symm.reachable.dist_triangle_left u).trans
              (by rw [dist_eq_one_iff_adj.mpr hc₂b.symm, dist_eq_one_iff_adj.mpr huc₂.symm]))
          have hdbw : G.dist b w = 3 := by
            have hle := (hc₂b.symm.reachable.trans huc₂.symm.reachable).dist_triangle_left w
            rw [dist_eq_one_iff_adj.mpr hwu.symm, hdbu] at hle
            have hge := hwa.symm.reachable.dist_triangle_left b
            rw [dist_eq_one_iff_adj.mpr hwa.symm, hd3] at hge
            have hsym := dist_comm (G := G) (u := w) (v := b)
            have hne_bw : b ≠ w := fun h ↦ by subst h; exact hna_bz hwz
            have h1_bw : G.dist b w ≠ 1 := fun h ↦ hna_wb (dist_eq_one_iff_adj.mp h).symm
            have h2_bw : G.dist b w ≠ 2 := fun h ↦
              hzN1 ⟨w, IsConvexSet.geodesicInterval_subset hX haX hbX
                (mem_geodesicInterval_of_dist_add' hwa.symm.reachable
                  (hwz.reachable.trans hrbz.symm)
                  (by
                    rw [dist_eq_one_iff_adj.mpr hwa.symm, dist_comm (u := w) (v := b), h, hd3])),
                hwz.reachable, (dist_eq_one_iff_adj.mpr hwz).le⟩
            omega
          obtain ⟨v, hvu, hvz, hrbv, hdbv⟩ := (hG.isWeaklyModular b).2 hwu.symm hwz
            hne_uz hna_uz (hrbz.trans hrzw) (by omega) (by rw [hdbu, hdbz]) (by rw [hdbu, hdbw])
          have hbv : G.Adj b v := dist_eq_one_iff_adj.mp (by omega)
          have hna_vw : ¬ G.Adj v w := fun hvw ↦ by
            have htri := hbv.reachable.dist_triangle_left w
            rw [dist_eq_one_iff_adj.mpr hbv, dist_eq_one_iff_adj.mpr hvw] at htri; omega
          have hne_vw : v ≠ w := fun h ↦ by
            rw [h] at hbv; rw [dist_eq_one_iff_adj.mpr hbv] at hdbw; omega
          rcases not_four_cycle_of_isEmpty hvu hwu.symm hwz hvz.symm
            hne_vw hne_uz hG.no_cycleGraph_four with h | h
          · exact hna_vw h
          · exact hna_uz h
      obtain ⟨w, hwa, hwu, hrzw, hdzw⟩ := (hG.isWeaklyModular z).2 hac₁ huc₁.symm hne_au hna_au
        hrc₁z.symm (by rw [dist_comm, hdaz])
        (by rw [dist_comm (u := z) (v := c₁), hdc₁3] at hdzu; rw [dist_comm, hdaz]; omega)
        (by rw [dist_comm (u := z) (v := c₁), hdc₁3, dist_comm (u := z) (v := a), hdaz])
      have hwz : G.Adj w z := dist_eq_one_iff_adj.mp (by
        rw [dist_comm (u := z) (v := a), hdaz] at hdzw; rw [dist_comm]; omega)
      have hwc₁ : G.Adj w c₁ := by
        rcases not_four_cycle_of_isEmpty hwa.symm hwu huc₁ hac₁.symm hne_au
          (fun h ↦ by subst h; rw [dist_eq_one_iff_adj.mpr hwz] at hdc₁3; omega)
          hG.no_cycleGraph_four with h | h
        · exact absurd h hna_au
        · exact h
      have htri := hwc₁.symm.reachable.dist_triangle_left z
      rw [dist_eq_one_iff_adj.mpr hwc₁.symm, dist_eq_one_iff_adj.mpr hwz, hdc₁3] at htri; omega
  · -- `d(a, b) = 4`: `a - x - z - y - b` is a shortest walk, so `z ∈ I(a, b) ⊆ X`
    exact hzX (IsConvexSet.geodesicInterval_subset hX haX hbX
      (mem_geodesicInterval_of_dist_add' (hax.reachable.trans hxz.reachable)
        (hzy.reachable.trans hby.symm.reachable)
        (by
          have hdaz_le := hax.reachable.dist_triangle_left z
          rw [dist_eq_one_iff_adj.mpr hax, dist_eq_one_iff_adj.mpr hxz] at hdaz_le
          have hdzb_le := hzy.reachable.dist_triangle_left b
          rw [dist_eq_one_iff_adj.mpr hzy, dist_eq_one_iff_adj.mpr hby.symm] at hdzb_le
          have htri := (hax.reachable.trans hxz.reachable).dist_triangle_left b
          rw [hd4] at htri ⊢; omega)))

private lemma mem_geodesicInterval_adj_of_dist_eq_two {x y z : V} (hdxy : G.dist x y = 2)
    (hz : z ∈ geodesicInterval G x y) (hzx : z ≠ x) (hzy : z ≠ y) :
    G.Adj x z ∧ G.Adj z y ∧ x ≠ y ∧ ¬ G.Adj x y := by
  obtain ⟨hrxz, hrzy, hsum⟩ := mem_geodesicInterval_iff_dist.mp hz
  have h1 : 0 < G.dist x z := Nat.pos_of_ne_zero (hrxz.dist_eq_zero_iff.not.mpr hzx.symm)
  have h2 : 0 < G.dist z y := Nat.pos_of_ne_zero (hrzy.dist_eq_zero_iff.not.mpr hzy)
  refine ⟨dist_eq_one_iff_adj.mp (by omega), dist_eq_one_iff_adj.mp (by omega),
    fun h ↦ by rw [h] at hdxy; simp at hdxy,
    fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at hdxy; omega⟩

variable (G)

/-- **Farber–Jamison / Soltan–Chepoi theorem (1-neighborhood version)**: a graph `G` is bridged
if and only if `G.setClosedBall X 1` (`N[X]`) is geodesically convex for every geodesically
convex set `X : Set V`. -/
theorem isBridged_iff_isConvexSet_setClosedBall_one :
    G.IsBridged ↔ ∀ {X : Set V}, IsConvexSet G X → IsConvexSet G (G.setClosedBall X 1) := by
  classical
  constructor
  · intro hG X hX
    rw [isConvexSet_iff_geodesicInterval_subset]
    intro u v hu hv w hw
    have hruv : G.Reachable u v := (mem_geodesicInterval.mp hw).1
    let C : Set V := {y : V | y ∈ G.setClosedBall X 1 ∧ G.Reachable u y}
    have huC : u ∈ C := ⟨hu, .rfl⟩
    have : Nonempty C := ⟨⟨u, huC⟩⟩
    have hconn : (G.induce C).Connected := by
      refine ⟨fun ⟨y₁, hy₁C⟩ ⟨y₂, hy₂C⟩ ↦ ?_⟩
      obtain ⟨a₁, ha₁X, hra₁y₁, hda₁y₁⟩ := hy₁C.1
      obtain ⟨a₂, ha₂X, hra₂y₂, hda₂y₂⟩ := hy₂C.1
      have ha₁C : a₁ ∈ C := ⟨G.subset_setClosedBall X 1 ha₁X, hy₁C.2.trans hra₁y₁.symm⟩
      have ha₂C : a₂ ∈ C := ⟨G.subset_setClosedBall X 1 ha₂X, hy₂C.2.trans hra₂y₂.symm⟩
      have hy₁_a₁ : (G.induce C).Reachable ⟨y₁, hy₁C⟩ ⟨a₁, ha₁C⟩ := by
        rcases eq_or_ne a₁ y₁ with rfl | hne
        · exact .rfl
        · have hadj : G.Adj a₁ y₁ := dist_eq_one_iff_adj.mp (by
            have := hra₁y₁.dist_eq_zero_iff.not.mpr hne; omega)
          exact Adj.reachable hadj.symm
      have hy₂_a₂ : (G.induce C).Reachable ⟨y₂, hy₂C⟩ ⟨a₂, ha₂C⟩ := by
        rcases eq_or_ne a₂ y₂ with rfl | hne
        · exact .rfl
        · have hadj : G.Adj a₂ y₂ := dist_eq_one_iff_adj.mp (by
            have := hra₂y₂.dist_eq_zero_iff.not.mpr hne; omega)
          exact Adj.reachable hadj.symm
      have ha₁_a₂ : (G.induce C).Reachable ⟨a₁, ha₁C⟩ ⟨a₂, ha₂C⟩ := by
        obtain ⟨p, hp⟩ :=
          (hra₁y₁.trans (hy₁C.2.symm.trans (hy₂C.2.trans hra₂y₂.symm))).exists_walk_length_eq_dist
        have hpC : ∀ z ∈ p.support, z ∈ C := by
          intro z hz
          have hzI : z ∈ geodesicInterval G a₁ a₂ :=
            mem_geodesicInterval_iff_exists_walk_length_eq_dist.mpr ⟨p, hp, hz⟩
          exact ⟨G.subset_setClosedBall X 1
              (IsConvexSet.geodesicInterval_subset hX ha₁X ha₂X hzI),
            ha₁C.2.trans (p.takeUntil z hz).reachable⟩
        exact ⟨p.induce C hpC⟩
      exact hy₁_a₁.trans (ha₁_a₂.trans hy₂_a₂.symm)
    have hloc : G.IsLocallyGeodesicConvex C := by
      rw [isLocallyGeodesicConvex_iff_dist]
      intro x y hxC hyC hxy z hz
      rcases eq_or_ne z x with rfl | hzx
      · exact hxC
      · rcases eq_or_ne z y with rfl | hzy
        · exact hyC
        · obtain ⟨hxz, hzy', hne_xy, hna_xy⟩ :=
            mem_geodesicInterval_adj_of_dist_eq_two hxy.2 hz hzx hzy
          exact ⟨bridged_setClosedBall_one_mem_of_two_path hG hX hxC.1 hyC.1 hxz hzy' hne_xy hna_xy,
            hxC.2.trans hxz.reachable⟩
    have hconvC : IsConvexSet G C :=
      (hG.isWeaklyModular.isMeshed.isConvexSet_iff_isLocallyGeodesicConvex hconn).mpr hloc
    exact (IsConvexSet.geodesicInterval_subset hconvC ⟨hu, .rfl⟩ ⟨hv, hruv⟩ hw).1
  · intro hball
    have hno4 : IsEmpty (cycleGraph 4 ↪g G) := by
      refine ⟨fun f ↦ ?_⟩
      have h01 : G.Adj (f 0) (f 1) := f.map_adj_iff.mpr (by decide)
      have h12 : G.Adj (f 1) (f 2) := f.map_adj_iff.mpr (by decide)
      have h23 : G.Adj (f 2) (f 3) := f.map_adj_iff.mpr (by decide)
      have h03 : G.Adj (f 0) (f 3) := f.map_adj_iff.mpr (by decide)
      have hna02 : ¬ G.Adj (f 0) (f 2) := fun h ↦ absurd (f.map_adj_iff.mp h) (by decide)
      have hne02 : f 0 ≠ f 2 := f.injective.ne (by decide)
      have h02 : G.dist (f 0) (f 2) = 2 := dist_eq_two_of_not_adj' hne02 hna02
        (h01.reachable.trans h12.reachable) ((h01.reachable.dist_triangle_left (f 2)).trans
          (by rw [dist_eq_one_iff_adj.mpr h01, dist_eq_one_iff_adj.mpr h12]))
      have hna13 : ¬ G.Adj (f 1) (f 3) := fun h ↦ absurd (f.map_adj_iff.mp h) (by decide)
      have hne13 : f 1 ≠ f 3 := f.injective.ne (by decide)
      have h13 : G.dist (f 1) (f 3) = 2 := dist_eq_two_of_not_adj' hne13 hna13
        (h12.reachable.trans h23.reachable) ((h12.reachable.dist_triangle_left (f 3)).trans
          (by rw [dist_eq_one_iff_adj.mpr h12, dist_eq_one_iff_adj.mpr h23]))
      have hconv : IsConvexSet G (G.closedBall (f 0) 1) := by
        simpa using hball (isConvexSet_singleton G (f 0))
      have hmem := IsConvexSet.geodesicInterval_subset hconv
        ⟨h01.reachable, (dist_eq_one_iff_adj.mpr h01).le⟩
        ⟨h03.reachable, (dist_eq_one_iff_adj.mpr h03).le⟩
        (mem_geodesicInterval_of_dist_add' h12.reachable h23.reachable
          (by rw [dist_eq_one_iff_adj.mpr h12, dist_eq_one_iff_adj.mpr h23, h13]))
      have hle := hmem.2; omega
    have hno5 : IsEmpty (cycleGraph 5 ↪g G) := by
      refine ⟨fun f ↦ ?_⟩
      have h01 : G.Adj (f 0) (f 1) := f.map_adj_iff.mpr (by decide)
      have h12 : G.Adj (f 1) (f 2) := f.map_adj_iff.mpr (by decide)
      have h23 : G.Adj (f 2) (f 3) := f.map_adj_iff.mpr (by decide)
      have h34 : G.Adj (f 3) (f 4) := f.map_adj_iff.mpr (by decide)
      have h04 : G.Adj (f 0) (f 4) := f.map_adj_iff.mpr (by decide)
      have hna24 : ¬ G.Adj (f 2) (f 4) := fun h ↦ absurd (f.map_adj_iff.mp h) (by decide)
      have hne24 : f 2 ≠ f 4 := f.injective.ne (by decide)
      have h24 : G.dist (f 2) (f 4) = 2 := dist_eq_two_of_not_adj' hne24 hna24
        (h23.reachable.trans h34.reachable) ((h23.reachable.dist_triangle_left (f 4)).trans
          (by rw [dist_eq_one_iff_adj.mpr h23, dist_eq_one_iff_adj.mpr h34]))
      have hconv : IsConvexSet G (G.setClosedBall {f 0, f 1} 1) :=
        hball (isConvexSet_pair_of_adj h01)
      have hmem := IsConvexSet.geodesicInterval_subset hconv
        ⟨f 1, by simp, h12.reachable, (dist_eq_one_iff_adj.mpr h12).le⟩
        ⟨f 0, by simp, h04.reachable, (dist_eq_one_iff_adj.mpr h04).le⟩
        (mem_geodesicInterval_of_dist_add' h23.reachable h34.reachable
          (by rw [dist_eq_one_iff_adj.mpr h23, dist_eq_one_iff_adj.mpr h34, h24]))
      obtain ⟨w, hw, hrw3, hdw3⟩ := hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · have hne03 : f 0 ≠ f 3 := f.injective.ne (by decide)
        have h03 : G.Adj (f 0) (f 3) := dist_eq_one_iff_adj.mp (by
          have := hrw3.dist_eq_zero_iff.not.mpr hne03; omega)
        exact absurd (f.map_adj_iff.mp h03) (by decide)
      · have hne13 : f 1 ≠ f 3 := f.injective.ne (by decide)
        have h13 : G.Adj (f 1) (f 3) := dist_eq_one_iff_adj.mp (by
          have := hrw3.dist_eq_zero_iff.not.mpr hne13; omega)
        exact absurd (f.map_adj_iff.mp h13) (by decide)
    have hball_conv : ∀ (u : V) (r : ℕ), IsConvexSet G (G.closedBall u r) := by
      intro u r
      induction r with
      | zero => rw [closedBall_zero]; exact isConvexSet_singleton G u
      | succ r ih =>
        rw [← setClosedBall_singleton, setClosedBall_succ_eq, setClosedBall_singleton]
        exact hball ih
    have htc : G.IsTriangleCond := by
      intro u v w hvw hruv hd1 heq
      let k := G.dist u v
      have hruw : G.Reachable u w := hruv.trans hvw.reachable
      obtain ⟨v', hvv', hruv', hdv'⟩ := exists_adj_dist_pred' hruv (by omega)
      obtain ⟨w', hww', hruw', hdw'⟩ := exists_adj_dist_pred' hruw (by omega)
      by_cases hvv'w : G.Adj v' w
      · exact ⟨v', hvv', hvv'w, hruv', hdv'⟩
      · by_cases hw'v : G.Adj w' v
        · exact ⟨w', hw'v, hww', hruw', by omega⟩
        · have hne_v'w' : v' ≠ w' := fun h ↦ by subst h; exact hw'v hvv'
          by_cases hadj_v'w' : G.Adj v' w'
          · rcases not_four_cycle_of_isEmpty hvv' hvw hww'.symm hadj_v'w'.symm
              (fun h ↦ by rw [h] at hdv'; omega)
              (fun h ↦ by rw [← h] at hdw'; omega) hno4 with h | h
            · exact absurd h hvv'w
            · exact absurd h.symm hw'v
          · have hrv'w' : G.Reachable v' w' :=
              hvv'.reachable.trans (hvw.reachable.trans hww'.symm.reachable)
            have hdv'_le : G.dist v' w' ≤ 3 := by
              have h1 := hvv'.reachable.dist_triangle_left w'
              have h2 := hvw.reachable.dist_triangle_left w'
              rw [dist_eq_one_iff_adj.mpr hvv'] at h1
              rw [dist_eq_one_iff_adj.mpr hvw, dist_eq_one_iff_adj.mpr hww'.symm] at h2
              omega
            have hdv'_ge : 2 ≤ G.dist v' w' := by
              by_contra hlt
              have hd1' : G.dist v' w' = 1 := by
                have := hrv'w'.dist_eq_zero_iff.not.mpr hne_v'w'; omega
              exact hadj_v'w' (dist_eq_one_iff_adj.mp hd1')
            rcases (by omega : G.dist v' w' = 2 ∨ G.dist v' w' = 3) with hdv2 | hdv3
            · obtain ⟨p, hp⟩ := hrv'w'.exists_walk_length_eq_dist
              let x := p.getVert 1
              have hv'x : G.Adj v' x := by
                have hs := p.adj_getVert_succ (i := 0) (by omega); simpa using hs
              have hxw' : G.Adj x w' := by
                have hs := p.adj_getVert_succ (i := 1) (by omega)
                have hl : p.getVert 2 = w' := by
                  rw [show 2 = p.length by omega, Walk.getVert_length]
                rwa [hl] at hs
              have hxB : x ∈ G.closedBall u (k - 1) :=
                IsConvexSet.geodesicInterval_subset (hball_conv u (k - 1))
                  ⟨hruv', by omega⟩ ⟨hruw', by omega⟩
                  (mem_geodesicInterval_of_dist_add' hv'x.reachable hxw'.reachable
                    (by rw [dist_eq_one_iff_adj.mpr hv'x, dist_eq_one_iff_adj.mpr hxw', hdv2]))
              have hxv_or_xw : G.Adj x v ∨ G.Adj x w := by
                rcases not_five_cycle_of_isEmpty hv'x.symm hvv' hvw hww'.symm hxw'.symm
                  ⟨fun h ↦ by rw [h] at hxB; have := hxB.2; omega,
                    fun h ↦ by rw [h] at hxB; have := hxB.2; omega,
                    fun h ↦ by rw [h] at hdv'; omega,
                    hne_v'w',
                    fun h ↦ by rw [← h] at hdw'; omega⟩ hno5 with h | h | h | h | h
                · exact Or.inl h
                · exact Or.inr h
                · exact absurd h hvv'w
                · exact absurd h hadj_v'w'
                · exact absurd h.symm hw'v
              rcases hxv_or_xw with hxv | hxw
              · have hdx_ge : k ≤ G.dist u x + 1 :=
                  (hxB.1.dist_triangle_left v).trans (by rw [dist_eq_one_iff_adj.mpr hxv])
                have hxw2 : G.Adj x w := by
                  rcases not_four_cycle_of_isEmpty hxv hvw hww'.symm hxw'.symm
                    (fun h ↦ by rw [h] at hxB; have := hxB.2; omega)
                    (fun h ↦ by rw [← h] at hdw'; omega) hno4 with h | h
                  · exact h
                  · exact absurd h.symm hw'v
                exact ⟨x, hxv, hxw2, hxB.1, by have := hxB.2; omega⟩
              · have hdx_ge : k ≤ G.dist u x + 1 := by
                  have htri := hxB.1.dist_triangle_left w
                  rw [dist_eq_one_iff_adj.mpr hxw] at htri; omega
                have hxv2 : G.Adj x v := by
                  rcases not_four_cycle_of_isEmpty hvv' hvw hxw.symm hv'x.symm
                    (fun h ↦ by rw [h] at hdv'; omega)
                    (fun h ↦ by rw [← h] at hxB; have := hxB.2; omega) hno4 with h | h
                  · exact absurd h hvv'w
                  · exact h.symm
                exact ⟨x, hxv2, hxw, hxB.1, by have := hxB.2; omega⟩
            · have hvB : v ∈ G.closedBall u (k - 1) :=
                IsConvexSet.geodesicInterval_subset (hball_conv u (k - 1))
                  ⟨hruv', by omega⟩ ⟨hruw', by omega⟩
                  (mem_geodesicInterval_of_dist_add'
                    hvv'.reachable (hvw.reachable.trans hww'.symm.reachable)
                    (by
                      have hle_vw' := hvw.reachable.dist_triangle_left w'
                      rw [dist_eq_one_iff_adj.mpr hvw, dist_eq_one_iff_adj.mpr hww'.symm] at hle_vw'
                      have hge_vw' := hvv'.reachable.dist_triangle_left w'
                      rw [dist_eq_one_iff_adj.mpr hvv', hdv3] at hge_vw' ⊢; omega))
              have := hvB.2; omega
    have hqc : G.IsQuadrangleCond := by
      intro u v w z hvz hzw hne_vw hna_vw hruz h2u heq_vw hdz_eq
      let k := G.dist u v
      have hruv : G.Reachable u v := hruz.trans hvz.symm.reachable
      have hruw : G.Reachable u w := hruz.trans hzw.reachable
      obtain ⟨w', hww', hruw', hdw'⟩ := exists_adj_dist_pred' hruw (by omega)
      by_cases hvw' : G.Adj w' v
      · exact ⟨w', hvw', hww', hruw', by omega⟩
      · have hne_vw' : v ≠ w' := fun h ↦ by rw [h] at heq_vw; omega
        have hrvw' : G.Reachable v w' :=
          hvz.reachable.trans (hzw.reachable.trans hww'.symm.reachable)
        have hdvw'_ge : 2 ≤ G.dist v w' := by
          by_contra hlt
          have hd1' : G.dist v w' = 1 := by
            have := hrvw'.dist_eq_zero_iff.not.mpr hne_vw'; omega
          exact hvw' (dist_eq_one_iff_adj.mp hd1').symm
        have hdvw'_le : G.dist v w' ≤ 3 := by
          have h1 := hvz.reachable.dist_triangle_left w'
          have h2 := hzw.reachable.dist_triangle_left w'
          rw [dist_eq_one_iff_adj.mpr hvz] at h1
          rw [dist_eq_one_iff_adj.mpr hzw, dist_eq_one_iff_adj.mpr hww'.symm] at h2
          omega
        rcases (by omega : G.dist v w' = 2 ∨ G.dist v w' = 3) with hdv2 | hdv3
        · obtain ⟨p, hp⟩ := hrvw'.exists_walk_length_eq_dist
          let y := p.getVert 1
          have hvy : G.Adj v y := by
            have hs := p.adj_getVert_succ (i := 0) (by omega); simpa using hs
          have hyw' : G.Adj y w' := by
            have hs := p.adj_getVert_succ (i := 1) (by omega)
            have hl : p.getVert 2 = w' := by rw [show 2 = p.length by omega, Walk.getVert_length]
            rwa [hl] at hs
          have hyB : y ∈ G.closedBall u k :=
            IsConvexSet.geodesicInterval_subset (hball_conv u k)
            ⟨hruv, le_rfl⟩ ⟨hruw', by omega⟩
            (mem_geodesicInterval_of_dist_add' hvy.reachable hyw'.reachable
              (by rw [dist_eq_one_iff_adj.mpr hvy, dist_eq_one_iff_adj.mpr hyw', hdv2]))
          have hna_zw' : ¬ G.Adj z w' := fun hzw' ↦ by
            have htri := hruw'.dist_triangle_left z
            rw [dist_eq_one_iff_adj.mpr hzw'.symm] at htri; omega
          have hyw : G.Adj y w := by
            rcases not_five_cycle_of_isEmpty hvy.symm hvz hzw hww'.symm hyw'.symm
              ⟨fun h ↦ by rw [h] at hyB; have := hyB.2; omega,
                fun h ↦ by rw [h] at hvy; exact hna_vw hvy,
                hne_vw,
                hne_vw',
                fun h ↦ by rw [← h] at hdw'; omega⟩ hno5 with h | h | h | h | h
            · -- `y ~ z` gives `4`-cycle `y - z - w - w'`
              rcases not_four_cycle_of_isEmpty h hzw hww'.symm hyw'.symm
                (fun h' ↦ by rw [h'] at hvy; exact hna_vw hvy)
                (fun h' ↦ by rw [← h'] at hdw'; omega) hno4 with h' | h'
              · exact h'
              · exact absurd h' hna_zw'
            · exact h
            · exact absurd h hna_vw
            · exact absurd h.symm hvw'
            · exact absurd h hna_zw'
          have hdy_ge : k ≤ G.dist u y + 1 := by
            have htri := hyB.1.dist_triangle_left v
            rw [dist_eq_one_iff_adj.mpr hvy.symm] at htri; dsimp only [k]; omega
          by_cases hdyk : G.dist u y = k
          · obtain ⟨q, hqy, hqv, hruq, hdq⟩ := (htc u) hvy.symm hyB.1
              (by dsimp only [k] at hdyk; omega) (by dsimp only [k] at hdyk; exact hdyk)
            by_cases hqw : G.Adj q w
            · exact ⟨q, hqv, hqw, hruq, by dsimp only [k] at hdyk; omega⟩
            · have hne_qw' : q ≠ w' := fun h ↦ by subst h; exact hvw' hqv
              have hrqw' : G.Reachable q w' := hqy.reachable.trans hyw'.reachable
              have hqw' : G.Adj q w' := by
                by_contra hna_qw'
                have hdqw' : G.dist q w' = 2 := dist_eq_two_of_not_adj' hne_qw' hna_qw' hrqw'
                  ((hqy.reachable.dist_triangle_left w').trans
                    (by rw [dist_eq_one_iff_adj.mpr hqy, dist_eq_one_iff_adj.mpr hyw']))
                have hyB' : y ∈ G.closedBall u (k - 1) :=
                  IsConvexSet.geodesicInterval_subset (hball_conv u (k - 1))
                    ⟨hruq, by dsimp only [k] at hdyk; omega⟩ ⟨hruw', by omega⟩
                    (mem_geodesicInterval_of_dist_add' hqy.reachable hyw'.reachable
                      (by rw [dist_eq_one_iff_adj.mpr hqy, dist_eq_one_iff_adj.mpr hyw', hdqw']))
                have hy_le := hyB'.2; dsimp only [k] at hdyk hy_le; omega
              have hna_qz : ¬ G.Adj q z := fun hqz ↦ by
                have htri := hruq.dist_triangle_left z
                rw [dist_eq_one_iff_adj.mpr hqz] at htri; dsimp only [k] at hdyk; omega
              have hna_w'z : ¬ G.Adj w' z := fun hw'z ↦ by
                have htri := hruw'.dist_triangle_left z
                rw [dist_eq_one_iff_adj.mpr hw'z] at htri; omega
              rcases not_five_cycle_of_isEmpty hqw' hww' hzw.symm hvz.symm hqv.symm
                ⟨fun h ↦ by rw [h] at hqv; exact hna_vw hqv.symm,
                  fun h ↦ by subst h; dsimp only [k] at hdyk; omega,
                  fun h ↦ by subst h; omega,
                  (fun h ↦ by rw [h] at hww'; exact hna_vw hww'),
                  hne_vw.symm⟩ hno5 with h | h | h | h | h
              · exact absurd h hqw
              · exact absurd h hna_qz
              · exact absurd h hna_w'z
              · exact absurd h hvw'
              · exact absurd h.symm hna_vw
          · have hyk : G.dist u y ≤ k := hyB.2
            dsimp only [k] at hyk hdyk
            exact ⟨y, hvy.symm, hyw, hyB.1, by omega⟩
        · have hzB : z ∈ G.closedBall u k :=
            IsConvexSet.geodesicInterval_subset (hball_conv u k)
            ⟨hruv, le_rfl⟩ ⟨hruw', by omega⟩
            (mem_geodesicInterval_of_dist_add'
              hvz.reachable (hzw.reachable.trans hww'.symm.reachable)
              (by
                have hle_zw' := hzw.reachable.dist_triangle_left w'
                rw [dist_eq_one_iff_adj.mpr hzw, dist_eq_one_iff_adj.mpr hww'.symm] at hle_zw'
                have hge_zw' := hvz.reachable.dist_triangle_left w'
                rw [dist_eq_one_iff_adj.mpr hvz, hdv3] at hge_zw' ⊢; omega))
          have := hzB.2; omega
    exact ⟨fun u ↦ ⟨htc u, hqc u⟩, hno4, hno5⟩

/-- **Farber–Jamison / Soltan–Chepoi theorem (all-radii version)**: a graph `G` is bridged if
and only if `G.setClosedBall X k` (`B_k(X)`) is geodesically convex for every geodesically
convex set `X : Set V` and every radius `k : ℕ`. -/
theorem isBridged_iff_forall_isConvexSet_setClosedBall :
    G.IsBridged ↔
      ∀ (k : ℕ) {X : Set V}, IsConvexSet G X → IsConvexSet G (G.setClosedBall X k) := by
  rw [isBridged_iff_isConvexSet_setClosedBall_one]
  refine ⟨fun h1 k X hX ↦ ?_, fun hk X hX ↦ hk 1 hX⟩
  induction k with
  | zero => rw [setClosedBall_zero]; exact hX
  | succ k ih => rw [setClosedBall_succ_eq]; exact h1 ih

variable {G}

/-- Every bridged graph is weakly bridged. -/
theorem IsBridged.isWeaklyBridged (hG : G.IsBridged) : G.IsWeaklyBridged := by
  refine ⟨hG.isWeaklyModular, fun v k ↦ ?_⟩
  rw [← setClosedBall_singleton]
  exact (isBridged_iff_forall_isConvexSet_setClosedBall G).mp hG k (isConvexSet_singleton G v)

end FarberJamison

/-! ### 3. Osajda's Simple Descent Theorem for Weakly Bridged Graphs -/

section SimpleDescent

variable {V : Type*} {G : SimpleGraph V}

private lemma sd_pair_step (hwm : G.IsWeaklyModular) {v a b : V} {i : ℕ}
    (ha : a ∈ G.sphere v (i + 1)) (hb : b ∈ G.sphere v (i + 1)) (hab : G.Adj a b) :
    ∃ w ∈ G.sphere v i, G.Adj w a ∧ G.Adj w b := by
  rcases eq_or_ne i 0 with rfl | hi
  · refine ⟨v, ⟨.rfl, by simp⟩, ?_, ?_⟩
    · exact dist_eq_one_iff_adj.mp ha.2
    · exact dist_eq_one_iff_adj.mp hb.2
  · obtain ⟨w, hwa, hwb, hrvw, hdw⟩ := (hwm v).1 hab ha.1 (by have := ha.2; omega)
      (by have := ha.2; have := hb.2; omega)
    exact ⟨w, ⟨hrvw, by have := ha.2; omega⟩, hwa, hwb⟩

private lemma sd_inductive_step (hwm : G.IsWeaklyModular) (hno4 : IsEmpty (cycleGraph 4 ↪g G))
    {k : ℕ} (hk : 2 ≤ k) (ih : G.HasKSimpleDescent k) {v : V} {i : ℕ} {A : Finset V}
    (hA : (A : Set V) ⊆ G.sphere v (i + 1)) (hcl : G.IsClique (A : Set V))
    (hcard : A.card = k + 1) :
    ∃ w ∈ G.sphere v i, ∀ z ∈ A, G.Adj w z := by
  classical
  obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  let A' := A.erase a
  have hA'ne : A'.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haA]; omega)
  have hA'sub : (A' : Set V) ⊆ G.sphere v (i + 1) :=
    Set.Subset.trans (Finset.coe_subset.mpr (Finset.erase_subset a A)) hA
  have hA'cl : G.IsClique (A' : Set V) :=
    hcl.subset (Finset.coe_subset.mpr (Finset.erase_subset a A))
  obtain ⟨w', hw'S, hw'adj⟩ := ih v i A' hA'ne hA'sub hA'cl
    (by rw [Finset.card_erase_of_mem haA]; omega)
  by_cases hw'a : G.Adj w' a
  · refine ⟨w', hw'S, fun z hz ↦ ?_⟩
    rcases eq_or_ne z a with rfl | hza
    · exact hw'a
    · exact hw'adj z (Finset.mem_erase.mpr ⟨hza, hz⟩)
  · have hi_pos : 1 ≤ i := by
      by_contra hlt
      have hi0 : i = 0 := by omega
      subst hi0
      have hw'v : w' = v := (hw'S.1.dist_eq_zero_iff.mp hw'S.2).symm
      subst hw'v
      exact hw'a (dist_eq_one_iff_adj.mp (hA haA).2)
    have hA'card : 2 ≤ A'.card := by rw [Finset.card_erase_of_mem haA]; omega
    obtain ⟨b, hbA'⟩ := Finset.card_pos.mp (by omega : 0 < A'.card)
    obtain ⟨c, hcA'b⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hbA']; omega : 0 < (A'.erase b).card)
    have hcb : c ≠ b := (Finset.mem_erase.mp hcA'b).1
    have hcA' : c ∈ A' := (Finset.mem_erase.mp hcA'b).2
    have hbA : b ∈ A := Finset.mem_of_mem_erase hbA'
    have hcA : c ∈ A := Finset.mem_of_mem_erase hcA'
    have hba : b ≠ a := (Finset.mem_erase.mp hbA').1
    have hca : c ≠ a := (Finset.mem_erase.mp hcA').1
    have hab : G.Adj a b := hcl haA hbA hba.symm
    have hac : G.Adj a c := hcl haA hcA hca.symm
    have hbc : G.Adj b c := hcl hbA hcA hcb.symm
    obtain ⟨u, huS, hua, hub⟩ := sd_pair_step hwm (hA haA) (hA hbA) hab
    have hne_uw' : u ≠ w' := fun h ↦ by subst h; exact hw'a hua
    by_cases huw' : G.Adj u w'
    · refine ⟨u, huS, fun z hz ↦ ?_⟩
      rcases eq_or_ne z a with rfl | hza
      · exact hua
      · have hzA' : z ∈ A' := Finset.mem_erase.mpr ⟨hza, hz⟩
        have hne_uz : u ≠ z := fun h ↦ by
          rw [h] at huS; have := huS.2; have := (hA hz).2; omega
        rcases not_four_cycle_of_isEmpty hua (hcl haA hz hza.symm) (hw'adj z hzA').symm huw'.symm
          hne_uz (fun h ↦ by subst h; have := hw'S.2; have := (hA haA).2; omega) hno4 with h | h
        · exact h
        · exact absurd h.symm hw'a
    · have hi2 : 2 ≤ i := by
        by_contra hlt
        have hi1 : i = 1 := by omega
        subst hi1
        have hvu : G.Adj v u := dist_eq_one_iff_adj.mp huS.2
        have hvw' : G.Adj v w' := dist_eq_one_iff_adj.mp hw'S.2
        have hna_vb : ¬ G.Adj v b := fun h ↦ by
          have := (hA hbA).2; rw [dist_eq_one_iff_adj.mpr h] at this; omega
        rcases not_four_cycle_of_isEmpty hvu hub (hw'adj b hbA').symm hvw'.symm
          (fun h ↦ by have := (hA hbA).2; rw [← h] at this; simp at this)
          hne_uw' hno4 with h | h
        · exact hna_vb h
        · exact huw' h
      obtain ⟨x, hxu, hxw', hrvx, hdx⟩ := (hwm v).2 hub (hw'adj b hbA').symm hne_uw' huw'
        (hA hbA).1 (by have := huS.2; omega)
        (by have := huS.2; have := hw'S.2; omega) (by have := huS.2; have := (hA hbA).2; omega)
      have hna_xc : ¬ G.Adj x c := fun hxc ↦ by
        have htri := hrvx.dist_triangle_left c
        rw [dist_eq_one_iff_adj.mpr hxc] at htri
        have := huS.2; have := (hA hcA).2; omega
      have hna_xa : ¬ G.Adj x a := fun hxa ↦ by
        have htri := hrvx.dist_triangle_left a
        rw [dist_eq_one_iff_adj.mpr hxa] at htri
        have := huS.2; have := (hA haA).2; omega
      have hna_uc : ¬ G.Adj u c := fun huc ↦ by
        rcases not_four_cycle_of_isEmpty hxu huc (hw'adj c hcA').symm hxw'.symm
          (fun h ↦ by subst h; have := huS.2; have := (hA hcA).2; omega) hne_uw' hno4 with h | h
        · exact hna_xc h
        · exact huw' h
      have hdxa : G.dist x a = 2 := dist_eq_two_of_not_adj'
        (fun h ↦ by subst h; have := huS.2; have := (hA haA).2; omega) hna_xa
        (hxu.reachable.trans hua.reachable)
        (by
          have htri := hxu.reachable.dist_triangle_left a
          rw [dist_eq_one_iff_adj.mpr hxu, dist_eq_one_iff_adj.mpr hua] at htri; omega)
      have hdxc : G.dist x c = 2 := dist_eq_two_of_not_adj'
        (fun h ↦ by subst h; have := huS.2; have := (hA hcA).2; omega) hna_xc
        (hxw'.reachable.trans (hw'adj c hcA').reachable)
        (by
          have htri := hxw'.reachable.dist_triangle_left c
          rw [dist_eq_one_iff_adj.mpr hxw', dist_eq_one_iff_adj.mpr (hw'adj c hcA')] at htri; omega)
      obtain ⟨y, hya, hyc, hrxy, hdxy⟩ := (hwm x).1 hac
        (hxu.reachable.trans hua.reachable) (by omega) (by rw [hdxa, hdxc])
      have hxy : G.Adj x y := dist_eq_one_iff_adj.mp (by omega)
      have hryv : G.Reachable v y := hrvx.trans hxy.reachable
      have hdyv : G.dist v y = i := by
        have hle := hrvx.dist_triangle_left y
        rw [dist_eq_one_iff_adj.mpr hxy] at hle
        have hge := hryv.dist_triangle_left a
        rw [dist_eq_one_iff_adj.mpr hya] at hge
        have := huS.2; have := (hA haA).2; omega
      have hyu : G.Adj y u := by
        rcases not_four_cycle_of_isEmpty hxy.symm hxu hua hya.symm
          (fun h ↦ by subst h; exact hna_uc hyc)
          (fun h ↦ by subst h; have := huS.2; have := (hA haA).2; omega) hno4 with h | h
        · exact h
        · exact absurd h hna_xa
      have hyw' : G.Adj y w' := by
        rcases not_four_cycle_of_isEmpty hxy.symm hxw' (hw'adj c hcA') hyc.symm
          (fun h ↦ by subst h; exact hw'a hya)
          (fun h ↦ by subst h; have := huS.2; have := (hA hcA).2; omega) hno4 with h | h
        · exact h
        · exact absurd h hna_xc
      refine ⟨y, ⟨hryv, hdyv⟩, fun z hz ↦ ?_⟩
      rcases eq_or_ne z a with rfl | hza
      · exact hya
      · have hzA' : z ∈ A' := Finset.mem_erase.mpr ⟨hza, hz⟩
        have hne_yz : y ≠ z := fun h ↦ by subst h; have := (hA hz).2; omega
        rcases not_four_cycle_of_isEmpty hya (hcl haA hz hza.symm) (hw'adj z hzA').symm hyw'.symm
          hne_yz (fun h ↦ by subst h; have := hw'S.2; have := (hA haA).2; omega) hno4 with h | h
        · exact h
        · exact absurd h.symm hw'a

/-- **Osajda's simple descent theorem**: every weakly bridged graph satisfies `HasKSimpleDescent k`
for every `k : ℕ` (in particular, `3-SD`). -/
theorem IsWeaklyBridged.hasKSimpleDescent (hG : G.IsWeaklyBridged) (k : ℕ) :
    G.HasKSimpleDescent k := by
  classical
  have hwm : G.IsWeaklyModular := hG.isWeaklyModular
  have hno4 : IsEmpty (cycleGraph 4 ↪g G) := hG.no_cycleGraph_four
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro v i A hAne hA hcl hcard
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | hk3
    · have := hAne.card_pos; omega
    · have hc1 : A.card = 1 := by have := hAne.card_pos; omega
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
      have haS : a ∈ G.sphere v (i + 1) := hA (Finset.mem_coe.mpr (Finset.mem_singleton_self a))
      obtain ⟨w, hwa, hrvw, hdw⟩ := exists_adj_dist_pred' haS.1 (by have := haS.2; omega)
      refine ⟨w, ⟨hrvw, by have := haS.2; omega⟩, fun z hz ↦ ?_⟩
      rw [Finset.mem_singleton] at hz; subst hz; exact hwa
    · rcases (by have := hAne.card_pos; omega : A.card = 1 ∨ A.card = 2) with hc1 | hc2
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
        have haS : a ∈ G.sphere v (i + 1) := hA (Finset.mem_coe.mpr (Finset.mem_singleton_self a))
        obtain ⟨w, hwa, hrvw, hdw⟩ := exists_adj_dist_pred' haS.1 (by have := haS.2; omega)
        refine ⟨w, ⟨hrvw, by have := haS.2; omega⟩, fun z hz ↦ ?_⟩
        rw [Finset.mem_singleton] at hz; subst hz; exact hwa
      · obtain ⟨a, b, hab_ne, rfl⟩ := Finset.card_eq_two.mp hc2
        have haS : a ∈ G.sphere v (i + 1) := hA (by simp)
        have hbS : b ∈ G.sphere v (i + 1) := hA (by simp)
        have hab : G.Adj a b := hcl (by simp) (by simp) hab_ne
        obtain ⟨w, hwS, hwa, hwb⟩ := sd_pair_step hwm haS hbS hab
        refine ⟨w, hwS, fun z hz ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hwa
        · exact hwb
    · by_cases hlt : A.card ≤ k - 1
      · exact ih (k - 1) (by omega) v i A hAne hA hcl hlt
      · have heq : A.card = (k - 1) + 1 := by omega
        exact sd_inductive_step hwm hno4 (by omega) (ih (k - 1) (by omega)) hA hcl heq

end SimpleDescent

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The `3`-vertex path `pathGraph 3` is bridged. -/
theorem isBridged_pathGraph_three : (pathGraph 3).IsBridged := by
  refine ⟨isPseudoModular_pathGraph_three.isWeaklyModular, ⟨fun f ↦ ?_⟩, ⟨fun f ↦ ?_⟩⟩
  · have hinj := f.injective
    have hcard := Fintype.card_le_of_injective f hinj
    simp at hcard
  · have hinj := f.injective
    have hcard := Fintype.card_le_of_injective f hinj
    simp at hcard

/-- The `4`-cycle `cycleGraph 4` is neither bridged nor weakly bridged. -/
theorem not_isBridged_cycleGraph_four : ¬ (cycleGraph 4).IsBridged :=
  fun h ↦ h.2.1.false (RelEmbedding.refl _)

/-- The `4`-cycle `cycleGraph 4` is not weakly bridged. -/
theorem not_isWeaklyBridged_cycleGraph_four : ¬ (cycleGraph 4).IsWeaklyBridged :=
  fun h ↦ h.no_cycleGraph_four.false (RelEmbedding.refl _)

/-- The `5`-cycle `cycleGraph 5` is not bridged. -/
theorem not_isBridged_cycleGraph_five : ¬ (cycleGraph 5).IsBridged :=
  fun h ↦ h.2.2.false (RelEmbedding.refl _)

end Witnesses

end SimpleGraph
