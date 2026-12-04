module

public import PaperLib.Combinatorics.AbstractCubeComplex.SquareBridge
public import PaperLib.Combinatorics.AbstractCubeComplex.Thickening
public import PaperLib.Combinatorics.SimpleGraph.SquareComplex.Median

/-!
# Geodesic Convexity, Median Helly Property, and Flagness of Osajda Thickenings

This module develops geodesic convexity and the finite Helly property on median graphs, proves
that every cube of an abstract cube complex `X` is geodesically convex whenever `X.toSquareComplex`
is simply connected and satisfies `ThreeSquareCyclesSpanCube`, and deduces that
`X.osajdaThickening` is a flag complex under `X.toSquareComplex.IsSimplyConnected` (or
`X.toSquareComplex.IsCATZero`) and flagness of every vertex link `X.vertexLink v`.

## Main declarations

- **Convexity and Helly** (`PaperLib.SimpleGraph`):
  `PaperLib.SimpleGraph.IsGeodesicallyConvex`, `PaperLib.SimpleGraph.isGeodesicallyConvex_def`,
  `PaperLib.SimpleGraph.isGeodesicallyConvex_iff`,
  `PaperLib.SimpleGraph.isGeodesicallyConvex_empty`,
  `PaperLib.SimpleGraph.isGeodesicallyConvex_singleton`,
  `PaperLib.SimpleGraph.isGeodesicallyConvex_univ`,
  `PaperLib.SimpleGraph.IsGeodesicallyConvex.inter`,
  `PaperLib.SimpleGraph.IsGeodesicallyConvex.median_mem`,
  `PaperLib.SimpleGraph.IsMedianGraph.helly_three`,
  `PaperLib.SimpleGraph.IsMedianGraph.helly_convex`.
- **Cube convexity and flagness** (`PaperLib.AbstractCubeComplex`):
  `PaperLib.AbstractCubeComplex.isGeodesicallyConvex_cube`,
  `PaperLib.AbstractCubeComplex.osajdaThickening_isFlag_of_isSimplyConnected`,
  `PaperLib.AbstractCubeComplex.osajdaThickening_isFlag_of_isCATZero`.

## References

- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999.
- B. Bollobás, *Modern Graph Theory*, Springer, 1998.
- F. Haglund and D. T. Wise, *Special Cube Complexes*, Geom. Funct. Anal., 2007.
- M. Mulder and A. Schrijver, *Median graphs and Helly hypergraphs*, Discrete Math., 1979.
- D. Osajda, *Dismantlability of weakly systolic complexes and applications*,
  Trans. Amer. Math. Soc., 2014.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Finset Set AbstractSimplicialComplex

namespace PaperLib

/-! ### 1. Median Helly Property for Geodesically Convex Sets -/

namespace SimpleGraph

section GeodesicConvexityAndHelly
variable {V : Type*}

/-- A subset `C : Set V` is *geodesically convex* in a simple graph `G` if every vertex lying on
a shortest path between two mutually reachable vertices of `C` belongs to `C`. -/
@[expose] def IsGeodesicallyConvex (G : _root_.SimpleGraph V) (C : Set V) : Prop :=
  ∀ ⦃u v w : V⦄, u ∈ C → v ∈ C → G.Reachable u w → G.Reachable w v →
    G.dist u v = G.dist u w + G.dist w v → w ∈ C

lemma isGeodesicallyConvex_def (G : _root_.SimpleGraph V) (C : Set V) :
    IsGeodesicallyConvex G C =
      (∀ ⦃u v w : V⦄, u ∈ C → v ∈ C → G.Reachable u w → G.Reachable w v →
        G.dist u v = G.dist u w + G.dist w v → w ∈ C) := rfl

lemma isGeodesicallyConvex_iff {G : _root_.SimpleGraph V} {C : Set V} :
    IsGeodesicallyConvex G C ↔
      ∀ ⦃u v w : V⦄, u ∈ C → v ∈ C → G.Reachable u w → G.Reachable w v →
        G.dist u v = G.dist u w + G.dist w v → w ∈ C := Iff.rfl

lemma isGeodesicallyConvex_empty (G : _root_.SimpleGraph V) :
    IsGeodesicallyConvex G ∅ := fun _ _ _ hu ↦ False.elim hu

lemma isGeodesicallyConvex_singleton (G : _root_.SimpleGraph V) (x : V) :
    IsGeodesicallyConvex G {x} := by
  intro u v w hu hv hruw _ hdist
  have hux : u = x := hu
  have hvx : v = x := hv
  rw [hux, hvx, _root_.SimpleGraph.dist_self] at hdist
  rw [hux] at hruw
  exact (hruw.dist_eq_zero_iff.mp (by omega)).symm

lemma isGeodesicallyConvex_univ (G : _root_.SimpleGraph V) :
    IsGeodesicallyConvex G Set.univ := fun _ _ _ _ _ _ _ _ ↦ trivial

lemma IsGeodesicallyConvex.inter {G : _root_.SimpleGraph V} {C₁ C₂ : Set V}
    (h₁ : IsGeodesicallyConvex G C₁) (h₂ : IsGeodesicallyConvex G C₂) :
    IsGeodesicallyConvex G (C₁ ∩ C₂) :=
  fun _ _ _ hu hv hruw hrwv hbet ↦ ⟨h₁ hu.1 hv.1 hruw hrwv hbet, h₂ hu.2 hv.2 hruw hrwv hbet⟩

lemma IsGeodesicallyConvex.median_mem {G : _root_.SimpleGraph V}
    (hG : IsMedianGraph G) {C : Set V} (hC : IsGeodesicallyConvex G C)
    {x y : V} (hx : x ∈ C) (hy : y ∈ C) (z : V) :
    hG.median x y z ∈ C :=
  hC hx hy (hG.connected x _) (hG.connected _ y) (hG.isMedian_median x y z).1

end GeodesicConvexityAndHelly

section MedianHelly
variable {V : Type*}

/-- Base case (`k = 3`) of the Helly property for geodesically convex sets in a median graph. -/
lemma IsMedianGraph.helly_three {G : _root_.SimpleGraph V} (hG : IsMedianGraph G)
    {C₁ C₂ C₃ : Set V} (h₁ : IsGeodesicallyConvex G C₁) (h₂ : IsGeodesicallyConvex G C₂)
    (h₃ : IsGeodesicallyConvex G C₃)
    (h12 : (C₁ ∩ C₂).Nonempty) (h23 : (C₂ ∩ C₃).Nonempty) (h13 : (C₁ ∩ C₃).Nonempty) :
    (C₁ ∩ C₂ ∩ C₃).Nonempty := by
  obtain ⟨x12, hx12_1, hx12_2⟩ := h12
  obtain ⟨x23, hx23_2, hx23_3⟩ := h23
  obtain ⟨x13, hx13_1, hx13_3⟩ := h13
  let m := hG.median x12 x23 x13
  have hm := hG.isMedian_median x12 x23 x13
  refine ⟨m, ⟨h₁ hx12_1 hx13_1 (hG.connected x12 m) (hG.connected m x13) ?_,
    h₂ hx12_2 hx23_2 (hG.connected x12 m) (hG.connected m x23) hm.1⟩,
    h₃ hx23_3 hx13_3 (hG.connected x23 m) (hG.connected m x13) hm.2.1⟩
  rw [G.dist_comm (u := x12) (v := x13), G.dist_comm (u := x12) (v := m),
    G.dist_comm (u := m) (v := x13), add_comm]
  exact hm.2.2

/-- **Helly property for finite families of geodesically convex sets** in any median graph:
if `n ≥ 1` geodesically convex sets intersect pairwise, then their total intersection is
nonempty. -/
theorem IsMedianGraph.helly_convex {G : _root_.SimpleGraph V} (hG : IsMedianGraph G) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ (C : Fin n → Set V),
      (∀ i, IsGeodesicallyConvex G (C i)) →
      (∀ i j, (C i ∩ C j).Nonempty) →
      (⋂ i : Fin n, C i).Nonempty
  | 0, hn, _, _, _ => absurd hn (by omega)
  | 1, _, C, _, hpair => by
    obtain ⟨x, hx, _⟩ := hpair 0 0
    refine ⟨x, Set.mem_iInter.mpr fun i ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact hx
  | 2, _, C, _, hpair => by
    obtain ⟨x, hx0, hx1⟩ := hpair 0 1
    refine ⟨x, Set.mem_iInter.mpr fun i ↦ ?_⟩
    fin_cases i
    · exact hx0
    · exact hx1
  | n + 3, _, C, hconv, hpair => by
    let D : Fin (n + 2) → Set V := fun i ↦
      if hi : i.1 = 0 then C 0 ∩ C 1 else C i.succ
    have hD_conv : ∀ i : Fin (n + 2), IsGeodesicallyConvex G (D i) := fun i ↦ by
      by_cases hi : i.1 = 0
      · simp only [D, hi, ↓reduceDIte]; exact (hconv 0).inter (hconv 1)
      · simp only [D, hi, ↓reduceDIte]; exact hconv i.succ
    have hD_pair : ∀ i j : Fin (n + 2), (D i ∩ D j).Nonempty := fun i j ↦ by
      by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
      · simp only [D, hi, hj, ↓reduceDIte, Set.inter_self]; exact hpair 0 1
      · simp only [D, hi, hj, ↓reduceDIte]
        exact hG.helly_three (hconv 0) (hconv 1) (hconv j.succ)
          (hpair 0 1) (hpair 1 j.succ) (hpair 0 j.succ)
      · simp only [D, hi, hj, ↓reduceDIte, Set.inter_comm (C i.succ)]
        exact hG.helly_three (hconv 0) (hconv 1) (hconv i.succ)
          (hpair 0 1) (hpair 1 i.succ) (hpair 0 i.succ)
      · simp only [D, hi, hj, ↓reduceDIte]; exact hpair i.succ j.succ
    obtain ⟨x, hx⟩ := hG.helly_convex (by omega : 1 ≤ n + 2) D hD_conv hD_pair
    refine ⟨x, Set.mem_iInter.mpr fun k ↦ ?_⟩
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
    · have h0 := Set.mem_iInter.mp hx 0
      simpa [D] using h0.1
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨m, rfl⟩
      · have h0 := Set.mem_iInter.mp hx 0
        simpa [D] using h0.2
      · have hm := Set.mem_iInter.mp hx m.succ
        have hne : m.succ.1 ≠ 0 := Nat.succ_ne_zero m.1
        simpa [D, hne] using hm

example : PaperLib.SimpleGraph.IsGeodesicallyConvex (⊥ : _root_.SimpleGraph (Fin 2)) {0} :=
  isGeodesicallyConvex_singleton _ 0

end MedianHelly
end SimpleGraph

/-! ### 2. Cube Convexity and Flagness of `osajdaThickening` -/

namespace AbstractCubeComplex

section CubeConvexityAndFlag
open _root_.AbstractCubeComplex PaperLib.SimpleGraph
variable {V : Type*} {X : _root_.AbstractCubeComplex V}

private def flipCoordPred [DecidableEq V] (σ : Finset V)
    (e : σ ≃ (Fin (X.cubeDim σ) → Bool)) (i : Fin (X.cubeDim σ))
    (g : { p : V × V // X.oneSkeleton.Adj p.1 p.2 }) : Bool :=
  if h : g.1.1 ∈ σ ∧ g.1.2 ∈ σ then
    decide (e ⟨g.1.2, h.2⟩ = SquareComplex.flipBit (e ⟨g.1.1, h.1⟩) i)
  else false

private lemma flipCoordPred_of_flip [DecidableEq V] {σ : Finset V}
    {e : σ ≃ (Fin (X.cubeDim σ) → Bool)} (i j : Fin (X.cubeDim σ))
    {a b : V} (ha : a ∈ σ) (hb : b ∈ σ) (hadj : X.oneSkeleton.Adj a b)
    (heq : e ⟨b, hb⟩ = SquareComplex.flipBit (e ⟨a, ha⟩) j) :
    flipCoordPred (X := X) σ e i ⟨(a, b), hadj⟩ = decide (j = i) := by
  rw [flipCoordPred, dite_eq_left ⟨ha, hb⟩, Bool.eq_iff_iff, decide_eq_true_eq,
    decide_eq_true_eq, heq]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  by_contra hne
  have h0 := congrFun h j
  rw [SquareComplex.flipBit_self, SquareComplex.flipBit_apply_ne _ hne] at h0
  cases h : e ⟨a, ha⟩ j <;> simp [h] at h0

private lemma exists_cubePath [DecidableEq V] {σ : Finset V}
    {e : σ ≃ (Fin (X.cubeDim σ) → Bool)}
    (he : ∀ τ : Finset V, τ ⊆ σ → (τ ∈ X ↔ ∃ f : Fin (X.cubeDim σ) → Option Bool,
      (τ : Set V) = { x | ∃ hx : x ∈ σ, ∀ i, ∀ b ∈ f i, (e ⟨x, hx⟩) i = b }))
    {u v : V} (hu : u ∈ σ) (hv : v ∈ σ) :
    ∃ w : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 }, X.toSquareComplex.IsPath u w v ∧
      (∀ g ∈ w, g.1.1 ∈ σ ∧ g.1.2 ∈ σ) ∧
      w.length = (Finset.univ.filter fun i ↦ e ⟨u, hu⟩ i ≠ e ⟨v, hv⟩ i).card ∧
      (∀ i : Fin (X.cubeDim σ), w.countP (flipCoordPred (X := X) σ e i) ≤
        if e ⟨u, hu⟩ i ≠ e ⟨v, hv⟩ i then 1 else 0) := by
  have go : ∀ k : ℕ, ∀ (u : V) (hu : u ∈ σ),
      (Finset.univ.filter fun i ↦ e ⟨u, hu⟩ i ≠ e ⟨v, hv⟩ i).card = k →
      ∃ w : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 }, X.toSquareComplex.IsPath u w v ∧
        (∀ g ∈ w, g.1.1 ∈ σ ∧ g.1.2 ∈ σ) ∧ w.length = k ∧
        (∀ i : Fin (X.cubeDim σ), w.countP (flipCoordPred (X := X) σ e i) ≤
          if e ⟨u, hu⟩ i ≠ e ⟨v, hv⟩ i then 1 else 0) := by
    intro k
    induction k with
    | zero =>
      intro u hu hk
      have heq : e ⟨u, hu⟩ = e ⟨v, hv⟩ := funext fun i ↦ by
        by_contra hne
        have hmem : i ∈ Finset.univ.filter fun i ↦ e ⟨u, hu⟩ i ≠ e ⟨v, hv⟩ i :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        rw [Finset.card_eq_zero.mp hk] at hmem
        exact Finset.notMem_empty i hmem
      exact ⟨[], congrArg Subtype.val (e.injective heq),
        fun _ h ↦ absurd h (List.not_mem_nil), rfl, fun _ ↦ by simp⟩
    | succ k ih =>
      intro u hu hk
      have hne_empty : (Finset.univ.filter fun i ↦ e ⟨u, hu⟩ i ≠ e ⟨v, hv⟩ i).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨i₀, hi₀⟩ := hne_empty
      have hi₀_ne : e ⟨u, hu⟩ i₀ ≠ e ⟨v, hv⟩ i₀ := (Finset.mem_filter.mp hi₀).2
      let y' := SquareComplex.flipBit (e ⟨u, hu⟩) i₀
      let u' := (e.symm y').1
      have hu' : u' ∈ σ := (e.symm y').2
      have hadj : X.oneSkeleton.Adj u u' :=
        (adj_in_cube_iff he hu hu').mpr ⟨i₀, by simp [u', y']⟩
      have hu'i₀ : e ⟨u', hu'⟩ i₀ = e ⟨v, hv⟩ i₀ := by
        have h1 : e ⟨u', hu'⟩ i₀ = !(e ⟨u, hu⟩ i₀) := by simp [u', y']
        rw [h1]; revert hi₀_ne; cases e ⟨u, hu⟩ i₀ <;> cases e ⟨v, hv⟩ i₀ <;> decide
      have hdiff_eq :
          (Finset.univ.filter fun i ↦ e ⟨u', hu'⟩ i ≠ e ⟨v, hv⟩ i) =
            (Finset.univ.filter fun i ↦ e ⟨u, hu⟩ i ≠ e ⟨v, hv⟩ i).erase i₀ := by
        ext i
        have hu'i : e ⟨u', hu'⟩ i = y' i := by simp [u']
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hu'i, y']
        by_cases hi : i = i₀
        · subst hi; simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_not,
            SquareComplex.flipBit_self]
          revert hi₀_ne; cases e ⟨u, hu⟩ i <;> cases e ⟨v, hv⟩ i <;> decide
        · rw [SquareComplex.flipBit_apply_ne _ hi]; exact ⟨fun h ↦ ⟨hi, h⟩, And.right⟩
      have hk' : (Finset.univ.filter fun i ↦ e ⟨u', hu'⟩ i ≠ e ⟨v, hv⟩ i).card = k := by
        rw [hdiff_eq, Finset.card_erase_of_mem hi₀, hk]; rfl
      obtain ⟨w', hpw', hw'mem, hw'len, hw'cnt⟩ := ih u' hu' hk'
      let g : { p : V × V // X.oneSkeleton.Adj p.1 p.2 } := ⟨(u, u'), hadj⟩
      refine ⟨g :: w', ⟨rfl, hpw'⟩, fun a ha ↦ ?_, by simp [hw'len], fun i ↦ ?_⟩
      · rcases List.mem_cons.mp ha with rfl | ha'
        · exact ⟨hu, hu'⟩
        · exact hw'mem a ha'
      · have hgi : flipCoordPred (X := X) σ e i g = decide (i₀ = i) :=
          flipCoordPred_of_flip i i₀ hu hu' hadj (by simp [u', y'])
        rw [List.countP_cons, hgi]
        by_cases hi : i = i₀
        · subst hi
          have h0 := hw'cnt i
          rw [ite_eq_right (not_not.mpr hu'i₀)] at h0
          rw [ite_eq_left hi₀_ne]
          simp only [decide_true, ↓reduceIte]
          omega
        · have hne_sym : i₀ ≠ i := Ne.symm hi
          have h_if : (e ⟨u', hu'⟩ i ≠ e ⟨v, hv⟩ i) ↔ (e ⟨u, hu⟩ i ≠ e ⟨v, hv⟩ i) := by
            have hu'i : e ⟨u', hu'⟩ i = e ⟨u, hu⟩ i := by
              have hge : e ⟨u', hu'⟩ = y' := by simp [u']
              rw [hge]; exact SquareComplex.flipBit_apply_ne _ hi
            rw [hu'i]
          have h0 := hw'cnt i
          simp only [decide_eq_false hne_sym, Bool.false_eq_true, ↓reduceIte, add_zero]
          by_cases hdiff : e ⟨u, hu⟩ i ≠ e ⟨v, hv⟩ i
          · rw [ite_eq_left hdiff]; rwa [ite_eq_left (h_if.mpr hdiff)] at h0
          · rw [ite_eq_right hdiff]; rwa [ite_eq_right (mt h_if.mp hdiff)] at h0
  exact go _ u hu rfl

private lemma flipCoordCount_squareFlipStep [DecidableEq V] {σ : Finset V}
    {e : σ ≃ (Fin (X.cubeDim σ) → Bool)}
    (he : ∀ τ : Finset V, τ ⊆ σ → (τ ∈ X ↔ ∃ f : Fin (X.cubeDim σ) → Option Bool,
      (τ : Set V) = { x | ∃ hx : x ∈ σ, ∀ i, ∀ b ∈ f i, (e ⟨x, hx⟩) i = b }))
    {w₁ w₂ : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 }}
    (hstep : X.toSquareComplex.SquareFlipStep w₁ w₂)
    (hw₁ : ∀ g ∈ w₁, g.1.1 ∈ σ ∧ g.1.2 ∈ σ) (i : Fin (X.cubeDim σ)) :
    (∀ g ∈ w₂, g.1.1 ∈ σ ∧ g.1.2 ∈ σ) ∧
      w₁.countP (flipCoordPred (X := X) σ e i) = w₂.countP (flipCoordPred (X := X) σ e i) := by
  cases hstep with
  | @flip p s g₁ g₂ g₃ g₄ hsq =>
    have hg1 := hw₁ g₁ (by simp)
    have hg2 := hw₁ g₂ (by simp)
    have h13 : g₁.1.1 ≠ g₃.1.1 := by
      have hnd := isEmbeddedSquares_toSquareComplex X hsq
      simp only [toSquareComplex_src, List.nodup_cons, List.mem_cons, not_or] at hnd
      exact hnd.1.2.1
    obtain ⟨i₁, hi₁⟩ := (adj_in_cube_iff he hg1.1 hg1.2).mp g₁.2
    obtain ⟨i₂, hi₂⟩ := (adj_in_cube_iff he hg2.1 hg2.2).mp g₂.2
    have hg2_src : g₂.1.1 = g₁.1.2 := hsq.1.symm
    have hg2_tgt_ne : g₂.1.2 ≠ g₁.1.1 := by rw [hsq.2.1]; exact h13.symm
    have hi12 : i₁ ≠ i₂ := fun heq ↦ hg2_tgt_ne <| by
      have h12 : e ⟨g₂.1.2, hg2.2⟩ = e ⟨g₁.1.1, hg1.1⟩ := by
        rw [hi₂, show (⟨g₂.1.1, hg2.1⟩ : σ) = ⟨g₁.1.2, hg1.2⟩ from Subtype.ext hg2_src, hi₁, heq,
          SquareComplex.flipBit_flipBit]
      exact congrArg Subtype.val (e.injective h12)
    let w4 := (e.symm (SquareComplex.flipBit (e ⟨g₁.1.1, hg1.1⟩) i₂)).1
    have hw4σ : w4 ∈ σ := (e.symm _).2
    obtain ⟨τ, hτX, hτdim, hτset⟩ := subcube_square_mem he (e ⟨g₁.1.1, hg1.1⟩) hi12
    have hτeq : (τ : Set V) = {g₁.1.1, g₂.1.1, g₂.1.2, w4} := by
      rw [hτset]
      have h0 : (e.symm (e ⟨g₁.1.1, hg1.1⟩)).1 = g₁.1.1 := by simp
      have h1 : (e.symm (SquareComplex.flipBit (e ⟨g₁.1.1, hg1.1⟩) i₁)).1 = g₂.1.1 := by
        rw [← hi₁]; simp [hg2_src]
      have h2 : (e.symm (SquareComplex.flipBit
          (SquareComplex.flipBit (e ⟨g₁.1.1, hg1.1⟩) i₁) i₂)).1 = g₂.1.2 := by
        rw [← hi₁, show (⟨g₁.1.2, hg1.2⟩ : σ) = ⟨g₂.1.1, hg2.1⟩ from Subtype.ext hg2_src.symm,
          ← hi₂]; simp
      rw [h0, h1, h2]
    have h1w4 : X.oneSkeleton.Adj g₁.1.1 w4 :=
      (adj_in_cube_iff he hg1.1 hw4σ).mpr ⟨i₂, by simp [w4]⟩
    have h2w4 : X.oneSkeleton.Adj g₂.1.2 w4 :=
      (adj_in_cube_iff he hg2.2 hw4σ).mpr ⟨i₁, by
        rw [hi₂, show (⟨g₂.1.1, hg2.1⟩ : σ) = ⟨g₁.1.2, hg1.2⟩ from Subtype.ext hg2_src, hi₁,
          SquareComplex.flipBit_comm _ hi12]; simp [w4]⟩
    let f₃ : { p : V × V // X.oneSkeleton.Adj p.1 p.2 } := ⟨(g₂.1.2, w4), h2w4⟩
    let f₄ : { p : V × V // X.oneSkeleton.Adj p.1 p.2 } := ⟨(w4, g₁.1.1), h1w4.symm⟩
    have hsq' : X.toSquareComplex.isSquare g₁ g₂ f₃ f₄ :=
      ⟨hsq.1, rfl, rfl, rfl, τ, hτX, hτdim, hτeq⟩
    obtain ⟨rfl, rfl⟩ := noSharedConsecutiveEdges_toSquareComplex X hsq hsq'
    have hw₂ : ∀ g ∈ p ++ X.toSquareComplex.opp f₄ :: X.toSquareComplex.opp f₃ :: s,
        g.1.1 ∈ σ ∧ g.1.2 ∈ σ := fun g hg ↦ by
      simp only [List.mem_append, List.mem_cons] at hg
      rcases hg with hg | rfl | rfl | hg
      · exact hw₁ g (by simp [hg])
      · exact ⟨hg1.1, hw4σ⟩
      · exact ⟨hw4σ, hg2.2⟩
      · exact hw₁ g (by simp [hg])
    refine ⟨hw₂, ?_⟩
    have hg1_c : flipCoordPred (X := X) σ e i g₁ = decide (i₁ = i) :=
      flipCoordPred_of_flip i i₁ hg1.1 hg1.2 g₁.2 hi₁
    have hg2_c : flipCoordPred (X := X) σ e i g₂ = decide (i₂ = i) :=
      flipCoordPred_of_flip i i₂ hg2.1 hg2.2 g₂.2 (hi₂.trans (by
        rw [show (⟨g₂.1.1, hg2.1⟩ : σ) = ⟨g₁.1.2, hg1.2⟩ from Subtype.ext hg2_src]))
    have hf4_c : flipCoordPred (X := X) σ e i (X.toSquareComplex.opp f₄) = decide (i₂ = i) :=
      flipCoordPred_of_flip i i₂ hg1.1 hw4σ (X.toSquareComplex.opp f₄).2 (by simp [w4])
    have hf3_c : flipCoordPred (X := X) σ e i (X.toSquareComplex.opp f₃) = decide (i₁ = i) :=
      flipCoordPred_of_flip i i₁ hw4σ hg2.2 (X.toSquareComplex.opp f₃).2 (by
        rw [hi₂, show (⟨g₂.1.1, hg2.1⟩ : σ) = ⟨g₁.1.2, hg1.2⟩ from Subtype.ext hg2_src, hi₁,
          SquareComplex.flipBit_comm _ hi12]; simp [w4])
    simp only [List.countP_append, List.countP_cons, hg1_c, hg2_c, hf4_c, hf3_c]
    omega

private lemma flipCoordCount_squareSwapEquiv [DecidableEq V] {σ : Finset V}
    {e : σ ≃ (Fin (X.cubeDim σ) → Bool)}
    (he : ∀ τ : Finset V, τ ⊆ σ → (τ ∈ X ↔ ∃ f : Fin (X.cubeDim σ) → Option Bool,
      (τ : Set V) = { x | ∃ hx : x ∈ σ, ∀ i, ∀ b ∈ f i, (e ⟨x, hx⟩) i = b }))
    {w₁ w₂ : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 }}
    (hsw : X.toSquareComplex.SquareSwapEquiv w₁ w₂)
    (hw₁ : ∀ g ∈ w₁, g.1.1 ∈ σ ∧ g.1.2 ∈ σ) (i : Fin (X.cubeDim σ)) :
    (∀ g ∈ w₂, g.1.1 ∈ σ ∧ g.1.2 ∈ σ) ∧
      w₁.countP (flipCoordPred (X := X) σ e i) = w₂.countP (flipCoordPred (X := X) σ e i) := by
  induction hsw with
  | refl => exact ⟨hw₁, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨hm, hc⟩ := flipCoordCount_squareFlipStep he hstep ih.1 i
    exact ⟨hm, ih.2.trans hc⟩

/-- Internal helper producing a geodesic path inside a cube `σ` together with coordinate flip
bounds. -/
private lemma exists_cubePath_geodesic [DecidableEq V] {σ : Finset V} (hσ : σ ∈ X)
    (hSC : X.toSquareComplex.IsSimplyConnected)
    (hCube : X.toSquareComplex.ThreeSquareCyclesSpanCube)
    {e : σ ≃ (Fin (X.cubeDim σ) → Bool)}
    (he : ∀ τ : Finset V, τ ⊆ σ → (τ ∈ X ↔ ∃ f : Fin (X.cubeDim σ) → Option Bool,
      (τ : Set V) = { x | ∃ hx : x ∈ σ, ∀ i, ∀ b ∈ f i, (e ⟨x, hx⟩) i = b }))
    {u v : V} (hu : u ∈ σ) (hv : v ∈ σ) (huv : u ≠ v) :
    ∃ g : List { p : V × V // X.oneSkeleton.Adj p.1 p.2 },
      X.toSquareComplex.IsPath u g v ∧ (∀ f ∈ g, f.1.1 ∈ σ ∧ f.1.2 ∈ σ) ∧
      g.length = X.toSquareComplex.oneSkeleton.dist u v ∧
      (∀ i : Fin (X.cubeDim σ),
        g.countP (fun f ↦ if h : f.1.1 ∈ σ ∧ f.1.2 ∈ σ then
          decide (e ⟨f.1.2, h.2⟩ = SquareComplex.flipBit (e ⟨f.1.1, h.1⟩) i) else false) ≤
        if e ⟨u, hu⟩ i ≠ e ⟨v, hv⟩ i then 1 else 0) := by
  have hEmb := isEmbeddedSquares_toSquareComplex X
  have hNoSh := noSharedConsecutiveEdges_toSquareComplex X
  have hdim_pos : 0 < X.cubeDim σ := by
    by_contra h0
    have hdim0 : X.cubeDim σ = 0 := by omega
    have hc1 : σ.card = 1 := by rw [card_eq_two_pow_cubeDim hσ, hdim0]; decide
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hc1
    exact huv ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm)
  obtain ⟨g, hpg, hg_mem, _, hg_cnt⟩ := exists_cubePath he hu hv
  have hg_red : X.toSquareComplex.IsReduced g := by
    intro p s f hsw
    have hmem2 := (flipCoordCount_squareSwapEquiv he hsw hg_mem ⟨0, hdim_pos⟩).1
    have hf1 := hmem2 f (by simp)
    have hf2 := hmem2 (X.toSquareComplex.opp f) (by simp)
    obtain ⟨i, hi⟩ := (adj_in_cube_iff he hf1.1 hf1.2).mp f.2
    have hc := (flipCoordCount_squareSwapEquiv he hsw hg_mem i).2
    have h1 := flipCoordPred_of_flip (X := X) i i hf1.1 hf1.2 f.2 hi
    have h2 := flipCoordPred_of_flip (X := X) i i hf2.1 hf2.2 (X.toSquareComplex.opp f).2
      (by change e ⟨f.1.1, hf1.1⟩ = SquareComplex.flipBit (e ⟨f.1.2, hf1.2⟩) i
          rw [hi, SquareComplex.flipBit_flipBit])
    have hle := hg_cnt i
    have hc_ge : 2 ≤ (p ++ f :: X.toSquareComplex.opp f :: s).countP
        (flipCoordPred (X := X) σ e i) := by
      simp only [List.countP_append, List.countP_cons, h1, h2, decide_true, ↓reduceIte]; omega
    rw [← hc] at hc_ge
    split_ifs at hle <;> omega
  exact ⟨g, hpg, hg_mem,
    (SquareComplex.isReduced_iff_geodesic hSC hEmb hNoSh hCube hpg).mp hg_red, hg_cnt⟩

/-- Every cube `σ ∈ X` is geodesically convex in `X.oneSkeleton` whenever `X.toSquareComplex`
is simply connected and satisfies `ThreeSquareCyclesSpanCube`. -/
theorem isGeodesicallyConvex_cube {σ : Finset V} (hσ : σ ∈ X)
    (hSC : X.toSquareComplex.IsSimplyConnected)
    (hCube : X.toSquareComplex.ThreeSquareCyclesSpanCube) :
    PaperLib.SimpleGraph.IsGeodesicallyConvex X.oneSkeleton (σ : Set V) := by
  classical
  have hEmb := isEmbeddedSquares_toSquareComplex X
  have hNoSh := noSharedConsecutiveEdges_toSquareComplex X
  obtain ⟨e, he⟩ := exists_coordEquiv hσ
  intro u v w hu hv hruw hrwv hdist
  by_cases huv : u = v
  · subst huv
    have hd0 : X.oneSkeleton.dist u w = 0 := by
      simp only [_root_.SimpleGraph.dist_self] at hdist; omega
    obtain rfl : u = w := hruw.dist_eq_zero_iff.mp hd0
    exact hu
  · obtain ⟨g, hpg, hg_mem, hg_geo, _⟩ := exists_cubePath_geodesic hσ hSC hCube he hu hv huv
    have hdim_pos : 0 < X.cubeDim σ := by
      by_contra h0
      have hdim0 : X.cubeDim σ = 0 := by omega
      have hc1 : σ.card = 1 := by rw [card_eq_two_pow_cubeDim hσ, hdim0]; decide
      obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hc1
      exact huv ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm)
    have hr_uw : X.toSquareComplex.oneSkeleton.Reachable u w := by
      rw [X.toSquareComplex_oneSkeleton]; exact hruw
    have hr_wv : X.toSquareComplex.oneSkeleton.Reachable w v := by
      rw [X.toSquareComplex_oneSkeleton]; exact hrwv
    obtain ⟨p₁, hp₁, hlen₁⟩ := X.toSquareComplex.exists_isPath_length_eq_dist hr_uw
    obtain ⟨p₂, hp₂, hlen₂⟩ := X.toSquareComplex.exists_isPath_length_eq_dist hr_wv
    have hlen12 : (p₁ ++ p₂).length = X.toSquareComplex.oneSkeleton.dist u v := by
      rw [List.length_append, hlen₁, hlen₂, X.toSquareComplex_oneSkeleton]; exact hdist.symm
    have hsw := SquareComplex.squareSwapEquiv_of_homotopic_geodesics hSC hEmb hNoSh hCube
      hpg (hp₁.append hp₂) hg_geo hlen12
    have hmem12 := (flipCoordCount_squareSwapEquiv he hsw hg_mem ⟨0, hdim_pos⟩).1
    cases p₁ with
    | nil => obtain rfl : u = w := hp₁; exact hu
    | cons e₁ t₁ =>
      cases p₂ with
      | nil => obtain rfl : w = v := hp₂; exact hv
      | cons e₂ t₂ =>
        obtain ⟨rfl, _⟩ := SquareComplex.isPath_cons.mp hp₂
        exact (hmem12 e₂ (by simp)).1

/-- Under `IsSimplyConnected` on `X.toSquareComplex` and flagness of every vertex link
`X.vertexLink v`, `X.osajdaThickening` is a flag complex. -/
theorem osajdaThickening_isFlag_of_isSimplyConnected
    (hSC : X.toSquareComplex.IsSimplyConnected) (hflag : ∀ v : V, (X.vertexLink v).IsFlag) :
    X.osajdaThickening.IsFlag := by
  classical
  have hEmb := isEmbeddedSquares_toSquareComplex X
  have hNoSh := noSharedConsecutiveEdges_toSquareComplex X
  have hCube :=
    _root_.AbstractCubeComplex.threeSquareCyclesSpanCube_toSquareComplex_of_vertexLink_isFlag
      hflag
  have hMed : PaperLib.SimpleGraph.IsMedianGraph X.oneSkeleton := by
    simpa only [X.toSquareComplex_oneSkeleton] using
      SquareComplex.isMedianGraph_oneSkeleton hSC hEmb hNoSh hCube
  rw [AbstractSimplicialComplex.isFlag_iff]
  have go : ∀ n : ℕ, ∀ S : Finset V, S.card ≤ n → S.Nonempty →
      (∀ τ ⊆ S, τ.card = 2 → τ ∈ X.osajdaThickening) → S ∈ X.osajdaThickening := by
    intro n
    induction n with
    | zero =>
      intro S hc hne _
      exact absurd (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)) hne.ne_empty
    | succ n ih =>
      intro S hc hne h2
      by_cases hcard : S.card ≤ 2
      · rcases Nat.lt_or_eq_of_le hcard with hlt | h2eq
        · have hc1 : S.card = 1 := by have := Finset.card_pos.mpr hne; omega
          obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
          exact X.osajdaThickening.singleton_mem v
        · exact h2 S Finset.Subset.rfl h2eq
      · obtain ⟨a, ha⟩ := hne
        have hne_a : (S.erase a).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
        obtain ⟨b, hb⟩ := hne_a
        have hba : b ≠ a := (Finset.mem_erase.mp hb).1
        have hbS : b ∈ S := (Finset.mem_erase.mp hb).2
        have hne_ab : ((S.erase a).erase b).Nonempty :=
          Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega)
        obtain ⟨c, hc'⟩ := hne_ab
        have hcb : c ≠ b := (Finset.mem_erase.mp hc').1
        have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).1
        have hcS : c ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).2
        have ih_sub : ∀ x ∈ S, (S.erase x).Nonempty →
            ∃ σ ∈ X, S.erase x ⊆ σ := fun x hx hnex ↦ by
          have hcardx : (S.erase x).card ≤ n := by rw [Finset.card_erase_of_mem hx]; omega
          exact (mem_osajdaThickening_iff.mp (ih (S.erase x) hcardx hnex
            fun τ hτ hτc ↦ h2 τ (hτ.trans (Finset.erase_subset _ _)) hτc)).2
        obtain ⟨σ₁, hσ₁, hsub₁⟩ := ih_sub a ha
          (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega))
        obtain ⟨σ₂, hσ₂, hsub₂⟩ := ih_sub b hbS
          (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hbS]; omega))
        obtain ⟨σ₃, hσ₃, hsub₃⟩ := ih_sub c hcS
          (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hcS]; omega))
        let m := hMed.median a b c
        have hm_med := hMed.isMedian_median a b c
        have hm₁ : m ∈ σ₁ := isGeodesicallyConvex_cube hσ₁ hSC hCube
          (hsub₁ (Finset.mem_erase.mpr ⟨hba, hbS⟩))
          (hsub₁ (Finset.mem_erase.mpr ⟨hca, hcS⟩))
          (hMed.connected _ _) (hMed.connected _ _) hm_med.2.1
        have hm₂ : m ∈ σ₂ := isGeodesicallyConvex_cube hσ₂ hSC hCube
          (hsub₂ (Finset.mem_erase.mpr ⟨hcb, hcS⟩))
          (hsub₂ (Finset.mem_erase.mpr ⟨hba.symm, ha⟩))
          (hMed.connected _ _) (hMed.connected _ _) hm_med.2.2
        have hm₃ : m ∈ σ₃ := isGeodesicallyConvex_cube hσ₃ hSC hCube
          (hsub₃ (Finset.mem_erase.mpr ⟨hca.symm, ha⟩))
          (hsub₃ (Finset.mem_erase.mpr ⟨hcb.symm, hbS⟩))
          (hMed.connected _ _) (hMed.connected _ _) hm_med.1
        have hpair_cube : ∀ u ∈ S, ∀ v ∈ S,
            (u ≠ a ∧ v ≠ a) ∨ (u ≠ b ∧ v ≠ b) ∨ (u ≠ c ∧ v ≠ c) := fun u _ v _ ↦ by
          by_cases ha_uv : u ≠ a ∧ v ≠ a
          · exact Or.inl ha_uv
          · by_cases hb_uv : u ≠ b ∧ v ≠ b
            · exact Or.inr (Or.inl hb_uv)
            · refine Or.inr (Or.inr ⟨fun huc ↦ ?_, fun hvc ↦ ?_⟩)
              · rcases not_and_or.mp hb_uv with hub | hvb
                · exact hcb (huc ▸ not_not.mp hub)
                · rcases not_and_or.mp ha_uv with hua | hva
                  · exact hca (huc ▸ not_not.mp hua)
                  · exact hba ((not_not.mp hvb).symm.trans (not_not.mp hva))
              · rcases not_and_or.mp hb_uv with hub | hvb
                · rcases not_and_or.mp ha_uv with hua | hva
                  · exact hba ((not_not.mp hub).symm.trans (not_not.mp hua))
                  · exact hca (hvc ▸ not_not.mp hva)
                · exact hcb (hvc ▸ not_not.mp hvb)
        have hmu_cube : ∀ u ∈ S, ∃ σ ∈ X, m ∈ σ ∧ u ∈ σ := fun u hu ↦ by
          rcases hpair_cube u hu u hu with ⟨hua, _⟩ | ⟨hub, _⟩ | ⟨huc, _⟩
          · exact ⟨σ₁, hσ₁, hm₁, hsub₁ (Finset.mem_erase.mpr ⟨hua, hu⟩)⟩
          · exact ⟨σ₂, hσ₂, hm₂, hsub₂ (Finset.mem_erase.mpr ⟨hub, hu⟩)⟩
          · exact ⟨σ₃, hσ₃, hm₃, hsub₃ (Finset.mem_erase.mpr ⟨huc, hu⟩)⟩
        let τ (u : V) (hu : u ∈ S) : Finset V :=
          (X.minCube (Finset.insert_nonempty m {u})
            (let ⟨σ, hσ, hmσ, huσ⟩ := hmu_cube u hu
             ⟨σ, hσ, Finset.insert_subset_iff.mpr ⟨hmσ, Finset.singleton_subset_iff.mpr huσ⟩⟩)).1
        have hτX : ∀ u (hu : u ∈ S), τ u hu ∈ X := fun u hu ↦ (X.minCube _ _).2
        have hmτ : ∀ u (hu : u ∈ S), m ∈ τ u hu := fun u hu ↦
          subset_minCube _ _ (Finset.mem_insert_self m {u})
        have huτ : ∀ u (hu : u ∈ S), u ∈ τ u hu := fun u hu ↦
          subset_minCube _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
        let N : Finset { w : V // X.oneSkeleton.Adj m w } :=
          S.attach.biUnion fun u ↦ (τ u.1 u.2).subtype (X.oneSkeleton.Adj m)
        rcases N.eq_empty_or_nonempty with hN_emp | hN_ne
        · refine mem_osajdaThickening_iff.mpr ⟨⟨a, ha⟩, {m}, X.singleton_mem m, fun u hu ↦ ?_⟩
          have hno_adj : ∀ w ∈ τ u hu, ¬ X.oneSkeleton.Adj m w := fun w hw hadj ↦ by
            have hmem : (⟨w, hadj⟩ : { w : V // X.oneSkeleton.Adj m w }) ∈ N :=
              Finset.mem_biUnion.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, by simpa using hw⟩
            rw [hN_emp] at hmem; exact (Finset.notMem_empty _) hmem
          exact (cube_subset_of_adj_mem (hτX u hu) (X.singleton_mem m) (hmτ u hu)
            (Finset.mem_singleton_self m) fun w hw hadj ↦ False.elim (hno_adj w hw hadj))
            (huτ u hu)
        · have hN_cl : (X.vertexLink m).oneSkeleton.IsClique (N : Set _) := by
            intro w₁ hw₁ w₂ hw₂ hne
            obtain ⟨⟨u₁, hu₁⟩, _, hw₁τ⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hw₁)
            obtain ⟨⟨u₂, hu₂⟩, _, hw₂τ⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hw₂)
            simp only [Finset.mem_subtype] at hw₁τ hw₂τ
            have exists_common : ∃ σ ∈ X, m ∈ σ ∧ u₁ ∈ σ ∧ u₂ ∈ σ := by
              rcases hpair_cube u₁ hu₁ u₂ hu₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨σ₁, hσ₁, hm₁, hsub₁ (Finset.mem_erase.mpr ⟨h1, hu₁⟩),
                  hsub₁ (Finset.mem_erase.mpr ⟨h2, hu₂⟩)⟩
              · exact ⟨σ₂, hσ₂, hm₂, hsub₂ (Finset.mem_erase.mpr ⟨h1, hu₁⟩),
                  hsub₂ (Finset.mem_erase.mpr ⟨h2, hu₂⟩)⟩
              · exact ⟨σ₃, hσ₃, hm₃, hsub₃ (Finset.mem_erase.mpr ⟨h1, hu₁⟩),
                  hsub₃ (Finset.mem_erase.mpr ⟨h2, hu₂⟩)⟩
            obtain ⟨σ₀, hσ₀, hm₀, hu₁₀, hu₂₀⟩ := exists_common
            have hτ₁sub : τ u₁ hu₁ ⊆ σ₀ := (minCube_subset_iff _ _ hσ₀).mpr
              (Finset.insert_subset_iff.mpr ⟨hm₀, Finset.singleton_subset_iff.mpr hu₁₀⟩)
            have hτ₂sub : τ u₂ hu₂ ⊆ σ₀ := (minCube_subset_iff _ _ hσ₀).mpr
              (Finset.insert_subset_iff.mpr ⟨hm₀, Finset.singleton_subset_iff.mpr hu₂₀⟩)
            refine AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hne,
              mem_vertexLink_iff.mpr ⟨Finset.insert_nonempty _ _, σ₀, hσ₀, ?_⟩⟩
            simp only [Finset.insert_subset_iff, Finset.image_subset_iff, Finset.mem_insert,
              Finset.mem_singleton, forall_eq_or_imp, forall_eq]
            exact ⟨hm₀, hτ₁sub hw₁τ, hτ₂sub hw₂τ⟩
          have hN_mem : N ∈ X.vertexLink m := by
            have hfc := AbstractSimplicialComplex.flagClosure_eq_self_iff.mpr (hflag m)
            rw [← hfc]
            exact AbstractSimplicialComplex.mem_flagClosure_iff.mpr ⟨hN_ne, hN_cl⟩
          obtain ⟨_, ρ, hρ, hsubρ⟩ := mem_vertexLink_iff.mp hN_mem
          rw [Finset.insert_subset_iff, Finset.image_subset_iff] at hsubρ
          refine mem_osajdaThickening_iff.mpr ⟨⟨a, ha⟩, ρ, hρ, fun u hu ↦ ?_⟩
          exact (cube_subset_of_adj_mem (hτX u hu) hρ (hmτ u hu) hsubρ.1 fun w hw hadj ↦
            hsubρ.2 ⟨w, hadj⟩ (Finset.mem_biUnion.mpr
              ⟨⟨u, hu⟩, Finset.mem_attach _ _, by simpa using hw⟩)) (huτ u hu)
  exact fun S hSne h2 ↦ go S.card S le_rfl hSne h2

/-- Under `IsCATZero` on `X.toSquareComplex` and flagness of every vertex link `X.vertexLink v`,
`X.osajdaThickening` is a flag complex. -/
theorem osajdaThickening_isFlag_of_isCATZero
    (hcat : X.toSquareComplex.IsCATZero) (hflag : ∀ v : V, (X.vertexLink v).IsFlag) :
    X.osajdaThickening.IsFlag :=
  osajdaThickening_isFlag_of_isSimplyConnected hcat.simplyConnected hflag

/-- Non-vacuity witness: the `1`-cube complex on `Bool` (`{false}`, `{true}`, `{false, true}`)
has a simply connected square complex and flag vertex links, so its Osajda thickening is flag. -/
example : ∃ X : _root_.AbstractCubeComplex Bool,
    Nontrivial Bool ∧ X.toSquareComplex.IsSimplyConnected ∧
      (∀ v : Bool, (X.vertexLink v).IsFlag) ∧ X.osajdaThickening.IsFlag := by
  let X : _root_.AbstractCubeComplex Bool :=
    { cubes := { σ : Finset Bool | σ.Nonempty }
      nonempty_of_mem := fun _ h ↦ h
      singleton_mem := fun v ↦ Finset.singleton_nonempty v
      inter_mem := fun {_ _ _} _ _ hne ↦ hne
      hypercube_faces := by
        intro σ hσ
        by_cases hcard : σ.card = 1
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
          let e0 : ({a} : Finset Bool) ≃ (Fin 0 → Bool) :=
            { toFun := fun _ ↦ Fin.elim0
              invFun := fun _ ↦ ⟨a, Finset.mem_singleton_self a⟩
              left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hx).symm
              right_inv := fun _ ↦ funext fun i ↦ i.elim0 }
          refine ⟨0, e0, fun τ hτ ↦ ⟨fun hτne ↦ ⟨Fin.elim0, ?_⟩, fun ⟨_, hf⟩ ↦ ?_⟩⟩
          · obtain ⟨x, hx⟩ := hτne
            have hτeq : τ = {a} := Finset.eq_singleton_iff_unique_mem.mpr
              ⟨(Finset.mem_singleton.mp (hτ hx)) ▸ hx, fun y hy ↦ Finset.mem_singleton.mp (hτ hy)⟩
            subst hτeq; ext y; simp
          · have ha : a ∈ (τ : Set Bool) := by
              rw [hf]; exact ⟨Finset.mem_singleton_self a, fun i _ _ ↦ i.elim0⟩
            exact ⟨a, ha⟩
        · have hcard2 : σ.card = 2 := by
            have hle : σ.card ≤ 2 := le_trans (Finset.card_le_univ σ) (by decide)
            have hpos : 0 < σ.card := Finset.card_pos.mpr hσ
            omega
          have hσeq : σ = Finset.univ := Finset.eq_univ_of_card σ (by simpa using hcard2)
          subst hσeq
          let e : (Finset.univ : Finset Bool) ≃ (Fin 1 → Bool) :=
            { toFun := fun x _ ↦ x.1
              invFun := fun g ↦ ⟨g 0, Finset.mem_univ _⟩
              left_inv := fun _ ↦ Subtype.ext rfl
              right_inv := fun _ ↦ funext fun i ↦ by obtain rfl := Fin.eq_zero i; rfl }
          refine ⟨1, e, fun τ _ ↦ ?_⟩
          constructor
          · intro hτne
            by_cases hc1 : τ.card = 1
            · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
              refine ⟨fun _ ↦ some a, ?_⟩
              ext x
              simp only [Finset.coe_singleton, Set.mem_singleton_iff, Set.mem_ofPred_eq,
                Finset.mem_univ, exists_true_left, Option.mem_def, Option.some.injEq]
              exact ⟨fun h ↦ fun i b hb ↦ by rw [← hb, h]; rfl,
                fun h ↦ h 0 a rfl⟩
            · have hc2 : τ.card = 2 := by
                have hle : τ.card ≤ 2 := le_trans (Finset.card_le_univ τ) (by decide)
                have hpos : 0 < τ.card := Finset.card_pos.mpr hτne
                omega
              have hτeq : τ = Finset.univ := Finset.eq_univ_of_card τ (by simpa using hc2)
              subst hτeq
              refine ⟨fun _ ↦ none, ?_⟩
              ext x; simp
          · rintro ⟨f, hf⟩
            rcases hf0 : f 0 with _ | b
            · refine ⟨false, ?_⟩
              change false ∈ (τ : Set Bool)
              rw [hf]
              exact ⟨Finset.mem_univ _, fun i _ hb ↦ by
                obtain rfl := Fin.eq_zero i; simp [hf0] at hb⟩
            · refine ⟨b, ?_⟩
              change b ∈ (τ : Set Bool)
              rw [hf]
              exact ⟨Finset.mem_univ _, fun i c hc ↦ by
                obtain rfl := Fin.eq_zero i
                rw [hf0, Option.mem_def, Option.some.injEq] at hc
                rw [← hc]; rfl⟩ }
  have hconn : X.toSquareComplex.oneSkeleton.Connected := by
    rw [X.toSquareComplex_oneSkeleton]
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; exact _root_.SimpleGraph.Reachable.refl u
    · exact (_root_.AbstractCubeComplex.oneSkeleton_adj.mpr
        ⟨huv, Finset.insert_nonempty u {v}⟩).reachable
  have hloop : ∀ (n : ℕ) (u : Bool) (w : List _), w.length = n →
      X.toSquareComplex.IsPath u w u → X.toSquareComplex.Homotopic u u w [] := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u w hlen hw
      cases w with
      | nil => exact SquareComplex.Homotopic.refl []
      | cons e₁ t =>
        cases t with
        | nil =>
          obtain ⟨rfl, ht⟩ := SquareComplex.isPath_cons.mp hw
          exact absurd ht (X.toSquareComplex.src_ne_tgt e₁).symm
        | cons e₂ rest =>
          obtain ⟨h1s, hw1⟩ := SquareComplex.isPath_cons.mp hw
          obtain ⟨h2s, hw2⟩ := SquareComplex.isPath_cons.mp hw1
          have htgt1 : X.toSquareComplex.tgt e₁ ≠ u :=
            h1s ▸ (X.toSquareComplex.src_ne_tgt e₁).symm
          have htgt2 : X.toSquareComplex.tgt e₂ ≠ X.toSquareComplex.tgt e₁ :=
            h2s ▸ (X.toSquareComplex.src_ne_tgt e₂).symm
          have htgt2_eq : X.toSquareComplex.tgt e₂ = u := by
            cases u <;> cases h1 : X.toSquareComplex.tgt e₁ <;>
              cases h2 : X.toSquareComplex.tgt e₂ <;> simp_all
          have he2 : e₂ = X.toSquareComplex.opp e₁ :=
            X.toSquareComplex.eq_opp_of_src_tgt h2s (htgt2_eq.trans h1s.symm)
          subst he2
          have hw2' : X.toSquareComplex.IsPath u rest u := by
            simpa only [X.toSquareComplex.tgt_opp, h1s] using hw2
          have hstep : X.toSquareComplex.Homotopic u u
              (e₁ :: X.toSquareComplex.opp e₁ :: rest) rest :=
            Relation.ReflTransGen.single (SquareComplex.HomotopyStep.backtrack
              (SquareComplex.BacktrackStep.delete (p := []) rfl hw2' h1s))
          have hrest : X.toSquareComplex.Homotopic u u rest [] :=
            ih rest.length (by simp [← hlen]) u rest rfl hw2'
          exact hstep.trans hrest
  have hSC : X.toSquareComplex.IsSimplyConnected :=
    ⟨hconn, fun u w hw ↦ hloop w.length u w rfl hw⟩
  have hflag : ∀ v : Bool, (X.vertexLink v).IsFlag := fun v ↦ by
    rw [AbstractSimplicialComplex.isFlag_iff]
    intro S ⟨w₀, hw₀⟩ _
    have hsub : ∀ w ∈ S, w = w₀ := fun w hw ↦ by
      have hw_ne : w.1 ≠ v := w.2.ne.symm
      have hw0_ne : w₀.1 ≠ v := w₀.2.ne.symm
      exact Subtype.ext (by cases v <;> cases h1 : w.1 <;> cases h2 : w₀.1 <;> simp_all)
    have hSeq : S = {w₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hw₀, hsub⟩
    subst hSeq
    exact (X.vertexLink v).singleton_mem w₀
  exact ⟨X, inferInstance, hSC, hflag, osajdaThickening_isFlag_of_isSimplyConnected hSC hflag⟩

end CubeConvexityAndFlag
end AbstractCubeComplex

end PaperLib
