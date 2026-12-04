module

public import PaperLib.Combinatorics.PlanarExtremal.FaceBoundarySides
public import PaperLib.Combinatorics.PlanarExtremal.HalfEdgePartition
public import PaperLib.Combinatorics.PlanarExtremal.KPlaneDrawing

import PaperLib.Combinatorics.PlanarExtremal.HalfEdgeCrosscut
import PaperLib.Combinatorics.PlanarExtremal.PachTothCombinatorial
import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
import PaperLib.Topology.Path.Arc
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Pach--Tóth Face Half-Edge Bound for $k$-Plane Drawings (`k ≤ 4`)

This module proves the Pach--Tóth (1997, *Combinatorica* **17**, no. 3, 427--439, Lemma 2.2) face
half-edge bound `SimpleGraph.pach_toth_face_halfEdge_le` for `k ≤ 4` on bounded faces of connected
maximum planar drawing subgraphs under standard Lean axioms, together with aggregated face-sum and
global edge-density consequences.

It also proves:
- the `k = 0` base case (`halfEdgeSetInFace_eq_empty_of_isKPlaneDrawing_zero`,
  `ncard_halfEdgeSetInFace_eq_zero_of_isKPlaneDrawing_zero`);
- an explicit $K_4 / C_4$ (`k = 1`) maximality-sharpness counterexample showing that dropping
  `IsMaxPlanarDrawingSubgraph` invalidates the face half-edge bound
  (`not_forall_halfEdgeSetInFace_le_without_maximal`).

## Main declarations

- `SimpleGraph.halfEdgeSetInFace_eq_empty_of_isKPlaneDrawing_zero`,
  `SimpleGraph.ncard_halfEdgeSetInFace_eq_zero_of_isKPlaneDrawing_zero`,
  `SimpleGraph.not_forall_halfEdgeSetInFace_le_without_maximal`.
- `SimpleGraph.pach_toth_face_halfEdge_le`,
  `SimpleGraph.sum_ncard_halfEdgeSetInFace_le_of_bounded`,
  `SimpleGraph.two_mul_edge_diff_add_le_of_outer_face_empty`.
-/

public section

namespace SimpleGraph

open Complex Function Set Topology
open scoped unitInterval

section BaseAndSharpness

variable {V : Type*}

/-- **Base Case (`k = 0`)**: in any $0$-plane drawing of a finite simple graph `G` with maximum
planar drawing subgraph `H`, every face of `H` contains no half-edges of `G \ H`. -/
theorem halfEdgeSetInFace_eq_empty_of_isKPlaneDrawing_zero [Finite V] {G H : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsKPlaneDrawing ν γ 0) (hMax : G.IsMaxPlanarDrawingSubgraph H ν γ)
    (f : ConnectedComponents ↥(planarDrawingSet H ν (fun _ _ h ↦ γ (hMax.le h)))ᶜ) :
    halfEdgeSetInFace G H hMax.le γ f = ∅ := by
  have hHG_eq : H = G := hMax.eq_of_isPlanarDrawing (isKPlaneDrawing_zero_iff_isPlanarDrawing.mp hD)
  ext p
  simp only [mem_halfEdgeSetInFace_iff, mem_empty_iff_false, iff_false]
  rintro ⟨huv, huv_notH, _⟩
  exact huv_notH (hHG_eq ▸ huv)

/-- Cardinality form of the `k = 0` base case under standard Lean axioms. -/
theorem ncard_halfEdgeSetInFace_eq_zero_of_isKPlaneDrawing_zero [Finite V] {G H : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsKPlaneDrawing ν γ 0) (hMax : G.IsMaxPlanarDrawingSubgraph H ν γ)
    (f : ConnectedComponents ↥(planarDrawingSet H ν (fun _ _ h ↦ γ (hMax.le h)))ᶜ) :
    (halfEdgeSetInFace G H hMax.le γ f).ncard = 0 := by
  rw [halfEdgeSetInFace_eq_empty_of_isKPlaneDrawing_zero hD hMax f, Set.ncard_empty]

private def squareVert : Fin 4 → ℂ
  | 0 => 1
  | 1 => Complex.I
  | 2 => -1
  | 3 => -Complex.I

private lemma squareVert_norm (i : Fin 4) : ‖squareVert i‖ = 1 := by
  fin_cases i <;> simp [squareVert]

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma squareVert_re :
    (squareVert 0).re = 1 ∧ (squareVert 1).re = 0 ∧
      (squareVert 2).re = -1 ∧ (squareVert 3).re = 0 := by
  simp [squareVert]

private lemma squareVert_im :
    (squareVert 0).im = 0 ∧ (squareVert 1).im = 1 ∧
      (squareVert 2).im = 0 ∧ (squareVert 3).im = -1 := by
  simp [squareVert]

private lemma affine_re (t : ℝ) (a b : ℂ) :
    ((1 - t) • a + t • b).re = (1 - t) * a.re + t * b.re := by
  simp [Complex.real_smul]

private lemma affine_im (t : ℝ) (a b : ℂ) :
    ((1 - t) • a + t • b).im = (1 - t) * a.im + t * b.im := by
  simp [Complex.real_smul]

private lemma squareVert_injective : Injective squareVert := by
  intro i j hEq
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | (exfalso
       have hr := congrArg Complex.re hEq
       have hi := congrArg Complex.im hEq
       simp only [squareVert_re] at hr
       simp only [squareVert_im] at hi
       linarith)

private lemma mem_segment_Ioo_iff (a b z : ℂ) :
    z ∈ _root_.Path.segment a b '' Ioo (0 : I) 1 ↔
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 - t) • a + t • b = z := by
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨(t : ℝ), ht0, ht1, ?_⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨⟨t, ht0.le, ht1.le⟩, ⟨ht0, ht1⟩, ?_⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]

private lemma l1_norm_eq_one_of_cycle4_adj {u v : Fin 4} (h : (cycleGraph 4).Adj u v)
    {z : ℂ} (hz : z ∈ range (_root_.Path.segment (squareVert u) (squareVert v))) :
    |z.re| + |z.im| = 1 := by
  obtain ⟨t, rfl⟩ := hz
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, affine_re, affine_im]
  rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases v with rfl | rfl | rfl | rfl
  all_goals first
    | (exfalso; revert h; decide)
    | (simp only [squareVert_re, squareVert_im]
       rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
       linarith)
    | (simp only [squareVert_re, squareVert_im]
       rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
       linarith)
    | (simp only [squareVert_re, squareVert_im]
       rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
       linarith)
    | (simp only [squareVert_re, squareVert_im]
       rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
       linarith)

private lemma l1_norm_lt_one_of_diag_Ioo {u v : Fin 4} (hG : (⊤ : SimpleGraph (Fin 4)).Adj u v)
    (hnotC : ¬ (cycleGraph 4).Adj u v) {z : ℂ}
    (hz : z ∈ _root_.Path.segment (squareVert u) (squareVert v) '' Ioo (0 : I) 1) :
    |z.re| + |z.im| < 1 := by
  obtain ⟨t, ht0, ht1, rfl⟩ := (mem_segment_Ioo_iff _ _ _).mp hz
  rw [affine_re, affine_im]
  rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases v with rfl | rfl | rfl | rfl
  all_goals first
    | (exfalso; exact hG.ne rfl)
    | (exfalso; exact hnotC (by decide))
    | (simp only [squareVert_re, squareVert_im]
       rw [show (1 - t) * 0 + t * 0 = 0 by ring, abs_zero, add_zero, abs_lt]
       constructor <;> linarith)
    | (simp only [squareVert_re, squareVert_im]
       rw [show (1 - t) * 0 + t * 0 = 0 by ring, abs_zero, zero_add, abs_lt]
       constructor <;> linarith)

private lemma diag_inter_eq_singleton :
    (_root_.Path.segment (squareVert 0) (squareVert 2) '' Ioo (0 : I) 1) ∩
      (_root_.Path.segment (squareVert 1) (squareVert 3) '' Ioo (0 : I) 1) = {0} := by
  ext z
  simp only [mem_inter_iff, mem_segment_Ioo_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, hs0, hs1, rfl⟩, ⟨t, ht0, ht1, hEq⟩⟩
    have hre := congrArg Complex.re hEq
    have him := congrArg Complex.im hEq
    rw [affine_re, affine_re, squareVert_re.1, squareVert_re.2.1, squareVert_re.2.2.1,
      squareVert_re.2.2.2] at hre
    rw [affine_im, affine_im, squareVert_im.1, squareVert_im.2.1, squareVert_im.2.2.1,
      squareVert_im.2.2.2] at him
    apply Complex.ext
    · rw [affine_re, squareVert_re.1, squareVert_re.2.2.1, Complex.zero_re]; linarith
    · rw [affine_im, squareVert_im.1, squareVert_im.2.2.1, Complex.zero_im]; linarith
  · rintro rfl
    refine ⟨⟨1 / 2, by norm_num, by norm_num, ?_⟩, ⟨1 / 2, by norm_num, by norm_num, ?_⟩⟩
    · apply Complex.ext
      · rw [affine_re, squareVert_re.1, squareVert_re.2.2.1, Complex.zero_re]; norm_num
      · rw [affine_im, squareVert_im.1, squareVert_im.2.2.1, Complex.zero_im]; norm_num
    · apply Complex.ext
      · rw [affine_re, squareVert_re.2.1, squareVert_re.2.2.2, Complex.zero_re]; norm_num
      · rw [affine_im, squareVert_im.2.1, squareVert_im.2.2.2, Complex.zero_im]; norm_num

private lemma fin4_disjoint_pair_cases :
    ∀ a b c d : Fin 4, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      (s(a, b) = s(0, 2) ∧ s(c, d) = s(1, 3)) ∨
      (s(a, b) = s(1, 3) ∧ s(c, d) = s(0, 2)) ∨
      (s(a, b) = s(0, 1) ∧ s(c, d) = s(2, 3)) ∨
      (s(a, b) = s(2, 3) ∧ s(c, d) = s(0, 1)) ∨
      (s(a, b) = s(0, 3) ∧ s(c, d) = s(1, 2)) ∨
      (s(a, b) = s(1, 2) ∧ s(c, d) = s(0, 3)) := by
  decide

private lemma seg_re_add_im_eq_of_mk_eq {a b a' b' : Fin 4} {s : ℝ}
    (hmk : s(a, b) = s(a', b')) (z : ℂ) (hz : z = (1 - s) • squareVert a + s • squareVert b) :
    ∃ t : ℝ, (1 - t) • squareVert a' + t • squareVert b' = z := by
  rcases Sym2.eq_iff.mp hmk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨s, hz.symm⟩
  · exact ⟨1 - s, by rw [hz]; module⟩

private lemma square_disj_or_diag {G : SimpleGraph (Fin 4)}
    {γ : ∀ ⦃u v : Fin 4⦄, G.Adj u v → _root_.Path (squareVert u) (squareVert v)}
    (hseg : ∀ ⦃u v : Fin 4⦄ (h : G.Adj u v),
      γ h = _root_.Path.segment (squareVert u) (squareVert v))
    (hgood : G.IsGoodDrawing squareVert γ)
    ⦃a b c d : Fin 4⦄ (hab : G.Adj a b) (hcd : G.Adj c d) (hne : s(a, b) ≠ s(c, d)) :
    (s(a, b) = s((0 : Fin 4), 2) ∧ s(c, d) = s((1 : Fin 4), 3)) ∨
    (s(a, b) = s((1 : Fin 4), 3) ∧ s(c, d) = s((0 : Fin 4), 2)) ∨
    Disjoint (γ hab '' Ioo (0 : I) 1) (γ hcd '' Ioo (0 : I) 1) := by
  by_cases hinc : ∃ w : Fin 4, w ∈ s(a, b) ∧ w ∈ s(c, d)
  · exact Or.inr (Or.inr (hgood.disjoint_image_Ioo_of_incident hab hcd hne hinc))
  · push Not at hinc
    have hac : a ≠ c := fun h ↦ hinc a (Sym2.mem_mk_left a b) (h ▸ Sym2.mem_mk_left c d)
    have had : a ≠ d := fun h ↦ hinc a (Sym2.mem_mk_left a b) (h ▸ Sym2.mem_mk_right c d)
    have hbc : b ≠ c := fun h ↦ hinc b (Sym2.mem_mk_right a b) (h ▸ Sym2.mem_mk_left c d)
    have hbd : b ≠ d := fun h ↦ hinc b (Sym2.mem_mk_right a b) (h ▸ Sym2.mem_mk_right c d)
    have hdisj_opp : ∀ {a₁ b₁ a₂ b₂ : Fin 4} {r₁ r₂ : ℝ}, r₁ ≠ r₂ →
        (s(a, b) = s(a₁, b₁) ∧ s(c, d) = s(a₂, b₂)) →
        ((∀ z, (∃ t : ℝ, (1 - t) • squareVert a₁ + t • squareVert b₁ = z) → z.re + z.im = r₁) ∧
         (∀ z, (∃ t : ℝ, (1 - t) • squareVert a₂ + t • squareVert b₂ = z) →
           z.re + z.im = r₂)) ∨
        ((∀ z, (∃ t : ℝ, (1 - t) • squareVert a₁ + t • squareVert b₁ = z) → z.re - z.im = r₁) ∧
         (∀ z, (∃ t : ℝ, (1 - t) • squareVert a₂ + t • squareVert b₂ = z) →
           z.re - z.im = r₂)) →
        Disjoint (γ hab '' Ioo (0 : I) 1) (γ hcd '' Ioo (0 : I) 1) := by
      intro a₁ b₁ a₂ b₂ r₁ r₂ hne_r ⟨h₁, h₂⟩ hsum
      rw [hseg hab, hseg hcd, Set.disjoint_left]
      intro z hz1 hz2
      obtain ⟨s, _, _, hz1'⟩ := (mem_segment_Ioo_iff _ _ _).mp hz1
      obtain ⟨t, _, _, hz2'⟩ := (mem_segment_Ioo_iff _ _ _).mp hz2
      have ex1 := seg_re_add_im_eq_of_mk_eq h₁ z hz1'.symm
      have ex2 := seg_re_add_im_eq_of_mk_eq h₂ z hz2'.symm
      rcases hsum with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · exact hne_r ((f1 z ex1).symm.trans (f2 z ex2))
      · exact hne_r ((f1 z ex1).symm.trans (f2 z ex2))
    rcases fin4_disjoint_pair_cases a b c d hab.ne hcd.ne hac had hbc hbd with
      h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr (hdisj_opp (r₁ := 1) (r₂ := -1) (by norm_num) h (Or.inl ⟨?_, ?_⟩))) <;>
        rintro z ⟨t, rfl⟩
      · rw [affine_re, affine_im, squareVert_re.1, squareVert_re.2.1,
          squareVert_im.1, squareVert_im.2.1]; ring
      · rw [affine_re, affine_im, squareVert_re.2.2.1, squareVert_re.2.2.2,
          squareVert_im.2.2.1, squareVert_im.2.2.2]; ring
    · refine Or.inr (Or.inr (hdisj_opp (r₁ := -1) (r₂ := 1) (by norm_num) h (Or.inl ⟨?_, ?_⟩))) <;>
        rintro z ⟨t, rfl⟩
      · rw [affine_re, affine_im, squareVert_re.2.2.1, squareVert_re.2.2.2,
          squareVert_im.2.2.1, squareVert_im.2.2.2]; ring
      · rw [affine_re, affine_im, squareVert_re.1, squareVert_re.2.1,
          squareVert_im.1, squareVert_im.2.1]; ring
    · refine Or.inr (Or.inr (hdisj_opp (r₁ := 1) (r₂ := -1) (by norm_num) h (Or.inr ⟨?_, ?_⟩))) <;>
        rintro z ⟨t, rfl⟩
      · rw [affine_re, affine_im, squareVert_re.1, squareVert_re.2.2.2,
          squareVert_im.1, squareVert_im.2.2.2]; ring
      · rw [affine_re, affine_im, squareVert_re.2.1, squareVert_re.2.2.1,
          squareVert_im.2.1, squareVert_im.2.2.1]; ring
    · refine Or.inr (Or.inr (hdisj_opp (r₁ := -1) (r₂ := 1) (by norm_num) h (Or.inr ⟨?_, ?_⟩))) <;>
        rintro z ⟨t, rfl⟩
      · rw [affine_re, affine_im, squareVert_re.2.1, squareVert_re.2.2.1,
          squareVert_im.2.1, squareVert_im.2.2.1]; ring
      · rw [affine_re, affine_im, squareVert_re.1, squareVert_re.2.2.2,
          squareVert_im.1, squareVert_im.2.2.2]; ring

private lemma cycle4_not_isBridge :
    ∀ e ∈ (cycleGraph 4).edgeSet, ¬ (cycleGraph 4).IsBridge e := by
  intro e he
  induction e using Sym2.ind with | _ a b =>
  rw [isBridge_iff, not_not]
  have hadj : (cycleGraph 4).Adj a b := he
  have hwalk : ∀ u v : Fin 4, (cycleGraph 4).Adj u v →
      ∃ w : ((cycleGraph 4).deleteEdges {s(u, v)}).Walk u v, True := fun u v huv ↦ by
    rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases v with rfl | rfl | rfl | rfl
    all_goals first
      | (exfalso; revert huv; decide)
      | exact ⟨Walk.cons (v := 3) (by decide) (Walk.cons (v := 2) (by decide)
          (Walk.cons (by decide) Walk.nil)), trivial⟩
      | exact ⟨Walk.cons (v := 1) (by decide) (Walk.cons (v := 2) (by decide)
          (Walk.cons (by decide) Walk.nil)), trivial⟩
      | exact ⟨Walk.cons (v := 2) (by decide) (Walk.cons (v := 3) (by decide)
          (Walk.cons (by decide) Walk.nil)), trivial⟩
      | exact ⟨Walk.cons (v := 0) (by decide) (Walk.cons (v := 3) (by decide)
          (Walk.cons (by decide) Walk.nil)), trivial⟩
      | exact ⟨Walk.cons (v := 3) (by decide) (Walk.cons (v := 0) (by decide)
          (Walk.cons (by decide) Walk.nil)), trivial⟩
      | exact ⟨Walk.cons (v := 1) (by decide) (Walk.cons (v := 0) (by decide)
          (Walk.cons (by decide) Walk.nil)), trivial⟩
      | exact ⟨Walk.cons (v := 0) (by decide) (Walk.cons (v := 1) (by decide)
          (Walk.cons (by decide) Walk.nil)), trivial⟩
      | exact ⟨Walk.cons (v := 2) (by decide) (Walk.cons (v := 1) (by decide)
          (Walk.cons (by decide) Walk.nil)), trivial⟩
  exact ⟨(hwalk a b hadj).choose⟩

/-- **Maximality Sharpness Witness**: dropping `SimpleGraph.IsMaxPlanarDrawingSubgraph` from
`SimpleGraph.pach_toth_face_halfEdge_le` makes the face half-edge bound false even for `k = 1` on
a convex straight-line drawing of `K_4` with spanning connected planar subgraph `H = C_4`
(where the bounded interior face has `4` sides and `4 > 1 * (4 - 2) + 4 - 3 = 3` half-edges). -/
theorem not_forall_halfEdgeSetInFace_le_without_maximal :
    ¬ (∀ (V : Type) [Finite V] (G H : SimpleGraph V) (hHG : H ≤ G)
        (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (k : ℕ),
        k ≤ 4 →
        G.IsKPlaneDrawing ν γ k →
        H.IsPlanarDrawing ν (fun _ _ h ↦ γ (hHG h)) →
        H.Connected →
        ∀ f : ConnectedComponents ↥(planarDrawingSet H ν (fun _ _ h ↦ γ (hHG h)))ᶜ,
          Bornology.IsBounded (faceSet (planarDrawingSet H ν (fun _ _ h ↦ γ (hHG h))) f) →
          (halfEdgeSetInFace G H hHG γ f).ncard ≤
            k * (faceBoundarySides H ν (fun _ _ h ↦ γ (hHG h)) f - 2) +
              faceBoundarySides H ν (fun _ _ h ↦ γ (hHG h)) f - 3) := by
  classical
  intro hall
  let G : SimpleGraph (Fin 4) := ⊤
  let H : SimpleGraph (Fin 4) := cycleGraph 4
  have hHG : H ≤ G := fun _ _ h ↦ h.ne
  let γ : ∀ ⦃u v : Fin 4⦄, G.Adj u v → _root_.Path (squareVert u) (squareVert v) :=
    fun u v _ ↦ _root_.Path.segment (squareVert u) (squareVert v)
  let γH : ∀ ⦃u v : Fin 4⦄, H.Adj u v → _root_.Path (squareVert u) (squareVert v) :=
    fun _ _ h ↦ γ (hHG h)
  have hgood : G.IsGoodDrawing squareVert γ :=
    G.isGoodDrawing_segment_of_norm_eq_one squareVert_injective squareVert_norm
  have hdisj_or_diag : ∀ ⦃a b c d : Fin 4⦄ (hab : G.Adj a b) (hcd : G.Adj c d),
      s(a, b) ≠ s(c, d) →
      (s(a, b) = s((0 : Fin 4), 2) ∧ s(c, d) = s((1 : Fin 4), 3)) ∨
      (s(a, b) = s((1 : Fin 4), 3) ∧ s(c, d) = s((0 : Fin 4), 2)) ∨
      Disjoint (γ hab '' Ioo (0 : I) 1) (γ hcd '' Ioo (0 : I) 1) :=
    fun _ _ _ _ hab hcd hne ↦ square_disj_or_diag (fun _ _ _ ↦ rfl) hgood hab hcd hne
  have hsub_pair : ∀ ⦃a b c d : Fin 4⦄ (hab : G.Adj a b) (hcd : G.Adj c d),
      s(a, b) ≠ s(c, d) →
      ((γ hab '' Ioo (0 : I) 1) ∩ (γ hcd '' Ioo (0 : I) 1)).Subsingleton := by
    intro a b c d hab hcd hne
    rcases hdisj_or_diag hab hcd hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ | hdisj
    · rw [hgood.image_Ioo_eq_of_mk_eq hab (by decide : G.Adj 0 2) h1,
        hgood.image_Ioo_eq_of_mk_eq hcd (by decide : G.Adj 1 3) h2, diag_inter_eq_singleton]
      exact Set.subsingleton_singleton
    · rw [hgood.image_Ioo_eq_of_mk_eq hab (by decide : G.Adj 1 3) h1,
        hgood.image_Ioo_eq_of_mk_eq hcd (by decide : G.Adj 0 2) h2, Set.inter_comm,
        diag_inter_eq_singleton]
      exact Set.subsingleton_singleton
    · rw [Set.disjoint_iff_inter_eq_empty.mp hdisj]
      exact Set.subsingleton_empty
  have hsimple : G.IsSimpleDrawing squareVert γ := by
    rw [isSimpleDrawing_iff]
    refine ⟨hgood, fun _ _ _ _ h₁ h₂ hne ↦ (hsub_pair h₁ h₂ hne).finite, ?_⟩
    intro a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃ h12 h13 h23
    rcases hdisj_or_diag h₁ h₂ h12 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | hdisj
    · rcases hdisj_or_diag h₁ h₃ h13 with ⟨_, hc⟩ | ⟨hbad, _⟩ | hdisj3
      · exact (h23 (hb.trans hc.symm)).elim
      · exfalso; have := ha.symm.trans hbad; revert this; decide
      · rw [Set.inter_right_comm, Set.disjoint_iff_inter_eq_empty.mp hdisj3, Set.empty_inter]
    · rcases hdisj_or_diag h₁ h₃ h13 with ⟨hbad, _⟩ | ⟨_, hc⟩ | hdisj3
      · exfalso; have := ha.symm.trans hbad; revert this; decide
      · exact (h23 (hb.trans hc.symm)).elim
      · rw [Set.inter_right_comm, Set.disjoint_iff_inter_eq_empty.mp hdisj3, Set.empty_inter]
    · rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, Set.empty_inter]
  have h1plane : G.IsKPlaneDrawing squareVert γ 1 := by
    refine IsKPlaneDrawing.of_pairWise_atMostOne_crossing hsimple hsub_pair fun e he ↦ ?_
    induction e using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := he
    refine (Set.ncard_le_ncard
      (t := if s(a, b) = s((0 : Fin 4), 2) then {s((1 : Fin 4), 3)}
        else if s(a, b) = s((1 : Fin 4), 3) then {s((0 : Fin 4), 2)} else ∅) ?_ ?_).trans ?_
    · intro f ⟨hf, hcross⟩
      induction f using Sym2.ind with | _ c d =>
      obtain ⟨hne, hint⟩ := (hgood.edgePairCrosses_mk_iff hab hf).mp hcross
      rcases hdisj_or_diag hab hf hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ | hdisj
      · simp only [h1, ↓reduceIte, mem_singleton_iff]; exact h2
      · have hne02 : s((1 : Fin 4), 3) ≠ s(0, 2) := by decide
        rw [h1]
        change s(c, d) ∈ if s((1 : Fin 4), 3) = s(0, 2) then {s((1 : Fin 4), 3)}
          else if s((1 : Fin 4), 3) = s(1, 3) then {s((0 : Fin 4), 2)} else ∅
        simp only [hne02, ↓reduceIte]; exact h2
      · exact (Set.not_nonempty_empty (Set.disjoint_iff_inter_eq_empty.mp hdisj ▸ hint)).elim
    · split_ifs <;> simp
    · split_ifs <;> simp
  have hHplan : H.IsPlanarDrawing squareVert γH := by
    rw [isPlanarDrawing_iff]
    refine ⟨hgood.injective_vertex, fun _ _ h ↦ hgood.injective_arc (hHG h),
      fun _ _ h ↦ hgood.range_symm (hHG h), fun _ _ h w ↦ hgood.vertex_notMem_image_Ioo (hHG h) w,
      fun a b c d hab hcd hne ↦ ?_⟩
    rcases hdisj_or_diag (hHG hab) (hHG hcd) hne with ⟨h1, _⟩ | ⟨h1, _⟩ | hdisj
    · exfalso
      have : s(a, b) ∈ H.edgeSet := hab
      rw [h1] at this; revert this; decide
    · exfalso
      have : s(a, b) ∈ H.edgeSet := hab
      rw [h1] at this; revert this; decide
    · exact hdisj
  have hHconn : H.Connected := SimpleGraph.connected_cycleGraph_add_one (n := 3)
  let D_H : Set ℂ := planarDrawingSet H squareVert γH
  have hD_l1 : ∀ z ∈ D_H, |z.re| + |z.im| = 1 := by
    intro z hz
    rw [mem_planarDrawingSet_iff] at hz
    rcases hz with ⟨v, rfl⟩ | ⟨a, b, hab, hz⟩
    · fin_cases v <;> simp [squareVert]
    · exact l1_norm_eq_one_of_cycle4_adj hab hz
  have h0D : (0 : ℂ) ∈ D_Hᶜ := fun h ↦ by
    have := hD_l1 0 h
    norm_num at this
  let f₀ : ConnectedComponents ↥D_Hᶜ := ConnectedComponents.mk ⟨0, h0D⟩
  let diam : Set ℂ := {z : ℂ | |z.re| + |z.im| < 1}
  have hdiam_open : IsOpen diam :=
    isOpen_lt (by fun_prop : Continuous fun z : ℂ ↦ |z.re| + |z.im|) continuous_const
  have hdiam_sub : diam ⊆ D_Hᶜ := fun z hz hD ↦ (ne_of_lt hz) (hD_l1 z hD)
  have hdiam_conn : IsPreconnected diam := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_
    change |((a • x + b • y : ℂ)).re| + |((a • x + b • y : ℂ)).im| < 1
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    have h1 : |a * x.re + b * y.re| ≤ a * |x.re| + b * |y.re| := by
      calc |a * x.re + b * y.re| ≤ |a * x.re| + |b * y.re| := abs_add_le _ _
        _ = a * |x.re| + b * |y.re| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have h2 : |a * x.im + b * y.im| ≤ a * |x.im| + b * |y.im| := by
      calc |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
        _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hx' : |x.re| + |x.im| < 1 := hx
    have hy' : |y.re| + |y.im| < 1 := hy
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; nlinarith
    · nlinarith
  have hface_eq : faceSet D_H f₀ = diam := by
    rw [faceSet_mk h0D]
    refine Subset.antisymm ?_ (hdiam_conn.subset_connectedComponentIn
      (by simp [diam]) hdiam_sub)
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hdiam_open
      ⟨0, mem_connectedComponentIn h0D, by simp [diam]⟩ ?_
    intro z ⟨hzcl, hzcomp⟩
    have hz_le : |z.re| + |z.im| ≤ 1 := by
      have hcl_sub : closure diam ⊆ {w : ℂ | |w.re| + |w.im| ≤ 1} :=
        closure_minimal (fun w (hw : |w.re| + |w.im| < 1) ↦ show |w.re| + |w.im| ≤ 1 from
          le_of_lt hw)
          (isClosed_le (by fun_prop : Continuous fun w : ℂ ↦ |w.re| + |w.im|) continuous_const)
      exact hcl_sub hzcl
    have hz_ne : |z.re| + |z.im| ≠ 1 := by
      intro h1
      have hz_notD : z ∈ D_Hᶜ := connectedComponentIn_subset D_Hᶜ 0 hzcomp
      have hmem_seg : ∃ (u v : Fin 4) (_ : H.Adj u v),
          z ∈ range (_root_.Path.segment (squareVert u) (squareVert v)) := by
        by_cases hre : 0 ≤ z.re <;> by_cases him : 0 ≤ z.im
        · rw [abs_of_nonneg hre, abs_of_nonneg him] at h1
          refine ⟨0, 1, by decide, ⟨z.im, him, by linarith⟩, ?_⟩
          rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
          apply Complex.ext
          · rw [affine_re, squareVert_re.1, squareVert_re.2.1]; linarith
          · rw [affine_im, squareVert_im.1, squareVert_im.2.1]; linarith
        · push Not at him
          rw [abs_of_nonneg hre, abs_of_neg him] at h1
          refine ⟨0, 3, by decide, ⟨-z.im, by linarith, by linarith⟩, ?_⟩
          rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
          apply Complex.ext
          · rw [affine_re, squareVert_re.1, squareVert_re.2.2.2]; linarith
          · rw [affine_im, squareVert_im.1, squareVert_im.2.2.2]; linarith
        · push Not at hre
          rw [abs_of_neg hre, abs_of_nonneg him] at h1
          refine ⟨1, 2, by decide, ⟨-z.re, by linarith, by linarith⟩, ?_⟩
          rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
          apply Complex.ext
          · rw [affine_re, squareVert_re.2.1, squareVert_re.2.2.1]; linarith
          · rw [affine_im, squareVert_im.2.1, squareVert_im.2.2.1]; linarith
        · push Not at hre him
          rw [abs_of_neg hre, abs_of_neg him] at h1
          refine ⟨2, 3, by decide, ⟨-z.im, by linarith, by linarith⟩, ?_⟩
          rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
          apply Complex.ext
          · rw [affine_re, squareVert_re.2.2.1, squareVert_re.2.2.2]; linarith
          · rw [affine_im, squareVert_im.2.2.1, squareVert_im.2.2.2]; linarith
      obtain ⟨u, v, hab, hzseg⟩ := hmem_seg
      exact hz_notD (mem_planarDrawingSet_iff.mpr (Or.inr ⟨u, v, hab, hzseg⟩))
    exact lt_of_le_of_ne hz_le hz_ne
  have hbdd : Bornology.IsBounded (faceSet D_H f₀) := by
    rw [hface_eq]
    refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 2)).subset fun z hz ↦ ?_
    rw [Metric.mem_ball, dist_zero_right]
    have hz' : |z.re| + |z.im| < 1 := hz
    have hsq : ‖z‖ ^ 2 < 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [sq_abs z.re, sq_abs z.im, abs_nonneg z.re, abs_nonneg z.im]
    nlinarith [norm_nonneg z]
  have h4_half : (halfEdgeSetInFace G H hHG γ f₀).ncard = 4 := by
    have hEq : halfEdgeSetInFace G H hHG γ f₀ = halfEdgeSet G H := by
      refine Subset.antisymm (halfEdgeSetInFace_subset_halfEdgeSet hHG f₀) fun ⟨u, v⟩ hp ↦ ?_
      obtain ⟨huv, hnot⟩ := mem_halfEdgeSet_iff.mp hp
      refine mem_halfEdgeSetInFace_iff.mpr ⟨huv, hnot, fun z hz ↦ ?_⟩
      rw [hface_eq]
      exact l1_norm_lt_one_of_diag_Ioo huv hnot (openHalfEdgeArc_subset_image_Ioo H hHG γ huv hz)
    rw [hEq, ncard_halfEdgeSet hHG]
    have hGcard : G.edgeSet.ncard = 6 := by
      rw [← coe_edgeFinset G, Set.ncard_coe_finset]
      decide
    have hHcard : H.edgeSet.ncard = 4 := by
      rw [← coe_edgeFinset H, Set.ncard_coe_finset]
      decide
    omega
  have h4_sides : faceBoundarySides H squareVert γH f₀ = 4 := by
    rw [faceBoundarySides_eq_card_of_forall_not_isBridge hHplan f₀
      (fun e he _ ↦ cycle4_not_isBridge e he)]
    have hsub : {e ∈ H.edgeSet |
        (edgeInterior γH e ∩ frontier (faceSet D_H f₀)).Nonempty} = H.edgeSet := by
      refine Subset.antisymm (fun e he ↦ he.1) fun e he ↦ ⟨he, ?_⟩
      induction e using Sym2.ind with | _ a b =>
      let m : ℂ := ((1 / 2 : ℝ) • squareVert a + (1 / 2 : ℝ) • squareVert b)
      have hm_ioo : m ∈ edgeInterior γH s(a, b) := by
        rw [hHplan.edgeInterior_mk he, mem_segment_Ioo_iff]
        exact ⟨1 / 2, by norm_num, by norm_num, by
          dsimp only [m]
          rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]⟩
      have hm_l1 : |m.re| + |m.im| = 1 := l1_norm_eq_one_of_cycle4_adj he
        (image_subset_range _ _ ((hHplan.edgeInterior_mk he) ▸ hm_ioo))
      refine ⟨m, hm_ioo, ?_, ?_⟩
      · rw [hface_eq, Metric.mem_closure_iff]
        intro ε hε
        let t : ℝ := max (1 / 2) (1 - ε / 2)
        have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
        have ht1 : t < 1 := max_lt (by norm_num) (by linarith)
        refine ⟨(t : ℂ) * m, ?_, ?_⟩
        · change |((t : ℂ) * m).re| + |((t : ℂ) * m).im| < 1
          simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, add_zero, abs_mul, abs_of_pos ht0]
          calc t * |m.re| + t * |m.im| = t * (|m.re| + |m.im|) := by ring
            _ = t := by rw [hm_l1, mul_one]
            _ < 1 := ht1
        · rw [dist_eq_norm]
          have hdiff : m - (t : ℂ) * m = ((1 - t : ℝ) : ℂ) * m := by push_cast; ring
          rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
          have hm_norm : ‖m‖ ≤ 1 := by
            have hle : ‖m‖ ^ 2 ≤ 1 := by
              rw [Complex.sq_norm, Complex.normSq_apply]
              nlinarith [sq_abs m.re, sq_abs m.im, abs_nonneg m.re, abs_nonneg m.im]
            nlinarith [norm_nonneg m]
          have h1t : 1 - t ≤ ε / 2 := by linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 2)]
          nlinarith
      · intro hint
        have hm_f : m ∈ faceSet D_H f₀ := interior_subset hint
        rw [hface_eq] at hm_f
        exact (ne_of_lt hm_f) hm_l1
    rw [hsub, ← coe_edgeFinset H, Set.ncard_coe_finset]
    decide
  have hle : (halfEdgeSetInFace G H hHG γ f₀).ncard ≤
      1 * (faceBoundarySides H squareVert γH f₀ - 2) +
        faceBoundarySides H squareVert γH f₀ - 3 :=
    hall (Fin 4) G H hHG squareVert γ 1 (by omega) h1plane hHplan hHconn f₀ hbdd
  rw [h4_half, h4_sides] at hle
  omega

end BaseAndSharpness

section PachTothProof

variable {V : Type*}

/-- **Pach--Tóth Face Half-Edge Bound** (J. Pach and G. Tóth, *Graphs drawn with few crossings per
edge*, *Combinatorica* **17** (1997), no. 3, 427--439, Lemma 2.2):
for `k ≤ 4`, any $k$-plane simple topological drawing `(ν, γ)` of a finite simple graph `G` in `ℂ`,
and any connected maximum planar drawing subgraph `H ≤ G`, every bounded face `f` of `H` contains
at most `k * (s - 2) + s - 3` half-edges of `G \ H`, where `s = faceBoundarySides H ν γH f`
(equivalently `(k + 1) * t(f) - 1` with triangulation count `t(f) = s - 2` on a bounded face of
a connected plane graph). -/
theorem pach_toth_face_halfEdge_le [Finite V] {G H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {k : ℕ}
    (hk : k ≤ 4)
    (hD : G.IsKPlaneDrawing ν γ k)
    (hMax : G.IsMaxPlanarDrawingSubgraph H ν γ)
    (hConn : H.Connected)
    (f : ConnectedComponents ↥(planarDrawingSet H ν (fun _ _ h ↦ γ (hMax.le h)))ᶜ)
    (hbdd : Bornology.IsBounded
      (faceSet (planarDrawingSet H ν (fun _ _ h ↦ γ (hMax.le h))) f)) :
    (halfEdgeSetInFace G H hMax.le γ f).ncard ≤
      k * (faceBoundarySides H ν (fun _ _ h ↦ γ (hMax.le h)) f - 2) +
        faceBoundarySides H ν (fun _ _ h ↦ γ (hMax.le h)) f - 3 := by
  classical
  let γH : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v) := fun _ _ h ↦ γ (hMax.le h)
  let s := faceBoundarySides H ν γH f
  have hHplan : H.IsPlanarDrawing ν γH := hMax.isPlanarDrawing
  have hs3 : 3 ≤ s := three_le_faceBoundarySides_of_isBounded hHplan hbdd
  obtain ⟨sideEdge, corner, side, hside_edge, hnoninc, hcorner_eq, hhit_data, hinter_arcs⟩ :=
    exists_halfEdgeCrosscuts_of_faceCircleBoundary hD.isSimpleDrawing hMax hConn f hbdd
  have hH_fin : (halfEdgeSetInFace G H hMax.le γ f).Finite := Set.toFinite _
  let H_half : Finset (V × V) := hH_fin.toFinset
  have hmem_half : ∀ {p : V × V}, p ∈ H_half ↔ p ∈ halfEdgeSetInFace G H hMax.le γ f :=
    fun {_} ↦ hH_fin.mem_toFinset
  rw [Set.ncard_eq_toFinset_card _ hH_fin]
  let edge : V × V → Sym2 V := fun p ↦ s(p.1, p.2)
  have hedge_cross_inter : ∀ p₀ ∈ H_half,
      let S := H_half.filter fun p' ↦
        CyclicInterleaves s (corner p₀) (side p₀) (corner p') (side p')
      Set.InjOn edge (S : Set (V × V)) ∧
      ∀ p' ∈ S, edge p' ≠ edge p₀ ∧ edge p' ∉ H.edgeSet ∧
        ∀ (h₀ : G.Adj p₀.1 p₀.2) (h' : G.Adj p'.1 p'.2),
          ((γ h₀ '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)).Nonempty := by
    intro p₀ hp₀ S
    obtain ⟨h₀, h₀_notH, _, _⟩ := hhit_data p₀ (hmem_half.mp hp₀)
    have hp'_ne_edge : ∀ p' ∈ S, edge p' ≠ edge p₀ := fun p' hp' hEq ↦ by
      obtain ⟨hp'H, hint⟩ := Finset.mem_filter.mp hp'
      obtain ⟨h', _, _, _⟩ := hhit_data p' (hmem_half.mp hp'H)
      have hne_p : p' ≠ p₀ := fun hpeq ↦
        (CyclicInterleaves.irrefl s (corner p₀) (side p₀)) (hpeq ▸ hint)
      have hrev : p' = (p₀.2, p₀.1) := by
        rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (hne_p (Prod.ext h1 h2)).elim
        · exact Prod.ext h1 h2
      obtain ⟨z, hz0, hz'⟩ := hinter_arcs p₀ (hmem_half.mp hp₀) p' (hmem_half.mp hp'H) hint h₀ h'
      have hz'' : z ∈ openHalfEdgeArc H hMax.le γ h₀.symm := by
        have hEq_arc : openHalfEdgeArc H hMax.le γ h' = openHalfEdgeArc H hMax.le γ h₀.symm := by
          cases p' with | mk a b =>
          cases p₀ with | mk u₀ v₀ =>
          simp only [Prod.mk.injEq] at hrev
          rcases hrev with ⟨rfl, rfl⟩; rfl
        rwa [← hEq_arc]
      exact Set.disjoint_left.mp (disjoint_openHalfEdgeArc_symm hD.isSimpleDrawing hMax h₀ h₀_notH)
        hz0 hz''
    refine ⟨fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_, fun p' hp' ↦ ?_⟩
    · by_contra hne_p
      obtain ⟨hp₁H, hint₁⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨hp₂H, hint₂⟩ := Finset.mem_filter.mp hp₂
      obtain ⟨h₁, h₁_notH, _, _⟩ := hhit_data p₁ (hmem_half.mp hp₁H)
      obtain ⟨h₂, _, _, _⟩ := hhit_data p₂ (hmem_half.mp hp₂H)
      have hrev : p₂ = (p₁.2, p₁.1) := by
        rcases Sym2.eq_iff.mp hEq.symm with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact (hne_p (Prod.ext ha hb).symm).elim
        · exact Prod.ext ha hb
      obtain ⟨z₁, hz₁0, hz₁1⟩ :=
        hinter_arcs p₀ (hmem_half.mp hp₀) p₁ (hmem_half.mp hp₁H) hint₁ h₀ h₁
      obtain ⟨z₂, hz₂0, hz₂2⟩ :=
        hinter_arcs p₀ (hmem_half.mp hp₀) p₂ (hmem_half.mp hp₂H) hint₂ h₀ h₂
      have hsub := hD.subsingleton_inter_image_Ioo h₀ h₁ (hp'_ne_edge p₁ hp₁).symm
      have hz₁_in : z₁ ∈ (γ h₀ '' Ioo (0 : I) 1) ∩ (γ h₁ '' Ioo (0 : I) 1) :=
        ⟨openHalfEdgeArc_subset_image_Ioo H hMax.le γ h₀ hz₁0,
         openHalfEdgeArc_subset_image_Ioo H hMax.le γ h₁ hz₁1⟩
      have hz₂_in : z₂ ∈ (γ h₀ '' Ioo (0 : I) 1) ∩ (γ h₁ '' Ioo (0 : I) 1) :=
        ⟨openHalfEdgeArc_subset_image_Ioo H hMax.le γ h₀ hz₂0,
         (hD.isGoodDrawing.image_Ioo_eq_of_mk_eq h₁ h₂ hEq).symm ▸
           openHalfEdgeArc_subset_image_Ioo H hMax.le γ h₂ hz₂2⟩
      have hz_eq : z₁ = z₂ := hsub hz₁_in hz₂_in
      have hz₂_symm : z₂ ∈ openHalfEdgeArc H hMax.le γ h₁.symm := by
        have hEq_arc : openHalfEdgeArc H hMax.le γ h₂ = openHalfEdgeArc H hMax.le γ h₁.symm := by
          cases p₁ with | mk a₁ b₁ =>
          cases p₂ with | mk a₂ b₂ =>
          simp only [Prod.mk.injEq] at hrev
          rcases hrev with ⟨rfl, rfl⟩; rfl
        rwa [← hEq_arc]
      exact Set.disjoint_left.mp (disjoint_openHalfEdgeArc_symm hD.isSimpleDrawing hMax h₁ h₁_notH)
        hz₁1 (hz_eq ▸ hz₂_symm)
    · obtain ⟨hp'H, hint⟩ := Finset.mem_filter.mp hp'
      obtain ⟨_, h'_notH, _, _⟩ := hhit_data p' (hmem_half.mp hp'H)
      refine ⟨hp'_ne_edge p' hp', h'_notH, fun h₀' h'' ↦ ?_⟩
      obtain ⟨z, hz1, hz2⟩ := hinter_arcs p₀ (hmem_half.mp hp₀) p' (hmem_half.mp hp'H) hint h₀' h''
      exact ⟨z, openHalfEdgeArc_subset_image_Ioo H hMax.le γ h₀' hz1,
        openHalfEdgeArc_subset_image_Ioo H hMax.le γ h'' hz2⟩
  refine card_le_pachToth_of_cyclicInterleaves hs3 hk H_half corner side edge
    (fun p hp ↦ hnoninc p (hmem_half.mp hp)) ?_ ?_ ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ hc he
    obtain ⟨h₁, _, _, _⟩ := hhit_data p₁ (hmem_half.mp hp₁)
    have hu : p₁.1 = p₂.1 := hcorner_eq p₁ (hmem_half.mp hp₁) p₂ (hmem_half.mp hp₂) hc
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact (h₁.ne (hu.trans h2.symm)).elim
  · intro j
    have heH := hside_edge j
    generalize hse : sideEdge j = e at heH
    induction e using Sym2.ind with | _ a b =>
    have hadj : H.Adj a b := heH
    refine hD.card_crossing_edges_le (hMax.le hadj) _ fun e' he' ↦ ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he'
    obtain ⟨hpH, hside_p⟩ := Finset.mem_filter.mp hp
    obtain ⟨huv, huv_notH, ht, hhit⟩ := hhit_data p (hmem_half.mp hpH)
    rw [hside_p, hse, hHplan.edgeInterior_mk hadj] at hhit
    have hne : s(p.1, p.2) ≠ s(a, b) := fun hEq ↦ by
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv_notH hadj
      · exact huv_notH hadj.symm
    exact ⟨hne, p.1, p.2, huv, rfl, ⟨γ huv ⟨_, ht.1.le, ht.2.le⟩, hhit,
      ⟨⟨_, ht.1.le, ht.2.le⟩, ⟨ht.1, ht.2⟩, rfl⟩⟩⟩
  · intro p₀ hp₀
    obtain ⟨h₀, h₀_notH, ht₀, hhit₀⟩ := hhit_data p₀ (hmem_half.mp hp₀)
    let S := H_half.filter fun p' ↦
      CyclicInterleaves s (corner p₀) (side p₀) (corner p') (side p')
    obtain ⟨hinjS, hS_prop⟩ := hedge_cross_inter p₀ hp₀
    let eH := sideEdge (side p₀)
    have heH : eH ∈ H.edgeSet := hside_edge (side p₀)
    have heH_not : eH ∉ S.image edge := fun hm ↦ by
      obtain ⟨p', hp', hEq⟩ := Finset.mem_image.mp hm
      exact (hS_prop p' hp').2.1 (hEq.symm ▸ heH)
    have hcard_le : (insert eH (S.image edge)).card ≤ k := by
      refine hD.card_crossing_edges_le h₀ _ fun e' he' ↦ ?_
      rcases Finset.mem_insert.mp he' with rfl | hm
      · generalize hse : eH = e at heH hhit₀ ⊢
        induction e using Sym2.ind with | _ a b =>
        have hadj : H.Adj a b := heH
        have hne : s(a, b) ≠ s(p₀.1, p₀.2) := fun hEq ↦ by
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h₀_notH hadj
          · exact h₀_notH hadj.symm
        exact ⟨hne, a, b, hMax.le hadj, rfl, ⟨γ h₀ ⟨_, ht₀.1.le, ht₀.2.le⟩,
          ⟨⟨_, ht₀.1.le, ht₀.2.le⟩, ⟨ht₀.1, ht₀.2⟩, rfl⟩,
          (hHplan.edgeInterior_mk hadj) ▸ (hse ▸ hhit₀)⟩⟩
      · obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨hp'H, _⟩ := Finset.mem_filter.mp hp'
        obtain ⟨h', _, _, _⟩ := hhit_data p' (hmem_half.mp hp'H)
        exact ⟨(hS_prop p' hp').1, p'.1, p'.2, h', rfl, (hS_prop p' hp').2.2 h₀ h'⟩
    rw [Finset.card_insert_of_notMem heH_not, Finset.card_image_of_injOn hinjS] at hcard_le
    omega
  · intro i j hge
    set B := H_half.filter fun p ↦ corner p = i ∧ side p = j
    obtain ⟨p₁, hp₁B, p₂, hp₂B, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
    obtain ⟨hp₁H, hc₁, hs₁⟩ := Finset.mem_filter.mp hp₁B
    obtain ⟨hp₂H, hc₂, hs₂⟩ := Finset.mem_filter.mp hp₂B
    obtain ⟨h₁, h₁_notH, ht₁, hhit₁⟩ := hhit_data p₁ (hmem_half.mp hp₁H)
    obtain ⟨h₂, h₂_notH, ht₂, hhit₂⟩ := hhit_data p₂ (hmem_half.mp hp₂H)
    have hu_eq : p₁.1 = p₂.1 :=
      hcorner_eq p₁ (hmem_half.mp hp₁H) p₂ (hmem_half.mp hp₂H) (hc₁.trans hc₂.symm)
    have hv_ne : p₁.2 ≠ p₂.2 := fun hv ↦ hne12 (Prod.ext hu_eq hv)
    let eH := sideEdge j
    have heH : eH ∈ H.edgeSet := hside_edge j
    have htwo := hMax.exists_other_H_crossing_of_two_incident hD.isSimpleDrawing
      h₁ (hu_eq ▸ h₂) h₁_notH (hu_eq ▸ h₂_notH) hv_ne heH
    have hfinish : ∀ (p₀ : V × V) (hp₀ : p₀ ∈ H_half) (hc₀ : corner p₀ = i) (hs₀ : side p₀ = j)
        (h₀ : G.Adj p₀.1 p₀.2) (h₀_notH : ¬ H.Adj p₀.1 p₀.2)
        (ht₀ : firstCrossingParam H hMax.le γ h₀ ∈ Ioo (0 : ℝ) 1)
        (hhit₀ : γ h₀ ⟨_, ht₀.1.le, ht₀.2.le⟩ ∈ edgeInterior γH eH)
        (e' : Sym2 V) (he' : e' ∈ H.edgeSet) (hne' : e' ≠ eH)
        (a b : V) (hab : H.Adj a b) (he'_eq : e' = s(a, b))
        (hcross' : ((γ h₀ '' Ioo (0 : I) 1) ∩ (γ (hMax.le hab) '' Ioo (0 : I) 1)).Nonempty),
        (H_half.filter fun p' ↦ CyclicInterleaves s i j (corner p') (side p')).card ≤ k - 2 := by
      intro p₀ hp₀ hc₀ hs₀ h₀ h₀_notH ht₀ hhit₀ e' he' hne' a b hab he'_eq hcross'
      set S := H_half.filter fun p' ↦
        CyclicInterleaves s (corner p₀) (side p₀) (corner p') (side p')
      have hS_eq : (H_half.filter fun p' ↦ CyclicInterleaves s i j (corner p') (side p')) = S := by
        simp only [S, hc₀, hs₀]
      rw [hS_eq]
      obtain ⟨hinjS, hS_prop⟩ := hedge_cross_inter p₀ hp₀
      have heH_not : eH ∉ S.image edge := fun hm ↦ by
        obtain ⟨p', hp', hEq⟩ := Finset.mem_image.mp hm
        exact (hS_prop p' hp').2.1 (hEq.symm ▸ heH)
      have he'_not : e' ∉ S.image edge := fun hm ↦ by
        obtain ⟨p', hp', hEq⟩ := Finset.mem_image.mp hm
        exact (hS_prop p' hp').2.1 (hEq.symm ▸ he')
      have hcard_le : (insert e' (insert eH (S.image edge))).card ≤ k := by
        refine hD.card_crossing_edges_le h₀ _ fun e'' he'' ↦ ?_
        rcases Finset.mem_insert.mp he'' with hEq | he''2
        · subst hEq
          have hne0 : e'' ≠ s(p₀.1, p₀.2) := fun hEq0 ↦
            h₀_notH (show s(p₀.1, p₀.2) ∈ H.edgeSet from hEq0 ▸ he')
          exact ⟨hne0, a, b, hMax.le hab, he'_eq, hcross'⟩
        · rcases Finset.mem_insert.mp he''2 with rfl | hm
          · generalize hse : eH = e at heH hhit₀ ⊢
            induction e using Sym2.ind with | _ c d =>
            have hcd : H.Adj c d := heH
            have hne0 : s(c, d) ≠ s(p₀.1, p₀.2) := fun hEq ↦ by
              rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h₀_notH hcd
              · exact h₀_notH hcd.symm
            exact ⟨hne0, c, d, hMax.le hcd, rfl, ⟨γ h₀ ⟨_, ht₀.1.le, ht₀.2.le⟩,
              ⟨⟨_, ht₀.1.le, ht₀.2.le⟩, ⟨ht₀.1, ht₀.2⟩, rfl⟩,
              (hHplan.edgeInterior_mk hcd) ▸ (hse ▸ hhit₀)⟩⟩
          · obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hm
            obtain ⟨hp'H, _⟩ := Finset.mem_filter.mp hp'
            obtain ⟨h', _, _, _⟩ := hhit_data p' (hmem_half.mp hp'H)
            exact ⟨(hS_prop p' hp').1, p'.1, p'.2, h', rfl, (hS_prop p' hp').2.2 h₀ h'⟩
      have he'_not_ins : e' ∉ insert eH (S.image edge) := fun hm ↦
        (Finset.mem_insert.mp hm).elim hne' he'_not
      rw [Finset.card_insert_of_notMem he'_not_ins, Finset.card_insert_of_notMem heH_not,
        Finset.card_image_of_injOn hinjS] at hcard_le
      dsimp only [S] at hcard_le ⊢
      omega
    rcases htwo with ⟨e', he', hne', a, b, hab, he'_eq, hcr⟩ |
        ⟨e', he', hne', a, b, hab, he'_eq, hcr⟩
    · exact hfinish p₁ hp₁H hc₁ hs₁ h₁ h₁_notH ht₁
        (show _ ∈ edgeInterior γH (sideEdge j) from hs₁ ▸ hhit₁) e' he' hne' a b hab he'_eq hcr
    · have hcr2 : ((γ h₂ '' Ioo (0 : I) 1) ∩ (γ (hMax.le hab) '' Ioo (0 : I) 1)).Nonempty := by
        cases p₁ with | mk u₁ v₁ =>
        cases p₂ with | mk u₂ v₂ =>
        dsimp only at hu_eq; subst hu_eq; exact hcr
      exact hfinish p₂ hp₂H hc₂ hs₂ h₂ h₂_notH ht₂
        (show _ ∈ edgeInterior γH (sideEdge j) from hs₂ ▸ hhit₂) e' he' hne' a b hab he'_eq hcr2

/-- Summing `SimpleGraph.pach_toth_face_halfEdge_le` over any finite family `ℱ` of bounded faces
of a connected maximum planar drawing subgraph `H ≤ G`. -/
theorem sum_ncard_halfEdgeSetInFace_le_of_bounded [Finite V] {G H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {k : ℕ}
    (hk : k ≤ 4) (hD : G.IsKPlaneDrawing ν γ k)
    (hMax : G.IsMaxPlanarDrawingSubgraph H ν γ) (hConn : H.Connected)
    (ℱ : Finset (ConnectedComponents ↥(planarDrawingSet H ν (fun _ _ h ↦ γ (hMax.le h)))ᶜ))
    (hbdd : ∀ f ∈ ℱ, Bornology.IsBounded
      (faceSet (planarDrawingSet H ν (fun _ _ h ↦ γ (hMax.le h))) f)) :
    ∑ f ∈ ℱ, (halfEdgeSetInFace G H hMax.le γ f).ncard ≤
      ∑ f ∈ ℱ, (k * (faceBoundarySides H ν (fun _ _ h ↦ γ (hMax.le h)) f - 2) +
        faceBoundarySides H ν (fun _ _ h ↦ γ (hMax.le h)) f - 3) :=
  Finset.sum_le_sum fun f hf ↦ pach_toth_face_halfEdge_le hk hD hMax hConn f (hbdd f hf)

/-- Global edge-density consequence when a single outer face `f_out` of a connected maximum
planar drawing subgraph `H ≤ G` contains no half-edges and every other face is bounded:
`2 * (|E(G)| - |E(H)|) + (2 * k + 3) * (|E(H)| + 1 - |V|) ≤ (k + 1) * (2 * |E(H)| - |f_out|)`. -/
theorem two_mul_edge_diff_add_le_of_outer_face_empty [Finite V] {G H : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {k : ℕ}
    (hk : k ≤ 4) (hD : G.IsKPlaneDrawing ν γ k)
    (hMax : G.IsMaxPlanarDrawingSubgraph H ν γ) (hConn : H.Connected)
    (f_out : ConnectedComponents ↥(planarDrawingSet H ν (fun _ _ h ↦ γ (hMax.le h)))ᶜ)
    (hbdd : ∀ f ≠ f_out, Bornology.IsBounded
      (faceSet (planarDrawingSet H ν (fun _ _ h ↦ γ (hMax.le h))) f))
    (hout_empty : halfEdgeSetInFace G H hMax.le γ f_out = ∅) :
    2 * (G.edgeSet.ncard - H.edgeSet.ncard) +
        (2 * k + 3) * (H.edgeSet.ncard + 1 - Nat.card V) ≤
      (k + 1) * (2 * H.edgeSet.ncard -
        faceBoundarySides H ν (fun _ _ h ↦ γ (hMax.le h)) f_out) := by
  classical
  let γH : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v) := fun _ _ h ↦ γ (hMax.le h)
  have hHplan : H.IsPlanarDrawing ν γH := hMax.isPlanarDrawing
  have _ : Finite (ConnectedComponents ↥(planarDrawingSet H ν γH)ᶜ) :=
    hHplan.finite_connectedComponents_compl
  let _ : Fintype (ConnectedComponents ↥(planarDrawingSet H ν γH)ᶜ) := Fintype.ofFinite _
  let ℱ : Finset (ConnectedComponents ↥(planarDrawingSet H ν γH)ᶜ) :=
    Finset.univ.erase f_out
  have hsum_half : ∑ f ∈ ℱ, (halfEdgeSetInFace G H hMax.le γ f).ncard =
      2 * (G.edgeSet.ncard - H.edgeSet.ncard) := by
    have htot := sum_ncard_halfEdgeSetInFace_eq hMax.le hD.isSimpleDrawing
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f_out), hout_empty, Set.ncard_empty,
      zero_add] at htot
    exact htot
  have hsum_sides : ∑ f ∈ ℱ, faceBoundarySides H ν γH f +
      faceBoundarySides H ν γH f_out = 2 * H.edgeSet.ncard := by
    have htot := sum_faceBoundarySides_eq hHplan
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f_out), add_comm] at htot
    exact htot
  have hcard_F : ℱ.card = H.edgeSet.ncard + 1 - Nat.card V := by
    have hEuler := hHplan.euler_formula
    have hC : Nat.card H.ConnectedComponent = 1 :=
      SimpleGraph.card_connectedComponent_eq_one_iff.mpr hConn
    have hFcard : Fintype.card (ConnectedComponents ↥(planarDrawingSet H ν γH)ᶜ) =
        Nat.card (ConnectedComponents ↥(planarDrawingSet H ν γH)ᶜ) :=
      (Nat.card_eq_fintype_card).symm
    have hcard_erase :
        ℱ.card = Fintype.card (ConnectedComponents ↥(planarDrawingSet H ν γH)ᶜ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ f_out), Finset.card_univ]
    omega
  have hbound := sum_ncard_halfEdgeSetInFace_le_of_bounded hk hD hMax hConn ℱ
    (fun f hf ↦ hbdd f (Finset.ne_of_mem_erase hf))
  have hterm : ∀ f ∈ ℱ,
      (k * (faceBoundarySides H ν γH f - 2) + faceBoundarySides H ν γH f - 3) + (2 * k + 3) =
        (k + 1) * faceBoundarySides H ν γH f := by
    intro f hf
    have h3 : 3 ≤ faceBoundarySides H ν γH f :=
      three_le_faceBoundarySides_of_isBounded hHplan (hbdd f (Finset.ne_of_mem_erase hf))
    zify [h3, show 2 ≤ faceBoundarySides H ν γH f by omega,
      show 3 ≤ k * (faceBoundarySides H ν γH f - 2) + faceBoundarySides H ν γH f by omega]
    ring
  have hadd : ∑ f ∈ ℱ, (halfEdgeSetInFace G H hMax.le γ f).ncard + (2 * k + 3) * ℱ.card ≤
      (k + 1) * ∑ f ∈ ℱ, faceBoundarySides H ν γH f := by
    calc ∑ f ∈ ℱ, (halfEdgeSetInFace G H hMax.le γ f).ncard + (2 * k + 3) * ℱ.card
        ≤ ∑ f ∈ ℱ, (k * (faceBoundarySides H ν γH f - 2) + faceBoundarySides H ν γH f - 3) +
            ∑ _f ∈ ℱ, (2 * k + 3) := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
              exact Nat.add_le_add_right hbound _
      _ = ∑ f ∈ ℱ, ((k * (faceBoundarySides H ν γH f - 2) + faceBoundarySides H ν γH f - 3) +
            (2 * k + 3)) := (Finset.sum_add_distrib).symm
      _ = ∑ f ∈ ℱ, (k + 1) * faceBoundarySides H ν γH f := Finset.sum_congr rfl hterm
      _ = (k + 1) * ∑ f ∈ ℱ, faceBoundarySides H ν γH f := (Finset.mul_sum _ _ _).symm
  rw [hsum_half, hcard_F] at hadd
  have hsub_sides : ∑ f ∈ ℱ, faceBoundarySides H ν γH f =
      2 * H.edgeSet.ncard - faceBoundarySides H ν γH f_out := by omega
  rwa [hsub_sides] at hadd

end PachTothProof

end SimpleGraph
