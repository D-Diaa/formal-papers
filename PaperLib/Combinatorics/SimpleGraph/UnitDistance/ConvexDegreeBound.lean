module

public import PaperLib.Combinatorics.SimpleGraph.UnitDistance.UnitCircleArc
public import PaperLib.Combinatorics.SmallUnitDistance.Basic

import PaperLib.Combinatorics.SimpleGraph.UnitDistance.ArcSystemCrossing
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The Ágoston–Pálvölgyi Convex Degree Inequality for Planar Unit-Distance Graphs

Combines the unit-circle arc multigraph construction of
`PaperLib.Combinatorics.SimpleGraph.UnitDistance.UnitCircleArc` with the multiplicity-two planar
arc crossing lower bound of `PaperLib.Combinatorics.SimpleGraph.UnitDistance.ArcSystemCrossing`
to prove the Ágoston–Pálvölgyi (2022, Section 4) degree-sum inequality
$$\sum_{x \in V} \binom{\deg_G(x)}{2} + 4|E(G)| + 24 \le |V|^2 + 11|V|$$
and its discrete-convex balanced consequence
$$(v - m)\binom{q}{2} + m\binom{q + 1}{2} + 4e + 24 \le v^2 + 11v$$
($v = |V| \ge 3$, $e = |E(G)|$, $2e = qv + m$, $0 \le m < v$) unconditionally under standard Lean
axioms for every finite simple graph $G$ unit-distance realizable in `EuclideanSpace ℝ (Fin 2)`.

## Main definitions

This module introduces no new structures or definitions; it proves theorems on finite planar point
sets (`Finset ℂ`), `PaperLib.SimpleGraph.unitNeighbors`, and `SimpleGraph.IsUnitDistRealizable`.

## Main results

- `PaperLib.SimpleGraph.sum_choose_unitNeighbor_card_bound`: for any finite set `P : Finset ℂ` with
  `3 ≤ P.card`,
  `∑ p ∈ P, (unitNeighbors P p).card.choose 2 + 2 * ∑ p ∈ P, (unitNeighbors P p).card + 24 ≤
    P.card ^ 2 + 11 * P.card`.
- `PaperLib.SimpleGraph.sum_choose_degree_bound_of_isUnitDistRealizable`: for any finite simple
  graph `G` on `V` (`3 ≤ Fintype.card V`) unit-distance realizable in `EuclideanSpace ℝ (Fin 2)`,
  `∑ x : V, (G.degree x).choose 2 + 4 * G.edgeSet.ncard + 24 ≤
    Fintype.card V ^ 2 + 11 * Fintype.card V`.
- `PaperLib.SimpleGraph.balanced_choose_two_le_sum_choose_two`: discrete convexity lower bound
  `(v - m) * q.choose 2 + m * (q + 1).choose 2 ≤ ∑ x : V, (d x).choose 2` where
  `S = ∑ x : V, d x`, `q = S / v`, `m = S % v`.
- `PaperLib.SimpleGraph.agostonPalvolgyi_convex_degree_bound_proof`: unconditional proof under
  standard Lean axioms of the Ágoston–Pálvölgyi convex degree inequality for every finite planar
  unit-distance graph with `3 ≤ Nat.card V`.

## References

- P. Ágoston and D. Pálvölgyi, *An improved constant factor for the unit distance problem*,
  Discrete Comput. Geom. 68 (2022), no. 1, 277–295, Section 4.
  doi:10.1007/s00454-021-00357-6
- L. A. Székely, *Crossing numbers and hard Erdős problems in discrete geometry*,
  Combin. Probab. Comput. 6 (1997), no. 3, 353–358.
  doi:10.1017/S0963548397002976
-/

public section

namespace PaperLib

namespace SimpleGraph

open scoped unitInterval

section PointSetInduction

private lemma unitNeighbors_card_le_pred (P : Finset ℂ) {p : ℂ} (hp : p ∈ P) :
    (unitNeighbors P p).card ≤ P.card - 1 := by
  have hsub : unitNeighbors P p ⊆ P.erase p := by
    intro q hq
    have hq' := mem_unitNeighbors.mp hq
    exact Finset.mem_erase.mpr ⟨fun heq ↦ by subst heq; simp at hq', hq'.1⟩
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_erase_of_mem hp] at hle

private lemma unitNeighbors_erase_eq_of_mem {P : Finset ℂ} {u w : ℂ} (hu : u ∈ P)
    (hw : w ∈ P.erase u) :
    (unitNeighbors P w).card =
      (unitNeighbors (P.erase u) w).card + if w ∈ unitNeighbors P u then 1 else 0 := by
  classical
  have hwP : w ∈ P := Finset.mem_of_mem_erase hw
  by_cases hwu : w ∈ unitNeighbors P u
  · have huw : u ∈ unitNeighbors P w := (unitNeighbors_comm hu hwP).mp hwu
    have heq : unitNeighbors (P.erase u) w = (unitNeighbors P w).erase u := by
      ext q
      simp only [mem_unitNeighbors, Finset.mem_erase]
      tauto
    rw [ite_eq_left hwu, heq, Finset.card_erase_add_one huw]
  · have huw : u ∉ unitNeighbors P w := fun h ↦ hwu ((unitNeighbors_comm hu hwP).mpr h)
    have heq : unitNeighbors (P.erase u) w = unitNeighbors P w := by
      ext q
      simp only [mem_unitNeighbors, Finset.mem_erase]
      refine ⟨fun ⟨⟨_, hqP⟩, hd⟩ ↦ ⟨hqP, hd⟩, fun ⟨hqP, hd⟩ ↦ ⟨⟨?_, hqP⟩, hd⟩⟩
      intro hqu
      subst hqu
      exact huw (mem_unitNeighbors.mpr ⟨hqP, hd⟩)
    rw [ite_eq_right hwu, heq, add_zero]

private lemma sum_unitNeighbors_card_erase {P : Finset ℂ} {u : ℂ} (hu : u ∈ P) :
    ∑ p ∈ P, (unitNeighbors P p).card =
      ∑ w ∈ P.erase u, (unitNeighbors (P.erase u) w).card + 2 * (unitNeighbors P u).card := by
  classical
  have hsplit :
      ∑ p ∈ P, (unitNeighbors P p).card =
        (unitNeighbors P u).card + ∑ w ∈ P.erase u, (unitNeighbors P w).card := by
    rw [← Finset.add_sum_erase P (fun p ↦ (unitNeighbors P p).card) hu]
  have hrest :
      ∑ w ∈ P.erase u, (unitNeighbors P w).card =
        ∑ w ∈ P.erase u, (unitNeighbors (P.erase u) w).card + (unitNeighbors P u).card := by
    have hcongr :
        ∑ w ∈ P.erase u, (unitNeighbors P w).card =
          ∑ w ∈ P.erase u,
            ((unitNeighbors (P.erase u) w).card + if w ∈ unitNeighbors P u then 1 else 0) :=
      Finset.sum_congr rfl fun w hw ↦ unitNeighbors_erase_eq_of_mem hu hw
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_boole]
    have hfilt : (P.erase u).filter (fun w ↦ w ∈ unitNeighbors P u) = unitNeighbors P u := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_erase, mem_unitNeighbors]
      refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hwP, hd⟩ ↦ ⟨⟨fun hwu ↦ by subst hwu; simp at hd, hwP⟩, hwP, hd⟩⟩
    rw [hfilt, Nat.cast_id]
  omega

private lemma sum_choose_unitNeighbors_card_erase {P : Finset ℂ} {u : ℂ} (hu : u ∈ P) :
    ∑ p ∈ P, (unitNeighbors P p).card.choose 2 ≤
      ∑ w ∈ P.erase u, (unitNeighbors (P.erase u) w).card.choose 2 +
        (unitNeighbors P u).card.choose 2 + (unitNeighbors P u).card * (P.card - 2) := by
  classical
  have hsplit :
      ∑ p ∈ P, (unitNeighbors P p).card.choose 2 =
        (unitNeighbors P u).card.choose 2 +
          ∑ w ∈ P.erase u, (unitNeighbors P w).card.choose 2 := by
    rw [← Finset.add_sum_erase P (fun p ↦ (unitNeighbors P p).card.choose 2) hu]
  have hterm :
      ∀ w ∈ P.erase u, (unitNeighbors P w).card.choose 2 ≤
        (unitNeighbors (P.erase u) w).card.choose 2 +
          if w ∈ unitNeighbors P u then P.card - 2 else 0 := by
    intro w hw
    rw [unitNeighbors_erase_eq_of_mem hu hw]
    by_cases hwu : w ∈ unitNeighbors P u
    · simp only [hwu, ↓reduceIte]
      have hpascal :
          ((unitNeighbors (P.erase u) w).card + 1).choose 2 =
            (unitNeighbors (P.erase u) w).card.choose 2 + (unitNeighbors (P.erase u) w).card := by
        simpa [add_comm] using Nat.choose_succ_succ (unitNeighbors (P.erase u) w).card 1
      rw [hpascal]
      have hdeg := unitNeighbors_card_le_pred (P.erase u) hw
      rw [Finset.card_erase_of_mem hu] at hdeg
      omega
    · simp only [hwu, ↓reduceIte, add_zero, le_refl]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib] at hsum
  have hconst :
      ∑ w ∈ P.erase u, (if w ∈ unitNeighbors P u then P.card - 2 else 0) =
        (unitNeighbors P u).card * (P.card - 2) := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hfilt : (P.erase u).filter (fun w ↦ w ∈ unitNeighbors P u) = unitNeighbors P u := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_erase, mem_unitNeighbors]
      refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hwP, hd⟩ ↦ ⟨⟨fun hwu ↦ by subst hwu; simp at hd, hwP⟩, hwP, hd⟩⟩
    rw [hfilt]
  rw [hconst] at hsum
  omega

private lemma crossingCount_finsetUnitCircleArcs_eq (P : Finset ℂ) :
    {p : Sym2 {a : UnitCircleArc // a ∈ finsetUnitCircleArcs P} |
      ∃ a₁ a₂ : {a : UnitCircleArc // a ∈ finsetUnitCircleArcs P},
        p = s(a₁, a₂) ∧ a₁ ≠ a₂ ∧
          ((a₁.1.path '' Set.Ioo (0 : unitInterval) 1) ∩
            (a₂.1.path '' Set.Ioo (0 : unitInterval) 1)).Nonempty}.ncard =
      (crossingPairs (finsetUnitCircleArcs P)).card := by
  classical
  let S : Set (Sym2 {a : UnitCircleArc // a ∈ finsetUnitCircleArcs P}) :=
    {p | ∃ a₁ a₂ : {a : UnitCircleArc // a ∈ finsetUnitCircleArcs P},
      p = s(a₁, a₂) ∧ a₁ ≠ a₂ ∧
        ((a₁.1.path '' Set.Ioo (0 : unitInterval) 1) ∩
          (a₂.1.path '' Set.Ioo (0 : unitInterval) 1)).Nonempty}
  let f : Sym2 {a : UnitCircleArc // a ∈ finsetUnitCircleArcs P} → Sym2 UnitCircleArc :=
    Sym2.map Subtype.val
  have hf_inj : Function.Injective f := Sym2.map.injective Subtype.val_injective
  have himg : f '' S = (crossingPairs (finsetUnitCircleArcs P) : Set (Sym2 UnitCircleArc)) := by
    ext q
    constructor
    · rintro ⟨_, ⟨a₁, a₂, rfl, hne, hint⟩, rfl⟩
      exact Finset.mem_coe.mpr (mk_mem_crossingPairs_iff.mpr
        ⟨a₁.2, a₂.2, fun h ↦ hne (Subtype.ext h), hint⟩)
    · intro hq
      obtain ⟨a₁, ha₁, a₂, ha₂, hne, hint, rfl⟩ :=
        mem_crossingPairs_iff.mp (Finset.mem_coe.mp hq)
      exact ⟨s(⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩),
        ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, rfl, fun h ↦ hne (congrArg Subtype.val h), hint⟩, rfl⟩
  rw [← Set.ncard_image_of_injective S hf_inj, himg, Set.ncard_coe_finset]

private lemma sum_choose_unitNeighbor_card_bound_of_min_deg_three {P : Finset ℂ}
    (hcard : 3 ≤ P.card) (hdeg : ∀ c ∈ P, 3 ≤ (unitNeighbors P c).card) :
    ∑ p ∈ P, (unitNeighbors P p).card.choose 2 +
      2 * ∑ p ∈ P, (unitNeighbors P p).card + 24 ≤ P.card ^ 2 + 11 * P.card := by
  classical
  let V := {p : ℂ // p ∈ P}
  let A := {a : UnitCircleArc // a ∈ finsetUnitCircleArcs P}
  let ν : V → ℂ := Subtype.val
  have hν : Function.Injective ν := Subtype.val_injective
  let u : A → V := fun a ↦ ⟨a.1.startPt, (endpoints_mem_of_mem_finsetUnitCircleArcs a.2).1⟩
  let v : A → V := fun a ↦ ⟨a.1.endPt, (endpoints_mem_of_mem_finsetUnitCircleArcs a.2).2⟩
  have huv : ∀ a : A, u a ≠ v a := fun a h ↦
    a.1.endpoints_ne (congrArg Subtype.val h)
  let γ : ∀ a : A, _root_.Path (ν (u a)) (ν (v a)) := fun a ↦ a.1.path
  have hinj : ∀ a : A, Function.Injective (γ a) := fun a ↦ a.1.path_injective
  have havoid : ∀ (a : A) (w : V), ν w ∉ γ a '' Set.Ioo (0 : unitInterval) 1 := fun a w ↦
    unitCircleArc_mem_points_notMem_interior a.2 w.2
  have hmult : ∀ e : Sym2 V, ({a : A | s(u a, v a) = e}).ncard ≤ 2 := by
    intro e
    let e' : Sym2 ℂ := Sym2.map Subtype.val e
    have hcard_eq :
        ({a : A | s(u a, v a) = e}).ncard =
          ((finsetUnitCircleArcs P).filter (fun a ↦ a.endpoints = e')).card := by
      have himg :
          Subtype.val '' {a : A | s(u a, v a) = e} =
            (((finsetUnitCircleArcs P).filter (fun a ↦ a.endpoints = e') : Finset UnitCircleArc) :
              Set UnitCircleArc) := by
        ext x
        simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter]
        constructor
        · rintro ⟨⟨a, ha⟩, heq, rfl⟩
          refine ⟨ha, ?_⟩
          have hmap : s(a.startPt, a.endPt) = e' := by
            have h1 := congrArg (Sym2.map Subtype.val) heq
            simpa [e', u, v] using h1
          exact hmap
        · rintro ⟨ha, heq⟩
          refine ⟨⟨x, ha⟩, ?_, rfl⟩
          apply Sym2.map.injective Subtype.val_injective
          have h1 : Sym2.map Subtype.val s(u ⟨x, ha⟩, v ⟨x, ha⟩) = s(x.startPt, x.endPt) := by
            simp [u, v]
          exact h1.trans heq
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, Set.ncard_coe_finset]
    rw [hcard_eq]
    exact card_finsetUnitCircleArcs_with_endpoints_le_two P e'
  have hV : 3 ≤ Fintype.card V := by simpa [V] using hcard
  have hlow := two_mul_card_arcs_add_twentyFour_le ν hν u v huv γ hinj havoid hmult hV
  have hcardV : Fintype.card V = P.card := Fintype.card_coe P
  have hcardA : Fintype.card A = ∑ p ∈ P, (unitNeighbors P p).card := by
    rw [Fintype.card_coe, card_finsetUnitCircleArcs_of_min_deg_three hdeg]
  have hXeq :
      {p : Sym2 A | ∃ a₁ a₂ : A, p = s(a₁, a₂) ∧ a₁ ≠ a₂ ∧
        ((γ a₁ '' Set.Ioo (0 : unitInterval) 1) ∩
          (γ a₂ '' Set.Ioo (0 : unitInterval) 1)).Nonempty}.ncard =
        (crossingPairs (finsetUnitCircleArcs P)).card :=
    crossingCount_finsetUnitCircleArcs_eq P
  rw [hcardV, hcardA, hXeq] at hlow
  have hup := crossingPairs_add_sum_choose_le_of_min_deg_three hdeg
  have hP_le_sq : P.card ≤ P.card ^ 2 := by nlinarith
  omega

/-- **Ágoston–Pálvölgyi degree-sum inequality for finite planar point sets**: every finite set
`P : Finset ℂ` of at least `3` points satisfies
`∑ p ∈ P, (unitNeighbors P p).card.choose 2 + 2 * ∑ p ∈ P, (unitNeighbors P p).card + 24 ≤
  P.card ^ 2 + 11 * P.card`. -/
theorem sum_choose_unitNeighbor_card_bound (P : Finset ℂ) (hcard : 3 ≤ P.card) :
    ∑ p ∈ P, (unitNeighbors P p).card.choose 2 +
      2 * ∑ p ∈ P, (unitNeighbors P p).card + 24 ≤ P.card ^ 2 + 11 * P.card := by
  suffices hind : ∀ n : ℕ, 3 ≤ n → ∀ P : Finset ℂ, P.card = n →
      ∑ p ∈ P, (unitNeighbors P p).card.choose 2 +
        2 * ∑ p ∈ P, (unitNeighbors P p).card + 24 ≤ P.card ^ 2 + 11 * P.card from
    hind P.card hcard P rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn P hPcard
    by_cases hn3 : n = 3
    · have hdeg_le : ∀ p ∈ P, (unitNeighbors P p).card ≤ 2 := fun p hp ↦ by
        have h := unitNeighbors_card_le_pred P hp
        omega
      have hsum_deg : ∑ p ∈ P, (unitNeighbors P p).card ≤ 6 := by
        calc ∑ p ∈ P, (unitNeighbors P p).card
            ≤ ∑ _p ∈ P, 2 := Finset.sum_le_sum hdeg_le
          _ = P.card * 2 := by simp
          _ = 6 := by omega
      have hsum_ch : ∑ p ∈ P, (unitNeighbors P p).card.choose 2 ≤ 3 := by
        calc ∑ p ∈ P, (unitNeighbors P p).card.choose 2
            ≤ ∑ _p ∈ P, 1 := Finset.sum_le_sum fun p hp ↦ by
              have h := hdeg_le p hp
              interval_cases (unitNeighbors P p).card <;> decide
          _ = P.card * 1 := by simp
          _ = 3 := by omega
      rw [hPcard, hn3]
      omega
    · by_cases hmin : ∀ c ∈ P, 3 ≤ (unitNeighbors P c).card
      · exact sum_choose_unitNeighbor_card_bound_of_min_deg_three (by omega) hmin
      · push Not at hmin
        obtain ⟨u, hu, hdu⟩ := hmin
        have hP'_card : (P.erase u).card = n - 1 := by
          rw [Finset.card_erase_of_mem hu, hPcard]
        have hrec := ih (n - 1) (by omega) (by omega) (P.erase u) hP'_card
        have hsum_deg := sum_unitNeighbors_card_erase hu
        have hsum_ch := sum_choose_unitNeighbors_card_erase hu
        rw [hP'_card] at hrec
        rw [hPcard] at hsum_ch ⊢
        have hstep :
            (unitNeighbors P u).card.choose 2 +
              (unitNeighbors P u).card * (n - 2) + 4 * (unitNeighbors P u).card ≤
                2 * n + 10 := by
          interval_cases (unitNeighbors P u).card
          · norm_num
          · norm_num; omega
          · norm_num; omega
        have hrhs : (n - 1) ^ 2 + 11 * (n - 1) + (2 * n + 10) = n ^ 2 + 11 * n := by
          zify [show 1 ≤ n by omega]
          ring
        omega

end PointSetInduction

section GraphAndConvexBound

/-- **Ágoston–Pálvölgyi degree-sum inequality for planar unit-distance graphs**: every finite simple
graph `G` on `V` with `3 ≤ Fintype.card V` that is unit-distance realizable in
`EuclideanSpace ℝ (Fin 2)` satisfies
`∑ x : V, (G.degree x).choose 2 + 4 * G.edgeSet.ncard + 24 ≤
  Fintype.card V ^ 2 + 11 * Fintype.card V`. -/
theorem sum_choose_degree_bound_of_isUnitDistRealizable {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2))) (hn : 3 ≤ Fintype.card V) :
    ∑ x : V, (G.degree x).choose 2 + 4 * G.edgeSet.ncard + 24 ≤
      Fintype.card V ^ 2 + 11 * Fintype.card V := by
  classical
  obtain ⟨emb⟩ := hG
  let φ : V ↪ ℂ := emb.p.trans euclidPlaneToComplex.toEquiv.toEmbedding
  let P : Finset ℂ := Finset.univ.image φ
  have hPcard : P.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ φ.injective, Finset.card_univ]
  have hdeg_le : ∀ x : V, G.degree x ≤ (unitNeighbors P (φ x)).card := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : (G.neighborFinset x).image φ ⊆ unitNeighbors P (φ x) := by
      intro q hq
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
      refine mem_unitNeighbors.mpr
        ⟨Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩, ?_⟩
      have hadj : G.Adj x y := (G.mem_neighborFinset x y).mp hy
      have hdist : dist (emb.p y) (emb.p x) = 1 := emb.unit_dist hadj.symm
      simpa [φ] using hdist
    calc (G.neighborFinset x).card
        = ((G.neighborFinset x).image φ).card :=
          (Finset.card_image_of_injective _ φ.injective).symm
      _ ≤ (unitNeighbors P (φ x)).card := Finset.card_le_card hsub
  have hsum_deg :
      ∑ x : V, G.degree x ≤ ∑ p ∈ P, (unitNeighbors P p).card := by
    rw [Finset.sum_image (f := fun p ↦ (unitNeighbors P p).card)
      (fun a _ b _ h ↦ φ.injective h)]
    exact Finset.sum_le_sum fun x _ ↦ hdeg_le x
  have hsum_ch :
      ∑ x : V, (G.degree x).choose 2 ≤ ∑ p ∈ P, (unitNeighbors P p).card.choose 2 := by
    rw [Finset.sum_image (f := fun p ↦ (unitNeighbors P p).card.choose 2)
      (fun a _ b _ h ↦ φ.injective h)]
    exact Finset.sum_le_sum fun x _ ↦ Nat.choose_le_choose 2 (hdeg_le x)
  have hhand : ∑ x : V, G.degree x = 2 * G.edgeSet.ncard := by
    rw [← SimpleGraph.coe_edgeFinset G, Set.ncard_coe_finset]
    exact G.sum_degrees_eq_twice_card_edges
  have hbound := sum_choose_unitNeighbor_card_bound P (hPcard.symm ▸ hn)
  rw [hPcard] at hbound
  omega

private lemma two_mul_choose_two_int (k : ℕ) :
    2 * ((k.choose 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  have hnat : 2 * k.choose 2 = k * (k - 1) := by
    have heven : Even (k * (k - 1)) := Nat.even_mul_pred_self k
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)
  cases hk : k with
  | zero => simp
  | succ m =>
    have hnat' : 2 * (m + 1).choose 2 = (m + 1) * m := by simpa [hk] using hnat
    have hcast : ((2 * (m + 1).choose 2 : ℕ) : ℤ) = (((m + 1) * m : ℕ) : ℤ) :=
      congrArg Nat.cast hnat'
    push_cast at hcast ⊢
    linarith

/-- Discrete convexity lower bound for binomial degree sums: for any finite type `V` with
`1 ≤ Fintype.card V` and any `d : V → ℕ` with sum `S = ∑ x : V, d x`, setting `v = Fintype.card V`,
`q = S / v`, and `m = S % v`, we have
`(v - m) * q.choose 2 + m * (q + 1).choose 2 ≤ ∑ x : V, (d x).choose 2`. -/
theorem balanced_choose_two_le_sum_choose_two {V : Type*} [Fintype V]
    (hV : 1 ≤ Fintype.card V) (d : V → ℕ) :
    let v := Fintype.card V
    let S := ∑ x : V, d x
    (v - S % v) * (S / v).choose 2 + (S % v) * (S / v + 1).choose 2 ≤
      ∑ x : V, (d x).choose 2 := by
  intro v S
  set q := S / v
  set m := S % v
  have hm_lt : m < v := Nat.mod_lt S (by omega)
  have hdiv : v * q + m = S := Nat.div_add_mod S v
  have hpascal : (q + 1).choose 2 = q.choose 2 + q := by
    simpa [add_comm] using Nat.choose_succ_succ q 1
  have hbal : (v - m) * q.choose 2 + m * (q + 1).choose 2 = v * q.choose 2 + m * q := by
    rw [hpascal, left_distrib, ← add_assoc, ← right_distrib, Nat.sub_add_cancel hm_lt.le]
  rw [hbal]
  have hterm_int :
      ∀ x : V,
        ((q.choose 2 : ℕ) : ℤ) + (q : ℤ) * ((d x : ℤ) - (q : ℤ)) ≤
          (((d x).choose 2 : ℕ) : ℤ) := by
    intro x
    have h2 := two_mul_choose_two_int (d x)
    have h2q := two_mul_choose_two_int q
    have hconsec : (0 : ℤ) ≤ ((d x : ℤ) - (q : ℤ)) * ((d x : ℤ) - (q : ℤ) - 1) := by
      rcases le_or_gt (q : ℤ) (d x : ℤ) with hle | hgt
      · rcases eq_or_lt_of_le hle with heq | hlt
        · rw [← heq]; norm_num
        · have h1 : (0 : ℤ) ≤ (d x : ℤ) - (q : ℤ) - 1 := by omega
          nlinarith
      · have h1 : (d x : ℤ) - (q : ℤ) < 0 := by omega
        have h2' : (d x : ℤ) - (q : ℤ) - 1 < 0 := by omega
        nlinarith
    nlinarith [h2, h2q, hconsec]
  have hsum_int :
      ∑ x : V, (((q.choose 2 : ℕ) : ℤ) + (q : ℤ) * ((d x : ℤ) - (q : ℤ))) ≤
        ∑ x : V, (((d x).choose 2 : ℕ) : ℤ) :=
    Finset.sum_le_sum fun x _ ↦ hterm_int x
  have hlhs_int :
      ∑ x : V, (((q.choose 2 : ℕ) : ℤ) + (q : ℤ) * ((d x : ℤ) - (q : ℤ))) =
        ((v * q.choose 2 + m * q : ℕ) : ℤ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hS_int : (∑ x : V, (d x : ℤ)) = (v : ℤ) * (q : ℤ) + (m : ℤ) := by
      have hcast : ((∑ x : V, d x : ℕ) : ℤ) = ((v * q + m : ℕ) : ℤ) :=
        congrArg Nat.cast hdiv.symm
      push_cast at hcast
      exact hcast
    change (v : ℤ) * ((q.choose 2 : ℕ) : ℤ) + (q : ℤ) * ((∑ x : V, (d x : ℤ)) - (v : ℤ) * (q : ℤ)) =
      ((v * q.choose 2 + m * q : ℕ) : ℤ)
    rw [hS_int]
    push_cast
    ring
  rw [hlhs_int] at hsum_int
  have hcast_rhs : (∑ x : V, (((d x).choose 2 : ℕ) : ℤ)) = ((∑ x : V, (d x).choose 2 : ℕ) : ℤ) := by
    simp
  rw [hcast_rhs] at hsum_int
  exact_mod_cast hsum_int

/-- **Ágoston–Pálvölgyi convex degree inequality** (unconditional proof under standard Lean axioms):
every finite simple graph `G` on `V` with `3 ≤ Nat.card V` that is unit-distance realizable in
`EuclideanSpace ℝ (Fin 2)` satisfies
`(v - m) * q.choose 2 + m * (q + 1).choose 2 + 4 * e + 24 ≤ v ^ 2 + 11 * v` where `v = Nat.card V`,
`e = G.edgeSet.ncard`, `q = 2 * e / v`, and `m = 2 * e % v`. -/
theorem agostonPalvolgyi_convex_degree_bound_proof {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2))) (hn : 3 ≤ Nat.card V) :
    (Nat.card V - 2 * G.edgeSet.ncard % Nat.card V) *
        ((2 * G.edgeSet.ncard / Nat.card V).choose 2) +
      (2 * G.edgeSet.ncard % Nat.card V) *
        ((2 * G.edgeSet.ncard / Nat.card V + 1).choose 2) +
      4 * G.edgeSet.ncard + 24 ≤ Nat.card V ^ 2 + 11 * Nat.card V := by
  cases nonempty_fintype V
  classical
  have hcard : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  rw [hcard] at hn ⊢
  have hdeg_bound := sum_choose_degree_bound_of_isUnitDistRealizable G hG hn
  have hconv := balanced_choose_two_le_sum_choose_two (V := V) (by omega) (fun x ↦ G.degree x)
  have hhand : ∑ x : V, G.degree x = 2 * G.edgeSet.ncard := by
    rw [← SimpleGraph.coe_edgeFinset G, Set.ncard_coe_finset]
    exact G.sum_degrees_eq_twice_card_edges
  dsimp only at hconv
  rw [hhand] at hconv
  omega

end GraphAndConvexBound

end SimpleGraph

end PaperLib
