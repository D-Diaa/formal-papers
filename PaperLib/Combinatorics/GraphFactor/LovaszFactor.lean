module

public import PaperLib.Combinatorics.GraphFactor.LovaszBlowup

import Mathlib.Tactic.FinCases

/-!
# Lovász's $(g, f)$-Factor Theorem, Tutte's $f$-Factor Theorem, and Witnesses

This module assembles the necessity criterion
(`PaperLib.Combinatorics.GraphFactor.LovaszOddComponents`) and the symmetric twin-copy blow-up
reduction (`PaperLib.Combinatorics.GraphFactor.LovaszBlowup`) to prove Lovász's general
$(g, f)$-factor characterization theorem in both bounded-capacity and
truncated-capacity forms (`SimpleGraph.hasGFFactor_iff_lovasz`,
`SimpleGraph.hasGFFactor_iff_forall_set_lovasz`, `SimpleGraph.hasGFFactor_iff_lovasz_min`,
`SimpleGraph.hasGFFactor_iff_forall_set_lovasz_min`), specializes to Tutte's $f$-factor and
$k$-factor theorems (`SimpleGraph.hasFFactor_iff_tutte`, `SimpleGraph.exists_isKFactor_iff_tutte`),
and provides nontrivial positive and negative witnesses on `Fin 3`.

## Main declarations

- `SimpleGraph.hasGFFactor_iff_lovasz`, `SimpleGraph.hasGFFactor_iff_forall_set_lovasz`:
  Lovász's $(g, f)$-factor theorem under $g(v) \le f(v) \le d_G(v)$ in `Finset` and `Set` forms.
- `SimpleGraph.hasGFFactor_iff_lovasz_min`, `SimpleGraph.hasGFFactor_iff_forall_set_lovasz_min`:
  Lovász's general $(g, f)$-factor theorem without assuming $f(v) \le d_G(v)$, using
  $\min(f(v), d_G(v))$.
- `SimpleGraph.hasFFactor_iff_tutte`, `SimpleGraph.exists_isKFactor_iff_tutte`: Tutte's $f$-factor
  and $k$-factor characterizations.
- `SimpleGraph.hasGFFactor_top_fin_three_witness`,
  `SimpleGraph.not_hasGFFactor_path_fin_three_witness`: concrete `[Nontrivial]` positive and
  negative witnesses on `Fin 3`.
-/

@[expose] public section

namespace SimpleGraph

section LovaszTheorem

variable {V : Type*}

private theorem finite_dart_aux [Finite V] (G : SimpleGraph V) : Finite G.Dart :=
  Finite.of_injective Dart.toProd Dart.toProd_injective

/-- **Lovász's `(g, f)`-factor theorem** (bounded-capacity `Finset` form): if `G` is a finite
locally finite simple graph and `g, f : V → ℕ` satisfy `g v ≤ f v ≤ G.degree v` for all `v`, then
`G` has a `(g, f)`-factor if and only if every pair of disjoint `S, T : Finset V` satisfies
`G.lovaszOddComponentsCard g f S T + G.orderedEdgeCount S T ≤
(∑ x ∈ S, f x) + ∑ y ∈ T, (G.degree y - g y)`. -/
theorem hasGFFactor_iff_lovasz [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {g f : V → ℕ}
    (hgf : ∀ v, g v ≤ f v) (hfd : ∀ v, f v ≤ G.degree v) :
    G.HasGFFactor g f ↔
      ∀ S T : Finset V, Disjoint S T →
        G.lovaszOddComponentsCard g f S T + G.orderedEdgeCount' S T ≤
          (∑ x ∈ S, f x) + ∑ y ∈ T, (G.degree y - g y) := by
  refine ⟨fun hGF _ _ hST ↦ hGF.lovaszOddComponentsCard_add_orderedEdgeCount_le hST, fun hcond ↦ ?_⟩
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Finite G.Dart := finite_dart_aux G
  have : Fintype (LovaszBlowupVert G g) := Fintype.ofFinite _
  let H := G.lovaszBlowupGraph g f
  by_cases hperf : H.maxMatchedOn Finset.univ = (Finset.univ : Finset (LovaszBlowupVert G g)).card
  · exact hasGFFactor_of_maxMatchedOn_lovaszBlowupGraph_eq hgf hfd hperf
  · exfalso
    have hlt : H.maxMatchedOn Finset.univ < (Finset.univ : Finset (LovaszBlowupVert G g)).card :=
      lt_of_le_of_ne (H.maxMatchedOn_le_card Finset.univ) hperf
    obtain ⟨S, T, hST, hpos, hviol⟩ := exists_disjoint_isTutteViolator_lovaszBlowupSet hlt
    change (lovaszBlowupSet G g (S : Set V) (T : Set V)).ncard <
      (((⊤ : H.Subgraph).deleteVerts
        (lovaszBlowupSet G g (S : Set V) (T : Set V))).coe.oddComponents).ncard at hviol
    have hcard := ncard_lovaszBlowupSet G g S T
    have hodd_le := oddComponents_lovaszBlowupSet_le hgf hfd hST hpos
    have hS_split : ∑ x ∈ S, G.degree x = (∑ x ∈ S, (G.degree x - f x)) + ∑ x ∈ S, f x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by have := hfd x; omega
    have hlov := hcond S T hST; omega

/-- **Lovász's `(g, f)`-factor theorem** (`Set` form on `[Finite V]`): equivalent characterization
quantifying over disjoint vertex sets `S, T : Set V`. -/
theorem hasGFFactor_iff_forall_set_lovasz [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {g f : V → ℕ} (hgf : ∀ v, g v ≤ f v) (hfd : ∀ v, f v ≤ G.degree v) :
    G.HasGFFactor g f ↔
      ∀ S T : Set V, Disjoint S T →
        G.lovaszOddComponentsCard g f S T + G.orderedEdgeCount' S T ≤
          (∑ x ∈ (Set.toFinite S).toFinset, f x) +
            ∑ y ∈ (Set.toFinite T).toFinset, (G.degree y - g y) := by
  rw [hasGFFactor_iff_lovasz hgf hfd]; constructor
  · intro h S T hST
    have hdisj : Disjoint (Set.toFinite S).toFinset (Set.toFinite T).toFinset := by
      simpa [Finset.disjoint_coe] using hST
    simpa [Set.Finite.coe_toFinset] using
      h (Set.toFinite S).toFinset (Set.toFinite T).toFinset hdisj
  · intro h S T hST
    have hS : (Set.toFinite (S : Set V)).toFinset = S := by ext; simp
    have hT : (Set.toFinite (T : Set V)).toFinset = T := by ext; simp
    simpa [hS, hT] using h (S : Set V) (T : Set V) (Finset.disjoint_coe.mpr hST)

/-- **Lovász's general `(g, f)`-factor theorem** (without assuming `f v ≤ G.degree v`), using
the truncated upper capacity `fun v ↦ min (f v) (G.degree v)`. -/
theorem hasGFFactor_iff_lovasz_min [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {g f : V → ℕ} (hgf : ∀ v, g v ≤ f v) :
    G.HasGFFactor g f ↔
      (∀ v, g v ≤ G.degree v) ∧
        ∀ S T : Finset V, Disjoint S T →
          G.lovaszOddComponentsCard g (fun v ↦ min (f v) (G.degree v)) S T +
              G.orderedEdgeCount' S T ≤
            (∑ x ∈ S, min (f x) (G.degree x)) + ∑ y ∈ T, (G.degree y - g y) := by
  constructor
  · intro hGF; refine ⟨fun v ↦ hGF.le_degree v, fun S T hST ↦ ?_⟩
    exact (hasGFFactor_min_degree_iff.mpr hGF).lovaszOddComponentsCard_add_orderedEdgeCount_le hST
  · rintro ⟨hgd, hcond⟩; rw [← hasGFFactor_min_degree_iff]
    exact (hasGFFactor_iff_lovasz (fun v ↦ le_min (hgf v) (hgd v))
      (fun v ↦ min_le_right _ _)).mpr hcond

/-- **Lovász's general `(g, f)`-factor theorem** (`Set` form on `[Finite V]`, without assuming
`f v ≤ G.degree v`). -/
theorem hasGFFactor_iff_forall_set_lovasz_min [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {g f : V → ℕ} (hgf : ∀ v, g v ≤ f v) :
    G.HasGFFactor g f ↔
      (∀ v, g v ≤ G.degree v) ∧
        ∀ S T : Set V, Disjoint S T →
          G.lovaszOddComponentsCard g (fun v ↦ min (f v) (G.degree v)) S T +
              G.orderedEdgeCount' S T ≤
            (∑ x ∈ (Set.toFinite S).toFinset, min (f x) (G.degree x)) +
              ∑ y ∈ (Set.toFinite T).toFinset, (G.degree y - g y) := by
  rw [hasGFFactor_iff_lovasz_min hgf]; refine and_congr_right fun _ ↦ ?_; constructor
  · intro h S T hST
    have hdisj : Disjoint (Set.toFinite S).toFinset (Set.toFinite T).toFinset := by
      simpa [Finset.disjoint_coe] using hST
    simpa [Set.Finite.coe_toFinset] using
      h (Set.toFinite S).toFinset (Set.toFinite T).toFinset hdisj
  · intro h S T hST
    have hS : (Set.toFinite (S : Set V)).toFinset = S := by ext; simp
    have hT : (Set.toFinite (T : Set V)).toFinset = T := by ext; simp
    simpa [hS, hT] using h (S : Set V) (T : Set V) (Finset.disjoint_coe.mpr hST)

end LovaszTheorem

section TutteFFactor

variable {V : Type*}

/-- **Tutte's `f`-factor theorem**: for a finite locally finite simple graph `G` and degree
function `f : V → ℕ` with `f v ≤ G.degree v` for all `v`, `G` admits an `f`-factor
(`G.HasGFFactor f f`) if and only if every pair of disjoint `S, T : Finset V` satisfies Lovász's
inequality for `(f, f)`. -/
theorem hasFFactor_iff_tutte [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {f : V → ℕ}
    (hfd : ∀ v, f v ≤ G.degree v) :
    G.HasGFFactor f f ↔
      ∀ S T : Finset V, Disjoint S T →
        G.lovaszOddComponentsCard f f S T + G.orderedEdgeCount' S T ≤
          (∑ x ∈ S, f x) + ∑ y ∈ T, (G.degree y - f y) :=
  hasGFFactor_iff_lovasz (fun _ ↦ le_rfl) hfd

/-- Specialization of Tutte's `f`-factor theorem to constant `k`-factors (`SimpleGraph.IsKFactor`).
-/
theorem exists_isKFactor_iff_tutte [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hkd : ∀ v, k ≤ G.degree v) :
    (∃ F : SimpleGraph V, G.IsKFactor F k) ↔
      ∀ S T : Finset V, Disjoint S T →
        G.lovaszOddComponentsCard (fun _ ↦ k) (fun _ ↦ k) S T + G.orderedEdgeCount' S T ≤
          k * S.card + ∑ y ∈ T, (G.degree y - k) := by
  have hbridge :
      (∃ F : SimpleGraph V, G.IsKFactor F k) ↔ G.HasGFFactor (fun _ ↦ k) (fun _ ↦ k) := by
    simp only [hasGFFactor_iff, isGFFactor_iff, isKFactor_iff]
    refine exists_congr fun F ↦ and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
    have hfin : (F.neighborSet v).Finite := Set.toFinite _
    exact ⟨fun henc ↦ by
        have hnc : (F.neighborSet v).ncard = k := by
          rw [Set.ncard_def, henc, ENat.toNat_natCast]
        omega,
      fun ⟨h1, h2⟩ ↦ by rw [← hfin.cast_ncard_eq, le_antisymm h2 h1]⟩
  rw [hbridge, hasFFactor_iff_tutte hkd]
  refine forall_congr' fun S ↦ forall_congr' fun T ↦ imp_congr_right fun _ ↦ ?_
  rw [Finset.sum_const, smul_eq_mul, mul_comm S.card k]

end TutteFFactor

section Witnesses

private theorem deleteVerts_top_coe_adj_aux {W : Type*} {H : SimpleGraph W} {U : Set W}
    {a b : ((⊤ : H.Subgraph).deleteVerts U).verts} :
    ((⊤ : H.Subgraph).deleteVerts U).coe.Adj a b ↔ H.Adj a.1 b.1 := by
  change ((⊤ : H.Subgraph).deleteVerts U).Adj a.1 b.1 ↔ H.Adj a.1 b.1
  rw [Subgraph.deleteVerts_adj]
  exact ⟨fun ⟨_, _, _, _, hadj⟩ ↦ hadj,
    fun hadj ↦ ⟨Set.mem_univ _, a.2.2, Set.mem_univ _, b.2.2, hadj⟩⟩

/-- Positive `[Nontrivial]` witness on `Fin 3`: the complete graph $K_3$ with `g = (1, 1, 2)` and
`f = (2, 2, 2)` admits a `(g, f)`-factor (witnessed by deleting the edge `{0, 1}`), and hence
satisfies Lovász's inequality for all disjoint `S, T`. -/
theorem hasGFFactor_top_fin_three_witness :
    let g : Fin 3 → ℕ := ![1, 1, 2]
    let f : Fin 3 → ℕ := fun _ ↦ 2
    (⊤ : SimpleGraph (Fin 3)).HasGFFactor g f ∧
      ∀ S T : Finset (Fin 3), Disjoint S T →
        (⊤ : SimpleGraph (Fin 3)).lovaszOddComponentsCard g f S T +
            (⊤ : SimpleGraph (Fin 3)).orderedEdgeCount' S T ≤
          (∑ x ∈ S, f x) + ∑ y ∈ T, ((⊤ : SimpleGraph (Fin 3)).degree y - g y) := by
  let g : Fin 3 → ℕ := ![1, 1, 2]; let f : Fin 3 → ℕ := fun _ ↦ 2
  let F : SimpleGraph (Fin 3) := SimpleGraph.fromRel (fun u v : Fin 3 ↦ u = 2 ∧ v ≠ 2)
  have hF_adj : ∀ u v : Fin 3, F.Adj u v ↔ (u = 2 ∧ v ≠ 2) ∨ (v = 2 ∧ u ≠ 2) := fun u v ↦ by
    simp only [F, SimpleGraph.fromRel_adj, ne_eq]
    exact ⟨fun ⟨_, h⟩ ↦ h,
      fun h ↦ h.elim (fun ⟨rfl, hne⟩ ↦ ⟨Ne.symm hne, Or.inl ⟨rfl, hne⟩⟩)
        (fun ⟨rfl, hne⟩ ↦ ⟨hne, Or.inr ⟨rfl, hne⟩⟩)⟩
  have hGF : (⊤ : SimpleGraph (Fin 3)).HasGFFactor g f := by
    refine ⟨F, isGFFactor_iff.mpr ⟨fun _ _ h ↦ h.ne, fun v ↦ ?_⟩⟩
    fin_cases v <;> dsimp
    · rw [show F.neighborSet 0 = {2} from by ext w; fin_cases w <;> simp [hF_adj],
        Set.ncard_singleton]; simp [g, f]
    · rw [show F.neighborSet 1 = {2} from by ext w; fin_cases w <;> simp [hF_adj],
        Set.ncard_singleton]; simp [g, f]
    · rw [show F.neighborSet 2 = {0, 1} from by ext w; fin_cases w <;> simp [hF_adj],
        Set.ncard_pair (by decide)]; simp [g, f]
  exact ⟨hGF, (hasGFFactor_iff_lovasz (fun v ↦ by fin_cases v <;> decide)
    (fun v ↦ by fin_cases v <;> decide)).mp hGF⟩

/-- Negative `[Nontrivial]` witness on `Fin 3`: the 3-vertex path `P₃` (`0 - 1 - 2`) with
`g = f = (1, 1, 1)` fails Lovász's condition at `S = {1}, T = ∅` (`q(S, T) = 2 > 1 = f(1)`) and
hence admits no `1`-factor. -/
theorem not_hasGFFactor_path_fin_three_witness :
    let P3 : SimpleGraph (Fin 3) :=
      SimpleGraph.fromRel (fun u v : Fin 3 ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2))
    let f : Fin 3 → ℕ := fun _ ↦ 1
    ¬ P3.HasGFFactor f f ∧
      (∑ x ∈ ({1} : Finset (Fin 3)), f x) + ∑ y ∈ (∅ : Finset (Fin 3)), (P3.degree y - f y) <
        P3.lovaszOddComponentsCard f f ({1} : Finset (Fin 3)) (∅ : Finset (Fin 3)) +
          P3.orderedEdgeCount' ({1} : Finset (Fin 3)) (∅ : Finset (Fin 3)) := by
  let P3 : SimpleGraph (Fin 3) :=
    SimpleGraph.fromRel (fun u v : Fin 3 ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2))
  let f : Fin 3 → ℕ := fun _ ↦ 1; let S : Finset (Fin 3) := {1}; let T : Finset (Fin 3) := ∅
  have hP3_adj : ∀ u v : Fin 3, P3.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (v = 0 ∧ u = 1) ∨ (v = 1 ∧ u = 2) := fun u v ↦ by
    simp only [P3, SimpleGraph.fromRel_adj]
    exact ⟨fun ⟨_, h⟩ ↦ by rcases h with h1 | h2 <;> tauto,
      fun h ↦ ⟨by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide,
        by tauto⟩⟩
  have hdeg : ∀ v : Fin 3, f v ≤ P3.degree v := fun v ↦ by
    rw [← P3.ncard_neighborSet v]; fin_cases v <;> dsimp
    · rw [show P3.neighborSet 0 = {1} from by ext w; fin_cases w <;> simp [hP3_adj],
        Set.ncard_singleton]
    · rw [show P3.neighborSet 1 = {0, 2} from by ext w; fin_cases w <;> simp [hP3_adj],
        Set.ncard_pair (by decide)]; decide
    · rw [show P3.neighborSet 2 = {1} from by ext w; fin_cases w <;> simp [hP3_adj],
        Set.ncard_singleton]
  let G1 := ((⊤ : P3.Subgraph).deleteVerts ((S : Set (Fin 3)) ∪ (T : Set (Fin 3)))).coe
  let v0 : ((⊤ : P3.Subgraph).deleteVerts ((S : Set (Fin 3)) ∪ (T : Set (Fin 3)))).verts :=
    ⟨0, ⟨Set.mem_univ _, by simp [S, T]⟩⟩
  let v2 : ((⊤ : P3.Subgraph).deleteVerts ((S : Set (Fin 3)) ∪ (T : Set (Fin 3)))).verts :=
    ⟨2, ⟨Set.mem_univ _, by simp [S, T]⟩⟩
  let C0 : G1.ConnectedComponent := G1.connectedComponentMk v0
  let C2 : G1.ConnectedComponent := G1.connectedComponentMk v2
  have hwalk_const : ∀ (u b : ((⊤ : P3.Subgraph).deleteVerts
      ((S : Set (Fin 3)) ∪ (T : Set (Fin 3)))).verts),
      u.1 ≠ 1 → G1.Walk u b → b.1 = u.1 := fun u b hu q ↦ by
    cases q with
    | nil => rfl
    | @cons a x _ hax _ =>
      have hadj := deleteVerts_top_coe_adj_aux.mp hax
      have hx1 : x.1 = 1 := by
        have h1 : x.1 = 1 ∨ u.1 = 1 := by
          rw [hP3_adj] at hadj; rcases hadj with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inr h
          · exact Or.inl h
        exact h1.resolve_right hu
      exact (x.2.2 (Or.inl (by simp [S, hx1]))).elim
  have hne_02 : C0 ≠ C2 := fun hEq ↦ by
    obtain ⟨p⟩ := ConnectedComponent.eq.mp hEq
    exact absurd (hwalk_const v0 v2 (by decide) p) (by decide)
  have hsupp0 : deletedCompVerts C0 = {0} := by
    ext x; rw [mem_deletedCompVerts_iff, Set.mem_singleton_iff]; constructor
    · rintro ⟨hxV, hxC⟩
      obtain ⟨p⟩ := ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff C0 _).mp hxC)
      exact (hwalk_const ⟨x, hxV⟩ v0 (fun h ↦ hxV.2 (Or.inl (Finset.mem_coe.mpr
        (Finset.mem_singleton.mpr h)))) p).symm
    · rintro rfl; exact ⟨v0.2, (ConnectedComponent.mem_supp_iff C0 v0).mpr rfl⟩
  have hsupp2 : deletedCompVerts C2 = {2} := by
    ext x; rw [mem_deletedCompVerts_iff, Set.mem_singleton_iff]; constructor
    · rintro ⟨hxV, hxC⟩
      obtain ⟨p⟩ := ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff C2 _).mp hxC)
      exact (hwalk_const ⟨x, hxV⟩ v2 (fun h ↦ hxV.2 (Or.inl (Finset.mem_coe.mpr
        (Finset.mem_singleton.mpr h)))) p).symm
    · rintro rfl; exact ⟨v2.2, (ConnectedComponent.mem_supp_iff C2 v2).mpr rfl⟩
  have hC0_odd : C0 ∈ P3.lovaszOddComponents f f S T := ⟨fun _ _ ↦ rfl, by
    have hfin : deletedCompFinset C0 = {0} := by
      rw [← Finset.coe_inj, coe_deletedCompFinset, hsupp0, Finset.coe_singleton]
    simp [hfin, f, T]⟩
  have hC2_odd : C2 ∈ P3.lovaszOddComponents f f S T := ⟨fun _ _ ↦ rfl, by
    have hfin : deletedCompFinset C2 = {2} := by
      rw [← Finset.coe_inj, coe_deletedCompFinset, hsupp2, Finset.coe_singleton]
    simp [hfin, f, T]⟩
  have hq_ge2 : 2 ≤ P3.lovaszOddComponentsCard f f S T := by
    have hsub : ({C0, C2} : Set G1.ConnectedComponent) ⊆ P3.lovaszOddComponents f f S T := by
      rintro C (rfl | rfl) <;> assumption
    have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_pair hne_02] at hcard
  have hlhs : (∑ x ∈ S, f x) + ∑ y ∈ T, (P3.degree y - f y) = 1 := by simp [S, T, f]
  have hineq : (∑ x ∈ S, f x) + ∑ y ∈ T, (P3.degree y - f y) <
      P3.lovaszOddComponentsCard f f S T + P3.orderedEdgeCount' S T := by omega
  refine ⟨fun hGF ↦ ?_, hineq⟩
  have hle := (hasGFFactor_iff_lovasz (fun _ ↦ le_rfl) hdeg).mp hGF S T (by simp [S, T])
  omega

end Witnesses

end SimpleGraph
