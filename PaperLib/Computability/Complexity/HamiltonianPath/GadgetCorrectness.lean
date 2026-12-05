module

public import PaperLib.Computability.Complexity.HamiltonianPath.MaxDegreeSubgraph
public import PaperLib.Computability.Complexity.HamiltonianPath.PortOrdering
public import PaperLib.Computability.Complexity.IndependentSet

import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Tactic.FinCases

/-!
# Garey–Johnson Cover-Testing Gadget Construction and Faithfulness

Defines Garey and Johnson's (1979, Theorem 3.4) cover-testing reduction map
`Computability.independentSetToHamiltonianPath` from Independent Set instances to finite simple
graphs, proves its exact arithmetic adjacency characterization
(`Computability.independentSetToHamiltonianPath_adj_iff`) without exposing internal gadget vertex
types, and establishes exact language membership faithfulness
(`Computability.independentSetToHamiltonianPath_mem_iff`) under standard Lean axioms.

## Main declarations

- `Computability.independentSetToHamiltonianPath`,
  `Computability.independentSetToHamiltonianPath_card`,
  `Computability.independentSetToHamiltonianPath_adj_iff`,
  `Computability.independentSetToHamiltonianPath_mem_iff`.
-/

public section

namespace Computability

/-! ### Section 1: Vertex-Cover Duality, Edge Enumeration, and Cover-Testing Graph -/

private lemma mem_independentSetLanguage_iff_exists_vertexCover
    {I : IndependentSetInstance} (hk : I.2 ≤ I.1.1) : I ∈ independentSetLanguage ↔
      ∃ C : Finset (Fin I.1.1),
        C.card = I.1.1 - I.2 ∧ SimpleGraph.IsVertexCover I.1.2 (C : Set (Fin I.1.1)) := by
  classical
  rw [mem_independentSetLanguage_iff]
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨Finset.univ \ s,
    by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hs.card_eq],
    by rw [← SimpleGraph.isIndepSet_compl_iff_isVertexCover, Finset.coe_sdiff, Finset.coe_univ,
      ← Set.compl_eq_univ_sdiff, compl_compl]
       exact hs.isIndepSet⟩,
    fun ⟨C, hcard, hcov⟩ ↦ ?_⟩
  have hle : C.card ≤ I.1.1 := by simpa [Fintype.card_fin] using C.card_le_univ
  refine ⟨Finset.univ \ C, ⟨?_, ?_⟩⟩
  · rw [Finset.coe_sdiff, Finset.coe_univ, ← Set.compl_eq_univ_sdiff]
    exact SimpleGraph.isIndepSet_compl_iff_isVertexCover.mpr hcov
  · rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]; omega

private lemma sum_indicator_nodup {α : Type*} [DecidableEq α] (a : α) (m : ℕ) :
    ∀ {L : List α}, L.Nodup → (L.map fun x ↦ if a = x then m else 0).sum = if a ∈ L then m else 0
  | [], _ => by simp
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons, List.mem_cons]
    by_cases hax : a = x
    · subst hax; have h0 : (xs.map fun y ↦ if a = y then m else 0).sum = 0 :=
        List.sum_eq_zero fun z hz ↦ by
          rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
          exact ite_eq_right_iff.mpr fun h ↦ (hnd.1 (h ▸ hy)).elim
      simp [h0]
    · simp [hax, sum_indicator_nodup a m hnd.2]

private lemma flatMap_finRange_getElem {α β : Type*} (L : List α) (f : α → List β) :
    ((List.finRange L.length).flatMap fun r ↦ f L[r.1]) = L.flatMap f := by
  have hfr : (List.finRange L.length).map (fun r ↦ L[r.1]) = L :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  conv_rhs => rw [← hfr]; rw [List.flatMap_map]

private lemma sum_map_add {α : Type*} (L : List α) (f g : α → ℕ) :
    (L.map fun x ↦ f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with | nil => simp | cons _ _ ih => simp [ih]; omega

private lemma sum_flatMap {α β : Type*} (L : List α) (f : α → List β) (g : β → ℕ) :
    ((L.flatMap f).map g).sum = (L.map fun x ↦ ((f x).map g).sum).sum := by
  induction L with | nil => simp | cons _ _ ih => simp [ih]

private lemma head?_incList_eq_some_iff (G : SimpleGraph.FinGraph) (v : Fin G.1)
    (p : FinGraphEdgeIdx G × Fin 2) : (finGraphIncList G v).head? = some p ↔
      finGraphPortVertex G p.1 p.2 = v ∧ IsFirstFinGraphPort G p.1 p.2 := by
  have hpw := pairwise_finGraphPortNum_incList G v; cases hL : finGraphIncList G v with
  | nil => simp only [List.head?_nil, reduceCtorEq, false_iff, not_and]; intro hv
           have hm := mem_finGraphIncList_iff.mpr hv; rw [hL] at hm; cases hm
  | cons a tl =>
    rw [hL, List.pairwise_cons] at hpw; have ha : finGraphPortVertex G a.1 a.2 = v :=
      mem_finGraphIncList_iff.mp (hL ▸ List.mem_cons_self)
    simp only [List.head?_cons, Option.some.injEq]; refine ⟨?_, fun ⟨hv, hfirst⟩ ↦ ?_⟩
    · rintro rfl; refine ⟨ha, fun idx' side' hlt hveq ↦ ?_⟩
      rcases List.mem_cons.mp
          (hL ▸ (mem_finGraphIncList_iff (p := (idx', side'))).mpr (hveq.trans ha))
        with h1 | htl
      · cases h1; change idx'.1 * 2 + side'.1 < idx'.1 * 2 + side'.1 at hlt; omega
      · have h1 := hpw.1 (idx', side') htl
        change a.1 * 2 + a.2.1 < idx'.1 * 2 + side'.1 at h1
        change idx'.1 * 2 + side'.1 < a.1 * 2 + a.2.1 at hlt; omega
    · rcases List.mem_cons.mp (hL ▸ mem_finGraphIncList_iff.mpr hv) with rfl | htl
      · rfl
      · exact (hfirst a.1 a.2 (hpw.1 p htl) (ha.trans hv.symm)).elim

private lemma getLast?_incList_eq_some_iff (G : SimpleGraph.FinGraph) (v : Fin G.1)
    (p : FinGraphEdgeIdx G × Fin 2) : (finGraphIncList G v).getLast? = some p ↔
      finGraphPortVertex G p.1 p.2 = v ∧ IsLastFinGraphPort G p.1 p.2 := by
  refine ⟨fun hl ↦ ?_, fun ⟨hv, hlast⟩ ↦ ?_⟩
  · have hmem := List.mem_of_getLast? hl; have hv := mem_finGraphIncList_iff.mp hmem
    have hne := List.ne_nil_of_mem hmem; have hlast : (finGraphIncList G v).getLast hne = p :=
      Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hl)
    have hpw := pairwise_finGraphPortNum_incList G v
    rw [← List.dropLast_append_getLast hne, hlast, List.pairwise_append] at hpw
    refine ⟨hv, fun idx' side' hlt hveq ↦ ?_⟩
    have hm2 : (idx', side') ∈ (finGraphIncList G v).dropLast ++ [p] := by
      rw [← hlast, List.dropLast_append_getLast hne]
      exact (mem_finGraphIncList_iff (p := (idx', side'))).mpr (hveq.trans hv)
    rcases List.mem_append.mp hm2 with hdl | hsing
    · have h1 := hpw.2.2 (idx', side') hdl p (List.mem_singleton.mpr rfl)
      change idx'.1 * 2 + side'.1 < p.1.1 * 2 + p.2.1 at h1
      change p.1.1 * 2 + p.2.1 < idx'.1 * 2 + side'.1 at hlt; omega
    · rw [List.mem_singleton] at hsing; cases hsing
      change idx'.1 * 2 + side'.1 < idx'.1 * 2 + side'.1 at hlt; omega
  · have hmem := mem_finGraphIncList_iff.mpr hv; have hne := List.ne_nil_of_mem hmem
    rw [List.getLast?_eq_some_getLast hne]; congr 1; set q := (finGraphIncList G v).getLast hne
    have hqv : finGraphPortVertex G q.1 q.2 = v := mem_finGraphIncList_iff.mp (List.getLast_mem hne)
    have hpw := pairwise_finGraphPortNum_incList G v
    rw [← List.dropLast_append_getLast hne, List.pairwise_append] at hpw
    rcases List.mem_append.mp (by rwa [List.dropLast_append_getLast hne] :
        p ∈ (finGraphIncList G v).dropLast ++ [q]) with hdl | hsing
    · exact (hlast q.1 q.2 (hpw.2.2 p hdl q (List.mem_singleton.mpr rfl)) (hqv.trans hv.symm)).elim
    · exact (List.mem_singleton.mp hsing).symm

private lemma isNextPort_iff_adjacent_in_incList (G : SimpleGraph.FinGraph) (v : Fin G.1)
    (p₁ p₂ : FinGraphEdgeIdx G × Fin 2) (hv₁ : finGraphPortVertex G p₁.1 p₁.2 = v) :
    IsNextFinGraphPort G p₁.1 p₁.2 p₂.1 p₂.2 ↔
      ∃ (j : ℕ) (hj : j + 1 < (finGraphIncList G v).length),
        (finGraphIncList G v)[j] = p₁ ∧ (finGraphIncList G v)[j + 1] = p₂ := by
  refine ⟨?_, fun ⟨j, hj, heq₁, heq₂⟩ ↦ ?_⟩
  · rintro ⟨hlt, hv2, hmid⟩
    obtain ⟨j₁, hj₁, heq₁⟩ :=
      List.mem_iff_getElem.mp (mem_finGraphIncList_iff.mpr hv₁ : p₁ ∈ finGraphIncList G v)
    obtain ⟨j₂, hj₂, heq₂⟩ := List.mem_iff_getElem.mp
      (mem_finGraphIncList_iff.mpr (hv2.symm.trans hv₁) : p₂ ∈ finGraphIncList G v)
    have hjlt : j₁ < j₂ := (finGraphIncList_getElem_lt_iff hj₁ hj₂).mp (by rwa [heq₁, heq₂])
    have hsucc : j₁ + 1 = j₂ := by
      by_contra hne
      have hj1' : j₁ + 1 < (finGraphIncList G v).length := by omega
      let q := (finGraphIncList G v)[j₁ + 1]
      have hp1 := (finGraphIncList_getElem_lt_iff hj₁ hj1').mpr (by omega)
      have hp2 := (finGraphIncList_getElem_lt_iff hj1' hj₂).mpr (by omega)
      rw [heq₁] at hp1; rw [heq₂] at hp2
      exact hmid q.1 q.2 hp1 hp2 ((mem_finGraphIncList_iff.mp (List.getElem_mem _)).trans hv₁.symm)
    subst hsucc; exact ⟨j₁, hj₂, heq₁, heq₂⟩
  · have hj' : j < (finGraphIncList G v).length := by omega
    have hp := (finGraphIncList_getElem_lt_iff hj' hj).mpr (by omega)
    rw [heq₁, heq₂] at hp
    refine ⟨hp, hv₁.trans (heq₂ ▸ mem_finGraphIncList_iff.mp (List.getElem_mem hj)).symm,
      fun idx' side' hlt1 hlt2 hveq ↦ ?_⟩
    obtain ⟨j', hj', heq'⟩ := List.mem_iff_getElem.mp
      ((mem_finGraphIncList_iff (p := (idx', side'))).mpr (hveq.trans hv₁))
    have h1 := (finGraphIncList_getElem_lt_iff
      (by omega : j < (finGraphIncList G v).length) hj').mp (by rwa [heq₁, heq'])
    have h2 := (finGraphIncList_getElem_lt_iff hj' hj).mp (by rwa [heq', heq₂]); omega

private lemma not_isNextPort_same_idx (G : SimpleGraph.FinGraph) (idx : FinGraphEdgeIdx G)
    (s₁ s₂ : Fin 2) : ¬ IsNextFinGraphPort G idx s₁ idx s₂ := by
  rintro ⟨hlt, hveq, _⟩; have hadj := adj_finGraphPortVertex G idx; fin_cases s₁ <;> fin_cases s₂
  · change idx.1 * 2 + (0 : Fin 2).1 < idx.1 * 2 + (0 : Fin 2).1 at hlt; omega
  · exact G.2.loopless.irrefl _ (hveq ▸ hadj)
  · exact G.2.loopless.irrefl _ (hveq.symm ▸ hadj)
  · change idx.1 * 2 + (1 : Fin 2).1 < idx.1 * 2 + (1 : Fin 2).1 at hlt; omega

private inductive GJVertex (c E : ℕ) : Type
  | vStart | vEnd | sel : Fin (c + 1) → GJVertex c E | gad : Fin E → Fin 2 → Fin 6 → GJVertex c E
  deriving DecidableEq

private abbrev GJV (G : SimpleGraph.FinGraph) (c : ℕ) := GJVertex c (finGraphEdges G).length

private def gjVertexEquiv (c E : ℕ) : GJVertex c E ≃ Fin (2 + (c + 1) + 12 * E) where
  toFun
    | .vStart => ⟨0, by omega⟩ | .vEnd => ⟨1, by omega⟩ | .sel r => ⟨2 + r.1, by omega⟩
    | .gad idx side step => ⟨2 + (c + 1) + (idx.1 * 12 + side.1 * 6 + step.1), by omega⟩
  invFun k :=
    if h0 : k.1 = 0 then .vStart else if h1 : k.1 = 1 then .vEnd
    else if h2 : k.1 < 2 + (c + 1) then .sel ⟨k.1 - 2, by omega⟩
    else
      let off := k.1 - (2 + (c + 1))
      .gad ⟨off / 12, by omega⟩ ⟨(off % 12) / 6, by omega⟩ ⟨off % 6, by omega⟩
  left_inv x := by
    cases x with
    | vStart => simp | vEnd => simp
    | sel r =>
      rcases r with ⟨r, hr⟩; dsimp only
      simp only [show 2 + r ≠ 0 by omega, ↓reduceDIte, show 2 + r ≠ 1 by omega,
        show 2 + r < 2 + (c + 1) by omega, GJVertex.sel.injEq, Fin.mk.injEq]; omega
    | gad idx side step =>
      rcases idx with ⟨idx, _⟩; rcases side with ⟨side, _⟩; rcases step with ⟨step, _⟩
      dsimp only
      simp only [show 2 + (c + 1) + (idx * 12 + side * 6 + step) ≠ 0 by omega, ↓reduceDIte,
        show 2 + (c + 1) + (idx * 12 + side * 6 + step) ≠ 1 by omega,
        show ¬ (2 + (c + 1) + (idx * 12 + side * 6 + step) < 2 + (c + 1)) by omega,
        GJVertex.gad.injEq, Fin.mk.injEq]; exact ⟨by omega, by omega, by omega⟩
  right_inv k := by
    rcases k with ⟨k, hk⟩; dsimp only; split_ifs with h0 h1 h2 <;> ext <;> dsimp only <;> omega

@[instance_reducible]
private def gjFintype (c E : ℕ) : Fintype (GJVertex c E) :=
  Fintype.ofEquiv _ (gjVertexEquiv c E).symm

private lemma card_gjVertex (c E : ℕ) :
    @Fintype.card (GJVertex c E) (gjFintype c E) = 2 + (c + 1) + 12 * E :=
  (@Fintype.card_congr _ _ (gjFintype c E) _ (gjVertexEquiv c E)).trans (Fintype.card_fin _)

private noncomputable def gjDirAdj (G : SimpleGraph.FinGraph) (c : ℕ) : GJV G c → GJV G c → Prop
  | .vStart, .sel r => r.1 = 0 | .sel r, .vEnd => r.1 = c | .sel r₁, .sel r₂ => r₁.1 + 1 = r₂.1
  | .sel r, .gad idx side step => r.1 < c ∧ step.1 = 0 ∧ IsFirstFinGraphPort G idx side
  | .gad idx side step, .sel r => 0 < r.1 ∧ step.1 = 5 ∧ IsLastFinGraphPort G idx side
  | .gad idx₁ side₁ step₁, .gad idx₂ side₂ step₂ =>
    (idx₁ = idx₂ ∧ side₁ = side₂ ∧ step₁.1 + 1 = step₂.1) ∨
    (idx₁ = idx₂ ∧ side₁ ≠ side₂ ∧ ((step₁.1 = 0 ∧ step₂.1 = 2) ∨ (step₁.1 = 3 ∧ step₂.1 = 5))) ∨
    (step₁.1 = 5 ∧ step₂.1 = 0 ∧ IsNextFinGraphPort G idx₁ side₁ idx₂ side₂) | _, _ => False

private noncomputable def gjGraph (G : SimpleGraph.FinGraph) (c : ℕ) : SimpleGraph (GJV G c) where
  Adj x y := gjDirAdj G c x y ∨ gjDirAdj G c y x; symm.symm _ _ h := h.symm
  loopless.irrefl x h := by
    cases x with | gad _ _ _ => simp only [gjDirAdj] at h; omega | _ => simp [gjDirAdj] at h

private noncomputable def gjGraphFin (G : SimpleGraph.FinGraph) (c : ℕ) :
    SimpleGraph (Fin (2 + (c + 1) + 12 * (finGraphEdges G).length)) :=
  (gjGraph G c).comap (gjVertexEquiv c (finGraphEdges G).length).symm

private lemma gjGraphFin_mem_finGraphHamPathLanguage_iff (G : SimpleGraph.FinGraph) (c : ℕ) :
    (⟨2 + (c + 1) + 12 * (finGraphEdges G).length, gjGraphFin G c⟩ : SimpleGraph.FinGraph) ∈
      finGraphHamPathLanguage ↔ ∃ u v : GJV G c, ∃ p : (gjGraph G c).Walk u v, p.IsHamiltonian := by
  rw [mem_finGraphHamPathLanguage_iff, SimpleGraph.hasHamiltonianPath_def]
  dsimp only [gjGraphFin]
  let e := gjVertexEquiv c (finGraphEdges G).length
  let hiso : (gjGraph G c).comap e.symm ≃g gjGraph G c :=
    { toEquiv := e.symm, map_rel_iff' := Iff.rfl }
  exact ⟨fun ⟨u, v, p, hp⟩ ↦ ⟨hiso u, hiso v, p.map hiso.toHom, hp.map hiso.bijective⟩,
    fun ⟨u, v, p, hp⟩ ↦
      ⟨hiso.symm u, hiso.symm v, p.map hiso.symm.toHom, hp.map hiso.symm.bijective⟩⟩

/-- Garey and Johnson's polynomial-time reduction from Independent Set (`I = (G, k)`) to
undirected Hamiltonian Path, using vertex-cover duality (`c = n - k`) and 12-vertex edge
cover-testing gadgets. -/
noncomputable def independentSetToHamiltonianPath (I : IndependentSetInstance) :
    SimpleGraph.FinGraph :=
  let n := I.1.1; let k := I.2; let c := n - k; let E := (finGraphEdges I.1).length
  if k = 0 then triangleFinGraph else if n < k then ⟨2, ⊥⟩
  else if c = 0 then if E = 0 then triangleFinGraph else ⟨2, ⊥⟩
  else if E = 0 then triangleFinGraph else ⟨2 + (c + 1) + 12 * E, gjGraphFin I.1 c⟩

/-- Vertex count of `independentSetToHamiltonianPath I`. -/
lemma independentSetToHamiltonianPath_card (I : IndependentSetInstance) :
    (independentSetToHamiltonianPath I).1 =
      let n := I.1.1; let k := I.2; let c := n - k; let E := (finGraphEdges I.1).length
      if k = 0 then 3 else if n < k then 2
      else if c = 0 then if E = 0 then 3 else 2
      else if E = 0 then 3 else 2 + (c + 1) + 12 * E := by
  dsimp only [independentSetToHamiltonianPath]
  split_ifs <;> rfl

private noncomputable def gjDirArith (G : SimpleGraph.FinGraph) (c x y : ℕ) : Prop :=
  let base := 2 + (c + 1)
  (x = 0 ∧ y = 2) ∨
  (x = 2 + c ∧ y = 1) ∨
  (∃ r : ℕ, r < c ∧ x = 2 + r ∧ y = 2 + (r + 1)) ∨
  (∃ (r : ℕ) (idx : FinGraphEdgeIdx G) (side : Fin 2),
    r < c ∧ x = 2 + r ∧ y = base + idx.1 * 12 + side.1 * 6 ∧
      IsFirstFinGraphPort G idx side) ∨
  (∃ (r : ℕ) (idx : FinGraphEdgeIdx G) (side : Fin 2),
    0 < r ∧ r ≤ c ∧ x = base + idx.1 * 12 + side.1 * 6 + 5 ∧ y = 2 + r ∧
      IsLastFinGraphPort G idx side) ∨
  (∃ (idx₁ idx₂ : FinGraphEdgeIdx G) (side₁ side₂ : Fin 2) (step₁ step₂ : Fin 6),
    x = base + idx₁.1 * 12 + side₁.1 * 6 + step₁.1 ∧
    y = base + idx₂.1 * 12 + side₂.1 * 6 + step₂.1 ∧
    ((idx₁ = idx₂ ∧ side₁ = side₂ ∧ step₁.1 + 1 = step₂.1) ∨
     (idx₁ = idx₂ ∧ side₁ ≠ side₂ ∧
       ((step₁.1 = 0 ∧ step₂.1 = 2) ∨ (step₁.1 = 3 ∧ step₂.1 = 5))) ∨
     (step₁.1 = 5 ∧ step₂.1 = 0 ∧ IsNextFinGraphPort G idx₁ side₁ idx₂ side₂)))

private lemma gjDirArith_equiv_iff (G : SimpleGraph.FinGraph) (c : ℕ) (vx vy : GJV G c) :
    gjDirArith G c ((gjVertexEquiv c (finGraphEdges G).length) vx).1
      ((gjVertexEquiv c (finGraphEdges G).length) vy).1 ↔ gjDirAdj G c vx vy := by
  dsimp only [gjVertexEquiv, gjDirArith]; simp only [Equiv.coe_fn_mk]
  cases vx with
  | vStart => cases vy with
    | vStart | vEnd => simp only [gjDirAdj, iff_false]; rintro (h | h | h | h | h | h) <;> omega
    | sel r =>
      obtain ⟨r, hr⟩ := r; simp only [gjDirAdj]
      exact ⟨by rintro (h | h | h | h | h | h) <;> omega, fun h ↦ Or.inl ⟨trivial, by omega⟩⟩
    | gad _ side step =>
      have := side.2; have := step.2; simp only [gjDirAdj, iff_false]
      rintro (h | h | h | h | h | h) <;> omega
  | vEnd => cases vy with
    | vStart | vEnd => simp only [gjDirAdj, iff_false]; rintro (h | h | h | h | h | h) <;> omega
    | sel r => obtain ⟨r, hr⟩ := r; simp only [gjDirAdj, iff_false]
               rintro (h | h | h | h | h | h) <;> omega
    | gad _ side step =>
      have := side.2; have := step.2; simp only [gjDirAdj, iff_false]
      rintro (h | h | h | h | h | h) <;> omega
  | sel r =>
    obtain ⟨r, hr⟩ := r; have hr_le : r ≤ c := Nat.lt_succ_iff.mp hr; cases vy with
    | vStart => simp only [gjDirAdj, iff_false]; rintro (h | h | h | h | h | h) <;> omega
    | vEnd =>
      simp only [gjDirAdj]
      exact ⟨by rintro (h | h | h | h | h | h) <;> omega,
        fun h ↦ Or.inr (Or.inl ⟨by omega, trivial⟩)⟩
    | sel r' =>
      obtain ⟨r', hr'⟩ := r'; have hr'_le : r' ≤ c := Nat.lt_succ_iff.mp hr'
      simp only [gjDirAdj]
      exact ⟨by rintro (h | h | h | h | h | h) <;> omega,
        fun h ↦ Or.inr (Or.inr (Or.inl ⟨r, by omega, rfl, by congr 1; omega⟩))⟩
    | gad idx side step =>
      have := side.2; have := step.2; simp only [gjDirAdj]
      refine ⟨?_, fun ⟨h1, h2, h3⟩ ↦ Or.inr (Or.inr (Or.inr (Or.inl ⟨r, idx, side, h1, rfl,
        by omega, h3⟩)))⟩
      rintro (h | h | h | ⟨r₀, idx₀, side₀, hr₀, h1, h2, hf⟩ | h | h) <;> try omega
      have := side₀.2; have hidx : idx₀ = idx := Fin.ext (by omega)
      have hside : side₀ = side := Fin.ext (by omega)
      subst hidx hside; exact ⟨by omega, by omega, hf⟩
  | gad idx side step =>
    have := side.2; have := step.2; cases vy with
    | vStart | vEnd => simp only [gjDirAdj, iff_false]; rintro (h | h | h | h | h | h) <;> omega
    | sel r =>
      obtain ⟨r, hr⟩ := r; have hr_le : r ≤ c := Nat.lt_succ_iff.mp hr; simp only [gjDirAdj]
      refine ⟨?_, fun ⟨h1, h2, h3⟩ ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, idx, side, h1,
        hr_le, by omega, rfl, h3⟩))))⟩
      rintro (h | h | h | h | ⟨r₀, idx₀, side₀, hr₀, _, h1, h2, hl⟩ | h) <;> try omega
      have := side₀.2; have hidx : idx₀ = idx := Fin.ext (by omega)
      have hside : side₀ = side := Fin.ext (by omega)
      subst hidx hside; exact ⟨by omega, by omega, hl⟩
    | gad idx' side' step' =>
      have := side'.2; have := step'.2; simp only [gjDirAdj]
      refine ⟨?_, fun h ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨idx, idx', side, side',
        step, step', by omega, by omega, h⟩))))⟩
      rintro (h | h | h | h | h | ⟨idx₁, idx₂, side₁, side₂, step₁, step₂, h1, h2, hrel⟩) <;>
        try omega
      have := side₁.2; have := side₂.2; have := step₁.2; have := step₂.2
      have hi1 : idx₁ = idx := Fin.ext (by omega); have hi2 : idx₂ = idx' := Fin.ext (by omega)
      have hs1 : side₁ = side := Fin.ext (by omega); have hs2 : side₂ = side' := Fin.ext (by omega)
      have ht1 : step₁ = step := Fin.ext (by omega); have ht2 : step₂ = step' := Fin.ext (by omega)
      subst hi1 hi2 hs1 hs2 ht1 ht2; exact hrel

/-- Exact arithmetic adjacency characterization of `independentSetToHamiltonianPath I`:
in the boundary cases `Adj u v` reduces to `u.1 ≠ v.1` or `False`, and in the cover-testing
regime (`0 < k`, `k ≤ n`, `0 < n - k`, `0 < E`) `Adj u v` holds iff `(u.1, v.1)` or `(v.1, u.1)`
is a directed edge among `0` (`v_start`), `1` (`v_end`), `2 + r` (`s_r`, `0 ≤ r ≤ c`), and
`2 + (c + 1) + idx * 12 + side * 6 + step` (`(idx, side, step)`). -/
theorem independentSetToHamiltonianPath_adj_iff (I : IndependentSetInstance)
    (u v : Fin (independentSetToHamiltonianPath I).1) :
    (independentSetToHamiltonianPath I).2.Adj u v ↔
      let n := I.1.1
      let k := I.2
      let c := n - k
      let E := (finGraphEdges I.1).length
      let base := 2 + (c + 1)
      let dirAdj : ℕ → ℕ → Prop := fun x y ↦
        (x = 0 ∧ y = 2) ∨
        (x = 2 + c ∧ y = 1) ∨
        (∃ r : ℕ, r < c ∧ x = 2 + r ∧ y = 2 + (r + 1)) ∨
        (∃ (r : ℕ) (idx : FinGraphEdgeIdx I.1) (side : Fin 2),
          r < c ∧ x = 2 + r ∧ y = base + idx.1 * 12 + side.1 * 6 ∧
            IsFirstFinGraphPort I.1 idx side) ∨
        (∃ (r : ℕ) (idx : FinGraphEdgeIdx I.1) (side : Fin 2),
          0 < r ∧ r ≤ c ∧ x = base + idx.1 * 12 + side.1 * 6 + 5 ∧ y = 2 + r ∧
            IsLastFinGraphPort I.1 idx side) ∨
        (∃ (idx₁ idx₂ : FinGraphEdgeIdx I.1) (side₁ side₂ : Fin 2) (step₁ step₂ : Fin 6),
          x = base + idx₁.1 * 12 + side₁.1 * 6 + step₁.1 ∧
          y = base + idx₂.1 * 12 + side₂.1 * 6 + step₂.1 ∧
          ((idx₁ = idx₂ ∧ side₁ = side₂ ∧ step₁.1 + 1 = step₂.1) ∨
           (idx₁ = idx₂ ∧ side₁ ≠ side₂ ∧
             ((step₁.1 = 0 ∧ step₂.1 = 2) ∨ (step₁.1 = 3 ∧ step₂.1 = 5))) ∨
           (step₁.1 = 5 ∧ step₂.1 = 0 ∧ IsNextFinGraphPort I.1 idx₁ side₁ idx₂ side₂)))
      if k = 0 then u.1 ≠ v.1
      else if n < k then False
      else if c = 0 then if E = 0 then u.1 ≠ v.1 else False
      else if E = 0 then u.1 ≠ v.1
      else dirAdj u.1 v.1 ∨ dirAdj v.1 u.1 := by
  have htri : ∀ (hG : independentSetToHamiltonianPath I = triangleFinGraph),
      ((independentSetToHamiltonianPath I).2.Adj u v ↔ u.1 ≠ v.1) := fun hG ↦ by
    revert u v; rw [hG]; intro u v; rcases u with ⟨u, _⟩; rcases v with ⟨v, _⟩
    change (⟨3, ⊤⟩ : SimpleGraph.FinGraph).2.Adj ⟨u, _⟩ ⟨v, _⟩ ↔ u ≠ v
    simp [Fin.ext_iff]
  have hbot : ∀ (hG : independentSetToHamiltonianPath I = ⟨2, ⊥⟩),
      ((independentSetToHamiltonianPath I).2.Adj u v ↔ False) := fun hG ↦ by
    revert u v; rw [hG]; intro u v; simp
  rcases I with ⟨G, k⟩; dsimp only
  by_cases hk0 : k = 0
  · subst hk0; simp only [↓reduceIte]; exact htri (by simp [independentSetToHamiltonianPath])
  · simp only [hk0, ↓reduceIte]
    by_cases hnk : G.1 < k
    · simp only [hnk, ↓reduceIte]; exact hbot (by simp [independentSetToHamiltonianPath, hk0, hnk])
    · simp only [hnk, ↓reduceIte]
      by_cases hc0 : G.1 - k = 0
      · simp only [hc0, ↓reduceIte]
        by_cases hE0 : (finGraphEdges G).length = 0
        · simp only [hE0, ↓reduceIte]
          exact htri (by simp [independentSetToHamiltonianPath, hk0, hnk, hc0, hE0])
        · simp only [hE0, ↓reduceIte]
          exact hbot (by simp [independentSetToHamiltonianPath, hk0, hnk, hc0, hE0])
      · simp only [hc0, ↓reduceIte]
        by_cases hE0 : (finGraphEdges G).length = 0
        · simp only [hE0, ↓reduceIte]
          exact htri (by simp [independentSetToHamiltonianPath, hk0, hnk, hc0, hE0])
        · simp only [hE0, ↓reduceIte]
          have hG : independentSetToHamiltonianPath (G, k) =
              ⟨2 + (G.1 - k + 1) + 12 * (finGraphEdges G).length, gjGraphFin G (G.1 - k)⟩ := by
            simp [independentSetToHamiltonianPath, hk0, hnk, hc0, hE0]
          clear htri hbot
          revert u v; rw [hG]; intro u v
          simp only [gjGraphFin, gjGraph, SimpleGraph.comap_adj]
          let e := gjVertexEquiv (G.1 - k) (finGraphEdges G).length
          have h1 :
              gjDirArith G (G.1 - k) u.1 v.1 ↔ gjDirAdj G (G.1 - k) (e.symm u) (e.symm v) := by
            simpa only [e, Equiv.apply_symm_apply] using
              gjDirArith_equiv_iff G (G.1 - k) (e.symm u) (e.symm v)
          have h2 :
              gjDirArith G (G.1 - k) v.1 u.1 ↔ gjDirAdj G (G.1 - k) (e.symm v) (e.symm u) := by
            simpa only [e, Equiv.apply_symm_apply] using
              gjDirArith_equiv_iff G (G.1 - k) (e.symm v) (e.symm u)
          exact or_congr h1.symm h2.symm

/-! ### Section 2: Forward Direction — Vertex Cover to Hamiltonian Path -/

private def otherSide (side : Fin 2) : Fin 2 := ⟨1 - side.1, by omega⟩

private lemma otherSide_ne (side : Fin 2) : otherSide side ≠ side := by fin_cases side <;> decide

private lemma otherSide_otherSide (side : Fin 2) : otherSide (otherSide side) = side := by
  fin_cases side <;> decide

private lemma gjGraph_adj_step_succ (G : SimpleGraph.FinGraph) (c : ℕ)
    (idx : FinGraphEdgeIdx G) (side : Fin 2) {s₁ s₂ : Fin 6} (h : s₁.1 + 1 = s₂.1) :
    (gjGraph G c).Adj (.gad idx side s₁) (.gad idx side s₂) := Or.inl (Or.inl ⟨rfl, rfl, h⟩)

private def gadgetWalkVerts (c : ℕ) {E : ℕ} (idx : Fin E) (side : Fin 2) (detour : Bool) :
    List (GJVertex c E) := let o := otherSide side
  if detour then
    [.gad idx side 0, .gad idx side 1, .gad idx side 2, .gad idx o 0, .gad idx o 1, .gad idx o 2,
     .gad idx o 3, .gad idx o 4, .gad idx o 5, .gad idx side 3, .gad idx side 4, .gad idx side 5]
  else [.gad idx side 0, .gad idx side 1, .gad idx side 2,
     .gad idx side 3, .gad idx side 4, .gad idx side 5]

private lemma gadgetWalkVerts_ne_nil (c : ℕ) {E : ℕ} (idx : Fin E) (side : Fin 2) (detour : Bool) :
    gadgetWalkVerts c idx side detour ≠ [] := by cases detour <;> simp [gadgetWalkVerts]

private lemma gadgetWalkVerts_head (c : ℕ) {E : ℕ} (idx : Fin E) (side : Fin 2) (detour : Bool) :
    (gadgetWalkVerts c idx side detour).head (gadgetWalkVerts_ne_nil c idx side detour) =
      .gad idx side 0 := by cases detour <;> rfl

private lemma gadgetWalkVerts_getLast (c : ℕ) {E : ℕ} (idx : Fin E) (side : Fin 2) (detour : Bool) :
    (gadgetWalkVerts c idx side detour).getLast (gadgetWalkVerts_ne_nil c idx side detour) =
      .gad idx side 5 := by cases detour <;> rfl

private lemma gadgetWalkVerts_length (c : ℕ) {E : ℕ} (idx : Fin E) (side : Fin 2) (detour : Bool) :
    (gadgetWalkVerts c idx side detour).length = if detour then 12 else 6 := by cases detour <;> rfl

private lemma gadgetWalkVerts_isChain (G : SimpleGraph.FinGraph) (c : ℕ)
    (idx : FinGraphEdgeIdx G) (side : Fin 2) (detour : Bool) :
    (gadgetWalkVerts c idx side detour).IsChain (gjGraph G c).Adj := by
  have hc02 : (gjGraph G c).Adj (.gad idx side 2) (.gad idx (otherSide side) 0) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, otherSide_ne side, Or.inl ⟨by decide, by decide⟩⟩))
  have hc35 : (gjGraph G c).Adj (.gad idx (otherSide side) 5) (.gad idx side 3) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, (otherSide_ne side).symm, Or.inr ⟨by decide, by decide⟩⟩))
  have hs := fun {s₁ s₂ : Fin 6} (h : s₁.1 + 1 = s₂.1) (s : Fin 2) ↦
    gjGraph_adj_step_succ G c idx s h
  cases detour
  · dsimp only [gadgetWalkVerts, Bool.false_eq_true, ↓reduceIte]
    exact .cons_cons (hs (by decide) _) (.cons_cons (hs (by decide) _)
      (.cons_cons (hs (by decide) _) (.cons_cons (hs (by decide) _)
      (.cons_cons (hs (by decide) _) (.singleton _)))))
  · dsimp only [gadgetWalkVerts, ↓reduceIte]
    exact .cons_cons (hs (by decide) _) (.cons_cons (hs (by decide) _) (.cons_cons hc02
      (.cons_cons (hs (by decide) _) (.cons_cons (hs (by decide) _) (.cons_cons (hs (by decide) _)
      (.cons_cons (hs (by decide) _) (.cons_cons (hs (by decide) _) (.cons_cons hc35
      (.cons_cons (hs (by decide) _) (.cons_cons (hs (by decide) _) (.singleton _)))))))))))

private noncomputable def vertexChainVerts (G : SimpleGraph.FinGraph) (c : ℕ)
    (C : Finset (Fin G.1)) (v : Fin G.1) : List (GJV G c) := by classical
  exact (finGraphIncList G v).flatMap fun p ↦
    gadgetWalkVerts c p.1 p.2 (decide (finGraphPortVertex G p.1 (otherSide p.2) ∉ C))

private lemma vertexChainVerts_isChain (G : SimpleGraph.FinGraph) (c : ℕ)
    (C : Finset (Fin G.1)) (v : Fin G.1) :
    (vertexChainVerts G c C v).IsChain (gjGraph G c).Adj := by classical
  dsimp only [vertexChainVerts]; refine List.isChain_flatMap_of_adj _
    (fun (p : FinGraphEdgeIdx G × Fin 2) ↦ gadgetWalkVerts_ne_nil c p.1 p.2 _)
    (fun (p : FinGraphEdgeIdx G × Fin 2) ↦ gadgetWalkVerts_isChain G c p.1 p.2 _)
    (fun (p₁ p₂ : FinGraphEdgeIdx G × Fin 2) ↦ IsNextFinGraphPort G p₁.1 p₁.2 p₂.1 p₂.2)
    (fun p₁ p₂ hnext ↦ by rw [gadgetWalkVerts_getLast, gadgetWalkVerts_head]
                          exact Or.inl (Or.inr (Or.inr ⟨by decide, by decide, hnext⟩))) ?_
  rw [List.isChain_iff_getElem]; intro j hj; rw [isNextPort_iff_adjacent_in_incList G v _ _
    (mem_finGraphIncList_iff.mp (List.getElem_mem (by omega)))]; exact ⟨j, hj, rfl, rfl⟩

private noncomputable def selectorBlockVerts (G : SimpleGraph.FinGraph) (c : ℕ)
    (C : Finset (Fin G.1)) (r : Fin (c + 1)) (v : Fin G.1) : List (GJV G c) :=
  .sel r :: vertexChainVerts G c C v

private lemma selectorBlockVerts_isChain_and_link (G : SimpleGraph.FinGraph) (c : ℕ)
    (C : Finset (Fin G.1)) (r : Fin (c + 1)) (hr : r.1 < c) (v : Fin G.1) :
    (selectorBlockVerts G c C r v).IsChain (gjGraph G c).Adj ∧
      (gjGraph G c).Adj ((selectorBlockVerts G c C r v).getLast (List.cons_ne_nil _ _))
        (.sel ⟨r.1 + 1, by omega⟩) := by classical
  dsimp only [selectorBlockVerts]; by_cases hch : vertexChainVerts G c C v = []
  · rw [hch]; exact ⟨.singleton _, Or.inl rfl⟩
  · cases hL : finGraphIncList G v with
    | nil => exact (hch (by simp [vertexChainVerts, hL])).elim
    | cons p₀ tl =>
      have hne_cons : p₀ :: tl ≠ [] := List.cons_ne_nil _ _
      have hhead : (vertexChainVerts G c C v).head hch = .gad p₀.1 p₀.2 0 := by
        simp only [vertexChainVerts, hL, List.flatMap_cons,
          List.head_append_of_ne_nil (gadgetWalkVerts_ne_nil c _ _ _), gadgetWalkVerts_head]
      have hlast : (vertexChainVerts G c C v).getLast hch =
          .gad ((p₀ :: tl).getLast hne_cons).1 ((p₀ :: tl).getLast hne_cons).2 5 := by
        simp only [vertexChainVerts, hL]
        rw [List.getLast_flatMap_of_ne_nil _ (fun p ↦ gadgetWalkVerts_ne_nil c p.1 p.2 _)
          hne_cons, gadgetWalkVerts_getLast]
      refine ⟨List.isChain_cons.mpr ⟨fun y hy ↦ ?_, vertexChainVerts_isChain G c C v⟩, ?_⟩
      · rw [List.head?_eq_some_head hch, Option.mem_some_iff] at hy; subst hy; rw [hhead]
        exact Or.inl ⟨hr, rfl, ((head?_incList_eq_some_iff G v p₀).mp (by simp [hL])).2⟩
      · rw [List.getLast_cons hch, hlast]
        exact Or.inl ⟨show 0 < r.1 + 1 by omega, rfl, ((getLast?_incList_eq_some_iff G v _).mp
          (by rw [hL]; exact List.getLast?_eq_some_getLast hne_cons)).2⟩

private noncomputable def fullWalkVerts (G : SimpleGraph.FinGraph) (c : ℕ)
    (C : Finset (Fin G.1)) (coverList : List (Fin G.1)) (hlen : coverList.length = c) :
    List (GJV G c) := [.vStart] ++ ((List.finRange c).flatMap fun r ↦
    selectorBlockVerts G c C ⟨r.1, by omega⟩ (coverList[r.1]'(by omega))) ++
    [.sel ⟨c, Nat.lt_succ_self c⟩, .vEnd]

private lemma fullWalkVerts_isChain (G : SimpleGraph.FinGraph) (c : ℕ) (hc : 0 < c)
    (C : Finset (Fin G.1)) (coverList : List (Fin G.1)) (hlen : coverList.length = c) :
    (fullWalkVerts G c C coverList hlen).IsChain (gjGraph G c).Adj := by
  let blk : Fin c → List (GJV G c) := fun r ↦
    selectorBlockVerts G c C ⟨r.1, by omega⟩ (coverList[r.1]'(by omega))
  have hblk_ne : ∀ r : Fin c, blk r ≠ [] := fun _ ↦ List.cons_ne_nil _ _
  have hblk_prop := fun r : Fin c ↦
    selectorBlockVerts_isChain_and_link G c C ⟨r.1, by omega⟩ r.2 (coverList[r.1]'(by omega))
  have hmid_chain : ((List.finRange c).flatMap blk).IsChain (gjGraph G c).Adj := by
    refine List.isChain_flatMap_of_adj blk hblk_ne (fun r ↦ (hblk_prop r).1)
      (fun r₁ r₂ ↦ r₁.1 + 1 = r₂.1) (fun r₁ r₂ hr12 ↦ ?_) ?_
    · rw [show (blk r₂).head (hblk_ne r₂) = .sel ⟨r₁.1 + 1, by omega⟩ from
        congrArg GJVertex.sel (Fin.ext hr12.symm)]; exact (hblk_prop r₁).2
    · rw [List.isChain_iff_getElem]; intro i hi; simp at hi ⊢
  have hmid_ne : (List.finRange c).flatMap blk ≠ [] := fun hnil ↦ by
    have hm : .sel ⟨0, by omega⟩ ∈ (List.finRange c).flatMap blk :=
      List.mem_flatMap.mpr ⟨⟨0, hc⟩, List.mem_finRange _, List.mem_cons_self⟩
    rw [hnil] at hm; cases hm
  have h1 : ([(.vStart : GJV G c)] ++ (List.finRange c).flatMap blk).IsChain (gjGraph G c).Adj := by
    refine List.isChain_append_of_getLast_head (.singleton _) hmid_chain
      (List.cons_ne_nil _ _) hmid_ne ?_
    have hhead : ((List.finRange c).flatMap blk).head hmid_ne = .sel ⟨0, by omega⟩ := by
      cases c with | zero => omega | succ m =>
        simp only [List.finRange_succ, List.flatMap_cons, blk, selectorBlockVerts,
          List.cons_append, List.head_cons]; rfl
    rw [List.getLast_singleton, hhead]; exact Or.inl rfl
  change ([(.vStart : GJV G c)] ++ (List.finRange c).flatMap blk ++
    [GJVertex.sel ⟨c, Nat.lt_succ_self c⟩, .vEnd]).IsChain _
  refine List.isChain_append_of_getLast_head h1 (.cons_cons (Or.inl rfl) (.singleton _))
    (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _) (List.cons_ne_nil _ _) ?_
  rw [List.getLast_append_of_ne_nil
      (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ []) ((List.finRange c).flatMap blk)),
    List.getLast_flatMap_of_ne_nil blk hblk_ne (List.ne_nil_of_length_pos (by simp [hc]))]
  · rw [show (List.finRange c).getLast (List.ne_nil_of_length_pos (by simp [hc])) =
        ⟨c - 1, by omega⟩ from by rw [List.getLast_eq_getElem]; ext; simp]
    have hlink_last := (hblk_prop ⟨c - 1, by omega⟩).2
    rwa [show (⟨(c - 1) + 1, by omega⟩ : Fin (c + 1)) = ⟨c, Nat.lt_succ_self c⟩ from
      Fin.ext (by dsimp only; omega)] at hlink_last
  · exact hmid_ne

private lemma exists_isHamiltonian_of_vertexCover (G : SimpleGraph.FinGraph) (c : ℕ) (hc : 0 < c)
    (C : Finset (Fin G.1)) (hcard : C.card = c)
    (hcov : SimpleGraph.IsVertexCover G.2 (C : Set (Fin G.1))) :
    ∃ u v : GJV G c, ∃ p : (gjGraph G c).Walk u v, p.IsHamiltonian := by classical
  let coverList := C.toList; have hlen : coverList.length = c := by simp [coverList, hcard]
  let L := fullWalkVerts G c C coverList hlen
  have hL_ne : L ≠ [] := List.append_ne_nil_of_left_ne_nil
    (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _) _
  have hL_all : ∀ x : GJV G c, x ∈ L := fun x ↦ by
    cases x with
    | vStart | vEnd => simp [L, fullWalkVerts]
    | sel r =>
      by_cases hrc : r.1 < c
      · dsimp only [L, fullWalkVerts]; simp only [List.mem_append, List.mem_flatMap,
          List.mem_finRange, true_and]; exact Or.inl (Or.inr ⟨⟨r.1, hrc⟩, List.mem_cons_self⟩)
      · have rfl_c : r = ⟨c, Nat.lt_succ_self c⟩ := by ext; dsimp only; omega
        subst rfl_c; simp [L, fullWalkVerts]
    | gad idx side step =>
      obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Fin 2, finGraphPortVertex G idx s₀ ∈ C :=
        (hcov (adj_finGraphPortVertex G idx)).elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)
      have hcov_s : ∀ s : Fin 2, finGraphPortVertex G idx s ∈ C → ∀ z ∈ gadgetWalkVerts c idx s
          (decide (finGraphPortVertex G idx (otherSide s) ∉ C)), z ∈ L := fun s hs z hz ↦ by
        obtain ⟨rw, hrw, hwr⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hs)
        rw [hlen] at hrw; dsimp only [L, fullWalkVerts, vertexChainVerts]
        simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        exact Or.inl (Or.inr ⟨⟨rw, hrw⟩, List.mem_cons_of_mem _
          (hwr ▸ List.mem_flatMap.mpr ⟨(idx, s), mem_finGraphIncList_iff.mpr rfl, hz⟩)⟩)
      have hside_or : side = s₀ ∨ side = otherSide s₀ := by
        fin_cases side <;> fin_cases s₀ <;> simp [otherSide]
      by_cases hother : finGraphPortVertex G idx (otherSide s₀) ∈ C
      · rcases hside_or with rfl | rfl
        · refine hcov_s side hs₀ _ ?_; fin_cases step <;> simp [gadgetWalkVerts, hother]
        · refine hcov_s (otherSide s₀) hother _ ?_
          fin_cases step <;> simp [gadgetWalkVerts, otherSide_otherSide, hs₀]
      · refine hcov_s s₀ hs₀ _ ?_
        rcases hside_or with rfl | rfl <;> fin_cases step <;> simp [gadgetWalkVerts, hother]
  have hL_len : L.length = 2 + (c + 1) + 12 * (finGraphEdges G).length := by
    let gLen : FinGraphEdgeIdx G × Fin 2 → ℕ := fun p ↦ if finGraphPortVertex G p.1 p.2 ∈ C then
        if finGraphPortVertex G p.1 (otherSide p.2) ∉ C then 12 else 6 else 0
    have hmap_cov :
        ((List.finRange c).flatMap fun r ↦ vertexChainVerts G c C (coverList[r.1]'(by omega))) =
        coverList.flatMap (vertexChainVerts G c C) := by
      rcases hlen with rfl
      exact flatMap_finRange_getElem coverList (vertexChainVerts G coverList.length C)
    have hvert_len : ∀ v : Fin G.1, (vertexChainVerts G c C v).length =
        ((finGraphAllPorts (finGraphEdges G).length).map fun p ↦
          if finGraphPortVertex G p.1 p.2 = v then
            if finGraphPortVertex G p.1 (otherSide p.2) ∉ C then 12 else 6 else 0).sum := by
      intro v; dsimp only [vertexChainVerts]
      have hinc_def : finGraphIncList G v =
          (finGraphAllPorts (finGraphEdges G).length).filter
            fun p ↦ decide (finGraphPortVertex G p.1 p.2 = v) := rfl
      rw [hinc_def, List.length_flatMap]
      induction finGraphAllPorts (finGraphEdges G).length with
      | nil => simp
      | cons p tl ih =>
        simp only [List.filter_cons]; by_cases hpv : finGraphPortVertex G p.1 p.2 = v
        · simp only [hpv, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
          rw [ih, gadgetWalkVerts_length]; congr 1
          by_cases hm : finGraphPortVertex G p.1 (otherSide p.2) ∈ C <;> simp [hm]
        · simp only [hpv, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_cons,
            List.sum_cons, zero_add]; exact ih
    have hflat_cover : ((List.finRange c).flatMap fun r ↦
          vertexChainVerts G c C (coverList[r.1]'(by omega))).length =
        ((finGraphAllPorts (finGraphEdges G).length).map gLen).sum := by
      rw [hmap_cov, List.length_flatMap]; simp_rw [hvert_len]
      induction finGraphAllPorts (finGraphEdges G).length with
      | nil => simp
      | cons p tl ih =>
        simp only [List.map_cons, List.sum_cons]; rw [sum_map_add, ih]; congr 1
        dsimp only [gLen, coverList]; rw [sum_indicator_nodup (finGraphPortVertex G p.1 p.2)
          (if finGraphPortVertex G p.1 (otherSide p.2) ∉ C then 12 else 6) (Finset.nodup_toList C)]
        simp only [Finset.mem_toList]
    have hall_sum : ((finGraphAllPorts (finGraphEdges G).length).map gLen).sum =
        12 * (finGraphEdges G).length := by
      have hall_def : finGraphAllPorts (finGraphEdges G).length =
          (List.finRange (finGraphEdges G).length).flatMap
            fun idx ↦ [(idx, (0 : Fin 2)), (idx, (1 : Fin 2))] := rfl
      rw [hall_def, sum_flatMap]
      have hterm : ∀ idx ∈ List.finRange (finGraphEdges G).length,
          ([(idx, (0 : Fin 2)), (idx, (1 : Fin 2))].map gLen).sum = 12 := fun idx _ ↦ by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, gLen,
          otherSide, show (⟨1 - (0 : Fin 2).1, by omega⟩ : Fin 2) = 1 from rfl,
          show (⟨1 - (1 : Fin 2).1, by omega⟩ : Fin 2) = 0 from rfl]
        rcases hcov (adj_finGraphPortVertex G idx) with h0 | h1 <;>
          by_cases h0' : finGraphPortVertex G idx 0 ∈ C <;>
          by_cases h1' : finGraphPortVertex G idx 1 ∈ C <;> simp_all
      calc ((List.finRange (finGraphEdges G).length).map fun idx ↦
              ([(idx, (0 : Fin 2)), (idx, (1 : Fin 2))].map gLen).sum).sum
          = ((List.finRange (finGraphEdges G).length).map fun _ ↦ 12).sum :=
              congrArg List.sum (List.map_congr_left hterm)
        _ = 12 * (finGraphEdges G).length := by simp [Nat.mul_comm]
    dsimp only [L, fullWalkVerts, selectorBlockVerts]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_flatMap,
      List.length_finRange, List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul,
      Nat.mul_one]; rw [List.length_flatMap] at hflat_cover; omega
  have hL_nodup : L.Nodup := by
    let _ := gjFintype c (finGraphEdges G).length
    have hdedup_len : L.dedup.length = L.length := by
      rw [← List.card_toFinset, (by ext x; simp [hL_all x] : L.toFinset = Finset.univ),
        Finset.card_univ, card_gjVertex, hL_len]
    exact List.dedup_eq_self.mp (List.Sublist.eq_of_length (List.dedup_sublist L) hdedup_len)
  let p := SimpleGraph.Walk.ofSupport L hL_ne (fullWalkVerts_isChain G c hc C coverList hlen)
  refine ⟨_, _, p, (SimpleGraph.Walk.IsPath.mk'
    (by rw [SimpleGraph.Walk.support_ofSupport]; exact hL_nodup)).isHamiltonian_of_mem fun x ↦ ?_⟩
  rw [SimpleGraph.Walk.support_ofSupport]; exact hL_all x

/-! ### Section 3: Converse Direction — Hamiltonian Path to Vertex Cover -/

private lemma adj_vStart_iff (G : SimpleGraph.FinGraph) (c : ℕ) (z : GJV G c) :
    (gjGraph G c).Adj .vStart z ↔ z = .sel ⟨0, Nat.zero_lt_succ c⟩ := by
  cases z; case sel r => simp only [gjGraph, gjDirAdj, or_false, GJVertex.sel.injEq, Fin.ext_iff]
  all_goals simp [gjGraph, gjDirAdj]

private lemma adj_vEnd_iff (G : SimpleGraph.FinGraph) (c : ℕ) (z : GJV G c) :
    (gjGraph G c).Adj .vEnd z ↔ z = .sel ⟨c, Nat.lt_succ_self c⟩ := by
  cases z
  case sel r => simp only [gjGraph, gjDirAdj, false_or, GJVertex.sel.injEq, Fin.ext_iff, eq_comm]
  all_goals simp [gjGraph, gjDirAdj]

private lemma adj_sel_cases (G : SimpleGraph.FinGraph) (c : ℕ) (r : Fin (c + 1))
    (z : GJV G c) (hadj : (gjGraph G c).Adj (.sel r) z) :
    z = .vStart ∨ z = .vEnd ∨ (∃ r' : Fin (c + 1), z = .sel r') ∨
    (∃ (idx : FinGraphEdgeIdx G) (side : Fin 2),
      r.1 < c ∧ IsFirstFinGraphPort G idx side ∧ z = .gad idx side 0) ∨
    (∃ (idx : FinGraphEdgeIdx G) (side : Fin 2),
      0 < r.1 ∧ IsLastFinGraphPort G idx side ∧ z = .gad idx side 5) := by
  cases z with
  | vStart => exact Or.inl rfl | vEnd => exact Or.inr (Or.inl rfl)
  | sel r' => exact Or.inr (Or.inr (Or.inl ⟨r', rfl⟩))
  | gad idx side step =>
    rcases hadj with h | h <;> simp only [gjDirAdj] at h
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨idx, side, h.1, h.2.2,
        congrArg (GJVertex.gad idx side) (Fin.ext (by omega))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨idx, side, h.1, h.2.2,
        congrArg (GJVertex.gad idx side) (Fin.ext (by omega))⟩)))

private def isGadOfIdx {c E : ℕ} (idx : Fin E) : GJVertex c E → Prop
  | .gad idx' _ _ => idx' = idx | _ => False

private def localGadAdj : Fin 2 × Fin 6 → Fin 2 × Fin 6 → Bool
  | (s₁, st₁), (s₂, st₂) => (s₁ == s₂ && (st₁.1 + 1 == st₂.1 || st₂.1 + 1 == st₁.1)) ||
    (s₁ != s₂ && ((st₁.1 == 0 && st₂.1 == 2) || (st₁.1 == 2 && st₂.1 == 0) ||
      (st₁.1 == 3 && st₂.1 == 5) || (st₁.1 == 5 && st₂.1 == 3)))

private lemma adj_gad_cases (G : SimpleGraph.FinGraph) (c : ℕ)
    (idx : FinGraphEdgeIdx G) (side : Fin 2) (step : Fin 6)
    (z : GJV G c) (hadj : (gjGraph G c).Adj (.gad idx side step) z) :
    (∃ (side' : Fin 2) (step' : Fin 6), z = .gad idx side' step' ∧
      localGadAdj (side, step) (side', step') = true) ∨
    (¬ isGadOfIdx idx z ∧ (step.1 = 0 ∨ step.1 = 5)) := by
  cases z with
  | vStart => simp [gjGraph, gjDirAdj] at hadj | vEnd => simp [gjGraph, gjDirAdj] at hadj
  | sel _ =>
    right; refine ⟨fun h ↦ h, ?_⟩; rcases hadj with h | h <;> simp [gjDirAdj] at h <;> omega
  | gad idx' side' step' =>
    rcases hadj with h | h <;> simp only [gjDirAdj] at h
    · rcases h with ⟨rfl, rfl, hst⟩ | ⟨rfl, hne, hcross⟩ | ⟨hst0, _, hnext⟩
      · exact Or.inl ⟨side, step', rfl, by simp [localGadAdj, hst]⟩
      · refine Or.inl ⟨side', step', rfl, ?_⟩
        simp only [localGadAdj, bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        right; rcases hcross with ⟨h0, h2⟩ | ⟨h3, h5⟩ <;> simp_all
      · refine Or.inr ⟨fun hidx ↦ ?_, Or.inr hst0⟩
        dsimp only [isGadOfIdx] at hidx; subst hidx
        exact not_isNextPort_same_idx G idx' side side' hnext
    · rcases h with ⟨rfl, rfl, hst⟩ | ⟨rfl, hne, hcross⟩ | ⟨_, hst0, hnext⟩
      · exact Or.inl ⟨side', step', rfl, by simp [localGadAdj, hst]⟩
      · refine Or.inl ⟨side', step', rfl, ?_⟩
        simp only [localGadAdj, bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        right; rcases hcross with ⟨h0, h2⟩ | ⟨h3, h5⟩ <;> simp_all [hne.symm]
      · refine Or.inr ⟨fun hidx ↦ ?_, Or.inl hst0⟩
        dsimp only [isGadOfIdx] at hidx; subst hidx
        exact not_isNextPort_same_idx G idx' side' side hnext

private lemma adj_gad_local_iff (G : SimpleGraph.FinGraph) (c : ℕ) (idx : FinGraphEdgeIdx G)
    (side : Fin 2) (st : Fin 6) (hst : st.1 ≠ 0 ∧ st.1 ≠ 5) (z : GJV G c) :
    (gjGraph G c).Adj (.gad idx side st) z ↔ ∃ (s' : Fin 2) (st' : Fin 6),
      z = .gad idx s' st' ∧ localGadAdj (side, st) (s', st') = true := by
  constructor
  · intro hadj; rcases adj_gad_cases G c idx side st z hadj with h | ⟨_, h05⟩
    · exact h
    · omega
  · rintro ⟨s', st', rfl, hloc⟩
    fin_cases side <;> fin_cases st <;> fin_cases s' <;> fin_cases st' <;>
      simp_all [localGadAdj, gjGraph, gjDirAdj]

private lemma exists_ham_from_vStart_to_vEnd (G : SimpleGraph.FinGraph) (c : ℕ)
    (h : ∃ u v : GJV G c, ∃ p : (gjGraph G c).Walk u v, p.IsHamiltonian) :
    ∃ p : (gjGraph G c).Walk .vStart .vEnd, p.IsHamiltonian := by classical
  let _ := gjFintype c (finGraphEdges G).length; rcases h with ⟨u, v, p, hp⟩
  have hplen : 2 ≤ p.length := by have := hp.length_eq; rw [card_gjVertex] at this; omega
  obtain ⟨i₀, hi₀v, hi₀le⟩ :=
    SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hp.mem_support .vStart)
  obtain ⟨i₁, hi₁v, hi₁le⟩ :=
    SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hp.mem_support .vEnd)
  have hi₀_end := SimpleGraph.Walk.eq_zero_or_eq_length_of_unique_neighbor hp.isPath
    (fun z hz ↦ (adj_vStart_iff G c z).mp hz) hi₀le hi₀v
  have hi₁_end := SimpleGraph.Walk.eq_zero_or_eq_length_of_unique_neighbor hp.isPath
    (fun z hz ↦ (adj_vEnd_iff G c z).mp hz) hi₁le hi₁v
  have hne_idx : i₀ ≠ i₁ := fun heq ↦ by
    subst heq; exact absurd (hi₀v.symm.trans hi₁v) (fun h ↦ by cases h)
  rcases hi₀_end with rfl | rfl <;> rcases hi₁_end with h1 | h1
  · exact (hne_idx h1.symm).elim
  · subst h1; have hu : u = .vStart := by simpa using hi₀v
    have hv : v = .vEnd := by simpa using hi₁v
    subst hu hv; exact ⟨p, hp⟩
  · subst h1; have hu : u = .vEnd := by simpa using hi₁v
    have hv : v = .vStart := by simpa using hi₀v
    subst hu hv; refine ⟨p.reverse, hp.isPath.reverse.isHamiltonian_of_mem fun x ↦ ?_⟩
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]; exact hp.mem_support x
  · exact (hne_idx h1.symm).elim

private def revStep (st : Fin 6) : Fin 6 := ⟨5 - st.1, by omega⟩

private def flipGadFn {c E : ℕ} (j₀ : Fin E) : GJVertex c E → GJVertex c E
  | .gad j s st => if j = j₀ then .gad j s (revStep st) else .gad j s st | x => x

private lemma flipGadFn_involutive {c E : ℕ} (j₀ : Fin E) :
    Function.Involutive (flipGadFn (c := c) j₀) := fun x ↦ by
  cases x; case gad j s st =>
    have := st.2; dsimp only [flipGadFn]; split_ifs with h <;> dsimp only
    · simp only [h, ↓reduceIte]
      exact congrArg (GJVertex.gad j₀ s) (Fin.ext (by dsimp [revStep]; omega))
    · simp only [h, ↓reduceIte]
  all_goals rfl

private def flipGad {c E : ℕ} (j₀ : Fin E) : GJVertex c E ≃ GJVertex c E :=
  ⟨flipGadFn j₀, flipGadFn j₀, flipGadFn_involutive j₀, flipGadFn_involutive j₀⟩

private structure LocalGadgetLaws {c E : ℕ} (H : SimpleGraph (GJVertex c E)) (idx : Fin E) : Prop
    where
  adj1 : ∀ s z, H.Adj (.gad idx s 1) z ↔ z = .gad idx s 0 ∨ z = .gad idx s 2
  adj4 : ∀ s z, H.Adj (.gad idx s 4) z ↔ z = .gad idx s 3 ∨ z = .gad idx s 5
  adj2 : ∀ s z, H.Adj (.gad idx s 2) z ↔
    z = .gad idx s 1 ∨ z = .gad idx s 3 ∨ z = .gad idx (otherSide s) 0
  adj3 : ∀ s z, H.Adj (.gad idx s 3) z ↔
    z = .gad idx s 2 ∨ z = .gad idx s 4 ∨ z = .gad idx (otherSide s) 5
  adj0 : ∀ s z, H.Adj (.gad idx s 0) z →
    z = .gad idx s 1 ∨ z = .gad idx (otherSide s) 2 ∨ ¬ isGadOfIdx idx z
  adj5 : ∀ s z, H.Adj (.gad idx s 5) z →
    z = .gad idx s 4 ∨ z = .gad idx (otherSide s) 3 ∨ ¬ isGadOfIdx idx z

private lemma gjGraph_localGadgetLaws (G : SimpleGraph.FinGraph) (c : ℕ) (idx : FinGraphEdgeIdx G) :
    LocalGadgetLaws (gjGraph G c) idx := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s z; rw [adj_gad_local_iff G c idx s 1 (by decide)]; constructor
    · rintro ⟨s', st', hz, h⟩; subst hz
      fin_cases s <;> fin_cases s' <;> fin_cases st' <;> simp [localGadAdj] at h ⊢
    · exact fun h ↦ h.elim (fun h ↦ ⟨s, 0, h, by simp [localGadAdj]⟩)
        (fun h ↦ ⟨s, 2, h, by simp [localGadAdj]⟩)
  · intro s z; rw [adj_gad_local_iff G c idx s 4 (by decide)]; constructor
    · rintro ⟨s', st', hz, h⟩; subst hz
      fin_cases s <;> fin_cases s' <;> fin_cases st' <;> simp [localGadAdj] at h ⊢
    · exact fun h ↦ h.elim (fun h ↦ ⟨s, 3, h, by simp [localGadAdj]⟩)
        (fun h ↦ ⟨s, 5, h, by simp [localGadAdj]⟩)
  · intro s z; rw [adj_gad_local_iff G c idx s 2 (by decide)]; constructor
    · rintro ⟨s', st', rfl, h⟩
      fin_cases s <;> fin_cases s' <;> fin_cases st' <;> simp [localGadAdj, otherSide] at h ⊢
    · rintro (rfl | rfl | rfl)
      · exact ⟨s, 1, rfl, by simp [localGadAdj]⟩
      · exact ⟨s, 3, rfl, by simp [localGadAdj]⟩
      · exact ⟨otherSide s, 0, rfl, by fin_cases s <;> decide⟩
  · intro s z; rw [adj_gad_local_iff G c idx s 3 (by decide)]; constructor
    · rintro ⟨s', st', rfl, h⟩
      fin_cases s <;> fin_cases s' <;> fin_cases st' <;> simp [localGadAdj, otherSide] at h ⊢
    · rintro (rfl | rfl | rfl)
      · exact ⟨s, 2, rfl, by simp [localGadAdj]⟩
      · exact ⟨s, 4, rfl, by simp [localGadAdj]⟩
      · exact ⟨otherSide s, 5, rfl, by fin_cases s <;> decide⟩
  · intro s z hadj; rcases adj_gad_cases G c idx s 0 z hadj with ⟨s', st', rfl, h⟩ | ⟨hnot, _⟩
    · fin_cases s <;> fin_cases s' <;> fin_cases st' <;> simp [localGadAdj, otherSide] at h ⊢
    · exact Or.inr (Or.inr hnot)
  · intro s z hadj; rcases adj_gad_cases G c idx s 5 z hadj with ⟨s', st', rfl, h⟩ | ⟨hnot, _⟩
    · fin_cases s <;> fin_cases s' <;> fin_cases st' <;> simp [localGadAdj, otherSide] at h ⊢
    · exact Or.inr (Or.inr hnot)

private lemma flipGad_apply_gad {c E : ℕ} (j₀ : Fin E) (s : Fin 2) (st : Fin 6) :
    flipGad (c := c) j₀ (.gad j₀ s st) = .gad j₀ s (revStep st) := by
  change flipGadFn j₀ (.gad j₀ s st) = _; simp [flipGadFn]

private lemma flipGad_symm_apply_gad {c E : ℕ} (j₀ : Fin E) (s : Fin 2) (st : Fin 6) :
    (flipGad (c := c) j₀).symm (.gad j₀ s st) = .gad j₀ s (revStep st) := by
  change flipGadFn j₀ (.gad j₀ s st) = _; simp [flipGadFn]

private lemma not_isGadOfIdx_flipGad {c E : ℕ} (j₀ : Fin E) (z : GJVertex c E) :
    ¬ isGadOfIdx j₀ (flipGad j₀ z) ↔ ¬ isGadOfIdx j₀ z := by
  cases z with
  | gad j s st =>
    change ¬ isGadOfIdx j₀ (flipGadFn j₀ (.gad j s st)) ↔ _
    dsimp [flipGadFn]; split_ifs with h <;> simp [isGadOfIdx, h]
  | _ => rfl

private lemma comap_flipGad_localGadgetLaws {c E : ℕ} (H : SimpleGraph (GJVertex c E))
    (j₀ : Fin E) (hL : LocalGadgetLaws H j₀) : LocalGadgetLaws (H.comap (flipGad j₀).symm) j₀ := by
  have hf := flipGad_symm_apply_gad (c := c) j₀; have hfg := flipGad_apply_gad (c := c) j₀
  have hr : revStep 0 = 5 ∧ revStep 1 = 4 ∧ revStep 2 = 3 ∧
      revStep 3 = 2 ∧ revStep 4 = 1 ∧ revStep 5 = 0 := by decide
  have hn : ∀ z : GJVertex c E, ¬ isGadOfIdx j₀ ((flipGad j₀).symm z) ↔ ¬ isGadOfIdx j₀ z :=
    fun z ↦ by change ¬ isGadOfIdx j₀ (flipGad j₀ z) ↔ _; exact not_isGadOfIdx_flipGad j₀ z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s z; simp only [SimpleGraph.comap_adj, hf, hr.2.1, hL.adj4, Equiv.symm_apply_eq, hfg, hr]
    tauto
  · intro s z; simp only [SimpleGraph.comap_adj, hf, hr.2.2.2.2.1, hL.adj1,
      Equiv.symm_apply_eq, hfg, hr]; tauto
  · intro s z; simp only [SimpleGraph.comap_adj, hf, hr.2.2.1, hL.adj3, Equiv.symm_apply_eq, hfg,
      hr]; tauto
  · intro s z; simp only [SimpleGraph.comap_adj, hf, hr.2.2.2.1, hL.adj2, Equiv.symm_apply_eq, hfg,
      hr]; tauto
  · intro s z hadj; simp only [SimpleGraph.comap_adj, hf, hr.1] at hadj
    have := hL.adj5 s _ hadj; simp only [Equiv.symm_apply_eq, hfg, hr, hn] at this; exact this
  · intro s z hadj; simp only [SimpleGraph.comap_adj, hf, hr.2.2.2.2.2] at hadj
    have := hL.adj0 s _ hadj; simp only [Equiv.symm_apply_eq, hfg, hr, hn] at this; exact this

private lemma gad_spine_012 {c E : ℕ} {H : SimpleGraph (GJVertex c E)}
    {p : H.Walk .vStart .vEnd} (hp : p.IsPath) {idx : Fin E} (hL : LocalGadgetLaws H idx)
    (side : Fin 2) {a : ℕ} (ha : a + 1 ≤ p.length)
    (h0 : p.getVert a = .gad idx side 0) (h1 : p.getVert (a + 1) = .gad idx side 1) :
    p.getVert (a + 2) = .gad idx side 2 :=
  SimpleGraph.Walk.deg2_step (x := .gad idx side 1) hp nofun nofun
    (fun z hz ↦ (hL.adj1 side z).mp hz) ha h1 (by simpa using h0)

private lemma gad_spine_345 {c E : ℕ} {H : SimpleGraph (GJVertex c E)}
    {p : H.Walk .vStart .vEnd} (hp : p.IsPath) {idx : Fin E} (hL : LocalGadgetLaws H idx)
    (side : Fin 2) {a : ℕ} (ha : a + 1 ≤ p.length)
    (h3 : p.getVert a = .gad idx side 3) (h4 : p.getVert (a + 1) = .gad idx side 4) :
    p.getVert (a + 2) = .gad idx side 5 :=
  SimpleGraph.Walk.deg2_step (x := .gad idx side 4) hp nofun nofun
    (fun z hz ↦ (hL.adj4 side z).mp hz) ha h4 (by simpa using h3)

private lemma gad_next_adj {c E : ℕ} {H : SimpleGraph (GJVertex c E)}
    {p : H.Walk .vStart .vEnd} {idx : Fin E} {s : Fin 2} {st : Fin 6} {m : ℕ}
    (hm : m ≤ p.length) (hk : p.getVert m = .gad idx s st) :
    m < p.length ∧ H.Adj (.gad idx s st) (p.getVert (m + 1)) :=
  have hlt :=
    (SimpleGraph.Walk.path_internal_bounds (p := p) (x := .gad idx s st) nofun nofun hm hk).2
  ⟨hlt, hk ▸ p.adj_getVert_succ hlt⟩

private lemma gad_step0_to_2 {c E : ℕ} {H : SimpleGraph (GJVertex c E)}
    {p : H.Walk .vStart .vEnd} (hp : p.IsHamiltonian) {idx : Fin E} (hL : LocalGadgetLaws H idx)
    (s : Fin 2) {m : ℕ} (hm : m ≤ p.length) (h0 : p.getVert m = .gad idx s 0)
    (hprev : p.getVert (m - 1) ≠ .gad idx s 1) :
    m + 2 < p.length ∧ p.getVert (m + 1) = .gad idx s 1 ∧ p.getVert (m + 2) = .gad idx s 2 := by
  obtain ⟨_, hadj1⟩ := gad_next_adj hm h0
  have h1 : p.getVert (m + 1) = .gad idx s 1 := by
    have hblk := fun {b : GJVertex c E} (hb : p.getVert (m + 1) = b) (hne : b ≠ .gad idx s 1) ↦
      SimpleGraph.Walk.not_deg2_with_blocked (x := .gad idx s 1) hp nofun nofun
        (fun z hz ↦ (hL.adj1 s z).mp hz) hm h0 (fun _ h ↦ hprev h) (fun _ h ↦ hne (hb ▸ h))
    rcases hL.adj0 s _ hadj1 with h1 | h2 | hnot
    · exact h1
    · exact (hblk h2 (by simp)).elim
    · exact (hblk rfl (fun h ↦ hnot (by rw [h]; trivial))).elim
  have h2 := gad_spine_012 hp.isPath hL s (by omega) h0 h1
  have := (gad_next_adj (by omega) h1).1; exact ⟨(gad_next_adj (by omega) h2).1, h1, h2⟩

private lemma gad_finish_345_and_exit {c E : ℕ} {H : SimpleGraph (GJVertex c E)}
    {p : H.Walk .vStart .vEnd} (hp : p.IsHamiltonian) {idx : Fin E} (hL : LocalGadgetLaws H idx)
    (side : Fin 2) {t₀ a : ℕ} (ht₀ : t₀ ≤ p.length) (_ht₀_lt_a : t₀ < a)
    (hgt₀ : p.getVert t₀ = .gad idx side 0) (hprev₀ : ¬ isGadOfIdx idx (p.getVert (t₀ - 1)))
    (ha : a ≤ p.length) (h3 : p.getVert a = .gad idx side 3)
    (h3_prev : p.getVert (a - 1) = .gad idx side 2 ∨
      p.getVert (a - 1) = .gad idx (otherSide side) 5) :
    a + 2 < p.length ∧ p.getVert (a + 1) = .gad idx side 4 ∧
      p.getVert (a + 2) = .gad idx side 5 ∧ ¬ isGadOfIdx idx (p.getVert (a + 3)) := by
  have hoo := otherSide_otherSide side
  have hblk4 : ∀ (s : Fin 2) {m : ℕ}, m ≤ p.length → p.getVert m = .gad idx s 3 →
      (0 < m → p.getVert (m - 1) ≠ .gad idx s 4) →
      (m < p.length → p.getVert (m + 1) ≠ .gad idx s 4) → False :=
    fun s {m} hm h3' hbp hbn ↦ SimpleGraph.Walk.not_deg2_with_blocked (x := .gad idx s 4) hp nofun
      nofun (fun z hz ↦ (hL.adj4 s z).mp hz) hm h3' hbp hbn
  obtain ⟨_, hadj4⟩ := gad_next_adj ha h3; have h4 : p.getVert (a + 1) = .gad idx side 4 := by
    rcases (hL.adj3 side _).mp hadj4 with h2 | h4 | ho5
    · rcases h3_prev with hp2 | hp5
      · exact absurd (hp2.trans h2.symm)
          (SimpleGraph.Walk.getVert_ne_of_lt hp.isPath (by omega) (by omega))
      · exact (hblk4 side ha h3 (fun _ h ↦ by rw [hp5] at h; simp at h)
          (fun _ h ↦ by rw [h2] at h; simp at h)).elim
    · exact h4
    · exact (hblk4 side ha h3 (fun _ h ↦ by
          rcases h3_prev with hp2 | hp5 <;> [rw [hp2] at h; rw [hp5] at h] <;> simp at h)
        (fun _ h ↦ by rw [ho5] at h; simp at h)).elim
  have h5 := gad_spine_345 hp.isPath hL side (by omega) h3 h4
  have := (gad_next_adj (by omega) h4).1; obtain ⟨hlt_5, hadj6⟩ := gad_next_adj (by omega) h5
  refine ⟨hlt_5, h4, h5, ?_⟩; rcases hL.adj5 side _ hadj6 with h4' | ho3 | hnot
  · exact absurd (h4.trans h4'.symm)
      (SimpleGraph.Walk.getVert_ne_of_lt hp.isPath (by omega) (by omega))
  · obtain ⟨_, hadj_a4⟩ := gad_next_adj (by omega) ho3
    have ho4 : p.getVert (a + 4) = .gad idx (otherSide side) 4 := by
      rcases (hL.adj3 (otherSide side) _).mp hadj_a4 with h2' | h4' | h5'
      · exact (hblk4 (otherSide side) (by omega) ho3
          (fun _ h ↦ by rw [show a + 3 - 1 = a + 2 by omega, h5] at h; simp at h)
          (fun _ h ↦ by rw [h2'] at h; simp at h)).elim
      · exact h4'
      · rw [hoo] at h5'
        exact absurd (h5.trans h5'.symm)
          (SimpleGraph.Walk.getVert_ne_of_lt hp.isPath (by omega) (by omega))
    have hadj_o2 : ∀ z, H.Adj (.gad idx (otherSide side) 2) z → z = .gad idx (otherSide side) 3 ∨
        z = .gad idx (otherSide (otherSide side)) 0 ∨ z = .gad idx (otherSide side) 1 :=
      fun z hz ↦ (hL.adj2 (otherSide side) z).mp hz |>.elim (Or.inr ∘ Or.inr)
        (fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inl))
    exact (SimpleGraph.Walk.not_deg3_with_two_blocked (x := .gad idx (otherSide side) 2) hp nofun
      nofun hadj_o2 (by omega) ho3
      (fun _ h ↦ by rw [show a + 3 - 1 = a + 2 by omega, h5] at h; simp at h)
      (fun _ h ↦ by rw [ho4] at h; simp at h) ht₀ (by rw [hoo]; exact hgt₀)
      (fun _ h ↦ hprev₀ (by rw [h]; trivial))
      (fun _ h ↦ SimpleGraph.Walk.not_deg2_with_blocked (x := .gad idx side 1) hp nofun nofun
        (fun z hz ↦ (hL.adj1 side z).mp hz) ht₀ hgt₀ (fun _ hp0 ↦ hprev₀ (by rw [hp0]; trivial))
        (fun _ hn0 ↦ by rw [h] at hn0; simp at hn0))).elim
  · exact hnot

private lemma gadget_port_to_port_aux {c E : ℕ} {H : SimpleGraph (GJVertex c E)}
    {p : H.Walk .vStart .vEnd} (hp : p.IsHamiltonian) {idx : Fin E} (hL : LocalGadgetLaws H idx)
    (side : Fin 2) {t : ℕ} (ht : t ≤ p.length) (hgt : p.getVert t = .gad idx side 0)
    (hprev : ¬ isGadOfIdx idx (p.getVert (t - 1))) :
    ∃ t' : ℕ, t < t' ∧ t' < p.length ∧ p.getVert t' = .gad idx side 5 ∧
      (∀ s : ℕ, t ≤ s → s ≤ t' → isGadOfIdx idx (p.getVert s)) ∧
      ¬ isGadOfIdx idx (p.getVert (t' + 1)) := by
  have hoo := otherSide_otherSide side
  obtain ⟨ht2_lt, hnext1, hnext2⟩ := gad_step0_to_2 hp hL side ht hgt
    (fun h ↦ hprev (by rw [h]; trivial))
  obtain ⟨_, hadj3⟩ := gad_next_adj (by omega) hnext2
  rcases (hL.adj2 side _).mp hadj3 with h1 | h3 | ho0
  · exact absurd (hnext1.trans h1.symm)
      (SimpleGraph.Walk.getVert_ne_of_lt hp.isPath (by omega) (by omega))
  · obtain ⟨hlt5, hnext4, hnext5, hnot_ext5⟩ := gad_finish_345_and_exit hp hL side ht (by omega)
      hgt hprev (by omega) h3 (Or.inl (by rw [show t + 3 - 1 = t + 2 by omega]; exact hnext2))
    refine ⟨t + 5, by omega, hlt5, hnext5, fun s hs1 hs2 ↦ ?_, hnot_ext5⟩
    rcases (by omega : s = t ∨ s = t + 1 ∨ s = t + 2 ∨ s = t + 3 ∨ s = t + 4 ∨ s = t + 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hgt, hnext1, hnext2, h3, hnext4, hnext5, isGadOfIdx]
  · obtain ⟨ht5_lt, ho1, ho2⟩ := gad_step0_to_2 hp hL (otherSide side) (by omega) ho0
      (fun h ↦ by rw [show t + 3 - 1 = t + 2 by omega, hnext2] at h; simp at h)
    obtain ⟨_, hadj6⟩ := gad_next_adj (by omega) ho2
    have ho3 : p.getVert (t + 6) = .gad idx (otherSide side) 3 := by
      rcases (hL.adj2 (otherSide side) _).mp hadj6 with h1' | h3' | h0'
      · exact absurd (ho1.trans h1'.symm)
          (SimpleGraph.Walk.getVert_ne_of_lt hp.isPath (by omega) (by omega))
      · exact h3'
      · rw [hoo] at h0'
        exact absurd (hgt.trans h0'.symm)
          (SimpleGraph.Walk.getVert_ne_of_lt hp.isPath (by omega) (by omega))
    obtain ⟨_, hadj7⟩ := gad_next_adj (by omega) ho3
    have ho4 : p.getVert (t + 7) = .gad idx (otherSide side) 4 := by
      have hblk4' : ∀ {b : GJVertex c E}, p.getVert (t + 7) = b →
          b ≠ .gad idx (otherSide side) 4 → False :=
        fun hb hne ↦ SimpleGraph.Walk.not_deg2_with_blocked (x := .gad idx (otherSide side) 4) hp
          nofun nofun (fun z hz ↦ (hL.adj4 (otherSide side) z).mp hz) (by omega) ho3
          (fun _ h ↦ by rw [show t + 6 - 1 = t + 5 by omega, ho2] at h; simp at h)
          (fun _ h ↦ hne (hb ▸ h))
      rcases (hL.adj3 (otherSide side) _).mp hadj7 with h2' | h4' | h5'
      · exact (hblk4' h2' (by simp)).elim
      · exact h4'
      · exact (hblk4' h5' (by simp)).elim
    have ho5 := gad_spine_345 hp.isPath hL (otherSide side) (by omega) ho3 ho4
    have := (gad_next_adj (by omega) ho4).1; obtain ⟨_, hadj9⟩ := gad_next_adj (by omega) ho5
    have h3 : p.getVert (t + 9) = .gad idx side 3 := by
      rcases hL.adj5 (otherSide side) _ hadj9 with h4' | h3' | hnot
      · exact absurd (ho4.trans h4'.symm)
          (SimpleGraph.Walk.getVert_ne_of_lt hp.isPath (by omega) (by omega))
      · rwa [hoo] at h3'
      · have hadj_s3 : ∀ z, H.Adj (.gad idx side 3) z →
            z = .gad idx side 2 ∨ z = .gad idx (otherSide side) 5 ∨ z = .gad idx side 4 :=
          fun z hz ↦ (hL.adj3 side z).mp hz |>.elim Or.inl
            (fun h ↦ h.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl))
        exact (SimpleGraph.Walk.not_deg3_with_two_blocked (x := .gad idx side 3) hp nofun nofun
          hadj_s3 (by omega) hnext2
          (fun _ h ↦ by rw [show t + 2 - 1 = t + 1 by omega, hnext1] at h; simp at h)
          (fun _ h ↦ by rw [show t + 2 + 1 = t + 3 by omega, ho0] at h; simp at h) (by omega) ho5
          (fun _ h ↦ by rw [show t + 8 - 1 = t + 7 by omega, ho4] at h; simp at h)
          (fun _ h ↦ by
            rw [show t + 8 + 1 = t + 9 by omega] at h; exact hnot (by rw [h]; trivial))).elim
    obtain ⟨hlt11, hnext4, hnext5, hnot_ext5⟩ := gad_finish_345_and_exit hp hL side ht (by omega)
      hgt hprev (by omega) h3 (Or.inr (by rw [show t + 9 - 1 = t + 8 by omega]; exact ho5))
    refine ⟨t + 11, by omega, hlt11, hnext5, fun s hs1 hs2 ↦ ?_, hnot_ext5⟩
    rcases (by omega : s = t ∨ s = t + 1 ∨ s = t + 2 ∨ s = t + 3 ∨ s = t + 4 ∨ s = t + 5 ∨
        s = t + 6 ∨ s = t + 7 ∨ s = t + 8 ∨ s = t + 9 ∨ s = t + 10 ∨ s = t + 11) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hgt, hnext1, hnext2, ho0, ho1, ho2, ho3, ho4, ho5, h3, hnext4, hnext5, isGadOfIdx]

private lemma gadget_port_to_port (G : SimpleGraph.FinGraph) (c : ℕ)
    {p : (gjGraph G c).Walk .vStart .vEnd} (hp : p.IsHamiltonian)
    (idx : FinGraphEdgeIdx G) (side : Fin 2)
    {t : ℕ} (ht : t ≤ p.length) (hgt : p.getVert t = .gad idx side 0)
    (hprev : ¬ isGadOfIdx idx (p.getVert (t - 1))) :
    ∃ t' : ℕ, t < t' ∧ t' < p.length ∧ p.getVert t' = .gad idx side 5 ∧
      (∀ s : ℕ, t ≤ s → s ≤ t' → isGadOfIdx idx (p.getVert s)) ∧
      ¬ isGadOfIdx idx (p.getVert (t' + 1)) :=
  gadget_port_to_port_aux hp (gjGraph_localGadgetLaws G c idx) side ht hgt hprev

private lemma gadget_port5_to_0 (G : SimpleGraph.FinGraph) (c : ℕ)
    {p : (gjGraph G c).Walk .vStart .vEnd} (hp : p.IsHamiltonian)
    (j₀ : FinGraphEdgeIdx G) (s₀ : Fin 2)
    {t : ℕ} (ht : t ≤ p.length) (h5 : p.getVert t = .gad j₀ s₀ 5)
    (hprev5 : ¬ isGadOfIdx j₀ (p.getVert (t - 1))) :
    ∃ t' : ℕ, t < t' ∧ t' < p.length ∧ p.getVert t' = .gad j₀ s₀ 0 ∧
      (∀ s : ℕ, t ≤ s → s ≤ t' → isGadOfIdx j₀ (p.getVert s)) ∧
      ¬ isGadOfIdx j₀ (p.getVert (t' + 1)) := by
  let hiso : gjGraph G c ≃g (gjGraph G c).comap (flipGad j₀).symm :=
    { toEquiv := flipGad j₀, map_rel_iff' := by simp [SimpleGraph.comap_adj] }
  let p' : ((gjGraph G c).comap (flipGad j₀).symm).Walk .vStart .vEnd := p.map hiso.toHom
  have hp' : p'.IsHamiltonian := hp.map hiso.bijective
  have hp'v : ∀ s, p'.getVert s = flipGad j₀ (p.getVert s) := fun s ↦ p.getVert_map hiso.toHom s
  have hnot_iff := not_isGadOfIdx_flipGad (c := c) j₀
  have hlen_p' : p'.length = p.length := SimpleGraph.Walk.length_map hiso.toHom p
  obtain ⟨t', hlt1, hlt2, hgt', hspan', hnot'⟩ := gadget_port_to_port_aux hp'
    (comap_flipGad_localGadgetLaws (gjGraph G c) j₀ (gjGraph_localGadgetLaws G c j₀)) s₀
    (hlen_p'.symm ▸ ht) (by rw [hp'v, h5, flipGad_apply_gad]; rfl)
    (by rw [hp'v]; exact (hnot_iff _).mpr hprev5)
  refine ⟨t', hlt1, hlen_p' ▸ hlt2, ?_, fun s hs1 hs2 ↦ by
      have := hspan' s hs1 hs2; rw [hp'v] at this
      exact not_not.mp ((hnot_iff _).not.mp (not_not.mpr this)),
    by rw [hp'v] at hnot'; exact (hnot_iff _).mp hnot'⟩
  rw [hp'v] at hgt'; have hinv := congrArg (flipGad j₀).symm hgt'
  rw [Equiv.symm_apply_apply, flipGad_symm_apply_gad] at hinv; exact hinv

private lemma ext_neighbor_step5 (G : SimpleGraph.FinGraph) (c : ℕ)
    (idx : FinGraphEdgeIdx G) (side : Fin 2) (z : GJV G c)
    (hadj : (gjGraph G c).Adj (.gad idx side 5) z) (hnot : ¬ isGadOfIdx idx z) :
    (∃ q : FinGraphEdgeIdx G × Fin 2, IsNextFinGraphPort G idx side q.1 q.2 ∧ z = .gad q.1 q.2 0) ∨
    (IsLastFinGraphPort G idx side ∧ ∃ r : Fin (c + 1), 0 < r.1 ∧ z = .sel r) := by
  cases z with
  | vStart | vEnd => simp [gjGraph, gjDirAdj] at hadj
  | sel r =>
    right; rcases hadj with h | h <;> simp only [gjDirAdj] at h
    · exact ⟨h.2.2, r, h.1, rfl⟩
    · omega
  | gad idx' side' step' =>
    left; rcases hadj with h | h <;> simp only [gjDirAdj] at h
    · rcases h with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨_, hst0, hnext⟩
      · exact (hnot rfl).elim
      · exact (hnot rfl).elim
      · exact ⟨(idx', side'), hnext, congrArg (GJVertex.gad idx' side') (Fin.ext (by omega))⟩
    · rcases h with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hst5, _, _⟩ <;>
        [exact (hnot rfl).elim; exact (hnot rfl).elim; omega]

private lemma ext_neighbor_step0 (G : SimpleGraph.FinGraph) (c : ℕ)
    (idx : FinGraphEdgeIdx G) (side : Fin 2) (z : GJV G c)
    (hadj : (gjGraph G c).Adj (.gad idx side 0) z) (hnot : ¬ isGadOfIdx idx z) :
    (∃ q : FinGraphEdgeIdx G × Fin 2, IsNextFinGraphPort G q.1 q.2 idx side ∧ z = .gad q.1 q.2 5) ∨
    (IsFirstFinGraphPort G idx side ∧ ∃ r : Fin (c + 1), r.1 < c ∧ z = .sel r) := by
  cases z with
  | vStart | vEnd => simp [gjGraph, gjDirAdj] at hadj
  | sel r =>
    right; rcases hadj with h | h <;> simp only [gjDirAdj] at h
    · omega
    · exact ⟨h.2.2, r, h.1, rfl⟩
  | gad idx' side' step' =>
    left; rcases hadj with h | h <;> simp only [gjDirAdj] at h
    · rcases h with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hst5, _, _⟩ <;>
        [exact (hnot rfl).elim; exact (hnot rfl).elim; omega]
    · rcases h with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hst5, _, hnext⟩
      · exact (hnot rfl).elim
      · exact (hnot rfl).elim
      · exact ⟨(idx', side'), hnext, congrArg (GJVertex.gad idx' side') (Fin.ext hst5)⟩

private lemma walk_incList_chain (G : SimpleGraph.FinGraph) (c : ℕ)
    {p : (gjGraph G c).Walk .vStart .vEnd} (hp : p.IsHamiltonian) (v : Fin G.1) (rev : Bool)
    (j : ℕ) (hj : j < (finGraphIncList G v).length) {t : ℕ} (ht : t ≤ p.length)
    (hgt : p.getVert t =
      .gad (finGraphIncList G v)[j].1 (finGraphIncList G v)[j].2 (if rev then 5 else 0))
    (hprev : ¬ isGadOfIdx (finGraphIncList G v)[j].1 (p.getVert (t - 1))) :
    ∃ tEnd : ℕ, t < tEnd ∧ tEnd ≤ p.length ∧ (∃ r : Fin (c + 1), p.getVert tEnd = .sel r) ∧
      (∀ s : ℕ, t ≤ s → s < tEnd → ∃ idx : FinGraphEdgeIdx G, isGadOfIdx idx (p.getVert s) ∧
          (finGraphPortVertex G idx 0 = v ∨ finGraphPortVertex G idx 1 = v)) := by
  let L := finGraphIncList G v
  have hstep : ∀ (k : ℕ) (hk : k < L.length) {tk : ℕ}, tk ≤ p.length →
      p.getVert tk = .gad L[k].1 L[k].2 (if rev then 5 else 0) →
      ¬ isGadOfIdx L[k].1 (p.getVert (tk - 1)) →
      ∃ t' : ℕ, tk < t' ∧ t' < p.length ∧
        (∀ s : ℕ, tk ≤ s → s ≤ t' → ∃ idx : FinGraphEdgeIdx G, isGadOfIdx idx (p.getVert s) ∧
          (finGraphPortVertex G idx 0 = v ∨ finGraphPortVertex G idx 1 = v)) ∧
        ((∃ (k' : ℕ) (hk' : k' < L.length), (if rev then k = k' + 1 else k' = k + 1) ∧
            p.getVert (t' + 1) = .gad L[k'].1 L[k'].2 (if rev then 5 else 0) ∧
            ¬ isGadOfIdx L[k'].1 (p.getVert (t' + 1 - 1))) ∨
          ((if rev then k = 0 else k + 1 = L.length) ∧
            ∃ r : Fin (c + 1), p.getVert (t' + 1) = .sel r)) := by
    intro k hk tk htk hgtk hprevk; have hv_port := mem_finGraphIncList_iff.mp (List.getElem_mem hk)
    have hv_or : finGraphPortVertex G L[k].1 0 = v ∨ finGraphPortVertex G L[k].1 1 = v := by
      rcases hs : L[k].2 with ⟨_ | _ | _, _⟩ <;> simp_all [L]; omega
    have hside_eq : ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ < L.length) (hk₂ : k₂ < L.length),
        L[k₂].1 = L[k₁].1 → L[k₂].2 = L[k₁].2 := by
      intro k₁ k₂ hk₁ hk₂ heq_i; have hv1 := mem_finGraphIncList_iff.mp (List.getElem_mem hk₁)
      have hv2 := mem_finGraphIncList_iff.mp (List.getElem_mem hk₂)
      have hne := G.2.ne_of_adj (adj_finGraphPortVertex G L[k₁].1); rw [heq_i] at hv2
      rcases hs1 : L[k₁].2 with ⟨_ | _ | _, _⟩ <;> rcases hs2 : L[k₂].2 with ⟨_ | _ | _, _⟩ <;>
        simp_all <;> omega
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte] at hgtk ⊢
      obtain ⟨t', hlt', ht'l, hgt', hspan, hnot_ext⟩ :=
        gadget_port_to_port G c hp L[k].1 L[k].2 htk hgtk hprevk
      refine ⟨t', hlt', ht'l, fun s hs1 hs2 ↦ ⟨L[k].1, hspan s hs1 hs2, hv_or⟩, ?_⟩
      rcases ext_neighbor_step5 G c _ _ _ (hgt' ▸ p.adj_getVert_succ ht'l) hnot_ext with
        ⟨q, hnext, hq_eq⟩ | ⟨hlast, r, _, hsel⟩
      · obtain ⟨j', hj', heq1, _⟩ := (isNextPort_iff_adjacent_in_incList G v _ q hv_port).mp hnext
        have hj_eq : j' = k := (nodup_finGraphIncList G v).getElem_inj_iff.mp heq1
        subst j'; subst q; refine Or.inl ⟨k + 1, hj', rfl, hq_eq, fun hidx ↦ ?_⟩
        rw [show t' + 1 - 1 = t' by omega, hgt'] at hidx; dsimp only [isGadOfIdx] at hidx
        have := (nodup_finGraphIncList G v).getElem_inj_iff.mp
          (Prod.ext hidx (hside_eq hk hj' hidx.symm).symm); omega
      · by_cases hk1 : k + 1 < L.length
        · exact (hlast _ _ (List.pairwise_iff_getElem.mp (pairwise_finGraphPortNum_incList G v)
            k (k + 1) hk hk1 (by omega))
            ((mem_finGraphIncList_iff.mp (List.getElem_mem hk1)).trans hv_port.symm)).elim
        · exact Or.inr ⟨by omega, r, hsel⟩
    · simp only [↓reduceIte] at hgtk ⊢
      obtain ⟨t', hlt', ht'l, hgt', hspan, hnot_ext⟩ :=
        gadget_port5_to_0 G c hp L[k].1 L[k].2 htk hgtk hprevk
      refine ⟨t', hlt', ht'l, fun s hs1 hs2 ↦ ⟨L[k].1, hspan s hs1 hs2, hv_or⟩, ?_⟩
      rcases ext_neighbor_step0 G c _ _ _ (hgt' ▸ p.adj_getVert_succ ht'l) hnot_ext with
        ⟨q, hnext, hq_eq⟩ | ⟨hfirst, r, _, hsel⟩
      · obtain ⟨j', hj', heq1, heq2⟩ :=
          (isNextPort_iff_adjacent_in_incList G v q _ (hnext.2.1.trans hv_port)).mp hnext
        have hk_eq : k = j' + 1 := by
          have := (nodup_finGraphIncList G v).getElem_inj_iff.mp heq2; omega
        refine Or.inl ⟨j', Nat.lt_of_succ_lt hj', hk_eq, heq1 ▸ hq_eq, fun hidx ↦ ?_⟩
        rw [show t' + 1 - 1 = t' by omega, hgt'] at hidx; dsimp only [isGadOfIdx] at hidx
        have := (nodup_finGraphIncList G v).getElem_inj_iff.mp
          (Prod.ext hidx (hside_eq (Nat.lt_of_succ_lt hj') hk hidx)); omega
      · cases k with
        | zero => exact Or.inr ⟨rfl, r, hsel⟩
        | succ k₀ =>
          have hk₀ : k₀ < L.length := by change k₀ + 1 < L.length at hk; omega
          exact (hfirst _ _ (List.pairwise_iff_getElem.mp (pairwise_finGraphPortNum_incList G v)
            k₀ (k₀ + 1) hk₀ hk (by omega))
            ((mem_finGraphIncList_iff.mp (List.getElem_mem hk₀)).trans hv_port.symm)).elim
  obtain ⟨m, hm⟩ : ∃ m, (if rev then j else L.length - 1 - j) = m := ⟨_, rfl⟩
  induction m generalizing j t with
  | zero =>
    obtain ⟨t', _, _, hcov1, hres⟩ := hstep j hj ht hgt hprev
    rcases hres with ⟨_, _, hrel, _, _⟩ | ⟨_, r, hsel⟩
    · cases rev <;> simp at hm hrel <;> omega
    · exact ⟨t' + 1, by omega, by omega, ⟨r, hsel⟩, fun s hs1 hs2 ↦ hcov1 s hs1 (by omega)⟩
  | succ m ih =>
    obtain ⟨t', _, _, hcov1, hres⟩ := hstep j hj ht hgt hprev
    rcases hres with ⟨k', hk', hrel, hq_eq, hprev_next⟩ | ⟨hend, _, _⟩
    · obtain ⟨tEnd, _, htEndl, hselEnd, hcovEnd⟩ :=
        ih k' hk' (by omega) hq_eq hprev_next (by cases rev <;> simp at hm hrel ⊢ <;> omega)
      refine ⟨tEnd, by omega, htEndl, hselEnd, fun s hs1 hs2 ↦ ?_⟩; by_cases hle' : s ≤ t'
      · exact hcov1 s hs1 hle'
      · exact hcovEnd s (by omega) hs2
    · cases rev <;> simp at hm hend <;> omega

private lemma head?_incList_getElem0 (G : SimpleGraph.FinGraph) (v : Fin G.1)
    (p : FinGraphEdgeIdx G × Fin 2)
    (hf : IsFirstFinGraphPort G p.1 p.2) (hpv : finGraphPortVertex G p.1 p.2 = v) :
    ∃ hpos : 0 < (finGraphIncList G v).length, (finGraphIncList G v)[0]'hpos = p := by
  have hhead := (head?_incList_eq_some_iff G v p).mpr ⟨hpv, hf⟩
  have hne : finGraphIncList G v ≠ [] := fun hnil ↦ by rw [hnil] at hhead; cases hhead
  refine ⟨List.length_pos_of_ne_nil hne, ?_⟩
  rw [List.head?_eq_some_head hne, Option.some.injEq, List.head_eq_getElem] at hhead; exact hhead

private lemma getLast?_incList_getElemLast (G : SimpleGraph.FinGraph) (v : Fin G.1)
    (p : FinGraphEdgeIdx G × Fin 2)
    (hl : IsLastFinGraphPort G p.1 p.2) (hpv : finGraphPortVertex G p.1 p.2 = v) :
    ∃ hpos : 0 < (finGraphIncList G v).length,
      (finGraphIncList G v)[(finGraphIncList G v).length - 1]'(by omega) = p := by
  have hlast := (getLast?_incList_eq_some_iff G v p).mpr ⟨hpv, hl⟩
  have hne : finGraphIncList G v ≠ [] := fun hnil ↦ by rw [hnil] at hlast; cases hlast
  refine ⟨List.length_pos_of_ne_nil hne, ?_⟩
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem] at hlast
  exact hlast

private lemma exists_vertexCover_of_isHamiltonian (G : SimpleGraph.FinGraph) (c : ℕ)
    (hc : 0 < c) (hcn : c ≤ G.1)
    (h : ∃ u v : GJV G c, ∃ p : (gjGraph G c).Walk u v, p.IsHamiltonian) :
    ∃ C : Finset (Fin G.1),
      C.card = c ∧ SimpleGraph.IsVertexCover G.2 (C : Set (Fin G.1)) := by classical
  obtain ⟨p, hp⟩ := exists_ham_from_vStart_to_vEnd G c h
  have hp1 : p.getVert 1 = .sel ⟨0, Nat.zero_lt_succ c⟩ := by
    have hlen_p : 0 < p.length := by
      let _ := gjFintype c (finGraphEdges G).length
      have := hp.length_eq; rw [card_gjVertex] at this; omega
    have hadj0 := p.adj_getVert_succ hlen_p
    rw [SimpleGraph.Walk.getVert_zero] at hadj0; exact (adj_vStart_iff G c _).mp hadj0
  let selFin : Fin c → Fin (c + 1) := fun a ↦ ⟨a.1, by omega⟩
  let chosenVert : Fin c → Option (Fin G.1) := fun a ↦
    if hex : ∃ (i : ℕ) (q : FinGraphEdgeIdx G × Fin 2 × Fin 6),
        i < p.length ∧ p.getVert i = .sel (selFin a) ∧ p.getVert (i + 1) = .gad q.1 q.2.1 q.2.2 then
      some (finGraphPortVertex G hex.choose_spec.choose.1 hex.choose_spec.choose.2.1) else none
  let C₀ : Finset (Fin G.1) :=
    (Finset.univ : Finset (Fin c)).biUnion fun a ↦ (chosenVert a).toFinset
  have hC₀_card : C₀.card ≤ c := by
    calc C₀.card ≤ ∑ a : Fin c, (chosenVert a).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin c, 1 := Finset.sum_le_sum fun a _ ↦ by cases chosenVert a <;> simp
      _ = c := by simp
  have hC₀_cov : SimpleGraph.IsVertexCover G.2 (C₀ : Set (Fin G.1)) := by
    intro u w hadj; have hne : u.1 ≠ w.1 := fun heq ↦ G.2.loopless.irrefl u (Fin.ext heq ▸ hadj)
    have hmem_pair : ∀ (a b : Fin G.1), a.1 < b.1 → G.2.Adj a b → ∃ idx : FinGraphEdgeIdx G,
        finGraphPortVertex G idx 0 = a ∧ finGraphPortVertex G idx 1 = b := fun a b hlt hab ↦ by
      have hd : (a.1 * G.1 + b.1) / G.1 = a.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div (Fin.pos a), Nat.div_eq_of_lt b.2, add_zero]
      have hm : (a.1 * G.1 + b.1) % G.1 = b.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp
        ((mem_finGraphEdges_iff (pair := a.1 * G.1 + b.1)).mpr
          ⟨by nlinarith [a.2, b.2], by rw [hd, hm]; exact hlt, by convert hab⟩)
      refine ⟨⟨k, hk⟩, ?_, ?_⟩
      · ext; change (finGraphEdges G)[k] / G.1 = a.1; simp [heq, hd]
      · ext; change (finGraphEdges G)[k] % G.1 = b.1; simp [heq, hm]
    obtain ⟨idx, hidx⟩ : ∃ idx : FinGraphEdgeIdx G,
        (finGraphPortVertex G idx 0 = u ∧ finGraphPortVertex G idx 1 = w) ∨
        (finGraphPortVertex G idx 0 = w ∧ finGraphPortVertex G idx 1 = u) := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨idx, h1, h2⟩ := hmem_pair u w hlt hadj; exact ⟨idx, Or.inl ⟨h1, h2⟩⟩
      · obtain ⟨idx, h1, h2⟩ := hmem_pair w u hgt hadj.symm; exact ⟨idx, Or.inr ⟨h1, h2⟩⟩
    obtain ⟨t, hgt, htle⟩ :=
      SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hp.mem_support (.gad idx 0 0))
    obtain ⟨_, htl⟩ :=
      SimpleGraph.Walk.path_internal_bounds (p := p) (x := .gad idx 0 0) nofun nofun htle hgt
    have ht_gt1 : 1 < t := by
      by_contra hle1
      have ht1 : t = 1 := by omega
      subst ht1; rw [hp1] at hgt; exact absurd hgt (by simp)
    let S_sel := (Finset.range t).filter fun i ↦ ∃ r : Fin (c + 1), p.getVert i = .sel r
    have hS_ne : S_sel.Nonempty :=
      ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_gt1, ⟨0, Nat.zero_lt_succ c⟩, hp1⟩⟩
    let i := S_sel.max' hS_ne; have hi_mem := Finset.mem_filter.mp (S_sel.max'_mem hS_ne)
    have hit : i < t := Finset.mem_range.mp hi_mem.1
    have hi_lt_p : i < p.length := lt_trans hit htl
    rcases hi_mem.2 with ⟨r, hir⟩
    have hadj_i : (gjGraph G c).Adj (.sel r) (p.getVert (i + 1)) :=
      hir ▸ p.adj_getVert_succ (by omega)
    have hnot_vStart : p.getVert (i + 1) ≠ .vStart := fun h0 ↦
      SimpleGraph.Walk.getVert_ne_of_lt hp.isPath (by omega) (by omega)
        ((SimpleGraph.Walk.getVert_zero p).trans h0.symm)
    have hnot_vEnd : p.getVert (i + 1) ≠ .vEnd := fun hE ↦
      SimpleGraph.Walk.getVert_ne_of_lt hp.isPath (by omega) (by omega)
        (hE.trans (SimpleGraph.Walk.getVert_length p).symm)
    have hnot_sel : ∀ r', p.getVert (i + 1) ≠ .sel r' := fun r' hsel' ↦ by
      by_cases hi1t : i + 1 < t
      · exact absurd (S_sel.le_max' (i + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi1t, r', hsel'⟩)) (by omega)
      · have heqt : i + 1 = t := by omega
        rw [heqt, hgt] at hsel'
        exact absurd hsel' (by simp)
    have hp_end : p.getVert (p.length - 1) = .sel ⟨c, Nat.lt_succ_self c⟩ := by
      have hsucc := p.adj_getVert_succ (by omega : p.length - 1 < p.length)
      rw [show p.length - 1 + 1 = p.length by omega, SimpleGraph.Walk.getVert_length p] at hsucc
      exact (adj_vEnd_iff G c _).mp hsucc.symm
    have hrc : r.1 < c := by
      have hne_end :=
        SimpleGraph.Walk.getVert_ne_of_lt hp.isPath (by omega : i < p.length - 1) (by omega)
      rw [hir, hp_end, ne_eq, GJVertex.sel.injEq, Fin.ext_iff] at hne_end
      dsimp only at hne_end; have := r.2; omega
    let a : Fin c := ⟨r.1, hrc⟩; have hrec_C₀ : ∀ idx₀ side₀ step₀,
        p.getVert (i + 1) = .gad idx₀ side₀ step₀ → finGraphPortVertex G idx₀ side₀ ∈ C₀ := by
      intro idx₀ side₀ step₀ hgad₀
      have hex_a : ∃ (i' : ℕ) (q : FinGraphEdgeIdx G × Fin 2 × Fin 6), i' < p.length ∧
          p.getVert i' = .sel (selFin a) ∧ p.getVert (i' + 1) = .gad q.1 q.2.1 q.2.2 :=
        ⟨i, (idx₀, side₀, step₀), hi_lt_p, hir, hgad₀⟩
      dsimp only [C₀]; rw [Finset.mem_biUnion]; refine ⟨a, Finset.mem_univ a, ?_⟩
      simp only [chosenVert, hex_a, ↓reduceDIte, Option.mem_toFinset, Option.mem_def,
          Option.some.injEq]
      have hi_u2 := hp.isPath.getVert_injOn (Nat.le_of_lt hex_a.choose_spec.choose_spec.1)
        (Nat.le_of_lt hi_lt_p) (hex_a.choose_spec.choose_spec.2.1.trans hir.symm)
      have hgad_eq := hgad₀.symm.trans
        ((congrArg (fun k ↦ p.getVert (k + 1)) hi_u2).symm.trans
          hex_a.choose_spec.choose_spec.2.2)
      rw [GJVertex.gad.injEq] at hgad_eq; rw [hgad_eq.1, hgad_eq.2.1]
    have hprev_i : ∀ idx', ¬ isGadOfIdx idx' (p.getVert (i + 1 - 1)) := fun idx' ↦ by
      rw [show i + 1 - 1 = i by omega, hir]; exact nofun
    have hfinish : ∀ (v : Fin G.1) (tEnd : ℕ) (rEnd : Fin (c + 1)), v ∈ C₀ → i + 1 < tEnd →
        p.getVert tEnd = .sel rEnd → (∀ s : ℕ, i + 1 ≤ s → s < tEnd →
          ∃ idx' : FinGraphEdgeIdx G, isGadOfIdx idx' (p.getVert s) ∧
            (finGraphPortVertex G idx' 0 = v ∨ finGraphPortVertex G idx' 1 = v)) →
        u ∈ C₀ ∨ w ∈ C₀ := fun v tEnd rEnd hv_in _ hrEnd hcov_seg ↦ by
      have ht_lt_End : t < tEnd := by
        by_contra hle; rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hle) with rfl | hgt_e
        · rw [hgt] at hrEnd; cases hrEnd
        · exact absurd (S_sel.le_max' tEnd
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hgt_e, rEnd, hrEnd⟩)) (by omega)
      obtain ⟨idx', hidx'_t, hv_or'⟩ := hcov_seg t (by omega) ht_lt_End
      rw [hgt] at hidx'_t; dsimp only [isGadOfIdx] at hidx'_t; subst hidx'_t
      rcases hidx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hv_or' with h | h <;> simp [h, hv_in]
    rcases adj_sel_cases G c r _ hadj_i with h0 | hE | ⟨r', hsel'⟩ | ⟨idx₀, side₀, _, hf, hg⟩ |
        ⟨idx₀, side₀, _, hl, hg⟩
    · exact (hnot_vStart h0).elim
    · exact (hnot_vEnd hE).elim
    · exact (hnot_sel r' hsel').elim
    · let v := finGraphPortVertex G idx₀ side₀
      obtain ⟨hinc_pos, hinc0⟩ := head?_incList_getElem0 G v (idx₀, side₀) hf rfl
      obtain ⟨tEnd, htEnd_gt, _, ⟨rEnd, hrEnd⟩, hcov_seg⟩ := walk_incList_chain G c hp v false 0
        hinc_pos (by omega) (by rw [hinc0]; exact hg) (hprev_i _)
      exact hfinish v tEnd rEnd (hrec_C₀ idx₀ side₀ 0 hg) htEnd_gt hrEnd hcov_seg
    · let v := finGraphPortVertex G idx₀ side₀
      obtain ⟨_, hincl⟩ := getLast?_incList_getElemLast G v (idx₀, side₀) hl rfl
      obtain ⟨tEnd, htEnd_gt, _, ⟨rEnd, hrEnd⟩, hcov_seg⟩ := walk_incList_chain G c hp v true
        ((finGraphIncList G v).length - 1) (by omega) (by omega)
        (by rw [hincl]; exact hg) (hprev_i _)
      exact hfinish v tEnd rEnd (hrec_C₀ idx₀ side₀ 5 hg) htEnd_gt hrEnd hcov_seg
  obtain ⟨C, hC_sub, hC_card⟩ :=
    Finset.exists_superset_card_eq hC₀_card (by simpa [Fintype.card_fin] using hcn)
  exact ⟨C, hC_card, fun {u w} hadj ↦
    (hC₀_cov hadj).elim (fun h ↦ Or.inl (hC_sub h)) (fun h ↦ Or.inr (hC_sub h))⟩

/-- Exact faithfulness of Garey and Johnson's reduction: `independentSetToHamiltonianPath I`
admits a Hamiltonian path if and only if `I ∈ independentSetLanguage`. -/
theorem independentSetToHamiltonianPath_mem_iff (I : IndependentSetInstance) :
    independentSetToHamiltonianPath I ∈ finGraphHamPathLanguage ↔ I ∈ independentSetLanguage := by
  rcases I with ⟨G, k⟩; dsimp only [independentSetToHamiltonianPath]; by_cases hk0 : k = 0
  · subst hk0; simp only [↓reduceIte, triangleFinGraph_mem_finGraphHamPathLanguage,
      zero_mem_independentSetLanguage]
  · simp only [hk0, ↓reduceIte]; by_cases hnk : G.1 < k
    · simp only [hnk, ↓reduceIte, bot_fin_two_not_mem_finGraphHamPathLanguage, false_iff,
        mem_independentSetLanguage_iff]
      rintro ⟨s, hs⟩; have hle : s.card ≤ G.1 := by simpa [Fintype.card_fin] using s.card_le_univ
      have := hs.card_eq; omega
    · simp only [hnk, ↓reduceIte]
      rw [mem_independentSetLanguage_iff_exists_vertexCover (Nat.not_lt.mp hnk)]; dsimp only
      by_cases hc0 : G.1 - k = 0
      · simp only [hc0, ↓reduceIte]; by_cases hE0 : (finGraphEdges G).length = 0
        · simp only [hE0, ↓reduceIte, triangleFinGraph_mem_finGraphHamPathLanguage, true_iff]
          exact ⟨∅, by simp, fun {u w} hadj ↦
            ((finGraphEdges_eq_nil_iff G).mp (List.eq_nil_of_length_eq_zero hE0) u w hadj).elim⟩
        · simp only [hE0, ↓reduceIte, bot_fin_two_not_mem_finGraphHamPathLanguage, false_iff]
          rintro ⟨C, hcard, hcov⟩; obtain rfl : C = ∅ := Finset.card_eq_zero.mp hcard
          exact hE0 (by rw [(finGraphEdges_eq_nil_iff G).mpr fun {u w} hadj ↦ by
            rcases hcov hadj with h | h <;> simp at h, List.length_nil])
      · simp only [hc0, ↓reduceIte]; by_cases hE0 : (finGraphEdges G).length = 0
        · simp only [hE0, ↓reduceIte, triangleFinGraph_mem_finGraphHamPathLanguage, true_iff]
          obtain ⟨C, _, hcard⟩ := Finset.exists_subset_card_eq
            (by rw [Finset.card_univ, Fintype.card_fin]; exact Nat.sub_le G.1 k :
              G.1 - k ≤ (Finset.univ : Finset (Fin G.1)).card)
          exact ⟨C, hcard, fun {u w} hadj ↦
            ((finGraphEdges_eq_nil_iff G).mp (List.eq_nil_of_length_eq_zero hE0) u w hadj).elim⟩
        · simp only [hE0, ↓reduceIte, gjGraphFin_mem_finGraphHamPathLanguage_iff]
          exact ⟨exists_vertexCover_of_isHamiltonian G (G.1 - k) (by omega) (Nat.sub_le G.1 k),
            fun ⟨C, hcard, hcov⟩ ↦ exists_isHamiltonian_of_vertexCover G (G.1 - k) (by omega)
              C hcard hcov⟩

end Computability
