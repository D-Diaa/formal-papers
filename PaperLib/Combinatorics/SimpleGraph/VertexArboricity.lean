module

public import PaperLib.Combinatorics.SimpleGraph.FreeColoring
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Girth

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.Lattice.Nat

/-!
# Vertex Arboricity and Nordhaus–Gaddum Bounds

This module defines the vertex arboricity `a(H)` (also known as point arboricity) of a simple graph
and establishes its structural bounds, criticality minimum-degree inequality, Mitchem's (1971)
Nordhaus–Gaddum theorem `a(H) + a(Hᶜ) ≤ ⌈(n + 2) / 2⌉ = (n + 3) / 2`, and equivalence with
`𝒞`-free coloring for the family `𝒞` of all finite `2`-regular simple graphs.

## Main definitions

- `SimpleGraph.AcyclicColorable H k`: `H` admits a vertex `k`-coloring whose color classes
  induce acyclic (forest) subgraphs of `H`.
- `SimpleGraph.vertexArboricity H`: the vertex arboricity `a(H)` of `H`.
- `SimpleGraph.FiniteTwoRegularGraph`, `SimpleGraph.twoRegularFamily`: the indexed family of all
  nonempty finite `2`-regular simple graphs.

## Main results

- `SimpleGraph.isAcyclic_of_maxDegree_le_one`: any finite graph with `Δ ≤ 1` is acyclic.
- `SimpleGraph.vertexArboricity_le_card_add_one_div_two`: `a(H) ≤ (|V(H)| + 1) / 2`.
- `SimpleGraph.vertexArboricity_le_of_two_mul_le`: Lovász-decomposition upper bound
  `Δ(H) + 1 ≤ 2 * k → a(H) ≤ k` (in particular `a(H) ≤ ⌈(Δ(H) + 1) / 2⌉`).
- `SimpleGraph.two_mul_vertexArboricity_sub_one_le_minDegree`: criticality lower bound
  `2 * (a(H) - 1) ≤ δ(H)`.
- `SimpleGraph.vertexArboricity_add_compl_le`: Mitchem's Nordhaus–Gaddum inequality
  `a(H) + a(Hᶜ) ≤ (|V(H)| + 3) / 2` for every finite simple graph `H`.
- `SimpleGraph.freeChromaticNumber_add_compl_le_of_isRegularOfDegree_two` and
  `SimpleGraph.familyFreeChromaticNumber_twoRegularFamily_eq`: `χ_G(H) + χ_G(Hᶜ) ≤ ⌈n / 2⌉ + 1`
  for every nonempty finite `2`-regular graph `G` and `χ_𝒞(H) = a(H)`.
-/

open scoped Finset

namespace SimpleGraph

section VertexArboricity

variable {V V' : Type*}

/-- A graph `H` is **acyclic `k`-colorable** if its vertex set admits a `k`-coloring whose color
classes induce acyclic subgraphs of `H`. -/
@[expose] public def AcyclicColorable (H : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, ∀ i : Fin k, (H.induce {v : V | c v = i}).IsAcyclic

/-- The **vertex arboricity** `a(H)` of `H` is the minimum number of acyclic induced subgraphs
needed to partition `V(H)`. -/
@[expose] public noncomputable def vertexArboricity (H : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | H.AcyclicColorable k}

public theorem acyclicColorable_iff (H : SimpleGraph V) (k : ℕ) :
    H.AcyclicColorable k ↔ ∃ c : V → Fin k, ∀ i : Fin k, (H.induce {v : V | c v = i}).IsAcyclic :=
  Iff.rfl

public theorem vertexArboricity_eq_sInf (H : SimpleGraph V) :
    H.vertexArboricity = sInf {k : ℕ | H.AcyclicColorable k} :=
  rfl

@[simp]
public theorem acyclicColorable_zero_iff (H : SimpleGraph V) :
    H.AcyclicColorable 0 ↔ IsEmpty V := by
  constructor
  · rintro ⟨c, _⟩
    exact ⟨fun v ↦ Fin.elim0 (c v)⟩
  · intro hempty
    exact ⟨fun v ↦ False.elim (hempty.false v), fun i ↦ Fin.elim0 i⟩

theorem acyclicColorable_one_iff (H : SimpleGraph V) :
    H.AcyclicColorable 1 ↔ H.IsAcyclic := by
  constructor
  · rintro ⟨c, hc⟩
    have e : H ≃g H.induce {v : V | c v = 0} :=
      { toFun := fun v ↦ ⟨v, Fin.eq_zero (c v)⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact (Iso.isAcyclic_iff e).mpr (hc 0)
  · intro hacyc
    refine ⟨fun _ ↦ 0, fun i ↦ ?_⟩
    fin_cases i
    exact hacyc.induce {v : V | (fun _ : V ↦ (0 : Fin 1)) v = 0}

theorem AcyclicColorable.mono {H : SimpleGraph V} {m n : ℕ}
    (hmn : m ≤ n) (hc : H.AcyclicColorable m) : H.AcyclicColorable n := by
  obtain ⟨c, hc⟩ := hc
  refine ⟨fun v ↦ Fin.castLE hmn (c v), fun i v w hw ↦ ?_⟩
  by_cases hi : i.1 < m
  · have hfib : {x : V | Fin.castLE hmn (c x) = i} = {x : V | c x = ⟨i.1, hi⟩} := by
      ext x
      simp [Fin.ext_iff]
    let e : (H.induce {x : V | Fin.castLE hmn (c x) = i}) ≃g
        (H.induce {x : V | c x = ⟨i.1, hi⟩}) :=
      { toFun := fun x ↦ ⟨x.1, hfib ▸ x.2⟩
        invFun := fun x ↦ ⟨x.1, hfib.symm ▸ x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact hc ⟨i.1, hi⟩ (w.map e.toHom) (hw.map e.injective)
  · have hval : (c v.1).1 = i.1 := by simpa [Fin.ext_iff] using v.2
    have hlt := (c v.1).2
    omega

theorem AcyclicColorable.of_hom {H₁ : SimpleGraph V} {H₂ : SimpleGraph V'} {k : ℕ}
    (f : H₁ →g H₂) (hinj : Function.Injective f) (hc : H₂.AcyclicColorable k) :
    H₁.AcyclicColorable k := by
  obtain ⟨c, hc⟩ := hc
  refine ⟨c ∘ f, fun i ↦ ?_⟩
  exact (hc i).comap { toFun := fun v ↦ ⟨f v.1, v.2⟩, map_rel' := fun h ↦ f.map_rel h }
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by injection h with h'; obtain rfl := hinj h'; rfl

theorem AcyclicColorable.mono_left {H₁ H₂ : SimpleGraph V} {k : ℕ}
    (hle : H₁ ≤ H₂) (hc : H₂.AcyclicColorable k) : H₁.AcyclicColorable k :=
  hc.of_hom ⟨id, @fun _ _ h ↦ hle h⟩ Function.injective_id

theorem AcyclicColorable.induce {H : SimpleGraph V} {k : ℕ}
    (hc : H.AcyclicColorable k) (s : Set V) : (H.induce s).AcyclicColorable k :=
  hc.of_hom ⟨Subtype.val, fun h ↦ h⟩ Subtype.coe_injective

theorem AcyclicColorable.congr {H₁ : SimpleGraph V} {H₂ : SimpleGraph V'} {k : ℕ}
    (e : H₁ ≃g H₂) : H₁.AcyclicColorable k ↔ H₂.AcyclicColorable k :=
  ⟨fun h ↦ h.of_hom e.symm.toHom e.symm.injective,
   fun h ↦ h.of_hom e.toHom e.injective⟩

/-- Any finite graph of maximum degree at most `1` is acyclic. -/
theorem isAcyclic_of_maxDegree_le_one [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hmax : H.maxDegree ≤ 1) : H.IsAcyclic := by
  classical
  intro v w hw
  have hne := hw.snd_ne_penultimate
  have hadj1 : H.Adj v w.snd := w.adj_snd hw.not_nil
  have hadj2 : H.Adj w.penultimate v := w.adj_penultimate hw.not_nil
  have hmem1 : w.snd ∈ H.neighborFinset v := (H.mem_neighborFinset v w.snd).mpr hadj1
  have hmem2 : w.penultimate ∈ H.neighborFinset v :=
    (H.mem_neighborFinset v w.penultimate).mpr hadj2.symm
  have hsub : ({w.snd, w.penultimate} : Finset V) ⊆ H.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard2 : ({w.snd, w.penultimate} : Finset V).card = 2 :=
    Finset.card_pair hne
  have hdeg : H.degree v ≤ H.maxDegree := H.degree_le_maxDegree v
  have hcard_le := Finset.card_le_card hsub
  rw [hcard2, H.card_neighborFinset_eq_degree] at hcard_le
  omega

/-- Any graph induced on a set of at most `2` vertices is acyclic. -/
theorem isAcyclic_of_pair_set {H : SimpleGraph V} {s : Set V}
    (hpair : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a = b ∨ a = c ∨ b = c) :
    (H.induce s).IsAcyclic := by
  intro v w hw
  have hlen : 3 ≤ w.length := hw.three_le_length
  have h01 : w.getVert 0 ≠ w.getVert 1 := (w.adj_getVert_succ (by omega : 0 < w.length)).ne
  have h02 : w.getVert 0 ≠ w.getVert 2 := fun h02 ↦
    absurd (hw.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) h02) (by decide)
  have h12 : w.getVert 1 ≠ w.getVert 2 := (w.adj_getVert_succ (by omega : 1 < w.length)).ne
  rcases hpair (w.getVert 0).1 (w.getVert 0).2 (w.getVert 1).1 (w.getVert 1).2
      (w.getVert 2).1 (w.getVert 2).2 with h | h | h
  · exact h01 (Subtype.ext h)
  · exact h02 (Subtype.ext h)
  · exact h12 (Subtype.ext h)

/-- Adding a single center vertex `u` to an edgeless finite subset `s` yields an acyclic induced
subgraph (a star graph). -/
theorem isAcyclic_insert_of_maxDegree_zero [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (s : Finset V) (hmax : (H.induce (s : Set V)).maxDegree = 0) (u : V) :
    (H.induce ((insert u s : Finset V) : Set V)).IsAcyclic := by
  intro v w hw
  have hlen : 3 ≤ w.length := hw.three_le_length
  have hex : ∃ k : ℕ, k + 1 ≤ w.length ∧ (w.getVert k).1 ≠ u ∧ (w.getVert (k + 1)).1 ≠ u := by
    by_cases h0 : (w.getVert 0).1 = u
    · refine ⟨1, by omega, ?_, ?_⟩
      · intro h1
        exact (w.adj_getVert_succ (by omega : 0 < w.length)).ne
          (Subtype.ext (h0.trans h1.symm))
      · intro h2
        have h02 : w.getVert 0 = w.getVert 2 := Subtype.ext (h0.trans h2.symm)
        have hinj := hw.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
          (by simp only [Set.mem_ofPred_eq]; omega) h02
        omega
    · by_cases h1 : (w.getVert 1).1 = u
      · refine ⟨2, by omega, ?_, ?_⟩
        · intro h2
          exact (w.adj_getVert_succ (by omega : 1 < w.length)).ne
            (Subtype.ext (h1.trans h2.symm))
        · intro h3
          by_cases hw3 : w.length = 3
          · have h03 : w.getVert 3 = w.getVert 0 := by
              have hlen3 := w.getVert_length
              rw [hw3] at hlen3
              exact hlen3.trans w.getVert_zero.symm
            have h0u : (w.getVert 0).1 = u := by rw [← h03]; exact h3
            exact h0 h0u
          · have h13 : w.getVert 1 = w.getVert 3 := Subtype.ext (h1.trans h3.symm)
            have hinj := hw.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
              (by simp only [Set.mem_ofPred_eq]; omega) h13
            omega
      · exact ⟨0, by omega, h0, h1⟩
  obtain ⟨k, hk, hk0, hk1⟩ := hex
  have hadj : H.Adj (w.getVert k).1 (w.getVert (k + 1)).1 := w.adj_getVert_succ hk
  have hs0 : (w.getVert k).1 ∈ s :=
    (Finset.mem_insert.mp (Finset.mem_coe.mp (w.getVert k).2)).resolve_left hk0
  have hs1 : (w.getVert (k + 1)).1 ∈ s :=
    (Finset.mem_insert.mp (Finset.mem_coe.mp (w.getVert (k + 1)).2)).resolve_left hk1
  have hdeg_pos : 1 ≤ (H.induce (s : Set V)).degree ⟨(w.getVert k).1, hs0⟩ :=
    ((H.induce (s : Set V)).degree_pos_iff_exists_adj (v := ⟨(w.getVert k).1, hs0⟩)).mpr
      ⟨⟨(w.getVert (k + 1)).1, hs1⟩, hadj⟩
  have hdeg_le := (H.induce (s : Set V)).degree_le_maxDegree ⟨(w.getVert k).1, hs0⟩
  omega

private lemma isCycle_of_map {H : SimpleGraph V} {H' : SimpleGraph V'}
    (f : H →g H') {u : V} {w : H.Walk u u}
    (hw : (w.map f).IsCycle) : w.IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨⟨List.Nodup.of_map (Sym2.map f) (Walk.edges_map f w ▸ hw.isTrail.edges_nodup)⟩,
    fun hnil ↦ hw.not_nil (by subst hnil; simp),
    List.Nodup.of_map f ?_⟩
  have hsupp : (List.map f w.support.tail).Nodup := by
    rw [List.map_tail, ← Walk.support_map]
    exact hw.support_nodup
  exact hsupp

/-- Adding a vertex `v` that has at most one neighbor in an acyclic induced subgraph preserves
acyclicity. -/
theorem isAcyclic_insert_of_unique_neighbor {H : SimpleGraph V} {s : Set V}
    (hs : (H.induce s).IsAcyclic) (v : V)
    (huniq : ∀ x ∈ s, ∀ y ∈ s, H.Adj v x → H.Adj v y → x = y) :
    (H.induce (insert v s)).IsAcyclic := by
  classical
  intro u w hw
  let vs : Set V := insert v s
  have hv_vs : v ∈ vs := Set.mem_insert v s
  by_cases hv_mem : (⟨v, hv_vs⟩ : vs) ∈ w.support
  · let v₀ : vs := ⟨v, hv_vs⟩
    let w' := w.rotate v₀ hv_mem
    have hw' : w'.IsCycle := hw.rotate hv_mem
    have hne := hw'.snd_ne_penultimate
    have hadj1 : H.Adj v w'.snd.1 := w'.adj_snd hw'.not_nil
    have hadj2 : H.Adj v w'.penultimate.1 := (w'.adj_penultimate hw'.not_nil).symm
    have hs1 : w'.snd.1 ∈ s :=
      (Set.mem_insert_iff.mp w'.snd.2).resolve_left fun h ↦
        (w'.adj_snd hw'.not_nil).ne (Subtype.ext h.symm)
    have hs2 : w'.penultimate.1 ∈ s :=
      (Set.mem_insert_iff.mp w'.penultimate.2).resolve_left fun h ↦
        (w'.adj_penultimate hw'.not_nil).ne (Subtype.ext h)
    exact hne (Subtype.ext (huniq w'.snd.1 hs1 w'.penultimate.1 hs2 hadj1 hadj2))
  · have hmem_s : ∀ x ∈ w.support, x.1 ∈ s := fun x hx ↦
      (Set.mem_insert_iff.mp x.2).resolve_left fun hxv ↦
        hv_mem ((Subtype.ext hxv.symm : (⟨v, hv_vs⟩ : vs) = x) ▸ hx)
    let wH := w.map (Embedding.induce vs).toHom
    have hwH : wH.IsCycle := hw.map Subtype.coe_injective
    have hmem_H : ∀ y ∈ wH.support, y ∈ s := by
      intro y hy
      rw [Walk.support_map, List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact hmem_s x hx
    let w_s := wH.induce s hmem_H
    have hw_s_map : w_s.map (Embedding.induce s).toHom = wH := Walk.map_induce wH hmem_H
    have hcyc : (w_s.map (Embedding.induce s).toHom).IsCycle := by
      rw [hw_s_map]
      exact hwH
    exact hs w_s (isCycle_of_map (Embedding.induce s).toHom hcyc)

theorem acyclicColorable_of_finite [Finite V] (H : SimpleGraph V) :
    {k : ℕ | H.AcyclicColorable k}.Nonempty := by
  cases nonempty_fintype V
  refine ⟨Fintype.card V, Fintype.equivFin V, fun i ↦ isAcyclic_of_pair_set fun a ha b hb _ _ ↦ ?_⟩
  have ha' : Fintype.equivFin V a = i := ha
  have hb' : Fintype.equivFin V b = i := hb
  exact Or.inl ((Fintype.equivFin V).injective (ha'.trans hb'.symm))

theorem acyclicColorable_vertexArboricity [Finite V] (H : SimpleGraph V) :
    H.AcyclicColorable H.vertexArboricity :=
  Nat.sInf_mem (acyclicColorable_of_finite H)

theorem vertexArboricity_le {H : SimpleGraph V} {k : ℕ} (hc : H.AcyclicColorable k) :
    H.vertexArboricity ≤ k :=
  Nat.sInf_le hc

theorem vertexArboricity_pos [Finite V] [Nonempty V] (H : SimpleGraph V) :
    1 ≤ H.vertexArboricity := by
  by_contra hlt
  have hzero : H.vertexArboricity = 0 := by omega
  have hc := acyclicColorable_vertexArboricity H
  rw [hzero, acyclicColorable_zero_iff] at hc
  exact hc.false (Classical.arbitrary V)

theorem vertexArboricity_le_one_of_isAcyclic {H : SimpleGraph V} (h : H.IsAcyclic) :
    H.vertexArboricity ≤ 1 :=
  vertexArboricity_le ((acyclicColorable_one_iff H).mpr h)

theorem vertexArboricity_eq_one_iff [Finite V] [Nonempty V] (H : SimpleGraph V) :
    H.vertexArboricity = 1 ↔ H.IsAcyclic := by
  constructor
  · intro h1
    have hc := acyclicColorable_vertexArboricity H
    rwa [h1, acyclicColorable_one_iff] at hc
  · intro hacyc
    exact le_antisymm (vertexArboricity_le_one_of_isAcyclic hacyc) (vertexArboricity_pos H)

theorem vertexArboricity_of_hom [Finite V'] {H₁ : SimpleGraph V} {H₂ : SimpleGraph V'}
    (f : H₁ →g H₂) (hinj : Function.Injective f) :
    H₁.vertexArboricity ≤ H₂.vertexArboricity := by
  obtain ⟨c, hc⟩ := acyclicColorable_vertexArboricity H₂
  exact vertexArboricity_le (AcyclicColorable.of_hom f hinj ⟨c, hc⟩)

theorem vertexArboricity_induce_le [Finite V] (H : SimpleGraph V) (s : Set V) :
    (H.induce s).vertexArboricity ≤ H.vertexArboricity := by
  obtain ⟨c, hc⟩ := acyclicColorable_vertexArboricity H
  exact vertexArboricity_le (AcyclicColorable.induce ⟨c, hc⟩ s)

theorem vertexArboricity_congr {H₁ : SimpleGraph V} {H₂ : SimpleGraph V'} (e : H₁ ≃g H₂) :
    H₁.vertexArboricity = H₂.vertexArboricity := by
  simp only [vertexArboricity]
  congr 1
  ext k
  exact AcyclicColorable.congr e

/-- Partitioning any finite graph `H` into pairs shows `a(H) ≤ (|V(H)| + 1) / 2`. -/
theorem vertexArboricity_le_card_add_one_div_two [Fintype V] (H : SimpleGraph V) :
    H.vertexArboricity ≤ (Fintype.card V + 1) / 2 := by
  let e := Fintype.equivFin V
  refine vertexArboricity_le ⟨fun v ↦ ⟨(e v).1 / 2, by omega⟩, fun i ↦
    isAcyclic_of_pair_set fun a ha b hb c hc ↦ ?_⟩
  have ha' : (e a).1 / 2 = i.1 := Fin.mk.inj ha
  have hb' : (e b).1 / 2 = i.1 := Fin.mk.inj hb
  have hc' : (e c).1 / 2 = i.1 := Fin.mk.inj hc
  rcases show (e a).1 = (e b).1 ∨ (e a).1 = (e c).1 ∨ (e b).1 = (e c).1 by omega with
    h | h | h
  · exact Or.inl (e.injective (Fin.ext h))
  · exact Or.inr (Or.inl (e.injective (Fin.ext h)))
  · exact Or.inr (Or.inr (e.injective (Fin.ext h)))

/-- **Lovász's decomposition upper bound for vertex arboricity**: if `Δ(H) + 1 ≤ 2 * k`, then
`a(H) ≤ k` (in particular `a(H) ≤ (Δ(H) + 2) / 2`). -/
theorem vertexArboricity_le_of_two_mul_le [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (k : ℕ) (hk_mul : H.maxDegree + 1 ≤ 2 * k) : H.vertexArboricity ≤ k := by
  have hk_pos : 1 ≤ k := by omega
  have hlt : H.maxDegree < ∑ _ : Fin k, ((1 : ℕ) + 1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  obtain ⟨c, hc⟩ := exists_coloring_maxDegree_induce_le H hk_pos (fun _ : Fin k ↦ 1) hlt
  exact vertexArboricity_le ⟨c, fun i ↦ isAcyclic_of_maxDegree_le_one _ (hc i)⟩

/-- Criticality lower bound for vertex arboricity: if deleting any vertex reduces `a(H)`, then
`2 * (a(H) - 1) ≤ δ(H)`. -/
theorem two_mul_vertexArboricity_sub_one_le_minDegree [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj]
    (hcrit : ∀ v : V, (H.induce {w : V | w ≠ v}).vertexArboricity ≤ H.vertexArboricity - 1) :
    2 * (H.vertexArboricity - 1) ≤ H.minDegree := by
  classical
  set k := H.vertexArboricity
  rcases le_or_gt k 1 with hk1 | hk2
  · have hsub : k - 1 = 0 := by omega
    rw [hsub, mul_zero]
    exact Nat.zero_le _
  · have hne_V : Nonempty V := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have hk0 : k ≤ 0 := vertexArboricity_le ((acyclicColorable_zero_iff H).mpr hempty)
      omega
    obtain ⟨v, hv_deg⟩ := H.exists_minimal_degree_vertex
    rw [hv_deg]
    by_contra! hlt
    have hk_sub : (H.induce {w : V | w ≠ v}).vertexArboricity ≤ k - 1 := hcrit v
    obtain ⟨c, hc⟩ := (acyclicColorable_vertexArboricity (H.induce {w : V | w ≠ v})).mono hk_sub
    let colCount : Fin (k - 1) → ℕ := fun j ↦
      #((H.neighborFinset v).filter fun w ↦ ∃ h : w ≠ v, c ⟨w, h⟩ = j)
    have hex_j : ∃ j : Fin (k - 1), colCount j < 2 := by
      by_contra! hge
      have hdisj : ((Finset.univ : Finset (Fin (k - 1))) : Set (Fin (k - 1))).PairwiseDisjoint
          fun j ↦ (H.neighborFinset v).filter fun w ↦ ∃ h : w ≠ v, c ⟨w, h⟩ = j := by
        intro j₁ _ j₂ _ hne
        refine Finset.disjoint_filter.mpr fun w _ ⟨h1, hc1⟩ ⟨h2, hc2⟩ ↦ ?_
        have h12 : h1 = h2 := Subsingleton.elim h1 h2
        rw [h12] at hc1
        exact hne (hc1.symm.trans hc2)
      have hsum : 2 * (k - 1) ≤ H.degree v := calc
        2 * (k - 1)
            = ∑ _ : Fin (k - 1), (2 : ℕ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
        _ ≤ ∑ j : Fin (k - 1), colCount j := Finset.sum_le_sum fun j _ ↦ hge j
        _ = #((Finset.univ : Finset (Fin (k - 1))).biUnion fun j ↦
              (H.neighborFinset v).filter fun w ↦ ∃ h : w ≠ v, c ⟨w, h⟩ = j) :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ #(H.neighborFinset v) :=
            Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
        _ = H.degree v := H.card_neighborFinset_eq_degree v
      omega
    obtain ⟨j₀, hj₀⟩ := hex_j
    let c' : V → Fin (k - 1) := fun w ↦ if h : w = v then j₀ else c ⟨w, h⟩
    have hc' : H.AcyclicColorable (k - 1) := by
      refine ⟨c', fun j ↦ ?_⟩
      by_cases hj : j = j₀
      · rw [hj]
        have hset : {w : V | c' w = j₀} = insert v {w : V | ∃ h : w ≠ v, c ⟨w, h⟩ = j₀} := by
          ext w
          by_cases hwv : w = v
          · simp [c', hwv]
          · simp [c', hwv]
        have hsub_acyc :
            (H.induce {w : V | ∃ h : w ≠ v, c ⟨w, h⟩ = j₀}).IsAcyclic := by
          refine (hc j₀).comap
            { toFun := fun w ↦ ⟨⟨w.1, w.2.1⟩, w.2.2⟩, map_rel' := fun h ↦ h }
            fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by injection h with h'; injection h' with h''; subst h''; rfl
        have huniq : ∀ x ∈ ({w : V | ∃ h : w ≠ v, c ⟨w, h⟩ = j₀} : Set V),
            ∀ y ∈ ({w : V | ∃ h : w ≠ v, c ⟨w, h⟩ = j₀} : Set V),
            H.Adj v x → H.Adj v y → x = y := by
          rintro x ⟨hxv, hcx⟩ y ⟨hyv, hcy⟩ hadjx hadjy
          by_contra hxy
          have hmemx : x ∈ (H.neighborFinset v).filter fun w ↦ ∃ h : w ≠ v, c ⟨w, h⟩ = j₀ :=
            Finset.mem_filter.mpr ⟨(H.mem_neighborFinset v x).mpr hadjx, hxv, hcx⟩
          have hmemy : y ∈ (H.neighborFinset v).filter fun w ↦ ∃ h : w ≠ v, c ⟨w, h⟩ = j₀ :=
            Finset.mem_filter.mpr ⟨(H.mem_neighborFinset v y).mpr hadjy, hyv, hcy⟩
          have h2 : 2 ≤ colCount j₀ := by
            have hsub : ({x, y} : Finset V) ⊆
                (H.neighborFinset v).filter fun w ↦ ∃ h : w ≠ v, c ⟨w, h⟩ = j₀ := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_pair hxy] at hcard
            exact hcard
          omega
        let e : (H.induce {w : V | c' w = j₀}) ≃g
            (H.induce (insert v {w : V | ∃ h : w ≠ v, c ⟨w, h⟩ = j₀})) :=
          { toFun := fun w ↦ ⟨w.1, hset ▸ w.2⟩
            invFun := fun w ↦ ⟨w.1, hset.symm ▸ w.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        exact (Iso.isAcyclic_iff e).mpr
          (isAcyclic_insert_of_unique_neighbor hsub_acyc v huniq)
      · refine (hc j).comap
          { toFun := fun w ↦
              have hwv : w.1 ≠ v := fun h ↦ hj (by
                have hp : c' w.1 = j := w.2
                simp only [c', h] at hp
                exact hp.symm)
              ⟨⟨w.1, hwv⟩, by
                have hp : c' w.1 = j := w.2
                simpa [c', hwv] using hp⟩
            map_rel' := fun h ↦ h }
          fun x y h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h)
    have hle_k := vertexArboricity_le hc'
    omega

/-- **Mitchem's (1971) Nordhaus–Gaddum theorem for vertex arboricity**:
for every finite simple graph `H` on `n` vertices, `a(H) + a(Hᶜ) ≤ ⌈(n + 2) / 2⌉ = (n + 3) / 2`. -/
theorem vertexArboricity_add_compl_le [Fintype V] (H : SimpleGraph V) :
    H.vertexArboricity + Hᶜ.vertexArboricity ≤ (Fintype.card V + 3) / 2 := by
  classical
  set n := Fintype.card V
  set t₁ := H.vertexArboricity
  rcases le_or_gt t₁ 1 with ht1 | ht2
  · have ht2_le := vertexArboricity_le_card_add_one_div_two Hᶜ
    omega
  · have hex_min : ∃ S : Finset V, (H.induce (S : Set V)).vertexArboricity = t₁ ∧
        ∀ v ∈ S, (H.induce ((S.erase v : Finset V) : Set V)).vertexArboricity ≤ t₁ - 1 := by
      let P : ℕ → Prop := fun m ↦ ∃ S : Finset V, S.card ≤ m ∧
        (H.induce (S : Set V)).vertexArboricity = t₁
      have hP_top : P n := by
        refine ⟨Finset.univ, by simp [n], vertexArboricity_congr ?_⟩
        exact { toFun := fun x ↦ x.1
                invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl
                map_rel_iff' := Iff.rfl }
      obtain ⟨m, hm, hm_min⟩ : ∃ m, P m ∧ ∀ m' < m, ¬ P m' :=
        ⟨Nat.find ⟨n, hP_top⟩, Nat.find_spec ⟨n, hP_top⟩, fun m' hm' ↦ Nat.find_min ⟨n, hP_top⟩ hm'⟩
      obtain ⟨S, _, hS_eq⟩ := hm
      refine ⟨S, hS_eq, fun v hv ↦ ?_⟩
      by_contra! hgt
      have hle_t1 : (H.induce ((S.erase v : Finset V) : Set V)).vertexArboricity ≤ t₁ := by
        rw [← hS_eq]
        refine vertexArboricity_of_hom (H₁ := H.induce ((S.erase v : Finset V) : Set V))
          (H₂ := H.induce (S : Set V))
          ⟨fun x ↦ ⟨x.1, Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp x.2))⟩,
            fun h ↦ h⟩
          fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by injection h with h'; exact Subtype.ext h'
      have heq_t1 : (H.induce ((S.erase v : Finset V) : Set V)).vertexArboricity = t₁ := by omega
      have herase_card : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hv
      have hSpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨v, hv⟩
      exact hm_min (S.card - 1) (by omega) ⟨S.erase v, by omega, heq_t1⟩
    obtain ⟨S, hS_eq, hS_min⟩ := hex_min
    let F := H.induce (S : Set V)
    have hcrit_F : 2 * (t₁ - 1) ≤ F.minDegree := by
      have hcrit' : ∀ x : S,
          (F.induce {y : S | y ≠ x}).vertexArboricity ≤ F.vertexArboricity - 1 := by
        rintro ⟨v, hv⟩
        rw [hS_eq]
        refine (vertexArboricity_of_hom ?_ ?_).trans (hS_min v hv)
        · exact ⟨fun ⟨⟨w, hwS⟩, hwne⟩ ↦
            ⟨w, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h ↦ hwne (Subtype.ext h), hwS⟩)⟩,
            fun h ↦ h⟩
        · rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h
          injection h with h'
          exact Subtype.ext (Subtype.ext h')
      have hmin := two_mul_vertexArboricity_sub_one_le_minDegree F hcrit'
      rwa [hS_eq] at hmin
    set n₁ := S.card
    have hS_ne : Nonempty S := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have h0 : F.vertexArboricity ≤ 0 :=
        vertexArboricity_le ((acyclicColorable_zero_iff F).mpr hempty)
      have hF_eq : F.vertexArboricity = t₁ := hS_eq
      omega
    have hcard_S : Fintype.card (S : Set V) = n₁ :=
      (Fintype.card_congr (Equiv.refl _)).trans (Fintype.card_coe S)
    have hn₁_pos : 1 ≤ n₁ := by
      have hpos : 0 < Fintype.card (S : Set V) := Fintype.card_pos
      omega
    obtain ⟨x₀, hx₀⟩ := F.exists_minimal_degree_vertex
    have hF_min_le : F.minDegree ≤ n₁ - 1 := by
      rw [hx₀]
      have hsub : F.neighborFinset x₀ ⊆ Finset.univ.erase x₀ := by
        intro y hy
        rw [Finset.mem_erase]
        exact ⟨(F.mem_neighborFinset x₀ y).mp hy |>.ne.symm, Finset.mem_univ y⟩
      have hle := Finset.card_le_card hsub
      rw [F.card_neighborFinset_eq_degree x₀, Finset.card_erase_of_mem (Finset.mem_univ x₀),
        Finset.card_univ] at hle
      omega
    have hFc_max : Fᶜ.maxDegree ≤ n₁ - 1 - F.minDegree := by
      refine Fᶜ.maxDegree_le_of_forall_degree_le _ fun x ↦ ?_
      have hdeg_compl := F.degree_compl x
      have hmin_x : F.minDegree ≤ F.degree x := F.minDegree_le_degree x
      omega
    rcases Nat.even_or_odd' n₁ with ⟨m, hn₁ | hn₁⟩
    · -- Even `n₁ = 2 * m`
      have htm : t₁ ≤ m := by omega
      have hFc_bound : Fᶜ.maxDegree + 1 ≤ 2 * (m - t₁ + 1) := by omega
      have hFc_va : Fᶜ.vertexArboricity ≤ m - t₁ + 1 :=
        vertexArboricity_le_of_two_mul_le Fᶜ (m - t₁ + 1) hFc_bound
      let R : Finset V := Finset.univ \ S
      have hR_card : R.card = n - 2 * m := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
        change n - n₁ = n - 2 * m
        rw [hn₁]
      have hcard_R : Fintype.card (R : Set V) = R.card :=
        (Fintype.card_congr (Equiv.refl _)).trans (Fintype.card_coe R)
      have hR_va : (Hᶜ.induce (R : Set V)).vertexArboricity ≤ (n - 2 * m + 1) / 2 := by
        have h := vertexArboricity_le_card_add_one_div_two (Hᶜ.induce (R : Set V))
        rw [hcard_R, hR_card] at h
        exact h
      have hFc_iso : Fᶜ ≃g Hᶜ.induce (S : Set V) :=
        { toFun := fun x ↦ x
          invFun := fun x ↦ x
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := @fun _ _ ↦ by simp [F] }
      have hHc_S : (Hᶜ.induce (S : Set V)).vertexArboricity ≤ m - t₁ + 1 := by
        rwa [← vertexArboricity_congr hFc_iso]
      obtain ⟨cS, hcS⟩ := (acyclicColorable_vertexArboricity (Hᶜ.induce (S : Set V))).mono hHc_S
      obtain ⟨cR, hcR⟩ := (acyclicColorable_vertexArboricity (Hᶜ.induce (R : Set V))).mono hR_va
      let kS := m - t₁ + 1
      let kR := (n - 2 * m + 1) / 2
      have hkS : kS = m - t₁ + 1 := rfl
      have hkR : kR = (n - 2 * m + 1) / 2 := rfl
      have hHc_le : Hᶜ.vertexArboricity ≤ kS + kR := by
        refine vertexArboricity_le
          ⟨fun v ↦ if hv : v ∈ S then Fin.castAdd kR (cS ⟨v, hv⟩)
            else Fin.natAdd kS (cR ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩), fun i ↦ ?_⟩
        cases i using Fin.addCases with
        | left j =>
          refine (hcS j).comap
            { toFun := fun v ↦
                have hvs : v.1 ∈ S := by
                  by_contra hns
                  have hval : kS + (cR ⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v.1, hns⟩⟩).1 =
                      j.1 := by
                    simpa [hns, Fin.ext_iff, Fin.val_natAdd] using v.2
                  have hj := j.isLt
                  omega
                ⟨⟨v.1, hvs⟩, by
                  have hval : (cS ⟨v.1, hvs⟩).1 = j.1 := by
                    simpa [hvs, Fin.ext_iff, Fin.val_castAdd] using v.2
                  exact Fin.ext hval⟩
              map_rel' := fun h ↦ h }
            fun x y h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h)
        | right j =>
          refine (hcR j).comap
            { toFun := fun v ↦
                have hvs : v.1 ∉ S := fun hs ↦ by
                  have hval : (cS ⟨v.1, hs⟩).1 = kS + j.1 := by
                    simpa [hs, Fin.ext_iff, Fin.val_natAdd] using v.2
                  have hlt := (cS ⟨v.1, hs⟩).isLt
                  omega
                ⟨⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v.1, hvs⟩⟩, by
                  have hval : kS + (cR ⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v.1, hvs⟩⟩).1 =
                      kS + j.1 := by
                    simpa [hvs, Fin.ext_iff, Fin.val_natAdd] using v.2
                  exact Fin.ext (by omega)⟩
              map_rel' := fun h ↦ h }
            fun x y h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h)
      have h2m_le_n : 2 * m ≤ n := by
        have hsub : S.card ≤ (Finset.univ : Finset V).card := Finset.card_le_univ S
        rw [Finset.card_univ] at hsub
        change n₁ ≤ n at hsub
        omega
      omega
    · -- Odd `n₁ = 2 * m + 1`
      have htm : t₁ ≤ m + 1 := by omega
      let c := m + 1 - t₁ + 1
      have hc_eq : c = m + 1 - t₁ + 1 := rfl
      have hc_pos : 1 ≤ c := by omega
      let d : Fin c → ℕ := fun i ↦ if i.1 + 1 < c then 1 else 0
      have hsum_d : ∑ i : Fin c, (d i + 1) = 2 * (m + 1 - t₁) + 1 := by
        have hfin : ∑ i : Fin c, (d i + 1) = ∑ i : Fin c, if i.1 + 1 < c then 2 else 1 :=
          Finset.sum_congr rfl fun i _ ↦ by dsimp [d]; split_ifs <;> rfl
        rw [hfin]
        let lastFin : Fin c := ⟨c - 1, by omega⟩
        have hsplit : (Finset.univ : Finset (Fin c)) =
            insert lastFin ((Finset.univ : Finset (Fin c)).erase lastFin) :=
          (Finset.insert_erase (Finset.mem_univ _)).symm
        rw [hsplit, Finset.sum_insert (Finset.notMem_erase _ _)]
        have hlast : (if lastFin.1 + 1 < c then (2 : ℕ) else 1) = 1 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp [lastFin]; omega)
        have hrest : (∑ i ∈ (Finset.univ : Finset (Fin c)).erase lastFin,
            if i.1 + 1 < c then (2 : ℕ) else 1) =
            ∑ _ ∈ (Finset.univ : Finset (Fin c)).erase lastFin, (2 : ℕ) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne : i ≠ lastFin := Finset.ne_of_mem_erase hi
          have hi_lt := i.isLt
          have hne_val : i.1 ≠ c - 1 := fun h ↦ hne (Fin.ext h)
          have hlt : i.1 + 1 < c := by omega
          simp [hlt]
        have hcard_fin : ((Finset.univ : Finset (Fin c)).erase lastFin).card = c - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        rw [hlast, hrest, Finset.sum_const, hcard_fin, smul_eq_mul]
        omega
      have hdeg_lt : Fᶜ.maxDegree < ∑ i : Fin c, (d i + 1) := by omega
      obtain ⟨col, hcol⟩ := exists_coloring_maxDegree_induce_le Fᶜ hc_pos d hdeg_lt
      let last : Fin c := ⟨c - 1, by omega⟩
      have hlast_max : (Fᶜ.induce {x : S | col x = last}).maxDegree = 0 := by
        have h := hcol last
        have hd : d last = 0 := by
          dsimp [d, last]
          exact ite_eq_right_iff.mpr fun h' ↦ absurd h' (by omega)
        rw [hd] at h
        exact Nat.eq_zero_of_le_zero h
      let Wlast : Finset V := S.filter fun v ↦ ∃ hv : v ∈ S, col ⟨v, hv⟩ = last
      have hWlast_max : (Hᶜ.induce (Wlast : Set V)).maxDegree = 0 := by
        refine le_antisymm
          ((Hᶜ.induce (Wlast : Set V)).maxDegree_le_of_forall_degree_le 0 fun ⟨v, hv⟩ ↦ ?_)
          (Nat.zero_le _)
        have hvW : v ∈ Wlast := hv
        obtain ⟨hvS, hcolv⟩ := (Finset.mem_filter.mp hvW).2
        have hdeg_le : (Hᶜ.induce (Wlast : Set V)).degree ⟨v, hv⟩ ≤
            (Fᶜ.induce {x : S | col x = last}).degree ⟨⟨v, hvS⟩, hcolv⟩ := by
          refine Finset.card_le_card_of_injOn
            (fun y ↦ ⟨⟨y.1, (Finset.mem_filter.mp (Finset.mem_coe.mp y.2)).1⟩,
              (Finset.mem_filter.mp (Finset.mem_coe.mp y.2)).2.2⟩) ?_ ?_
          · intro y hy
            rw [Finset.mem_coe, mem_neighborFinset] at hy ⊢
            exact ⟨fun heq ↦ hy.1 (congrArg (fun z : S ↦ z.1) heq), hy.2⟩
          · intro y₁ _ y₂ _ h
            have hy_eq : y₁.1 = y₂.1 :=
              congrArg (fun z : {x : S | col x = last} ↦ z.1.1) h
            exact Subtype.ext hy_eq
        have hle := (Fᶜ.induce {x : S | col x = last}).degree_le_maxDegree ⟨⟨v, hvS⟩, hcolv⟩
        omega
      let R0 : Finset V := Finset.univ \ S
      by_cases hR0_empty : R0 = ∅
      · -- Case `n₁ = n`, no vertices outside `S`
        have hS_eq_univ : S = Finset.univ := by
          ext v
          refine ⟨fun _ ↦ Finset.mem_univ v, fun hv ↦ ?_⟩
          by_contra hns
          have hmem : v ∈ R0 := Finset.mem_sdiff.mpr ⟨hv, hns⟩
          rw [hR0_empty] at hmem
          exact Finset.notMem_empty v hmem
        have hn_eq : n = 2 * m + 1 := by
          change (Finset.univ : Finset V).card = 2 * m + 1
          rw [← hS_eq_univ]
          exact hn₁
        have hHc_va : Hᶜ.vertexArboricity ≤ c := by
          refine vertexArboricity_le ⟨fun v ↦ col ⟨v, hS_eq_univ ▸ Finset.mem_univ v⟩, fun i ↦ ?_⟩
          let φ : (Hᶜ.induce {v : V | col ⟨v, hS_eq_univ ▸ Finset.mem_univ v⟩ = i}) →g
              (Fᶜ.induce {x : S | col x = i}) :=
            { toFun := fun x ↦ ⟨⟨x.1, hS_eq_univ ▸ Finset.mem_univ x.1⟩, x.2⟩
              map_rel' := @fun x y h ↦
                ⟨fun heq ↦ h.1 (congrArg (fun z : S ↦ z.1) heq), h.2⟩ }
          refine (isAcyclic_of_maxDegree_le_one _
            ((hcol i).trans (by dsimp [d]; split_ifs <;> omega))).comap
            φ fun x y h ↦ by
              have hx_eq : x.1 = y.1 := congrArg (fun z : {x : S | col x = i} ↦ z.1.1) h
              exact Subtype.ext hx_eq
        have hHc_le2 : Hᶜ.vertexArboricity ≤ m + 1 - t₁ + 1 := by simpa [c] using hHc_va
        have hdiv : (n + 3) / 2 = m + 2 := by rw [hn_eq]; omega
        omega
      · -- Case `R0` nonempty: merge one vertex `u₀ ∈ R0` into `Wlast`
        obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hR0_empty
        have hu₀_notS : u₀ ∉ S := (Finset.mem_sdiff.mp hu₀).2
        have hstar : (Hᶜ.induce ((insert u₀ Wlast : Finset V) : Set V)).IsAcyclic :=
          isAcyclic_insert_of_maxDegree_zero Hᶜ Wlast hWlast_max u₀
        let R := R0.erase u₀
        have hR_card : R.card = n - (2 * m + 1) - 1 := by
          rw [Finset.card_erase_of_mem hu₀, Finset.card_sdiff_of_subset (Finset.subset_univ S),
            Finset.card_univ]
          change n - n₁ - 1 = n - (2 * m + 1) - 1
          rw [hn₁]
        have hcard_R : Fintype.card (R : Set V) = R.card :=
          (Fintype.card_congr (Equiv.refl _)).trans (Fintype.card_coe R)
        have hR_va : (Hᶜ.induce (R : Set V)).vertexArboricity ≤ (R.card + 1) / 2 := by
          have h := vertexArboricity_le_card_add_one_div_two (Hᶜ.induce (R : Set V))
          rwa [hcard_R] at h
        obtain ⟨cR, hcR⟩ := (acyclicColorable_vertexArboricity (Hᶜ.induce (R : Set V))).mono hR_va
        let kR := (R.card + 1) / 2
        have hkR : kR = (R.card + 1) / 2 := rfl
        let fcol : V → Fin (c + kR) := fun v ↦
          if hv : v ∈ S then Fin.castAdd kR (col ⟨v, hv⟩)
          else if hvu : v = u₀ then Fin.castAdd kR last
          else Fin.natAdd c (cR ⟨v, Finset.mem_erase.mpr
            ⟨hvu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩⟩)
        have hfcol_S : ∀ (v : V) (hv : v ∈ S), fcol v = Fin.castAdd kR (col ⟨v, hv⟩) :=
          fun v hv ↦ by simp [fcol, hv]
        have hfcol_u₀ : fcol u₀ = Fin.castAdd kR last := by
          simp [fcol, hu₀_notS]
        have hfcol_R : ∀ (v : V) (hv : v ∈ R), fcol v = Fin.natAdd c (cR ⟨v, hv⟩) := by
          intro v hv
          have hne : v ≠ u₀ := (Finset.mem_erase.mp hv).1
          have hnS : v ∉ S := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv).2).2
          simp [fcol, hnS, hne]
        have hcast_ne_nat : ∀ (a : Fin c) (b : Fin kR), Fin.castAdd kR a ≠ Fin.natAdd c b := by
          intro a b h
          have hv := congrArg Fin.val h
          rw [Fin.val_castAdd, Fin.val_natAdd] at hv
          have ha := a.isLt
          omega
        have hHc_va : Hᶜ.vertexArboricity ≤ c + kR := by
          refine vertexArboricity_le ⟨fcol, fun i ↦ ?_⟩
          cases i using Fin.addCases with
          | left j =>
            by_cases hj : j = last
            · subst hj
              have hmem_star : ∀ v : V, fcol v = Fin.castAdd kR last →
                  v ∈ ((insert u₀ Wlast : Finset V) : Set V) := by
                intro v hv
                by_cases hvS : v ∈ S
                · rw [hfcol_S v hvS] at hv
                  have hval : (Fin.castAdd kR (col ⟨v, hvS⟩)).1 = (Fin.castAdd kR last).1 :=
                    congrArg Fin.val hv
                  rw [Fin.val_castAdd, Fin.val_castAdd] at hval
                  have hcolv : col ⟨v, hvS⟩ = last := Fin.ext hval
                  exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                    (Finset.mem_filter.mpr ⟨hvS, hvS, hcolv⟩))
                · by_cases hvu : v = u₀
                  · exact hvu ▸ Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
                  · have hvR : v ∈ R :=
                      Finset.mem_erase.mpr ⟨hvu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩⟩
                    rw [hfcol_R v hvR] at hv
                    exact False.elim (hcast_ne_nat last (cR ⟨v, hvR⟩) hv.symm)
              let φ : (Hᶜ.induce {v : V | fcol v = Fin.castAdd kR last}) →g
                  (Hᶜ.induce ((insert u₀ Wlast : Finset V) : Set V)) :=
                { toFun := fun ⟨v, hv⟩ ↦ ⟨v, hmem_star v hv⟩
                  map_rel' := fun h ↦ h }
              exact hstar.comap φ fun x y h ↦ by
                have hxy : (x : V) = y := congrArg (fun z : ↑(insert u₀ Wlast) ↦ (z : V)) h
                exact Subtype.ext hxy
            · have hj_lt_last : j.1 + 1 < c := by
                have hjlt := j.isLt
                have hjne : j.1 ≠ c - 1 := fun h ↦ hj (Fin.ext h)
                omega
              have hacyc_j : (Fᶜ.induce {x : S | col x = j}).IsAcyclic :=
                isAcyclic_of_maxDegree_le_one _ ((hcol j).trans (by simp [d, hj_lt_last]))
              have hmemS : ∀ v : V, fcol v = Fin.castAdd kR j → v ∈ S := by
                intro v hv
                by_contra hnS
                by_cases hvu : v = u₀
                · rw [hvu, hfcol_u₀] at hv
                  have hval : (Fin.castAdd kR last).1 = (Fin.castAdd kR j).1 :=
                    congrArg Fin.val hv
                  rw [Fin.val_castAdd, Fin.val_castAdd] at hval
                  exact hj (Fin.ext hval).symm
                · have hvR : v ∈ R :=
                    Finset.mem_erase.mpr ⟨hvu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnS⟩⟩
                  rw [hfcol_R v hvR] at hv
                  exact hcast_ne_nat j (cR ⟨v, hvR⟩) hv.symm
              have hcolS : ∀ (v : V) (hv : fcol v = Fin.castAdd kR j),
                  col ⟨v, hmemS v hv⟩ = j := fun v hv ↦ by
                have hv' := hv
                rw [hfcol_S v (hmemS v hv)] at hv'
                have hval : (Fin.castAdd kR (col ⟨v, hmemS v hv⟩)).1 = (Fin.castAdd kR j).1 :=
                  congrArg Fin.val hv'
                rw [Fin.val_castAdd, Fin.val_castAdd] at hval
                exact Fin.ext hval
              let φ : (Hᶜ.induce {v : V | fcol v = Fin.castAdd kR j}) →g
                  (Fᶜ.induce {x : S | col x = j}) :=
                { toFun := fun ⟨v, hv⟩ ↦ ⟨⟨v, hmemS v hv⟩, hcolS v hv⟩
                  map_rel' := @fun x y h ↦
                    ⟨fun heq ↦ h.1 (congrArg (fun z : S ↦ z.1) heq), h.2⟩ }
              exact hacyc_j.comap φ fun x y h ↦ by
                have hxy : x.1 = y.1 := congrArg (fun z : {x : S | col x = j} ↦ z.1.1) h
                exact Subtype.ext hxy
          | right j =>
            have hmemR : ∀ v : V, fcol v = Fin.natAdd c j → v ∈ R := by
              intro v hv
              by_cases hvS : v ∈ S
              · rw [hfcol_S v hvS] at hv
                exact False.elim (hcast_ne_nat (col ⟨v, hvS⟩) j hv)
              · by_cases hvu : v = u₀
                · rw [hvu, hfcol_u₀] at hv
                  exact False.elim (hcast_ne_nat last j hv)
                · exact Finset.mem_erase.mpr
                    ⟨hvu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩⟩
            have hcolR : ∀ (v : V) (hv : fcol v = Fin.natAdd c j),
                cR ⟨v, hmemR v hv⟩ = j := fun v hv ↦ by
              have hv' := hv
              rw [hfcol_R v (hmemR v hv)] at hv'
              have hval : (Fin.natAdd c (cR ⟨v, hmemR v hv⟩)).1 = (Fin.natAdd c j).1 :=
                congrArg Fin.val hv'
              rw [Fin.val_natAdd, Fin.val_natAdd] at hval
              exact Fin.ext (by omega)
            let φ : (Hᶜ.induce {v : V | fcol v = Fin.natAdd c j}) →g
                ((Hᶜ.induce (R : Set V)).induce {w : R | cR w = j}) :=
              { toFun := fun ⟨v, hv⟩ ↦ ⟨⟨v, hmemR v hv⟩, hcolR v hv⟩
                map_rel' := fun h ↦ h }
            exact (hcR j).comap φ fun x y h ↦ by
              have hxy : x.1 = y.1 := congrArg (fun z : {w : R | cR w = j} ↦ z.1.1) h
              exact Subtype.ext hxy
        have h2m1_lt_n : 2 * m + 1 < n := by
          by_contra! hle
          have hsub : S.card ≤ (Finset.univ : Finset V).card := Finset.card_le_univ S
          have hcard_univ : (Finset.univ : Finset V).card = n := Finset.card_univ
          have hcard_le : S.card = (Finset.univ : Finset V).card := by
            change n₁ = (Finset.univ : Finset V).card
            omega
          have heq : S = Finset.univ := Finset.eq_univ_of_card S (by omega)
          exact hu₀_notS (heq ▸ Finset.mem_univ u₀)
        have hR1 : R.card + 1 = n - 2 * m - 1 := by omega
        have hkR_eq : kR = (n - 2 * m - 1) / 2 := by rw [hkR, hR1]
        have hHc_le2 : Hᶜ.vertexArboricity ≤ (m + 1 - t₁ + 1) + (n - 2 * m - 1) / 2 := by
          simpa [c, hkR_eq] using hHc_va
        have hdiv_eq : m + 2 + (n - 2 * m - 1) / 2 = (n + 3) / 2 := by
          have h2 : n + 3 = 2 * (m + 2) + (n - 2 * m - 1) := by omega
          rw [h2, Nat.mul_add_div (by omega : 0 < 2)]
        have hsum_c : t₁ + (m + 1 - t₁ + 1) = m + 2 := by omega
        calc t₁ + Hᶜ.vertexArboricity
            ≤ t₁ + ((m + 1 - t₁ + 1) + (n - 2 * m - 1) / 2) := Nat.add_le_add_left hHc_le2 t₁
          _ = (t₁ + (m + 1 - t₁ + 1)) + (n - 2 * m - 1) / 2 := (Nat.add_assoc _ _ _).symm
          _ = m + 2 + (n - 2 * m - 1) / 2 := by rw [hsum_c]
          _ = (n + 3) / 2 := hdiv_eq

end VertexArboricity

section TwoRegularFamily

variable {W V : Type*}

/-- A nonempty finite simple graph `G` is **`2`-regular** if every vertex has degree `2`.
Every connected component of `G` contains a cycle, so `G` is never acyclic. -/
theorem not_isAcyclic_of_isRegularOfDegree_two [Fintype W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 2) :
    ¬ G.IsAcyclic := by
  classical
  intro hacyc
  let C := G.connectedComponentMk (Classical.arbitrary W)
  let T := C.toSimpleGraph
  cases nonempty_fintype C
  have hconn : T.Connected := C.connected_toSimpleGraph
  have hTacyc : T.IsAcyclic := hacyc.comap C.toSimpleGraph_hom fun _ _ h ↦ Subtype.ext h
  have htree : T.IsTree := ⟨hconn, hTacyc⟩
  have hTreg : ∀ x : C, T.degree x = 2 := fun ⟨x, hx⟩ ↦ by
    have hdeg_G : G.degree x = 2 := hreg x
    have hcard : T.degree ⟨x, hx⟩ = G.degree x := by
      rw [← T.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ ↦ y.1)
        (fun y hy ↦ (G.mem_neighborFinset x y.1).mpr ((T.mem_neighborFinset ⟨x, hx⟩ y).mp hy))
        (fun _ _ _ _ h ↦ Subtype.ext h)
        fun y hy ↦ ⟨⟨y, by
          have hadj : G.Adj x y := (G.mem_neighborFinset x y).mp hy
          have hcomp : G.connectedComponentMk x = C := hx
          exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans hcomp⟩,
          (T.mem_neighborFinset ⟨x, hx⟩ _).mpr ((G.mem_neighborFinset x y).mp hy), rfl⟩
    omega
  have hhand := T.sum_degrees_eq_twice_card_edges
  have hsum : ∑ x : C, T.degree x = 2 * Fintype.card C := by
    rw [Finset.sum_congr rfl fun x _ ↦ hTreg x, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm]
  have htree_edges := htree.card_edgeFinset
  omega

/-- Every acyclic graph is `G`-free for every nonempty finite `2`-regular graph `G`. -/
theorem free_of_isAcyclic_of_isRegularOfDegree_two [Fintype W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 2)
    {F : SimpleGraph V} (hF : F.IsAcyclic) : G.Free F := by
  rintro ⟨f⟩
  exact not_isAcyclic_of_isRegularOfDegree_two G hreg (hF.comap f.toHom f.injective)

/-- For every nonempty finite `2`-regular graph `G`, `χ_G(H) ≤ a(H)`. -/
theorem freeChromaticNumber_le_vertexArboricity [Fintype W] [Nonempty W] [Finite V]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 2) (H : SimpleGraph V) :
    G.freeChromaticNumber H ≤ H.vertexArboricity := by
  obtain ⟨c, hc⟩ := acyclicColorable_vertexArboricity H
  exact freeChromaticNumber_le ⟨c, fun i ↦
    free_of_isAcyclic_of_isRegularOfDegree_two G hreg (hc i)⟩

/-- **Nordhaus–Gaddum bound for `2`-regular pattern-free coloring**: for every nonempty finite
`2`-regular graph `G` and every finite simple graph `H` on `n` vertices,
`χ_G(H) + χ_G(Hᶜ) ≤ ⌈n / 2⌉ + 1 = (n + 3) / 2`. -/
theorem freeChromaticNumber_add_compl_le_of_isRegularOfDegree_two [Fintype W] [Nonempty W]
    [Fintype V] (G : SimpleGraph W) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 2)
    (H : SimpleGraph V) :
    G.freeChromaticNumber H + G.freeChromaticNumber Hᶜ ≤ (Fintype.card V + 3) / 2 :=
  (add_le_add (freeChromaticNumber_le_vertexArboricity G hreg H)
    (freeChromaticNumber_le_vertexArboricity G hreg Hᶜ)).trans (vertexArboricity_add_compl_le H)

/-- A nonempty finite `2`-regular graph on `n + 3` vertices. -/
def FiniteTwoRegularGraph : Type :=
  Σ n : ℕ, {G : SimpleGraph (Fin (n + 3)) //
    ∀ v : Fin (n + 3), (G.neighborSet v).ncard = 2}

instance : Nonempty FiniteTwoRegularGraph :=
  ⟨⟨0, ⟨⊤, fun v ↦ by
    rw [← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree]
    fin_cases v <;> decide⟩⟩⟩

/-- Canonical family `𝒞` of all nonempty finite `2`-regular graphs. -/
def twoRegularFamily : FiniteTwoRegularGraph → Σ n : ℕ, SimpleGraph (Fin n) :=
  fun ⟨n, G, _⟩ ↦ ⟨n + 3, G⟩

@[simp]
theorem twoRegularFamily_fst (i : FiniteTwoRegularGraph) : (twoRegularFamily i).1 = i.1 + 3 :=
  rfl

@[simp]
theorem twoRegularFamily_snd (i : FiniteTwoRegularGraph) : (twoRegularFamily i).2 = i.2.1 :=
  rfl

/-- Every member of `twoRegularFamily` has at least `3 ≥ 2` vertices. -/
theorem two_le_card_twoRegularFamily (i : FiniteTwoRegularGraph) : 2 ≤ (twoRegularFamily i).1 := by
  simp only [twoRegularFamily_fst]
  omega

/-- Every member of `twoRegularFamily` is `2`-regular. -/
theorem twoRegularFamily_isRegularOfDegree_two (i : FiniteTwoRegularGraph)
    [DecidableRel (twoRegularFamily i).2.Adj] :
    (twoRegularFamily i).2.IsRegularOfDegree 2 := by
  intro v
  have h : ((twoRegularFamily i).2.neighborSet v).ncard = 2 := i.2.2 v
  rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
  exact h

/-- The minimum degree `δ(𝒞)` of the family of all nonempty finite `2`-regular graphs equals `2`. -/
theorem familyMinDegree_twoRegularFamily_eq :
    familyMinDegree twoRegularFamily = 2 := by
  classical
  let i₀ : FiniteTwoRegularGraph := Classical.arbitrary _
  have hne₀ : Nonempty (Fin (twoRegularFamily i₀).1) := ⟨⟨0, by simp⟩⟩
  have hreg₀ : (twoRegularFamily i₀).2.minDegree = 2 :=
    (twoRegularFamily_isRegularOfDegree_two i₀).minDegree_eq
  have hle : familyMinDegree twoRegularFamily ≤ 2 :=
    (familyMinDegree_le twoRegularFamily i₀).trans hreg₀.le
  obtain ⟨i, hi⟩ := exists_mem_familyMinDegree_eq twoRegularFamily
  have hne : Nonempty (Fin (twoRegularFamily i).1) := ⟨⟨0, by simp⟩⟩
  have hreg : (twoRegularFamily i).2.minDegree = 2 :=
    (twoRegularFamily_isRegularOfDegree_two i).minDegree_eq
  omega

private lemma cycleGraph_add_three_ncard (n : ℕ) (v : Fin ((n + 1) + 2)) :
    ((cycleGraph ((n + 1) + 2)).neighborSet v).ncard = 2 := by
  rw [cycleGraph_neighborSet (n := n + 1)]
  refine Set.ncard_pair ?_
  intro h
  have h1 : v = (v + 1) + 1 := sub_eq_iff_eq_add.mp h
  have h2 : v + 0 = v + (1 + 1) := by simpa [add_assoc] using h1
  have h02 : (0 : Fin ((n + 1) + 2)) = 1 + 1 := add_left_cancel h2
  have hv : (0 : ℕ) = (1 + 1) % ((n + 1) + 2) := congrArg Fin.val h02
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

/-- The `𝒞`-free chromatic number `χ_𝒞(H)` equals the vertex arboricity `a(H)`. -/
theorem familyFreeChromaticNumber_twoRegularFamily_eq [Finite V] (H : SimpleGraph V) :
    familyFreeChromaticNumber twoRegularFamily H = H.vertexArboricity := by
  classical
  apply le_antisymm
  · obtain ⟨c, hc⟩ := acyclicColorable_vertexArboricity H
    refine familyFreeChromaticNumber_le twoRegularFamily H ⟨c, fun j i ↦ ?_⟩
    have hne : Nonempty (Fin (twoRegularFamily i).1) := ⟨⟨0, by simp⟩⟩
    exact free_of_isAcyclic_of_isRegularOfDegree_two (twoRegularFamily i).2
      (twoRegularFamily_isRegularOfDegree_two i) (hc j)
  · obtain ⟨c, hc⟩ :=
      familyFreeColorable_familyFreeChromaticNumber twoRegularFamily H two_le_card_twoRegularFamily
    refine vertexArboricity_le ⟨c, fun j ↦ isAcyclic_iff_free_cycleGraph.mpr fun m hm ↦ ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = (n + 1) + 2 := ⟨m - 3, by omega⟩
    exact hc j ⟨n, cycleGraph ((n + 1) + 2), cycleGraph_add_three_ncard n⟩

/-- Nordhaus–Gaddum inequality for `𝒞`:
`χ_𝒞(H) + χ_𝒞(Hᶜ) ≤ ⌈n / 2⌉ + 1 = (n + 3) / 2`. -/
theorem familyFreeChromaticNumber_twoRegularFamily_add_compl_le [Fintype V] (H : SimpleGraph V) :
    familyFreeChromaticNumber twoRegularFamily H +
      familyFreeChromaticNumber twoRegularFamily Hᶜ ≤ (Fintype.card V + 3) / 2 := by
  rw [familyFreeChromaticNumber_twoRegularFamily_eq,
    familyFreeChromaticNumber_twoRegularFamily_eq]
  exact vertexArboricity_add_compl_le H

end TwoRegularFamily

end SimpleGraph
