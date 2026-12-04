module

public import PaperLib.Computability.Complexity.IndependentSet
public import PaperLib.Computability.Complexity.SubgraphIsomorphism.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Computational Complexity of Node-Induced and Edge-Induced Subgraph Isomorphism

Establishes unconditional $\mathrm{NP}$-membership, $\mathrm{NP}$-hardness,
$\mathrm{NP}$-completeness,
and $\mathrm{P} = \mathrm{NP}$ collapse criteria for both Node-Induced Subgraph Isomorphism
(`PaperLib.Computability.nodeInducedSGILanguage`) and Edge-Induced Subgraph Isomorphism
(`PaperLib.Computability.edgeInducedSGILanguage`) under `PaperLib.Computability.encodeSGI` under
standard Lean axioms.

## Main definitions

- `PaperLib.SimpleGraph.apexJoin`: apex join (cone) of a finite simple graph, adjoining a
  universal apex vertex `0`.
- `PaperLib.Computability.independentSetToNodeSGI`: Karp reduction from Independent Set to
  Node-Induced Subgraph Isomorphism via complementation and complete pattern graphs.
- `PaperLib.Computability.independentSetToEdgeSGI`: Karp reduction from Independent Set to
  Edge-Induced Subgraph Isomorphism via complementation and the apex join, ensuring connected
  and isolated-vertex-free pattern instances.

## Main results

- `PaperLib.SimpleGraph.connected_apexJoin`: connectivity of `PaperLib.SimpleGraph.apexJoin`.
- `PaperLib.Computability.nodeInducedSGILanguage_inNP`,
  `PaperLib.Computability.edgeInducedSGILanguage_inNP`: unconditional $\mathrm{NP}$-membership
  via $n' \times n$ Boolean injection matrix certificates.
- `PaperLib.Computability.independentSetToNodeSGI_mem_iff`,
  `PaperLib.Computability.computableInPolyTime_independentSetToNodeSGI`,
  `PaperLib.Computability.polyTimeManyOneReducible_independentSet_nodeInducedSGI`,
  `PaperLib.Computability.nodeInducedSGILanguage_isNPHard`,
  `PaperLib.Computability.nodeInducedSGILanguage_isNPComplete`,
  `PaperLib.Computability.inP_nodeInducedSGILanguage_iff_eq`: unconditional
  $\mathrm{NP}$-completeness of Node-Induced Subgraph Isomorphism.
- `PaperLib.Computability.independentSetToEdgeSGI_mem_iff`,
  `PaperLib.Computability.independentSetToEdgeSGI_properties`,
  `PaperLib.Computability.computableInPolyTime_independentSetToEdgeSGI`,
  `PaperLib.Computability.polyTimeManyOneReducible_independentSet_edgeInducedSGI`,
  `PaperLib.Computability.edgeInducedSGILanguage_isNPHard`,
  `PaperLib.Computability.edgeInducedSGILanguage_isNPComplete`,
  `PaperLib.Computability.inP_edgeInducedSGILanguage_iff_eq`: unconditional
  $\mathrm{NP}$-completeness of Edge-Induced Subgraph Isomorphism with connected pattern and host
  guarantees.

## References

- S. A. Cook, *The Complexity of Theorem-Proving Procedures*, Proceedings of the 3rd Annual ACM
  Symposium on Theory of Computing (STOC) (1971), 151–158, DOI `10.1145/800157.805047`.
- R. M. Karp, *Reducibility Among Combinatorial Problems*, in *50 Years of Integer Programming
  1958-2008*, Springer, Berlin (2009; orig. 1972), DOI `10.1007/978-3-540-68279-0_8`.
- J. R. Ullmann, *An algorithm for subgraph isomorphism*, J. Assoc. Comput. Mach. 23 (1976),
  31–42, DOI `10.1145/321921.321925`.
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman and Company (1979), ISBN `0-7167-1045-5`.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), DOI `10.1017/cbo9780511804090`, ISBN `978-0-521-42426-4`.
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### Section 1: Apex Join Construction and Connectivity -/

/-- The apex join (cone) of a finite simple graph `G` on `Fin n`: adds a universal apex vertex
`0` adjacent to all `i.succ`, while preserving `G`-adjacency between `i.succ` and `j.succ`. -/
def apexJoin {n : ℕ} (G : _root_.SimpleGraph (Fin n)) : _root_.SimpleGraph (Fin (n + 1)) where
  Adj u v :=
    if hu : u.1 = 0 then v.1 ≠ 0
    else if hv : v.1 = 0 then True
    else G.Adj ⟨u.1 - 1, by omega⟩ ⟨v.1 - 1, by omega⟩
  symm := ⟨fun u v h ↦ by
    by_cases hu : u.1 = 0 <;> by_cases hv : v.1 = 0
    · simp [hu, hv] at h
    · simp [hu, hv]
    · simp [hu, hv]
    · simp only [hu, ↓reduceDIte, hv] at h ⊢
      exact (G.adj_comm _ _).mp h⟩
  loopless := ⟨fun u h ↦ by
    by_cases hu : u.1 = 0
    · simp [hu] at h
    · simp only [hu, ↓reduceDIte] at h
      exact G.ne_of_adj h rfl⟩

/-- Adjacency out of the apex vertex `0` in `PaperLib.SimpleGraph.apexJoin`. -/
@[simp, grind =]
lemma apexJoin_adj_zero_left {n : ℕ} (G : _root_.SimpleGraph (Fin n)) (v : Fin (n + 1)) :
    (apexJoin G).Adj 0 v ↔ v ≠ 0 := by
  change (if _ : (0 : Fin (n + 1)).1 = 0 then v.1 ≠ 0 else False) ↔ v ≠ 0
  rw [dite_eq_left (by simp)]
  exact not_congr (Fin.ext_iff (a := v) (b := 0)).symm

/-- Adjacency into the apex vertex `0` in `PaperLib.SimpleGraph.apexJoin`. -/
@[simp, grind =]
lemma apexJoin_adj_zero_right {n : ℕ} (G : _root_.SimpleGraph (Fin n)) (u : Fin (n + 1)) :
    (apexJoin G).Adj u 0 ↔ u ≠ 0 := by
  rw [adj_comm, apexJoin_adj_zero_left]

/-- Adjacency between lifted base vertices `i.succ` and `j.succ` in
`PaperLib.SimpleGraph.apexJoin`. -/
@[simp, grind =]
lemma apexJoin_adj_succ_succ {n : ℕ} (G : _root_.SimpleGraph (Fin n)) (i j : Fin n) :
    (apexJoin G).Adj i.succ j.succ ↔ G.Adj i j := by
  change (if _ : i.succ.1 = 0 then j.succ.1 ≠ 0
    else if hv : j.succ.1 = 0 then True
    else G.Adj ⟨i.succ.1 - 1, by omega⟩ ⟨j.succ.1 - 1, by omega⟩) ↔ G.Adj i j
  simp

/-- The apex join `PaperLib.SimpleGraph.apexJoin G` is connected for every
`G : _root_.SimpleGraph (Fin n)`. -/
theorem connected_apexJoin {n : ℕ} (G : _root_.SimpleGraph (Fin n)) : (apexJoin G).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h0 : ∀ w : Fin (n + 1), (apexJoin G).Reachable 0 w := fun w ↦ by
    by_cases hw : w = 0
    · subst hw; exact Reachable.refl 0
    · exact Adj.reachable ((apexJoin_adj_zero_left G w).mpr hw)
  exact (h0 u).symm.trans (h0 v)

end PaperLib.SimpleGraph

open Computability

namespace PaperLib.Computability

/-! ### Section 2: `CslibFrontier` Encoding Bridge and Matrix Certificate Helpers -/

open Turing.MultiTapeTM (encBits encBool encUnary encPair)

private noncomputable def encFinGraph : _root_.SimpleGraph.FinGraph ↪ List Bool :=
  ⟨_root_.SimpleGraph.encodeFinGraph, _root_.SimpleGraph.encodeFinGraph_injective⟩

private local instance instHasCslibEncodingFinGraph :
    HasCslibEncoding _root_.SimpleGraph.encodeFinGraph encFinGraph :=
  HasCslibEncoding.of_eq fun _ ↦ rfl

private local instance instHasCslibEncodingSGI :
    HasCslibEncoding encodeSGI (encPair encFinGraph encFinGraph) := by
  have h : encodeSGI =
      encodeProdList _root_.SimpleGraph.encodeFinGraph _root_.SimpleGraph.encodeFinGraph :=
    funext fun ⟨G, H⟩ ↦ by rw [encodeSGI_apply, encodeProdList_apply]
  rw [h]
  infer_instance

private local instance instHasCslibEncodingIS :
    HasCslibEncoding encodeIndependentSet (encPair encFinGraph encUnary) :=
  inferInstanceAs (HasCslibEncoding
    (encodeProdList _root_.SimpleGraph.encodeFinGraph unaryUnit)
    (encPair encFinGraph encUnary))

@[local fun_prop]
private theorem finGraph_bits_mt {α : Type} {enc : α ↪ List Bool}
    {f : α → _root_.SimpleGraph.FinGraph}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encFinGraph) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ _root_.SimpleGraph.encodeFinGraph (f x))
      enc encBits :=
  Turing.MultiTapeTM.ComputableInPolyTime.encoding_comp hf

@[local fun_prop]
private theorem unary_eq_mt {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encUnary)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g enc encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ decide (f x = g x)) enc encBool :=
  Turing.MultiTapeTM.ComputableInPolyTime.decide_eq' hf hg

@[local fun_prop]
private theorem finGraph_numVertices_mt {α : Type} {enc : α ↪ List Bool}
    {f : α → _root_.SimpleGraph.FinGraph}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encFinGraph) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ (f x).fst) enc encUnary := by
  have hsq : Turing.MultiTapeTM.ComputableInPolyTime
      (fun l : List Bool ↦ ((List.range l.length).filter
        fun k ↦ decide ((k + 1) * (k + 1) ≤ l.length)).length)
      encBits encUnary := by polytime
  refine (hsq.comp (finGraph_bits_mt hf)).of_enc_eq fun x ↦ congrArg encUnary ?_
  dsimp only [Function.comp_apply]
  rw [_root_.SimpleGraph.length_encodeFinGraph,
    List.filter_congr (q := fun k ↦ decide (k < (f x).fst))
      fun k _ ↦ Bool.eq_iff_iff.mpr (by
        simp only [decide_eq_true_eq]; exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩)]
  have h : (List.range ((f x).fst * (f x).fst)).filter (fun k ↦ decide (k < (f x).fst)) =
      List.range (f x).fst := by
    rw [← Nat.add_sub_of_le (Nat.le_mul_self (f x).fst), List.range_add, List.filter_append,
      List.filter_eq_self.mpr (fun _ hi ↦ by simp [List.mem_range.mp hi]),
      List.filter_eq_nil_iff.mpr (fun _ hi ↦ by rcases List.mem_map.mp hi with ⟨_, _, rfl⟩; simp),
      List.append_nil]
  rw [h, List.length_range]

private theorem flatMap_range_bits_mt {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {f : α → ℕ → ℕ → Bool}
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n enc encUnary)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ ↦ f p.fst.fst p.fst.snd p.snd)
      (encPair (encPair enc encUnary) encUnary) encBool) :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun x ↦ (List.range (n x)).flatMap fun i ↦ (List.range (n x)).map fun j ↦ f x i j)
      enc encBits :=
  Turing.MultiTapeTM.ComputableInPolyTime.flatMapToBitsWithInput
    (Turing.MultiTapeTM.ComputableInPolyTime.range.comp hn)
    (Turing.MultiTapeTM.ComputableInPolyTime.mapToBitsWithInput
      (Turing.MultiTapeTM.ComputableInPolyTime.range.comp
        (hn.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst enc encUnary))) hf)

private lemma encodeFinGraph_getD_entry (G : _root_.SimpleGraph.FinGraph) (i j : Fin G.fst) :
    (_root_.SimpleGraph.encodeFinGraph G).getD (i.val * G.fst + j.val) false =
      let _ := Classical.decRel G.snd.Adj; decide (G.snd.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, _root_.SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const (m := G.fst) (fun _ ↦ by simp) _ i.val j.val j.isLt]
  simp [i.isLt, j.isLt]

private lemma encodeFinGraph_eq_flatMap_range {n : ℕ} (G : _root_.SimpleGraph (Fin n))
    (f : ℕ → ℕ → Bool)
    (h : ∀ (i j : Fin n),
      (let _ := Classical.decRel G.Adj; decide (G.Adj i j)) = f i.val j.val) :
    _root_.SimpleGraph.encodeFinGraph ⟨n, G⟩ =
      (List.range n).flatMap fun i ↦ (List.range n).map fun j ↦ f i j := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [_root_.SimpleGraph.encodeFinGraph_def, ← hfin, List.flatMap_map]
  exact List.flatMap_congr fun i _ ↦ by
    rw [List.map_map]; exact List.map_congr_left fun j _ ↦ h i j

private lemma eq_of_mem_nodup_length_le_one {α : Type*} {L : List α} (_hnodup : L.Nodup)
    (hlen : L.length ≤ 1) {a b : α} (ha : a ∈ L) (hb : b ∈ L) : a = b := by
  cases L with
  | nil => simp at ha
  | cons x xs =>
    have hnil : xs = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at hlen; omega)
    subst hnil
    simp only [List.mem_singleton] at ha hb
    exact ha.trans hb.symm

private def isInjMatrix (n n' : ℕ) (w : List Bool) : Bool :=
  decide (n' * n ≤ w.length) &&
    ((List.range n').all fun u ↦
      decide (((List.range n).filter fun v ↦ w.getD (u * n + v) false).length = 1)) &&
    ((List.range n).all fun v ↦
      decide (((List.range n').filter fun u ↦ w.getD (u * n + v) false).length ≤ 1))

private lemma isInjMatrix_of_inj {n n' : ℕ} (f : Fin n' → Fin n) (hf : Function.Injective f) :
    let w := (List.finRange n').flatMap fun u ↦ (List.finRange n).map fun v ↦ decide (f u = v)
    w.length = n' * n ∧ isInjMatrix n n' w = true ∧
      ∀ (u : Fin n') (v : Fin n), w.getD (u.1 * n + v.1) false = decide (f u = v) := by
  intro w
  have hlen : w.length = n' * n := by
    simp [w, List.length_flatMap, List.sum_replicate]
  have hget : ∀ (u : Fin n') (v : Fin n), w.getD (u.1 * n + v.1) false = decide (f u = v) := by
    intro u v
    rw [List.getD_eq_getElem?_getD]
    rw [getElem?_flatMap_const (m := n) (fun _ ↦ by simp) _ u.1 v.1 v.2]
    simp [u.2, v.2]
  refine ⟨hlen, ?_, hget⟩
  simp only [isInjMatrix, hlen, le_refl, decide_true, Bool.true_and, Bool.and_eq_true,
    List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro u hu
    rw [List.filter_congr (q := fun v ↦ v == (f ⟨u, hu⟩).val) fun v hv ↦ by
      rw [hget ⟨u, hu⟩ ⟨v, List.mem_range.mp hv⟩]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, beq_iff_eq, Fin.ext_iff]
      exact eq_comm,
      ← List.count_eq_length_filter, List.Nodup.count List.nodup_range]
    simp [(f ⟨u, hu⟩).isLt]
  · intro v hv
    have hnodup : ((List.range n').filter fun u ↦ w.getD (u * n + v) false).Nodup :=
      List.nodup_range.filter _
    cases hlst : (List.range n').filter fun u ↦ w.getD (u * n + v) false with
    | nil => simp
    | cons u₁ us =>
      cases us with
      | nil => simp
      | cons u₂ us' =>
        have hmem₁ : u₁ ∈ (List.range n').filter fun u ↦ w.getD (u * n + v) false := by
          rw [hlst]; simp
        have hmem₂ : u₂ ∈ (List.range n').filter fun u ↦ w.getD (u * n + v) false := by
          rw [hlst]; simp
        simp only [List.mem_filter, List.mem_range] at hmem₁ hmem₂
        rw [hget ⟨u₁, hmem₁.1⟩ ⟨v, hv⟩, decide_eq_true_eq] at hmem₁
        rw [hget ⟨u₂, hmem₂.1⟩ ⟨v, hv⟩, decide_eq_true_eq] at hmem₂
        have heq : u₁ = u₂ := congrArg Fin.val (hf (hmem₁.2.trans hmem₂.2.symm))
        subst heq
        rw [hlst, List.nodup_cons] at hnodup
        exact absurd (by simp) hnodup.1

private lemma exists_inj_of_isInjMatrix {n n' : ℕ} {w : List Bool}
    (hw : isInjMatrix n n' w = true) :
    ∃ f : Fin n' → Fin n, Function.Injective f ∧
      ∀ (u : Fin n') (v : Fin n), w.getD (u.1 * n + v.1) false = decide (f u = v) := by
  simp only [isInjMatrix, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hw
  rcases hw with ⟨⟨_, hrow⟩, hcol⟩
  have hex : ∀ u : Fin n', ∃ v : Fin n, w.getD (u.1 * n + v.1) false = true := by
    intro u
    rcases hlst : (List.range n).filter fun v ↦ w.getD (u.1 * n + v) false with _ | ⟨v, _⟩
    · have hlen := hrow u.1 u.2
      rw [hlst] at hlen
      cases hlen
    · have hv : v ∈ (List.range n).filter fun v ↦ w.getD (u.1 * n + v) false := by
        rw [hlst]; simp
      simp only [List.mem_filter, List.mem_range] at hv
      exact ⟨⟨v, hv.1⟩, hv.2⟩
  classical
  let f : Fin n' → Fin n := fun u ↦ Classical.choose (hex u)
  have hf_true : ∀ u : Fin n', w.getD (u.1 * n + (f u).1) false = true :=
    fun u ↦ Classical.choose_spec (hex u)
  have hget : ∀ (u : Fin n') (v : Fin n), w.getD (u.1 * n + v.1) false = decide (f u = v) := by
    intro u v
    cases hb : w.getD (u.1 * n + v.1) false
    · symm; rw [decide_eq_false_iff_not]
      rintro rfl
      rw [hf_true u] at hb
      cases hb
    · symm; rw [decide_eq_true_eq]
      have hlen : ((List.range n).filter fun x ↦ w.getD (u.1 * n + x) false).length ≤ 1 :=
        (hrow u.1 u.2).le
      have hmem₁ : (f u).1 ∈ (List.range n).filter fun x ↦ w.getD (u.1 * n + x) false :=
        List.mem_filter.mpr ⟨List.mem_range.mpr (f u).2, hf_true u⟩
      have hmem₂ : v.1 ∈ (List.range n).filter fun x ↦ w.getD (u.1 * n + x) false :=
        List.mem_filter.mpr ⟨List.mem_range.mpr v.2, hb⟩
      exact Fin.ext (eq_of_mem_nodup_length_le_one (List.nodup_range.filter _) hlen hmem₁ hmem₂)
  refine ⟨f, fun u₁ u₂ heq ↦ ?_, hget⟩
  have hlen : ((List.range n').filter fun u ↦ w.getD (u * n + (f u₁).1) false).length ≤ 1 :=
    hcol (f u₁).1 (f u₁).2
  have hmem₁ : u₁.1 ∈ (List.range n').filter fun u ↦ w.getD (u * n + (f u₁).1) false :=
    List.mem_filter.mpr ⟨List.mem_range.mpr u₁.2, hf_true u₁⟩
  have hmem₂ : u₂.1 ∈ (List.range n').filter fun u ↦ w.getD (u * n + (f u₁).1) false :=
    List.mem_filter.mpr ⟨List.mem_range.mpr u₂.2, heq ▸ hf_true u₂⟩
  exact Fin.ext (eq_of_mem_nodup_length_le_one (List.nodup_range.filter _) hlen hmem₁ hmem₂)

/-! ### Section 3: $\mathrm{NP}$ Membership of Node-Induced and Edge-Induced SGI -/

private lemma length_mul_le_length_encodeSGI (I : SGIInstance) :
    I.2.1 * I.1.1 ≤ (encodeSGI I).length := by
  rw [length_encodeSGI]
  rcases le_total I.2.1 I.1.1 with h | h <;> nlinarith

/-- `nodeInducedSGILanguage` belongs to `InNP encodeSGI`. -/
theorem nodeInducedSGILanguage_inNP : InNP encodeSGI nodeInducedSGILanguage := by
  refine inNP_iff.mpr ⟨Polynomial.X, fun ⟨⟨G, H⟩, w⟩ ↦
      isInjMatrix G.fst H.fst w &&
      (List.range H.fst).all fun u₁ ↦ (List.range H.fst).all fun u₂ ↦
        (List.range G.fst).all fun v₁ ↦ (List.range G.fst).all fun v₂ ↦
          !(w.getD (u₁ * G.fst + v₁) false && w.getD (u₂ * G.fst + v₂) false) ||
            ((_root_.SimpleGraph.encodeFinGraph H).getD (u₁ * H.fst + u₂) false ==
              (_root_.SimpleGraph.encodeFinGraph G).getD (v₁ * G.fst + v₂) false),
    computableInPolyTime_of_cslib (by polytime [isInjMatrix]), fun I ↦ ?_⟩
  rw [mem_nodeInducedSGILanguage_iff,
    PaperLib.SimpleGraph.isNodeInducedSubgraphIso_iff_isIndContained]
  simp only [Polynomial.eval_X, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨f⟩
    obtain ⟨hw_len, hw_inj, hget⟩ := isInjMatrix_of_inj f.toEmbedding f.injective
    refine ⟨_, hw_len.trans_le (length_mul_le_length_encodeSGI I), hw_inj,
      fun u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ ↦ ?_⟩
    by_cases h11 : (List.flatMap (fun u ↦ (List.finRange I.1.1).map fun v ↦
        decide (f u = v)) (List.finRange I.2.1)).getD (u₁ * I.1.1 + v₁) false = true
    · by_cases h22 : (List.flatMap (fun u ↦ (List.finRange I.1.1).map fun v ↦
          decide (f u = v)) (List.finRange I.2.1)).getD (u₂ * I.1.1 + v₂) false = true
      · right
        have hf1 : f ⟨u₁, hu₁⟩ = ⟨v₁, hv₁⟩ :=
          decide_eq_true_eq.mp ((hget ⟨u₁, hu₁⟩ ⟨v₁, hv₁⟩).symm.trans h11)
        have hf2 : f ⟨u₂, hu₂⟩ = ⟨v₂, hv₂⟩ :=
          decide_eq_true_eq.mp ((hget ⟨u₂, hu₂⟩ ⟨v₂, hv₂⟩).symm.trans h22)
        rw [encodeFinGraph_getD_entry I.2 ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩,
          encodeFinGraph_getD_entry I.1 ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩, ← hf1, ← hf2]
        classical
        simp [f.map_rel_iff]
      · left; right; exact Bool.eq_false_iff.mpr h22
    · left; left; exact Bool.eq_false_iff.mpr h11
  · rintro ⟨w, _, hw_inj, hadj⟩
    obtain ⟨f, hinjF, hget⟩ := exists_inj_of_isInjMatrix hw_inj
    refine ⟨⟨⟨f, hinjF⟩, @fun u₁ u₂ ↦ ?_⟩⟩
    have hq := hadj u₁.1 u₁.2 u₂.1 u₂.2 (f u₁).1 (f u₁).2 (f u₂).1 (f u₂).2
    rw [hget u₁ (f u₁), hget u₂ (f u₂)] at hq
    simp only [eq_self, decide_true, Bool.true_eq_false, or_self, false_or] at hq
    rw [encodeFinGraph_getD_entry I.2 u₁ u₂, encodeFinGraph_getD_entry I.1 (f u₁) (f u₂)] at hq
    classical
    simpa [decide_eq_decide] using hq.symm

/-- `edgeInducedSGILanguage` belongs to `InNP encodeSGI`. -/
theorem edgeInducedSGILanguage_inNP : InNP encodeSGI edgeInducedSGILanguage := by
  refine inNP_iff.mpr ⟨Polynomial.X, fun ⟨⟨G, H⟩, w⟩ ↦
      (isInjMatrix G.fst H.fst w &&
        (List.range H.fst).all fun u ↦ (List.range H.fst).any fun v ↦
          (_root_.SimpleGraph.encodeFinGraph H).getD (u * H.fst + v) false) &&
      (List.range H.fst).all fun u₁ ↦ (List.range H.fst).all fun u₂ ↦
        (List.range G.fst).all fun v₁ ↦ (List.range G.fst).all fun v₂ ↦
          !((w.getD (u₁ * G.fst + v₁) false && w.getD (u₂ * G.fst + v₂) false) &&
            (_root_.SimpleGraph.encodeFinGraph H).getD (u₁ * H.fst + u₂) false) ||
            (_root_.SimpleGraph.encodeFinGraph G).getD (v₁ * G.fst + v₂) false,
    computableInPolyTime_of_cslib (by polytime [isInjMatrix]), fun I ↦ ?_⟩
  rw [mem_edgeInducedSGILanguage_iff, PaperLib.SimpleGraph.isEdgeInducedSubgraphIso_iff]
  simp only [Polynomial.eval_X, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, List.all_eq_true, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨hiso, ⟨f⟩⟩
    obtain ⟨hw_len, hw_inj, hget⟩ := isInjMatrix_of_inj f.toEmbedding f.injective
    refine ⟨_, hw_len.trans_le (length_mul_le_length_encodeSGI I), ⟨hw_inj, fun u hu ↦ ?_⟩,
      fun u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ ↦ ?_⟩
    · obtain ⟨v, huv⟩ := hiso ⟨u, hu⟩
      refine ⟨v.val, v.isLt, ?_⟩
      rw [encodeFinGraph_getD_entry I.snd ⟨u, hu⟩ v]
      classical
      exact decide_eq_true huv
    · by_cases h11 : (List.flatMap (fun u ↦ (List.finRange I.1.1).map fun v ↦
          decide (f u = v)) (List.finRange I.2.1)).getD (u₁ * I.1.1 + v₁) false = true
      · by_cases h22 : (List.flatMap (fun u ↦ (List.finRange I.1.1).map fun v ↦
            decide (f u = v)) (List.finRange I.2.1)).getD (u₂ * I.1.1 + v₂) false = true
        · by_cases hH : (_root_.SimpleGraph.encodeFinGraph I.2).getD
              (u₁ * I.2.1 + u₂) false = true
          · right
            have hf1 : f ⟨u₁, hu₁⟩ = ⟨v₁, hv₁⟩ :=
              decide_eq_true_eq.mp ((hget ⟨u₁, hu₁⟩ ⟨v₁, hv₁⟩).symm.trans h11)
            have hf2 : f ⟨u₂, hu₂⟩ = ⟨v₂, hv₂⟩ :=
              decide_eq_true_eq.mp ((hget ⟨u₂, hu₂⟩ ⟨v₂, hv₂⟩).symm.trans h22)
            rw [encodeFinGraph_getD_entry I.2 ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩] at hH
            rw [encodeFinGraph_getD_entry I.1 ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩, ← hf1, ← hf2]
            classical
            exact decide_eq_true (f.toHom.map_adj (of_decide_eq_true hH))
          · left; right; exact Bool.eq_false_iff.mpr hH
        · left; left; right; exact Bool.eq_false_iff.mpr h22
      · left; left; left; exact Bool.eq_false_iff.mpr h11
  · rintro ⟨w, _, ⟨hw_inj, hnoiso⟩, hadj⟩
    obtain ⟨f, hinjF, hget⟩ := exists_inj_of_isInjMatrix hw_inj
    refine ⟨fun u ↦ ?_, ⟨{ toFun := f, map_rel' := @fun u₁ u₂ hu ↦ ?_ }, hinjF⟩⟩
    · obtain ⟨v, hv, huv⟩ := hnoiso u.val u.isLt
      rw [encodeFinGraph_getD_entry I.snd u ⟨v, hv⟩] at huv
      classical
      exact ⟨⟨v, hv⟩, of_decide_eq_true huv⟩
    · have hq := hadj u₁.1 u₁.2 u₂.1 u₂.2 (f u₁).1 (f u₁).2 (f u₂).1 (f u₂).2
      rw [hget u₁ (f u₁), hget u₂ (f u₂)] at hq
      simp only [eq_self, decide_true, Bool.true_eq_false, or_self, false_or] at hq
      rw [encodeFinGraph_getD_entry I.2 u₁ u₂, encodeFinGraph_getD_entry I.1 (f u₁) (f u₂)] at hq
      classical
      rcases hq with h | h
      · exact absurd (h.symm.trans (decide_eq_true hu)) (by decide)
      · exact of_decide_eq_true h

/-! ### Section 4: Polynomial-Time Retract Pair Between `SGIInstance` and
`IndependentSetInstance` -/

private def embedGraph (G₁ G₂ : _root_.SimpleGraph.FinGraph) :
    _root_.SimpleGraph (Fin (G₁.1 + G₂.1)) where
  Adj u v :=
    if hu : u.1 < G₁.1 then
      if hv : v.1 < G₁.1 then G₁.2.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ else False
    else
      if hv : v.1 < G₁.1 then False
      else G₂.2.Adj ⟨u.1 - G₁.1, by omega⟩ ⟨v.1 - G₁.1, by omega⟩
  symm := ⟨fun u v h ↦ by
    by_cases hu : u.1 < G₁.1 <;> by_cases hv : v.1 < G₁.1
    · simp only [hu, ↓reduceDIte, hv] at h ⊢; exact (G₁.2.adj_comm _ _).mp h
    · simp [hu, hv] at h
    · simp [hu, hv] at h
    · simp only [hu, ↓reduceDIte, hv] at h ⊢; exact (G₂.2.adj_comm _ _).mp h⟩
  loopless := ⟨fun u h ↦ by
    by_cases hu : u.1 < G₁.1
    · simp only [hu, ↓reduceDIte] at h; exact G₁.2.ne_of_adj h rfl
    · simp only [hu, ↓reduceDIte] at h; exact G₂.2.ne_of_adj h rfl⟩

private def embedSGI : SGIInstance → IndependentSetInstance
  | (G₁, G₂) => (⟨G₁.1 + G₂.1, embedGraph G₁ G₂⟩, G₁.1)

private def retractGraph1 (N k : ℕ) (hk : k ≤ N) (H : _root_.SimpleGraph (Fin N)) :
    _root_.SimpleGraph (Fin k) where
  Adj i j := H.Adj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  symm := ⟨fun _ _ h ↦ (H.adj_comm _ _).mp h⟩
  loopless := ⟨fun _ h ↦ H.ne_of_adj h rfl⟩

private def retractGraph2 (N k : ℕ) (hk : k ≤ N) (H : _root_.SimpleGraph (Fin N)) :
    _root_.SimpleGraph (Fin (N - k)) where
  Adj i j := H.Adj ⟨k + i.1, by omega⟩ ⟨k + j.1, by omega⟩
  symm := ⟨fun _ _ h ↦ (H.adj_comm _ _).mp h⟩
  loopless := ⟨fun _ h ↦ H.ne_of_adj h rfl⟩

private def retractIS : IndependentSetInstance → SGIInstance
  | (⟨N, H⟩, k) =>
    if hk : k ≤ N then (⟨k, retractGraph1 N k hk H⟩, ⟨N - k, retractGraph2 N k hk H⟩)
    else (⟨0, ⊥⟩, ⟨0, ⊥⟩)

private lemma finGraph_eq_of_eq {n m : ℕ} (h : n = m) {G : _root_.SimpleGraph (Fin n)}
    {H : _root_.SimpleGraph (Fin m)}
    (hadj : ∀ (i j : Fin n), G.Adj i j ↔ H.Adj ⟨i.1, h ▸ i.2⟩ ⟨j.1, h ▸ j.2⟩) :
    (⟨n, G⟩ : _root_.SimpleGraph.FinGraph) = ⟨m, H⟩ := by
  subst h; congr 1; ext i j; exact hadj i j

private lemma retractIS_embedSGI (I : SGIInstance) : retractIS (embedSGI I) = I := by
  rcases I with ⟨⟨n₁, G₁⟩, ⟨n₂, G₂⟩⟩
  have hk : n₁ ≤ n₁ + n₂ := Nat.le_add_right n₁ n₂
  dsimp only [embedSGI, retractIS]
  rw [dite_eq_left hk]
  ext1
  · refine finGraph_eq_of_eq rfl fun i j ↦ ?_
    simp [retractGraph1, embedGraph]
  · refine finGraph_eq_of_eq (Nat.add_sub_cancel_left n₁ n₂) fun i j ↦ ?_
    have hi1 : ¬ (n₁ + i.val < n₁) := by omega
    have hj1 : ¬ (n₁ + j.val < n₁) := by omega
    simp only [retractGraph2, embedGraph, hi1, ↓reduceDIte, hj1]
    have hi_eq : (⟨n₁ + i.val - n₁, by omega⟩ : Fin n₂) = ⟨i.val, by omega⟩ :=
      Fin.ext (Nat.add_sub_cancel_left n₁ i.val)
    have hj_eq : (⟨n₁ + j.val - n₁, by omega⟩ : Fin n₂) = ⟨j.val, by omega⟩ :=
      Fin.ext (Nat.add_sub_cancel_left n₁ j.val)
    rw [hi_eq, hj_eq]

private lemma computableInPolyTime_embedSGI :
    ComputableInPolyTime encodeSGI encodeIndependentSet embedSGI := by
  have hmat := flatMap_range_bits_mt (enc := encPair encFinGraph encFinGraph)
    (n := fun I : SGIInstance ↦ I.fst.fst + I.snd.fst)
    (f := fun I u v ↦
      (decide (u < I.fst.fst) && decide (v < I.fst.fst) &&
        (_root_.SimpleGraph.encodeFinGraph I.fst).getD (u * I.fst.fst + v) false) ||
      (decide (I.fst.fst ≤ u) && decide (I.fst.fst ≤ v) &&
        (_root_.SimpleGraph.encodeFinGraph I.snd).getD
          ((u - I.fst.fst) * I.snd.fst + (v - I.fst.fst)) false))
    (by polytime) (by polytime)
  refine computableInPolyTime_of_encode_eq (eb := encodeProdList id unaryUnit)
    (computableInPolyTime_of_cslib
      (hmat.prod (finGraph_numVertices_mt (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _))))
    fun ⟨G₁, G₂⟩ ↦ ?_
  rw [encodeIndependentSet_apply, encodeProdList_apply]
  dsimp only [embedSGI]
  congr 2
  refine encodeFinGraph_eq_flatMap_range (embedGraph G₁ G₂) _ fun u v ↦ ?_
  dsimp only [embedGraph]
  by_cases hu1 : u.val < G₁.fst <;> by_cases hv1 : v.val < G₁.fst
  · rw [encodeFinGraph_getD_entry G₁ ⟨u.val, hu1⟩ ⟨v.val, hv1⟩]
    have hu1' : ¬ G₁.fst ≤ u.val := by omega
    by_cases hadj : G₁.snd.Adj ⟨u.val, hu1⟩ ⟨v.val, hv1⟩ <;> simp [hu1, hv1, hu1', hadj]
  · have hu1' : ¬ G₁.fst ≤ u.val := by omega
    simp [hu1, hv1, hu1']
  · have hv1' : ¬ G₁.fst ≤ v.val := by omega
    simp [hu1, hv1, hv1']
  · have hu2 : u.val - G₁.fst < G₂.fst := by omega
    have hv2 : v.val - G₁.fst < G₂.fst := by omega
    have hu1' : G₁.fst ≤ u.val := by omega
    have hv1' : G₁.fst ≤ v.val := by omega
    rw [encodeFinGraph_getD_entry G₂ ⟨u.val - G₁.fst, hu2⟩ ⟨v.val - G₁.fst, hv2⟩]
    by_cases hadj : G₂.snd.Adj ⟨u.val - G₁.fst, hu2⟩ ⟨v.val - G₁.fst, hv2⟩ <;>
      simp [hu1, hv1, hu1', hv1', hadj]

private lemma computableInPolyTime_retractIS :
    ComputableInPolyTime encodeIndependentSet encodeSGI retractIS := by
  have hmat1 := flatMap_range_bits_mt (enc := encPair encFinGraph encUnary)
    (n := fun I : IndependentSetInstance ↦ if decide (I.snd ≤ I.fst.fst) then I.snd else 0)
    (f := fun I i j ↦ (_root_.SimpleGraph.encodeFinGraph I.fst).getD (i * I.fst.fst + j) false)
    (by polytime) (by polytime)
  have hmat2 := flatMap_range_bits_mt (enc := encPair encFinGraph encUnary)
    (n := fun I : IndependentSetInstance ↦
      if decide (I.snd ≤ I.fst.fst) then I.fst.fst - I.snd else 0)
    (f := fun I i j ↦
      (_root_.SimpleGraph.encodeFinGraph I.fst).getD ((I.snd + i) * I.fst.fst + (I.snd + j)) false)
    (by polytime) (by polytime)
  refine computableInPolyTime_of_encode_eq (eb := encodeProdList id id)
    (computableInPolyTime_of_cslib (hmat1.prod hmat2)) fun ⟨⟨N, H⟩, k⟩ ↦ ?_
  rw [encodeSGI_apply, encodeProdList_apply]
  dsimp only [retractIS]
  by_cases hkn : k ≤ N
  · simp only [hkn, ↓reduceDIte, decide_true, ↓reduceIte]
    congr 1
    · congr 1
      refine encodeFinGraph_eq_flatMap_range (retractGraph1 N k hkn H) _ fun i j ↦ ?_
      rw [encodeFinGraph_getD_entry ⟨N, H⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkn⟩
        ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩]; rfl
    · congr 1
      refine encodeFinGraph_eq_flatMap_range (retractGraph2 N k hkn H) _ fun i j ↦ ?_
      rw [encodeFinGraph_getD_entry ⟨N, H⟩ ⟨k + i.val, Nat.add_lt_of_lt_sub' i.isLt⟩
        ⟨k + j.val, Nat.add_lt_of_lt_sub' j.isLt⟩]; rfl
  · simp only [hkn, ↓reduceDIte, decide_false, Bool.false_eq_true, ↓reduceIte,
      _root_.SimpleGraph.encodeFinGraph_def]
    rfl

/-! ### Section 5: Unconditional $\mathrm{NP}$-Completeness of Node-Induced SGI -/

/-- Karp reduction from Independent Set to Node-Induced Subgraph Isomorphism, mapping
`(⟨n, G⟩, k)` to `(⟨n, Gᶜ⟩, ⟨k, ⊤⟩)`. -/
def independentSetToNodeSGI : IndependentSetInstance → SGIInstance
  | (⟨n, G⟩, k) => (⟨n, Gᶜ⟩, ⟨k, ⊤⟩)

/-- Host graph component of `PaperLib.Computability.independentSetToNodeSGI`. -/
@[simp, grind =]
lemma independentSetToNodeSGI_fst (G : _root_.SimpleGraph.FinGraph) (k : ℕ) :
    (independentSetToNodeSGI (G, k)).1 = ⟨G.1, G.2ᶜ⟩ := by
  rfl

/-- Pattern graph component of `PaperLib.Computability.independentSetToNodeSGI`. -/
@[simp, grind =]
lemma independentSetToNodeSGI_snd (G : _root_.SimpleGraph.FinGraph) (k : ℕ) :
    (independentSetToNodeSGI (G, k)).2 = ⟨k, ⊤⟩ := by
  rfl

/-- Exact soundness and completeness of `PaperLib.Computability.independentSetToNodeSGI`:
`independentSetToNodeSGI I ∈ nodeInducedSGILanguage ↔ I ∈ independentSetLanguage`. -/
theorem independentSetToNodeSGI_mem_iff (I : IndependentSetInstance) :
    independentSetToNodeSGI I ∈ nodeInducedSGILanguage ↔ I ∈ independentSetLanguage := by
  rcases I with ⟨⟨n, G⟩, k⟩
  rw [mem_nodeInducedSGILanguage_iff, independentSetToNodeSGI_fst, independentSetToNodeSGI_snd,
    PaperLib.SimpleGraph.isNodeInducedSubgraphIso_iff_isIndContained,
    mem_independentSetLanguage_iff]
  constructor
  · rintro ⟨f⟩
    refine ⟨Finset.univ.image f, ⟨?_, ?_⟩⟩
    · intro x hx y hy hne hadj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have hij : i ≠ j := fun h ↦ hne (congrArg f h)
      have hcompl := f.map_rel_iff.mpr hij
      rw [_root_.SimpleGraph.compl_adj] at hcompl
      exact hcompl.2 hadj
    · rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  · rintro ⟨s, hs⟩
    let e : Fin k ≃ s := (Fintype.equivFinOfCardEq (by simp [hs.card_eq])).symm
    let f : Fin k → Fin n := fun i ↦ (e i).1
    have hinj : Function.Injective f :=
      fun i j h ↦ e.injective (Subtype.ext h)
    refine ⟨⟨⟨f, hinj⟩, @fun i j ↦ ?_⟩⟩
    rw [_root_.SimpleGraph.compl_adj, _root_.SimpleGraph.top_adj]
    constructor
    · rintro ⟨hne, _⟩ hij
      exact hne (congrArg f hij)
    · intro hij
      exact ⟨hinj.ne hij, hs.isIndepSet (e i).2 (e j).2 (hinj.ne hij)⟩

/-- `PaperLib.Computability.independentSetToNodeSGI` is computable in polynomial time. -/
theorem computableInPolyTime_independentSetToNodeSGI :
    ComputableInPolyTime encodeIndependentSet encodeSGI independentSetToNodeSGI := by
  have hmatG := flatMap_range_bits_mt (enc := encPair encFinGraph encUnary)
    (n := fun I : IndependentSetInstance ↦ I.fst.fst)
    (f := fun I i j ↦ !(decide (i = j)) &&
      !((_root_.SimpleGraph.encodeFinGraph I.fst).getD (i * I.fst.fst + j) false))
    (by polytime) (by polytime)
  have hmatK := flatMap_range_bits_mt (enc := encPair encFinGraph encUnary)
    (n := fun I : IndependentSetInstance ↦ I.snd) (f := fun _ i j ↦ !(decide (i = j)))
    (by polytime) (by polytime)
  refine computableInPolyTime_of_encode_eq (eb := encodeProdList id id)
    (computableInPolyTime_of_cslib (hmatG.prod hmatK)) fun ⟨⟨n, G⟩, k⟩ ↦ ?_
  rw [encodeSGI_apply, encodeProdList_apply, independentSetToNodeSGI_fst,
    independentSetToNodeSGI_snd]
  congr 1
  · congr 1
    refine encodeFinGraph_eq_flatMap_range Gᶜ _ fun i j ↦ ?_
    rw [encodeFinGraph_getD_entry ⟨n, G⟩ i j]
    classical
    simp [_root_.SimpleGraph.compl_adj, Fin.ext_iff]
  · congr 1
    refine encodeFinGraph_eq_flatMap_range (⊤ : _root_.SimpleGraph (Fin k)) _ fun i j ↦ ?_
    classical
    simp [Fin.ext_iff]

/-- Polynomial-time many-one reduction from `independentSetLanguage` to `nodeInducedSGILanguage`.
-/
theorem polyTimeManyOneReducible_independentSet_nodeInducedSGI :
    PolyTimeManyOneReducible encodeIndependentSet encodeSGI
      independentSetLanguage nodeInducedSGILanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨independentSetToNodeSGI, computableInPolyTime_independentSetToNodeSGI,
      fun I ↦ (independentSetToNodeSGI_mem_iff I).symm⟩

/-- `nodeInducedSGILanguage` is unconditionally $\mathrm{NP}$-hard under `encodeSGI`. -/
theorem nodeInducedSGILanguage_isNPHard :
    IsNPHard encodeSGI nodeInducedSGILanguage :=
  independentSetLanguage_isNPHard.of_retract_manyOneReducible
    polyTimeManyOneReducible_independentSet_nodeInducedSGI
    embedSGI retractIS computableInPolyTime_embedSGI computableInPolyTime_retractIS
    retractIS_embedSGI

/-- `nodeInducedSGILanguage` is unconditionally $\mathrm{NP}$-complete under `encodeSGI`. -/
theorem nodeInducedSGILanguage_isNPComplete :
    IsNPComplete encodeSGI nodeInducedSGILanguage :=
  isNPComplete_iff.mpr ⟨nodeInducedSGILanguage_inNP, nodeInducedSGILanguage_isNPHard⟩

/-- $\mathrm{P} = \mathrm{NP}$ collapse criterion for `nodeInducedSGILanguage`. -/
theorem inP_nodeInducedSGILanguage_iff_eq :
    InP encodeSGI nodeInducedSGILanguage ↔
      {S : Set SGIInstance | InP encodeSGI S} =
        {S : Set SGIInstance | InNP encodeSGI S} :=
  nodeInducedSGILanguage_isNPComplete.inP_iff_eq

/-! ### Section 6: Unconditional $\mathrm{NP}$-Completeness of Edge-Induced SGI -/

/-- Karp reduction from Independent Set to Edge-Induced Subgraph Isomorphism:
- if `k = 0`, returns `(⟨2, ⊤⟩, ⟨2, ⊤⟩)` (a yes-instance);
- else if `n < k`, returns `(⟨3, _root_.SimpleGraph.pathGraph 3⟩, ⟨3, ⊤⟩)` (a connected
  no-instance with `3 ≤ 3` vertices and no isolated vertices);
- else (`1 ≤ k ≤ n`), returns `(⟨n + 1, PaperLib.SimpleGraph.apexJoin Gᶜ⟩, ⟨k + 1, ⊤⟩)`. -/
def independentSetToEdgeSGI : IndependentSetInstance → SGIInstance
  | (⟨n, G⟩, k) =>
    if k = 0 then (⟨2, ⊤⟩, ⟨2, ⊤⟩)
    else if n < k then (⟨3, _root_.SimpleGraph.pathGraph 3⟩, ⟨3, ⊤⟩)
    else (⟨n + 1, PaperLib.SimpleGraph.apexJoin Gᶜ⟩, ⟨k + 1, ⊤⟩)

/-- Definitional unfolding of `PaperLib.Computability.independentSetToEdgeSGI`. -/
lemma independentSetToEdgeSGI_def (n : ℕ) (G : _root_.SimpleGraph (Fin n)) (k : ℕ) :
    independentSetToEdgeSGI (⟨n, G⟩, k) =
      (if k = 0 then (⟨2, ⊤⟩, ⟨2, ⊤⟩)
      else if n < k then (⟨3, _root_.SimpleGraph.pathGraph 3⟩, ⟨3, ⊤⟩)
      else (⟨n + 1, PaperLib.SimpleGraph.apexJoin Gᶜ⟩, ⟨k + 1, ⊤⟩)) := by
  rfl

private lemma not_mem_edgeInduced_path3_k3 :
    (⟨3, _root_.SimpleGraph.pathGraph 3⟩, ⟨3, ⊤⟩) ∉ edgeInducedSGILanguage := by
  rw [mem_edgeInducedSGILanguage_iff, PaperLib.SimpleGraph.isEdgeInducedSubgraphIso_iff]
  rintro ⟨_, ⟨f⟩⟩
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp f.injective
  obtain ⟨u, hu⟩ := hsurj 0
  obtain ⟨v, hv⟩ := hsurj 2
  have huv : u ≠ v := fun h ↦ by rw [h, hv] at hu; cases hu
  have hadj := f.toHom.map_adj (show (⊤ : _root_.SimpleGraph (Fin 3)).Adj u v from huv)
  change (_root_.SimpleGraph.pathGraph 3).Adj (f u) (f v) at hadj
  rw [hu, hv] at hadj
  exact absurd hadj (by decide)

private lemma top_succ_no_isolated (m : ℕ) (hm : 1 ≤ m) (u : Fin (m + 1)) :
    ∃ v : Fin (m + 1), (⊤ : _root_.SimpleGraph (Fin (m + 1))).Adj u v := by
  by_cases hu : u.1 = 0
  · refine ⟨⟨1, by omega⟩, ?_⟩
    simp [Fin.ext_iff, hu]
  · refine ⟨⟨0, by omega⟩, ?_⟩
    simp [Fin.ext_iff, hu]

private lemma top_succ_connected (m : ℕ) :
    (⊤ : _root_.SimpleGraph (Fin (m + 1))).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact _root_.SimpleGraph.Reachable.refl u
  · exact _root_.SimpleGraph.Adj.reachable huv

/-- Exact soundness and completeness of `PaperLib.Computability.independentSetToEdgeSGI`:
`independentSetToEdgeSGI I ∈ edgeInducedSGILanguage ↔ I ∈ independentSetLanguage`. -/
theorem independentSetToEdgeSGI_mem_iff (I : IndependentSetInstance) :
    independentSetToEdgeSGI I ∈ edgeInducedSGILanguage ↔ I ∈ independentSetLanguage := by
  rcases I with ⟨⟨n, G⟩, k⟩
  rw [independentSetToEdgeSGI_def]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte, zero_mem_independentSetLanguage, iff_true]
    rw [mem_edgeInducedSGILanguage_iff, PaperLib.SimpleGraph.isEdgeInducedSubgraphIso_iff]
    exact ⟨top_succ_no_isolated 1 le_rfl, _root_.SimpleGraph.IsContained.refl _⟩
  · by_cases hnk : n < k
    · simp only [hk0, ↓reduceIte, hnk, not_mem_edgeInduced_path3_k3, false_iff,
        mem_independentSetLanguage_iff]
      rintro ⟨s, hs⟩
      have hcard : s.card ≤ Fintype.card (Fin n) := Finset.card_le_univ s
      rw [hs.card_eq, Fintype.card_fin] at hcard
      omega
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      simp only [hk0, ↓reduceIte, hnk]
      rw [mem_edgeInducedSGILanguage_iff, PaperLib.SimpleGraph.isEdgeInducedSubgraphIso_iff,
        mem_independentSetLanguage_iff_exists_isIndepSet_le]
      constructor
      · rintro ⟨_, ⟨f⟩⟩
        let S : Finset (Fin (n + 1)) := Finset.univ.image f
        have hScard : S.card = k + 1 :=
          (Finset.card_image_of_injective Finset.univ f.injective).trans (by simp)
        have hEraseCard : k ≤ (S.erase 0).card := by
          have hle := Finset.pred_card_le_card_erase (s := S) (a := 0)
          omega
        let toFinN : Fin (n + 1) → Fin n := fun y ↦ ⟨y.1 - 1, by omega⟩
        have hInjOn : Set.InjOn toFinN (S.erase 0) := by
          intro y₁ hy₁ y₂ hy₂ heq
          have hy1_ne : y₁.1 ≠ 0 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hy₁)
          have hy2_ne : y₂.1 ≠ 0 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hy₂)
          have hval : y₁.1 - 1 = y₂.1 - 1 := congrArg Fin.val heq
          exact Fin.ext (by omega)
        let s₀ : Finset (Fin n) := (S.erase 0).image toFinN
        refine ⟨s₀, ?_, ?_⟩
        · intro a ha b hb hne hadj
          obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
          obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
          have hy1_lt := y₁.2
          have hy2_lt := y₂.2
          have hy1_ne : y₁.1 ≠ 0 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hy₁)
          have hy2_ne : y₂.1 ≠ 0 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hy₂)
          have hy1_eq : (toFinN y₁).succ = y₁ := by
            ext; dsimp only [toFinN, Fin.val_succ]; omega
          have hy2_eq : (toFinN y₂).succ = y₂ := by
            ext; dsimp only [toFinN, Fin.val_succ]; omega
          obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hy₁)
          obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hy₂)
          have hu_ne : u₁ ≠ u₂ := fun h ↦ hne (by rw [h])
          have hadj_cone := f.toHom.map_adj
            (show (⊤ : _root_.SimpleGraph (Fin (k + 1))).Adj u₁ u₂ from hu_ne)
          change (PaperLib.SimpleGraph.apexJoin Gᶜ).Adj (f u₁) (f u₂) at hadj_cone
          rw [← hy1_eq, ← hy2_eq, PaperLib.SimpleGraph.apexJoin_adj_succ_succ,
            _root_.SimpleGraph.compl_adj] at hadj_cone
          exact hadj_cone.2 hadj
        · rw [Finset.card_image_of_injOn hInjOn]
          exact hEraseCard
      · rintro ⟨s, hs_indep, hk_le⟩
        obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq hk_le
        have ht_indep : G.IsIndepSet (t : Set (Fin n)) :=
          hs_indep.mono (Finset.coe_subset.mpr hts)
        let e : Fin k ≃ t := (Fintype.equivFinOfCardEq (by simp [htcard])).symm
        let f : Fin (k + 1) → Fin (n + 1) :=
          Fin.cases 0 (fun i ↦ (e i).1.succ)
        have hinj : Function.Injective f := by
          intro u v huv
          induction u using Fin.cases with
          | zero =>
            induction v using Fin.cases with
            | zero => rfl
            | succ j => exact absurd huv.symm (Fin.succ_ne_zero _)
          | succ i =>
            induction v using Fin.cases with
            | zero => exact absurd huv (Fin.succ_ne_zero _)
            | succ j =>
              have hij : e i = e j := Subtype.ext (Fin.succ_inj.mp huv)
              exact congrArg Fin.succ (e.injective hij)
        refine ⟨top_succ_no_isolated k hk1,
          ⟨{ toFun := f, map_rel' := @fun u v huv ↦ ?_ }, hinj⟩⟩
        induction u using Fin.cases with
        | zero =>
          induction v using Fin.cases with
          | zero => exact (huv rfl).elim
          | succ j => simp [f]
        | succ i =>
          induction v using Fin.cases with
          | zero => simp [f]
          | succ j =>
            have hij : i ≠ j := fun h ↦ huv (congrArg Fin.succ h)
            have heij : (e i).1 ≠ (e j).1 := fun h ↦ hij (e.injective (Subtype.ext h))
            simp only [f, Fin.cases_succ, PaperLib.SimpleGraph.apexJoin_adj_succ_succ,
              _root_.SimpleGraph.compl_adj, ne_eq]
            exact ⟨heij, ht_indep (e i).2 (e j).2 heij⟩

/-- Structural guarantees on the output of `PaperLib.Computability.independentSetToEdgeSGI`:
for every `I : IndependentSetInstance`, both host and pattern graphs are connected, the pattern
graph has at least `2` vertices and at most as many vertices as the host graph, and the pattern
graph has no isolated vertices. -/
theorem independentSetToEdgeSGI_properties (I : IndependentSetInstance) :
    (independentSetToEdgeSGI I).1.2.Connected ∧
    (independentSetToEdgeSGI I).2.2.Connected ∧
    2 ≤ (independentSetToEdgeSGI I).2.1 ∧
    (independentSetToEdgeSGI I).2.1 ≤ (independentSetToEdgeSGI I).1.1 ∧
    ∀ u, ∃ v, (independentSetToEdgeSGI I).2.2.Adj u v := by
  rcases I with ⟨⟨n, G⟩, k⟩
  rw [independentSetToEdgeSGI_def]
  by_cases hk0 : k = 0
  · subst hk0
    rw [ite_eq_left rfl]
    exact ⟨top_succ_connected 1, top_succ_connected 1, le_rfl, le_rfl,
      top_succ_no_isolated 1 le_rfl⟩
  · rw [ite_eq_right hk0]
    by_cases hnk : n < k
    · rw [ite_eq_left hnk]
      refine ⟨_root_.SimpleGraph.connected_pathGraph_add_one 2, top_succ_connected 2, ?_, ?_,
        top_succ_no_isolated 2 (by omega)⟩ <;> dsimp only <;> omega
    · rw [ite_eq_right hnk]
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      refine ⟨PaperLib.SimpleGraph.connected_apexJoin Gᶜ, top_succ_connected k, ?_, ?_,
        top_succ_no_isolated k hk1⟩ <;> dsimp only <;> omega

/-- `PaperLib.Computability.independentSetToEdgeSGI` is computable in polynomial time. -/
theorem computableInPolyTime_independentSetToEdgeSGI :
    ComputableInPolyTime encodeIndependentSet encodeSGI independentSetToEdgeSGI := by
  have hmatCone := flatMap_range_bits_mt (enc := encPair encFinGraph encUnary)
    (n := fun I : IndependentSetInstance ↦ I.fst.fst + 1)
    (f := fun I u v ↦
      if decide (u = 0) then !(decide (v = 0))
      else if decide (v = 0) then true
      else !(decide (u - 1 = v - 1)) &&
        !((_root_.SimpleGraph.encodeFinGraph I.fst).getD ((u - 1) * I.fst.fst + (v - 1)) false))
    (by polytime) (by polytime)
  have hmatTop := flatMap_range_bits_mt (enc := encPair encFinGraph encUnary)
    (n := fun I : IndependentSetInstance ↦ I.snd + 1) (f := fun _ u v ↦ !(decide (u = v)))
    (by polytime) (by polytime)
  have hbranch :=
    (by polytime : Turing.MultiTapeTM.ComputableInPolyTime
        (fun I : IndependentSetInstance ↦ decide (I.snd = 0))
        (encPair encFinGraph encUnary) encBool).ite'
      (.const (_root_.SimpleGraph.encodeFinGraph ⟨2, ⊤⟩,
        _root_.SimpleGraph.encodeFinGraph ⟨2, ⊤⟩))
      ((by polytime : Turing.MultiTapeTM.ComputableInPolyTime
          (fun I : IndependentSetInstance ↦ decide (I.fst.fst < I.snd))
          (encPair encFinGraph encUnary) encBool).ite'
        (.const (_root_.SimpleGraph.encodeFinGraph ⟨3, _root_.SimpleGraph.pathGraph 3⟩,
          _root_.SimpleGraph.encodeFinGraph ⟨3, ⊤⟩))
        (hmatCone.prod hmatTop))
  refine computableInPolyTime_of_encode_eq (eb := encodeProdList id id)
    (computableInPolyTime_of_cslib hbranch) fun ⟨⟨n, G⟩, k⟩ ↦ ?_
  rw [independentSetToEdgeSGI_def, encodeSGI_apply]
  by_cases hk0 : k = 0
  · simp [hk0, encodeProdList_apply]
  · by_cases hnk : n < k
    · simp [hk0, hnk, encodeProdList_apply]
    · simp only [hk0, hnk, ↓reduceIte, decide_false, Bool.false_eq_true, encodeProdList_apply]
      congr 1
      · congr 1
        refine encodeFinGraph_eq_flatMap_range (PaperLib.SimpleGraph.apexJoin Gᶜ) _ fun u v ↦ ?_
        dsimp only [PaperLib.SimpleGraph.apexJoin]
        by_cases hu_z : u.val = 0 <;> by_cases hv_z : v.val = 0
        · simp [hu_z, hv_z]
        · simp [hu_z, hv_z]
        · simp [hu_z, hv_z]
        · have hu_lt : u.val - 1 < n := by omega
          have hv_lt : v.val - 1 < n := by omega
          rw [encodeFinGraph_getD_entry ⟨n, G⟩ ⟨u.val - 1, hu_lt⟩ ⟨v.val - 1, hv_lt⟩]
          by_cases hadj : G.Adj ⟨u.val - 1, hu_lt⟩ ⟨v.val - 1, hv_lt⟩ <;>
            by_cases heq : u.val - 1 = v.val - 1 <;>
            simp [hu_z, hv_z, hadj, heq, _root_.SimpleGraph.compl_adj, Fin.ext_iff]
      · congr 1
        refine encodeFinGraph_eq_flatMap_range (⊤ : _root_.SimpleGraph (Fin (k + 1))) _
          fun u v ↦ ?_
        classical
        simp [Fin.ext_iff]

/-- Polynomial-time many-one reduction from `independentSetLanguage` to `edgeInducedSGILanguage`.
-/
theorem polyTimeManyOneReducible_independentSet_edgeInducedSGI :
    PolyTimeManyOneReducible encodeIndependentSet encodeSGI
      independentSetLanguage edgeInducedSGILanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨independentSetToEdgeSGI, computableInPolyTime_independentSetToEdgeSGI,
      fun I ↦ (independentSetToEdgeSGI_mem_iff I).symm⟩

/-- `edgeInducedSGILanguage` is unconditionally $\mathrm{NP}$-hard under `encodeSGI`. -/
theorem edgeInducedSGILanguage_isNPHard :
    IsNPHard encodeSGI edgeInducedSGILanguage :=
  independentSetLanguage_isNPHard.of_retract_manyOneReducible
    polyTimeManyOneReducible_independentSet_edgeInducedSGI
    embedSGI retractIS computableInPolyTime_embedSGI computableInPolyTime_retractIS
    retractIS_embedSGI

/-- `edgeInducedSGILanguage` is unconditionally $\mathrm{NP}$-complete under `encodeSGI`. -/
theorem edgeInducedSGILanguage_isNPComplete :
    IsNPComplete encodeSGI edgeInducedSGILanguage :=
  isNPComplete_iff.mpr ⟨edgeInducedSGILanguage_inNP, edgeInducedSGILanguage_isNPHard⟩

/-- $\mathrm{P} = \mathrm{NP}$ collapse criterion for `edgeInducedSGILanguage`. -/
theorem inP_edgeInducedSGILanguage_iff_eq :
    InP encodeSGI edgeInducedSGILanguage ↔
      {S : Set SGIInstance | InP encodeSGI S} =
        {S : Set SGIInstance | InNP encodeSGI S} :=
  edgeInducedSGILanguage_isNPComplete.inP_iff_eq

end PaperLib.Computability
