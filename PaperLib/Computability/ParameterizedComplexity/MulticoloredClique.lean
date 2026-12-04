module

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.XP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fintype.Pigeonhole

/-!
# The Multicolored Clique Problem and Its `W[1]`-Hardness

In parameterized complexity theory, an instance of the *Multicolored Clique* problem consists of a
finite simple graph `G` together with a partition of its vertex set into `κ` pairwise disjoint
independent color classes `V₀, …, V_{κ - 1}`, asking whether `G` contains a clique of size `κ`
(equivalently, a clique selecting exactly one vertex from each color class). We formalize
`MulticoloredClique` over `Cslib.Complexity.Graph` under standard Lean axioms, prove the exact
transversal characterization of multicolored cliques, establish `NP`-membership and
`NP`-completeness, and prove `W[1]`-hardness with respect to the number of color classes `κ` via a
polynomial-time parameterized reduction from `Cslib.Complexity.Clique`.

## Main definitions

* `PaperLib.Complexity.MulticoloredCliqueInstance`: a graph paired with a list of vertex color
  classes.
* `PaperLib.Complexity.encMulticoloredCliqueInstance`: canonical binary encoding of multicolored
  clique instances.
* `PaperLib.Complexity.MulticoloredCliqueInstance.IsKPartite`: predicate stating that the color
  classes partition the vertex set into pairwise disjoint independent sets.
* `PaperLib.Complexity.MulticoloredClique`: the set of satisfiable `k`-partite multicolored clique
  instances.
* `PaperLib.Complexity.cliqueToMulticoloredClique`: polynomial-time parameterized reduction from
  `Clique` to `MulticoloredClique`.

## Main results

* `PaperLib.Complexity.mem_MulticoloredClique_iff_exists_choice`: a `k`-partite instance belongs to
  `MulticoloredClique` if and only if there exists a transversal selecting one vertex from each
  color class whose vertices are pairwise adjacent.
* `PaperLib.Complexity.MulticoloredClique_mem_NP`: `MulticoloredClique` belongs to `NP`.
* `PaperLib.Complexity.fptReducible_Clique_MulticoloredClique`: `Clique` is FPT-reducible to
  `MulticoloredClique` with parameter equal to the number of color classes.
* `PaperLib.Complexity.MulticoloredClique_wHard`: `MulticoloredClique` is `W[1]`-hard for the
  number of color classes.
* `PaperLib.Complexity.MulticoloredClique_npComplete`: `MulticoloredClique` is `NP`-complete.

## References

* M. R. Fellows, D. Hermelin, F. A. Rosamond, and S. Vialette, *On the parameterized complexity of
  multiple-interval graph problems*, Theoretical Computer Science 410(1):53–61, 2009,
  `doi:10.1016/j.tcs.2008.09.065`.
* K. Pietrzak, *On the parameterized complexity of the fixed alphabet shortest common supersequence
  and longest common subsequence problems*, Journal of Computer and System Sciences 67(4):757–771,
  2003, `doi:10.1016/S0022-0000(03)00078-3`.
* M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk, and
  S. Saurabh, *Parameterized Algorithms*, Springer, 2015, Section 13.2,
  `doi:10.1007/978-3-319-21275-3`.
-/

public section

namespace PaperLib

namespace Complexity

open Cslib.Complexity Turing.MultiTapeTM

/-- An instance of *Multicolored Clique*: a finite graph `graph` together with a list `parts` of
vertex color classes. The parameter is the number of color classes `parts.length`. -/
@[ext]
structure MulticoloredCliqueInstance where
  /-- The underlying finite graph. -/
  graph : Graph
  /-- The vertex color classes `V₀, …, V_{κ - 1}`. -/
  parts : List (List ℕ)
  deriving DecidableEq

instance instInhabitedMulticoloredCliqueInstance : Inhabited MulticoloredCliqueInstance :=
  ⟨⟨⟨[], []⟩, []⟩⟩

/-- Binary encoding of lists of vertex color classes, with vertex identifiers in binary. -/
abbrev encColorParts : List (List ℕ) ↪ List Bool :=
  encList (encList encNat)

/-- Binary encoding of `MulticoloredCliqueInstance` as the pair `(graph, parts)`. -/
def encMulticoloredCliqueInstance : MulticoloredCliqueInstance ↪ List Bool :=
  ⟨fun x ↦ encPair encGraph encColorParts (x.graph, x.parts), fun x y h ↦ by
    have h' := (encPair encGraph encColorParts).injective h
    cases x; cases y; simp_all⟩

@[simp]
theorem encMulticoloredCliqueInstance_apply (x : MulticoloredCliqueInstance) :
    encMulticoloredCliqueInstance x = encPair encGraph encColorParts (x.graph, x.parts) := by
  rfl

private theorem computableInDegree_multicoloredFields :
    ComputableInDegree (fun x : MulticoloredCliqueInstance ↦ (x.graph, x.parts))
      encMulticoloredCliqueInstance (encPair encGraph encColorParts) 1 1 :=
  ComputableInDegree.of_eq fun _ ↦ rfl

/-- Projecting `MulticoloredCliqueInstance.graph` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_multicolored_graph {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → MulticoloredCliqueInstance}
    (hf : ComputableInPolyTime f encIn encMulticoloredCliqueInstance) :
    ComputableInPolyTime (fun a ↦ (f a).graph) encIn encGraph :=
  (ComputableInDegree.fst' computableInDegree_multicoloredFields).computableInPolyTime.comp hf

/-- Projecting `MulticoloredCliqueInstance.parts` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_multicolored_parts {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → MulticoloredCliqueInstance}
    (hf : ComputableInPolyTime f encIn encMulticoloredCliqueInstance) :
    ComputableInPolyTime (fun a ↦ (f a).parts) encIn encColorParts :=
  (ComputableInDegree.snd' computableInDegree_multicoloredFields).computableInPolyTime.comp hf

/-- Constructing a `MulticoloredCliqueInstance` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_multicolored_mk {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → Graph} {p : γ → List (List ℕ)}
    (hg : ComputableInPolyTime g encIn encGraph)
    (hp : ComputableInPolyTime p encIn encColorParts) :
    ComputableInPolyTime (fun a ↦ (⟨g a, p a⟩ : MulticoloredCliqueInstance))
      encIn encMulticoloredCliqueInstance :=
  (hg.prod hp).of_enc_eq fun _ ↦ rfl

/-- Semantic predicate stating that `x.parts` partitions `x.graph.vertices` into pairwise disjoint
independent color classes. -/
def MulticoloredCliqueInstance.IsKPartite (x : MulticoloredCliqueInstance) : Prop :=
  (∀ p ∈ x.parts, ∀ v ∈ p, v ∈ x.graph.vertices) ∧
  (∀ v ∈ x.graph.vertices, ∃ p ∈ x.parts, v ∈ p) ∧
  (∀ i j (hi : i < x.parts.length) (hj : j < x.parts.length),
    i < j → ∀ v, v ∈ x.parts[i] → v ∉ x.parts[j]) ∧
  (∀ p ∈ x.parts, ∀ u ∈ p, ∀ v ∈ p, ¬x.graph.toSimpleGraph.Adj u v)

/-- Executable Boolean test for `MulticoloredCliqueInstance.IsKPartite`. -/
def MulticoloredCliqueInstance.isKPartiteBool (x : MulticoloredCliqueInstance) : Bool :=
  (x.parts.all fun p ↦ p.all fun v ↦ decide (v ∈ x.graph.vertices)) &&
  (x.graph.vertices.all fun v ↦ x.parts.any fun p ↦ decide (v ∈ p)) &&
  ((List.range x.parts.length).all fun i ↦ (List.range x.parts.length).all fun j ↦
    decide (j ≤ i) || (x.parts.getD i []).all fun v ↦ decide (v ∉ x.parts.getD j [])) &&
  (x.parts.all fun p ↦ p.all fun u ↦ p.all fun v ↦ !x.graph.adjBool u v)

/-- `isKPartiteBool` decides `IsKPartite`. -/
theorem MulticoloredCliqueInstance.isKPartiteBool_eq_true_iff (x : MulticoloredCliqueInstance) :
    x.isKPartiteBool = true ↔ x.IsKPartite := by
  simp only [isKPartiteBool, IsKPartite, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq,
    Graph.adjBool_eq_false_iff, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  constructor
  · intro h i j hi hj hij v hvi hvj
    rcases h i hi j hj with hle | hdisj
    · omega
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hj, Option.getD_some] at hdisj
      exact hdisj v hvi hvj
  · intro h i hi j hj
    by_cases hle : j ≤ i
    · exact Or.inl hle
    · refine Or.inr ?_
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hj, Option.getD_some]
      exact h i j hi hj (by omega)

/-- `isKPartiteBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isKPartiteBool :
    ComputableInPolyTime MulticoloredCliqueInstance.isKPartiteBool
      encMulticoloredCliqueInstance encBool := by
  have hg : ComputableInPolyTime (fun x : MulticoloredCliqueInstance ↦ x.graph)
      encMulticoloredCliqueInstance encGraph := by fun_prop
  have hp : ComputableInPolyTime (fun x : MulticoloredCliqueInstance ↦ x.parts)
      encMulticoloredCliqueInstance encColorParts := by fun_prop
  have hv : ComputableInPolyTime (fun x : MulticoloredCliqueInstance ↦ x.graph.vertices)
      encMulticoloredCliqueInstance (encList encNat) := by
    have hfields : ComputableInDegree (fun G : Graph ↦ (G.vertices, G.edges))
        encGraph (encPair (encList encNat) (encList (encPair encNat encNat))) 1 1 :=
      ComputableInDegree.of_eq fun _ ↦ rfl
    exact (ComputableInDegree.fst' hfields).computableInPolyTime.comp hg
  have hc1 : ComputableInPolyTime
      (fun x : MulticoloredCliqueInstance ↦
        x.parts.all fun p ↦ p.all fun v ↦ decide (v ∈ x.graph.vertices))
      encMulticoloredCliqueInstance encBool := by
    polytime
  have hc2 : ComputableInPolyTime
      (fun x : MulticoloredCliqueInstance ↦
        x.graph.vertices.all fun v ↦ x.parts.any fun p ↦ decide (v ∈ p))
      encMulticoloredCliqueInstance encBool := by
    polytime
  have hc3 : ComputableInPolyTime
      (fun x : MulticoloredCliqueInstance ↦
        (List.range x.parts.length).all fun i ↦ (List.range x.parts.length).all fun j ↦
          decide (j ≤ i) || (x.parts.getD i []).all fun v ↦ decide (v ∉ x.parts.getD j []))
      encMulticoloredCliqueInstance encBool := by
    refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
    refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
    let encQ := encPair (encPair encMulticoloredCliqueInstance encUnary) encUnary
    have hpartsQ : ComputableInPolyTime
        (fun q : (MulticoloredCliqueInstance × ℕ) × ℕ ↦ q.1.1.parts) encQ encColorParts := by
      fun_prop
    have hiIdx : ComputableInPolyTime
        (fun q : (MulticoloredCliqueInstance × ℕ) × ℕ ↦ q.1.2) encQ encUnary := by
      fun_prop
    have hjIdx : ComputableInPolyTime
        (fun q : (MulticoloredCliqueInstance × ℕ) × ℕ ↦ q.2) encQ encUnary := by
      fun_prop
    have hi := ComputableInPolyTime.listGetDWithInput (encA := encList encNat) hpartsQ hiIdx []
    have hj := ComputableInPolyTime.listGetDWithInput (encA := encList encNat) hpartsQ hjIdx []
    have hle : ComputableInPolyTime
        (fun q : (MulticoloredCliqueInstance × ℕ) × ℕ ↦ decide (q.2 ≤ q.1.2)) encQ encBool := by
      polytime
    have hdisj : ComputableInPolyTime
        (fun q : (MulticoloredCliqueInstance × ℕ) × ℕ ↦
          (q.1.1.parts.getD q.1.2 []).all fun v ↦ decide (v ∉ q.1.1.parts.getD q.2 []))
        encQ encBool :=
      ComputableInPolyTime.allWithInput hi
        (ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.decide_mem
            (hj.comp (ComputableInPolyTime.fst encQ encNat))
            (ComputableInPolyTime.snd encQ encNat)))
    exact ComputableInPolyTime.bool_or' hle hdisj
  have hc4 : ComputableInPolyTime
      (fun x : MulticoloredCliqueInstance ↦
        x.parts.all fun p ↦ p.all fun u ↦ p.all fun v ↦ !x.graph.adjBool u v)
      encMulticoloredCliqueInstance encBool := by
    polytime
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hc1 hc2) hc3) hc4

/-- **The Multicolored Clique problem**: `k`-partite graph instances `(G, (V₀, …, V_{k - 1}))` such
that `G` contains a clique of size `k`. -/
def MulticoloredClique : Set MulticoloredCliqueInstance :=
  {x | x.IsKPartite ∧ (⟨x.graph, x.parts.length⟩ : CliqueInstance) ∈ Clique}

/-- In a `k`-partite instance, every vertex in any color class belongs to `x.graph.vertices`. -/
theorem MulticoloredCliqueInstance.IsKPartite.mem_vertices_of_mem_parts
    {x : MulticoloredCliqueInstance} (hx : x.IsKPartite) {p : List ℕ} (hp : p ∈ x.parts)
    {v : ℕ} (hv : v ∈ p) : v ∈ x.graph.vertices :=
  hx.1 p hp v hv

/-- In a `k`-partite instance, two vertices in color classes at distinct indices are unequal. -/
theorem MulticoloredCliqueInstance.IsKPartite.ne_of_mem_parts {x : MulticoloredCliqueInstance}
    (hx : x.IsKPartite) {i j : ℕ} (hi : i < x.parts.length) (hj : j < x.parts.length)
    (hne : i ≠ j) {u v : ℕ} (hu : u ∈ x.parts[i]) (hv : v ∈ x.parts[j]) : u ≠ v := by
  intro huv
  subst huv
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hx.2.2.1 i j hi hj hij u hu hv
  · exact hx.2.2.1 j i hj hi hji u hv hu

/-- **Transversal characterization of `MulticoloredClique`**: a `k`-partite instance belongs to
`MulticoloredClique` if and only if there is a list `S` of length `k` choosing one vertex from each
color class `x.parts[i]` whose chosen vertices are pairwise adjacent in `x.graph`. -/
theorem mem_MulticoloredClique_iff_exists_choice {x : MulticoloredCliqueInstance} :
    x ∈ MulticoloredClique ↔
      x.IsKPartite ∧ ∃ S : List ℕ, ∃ hlen : S.length = x.parts.length,
        (∀ i (hi : i < x.parts.length), S[i]'(hlen.symm ▸ hi) ∈ x.parts[i]) ∧
        ∀ i j (hi : i < S.length) (hj : j < S.length), i < j →
          x.graph.toSimpleGraph.Adj S[i] S[j] := by
  classical
  simp only [MulticoloredClique, Set.mem_ofPred_eq, mem_Clique_iff_mk]
  refine and_congr_right fun hx ↦ ?_
  set k := x.parts.length
  constructor
  · rintro ⟨T, hTV, hclique⟩
    have hpair := hclique.isClique
    have hcard := hclique.card_eq
    have hcolor : ∀ v : T, ∃ i : Fin k, v.1 ∈ x.parts[i.1] := by
      intro ⟨v, hvT⟩
      obtain ⟨p, hp, hvp⟩ := hx.2.1 v (hTV v hvT)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      exact ⟨⟨i, hi⟩, hvp⟩
    choose color hcolor_mem using hcolor
    have hinj : Function.Injective color := by
      intro u v huv
      by_contra hne
      have hadj : x.graph.toSimpleGraph.Adj u.1 v.1 :=
        hpair u.2 v.2 (Subtype.coe_ne_coe.mpr hne)
      exact hx.2.2.2 (x.parts[(color u).1]) (List.getElem_mem _) u.1 (hcolor_mem u)
        v.1 (huv ▸ hcolor_mem v) hadj
    have hcardT : Fintype.card T = Fintype.card (Fin k) := by
      rw [Fintype.card_coe, hcard, Fintype.card_fin]
    let e : T ≃ Fin k := Equiv.ofBijective color
      ((Fintype.bijective_iff_injective_and_card color).2 ⟨hinj, hcardT⟩)
    refine ⟨List.ofFn (fun i : Fin k ↦ (e.symm i).1), List.length_ofFn, ?_, ?_⟩
    · intro i hi
      simp only [List.getElem_ofFn]
      have heq : color (e.symm ⟨i, hi⟩) = ⟨i, hi⟩ := e.apply_symm_apply ⟨i, hi⟩
      simpa [heq] using hcolor_mem (e.symm ⟨i, hi⟩)
    · intro i j hi hj hij
      rw [List.length_ofFn] at hi hj
      simp only [List.getElem_ofFn]
      have hne_fin : (⟨i, hi⟩ : Fin k) ≠ ⟨j, hj⟩ := fun h ↦ by
        have hval := congrArg Fin.val h
        dsimp only at hval
        omega
      have hne_sub : e.symm ⟨i, hi⟩ ≠ e.symm ⟨j, hj⟩ := e.symm.injective.ne hne_fin
      exact hpair (e.symm ⟨i, hi⟩).2 (e.symm ⟨j, hj⟩).2 (Subtype.coe_ne_coe.mpr hne_sub)
  · rintro ⟨S, hlen, hmem, hadj⟩
    have hnodup : S.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      dsimp only at hij
      by_contra hne
      have hne_idx : i ≠ j := fun h ↦ hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_idx with hlt | hgt
      · exact (hadj i j hi hj hlt).ne hij
      · exact (hadj j i hj hi hgt).ne hij.symm
    refine ⟨S.toFinset, ?_, ⟨?_, ?_⟩⟩
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hv)
      exact hx.1 (x.parts[i]) (List.getElem_mem (hlen ▸ hi)) (S[i]) (hmem i (hlen ▸ hi))
    · intro u hu v hv huv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hu)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hv)
      have hij : i ≠ j := fun h ↦ huv (by subst h; rfl)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hadj i j hi hj hlt
      · exact (hadj j i hj hi hgt).symm
    · rw [List.toFinset_card_of_nodup hnodup, hlen]

/-- Reduction from `MulticoloredClique` to `Clique` checking `isKPartiteBool` first. -/
def multicoloredToClique (x : MulticoloredCliqueInstance) : CliqueInstance :=
  if x.isKPartiteBool then ⟨x.graph, x.parts.length⟩ else ⟨⟨[], []⟩, 1⟩

/-- `multicoloredToClique` is computable in polynomial time. -/
theorem computableInPolyTime_multicoloredToClique :
    ComputableInPolyTime multicoloredToClique encMulticoloredCliqueInstance encCliqueInstance := by
  have hcond := computableInPolyTime_isKPartiteBool
  have hg : ComputableInPolyTime (fun x : MulticoloredCliqueInstance ↦ x.graph)
      encMulticoloredCliqueInstance encGraph := by fun_prop
  have hp : ComputableInPolyTime (fun x : MulticoloredCliqueInstance ↦ x.parts)
      encMulticoloredCliqueInstance encColorParts := by fun_prop
  have hlen : ComputableInPolyTime (fun x : MulticoloredCliqueInstance ↦ x.parts.length)
      encMulticoloredCliqueInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hyes := encCliqueInstance_mk_polyTime hg hlen
  exact hcond.ite hyes (ComputableInPolyTime.const _)

/-- `multicoloredToClique x` belongs to `Clique` if and only if `x` belongs to
`MulticoloredClique`. -/
theorem multicoloredToClique_mem_iff (x : MulticoloredCliqueInstance) :
    multicoloredToClique x ∈ Clique ↔ x ∈ MulticoloredClique := by
  unfold multicoloredToClique
  by_cases hk : x.isKPartiteBool = true
  · simp only [hk, ↓reduceIte, MulticoloredClique, Set.mem_ofPred_eq,
      (MulticoloredCliqueInstance.isKPartiteBool_eq_true_iff x).1 hk, true_and]
  · simp only [hk, Bool.false_eq_true, ↓reduceIte, MulticoloredClique, Set.mem_ofPred_eq]
    have hnot : ¬x.IsKPartite := fun h ↦
      hk ((MulticoloredCliqueInstance.isKPartiteBool_eq_true_iff x).2 h)
    refine iff_of_false ?_ fun h ↦ hnot h.1
    rw [mem_Clique_iff_mk]
    rintro ⟨S, hSV, hcl⟩
    have hcard := hcl.card_eq
    have hempty : S = ∅ := Finset.eq_empty_of_forall_notMem fun v hv ↦ by simpa using hSV v hv
    simp [hempty] at hcard

/-- `multicoloredToClique` is a polynomial-time many-one reduction from `MulticoloredClique` to
`Clique`. -/
theorem polyTimeReducible_MulticoloredClique_Clique :
    PolyTimeReducible encMulticoloredCliqueInstance encCliqueInstance
      MulticoloredClique Clique :=
  ⟨multicoloredToClique, computableInPolyTime_multicoloredToClique, fun x ↦
    (multicoloredToClique_mem_iff x).symm⟩

/-- **`MulticoloredClique ∈ NP`**. -/
theorem MulticoloredClique_mem_NP : MulticoloredClique ∈ NP encMulticoloredCliqueInstance :=
  polyTimeReducible_MulticoloredClique_Clique.mem_NP Clique.mem_NP

/-! ### Parameterized reduction from `Clique` to `MulticoloredClique` -/

/-- Fixed `k`-partite no-instance: one vertex `[0]` partitioned into two parts `[[0], []]`, where
the second color class is empty so no `2`-clique exists. -/
private def noMulticoloredInstance : MulticoloredCliqueInstance :=
  ⟨⟨[0], []⟩, [[0], []]⟩

private theorem noMulticoloredInstance_isKPartite : noMulticoloredInstance.IsKPartite := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp v hv
    simp only [noMulticoloredInstance, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simpa [noMulticoloredInstance] using hv
    · simp at hv
  · intro v hv
    simp only [noMulticoloredInstance, List.mem_singleton] at hv
    subst hv
    exact ⟨[0], by simp [noMulticoloredInstance], by simp⟩
  · intro i j hi hj hij v hvi hvj
    simp only [noMulticoloredInstance, List.length_cons, List.length_nil] at hi hj
    have h0 : i = 0 ∧ j = 1 := by omega
    rcases h0 with ⟨rfl, rfl⟩
    simp [noMulticoloredInstance] at hvj
  · intro p _ u _ v _ hadj
    simp [noMulticoloredInstance, Graph.toSimpleGraph_adj] at hadj

private theorem noMulticoloredInstance_notMem : noMulticoloredInstance ∉ MulticoloredClique := by
  rw [mem_MulticoloredClique_iff_exists_choice]
  rintro ⟨-, S, hlen, hmem, -⟩
  have h1 : 1 < noMulticoloredInstance.parts.length := by decide
  have hm := hmem 1 h1
  simp [noMulticoloredInstance] at hm

/-- Color-`i` copy of vertex index `idx` in a graph with `n` distinct vertices: encoded as
`i * n + idx`. -/
private def colorVertex (n i idx : ℕ) : ℕ :=
  i * n + idx

private theorem colorVertex_inj {n i₁ idx₁ i₂ idx₂ : ℕ} (h₁ : idx₁ < n) (h₂ : idx₂ < n)
    (heq : colorVertex n i₁ idx₁ = colorVertex n i₂ idx₂) : i₁ = i₂ ∧ idx₁ = idx₂ := by
  unfold colorVertex at heq
  have hdiv₁ : (i₁ * n + idx₁) / n = i₁ := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h₁,
      Nat.zero_add]
  have hdiv₂ : (i₂ * n + idx₂) / n = i₂ := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h₂,
      Nat.zero_add]
  have hi : i₁ = i₂ := by rw [← hdiv₁, ← hdiv₂, heq]
  subst hi
  exact ⟨rfl, by omega⟩

/-- The `k` color classes on `n` distinct vertices. -/
private def buildColorParts (n k : ℕ) : List (List ℕ) :=
  (List.range k).map fun i ↦ (List.range n).map (colorVertex n i)

/-- The edges between distinct color classes lifting edges of `G` on `V = G.distinctVertices`. -/
private def buildColorEdges (G : Graph) (V : List ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  let n := V.length
  (List.range k).flatMap fun i ↦
    (List.range k).flatMap fun j ↦
      if decide (i < j) then
        (List.range n).flatMap fun a ↦
          ((List.range n).filter fun b ↦ G.adjBool (V.getD a 0) (V.getD b 0)).map fun b ↦
            (colorVertex n i a, colorVertex n j b)
      else []

/-- **Reduction from `Clique` to `MulticoloredClique`**: given `(G, m)`, if `m ≤ |V|` (where
`V = G.distinctVertices`), create `m` copies `V₀, …, V_{m - 1}` of `V` with edges `(i, u) -- (j, v)`
whenever `i ≠ j` and `u -- v` in `G`; if `m > |V|`, return the fixed `k`-partite no-instance
`noMulticoloredInstance`. -/
def cliqueToMulticoloredClique (x : CliqueInstance) : MulticoloredCliqueInstance :=
  if decide (min (x.graph.distinctVertices.length + 1) x.m ≤
      x.graph.distinctVertices.length) then
    ⟨⟨(buildColorParts x.graph.distinctVertices.length
        (min (x.graph.distinctVertices.length + 1) x.m)).flatten,
      buildColorEdges x.graph x.graph.distinctVertices
        (min (x.graph.distinctVertices.length + 1) x.m)⟩,
      buildColorParts x.graph.distinctVertices.length
        (min (x.graph.distinctVertices.length + 1) x.m)⟩
  else
    noMulticoloredInstance

/-- Every output of `cliqueToMulticoloredClique` is `k`-partite. -/
theorem cliqueToMulticoloredClique_isKPartite (x : CliqueInstance) :
    (cliqueToMulticoloredClique x).IsKPartite := by
  unfold cliqueToMulticoloredClique
  set V := x.graph.distinctVertices
  set n := V.length
  set k := min (n + 1) x.m
  by_cases hkn : k ≤ n
  · simp only [decide_eq_true hkn, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp v hv
      exact List.mem_flatten.2 ⟨p, hp, hv⟩
    · intro v hv
      exact List.mem_flatten.1 hv
    · intro i j hi hj hij v hvi hvj
      simp only [buildColorParts, List.length_map, List.length_range] at hi hj
      simp only [buildColorParts, List.getElem_map, List.getElem_range, List.mem_map,
        List.mem_range] at hvi hvj
      obtain ⟨a, ha, rfl⟩ := hvi
      obtain ⟨b, hb, heq⟩ := hvj
      obtain ⟨rfl, -⟩ := colorVertex_inj hb ha heq
      omega
    · intro p hp u hu v hv hadj
      simp only [buildColorParts, List.mem_map, List.mem_range] at hp
      obtain ⟨c, -, rfl⟩ := hp
      simp only [List.mem_map, List.mem_range] at hu hv
      obtain ⟨a, ha, rfl⟩ := hu
      obtain ⟨b, hb, rfl⟩ := hv
      rw [Graph.toSimpleGraph_adj] at hadj
      rcases hadj.2 with hedge | hedge
      all_goals
        simp only [buildColorEdges, List.mem_flatMap, List.mem_range] at hedge
        obtain ⟨i, -, j, -, hij_mem⟩ := hedge
        by_cases hij : i < j
        · simp only [decide_eq_true hij, ↓reduceIte, List.mem_flatMap, List.mem_range,
            List.mem_map, List.mem_filter, Prod.mk.injEq] at hij_mem
          obtain ⟨a', ha', b', ⟨hb', -⟩, heq₁, heq₂⟩ := hij_mem
          obtain ⟨rfl, -⟩ := colorVertex_inj ha' (by omega) heq₁
          obtain ⟨rfl, -⟩ := colorVertex_inj hb' (by omega) heq₂
          omega
        · simp [decide_eq_false hij] at hij_mem
  · simp only [decide_eq_false hkn, Bool.false_eq_true, ↓reduceIte]
    exact noMulticoloredInstance_isKPartite

/-- Correctness of `cliqueToMulticoloredClique`: `cliqueToMulticoloredClique x ∈ MulticoloredClique`
if and only if `x ∈ Clique`. -/
theorem cliqueToMulticoloredClique_mem_iff (x : CliqueInstance) :
    cliqueToMulticoloredClique x ∈ MulticoloredClique ↔ x ∈ Clique := by
  have hkpart := cliqueToMulticoloredClique_isKPartite x
  unfold cliqueToMulticoloredClique
  set V := x.graph.distinctVertices
  set n := V.length
  set k := min (n + 1) x.m
  by_cases hkn : k ≤ n
  · have hxm : x.m ≤ n := by omega
    have hkm : k = x.m := Nat.min_eq_right (by omega)
    have hkpart' : (⟨⟨(buildColorParts n x.m).flatten, buildColorEdges x.graph V x.m⟩,
        buildColorParts n x.m⟩ : MulticoloredCliqueInstance).IsKPartite := by
      simpa [cliqueToMulticoloredClique, V, n, k, hkn, hxm, hkm] using hkpart
    have hcond_eq : decide (k ≤ n) = true := decide_eq_true hkn
    simp only [hcond_eq, ↓reduceIte]
    rw [hkm, mem_MulticoloredClique_iff_exists_choice]
    refine ⟨fun ⟨_, S, hlen, hmem, hadj⟩ ↦ ?_, fun hcl ↦ ⟨hkpart', ?_⟩⟩
    · simp only [buildColorParts, List.length_map, List.length_range] at hlen hmem
      rw [mem_Clique_iff]
      let idxOf : Fin x.m → ℕ := fun i ↦ S[i.1]'(hlen.symm ▸ i.2) % n
      have hS_eq : ∀ i : Fin x.m,
          idxOf i < n ∧ S[i.1]'(hlen.symm ▸ i.2) = colorVertex n i.1 (idxOf i) := by
        intro i
        have hm := hmem i.1 i.2
        simp only [List.getElem_map, List.getElem_range, List.mem_map, List.mem_range] at hm
        obtain ⟨a, ha, heq⟩ := hm
        have hmod : colorVertex n i.1 a % n = a := by
          unfold colorVertex
          rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
        refine ⟨?_, ?_⟩
        · dsimp only [idxOf]; rw [← heq, hmod]; exact ha
        · dsimp only [idxOf]; rw [← heq, hmod]
      have hadj_G : ∀ i j : Fin x.m, i < j →
          x.graph.toSimpleGraph.Adj (V.getD (idxOf i) 0) (V.getD (idxOf j) 0) := by
        intro i j hij
        have h1 := hadj i.1 j.1 (hlen.symm ▸ i.2) (hlen.symm ▸ j.2) hij
        rw [(hS_eq i).2, (hS_eq j).2, Graph.toSimpleGraph_adj] at h1
        rcases h1.2 with hedge | hedge
        · simp only [buildColorEdges, List.mem_flatMap, List.mem_range] at hedge
          obtain ⟨i', -, j', -, hij_mem⟩ := hedge
          by_cases hij' : i' < j'
          · simp only [decide_eq_true hij', ↓reduceIte, List.mem_flatMap, List.mem_range,
              List.mem_map, List.mem_filter, Prod.mk.injEq] at hij_mem
            obtain ⟨a, ha, b, ⟨hb, hbool⟩, heq₁, heq₂⟩ := hij_mem
            obtain ⟨-, rfl⟩ := colorVertex_inj ha (hS_eq i).1 heq₁
            obtain ⟨-, rfl⟩ := colorVertex_inj hb (hS_eq j).1 heq₂
            exact (x.graph.adjBool_eq_true_iff _ _).1 hbool
          · simp [decide_eq_false hij'] at hij_mem
        · simp only [buildColorEdges, List.mem_flatMap, List.mem_range] at hedge
          obtain ⟨i', -, j', -, hij_mem⟩ := hedge
          by_cases hij' : i' < j'
          · simp only [decide_eq_true hij', ↓reduceIte, List.mem_flatMap, List.mem_range,
              List.mem_map, List.mem_filter, Prod.mk.injEq] at hij_mem
            obtain ⟨a, ha, b, ⟨hb, -⟩, heq₁, heq₂⟩ := hij_mem
            obtain ⟨rfl, -⟩ := colorVertex_inj ha (hS_eq j).1 heq₁
            obtain ⟨rfl, -⟩ := colorVertex_inj hb (hS_eq i).1 heq₂
            have : j.1 < i.1 := hij'
            omega
          · simp [decide_eq_false hij'] at hij_mem
      let chosen : List ℕ := List.ofFn fun i : Fin x.m ↦ V.getD (idxOf i) 0
      have hchosen_nodup : chosen.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ hij
        rw [List.length_ofFn] at hi hj
        simp only [chosen, List.getElem_ofFn] at hij
        by_contra hne
        have hne' : i ≠ j := fun h ↦ hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · exact (hadj_G ⟨i, hi⟩ ⟨j, hj⟩ hlt).ne hij
        · exact (hadj_G ⟨j, hj⟩ ⟨i, hi⟩ hgt).ne hij.symm
      refine ⟨chosen.toFinset, ?_, ⟨?_, ?_⟩⟩
      · intro v hv
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hv)
        rw [List.length_ofFn] at hi
        simp only [chosen, List.getElem_ofFn]
        have hlt := (hS_eq ⟨i, hi⟩).1
        have hmemV : V.getD (idxOf ⟨i, hi⟩) 0 ∈ V := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact List.getElem_mem hlt
        exact (x.graph.mem_distinctVertices).1 hmemV
      · intro u hu v hv huv
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hu)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hv)
        rw [List.length_ofFn] at hi hj
        simp only [chosen, List.getElem_ofFn] at huv ⊢
        have hij : i ≠ j := fun h ↦ huv (by subst h; rfl)
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hadj_G ⟨i, hi⟩ ⟨j, hj⟩ hlt
        · exact (hadj_G ⟨j, hj⟩ ⟨i, hi⟩ hgt).symm
      · rw [List.toFinset_card_of_nodup hchosen_nodup]
        simp [chosen]
    · rw [mem_Clique_iff] at hcl
      obtain ⟨T, hTV, hclique⟩ := hcl
      have hpair := hclique.isClique
      have hcard := hclique.card_eq
      let Tlist := T.toList
      have hTlen : Tlist.length = x.m := by rw [Finset.length_toList, hcard]
      have hTnodup : Tlist.Nodup := Finset.nodup_toList T
      have hpos : ∀ i : Fin x.m, ∃ a < n, V.getD a 0 = Tlist[i.1]'(hTlen.symm ▸ i.2) := by
        intro i
        have hvV : Tlist[i.1]'(hTlen.symm ▸ i.2) ∈ V :=
          (x.graph.mem_distinctVertices).2 (hTV _ (Finset.mem_toList.1 (List.getElem_mem _)))
        obtain ⟨a, ha, heq⟩ := List.getElem_of_mem hvV
        refine ⟨a, ha, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some, heq]
      choose pos hpos_lt hpos_eq using hpos
      have hlen_parts : (buildColorParts n x.m).length = x.m := by simp [buildColorParts]
      refine ⟨List.ofFn (fun i : Fin x.m ↦ colorVertex n i.1 (pos i)),
        List.length_ofFn.trans hlen_parts.symm, ?_, ?_⟩
      · intro i hi
        have hi' : i < x.m := hlen_parts ▸ hi
        simp only [List.getElem_ofFn, buildColorParts, List.getElem_map, List.getElem_range,
          List.mem_map, List.mem_range]
        exact ⟨pos ⟨i, hi'⟩, hpos_lt ⟨i, hi'⟩, rfl⟩
      · intro i j hi hj hij
        rw [List.length_ofFn] at hi hj
        simp only [List.getElem_ofFn]
        have hne_v : Tlist[i]'(hTlen.symm ▸ hi) ≠ Tlist[j]'(hTlen.symm ▸ hj) := by
          intro heq
          have := (List.nodup_iff_injective_getElem.1 hTnodup) (a₁ := ⟨i, hTlen.symm ▸ hi⟩)
            (a₂ := ⟨j, hTlen.symm ▸ hj⟩) heq
          have hval := congrArg Fin.val this
          dsimp only at hval
          omega
        have hadj_ij : x.graph.toSimpleGraph.Adj (V.getD (pos ⟨i, hi⟩) 0)
            (V.getD (pos ⟨j, hj⟩) 0) := by
          rw [hpos_eq ⟨i, hi⟩, hpos_eq ⟨j, hj⟩]
          exact hpair (Finset.mem_toList.1 (List.getElem_mem _))
            (Finset.mem_toList.1 (List.getElem_mem _)) hne_v
        have hbool : x.graph.adjBool (V.getD (pos ⟨i, hi⟩) 0) (V.getD (pos ⟨j, hj⟩) 0) = true :=
          (x.graph.adjBool_eq_true_iff _ _).2 hadj_ij
        rw [Graph.toSimpleGraph_adj]
        refine ⟨fun heq ↦ ?_, Or.inl ?_⟩
        · obtain ⟨rfl, -⟩ := colorVertex_inj (hpos_lt ⟨i, hi⟩) (hpos_lt ⟨j, hj⟩) heq
          omega
        · simp only [buildColorEdges, List.mem_flatMap, List.mem_range]
          refine ⟨i, hi, j, hj, ?_⟩
          simp only [decide_eq_true hij, ↓reduceIte, List.mem_flatMap, List.mem_range,
            List.mem_map, List.mem_filter]
          exact ⟨pos ⟨i, hi⟩, hpos_lt ⟨i, hi⟩, pos ⟨j, hj⟩, ⟨hpos_lt ⟨j, hj⟩, hbool⟩, rfl⟩
  · simp only [decide_eq_false hkn, Bool.false_eq_true, ↓reduceIte]
    refine iff_of_false noMulticoloredInstance_notMem fun hcl ↦ ?_
    have hle : x.m ≤ x.graph.vertices.toFinset.card := Graph.le_card_of_mem_Clique hcl
    have hlen : n = x.graph.vertices.toFinset.card := x.graph.length_distinctVertices
    omega

/-- `cliqueToMulticoloredClique` bounds the parameter `parts.length` by `x.m + 2`. -/
theorem cliqueToMulticoloredClique_parts_length_le (x : CliqueInstance) :
    (cliqueToMulticoloredClique x).parts.length ≤ x.m + 2 := by
  unfold cliqueToMulticoloredClique
  by_cases hkn : min (x.graph.distinctVertices.length + 1) x.m ≤ x.graph.distinctVertices.length
  · simp only [decide_eq_true hkn, ↓reduceIte, buildColorParts, List.length_map, List.length_range]
    exact (Nat.min_le_right _ _).trans (Nat.le_add_right _ 2)
  · simp only [decide_eq_false hkn, Bool.false_eq_true, ↓reduceIte, noMulticoloredInstance,
      List.length_cons, List.length_nil]
    omega

/-- `cliqueToMulticoloredClique` is computable in polynomial time. -/
theorem computableInPolyTime_cliqueToMulticoloredClique :
    ComputableInPolyTime cliqueToMulticoloredClique
      encCliqueInstance encMulticoloredCliqueInstance := by
  have hg : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph)
      encCliqueInstance encGraph := by fun_prop
  have hm : ComputableInPolyTime (fun x : CliqueInstance ↦ x.m)
      encCliqueInstance encNat := by fun_prop
  have hV : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph.distinctVertices)
      encCliqueInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hg
  have hn : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph.distinctVertices.length)
      encCliqueInstance encUnary := by fun_prop
  have hn1 : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph.distinctVertices.length + 1)
      encCliqueInstance encUnary :=
    ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1)
  have hk : ComputableInPolyTime
      (fun x : CliqueInstance ↦ min (x.graph.distinctVertices.length + 1) x.m)
      encCliqueInstance encUnary :=
    ComputableInPolyTime.binary_min_unary' hn1 hm
  have hcond : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        decide (min (x.graph.distinctVertices.length + 1) x.m ≤
          x.graph.distinctVertices.length))
      encCliqueInstance encBool := by
    polytime
  have hparts : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        buildColorParts x.graph.distinctVertices.length
          (min (x.graph.distinctVertices.length + 1) x.m))
      encCliqueInstance encColorParts := by
    unfold buildColorParts colorVertex
    polytime
  have hedges : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        buildColorEdges x.graph x.graph.distinctVertices
          (min (x.graph.distinctVertices.length + 1) x.m))
      encCliqueInstance (encList (encPair encNat encNat)) := by
    unfold buildColorEdges colorVertex
    polytime
  have hgraph : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        (⟨(buildColorParts x.graph.distinctVertices.length
            (min (x.graph.distinctVertices.length + 1) x.m)).flatten,
          buildColorEdges x.graph x.graph.distinctVertices
            (min (x.graph.distinctVertices.length + 1) x.m)⟩ : Graph))
      encCliqueInstance encGraph := by
    have hflat : ComputableInPolyTime
        (fun x : CliqueInstance ↦
          (buildColorParts x.graph.distinctVertices.length
            (min (x.graph.distinctVertices.length + 1) x.m)).flatten)
        encCliqueInstance (encList encNat) := by fun_prop
    exact (hflat.prod hedges).of_enc_eq fun _ ↦ rfl
  have hyes := computableInPolyTime_multicolored_mk hgraph hparts
  have hno : ComputableInPolyTime (fun _ : CliqueInstance ↦ noMulticoloredInstance)
      encCliqueInstance encMulticoloredCliqueInstance :=
    ComputableInPolyTime.const noMulticoloredInstance
  exact hcond.ite hyes hno

/-- **`Clique` is FPT-reducible to `MulticoloredClique`**, parameterized by the number of color
classes. -/
theorem fptReducible_Clique_MulticoloredClique :
    FPTReducible encCliqueInstance encMulticoloredCliqueInstance (·.m) (fun x ↦ x.parts.length)
      Clique MulticoloredClique :=
  FPTReducible.of_computableInPolyTime computableInPolyTime_cliqueToMulticoloredClique
    (h := fun m ↦ m + 2) cliqueToMulticoloredClique_parts_length_le
    fun x ↦ (cliqueToMulticoloredClique_mem_iff x).symm

/-- **`Clique` is polynomial-time many-one reducible to `MulticoloredClique`**. -/
theorem polyTimeReducible_Clique_MulticoloredClique :
    PolyTimeReducible encCliqueInstance encMulticoloredCliqueInstance Clique MulticoloredClique :=
  ⟨cliqueToMulticoloredClique, computableInPolyTime_cliqueToMulticoloredClique,
    fun x ↦ (cliqueToMulticoloredClique_mem_iff x).symm⟩

/-- **`MulticoloredClique` is `W[1]`-hard** for the parameter equal to the number of color classes
(Fellows et al. 2009; Pietrzak 2003). -/
theorem MulticoloredClique_wHard :
    WHard 1 encMulticoloredCliqueInstance (fun x ↦ x.parts.length) MulticoloredClique :=
  Clique_wHard.trans fptReducible_Clique_MulticoloredClique

/-- **`MulticoloredClique` is `NP`-hard**. -/
theorem MulticoloredClique_npHard : NPHard encMulticoloredCliqueInstance MulticoloredClique :=
  Clique_npHard.trans polyTimeReducible_Clique_MulticoloredClique

/-- **`MulticoloredClique` is `NP`-complete**. -/
theorem MulticoloredClique_npComplete :
    NPComplete encMulticoloredCliqueInstance MulticoloredClique :=
  ⟨MulticoloredClique_mem_NP, MulticoloredClique_npHard⟩

/-- **`MulticoloredClique ∈ XP`** for the parameter equal to the number of color classes. -/
theorem MulticoloredClique_mem_XP :
    MulticoloredClique ∈ XP encMulticoloredCliqueInstance (fun x ↦ x.parts.length) := by
  have hfpt : FPTReducible encMulticoloredCliqueInstance encCliqueInstance
      (fun x ↦ x.parts.length) (·.m) MulticoloredClique Clique := by
    refine FPTReducible.of_computableInPolyTime computableInPolyTime_multicoloredToClique
      (h := fun k ↦ k + 1) (fun x ↦ ?_) fun x ↦ (multicoloredToClique_mem_iff x).symm
    unfold multicoloredToClique
    split_ifs <;> simp
  exact hfpt.mem_XP Clique_mem_XP

-- Non-vacuity benchmark: a 3-partite graph on 4 vertices containing a multicolored triangle.
example : (⟨⟨[0, 1, 2, 3], [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]⟩,
    [[0, 1], [2], [3]]⟩ : MulticoloredCliqueInstance) ∈ MulticoloredClique := by
  refine ⟨(MulticoloredCliqueInstance.isKPartiteBool_eq_true_iff _).1 (by decide), ?_⟩
  rw [mem_Clique_iff_mk]
  refine ⟨{0, 2, 3}, ?_, ⟨?_, by decide⟩⟩
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> decide
  · intro u hu v hv huv
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact absurd rfl huv | simp [Graph.toSimpleGraph_adj]

end Complexity

end PaperLib
