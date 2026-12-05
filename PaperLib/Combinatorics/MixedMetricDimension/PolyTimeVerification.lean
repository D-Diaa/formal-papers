module

public import PaperLib.Combinatorics.MixedMetricDimension.PathCharacterization
public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Graph Distances and $\mathrm{NP}$ Membership of Mixed Metric Dimension

This module defines the decision instances and languages for the Mixed Metric Dimension Problem
(`MDIM`), establishes deterministic polynomial-time graph connectivity and shortest-path vertex and
vertex-edge distance algorithms via bounded Breadth-First Search, and proves $\mathrm{NP}$
membership for both `Computability.connectedMixedMetricDimLanguage` and
`Computability.mixedMetricDimLanguage`.

## Main declarations

* `Computability.MixedMetricDimInstance`, `Computability.encodeMixedMetricDim`,
  `Computability.encodeMixedMetricDim_injective`, `Computability.mixedMetricDimLanguage`,
  `Computability.connectedMixedMetricDimLanguage`, `Computability.yesWitnessMixedMetricDim`,
  `Computability.noWitnessMixedMetricDim`,
  `Computability.exists_mem_and_not_mem_mixedMetricDimLanguage`.
* `Computability.computableInPolyTime_numVertices_finGraph`, `Computability.finGraphBfs`,
  `Computability.isConnectedFinGraphBool`, `Computability.inP_connectedFinGraph`,
  `Computability.finGraphDist`, `Computability.finGraphDist_eq_dist`,
  `Computability.computableInPolyTime_finGraphDist`, `Computability.finGraphEdgeDist`,
  `Computability.finGraphEdgeDist_eq_edgeDist`,
  `Computability.computableInPolyTime_finGraphEdgeDist`.
* `Computability.connectedMixedMetricDimLanguage_inNP`,
  `Computability.mixedMetricDimLanguage_inNP`.
-/

public section

namespace Computability

/-! ### 1. Carrier, Encoding, Decision Languages, and Non-Vacuity Witnesses -/

section CarrierAndLanguages

/-- Canonical instance carrier for the Mixed Metric Dimension decision problem: a finite simple
graph `⟨N, G⟩ : SimpleGraph.FinGraph` paired with an integer threshold `r : ℕ`. -/
abbrev MixedMetricDimInstance : Type := SimpleGraph.FinGraph × ℕ

/-- Canonical bit-and-unary encoding of `(G, r) : MixedMetricDimInstance`, pairing the row-major
adjacency-matrix bit-string `SimpleGraph.encodeFinGraph G` with `unaryUnit r`. -/
noncomputable def encodeMixedMetricDim : MixedMetricDimInstance → List (Bool ⊕ Unit) :=
  encodeProdList SimpleGraph.encodeFinGraph unaryUnit

/-- Unfolding identity for `Computability.encodeMixedMetricDim`. -/
theorem encodeMixedMetricDim_def (I : MixedMetricDimInstance) :
    encodeMixedMetricDim I = encodeProdList SimpleGraph.encodeFinGraph unaryUnit I := by rfl

/-- Explicit list representation of `Computability.encodeMixedMetricDim (G, r)`. -/
@[simp, grind =]
theorem encodeMixedMetricDim_apply (G : SimpleGraph.FinGraph) (r : ℕ) :
    encodeMixedMetricDim (G, r) =
      (SimpleGraph.encodeFinGraph G).map Sum.inl ++ (unaryUnit r).map Sum.inr :=
  encodeProdList_apply SimpleGraph.encodeFinGraph unaryUnit G r

/-- Exact word length `(encodeMixedMetricDim I).length = N^2 + r`. -/
@[simp, grind =]
theorem length_encodeMixedMetricDim (I : MixedMetricDimInstance) :
    (encodeMixedMetricDim I).length = I.1.1 * I.1.1 + I.2 := by
  rw [ ← Prod.eta I, encodeMixedMetricDim_apply]
  simp

/-- `Computability.encodeMixedMetricDim` is injective on `MixedMetricDimInstance`. -/
theorem encodeMixedMetricDim_injective : Function.Injective encodeMixedMetricDim := by
  rintro ⟨G₁, r₁⟩ ⟨G₂, r₂⟩ h
  have hG : SimpleGraph.encodeFinGraph G₁ = SimpleGraph.encodeFinGraph G₂ := by
    have hflt := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodeMixedMetricDim_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hr : r₁ = r₂ := by
    have hflt := congrArg (fun l : List (Bool ⊕ Unit) ↦ (l.filterMap Sum.getRight?).length) h
    simpa [encodeMixedMetricDim_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  exact Prod.ext (SimpleGraph.encodeFinGraph_injective hG) hr

/-- The Mixed Metric Dimension Problem (`MDIM`) decision language: instances `(⟨N, G⟩, r)` where
`G` is a connected graph on `N ≥ 3` vertices, `2 ≤ r ≤ N`, and `G.mixedMetricDim ≤ r`. -/
def mixedMetricDimLanguage : Set MixedMetricDimInstance :=
  {I | 3 ≤ I.1.1 ∧ 2 ≤ I.2 ∧ I.2 ≤ I.1.1 ∧ I.1.2.Connected ∧ I.1.2.mixedMetricDim ≤ I.2}

/-- Membership characterization for `Computability.mixedMetricDimLanguage`. -/
@[simp, grind =]
theorem mem_mixedMetricDimLanguage_iff {I : MixedMetricDimInstance} :
    I ∈ mixedMetricDimLanguage ↔
      3 ≤ I.1.1 ∧ 2 ≤ I.2 ∧ I.2 ≤ I.1.1 ∧ I.1.2.Connected ∧ I.1.2.mixedMetricDim ≤ I.2 :=
  Iff.rfl

/-- Connected Mixed Metric Dimension threshold language without explicit range guards on `N` and
`r`. -/
def connectedMixedMetricDimLanguage : Set MixedMetricDimInstance :=
  {I | I.1.2.Connected ∧ I.1.2.mixedMetricDim ≤ I.2}

/-- Membership characterization for `Computability.connectedMixedMetricDimLanguage`. -/
@[simp, grind =]
theorem mem_connectedMixedMetricDimLanguage_iff {I : MixedMetricDimInstance} :
    I ∈ connectedMixedMetricDimLanguage ↔ I.1.2.Connected ∧ I.1.2.mixedMetricDim ≤ I.2 :=
  Iff.rfl

/-- Concrete yes-instance witness for `mixedMetricDimLanguage`: the 3-vertex path `P_3` with
threshold `r = 2`. -/
def yesWitnessMixedMetricDim : MixedMetricDimInstance := (⟨3, SimpleGraph.pathGraph 3⟩, 2)

/-- Concrete no-instance witness for `mixedMetricDimLanguage`: the complete graph `K_3` with
threshold `r = 2`. -/
def noWitnessMixedMetricDim : MixedMetricDimInstance := (⟨3, ⊤⟩, 2)

/-- `yesWitnessMixedMetricDim` belongs to `mixedMetricDimLanguage`. -/
theorem yesWitnessMixedMetricDim_mem : yesWitnessMixedMetricDim ∈ mixedMetricDimLanguage := by
  rw [mem_mixedMetricDimLanguage_iff]
  dsimp only [yesWitnessMixedMetricDim]
  have hconn : (SimpleGraph.pathGraph 3).Connected := by
    have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
    have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by simp [SimpleGraph.pathGraph_adj]
    have hr : ∀ u : Fin 3, (SimpleGraph.pathGraph 3).Reachable 0 u := by
      intro u
      fin_cases u
      · exact SimpleGraph.Reachable.refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
    exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩
  exact ⟨by omega, by omega, by omega, hconn,
    (SimpleGraph.mixedMetricDim_pathGraph (by omega : 2 ≤ 3)).le⟩

/-- `noWitnessMixedMetricDim` does not belong to `mixedMetricDimLanguage`. -/
theorem noWitnessMixedMetricDim_not_mem : noWitnessMixedMetricDim ∉ mixedMetricDimLanguage := by
  rw [mem_mixedMetricDimLanguage_iff]
  dsimp only [noWitnessMixedMetricDim]
  rintro ⟨-, -, -, -, hle⟩
  obtain ⟨S, hScard, hS⟩ := (⊤ : SimpleGraph (Fin 3)).exists_finset_card_eq_mixedMetricDim
  have hmem : ∀ u : Fin 3, u ∈ S := by
    intro u
    let v : Fin 3 := if u = 0 then 1 else 0
    have huv : u ≠ v := by dsimp [v]; fin_cases u <;> decide
    have htw : (⊤ : SimpleGraph (Fin 3)).AreTrueTwins u v := by
      rw [SimpleGraph.areTrueTwins_def]
      exact ⟨by simp [huv], fun w ↦ by dsimp [v]; fin_cases u <;> fin_cases w <;> decide⟩
    exact (htw.mem_of_isMixedMetricGenerator hS).1
  have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hmem
  have hcard3 : S.card = 3 := by simp [huniv]
  omega

/-- Non-vacuity: `mixedMetricDimLanguage` contains both positive and negative instances. -/
theorem exists_mem_and_not_mem_mixedMetricDimLanguage :
    ∃ I₁ I₂ : MixedMetricDimInstance,
      I₁ ∈ mixedMetricDimLanguage ∧ I₂ ∉ mixedMetricDimLanguage :=
  ⟨yesWitnessMixedMetricDim, noWitnessMixedMetricDim,
    yesWitnessMixedMetricDim_mem, noWitnessMixedMetricDim_not_mem⟩

/-- `[Nontrivial]` instance on `Computability.MixedMetricDimInstance`. -/
instance instNontrivialMixedMetricDimInstance : Nontrivial MixedMetricDimInstance :=
  ⟨yesWitnessMixedMetricDim, noWitnessMixedMetricDim, fun h ↦
    noWitnessMixedMetricDim_not_mem (h ▸ yesWitnessMixedMetricDim_mem)⟩

end CarrierAndLanguages

/-! ### 2. Polynomial-Time Connectivity, Shortest-Path Distance, and $\mathrm{NP}$ Membership -/

section PolyTimeDistancesAndNP

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

/-- Extracting `I.1 : SimpleGraph.FinGraph` from `I : MixedMetricDimInstance` is computable in
polynomial time. -/
theorem computableInPolyTime_graph_mixedMetricDim :
    ComputableInPolyTime encodeMixedMetricDim SimpleGraph.encodeFinGraph Prod.fst :=
  computableInPolyTime_fst SimpleGraph.encodeFinGraph unaryUnit

/-- Extracting the threshold `I.2 : ℕ` (in unary) from `I : MixedMetricDimInstance` is computable in
polynomial time. -/
theorem computableInPolyTime_target_mixedMetricDim :
    ComputableInPolyTime encodeMixedMetricDim unaryUnit Prod.snd :=
  computableInPolyTime_snd SimpleGraph.encodeFinGraph unaryUnit

/-- Extracting the vertex count `G.1 : ℕ` (in unary) from `G : SimpleGraph.FinGraph` is computable
in polynomial time. -/
theorem computableInPolyTime_numVertices_finGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun G ↦ G.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun G ↦ by
    dsimp only [Function.comp_apply]
    rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

/-- Extracting the vertex count `I.1.1 : ℕ` (in unary) from `I : MixedMetricDimInstance` is
computable in polynomial time. -/
theorem computableInPolyTime_numVertices_mixedMetricDim :
    ComputableInPolyTime encodeMixedMetricDim unaryUnit (fun I ↦ I.1.1) :=
  computableInPolyTime_graph_mixedMetricDim.comp computableInPolyTime_numVertices_finGraph

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      (let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j)) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private def finGraphBfsInit (p : SimpleGraph.FinGraph × ℕ) : List Bool :=
  (List.range p.1.1).map (fun v ↦ decide (v = p.2))

private noncomputable def finGraphBfsStep
    (q : ((SimpleGraph.FinGraph × ℕ) × ℕ) × List Bool) : List Bool :=
  let N := q.1.1.1.1
  let bits := SimpleGraph.encodeFinGraph q.1.1.1
  (List.range N).map (fun v ↦
    q.2.getD v false ||
      (List.range N).any (fun z ↦ q.2.getD z false && bits.getD (z * N + v) false))

/-- `k`-step Breadth-First Search boolean reachability vector from vertex index `src` in
`G : SimpleGraph.FinGraph`. -/
noncomputable def finGraphBfs (G : SimpleGraph.FinGraph) (src k : ℕ) : List Bool :=
  iterUnary finGraphBfsStep finGraphBfsInit (G, src) k

private lemma length_finGraphBfs (G : SimpleGraph.FinGraph) (src k : ℕ) :
    (finGraphBfs G src k).length = G.1 := by
  cases k with
  | zero => simp [finGraphBfs, finGraphBfsInit]
  | succ k => simp [finGraphBfs, finGraphBfsStep]

private lemma exists_init_of_length_succ {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) {k : ℕ}, p.length = k + 1 →
      ∃ (z : V) (q : G.Walk u z), G.Adj z v ∧ q.length = k
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons hxy r, 0, h => by
    simp only [SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at h
    have hyeq := SimpleGraph.Walk.eq_of_length_eq_zero h
    subst hyeq
    exact ⟨_, .nil, hxy, rfl⟩
  | _, _, .cons hxy r, k + 1, h => by
    simp only [SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at h
    obtain ⟨z, q, hzv, hq⟩ := exists_init_of_length_succ r h
    exact ⟨z, .cons hxy q, hzv, by simp [hq]⟩

/-- Exact characterization of `Computability.finGraphBfs`: entry `v` after `k` steps is `true` if
and only if `G` contains a walk of length at most `k` from `u` to `v`. -/
theorem finGraphBfs_getD_iff (G : SimpleGraph.FinGraph) (u v : Fin G.1) (k : ℕ) :
    (finGraphBfs G u.1 k).getD v.1 false = true ↔ ∃ w : G.2.Walk u v, w.length ≤ k := by
  induction k generalizing v with
  | zero =>
    simp only [finGraphBfs, iterUnary_zero, finGraphBfsInit, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range v.2, Option.map_some, Option.getD_some,
      decide_eq_true_eq, Nat.le_zero]
    refine ⟨fun hvu ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · have heq : u = v := Fin.ext hvu.symm
      subst heq
      exact ⟨.nil, rfl⟩
    · exact congrArg Fin.val (SimpleGraph.Walk.eq_of_length_eq_zero hw).symm
  | succ k ih =>
    simp only [finGraphBfs, iterUnary_succ, finGraphBfsStep, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range v.2, Option.map_some, Option.getD_some,
      Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    simp only [← List.getD_eq_getElem?_getD]
    change (finGraphBfs G u.1 k).getD v.1 false = true ∨
      (∃ z < G.1, (finGraphBfs G u.1 k).getD z false = true ∧
        (SimpleGraph.encodeFinGraph G).getD (z * G.1 + v.1) false = true) ↔ _
    refine ⟨?_, ?_⟩
    · rintro (hprev | ⟨z, hz, hreach_z, hadj_bit⟩)
      · obtain ⟨w, hw⟩ := (ih v).mp hprev
        exact ⟨w, Nat.le_succ_of_le hw⟩
      · obtain ⟨w, hw⟩ := (ih ⟨z, hz⟩).mp hreach_z
        rw [encodeFinGraph_getD_entry G ⟨z, hz⟩ v] at hadj_bit
        let _ := Classical.decRel G.2.Adj
        have hadj : G.2.Adj ⟨z, hz⟩ v := of_decide_eq_true hadj_bit
        exact ⟨w.concat hadj, by simp [hw]⟩
    · rintro ⟨w, hw⟩
      rcases Nat.of_le_succ hw with hle | heq
      · exact Or.inl ((ih v).mpr ⟨w, hle⟩)
      · obtain ⟨z, q, hzv, hq⟩ := exists_init_of_length_succ w heq
        refine Or.inr ⟨z.1, z.2, (ih z).mpr ⟨q, hq.le⟩, ?_⟩
        rw [encodeFinGraph_getD_entry G z v]
        let _ := Classical.decRel G.2.Adj
        exact decide_eq_true hzv

/-- `Computability.finGraphBfs` is computable in polynomial time. -/
theorem computableInPolyTime_finGraphBfs :
    ComputableInPolyTime
      (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit)
      (id : List Bool → List Bool)
      (fun q ↦ finGraphBfs q.1.1 q.1.2 q.2) := by
  let enc0 := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  let enc1 := encodeProdList enc0 unaryUnit
  let encS := encodeProdList (encodeProdList enc1 unaryUnit) (id : List Bool → List Bool)
  let encSV := encodeProdList encS unaryUnit
  let encSVZ := encodeProdList encSV unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hn0 : ComputableInPolyTime enc0 unaryUnit (fun p : SimpleGraph.FinGraph × ℕ ↦ p.1.1) :=
    pfst.comp computableInPolyTime_numVertices_finGraph
  have hinit : ComputableInPolyTime enc0 (id : List Bool → List Bool) finGraphBfsInit :=
    hn0.build_bool_list (peq psnd (pfst.comp psnd))
  have hinit1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ finGraphBfsInit q.1) := pfst.comp hinit
  let step1 : ((((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ) × List Bool) → List Bool :=
    fun r ↦ finGraphBfsStep ((r.1.1.1, r.1.2), r.2)
  have hnS : ComputableInPolyTime encS unaryUnit (fun r ↦ r.1.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp hn0
  have hnSV : ComputableInPolyTime encSV unaryUnit (fun r ↦ r.1.1.1.1.1.1) := pfst.comp hnS
  have hcurSV : ComputableInPolyTime encSV (id : List Bool → List Bool) (fun r ↦ r.1.2) :=
    pfst.comp psnd
  have hvSV : ComputableInPolyTime encSV unaryUnit (fun r ↦ r.2) := psnd
  have hcurZ : ComputableInPolyTime encSVZ (id : List Bool → List Bool) (fun r ↦ r.1.1.2) :=
    pfst.comp hcurSV
  have hbitsZ : ComputableInPolyTime encSVZ (id : List Bool → List Bool)
      (fun r ↦ SimpleGraph.encodeFinGraph r.1.1.1.1.1.1) :=
    (((((pfst.comp pfst).comp pfst).comp pfst).comp pfst).comp pfst).comp hbits0
  have hnZ : ComputableInPolyTime encSVZ unaryUnit (fun r ↦ r.1.1.1.1.1.1.1) := pfst.comp hnSV
  have hvZ : ComputableInPolyTime encSVZ unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
  have hzZ : ComputableInPolyTime encSVZ unaryUnit (fun r ↦ r.2) := psnd
  have hstepBody :=
    (pgetD hcurSV hvSV).or
      (hnSV.exists_lt ((pgetD hcurZ hzZ).and (pgetD hbitsZ (padd (pmul hzZ hnZ) hvZ))))
  have hstep1 : ComputableInPolyTime encS (id : List Bool → List Bool) step1 :=
    hnS.build_bool_list hstepBody
  have hinv : ∀ (q : (SimpleGraph.FinGraph × ℕ) × ℕ) (j : ℕ),
      iterUnary step1 (fun q ↦ finGraphBfsInit q.1) q j = finGraphBfs q.1.1 q.1.2 j := by
    intro q j
    induction j with
    | zero => simp [finGraphBfs, iterUnary_zero]
    | succ j ih => simp [finGraphBfs, iterUnary_succ, ih, step1]
  refine (psnd.iterate_unary hinit1 hstep1 Polynomial.X ?_).of_eq fun q ↦ hinv q q.2
  intro q j _
  rw [hinv q j, length_finGraphBfs]
  simp only [Polynomial.eval_X, enc0]
  rw [← Prod.eta q, ← Prod.eta q.1, encodeProdList_apply, encodeProdList_apply]
  simp only [List.length_append, List.length_map, SimpleGraph.length_encodeFinGraph,
    length_unaryUnit]
  have hsq : q.1.1.1 ≤ q.1.1.1 * q.1.1.1 := Nat.le_mul_self q.1.1.1
  omega

/-- Deterministic boolean connectivity test on `SimpleGraph.FinGraph`. -/
noncomputable def isConnectedFinGraphBool (G : SimpleGraph.FinGraph) : Bool :=
  decide (1 ≤ G.1) && (List.range G.1).all (fun v ↦ (finGraphBfs G 0 G.1).getD v false)

private lemma exists_walk_length_lt_of_reachable {N : ℕ} {G : SimpleGraph (Fin N)} {u v : Fin N}
    (h : G.Reachable u v) : ∃ p : G.Walk u v, p.length < N := by
  obtain ⟨w⟩ := h
  let p : G.Walk u v := w.toPath
  have hnd : p.support.Nodup := w.toPath.2.support_nodup
  have hcard := hnd.length_le_card
  rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hcard
  exact ⟨p, by omega⟩

/-- `Computability.isConnectedFinGraphBool G = true` if and only if `G.2.Connected`. -/
theorem isConnectedFinGraphBool_eq_true_iff (G : SimpleGraph.FinGraph) :
    isConnectedFinGraphBool G = true ↔ G.2.Connected := by
  simp only [isConnectedFinGraphBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  refine ⟨fun ⟨hpos, hall⟩ ↦ ?_, fun hconn ↦ ?_⟩
  · let root : Fin G.1 := ⟨0, hpos⟩
    let _ : Nonempty (Fin G.1) := ⟨root⟩
    have hr : ∀ v : Fin G.1, G.2.Reachable root v := fun v ↦ by
      obtain ⟨w, _⟩ := (finGraphBfs_getD_iff G root v G.1).mp (hall v.1 v.2)
      exact w.reachable
    exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩
  · obtain ⟨u₀⟩ := hconn.nonempty
    have hpos : 1 ≤ G.1 := by have := u₀.2; omega
    refine ⟨hpos, fun v hv ↦ (finGraphBfs_getD_iff G ⟨0, hpos⟩ ⟨v, hv⟩ G.1).mpr ?_⟩
    obtain ⟨p, hp⟩ := exists_walk_length_lt_of_reachable (hconn ⟨0, hpos⟩ ⟨v, hv⟩)
    exact ⟨p, hp.le⟩

/-- `Computability.isConnectedFinGraphBool` is computable in polynomial time. -/
theorem computableInPolyTime_isConnectedFinGraphBool :
    ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool isConnectedFinGraphBool := by
  have hn := computableInPolyTime_numVertices_finGraph
  have h1 := ple (pconst 1) hn
  have hbfs0 : ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ finGraphBfs p.1 0 p.1.1) :=
    (((pfst.prodMk (pconst 0)).prodMk (pfst.comp hn)).comp computableInPolyTime_finGraphBfs).of_eq
      fun _ ↦ rfl
  exact h1.and (hn.forall_lt (pgetD hbfs0 psnd))

/-- Graph connectivity `{G : SimpleGraph.FinGraph | G.2.Connected}` belongs to
`InP SimpleGraph.encodeFinGraph`. -/
theorem inP_connectedFinGraph :
    InP SimpleGraph.encodeFinGraph {G : SimpleGraph.FinGraph | G.2.Connected} :=
  inP_iff.mpr ⟨isConnectedFinGraphBool,
    fun G ↦ (isConnectedFinGraphBool_eq_true_iff G).symm,
    computableInPolyTime_isConnectedFinGraphBool⟩

/-- Deterministic shortest-path distance computation on `G : SimpleGraph.FinGraph`: counts the steps
`k < G.1` at which `v` is not yet reached from `u`. -/
noncomputable def finGraphDist (G : SimpleGraph.FinGraph) (u v : ℕ) : ℕ :=
  ((List.range G.1).filter (fun k ↦ !(finGraphBfs G u k).getD v false)).length

private lemma count_range_lt_of_le : ∀ (n d : ℕ), d ≤ n →
    ((List.range n).filter (fun k ↦ decide (k < d))).length = d
  | 0, d, hd => by simp [Nat.eq_zero_of_le_zero hd]
  | n + 1, d, hd => by
    rw [List.range_succ, List.filter_append]
    rcases Nat.of_le_succ hd with hle | rfl
    · have hfalse : decide (n < d) = false := decide_eq_false (by omega)
      simp [hfalse, count_range_lt_of_le n d hle]
    · have hall : (List.range n).filter (fun k ↦ decide (k < n + 1)) = List.range n :=
        List.filter_eq_self.mpr fun k hk ↦
          decide_eq_true (Nat.lt_succ_of_lt (List.mem_range.mp hk))
      rw [hall]
      simp

/-- On any connected `G : SimpleGraph.FinGraph`, `Computability.finGraphDist G u.1 v.1` equals the
exact graph distance `G.2.dist u v`. -/
theorem finGraphDist_eq_dist {G : SimpleGraph.FinGraph} (hconn : G.2.Connected)
    (u v : Fin G.1) : finGraphDist G u.1 v.1 = G.2.dist u v := by
  dsimp only [finGraphDist]
  obtain ⟨p, hp⟩ := exists_walk_length_lt_of_reachable (hconn u v)
  have hd_lt : G.2.dist u v < G.1 := (G.2.dist_le p).trans_lt hp
  have hflt : (List.range G.1).filter (fun k ↦ !(finGraphBfs G u.1 k).getD v.1 false) =
      (List.range G.1).filter (fun k ↦ decide (k < G.2.dist u v)) := by
    refine List.filter_congr fun k _ ↦ ?_
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, finGraphBfs_getD_iff,
      decide_eq_true_eq]
    refine ⟨fun hnot ↦ ?_, fun hlt ⟨w, hw⟩ ↦ ?_⟩
    · by_contra hge
      obtain ⟨w, hw⟩ := (hconn u v).exists_walk_length_eq_dist
      exact hnot ⟨w, hw.trans_le (Nat.le_of_not_lt hge)⟩
    · have hdw := G.2.dist_le w
      omega
  rw [hflt]
  exact count_range_lt_of_le G.1 (G.2.dist u v) hd_lt.le

/-- `Computability.finGraphDist` is computable in polynomial time. -/
theorem computableInPolyTime_finGraphDist :
    ComputableInPolyTime
      (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit)
      unaryUnit (fun q ↦ finGraphDist q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit
  let encK := encodeProdList enc unaryUnit
  have hn : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1.1) :=
    (pfst.comp pfst).comp computableInPolyTime_numVertices_finGraph
  have hbfsK : ComputableInPolyTime encK (id : List Bool → List Bool)
      (fun r ↦ finGraphBfs r.1.1.1 r.1.1.2 r.2) :=
    (((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_finGraphBfs).of_eq fun _ ↦ rfl
  have hvK : ComputableInPolyTime encK unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
  exact hn.count_lt (pgetD hbfsK hvK).not

/-- Deterministic vertex-to-edge distance `min (finGraphDist G x a) (finGraphDist G x b)` on
`G : SimpleGraph.FinGraph`. -/
noncomputable def finGraphEdgeDist (G : SimpleGraph.FinGraph) (x a b : ℕ) : ℕ :=
  if decide (finGraphDist G x a ≤ finGraphDist G x b) then finGraphDist G x a
  else finGraphDist G x b

/-- On any connected `G : SimpleGraph.FinGraph`, `Computability.finGraphEdgeDist G x.1 a.1 b.1`
equals `G.2.edgeDist x s(a, b)`. -/
theorem finGraphEdgeDist_eq_edgeDist {G : SimpleGraph.FinGraph} (hconn : G.2.Connected)
    (x a b : Fin G.1) : finGraphEdgeDist G x.1 a.1 b.1 = G.2.edgeDist x s(a, b) := by
  simp [finGraphEdgeDist, finGraphDist_eq_dist hconn, SimpleGraph.edgeDist_mk, min_def]

/-- `Computability.finGraphEdgeDist` is computable in polynomial time. -/
theorem computableInPolyTime_finGraphEdgeDist :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit) unaryUnit)
      unaryUnit (fun q ↦ finGraphEdgeDist q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  have hd1 := (pfst (eb := unaryUnit)).comp computableInPolyTime_finGraphDist
  have hd2 := ((((pfst (eb := unaryUnit)).comp (pfst (eb := unaryUnit))).prodMk psnd).comp
    computableInPolyTime_finGraphDist).of_eq fun _ ↦ rfl
  exact ComputableInPolyTime.ite (ple hd1 hd2) hd1 hd2

private lemma count_range_finset_filter (n : ℕ) (p : Fin n → Bool) :
    ((List.range n).filter (fun u ↦ if h : u < n then p ⟨u, h⟩ else false)).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
  have hlen : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
    have hnodup : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext x; simp
  rw [← hlen]
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map]
  congr 1
  exact List.filter_congr fun u _ ↦ by simp [u.2]

private noncomputable def verifyConnectedMDIM (p : MixedMetricDimInstance × List Bool) : Bool :=
  let G := p.1.1
  let N := G.1
  let r := p.1.2
  let w := p.2
  let bits := SimpleGraph.encodeFinGraph G
  isConnectedFinGraphBool G &&
    decide (N ≤ w.length) &&
    decide (((List.range N).filter (fun x ↦ w.getD x false)).length ≤ r) &&
    (List.range N).all (fun u ↦
      (List.range N).all (fun v ↦
        decide (u = v) ||
          (List.range N).any (fun x ↦
            w.getD x false && !decide (finGraphDist G x u = finGraphDist G x v)))) &&
    (List.range N).all (fun u ↦
      (List.range N).all (fun a ↦
        (List.range N).all (fun b ↦
          !bits.getD (a * N + b) false ||
            (List.range N).any (fun x ↦
              w.getD x false && !decide (finGraphDist G x u = finGraphEdgeDist G x a b))))) &&
    (List.range N).all (fun a ↦
      (List.range N).all (fun b ↦
        (List.range N).all (fun c ↦
          (List.range N).all (fun d ↦
            !bits.getD (a * N + b) false ||
              !bits.getD (c * N + d) false ||
              (decide (a = c) && decide (b = d)) ||
              (decide (a = d) && decide (b = c)) ||
              (List.range N).any (fun x ↦
                w.getD x false &&
                  !decide (finGraphEdgeDist G x a b = finGraphEdgeDist G x c d))))))

private lemma poly_verifyConnectedMDIM :
    ComputableInPolyTime
      (encodeProdList encodeMixedMetricDim (id : List Bool → List Bool))
      encodeBool verifyConnectedMDIM := by
  let e0 := encodeProdList encodeMixedMetricDim (id : List Bool → List Bool)
  let e1 := encodeProdList e0 unaryUnit
  let e2 := encodeProdList e1 unaryUnit
  let e3 := encodeProdList e2 unaryUnit
  let e4 := encodeProdList e3 unaryUnit
  let e5 := encodeProdList e4 unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hG0 : ComputableInPolyTime e0 SimpleGraph.encodeFinGraph (fun p ↦ p.1.1) :=
    pfst.comp computableInPolyTime_graph_mixedMetricDim
  have hn0 : ComputableInPolyTime e0 unaryUnit (fun p ↦ p.1.1.1) :=
    pfst.comp computableInPolyTime_numVertices_mixedMetricDim
  have hr0 : ComputableInPolyTime e0 unaryUnit (fun p ↦ p.1.2) :=
    pfst.comp computableInPolyTime_target_mixedMetricDim
  have hw0 : ComputableInPolyTime e0 (id : List Bool → List Bool) (fun p ↦ p.2) := psnd
  have hconn := hG0.comp computableInPolyTime_isConnectedFinGraphBool
  have hlen := ple hn0 (hw0.comp (computableInPolyTime_length (id : List Bool → List Bool)))
  have hcard := ple (hn0.count_lt (pgetD (pfst.comp hw0) psnd)) hr0
  -- VV block (depth 3: u, v, x)
  have hG3 : ComputableInPolyTime e3 SimpleGraph.encodeFinGraph (fun q ↦ q.1.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp hG0
  have hw3 : ComputableInPolyTime e3 (id : List Bool → List Bool) (fun q ↦ q.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp hw0
  have hu3 : ComputableInPolyTime e3 unaryUnit (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hv3 : ComputableInPolyTime e3 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hx3 : ComputableInPolyTime e3 unaryUnit (fun q ↦ q.2) := psnd
  have hd_xu3 := ((hG3.prodMk hx3).prodMk hu3).comp computableInPolyTime_finGraphDist
  have hd_xv3 := ((hG3.prodMk hx3).prodMk hv3).comp computableInPolyTime_finGraphDist
  have hvv := hn0.forall_lt ((pfst.comp hn0).forall_lt
    ((peq (pfst.comp psnd) psnd).or
      (((pfst.comp pfst).comp hn0).exists_lt ((pgetD hw3 hx3).and (peq hd_xu3 hd_xv3).not))))
  -- VE block (depth 4: u, a, b, x)
  have hG4 : ComputableInPolyTime e4 SimpleGraph.encodeFinGraph (fun q ↦ q.1.1.1.1.1.1) :=
    pfst.comp hG3
  have hw4 : ComputableInPolyTime e4 (id : List Bool → List Bool) (fun q ↦ q.1.1.1.1.2) :=
    pfst.comp hw3
  have hu4 : ComputableInPolyTime e4 unaryUnit (fun q ↦ q.1.1.1.2) := pfst.comp hu3
  have ha4 : ComputableInPolyTime e4 unaryUnit (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hb4 : ComputableInPolyTime e4 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hx4 : ComputableInPolyTime e4 unaryUnit (fun q ↦ q.2) := psnd
  have hd_xu4 := ((hG4.prodMk hx4).prodMk hu4).comp computableInPolyTime_finGraphDist
  have hed_xab4 := (((hG4.prodMk hx4).prodMk ha4).prodMk hb4).comp
    computableInPolyTime_finGraphEdgeDist
  have hbits3 := hG3.comp hbits0
  have hn3 : ComputableInPolyTime e3 unaryUnit (fun q ↦ q.1.1.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp hn0
  have hadj_ab3 := pgetD hbits3 (padd (pmul hv3 hn3) hx3)
  have hve := hn0.forall_lt ((pfst.comp hn0).forall_lt (((pfst.comp pfst).comp hn0).forall_lt
    (hadj_ab3.not.or (hn3.exists_lt ((pgetD hw4 hx4).and (peq hd_xu4 hed_xab4).not)))))
  -- EE block (depth 5: a, b, c, d, x)
  have hG5 : ComputableInPolyTime e5 SimpleGraph.encodeFinGraph (fun q ↦ q.1.1.1.1.1.1.1) :=
    pfst.comp hG4
  have hw5 : ComputableInPolyTime e5 (id : List Bool → List Bool) (fun q ↦ q.1.1.1.1.1.2) :=
    pfst.comp hw4
  have ha5 : ComputableInPolyTime e5 unaryUnit (fun q ↦ q.1.1.1.1.2) := pfst.comp hu4
  have hb5 : ComputableInPolyTime e5 unaryUnit (fun q ↦ q.1.1.1.2) := pfst.comp ha4
  have hc5 : ComputableInPolyTime e5 unaryUnit (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hd5 : ComputableInPolyTime e5 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hx5 : ComputableInPolyTime e5 unaryUnit (fun q ↦ q.2) := psnd
  have hed_xab5 := (((hG5.prodMk hx5).prodMk ha5).prodMk hb5).comp
    computableInPolyTime_finGraphEdgeDist
  have hed_xcd5 := (((hG5.prodMk hx5).prodMk hc5).prodMk hd5).comp
    computableInPolyTime_finGraphEdgeDist
  have hbits4 := hG4.comp hbits0
  have hn4 : ComputableInPolyTime e4 unaryUnit (fun q ↦ q.1.1.1.1.1.1.1) := pfst.comp hn3
  have hadj_ab4 := pgetD hbits4 (padd (pmul hu4 hn4) ha4)
  have hadj_cd4 := pgetD hbits4 (padd (pmul hb4 hn4) hx4)
  have heq1 := (peq hu4 hb4).and (peq ha4 hx4)
  have heq2 := (peq hu4 hx4).and (peq ha4 hb4)
  have hee := hn0.forall_lt ((pfst.comp hn0).forall_lt (((pfst.comp pfst).comp hn0).forall_lt
    (hn3.forall_lt
      (((((hadj_ab4.not.or hadj_cd4.not).or heq1).or heq2)).or
        (hn4.exists_lt ((pgetD hw5 hx5).and (peq hed_xab5 hed_xcd5).not))))))
  exact (((((hconn.and hlen).and hcard).and hvv).and hve).and hee).of_eq fun p ↦ rfl

private lemma exists_verifyConnectedMDIM_of_mem {I : MixedMetricDimInstance}
    (hI : I ∈ connectedMixedMetricDimLanguage) :
    ∃ w : List Bool, w.length ≤ (encodeMixedMetricDim I).length ∧
      verifyConnectedMDIM (I, w) = true := by
  rcases I with ⟨⟨N, G⟩, r⟩
  rcases (mem_connectedMixedMetricDimLanguage_iff.mp hI) with ⟨hconn, hdim⟩
  obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_mixedMetricDim
  have hS_dist := (hconn.isMixedMetricGenerator_iff_dist (S : Set (Fin N))).mp hS
  let w : List Bool := (List.finRange N).map fun u ↦ decide (u ∈ S)
  have hw_len : w.length = N := by simp [w]
  have hle_enc : w.length ≤ (encodeMixedMetricDim (⟨N, G⟩, r)).length := by
    rw [hw_len, length_encodeMixedMetricDim]
    dsimp only
    have hsq : N ≤ N * N := Nat.le_mul_self N
    omega
  have hw_get : ∀ (x : ℕ) (hx : x < N), w.getD x false = decide (⟨x, hx⟩ ∈ S) := fun x hx ↦ by
    simp [w, List.getD_eq_getElem?_getD, hx]
  have hcnt : ((List.range N).filter (fun x ↦ w.getD x false)).length = S.card := by
    have hflt : (List.range N).filter (fun x ↦ w.getD x false) =
        (List.range N).filter (fun x ↦ if h : x < N then decide (⟨x, h⟩ ∈ S) else false) :=
      List.filter_congr fun x hx ↦ by
        have hlt := List.mem_range.mp hx
        rw [hw_get x hlt]
        simp only [hlt, ↓reduceDIte]
    rw [hflt, count_range_finset_filter N (fun u ↦ decide (u ∈ S))]
    congr 1; ext u; simp
  refine ⟨w, hle_enc, ?_⟩
  simp only [verifyConnectedMDIM, Bool.and_eq_true, isConnectedFinGraphBool_eq_true_iff,
    decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, List.any_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
  refine ⟨⟨⟨⟨⟨hconn, hw_len.ge⟩, by rw [hcnt, hScard]; exact hdim⟩, ?_⟩, ?_⟩, ?_⟩
  · intro u hu v hv
    by_cases huv : u = v
    · exact Or.inl huv
    · right
      have hne : (Sum.inl (⟨u, hu⟩ : Fin N) : Fin N ⊕ G.edgeSet) ≠ .inl ⟨v, hv⟩ :=
        fun h ↦ huv (congrArg Fin.val (Sum.inl.inj h))
      obtain ⟨x, hxS, hd⟩ := hS_dist hne
      refine ⟨x.1, x.2, by rw [hw_get x.1 x.2]; exact decide_eq_true hxS, ?_⟩
      rw [SimpleGraph.elemDist_inl, SimpleGraph.elemDist_inl] at hd
      rwa [finGraphDist_eq_dist (G := ⟨N, G⟩) hconn x ⟨u, hu⟩,
        finGraphDist_eq_dist (G := ⟨N, G⟩) hconn x ⟨v, hv⟩]
  · intro u hu a ha b hb
    by_cases hadj_bit : (SimpleGraph.encodeFinGraph ⟨N, G⟩).getD (a * N + b) false = true
    · right
      have hbit := encodeFinGraph_getD_entry ⟨N, G⟩ ⟨a, ha⟩ ⟨b, hb⟩
      change (SimpleGraph.encodeFinGraph ⟨N, G⟩).getD (a * N + b) false = _ at hbit
      rw [hbit] at hadj_bit
      let _ := Classical.decRel G.Adj
      have hadj : G.Adj ⟨a, ha⟩ ⟨b, hb⟩ := of_decide_eq_true hadj_bit
      let e : G.edgeSet := ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hadj⟩
      obtain ⟨x, hxS, hd⟩ := hS_dist (Sum.inl_ne_inr (a := ⟨u, hu⟩) (b := e))
      refine ⟨x.1, x.2, by rw [hw_get x.1 x.2]; exact decide_eq_true hxS, ?_⟩
      rw [SimpleGraph.elemDist_inl, SimpleGraph.elemDist_inr] at hd
      rwa [finGraphDist_eq_dist (G := ⟨N, G⟩) hconn x ⟨u, hu⟩,
        finGraphEdgeDist_eq_edgeDist (G := ⟨N, G⟩) hconn x ⟨a, ha⟩ ⟨b, hb⟩]
    · exact Or.inl hadj_bit
  · intro a ha b hb c hc d hd_lt
    by_cases hab_bit : (SimpleGraph.encodeFinGraph ⟨N, G⟩).getD (a * N + b) false = true
    · by_cases hcd_bit : (SimpleGraph.encodeFinGraph ⟨N, G⟩).getD (c * N + d) false = true
      · by_cases hsame : (a = c ∧ b = d) ∨ (a = d ∧ b = c)
        · rcases hsame with h1 | h2
          · exact Or.inl (Or.inl (Or.inr h1))
          · exact Or.inl (Or.inr h2)
        · right
          have hbit1 := encodeFinGraph_getD_entry ⟨N, G⟩ ⟨a, ha⟩ ⟨b, hb⟩
          have hbit2 := encodeFinGraph_getD_entry ⟨N, G⟩ ⟨c, hc⟩ ⟨d, hd_lt⟩
          change (SimpleGraph.encodeFinGraph ⟨N, G⟩).getD (a * N + b) false = _ at hbit1
          change (SimpleGraph.encodeFinGraph ⟨N, G⟩).getD (c * N + d) false = _ at hbit2
          rw [hbit1] at hab_bit; rw [hbit2] at hcd_bit
          let _ := Classical.decRel G.Adj
          let e₁ : G.edgeSet := ⟨s(⟨a, ha⟩, ⟨b, hb⟩), of_decide_eq_true hab_bit⟩
          let e₂ : G.edgeSet := ⟨s(⟨c, hc⟩, ⟨d, hd_lt⟩), of_decide_eq_true hcd_bit⟩
          have he_ne : (Sum.inr e₁ : Fin N ⊕ G.edgeSet) ≠ .inr e₂ := by
            intro h
            have hs := congrArg Subtype.val (Sum.inr.inj h)
            simp only [e₁, e₂, Sym2.eq_iff, Fin.ext_iff] at hs
            exact hsame hs
          obtain ⟨x, hxS, hd⟩ := hS_dist he_ne
          refine ⟨x.1, x.2, by rw [hw_get x.1 x.2]; exact decide_eq_true hxS, ?_⟩
          rw [SimpleGraph.elemDist_inr, SimpleGraph.elemDist_inr] at hd
          rwa [finGraphEdgeDist_eq_edgeDist (G := ⟨N, G⟩) hconn x ⟨a, ha⟩ ⟨b, hb⟩,
            finGraphEdgeDist_eq_edgeDist (G := ⟨N, G⟩) hconn x ⟨c, hc⟩ ⟨d, hd_lt⟩]
      · exact Or.inl (Or.inl (Or.inl (Or.inr hcd_bit)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl hab_bit)))

private lemma mem_of_verifyConnectedMDIM {I : MixedMetricDimInstance} {w : List Bool}
    (hv : verifyConnectedMDIM (I, w) = true) :
    I ∈ connectedMixedMetricDimLanguage := by
  rcases I with ⟨⟨N, G⟩, r⟩
  rw [mem_connectedMixedMetricDimLanguage_iff]
  simp only [verifyConnectedMDIM, Bool.and_eq_true, isConnectedFinGraphBool_eq_true_iff,
    decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, List.any_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨hconn, _⟩, hcard⟩, hvv⟩, hve⟩, hee⟩
  refine ⟨hconn, ?_⟩
  let S : Finset (Fin N) :=
    (Finset.univ : Finset (Fin N)).filter fun x ↦ w.getD x.1 false = true
  have hScard : S.card ≤ r := by
    have hcnt : ((List.range N).filter (fun x ↦ w.getD x false)).length = S.card := by
      have hflt : (List.range N).filter (fun x ↦ w.getD x false) =
          (List.range N).filter
            (fun x ↦ if h : x < N then w.getD (⟨x, h⟩ : Fin N).1 false else false) :=
        List.filter_congr fun x hx ↦ by simp [List.mem_range.mp hx]
      rw [hflt, count_range_finset_filter N (fun x ↦ w.getD x.1 false)]
    exact hcnt ▸ hcard
  have hSgen : G.IsMixedMetricGenerator (S : Set (Fin N)) := by
    rw [hconn.isMixedMetricGenerator_iff_dist]
    intro z₁ z₂ hne
    rcases z₁ with u | ⟨s₁, hs₁⟩ <;> rcases z₂ with v | ⟨s₂, hs₂⟩
    · have huv : u.1 ≠ v.1 := fun h ↦ hne (congrArg Sum.inl (Fin.ext h))
      rcases hvv u.1 u.2 v.1 v.2 with heq | ⟨x, hx, hwx, hd⟩
      · exact (huv heq).elim
      · refine ⟨⟨x, hx⟩,
              Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx⟩), ?_⟩
        rw [SimpleGraph.elemDist_inl, SimpleGraph.elemDist_inl,
          ← finGraphDist_eq_dist (G := ⟨N, G⟩) hconn ⟨x, hx⟩ u,
          ← finGraphDist_eq_dist (G := ⟨N, G⟩) hconn ⟨x, hx⟩ v]
        exact hd
    · have key : ∀ (p : Sym2 (Fin N)), p ∈ G.edgeSet →
          ∃ x ∈ (S : Set (Fin N)), G.dist x u ≠ G.edgeDist x p :=
        Sym2.ind fun a b hab ↦ by
          have hbit := encodeFinGraph_getD_entry ⟨N, G⟩ a b
          change (SimpleGraph.encodeFinGraph ⟨N, G⟩).getD (a.1 * N + b.1) false = _ at hbit
          let _ := Classical.decRel G.Adj
          have hadj_t : (SimpleGraph.encodeFinGraph ⟨N, G⟩).getD (a.1 * N + b.1) false = true := by
            rw [hbit]; exact decide_eq_true hab
          rcases hve u.1 u.2 a.1 a.2 b.1 b.2 with hna | ⟨x, hx, hwx, hd⟩
          · exact (hna hadj_t).elim
          · refine ⟨⟨x, hx⟩,
              Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx⟩), ?_⟩
            rw [← finGraphDist_eq_dist (G := ⟨N, G⟩) hconn ⟨x, hx⟩ u,
              ← finGraphEdgeDist_eq_edgeDist (G := ⟨N, G⟩) hconn ⟨x, hx⟩ a b]
            exact hd
      obtain ⟨x, hxS, hd⟩ := key s₂ hs₂
      exact ⟨x, hxS, by simpa [SimpleGraph.elemDist_inl, SimpleGraph.elemDist_inr] using hd⟩
    · have key : ∀ (p : Sym2 (Fin N)), p ∈ G.edgeSet →
          ∃ x ∈ (S : Set (Fin N)), G.edgeDist x p ≠ G.dist x v :=
        Sym2.ind fun a b hab ↦ by
          have hbit := encodeFinGraph_getD_entry ⟨N, G⟩ a b
          change (SimpleGraph.encodeFinGraph ⟨N, G⟩).getD (a.1 * N + b.1) false = _ at hbit
          let _ := Classical.decRel G.Adj
          have hadj_t : (SimpleGraph.encodeFinGraph ⟨N, G⟩).getD (a.1 * N + b.1) false = true := by
            rw [hbit]; exact decide_eq_true hab
          rcases hve v.1 v.2 a.1 a.2 b.1 b.2 with hna | ⟨x, hx, hwx, hd⟩
          · exact (hna hadj_t).elim
          · refine ⟨⟨x, hx⟩,
              Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx⟩), ?_⟩
            rw [← finGraphDist_eq_dist (G := ⟨N, G⟩) hconn ⟨x, hx⟩ v,
              ← finGraphEdgeDist_eq_edgeDist (G := ⟨N, G⟩) hconn ⟨x, hx⟩ a b]
            exact Ne.symm hd
      obtain ⟨x, hxS, hd⟩ := key s₁ hs₁
      exact ⟨x, hxS, by simpa [SimpleGraph.elemDist_inl, SimpleGraph.elemDist_inr] using hd⟩
    · have hs_ne : s₁ ≠ s₂ := fun h ↦ hne (congrArg Sum.inr (Subtype.ext h))
      have key : ∀ (p₁ p₂ : Sym2 (Fin N)), p₁ ∈ G.edgeSet → p₂ ∈ G.edgeSet → p₁ ≠ p₂ →
          ∃ x ∈ (S : Set (Fin N)), G.edgeDist x p₁ ≠ G.edgeDist x p₂ :=
        Sym2.ind (fun a b ↦ Sym2.ind (fun c d hab hcd hp_ne ↦ by
          have hbit1 := encodeFinGraph_getD_entry ⟨N, G⟩ a b
          have hbit2 := encodeFinGraph_getD_entry ⟨N, G⟩ c d
          change (SimpleGraph.encodeFinGraph ⟨N, G⟩).getD (a.1 * N + b.1) false = _ at hbit1
          change (SimpleGraph.encodeFinGraph ⟨N, G⟩).getD (c.1 * N + d.1) false = _ at hbit2
          let _ := Classical.decRel G.Adj
          have hab_t : (SimpleGraph.encodeFinGraph ⟨N, G⟩).getD (a.1 * N + b.1) false = true := by
            rw [hbit1]; exact decide_eq_true hab
          have hcd_t : (SimpleGraph.encodeFinGraph ⟨N, G⟩).getD (c.1 * N + d.1) false = true := by
            rw [hbit2]; exact decide_eq_true hcd
          rcases hee a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2 with
              (((hna | hnc) | ⟨hac, hbd⟩) | ⟨had, hbc⟩) | ⟨x, hx, hwx, hd⟩
          · exact (hna hab_t).elim
          · exact (hnc hcd_t).elim
          · exact (hp_ne (by rw [Fin.ext hac, Fin.ext hbd])).elim
          · exact (hp_ne (by rw [Fin.ext had, Fin.ext hbc]; exact Sym2.eq_swap)).elim
          · refine ⟨⟨x, hx⟩,
              Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx⟩), ?_⟩
            rw [← finGraphEdgeDist_eq_edgeDist (G := ⟨N, G⟩) hconn ⟨x, hx⟩ a b,
              ← finGraphEdgeDist_eq_edgeDist (G := ⟨N, G⟩) hconn ⟨x, hx⟩ c d]
            exact hd))
      obtain ⟨x, hxS, hd⟩ := key s₁ s₂ hs₁ hs₂ hs_ne
      exact ⟨x, hxS, by simpa [SimpleGraph.elemDist_inr] using hd⟩
  exact (G.mixedMetricDim_le_of_isMixedMetricGenerator hSgen).trans hScard

private lemma verifyConnectedMDIM_spec (I : MixedMetricDimInstance) :
    I ∈ connectedMixedMetricDimLanguage ↔
      ∃ w : List Bool, w.length ≤ (encodeMixedMetricDim I).length ∧
        verifyConnectedMDIM (I, w) = true :=
  ⟨exists_verifyConnectedMDIM_of_mem, fun ⟨_, _, hv⟩ ↦ mem_of_verifyConnectedMDIM hv⟩

/-- `Computability.connectedMixedMetricDimLanguage` belongs to `InNP encodeMixedMetricDim`. -/
theorem connectedMixedMetricDimLanguage_inNP :
    InNP encodeMixedMetricDim connectedMixedMetricDimLanguage :=
  inNP_iff.mpr ⟨Polynomial.X, verifyConnectedMDIM, poly_verifyConnectedMDIM, fun I ↦ by
    simpa [Polynomial.eval_X] using verifyConnectedMDIM_spec I⟩

/-- `Computability.mixedMetricDimLanguage` belongs to `InNP encodeMixedMetricDim`. -/
theorem mixedMetricDimLanguage_inNP : InNP encodeMixedMetricDim mixedMetricDimLanguage := by
  let e0 := encodeProdList encodeMixedMetricDim (id : List Bool → List Bool)
  have hn0 : ComputableInPolyTime e0 unaryUnit (fun p ↦ p.1.1.1) :=
    pfst.comp computableInPolyTime_numVertices_mixedMetricDim
  have hr0 : ComputableInPolyTime e0 unaryUnit (fun p ↦ p.1.2) :=
    pfst.comp computableInPolyTime_target_mixedMetricDim
  have hguards := ((ple (pconst 3) hn0).and (ple (pconst 2) hr0)).and (ple hr0 hn0)
  refine inNP_iff.mpr ⟨Polynomial.X, _, hguards.and poly_verifyConnectedMDIM, fun I ↦ ?_⟩
  simp only [mem_mixedMetricDimLanguage_iff, Polynomial.eval_X, Bool.and_eq_true,
    decide_eq_true_eq]
  have hspec := verifyConnectedMDIM_spec I
  rw [mem_connectedMixedMetricDimLanguage_iff] at hspec
  refine ⟨fun ⟨h3, h2, hrn, hc, hm⟩ ↦ ?_, fun ⟨w, hlen, ⟨⟨h3, h2⟩, hrn⟩, hv⟩ ↦ ?_⟩
  · obtain ⟨w, hlen, hv⟩ := hspec.mp ⟨hc, hm⟩
    exact ⟨w, hlen, ⟨⟨h3, h2⟩, hrn⟩, hv⟩
  · obtain ⟨hc, hm⟩ := hspec.mpr ⟨w, hlen, hv⟩
    exact ⟨h3, h2, hrn, hc, hm⟩

end PolyTimeDistancesAndNP

end Computability
