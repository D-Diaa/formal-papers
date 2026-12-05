module

public import PaperLib.Computability.Complexity.HamiltonianPath.MaxDegreeSubgraph

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.HamiltonianPath.PortOrdering
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Degree-Constrained Connected Spanning Subgraphs: $\mathrm{NP}$-Membership and Karp Reduction

Defines the per-vertex degree-constrained connected spanning subgraph carrier and decision language
(`Computability.DegConstrainedSubgraphInstance`, `Computability.encodeDegConstrainedSubgraph`,
`Computability.degConstrainedConnectedSubgraphLanguage`), establishes unconditional
$\mathrm{NP}$-membership of `Computability.finGraphHamPathLanguage`,
`Computability.maxDegLeConnectedSubgraphLanguage 2`, and
`Computability.degConstrainedConnectedSubgraphLanguage` under standard Lean axioms, and proves
that the uniform degree-`2` embedding `Computability.hamiltonianPathToDegConstrainedSubgraph` is a
polynomial-time Karp reduction from `finGraphHamPathLanguage` to
`degConstrainedConnectedSubgraphLanguage`.

## Main declarations

- **Instance carrier, encoding, and language**:
  `Computability.DegConstrainedSubgraphInstance`, `Computability.encodeDegConstrainedSubgraph`,
  `Computability.encodeDegConstrainedSubgraph_def`,
  `Computability.encodeDegConstrainedSubgraph_apply`,
  `Computability.degConstrainedConnectedSubgraphLanguage`,
  `Computability.degConstrainedConnectedSubgraphLanguage_def`,
  `Computability.mem_degConstrainedConnectedSubgraphLanguage_iff`.
- **Karp reduction & $\mathrm{NP}$-hardness transfer**:
  `Computability.hamiltonianPathToDegConstrainedSubgraph`,
  `Computability.hamiltonianPathToDegConstrainedSubgraph_def`,
  `Computability.hamiltonianPathToDegConstrainedSubgraph_mem_iff`,
  `Computability.computableInPolyTime_hamiltonianPathToDegConstrainedSubgraph`,
  `Computability.polyTimeManyOneReducible_hamiltonianPath_degConstrainedConnectedSubgraph`,
  `Computability.isNPHard_degConstrainedConnectedSubgraph_of_hamiltonianPath`.
- **Unconditional $\mathrm{NP}$-membership**:
  `Computability.finGraphHamPathLanguage_inNP`,
  `Computability.maxDegLeConnectedSubgraphLanguage_two_inNP`,
  `Computability.degConstrainedConnectedSubgraphLanguage_inNP`.
-/

@[expose] public section

namespace Computability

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

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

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

private lemma ptok {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ nthUnaryToken (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_nthUnaryToken
end LocalCombinators

private lemma degree_congr_fintype {V : Type*} (G : SimpleGraph V) (v : V)
    (inst₁ inst₂ : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v inst₁ = @SimpleGraph.degree V G v inst₂ := by
  rw [Subsingleton.elim inst₁ inst₂]

private lemma computableInPolyTime_finGraph_bits :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma computableInPolyTime_finGraph_n :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun I ↦ I.1) :=
  (((computableInPolyTime_length SimpleGraph.encodeFinGraph).of_eq fun I ↦
    SimpleGraph.length_encodeFinGraph I).comp computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]
    exact Nat.sqrt_eq I.1

private lemma count_range_eq_card_filter (m : ℕ) (P : ℕ → Bool) :
    ((List.range m).filter P).length =
      ((Finset.univ : Finset (Fin m)).filter fun i ↦ P i.1 = true).card := by
  classical
  have hfr : ((List.finRange m).filter fun i ↦ P i.1).length =
      ((Finset.univ : Finset (Fin m)).filter fun i ↦ P i.1 = true).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
    congr 1; ext i; simp
  have hmap : (List.finRange m).map Fin.val = List.range m :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfr, ← hmap, List.filter_map, List.length_map]; rfl

private lemma length_flatMap_encodeUnaryNat_le (ts : List ℕ) (B : ℕ) (hB : ∀ x ∈ ts, x ≤ B) :
    (ts.flatMap encodeUnaryNat).length ≤ ts.length * (B + 1) := by
  induction ts with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, length_encodeUnaryNat, List.length_cons,
      Nat.add_one_mul]
    have hx := hB x List.mem_cons_self
    have hxs := ih fun y hy ↦ hB y (List.mem_cons_of_mem x hy)
    omega

/-! ### Section 1: Degree-Constrained Connected Spanning Subgraph Instances and Reduction -/

/-- Canonical carrier for per-vertex degree-constrained connected spanning subgraph instances:
a finite simple graph `I = ⟨n, G_cand⟩` paired with per-vertex degree bounds `ds : List ℕ`
(interpreted at vertex `v : Fin n` via `ds.getD v.1 0`). -/
abbrev DegConstrainedSubgraphInstance : Type := SimpleGraph.FinGraph × List ℕ

/-- Canonical finite-alphabet encoding of `DegConstrainedSubgraphInstance` into
`List (Bool ⊕ Bool)` pairing `SimpleGraph.encodeFinGraph` with `ds.flatMap encodeUnaryNat`. -/
noncomputable def encodeDegConstrainedSubgraph :
    DegConstrainedSubgraphInstance → List (Bool ⊕ Bool) :=
  encodeProdList SimpleGraph.encodeFinGraph (fun ds ↦ ds.flatMap encodeUnaryNat)

/-- Definitional unfolding of `Computability.encodeDegConstrainedSubgraph`. -/
lemma encodeDegConstrainedSubgraph_def :
    encodeDegConstrainedSubgraph =
      encodeProdList SimpleGraph.encodeFinGraph (fun ds ↦ ds.flatMap encodeUnaryNat) := rfl

/-- Pointwise evaluation of `Computability.encodeDegConstrainedSubgraph`. -/
@[simp]
lemma encodeDegConstrainedSubgraph_apply (P : DegConstrainedSubgraphInstance) :
    encodeDegConstrainedSubgraph P =
      (SimpleGraph.encodeFinGraph P.1).map Sum.inl ++
        (P.2.flatMap encodeUnaryNat).map Sum.inr := by
  rw [encodeDegConstrainedSubgraph_def, encodeProdList_apply]

/-- Decision language of per-vertex degree-constrained connected spanning subgraph instances
`P = (⟨n, G_cand⟩, ds)` admitting a connected spanning subgraph `H ≤ G_cand` with
`H.degree v ≤ ds.getD v.1 0` for every `v : Fin n`. -/
def degConstrainedConnectedSubgraphLanguage : Set DegConstrainedSubgraphInstance :=
  {P | ∃ H ≤ P.1.2, H.Connected ∧
    ∀ v : Fin P.1.1, (let _ := Classical.decRel H.Adj; H.degree v ≤ P.2.getD v.1 0)}

/-- Definitional unfolding of `Computability.degConstrainedConnectedSubgraphLanguage`. -/
lemma degConstrainedConnectedSubgraphLanguage_def :
    degConstrainedConnectedSubgraphLanguage =
      {P : DegConstrainedSubgraphInstance | ∃ H ≤ P.1.2, H.Connected ∧
        ∀ v : Fin P.1.1, (let _ := Classical.decRel H.Adj; H.degree v ≤ P.2.getD v.1 0)} := rfl

/-- Membership characterization for `Computability.degConstrainedConnectedSubgraphLanguage`. -/
@[simp, grind =]
lemma mem_degConstrainedConnectedSubgraphLanguage_iff {P : DegConstrainedSubgraphInstance} :
    P ∈ degConstrainedConnectedSubgraphLanguage ↔
      ∃ H ≤ P.1.2, H.Connected ∧
        ∀ v : Fin P.1.1, (let _ := Classical.decRel H.Adj; H.degree v ≤ P.2.getD v.1 0) := Iff.rfl

/-- Canonical Karp reduction from `finGraphHamPathLanguage` to
`degConstrainedConnectedSubgraphLanguage` pairing `I = ⟨n, G⟩` with the uniform degree-`2` bound
list `List.replicate I.1 2`. -/
def hamiltonianPathToDegConstrainedSubgraph (I : SimpleGraph.FinGraph) :
    DegConstrainedSubgraphInstance :=
  (I, List.replicate I.1 2)

/-- Definitional unfolding of `Computability.hamiltonianPathToDegConstrainedSubgraph`. -/
lemma hamiltonianPathToDegConstrainedSubgraph_def (I : SimpleGraph.FinGraph) :
    hamiltonianPathToDegConstrainedSubgraph I = (I, List.replicate I.1 2) := rfl

/-- Exact faithfulness of `hamiltonianPathToDegConstrainedSubgraph`: `I` has a Hamiltonian path if
and only if `hamiltonianPathToDegConstrainedSubgraph I` belongs to
`degConstrainedConnectedSubgraphLanguage`. -/
@[grind =]
theorem hamiltonianPathToDegConstrainedSubgraph_mem_iff (I : SimpleGraph.FinGraph) :
    hamiltonianPathToDegConstrainedSubgraph I ∈ degConstrainedConnectedSubgraphLanguage ↔
      I ∈ finGraphHamPathLanguage := by
  rw [← maxDegLeConnectedSubgraphLanguage_two_eq_finGraphHamPathLanguage,
    mem_maxDegLeConnectedSubgraphLanguage_iff, mem_degConstrainedConnectedSubgraphLanguage_iff,
    hamiltonianPathToDegConstrainedSubgraph_def]
  refine exists_congr fun H ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun v ↦ ?_
  dsimp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt v.2, Option.getD_some]

/-- `hamiltonianPathToDegConstrainedSubgraph` is computable in polynomial time from
`SimpleGraph.encodeFinGraph` to `encodeDegConstrainedSubgraph`. -/
theorem computableInPolyTime_hamiltonianPathToDegConstrainedSubgraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph encodeDegConstrainedSubgraph
      hamiltonianPathToDegConstrainedSubgraph := by
  have hrep : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      (fun I ↦ (List.replicate I.1 2).flatMap encodeUnaryNat) :=
    (computableInPolyTime_finGraph_n.build_flatMap_bool (pconst (encodeUnaryNat 2))).of_eq
      fun I ↦ by
        have hmap : (List.range I.1).map (fun _ ↦ (2 : ℕ)) = List.replicate I.1 2 := by
          simp [List.map_const']
        rw [← hmap, List.flatMap_map]
  have hpair := (computableInPolyTime_id SimpleGraph.encodeFinGraph).prodMk hrep
  rcases computableInPolyTime_iff.mp hpair with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with
    outputsFun := fun I ↦ by
      simpa [encodeDegConstrainedSubgraph_apply, hamiltonianPathToDegConstrainedSubgraph_def,
        encodeProdList_apply] using M.outputsFun I }⟩

/-- `finGraphHamPathLanguage` polynomial-time many-one (Karp) reduces to
`degConstrainedConnectedSubgraphLanguage`. -/
theorem polyTimeManyOneReducible_hamiltonianPath_degConstrainedConnectedSubgraph :
    PolyTimeManyOneReducible SimpleGraph.encodeFinGraph encodeDegConstrainedSubgraph
      finGraphHamPathLanguage degConstrainedConnectedSubgraphLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨hamiltonianPathToDegConstrainedSubgraph,
      computableInPolyTime_hamiltonianPathToDegConstrainedSubgraph,
      fun I ↦ (hamiltonianPathToDegConstrainedSubgraph_mem_iff I).symm⟩

/-- $\mathrm{NP}$-hardness transfer under standard Lean axioms: if `finGraphHamPathLanguage` is
$\mathrm{NP}$-hard under `SimpleGraph.encodeFinGraph`, then
`degConstrainedConnectedSubgraphLanguage` is $\mathrm{NP}$-hard under
`encodeDegConstrainedSubgraph`. -/
theorem isNPHard_degConstrainedConnectedSubgraph_of_hamiltonianPath
    (h : IsNPHard SimpleGraph.encodeFinGraph finGraphHamPathLanguage) :
    IsNPHard encodeDegConstrainedSubgraph degConstrainedConnectedSubgraphLanguage :=
  IsNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_threeColorable.trans
      (isNPHard_iff.mp h threeColorableLanguage threeColorableLanguage_inNP)).trans
      polyTimeManyOneReducible_hamiltonianPath_degConstrainedConnectedSubgraph)

/-! ### Section 2: Unconditional $\mathrm{NP}$-Membership Proofs -/

private lemma isChain_map_finRange {n : ℕ} {V : Type*} (R : V → V → Prop) (f : Fin n → V)
    (h : ∀ (k : ℕ) (hk : k + 1 < n), R (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩)) :
    ((List.finRange n).map f).IsChain R := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [List.length_map, List.length_finRange] at hi
  simp only [List.getElem_map, List.getElem_finRange]
  exact h i hi

private noncomputable def hamPathVerifyBool (p : SimpleGraph.FinGraph × List Bool) : Bool :=
  let n := p.1.1
  let bits := SimpleGraph.encodeFinGraph p.1
  let w := p.2
  decide (0 < n) &&
    ((List.range n).all fun k ↦ decide (nthUnaryToken w k < n)) &&
    ((List.range n).all fun u ↦
      (List.range n).any fun k ↦ decide (nthUnaryToken w k = u)) &&
    ((List.range (n - 1)).all fun k ↦
      bits.getD (nthUnaryToken w k * n + nthUnaryToken w (k + 1)) false)

private lemma computableInPolyTime_hamPathVerifyBool :
    ComputableInPolyTime
      (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
      encodeBool hamPathVerifyBool := by
  let enc := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit
  have hG : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ SimpleGraph.encodeFinGraph p.1) := pfst.comp computableInPolyTime_finGraph_bits
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hN : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1) :=
    pfst.comp computableInPolyTime_finGraph_n
  have hpos := plt (pconst 0) hN
  have hlt := hN.forall_lt (plt (ptok (pfst.comp hw) psnd) (pfst.comp hN))
  have hsurj := hN.forall_lt
    ((pfst.comp hN).exists_lt (peq (ptok (pfst.comp (pfst.comp hw)) psnd) (pfst.comp psnd)))
  have htok_k : ComputableInPolyTime enc1 unaryUnit (fun q ↦ nthUnaryToken q.1.2 q.2) :=
    ptok (pfst.comp hw) psnd
  have htok_k1 :
      ComputableInPolyTime enc1 unaryUnit (fun q ↦ nthUnaryToken q.1.2 (q.2 + 1)) :=
    ptok (pfst.comp hw) (padd psnd (pconst 1))
  have hadj := (psub hN (pconst 1)).forall_lt
    (pgetD (pfst.comp hG) (padd (pmul htok_k (pfst.comp hN)) htok_k1))
  exact (((hpos.and hlt).and hsurj).and hadj).of_eq fun _ ↦ rfl

/-- Unconditional $\mathrm{NP}$-membership of `finGraphHamPathLanguage` under
`SimpleGraph.encodeFinGraph`, proved under standard Lean axioms. -/
theorem finGraphHamPathLanguage_inNP :
    InNP SimpleGraph.encodeFinGraph finGraphHamPathLanguage := by
  refine inNP_iff.mpr ⟨Polynomial.C 2 * Polynomial.X, hamPathVerifyBool,
    computableInPolyTime_hamPathVerifyBool, fun I ↦ ?_⟩
  let _ := Classical.decRel I.2.Adj
  simp only [mem_finGraphHamPathLanguage_iff, SimpleGraph.hasHamiltonianPath_def,
    Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, SimpleGraph.length_encodeFinGraph, hamPathVerifyBool, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨u, v, p, hp⟩
    have hn : 0 < I.1 := Fin.pos u
    have hplen : p.length = I.1 - 1 := by
      simpa [Fintype.card_fin] using hp.length_eq
    let ts : List ℕ := (List.range I.1).map fun k ↦ (p.getVert k).1
    let w : List Bool := ts.flatMap encodeUnaryNat
    have htok : ∀ {k : ℕ}, k < I.1 → nthUnaryToken w k = (p.getVert k).1 := fun {k} hk ↦ by
      dsimp only [w]
      rw [nthUnaryToken_flatMap_encodeUnaryNat, List.getD_eq_getElem _ _ (by simp [ts, hk])]
      simp [ts]
    have hwlen : w.length ≤ 2 * (I.1 * I.1) := by
      have hle := length_flatMap_encodeUnaryNat_le ts I.1 fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
        exact (p.getVert k).2.le
      simp only [ts, List.length_map, List.length_range] at hle
      have h1 : I.1 * (I.1 + 1) ≤ 2 * (I.1 * I.1) := by nlinarith
      exact hle.trans h1
    refine ⟨w, hwlen, ⟨⟨⟨hn, fun k hk ↦ ?_⟩, fun x hx ↦ ?_⟩, fun k hk ↦ ?_⟩⟩
    · rw [htok hk]
      exact (p.getVert k).2
    · obtain ⟨k, hveq, hkle⟩ :=
        SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hp.mem_support ⟨x, hx⟩)
      have hklt : k < I.1 := by omega
      exact ⟨k, hklt, by rw [htok hklt, hveq]⟩
    · have hk0 : k < I.1 := by omega
      have hk1 : k + 1 < I.1 := by omega
      rw [htok hk0, htok hk1, encodeFinGraph_getD_entry_eq I (p.getVert k) (p.getVert (k + 1))]
      have hadj : I.2.Adj (p.getVert k) (p.getVert (k + 1)) :=
        p.adj_getVert_succ (by omega)
      exact decide_eq_true hadj
  · rintro ⟨w, _, ⟨⟨⟨hn, hlt⟩, hsurj⟩, hadj⟩⟩
    let f : Fin I.1 → Fin I.1 := fun k ↦ ⟨nthUnaryToken w k.1, hlt k.1 k.2⟩
    have hf_surj : Function.Surjective f := fun u ↦ by
      obtain ⟨k, hk, hku⟩ := hsurj u.1 u.2
      exact ⟨⟨k, hk⟩, Fin.ext hku⟩
    have hf_inj : Function.Injective f := Finite.injective_iff_surjective.mpr hf_surj
    let l : List (Fin I.1) := (List.finRange I.1).map f
    have hne : l ≠ [] := List.ne_nil_of_length_pos (by simp [l, hn])
    have hchain : l.IsChain I.2.Adj :=
      isChain_map_finRange I.2.Adj f fun k hk ↦ by
        have hbit := hadj k (by omega)
        rw [encodeFinGraph_getD_entry_eq I (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩)] at hbit
        exact of_decide_eq_true hbit
    let p := SimpleGraph.Walk.ofSupport l hne hchain
    have hp_path : p.IsPath :=
      SimpleGraph.Walk.IsPath.mk' (by
        rw [SimpleGraph.Walk.support_ofSupport]
        exact (List.nodup_finRange I.1).map hf_inj)
    refine ⟨_, _, p, hp_path.isHamiltonian_of_mem fun u ↦ ?_⟩
    rw [SimpleGraph.Walk.support_ofSupport]
    obtain ⟨k, rfl⟩ := hf_surj u
    exact List.mem_map_of_mem (List.mem_finRange k)

/-- Unconditional $\mathrm{NP}$-membership of `maxDegLeConnectedSubgraphLanguage 2` under
`SimpleGraph.encodeFinGraph`. -/
theorem maxDegLeConnectedSubgraphLanguage_two_inNP :
    InNP SimpleGraph.encodeFinGraph (maxDegLeConnectedSubgraphLanguage 2) := by
  rw [maxDegLeConnectedSubgraphLanguage_two_eq_finGraphHamPathLanguage]
  exact finGraphHamPathLanguage_inNP

private noncomputable def degSubgraphVerifyBool
    (p : DegConstrainedSubgraphInstance × List Bool) : Bool :=
  let n := p.1.1.1
  let gbits := SimpleGraph.encodeFinGraph p.1.1
  let dsBits := p.1.2.flatMap encodeUnaryNat
  let w := p.2
  let nn := n * n
  decide (0 < n) &&
    ((List.range nn).all fun k ↦
      let i := k / n
      let j := k % n
      !(decide (i = j) && decide (nthUnaryToken w k = 1)) &&
        (decide (nthUnaryToken w k = 1) == decide (nthUnaryToken w (j * n + i) = 1)) &&
        (!decide (nthUnaryToken w k = 1) || gbits.getD k false)) &&
    ((List.range n).all fun i ↦
      decide (((List.range n).filter fun j ↦
        decide (nthUnaryToken w (i * n + j) = 1)).length ≤ nthUnaryToken dsBits i)) &&
    ((List.range n).all fun u ↦
      decide (nthUnaryToken w (nn + u * n) = 0) &&
        decide (nthUnaryToken w (nn + u * n + (n - 1)) = u)) &&
    ((List.range nn).all fun k ↦
      let v1 := nthUnaryToken w (nn + k)
      let v2 := nthUnaryToken w (nn + k + 1)
      decide (v1 < n) &&
        (!decide (k % n + 1 < n) || decide (v1 = v2) ||
          decide (nthUnaryToken w (v1 * n + v2) = 1)))

private lemma computableInPolyTime_degSubgraphVerifyBool :
    ComputableInPolyTime
      (encodeProdList encodeDegConstrainedSubgraph (id : List Bool → List Bool))
      encodeBool degSubgraphVerifyBool := by
  let enc := encodeProdList encodeDegConstrainedSubgraph (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hI0 : ComputableInPolyTime encodeDegConstrainedSubgraph SimpleGraph.encodeFinGraph
      Prod.fst := pfst
  have hds0 : ComputableInPolyTime encodeDegConstrainedSubgraph (id : List Bool → List Bool)
      (fun P ↦ P.2.flatMap encodeUnaryNat) :=
    psnd.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hI : ComputableInPolyTime enc SimpleGraph.encodeFinGraph (fun p ↦ p.1.1) := pfst.comp hI0
  have hG : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ SimpleGraph.encodeFinGraph p.1.1) := hI.comp computableInPolyTime_finGraph_bits
  have hds : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ p.1.2.flatMap encodeUnaryNat) := pfst.comp hds0
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hN : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.1) :=
    hI.comp computableInPolyTime_finGraph_n
  have hNN : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.1 * p.1.1.1) := pmul hN hN
  have hpos := plt (pconst 0) hN
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.1.1.1) := pfst.comp hN
  have hnn1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.1.1.1 * q.1.1.1.1) := pfst.comp hNN
  have hw1 : ComputableInPolyTime enc1 (id : List Bool → List Bool) (fun q ↦ q.1.2) := pfst.comp hw
  have hg1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.1) := pfst.comp hG
  have hi1 := pdiv psnd hn1
  have hj1 := pmod psnd hn1
  have hbit_k := peq (ptok hw1 psnd) (pconst 1)
  have hbit_rev := peq (ptok hw1 (padd (pmul hj1 hn1) hi1)) (pconst 1)
  have hsubCheck := hNN.forall_lt
    ((((peq hi1 hj1).and hbit_k).not.and (hbit_k.beq_bool hbit_rev)).and
      (hbit_k.not.or (pgetD hg1 psnd)))
  have hw2 : ComputableInPolyTime enc2 (id : List Bool → List Bool) (fun r ↦ r.1.1.2) :=
    pfst.comp hw1
  have hn2 : ComputableInPolyTime enc2 unaryUnit (fun r ↦ r.1.1.1.1.1) := pfst.comp hn1
  have hi2 : ComputableInPolyTime enc2 unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
  have hbit_ij := peq (ptok hw2 (padd (pmul hi2 hn2) psnd)) (pconst 1)
  have hdeg_i := hn1.count_lt hbit_ij
  have hdegCheck := hN.forall_lt (ple hdeg_i (ptok (pfst.comp hds) psnd))
  have hwalkStart := peq (ptok hw1 (padd hnn1 (pmul psnd hn1))) (pconst 0)
  have hwalkEnd := peq
    (ptok hw1 (padd (padd hnn1 (pmul psnd hn1)) (psub hn1 (pconst 1)))) psnd
  have hendCheck := hN.forall_lt (hwalkStart.and hwalkEnd)
  have hv1 := ptok hw1 (padd hnn1 psnd)
  have hv2 := ptok hw1 (padd (padd hnn1 psnd) (pconst 1))
  have hstepCheck := hNN.forall_lt
    ((plt hv1 hn1).and
      (((plt (padd hj1 (pconst 1)) hn1).not.or (peq hv1 hv2)).or
        (peq (ptok hw1 (padd (pmul hv1 hn1) hv2)) (pconst 1))))
  exact ((((hpos.and hsubCheck).and hdegCheck).and hendCheck).and hstepCheck).of_eq fun _ ↦ rfl

/-- Unconditional $\mathrm{NP}$-membership of `degConstrainedConnectedSubgraphLanguage` under
`encodeDegConstrainedSubgraph`, proved under standard Lean axioms. -/
theorem degConstrainedConnectedSubgraphLanguage_inNP :
    InNP encodeDegConstrainedSubgraph degConstrainedConnectedSubgraphLanguage := by
  refine inNP_iff.mpr
    ⟨Polynomial.C 2 * Polynomial.X * Polynomial.X + Polynomial.C 2 * Polynomial.X,
      degSubgraphVerifyBool, computableInPolyTime_degSubgraphVerifyBool, fun ⟨I, ds⟩ ↦ ?_⟩
  classical
  simp only [mem_degConstrainedConnectedSubgraphLanguage_iff, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, degSubgraphVerifyBool,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, decide_eq_decide, List.all_eq_true,
    List.mem_range, nthUnaryToken_flatMap_encodeUnaryNat]
  let n := I.1
  let N := (encodeDegConstrainedSubgraph (I, ds)).length
  have hnn_le : n * n ≤ N := by
    have hlen : N = n * n + (ds.flatMap encodeUnaryNat).length := by
      dsimp only [N, n]
      rw [encodeDegConstrainedSubgraph_apply, List.length_append, List.length_map,
        List.length_map, SimpleGraph.length_encodeFinGraph]
    omega
  have hn_le : n ≤ N := (Nat.le_mul_self n).trans hnn_le
  constructor
  · rintro ⟨H, hHI, hconn, hdeg⟩
    have hn : 0 < n := by
      obtain ⟨v₀⟩ := hconn.nonempty
      exact Fin.pos v₀
    let v0 : Fin n := ⟨0, hn⟩
    let pathTo (u : Fin n) : H.Walk v0 u := (Classical.choice (hconn v0 u)).bypass
    have hpathTo (u : Fin n) : (pathTo u).IsPath := SimpleGraph.Walk.bypass_isPath _
    have hpathLen (u : Fin n) : (pathTo u).length ≤ n - 1 := by
      have hlt := (hpathTo u).length_lt
      rw [Fintype.card_fin] at hlt
      omega
    let adjTok : ℕ → ℕ := fun k ↦
      if hk : k < n * n then
        if H.Adj ⟨k / n, Nat.div_lt_of_lt_mul hk⟩ ⟨k % n, Nat.mod_lt k hn⟩ then 1 else 0
      else 0
    let walkTok : ℕ → ℕ := fun k ↦
      if hk : k < n * n then
        ((pathTo ⟨k / n, Nat.div_lt_of_lt_mul hk⟩).getVert (k % n)).1
      else 0
    let ts : List ℕ := (List.range (n * n)).map adjTok ++ (List.range (n * n)).map walkTok
    let w : List Bool := ts.flatMap encodeUnaryNat
    have htok_adj : ∀ {k : ℕ}, k < n * n → nthUnaryToken w k = adjTok k := fun {k} hk ↦ by
      dsimp only [w, ts]
      rw [nthUnaryToken_flatMap_encodeUnaryNat,
        List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_append_left (by simp [hk]), List.getElem_map, List.getElem_range]
    have htok_walk : ∀ {k : ℕ}, k < n * n → nthUnaryToken w (n * n + k) = walkTok k :=
      fun {k} hk ↦ by
        dsimp only [w, ts]
        rw [nthUnaryToken_flatMap_encodeUnaryNat,
          List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_append_right (by simp), List.getElem_map, List.getElem_range]
        simp
    have htok_ij : ∀ (u v : Fin n),
        (nthUnaryToken w (u.1 * n + v.1) = 1) ↔ H.Adj u v := fun u v ↦ by
      have hk : u.1 * n + v.1 < n * n := by nlinarith [u.2, v.2]
      have hdiv : (u.1 * n + v.1) / n = u.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt v.2, add_zero]
      have hmod : (u.1 * n + v.1) % n = v.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2]
      rw [htok_adj hk]
      dsimp only [adjTok]
      rw [dite_eq_left_of_eq_true (eq_true hk)]
      simp [hdiv, hmod]
    have htok_us : ∀ (u : Fin n) {s : ℕ} (hs : s < n),
        nthUnaryToken w (n * n + (u.1 * n + s)) = ((pathTo u).getVert s).1 := fun u {s} hs ↦ by
      have hk : u.1 * n + s < n * n := by nlinarith [u.2, hs]
      have hdiv : (u.1 * n + s) / n = u.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hs, add_zero]
      have hmod : (u.1 * n + s) % n = s := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
      have hdivFin : (⟨(u.1 * n + s) / n, Nat.div_lt_of_lt_mul hk⟩ : Fin n) = u :=
        Fin.ext hdiv
      rw [htok_walk hk]
      dsimp only [walkTok]
      rw [dite_eq_left_of_eq_true (eq_true hk), hdivFin, hmod]
    have hwlen : w.length ≤ 2 * N * N + 2 * N := by
      have hle := length_flatMap_encodeUnaryNat_le ts n fun x hx ↦ by
        simp only [ts, List.mem_append, List.mem_map, List.mem_range] at hx
        rcases hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
        · dsimp only [adjTok]; rw [dite_eq_left_of_eq_true (eq_true hk)]; split_ifs <;> omega
        · dsimp only [walkTok]
          rw [dite_eq_left_of_eq_true (eq_true hk)]
          exact ((pathTo _).getVert _).2.le
      have hts_len : ts.length = 2 * (n * n) := by simp [ts]; omega
      rw [hts_len] at hle
      nlinarith [hle, hnn_le, hn_le]
    refine ⟨w, hwlen, ⟨⟨⟨⟨hn, fun k hk ↦ ?_⟩, fun i hi ↦ ?_⟩, fun u hu ↦ ?_⟩, fun k hk ↦ ?_⟩⟩
    · let u : Fin n := ⟨k / n, Nat.div_lt_of_lt_mul hk⟩
      let v : Fin n := ⟨k % n, Nat.mod_lt k hn⟩
      have hkuv : u.1 * n + v.1 = k := by
        dsimp only [u, v]; rw [Nat.mul_comm]; exact Nat.div_add_mod k n
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · by_cases heq : k / I.1 = k % I.1
        · right
          intro h1
          have huv : u = v := Fin.ext heq
          have hadj := (htok_ij u v).mp (by rwa [hkuv])
          exact H.loopless.irrefl u (huv ▸ hadj)
        · exact Or.inl heq
      · have h1 : nthUnaryToken w k = 1 ↔ H.Adj u v := by
          rw [← hkuv]; exact htok_ij u v
        have h2 : nthUnaryToken w (k % I.1 * I.1 + k / I.1) = 1 ↔ H.Adj v u :=
          htok_ij v u
        rw [h1, h2]
        exact H.adj_comm u v
      · by_cases hadj : H.Adj u v
        · right
          rw [← hkuv, encodeFinGraph_getD_entry_eq I u v]
          exact decide_eq_true (hHI hadj)
        · left
          rw [← hkuv]
          exact (htok_ij u v).not.mpr hadj
    · let u : Fin n := ⟨i, hi⟩
      have hcnt : ((List.range n).filter fun j ↦
          decide (nthUnaryToken w (i * n + j) = 1)).length = H.degree u := by
        rw [count_range_eq_card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          SimpleGraph.mem_neighborFinset]
        exact htok_ij u v
      rw [hcnt, degree_congr_fintype H u _ _]
      exact hdeg u
    · let uFin : Fin n := ⟨u, hu⟩
      have h0 := htok_us uFin hn
      have h1 := htok_us uFin (by omega : n - 1 < n)
      simp only [add_zero] at h0
      rw [← Nat.add_assoc] at h1
      refine ⟨?_, ?_⟩
      · rw [h0, SimpleGraph.Walk.getVert_zero]
      · rw [h1, SimpleGraph.Walk.getVert_of_length_le _ (hpathLen uFin)]
    · let u : Fin n := ⟨k / n, Nat.div_lt_of_lt_mul hk⟩
      let s : ℕ := k % n
      have hs : s < n := Nat.mod_lt k hn
      have hkus : u.1 * n + s = k := by
        dsimp only [u, s]; rw [Nat.mul_comm]; exact Nat.div_add_mod k n
      have h1 : nthUnaryToken w (n * n + k) = ((pathTo u).getVert s).1 := by
        rw [← hkus]; exact htok_us u hs
      refine ⟨by rw [h1]; exact ((pathTo u).getVert s).2, ?_⟩
      by_cases hs1 : s + 1 < n
      · have h2 : nthUnaryToken w (n * n + k + 1) = ((pathTo u).getVert (s + 1)).1 := by
          rw [show n * n + k + 1 = n * n + (u.1 * n + (s + 1)) by omega]
          exact htok_us u hs1
        rw [h1, h2]
        by_cases hslen : s < (pathTo u).length
        · right
          exact (htok_ij _ _).mpr ((pathTo u).adj_getVert_succ hslen)
        · left; right
          rw [SimpleGraph.Walk.getVert_of_length_le _ (by omega),
            SimpleGraph.Walk.getVert_of_length_le _ (by omega)]
      · left; left; exact hs1
  · rintro ⟨w, _, ⟨⟨⟨⟨hn, hsub⟩, hdeg⟩, hend⟩, hstep⟩⟩
    let H : SimpleGraph (Fin n) :=
      { Adj u v := nthUnaryToken w (u.1 * n + v.1) = 1
        symm.symm u v huv := by
          have hk : u.1 * n + v.1 < n * n := by nlinarith [u.2, v.2]
          have hdiv : (u.1 * n + v.1) / n = u.1 := by
            rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt v.2, add_zero]
          have hmod : (u.1 * n + v.1) % n = v.1 := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2]
          have hsym := (hsub (u.1 * n + v.1) hk).1.2
          rw [hdiv, hmod] at hsym
          exact hsym.mp huv
        loopless.irrefl u hu := by
          have hk : u.1 * n + u.1 < n * n := by nlinarith [u.2]
          have hdiv : (u.1 * n + u.1) / n = u.1 := by
            rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt u.2, add_zero]
          have hmod : (u.1 * n + u.1) % n = u.1 := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u.2]
          rcases (hsub (u.1 * n + u.1) hk).1.1 with hne | hno
          · exact hne (hdiv.trans hmod.symm)
          · exact hno hu }
    have hHI : H ≤ I.2 := fun u v huv ↦ by
      have hk : u.1 * n + v.1 < n * n := by nlinarith [u.2, v.2]
      rcases (hsub (u.1 * n + v.1) hk).2 with hnot | hbit
      · exact (hnot huv).elim
      · rw [encodeFinGraph_getD_entry_eq I u v] at hbit
        exact of_decide_eq_true hbit
    have hHconn : H.Connected := by
      let v0 : Fin n := ⟨0, hn⟩
      have hreach0 : ∀ u : Fin n, H.Reachable v0 u := fun u ↦ by
        have hwalk : ∀ (s : ℕ) (hs : s < n),
            H.Reachable v0
              ⟨nthUnaryToken w (n * n + (u.1 * n + s)),
                (hstep (u.1 * n + s) (by nlinarith [u.2, hs])).1⟩ := by
          intro s
          induction s with
          | zero =>
            intro hs
            have h0 := (hend u.1 u.2).1
            have heq : (⟨nthUnaryToken w (n * n + (u.1 * n + 0)),
                (hstep (u.1 * n + 0) (by nlinarith [u.2, hs])).1⟩ : Fin n) = v0 :=
              Fin.ext (by simpa using h0)
            rw [heq]
          | succ s ih =>
            intro hs1
            have hs : s < n := by omega
            have hprev := ih hs
            have hk : u.1 * n + s < n * n := by nlinarith [u.2, hs]
            have hmod : (u.1 * n + s) % n = s := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
            have hst := (hstep (u.1 * n + s) hk).2
            rw [hmod] at hst
            let x1 : Fin n := ⟨nthUnaryToken w (n * n + (u.1 * n + s)), (hstep _ hk).1⟩
            let x2 : Fin n :=
              ⟨nthUnaryToken w (n * n + (u.1 * n + (s + 1))),
                (hstep (u.1 * n + (s + 1)) (by nlinarith [u.2, hs1])).1⟩
            have hidx : n * n + (u.1 * n + s) + 1 = n * n + (u.1 * n + (s + 1)) := by omega
            rcases hst with (hnot | heq) | hadj
            · exact (hnot hs1).elim
            · have hx12 : x1 = x2 := Fin.ext (by dsimp only [x1, x2]; rwa [← hidx])
              change H.Reachable v0 x2
              rw [← hx12]
              exact hprev
            · have hadj12 : H.Adj x1 x2 := by
                change nthUnaryToken w (x1.1 * n + x2.1) = 1
                dsimp only [x1, x2]
                rwa [← hidx]
              exact hprev.trans hadj12.reachable
        have hlast := hwalk (n - 1) (by omega)
        have hend_u := (hend u.1 u.2).2
        have hun_bound : u.1 * n + (n - 1) < n * n := by
          have : u.1 * n + n ≤ n * n := by nlinarith [u.2]
          omega
        have heq_u : (⟨nthUnaryToken w (n * n + (u.1 * n + (n - 1))),
            (hstep (u.1 * n + (n - 1)) hun_bound).1⟩ : Fin n) = u :=
          Fin.ext (by simpa [Nat.add_assoc] using hend_u)
        rwa [heq_u] at hlast
      have : Nonempty (Fin n) := ⟨v0⟩
      exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩
    refine ⟨H, hHI, hHconn, fun u ↦ ?_⟩
    have hcnt : H.degree u = ((List.range n).filter fun j ↦
        decide (nthUnaryToken w (u.1 * n + j) = 1)).length := by
      rw [count_range_eq_card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext v
      simp [H, SimpleGraph.mem_neighborFinset]
    rw [degree_congr_fintype H u _ _, hcnt]
    exact hdeg u.1 u.2

end Computability
