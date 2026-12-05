module

public import PaperLib.Computability.Complexity.IndependentSet
public import PaperLib.Computability.Complexity.MinSAT.Defs

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Karp Reductions and Unconditional $\mathrm{NP}$-Completeness for 2-MIN-SAT and Symmetric 2-MIN-SAT

Constructs deterministic polynomial-time many-one (Karp) reductions establishing unconditional
$\mathrm{NP}$-completeness for both general 2-MIN-SAT (`PaperLib.Computability.twoMinSATLanguage`)
and symmetric 2-MIN-SAT (`PaperLib.Computability.symmTwoMinSATLanguage`) strictly under standard
Lean axioms:

1. **Independent Set to 2-MIN-SAT** (`PaperLib.Computability.independentSetToTwoMinSAT`): maps
   every `I = (⟨n, G⟩, k) : IndependentSetInstance` to a `TwoMinSATInstance` on `n` variables with
   `n` unit clauses `(v)` (`v : Fin n`), three binary clauses `(¬u ∨ v)`, `(u ∨ ¬v)`, `(¬u ∨ ¬v)`
   per ordered edge `(u, v)` (`u < v`, `G.Adj u v`), and target `|E| + k`. Proves
   `PaperLib.Computability.independentSetToTwoMinSAT_mem_iff` unconditionally for all
   `I : IndependentSetInstance`, verifies `ComputableInPolyTime`, and deduces
   `PaperLib.Computability.twoMinSATLanguage_isNPComplete`.
2. **2-MIN-SAT to Symmetric 2-MIN-SAT** (`PaperLib.Computability.twoMinSATToSymmTwoMinSAT`): maps
   every `Φ : TwoMinSATInstance` to a `TwoMinSATInstance` with fresh variable
   `y := Fin.last Φ.numVars`, all lifted clauses of `Φ`,
   `a := (2 * Φ.target - Φ.clauses.length) + 1` tautology clauses `(y ∨ ¬y)`, and
   `c := (Φ.clauses.length - 2 * Φ.target) + 1` unit clauses `(y)` with `target' := Φ.target + c`.
   Proves `0 < target'`, `2 * target' = clauses'.length`, and
   `PaperLib.Computability.twoMinSATToSymmTwoMinSAT_mem_iff` unconditionally for all
   `Φ : TwoMinSATInstance`, verifies `ComputableInPolyTime`, and deduces
   `PaperLib.Computability.symmTwoMinSATLanguage_isNPComplete`.

## Main definitions

- `PaperLib.Computability.graphOrderedEdges`, `PaperLib.Computability.vertexUnitClauses`,
  `PaperLib.Computability.edgeGadgetClauses`, `PaperLib.Computability.independentSetToTwoMinSAT`:
  ordered-edge listing, vertex and edge-gadget clauses, and the Independent Set to 2-MIN-SAT
  reduction.
- `PaperLib.Computability.TwoMinSATClause.lift`,
  `PaperLib.Computability.twoMinSATToSymmTwoMinSAT`: clause lifting and single-variable padding
  reduction from 2-MIN-SAT to symmetric 2-MIN-SAT.

## Main results

- `PaperLib.Computability.independentSetToTwoMinSAT_mem_iff`,
  `PaperLib.Computability.computableInPolyTime_independentSetToTwoMinSAT`,
  `PaperLib.Computability.polyTimeManyOneReducible_independentSet_twoMinSAT`,
  `PaperLib.Computability.polyTimeManyOneReducible_threeSAT_twoMinSAT`,
  `PaperLib.Computability.twoMinSATLanguage_isNPHard`,
  `PaperLib.Computability.twoMinSATLanguage_isNPComplete`,
  `PaperLib.Computability.inP_twoMinSATLanguage_iff_eq`: unconditional $\mathrm{NP}$-completeness
  of 2-MIN-SAT.
- `PaperLib.Computability.zero_lt_target_twoMinSATToSymmTwoMinSAT`,
  `PaperLib.Computability.two_mul_target_twoMinSATToSymmTwoMinSAT`,
  `PaperLib.Computability.twoMinSATToSymmTwoMinSAT_mem_iff`,
  `PaperLib.Computability.computableInPolyTime_twoMinSATToSymmTwoMinSAT`,
  `PaperLib.Computability.polyTimeManyOneReducible_twoMinSAT_symmTwoMinSAT`,
  `PaperLib.Computability.polyTimeManyOneReducible_threeSAT_symmTwoMinSAT`,
  `PaperLib.Computability.symmTwoMinSATLanguage_isNPHard`,
  `PaperLib.Computability.symmTwoMinSATLanguage_isNPComplete`,
  `PaperLib.Computability.inP_symmTwoMinSATLanguage_iff_eq`: unconditional
  $\mathrm{NP}$-completeness of symmetric 2-MIN-SAT.
- `PaperLib.Computability.degenerateWitnessTwoMinSAT_spec`,
  `PaperLib.Computability.zeroTargetWitnessTwoMinSAT_spec`: sharpness of both padding regimes.

## References

- R. Kohli, R. Krishnamurti, and P. Mirchandani, "The Minimum Satisfiability Problem,"
  *SIAM J. Discrete Math.* **7** (1994), 275–283, DOI `10.1137/s0895480191220836`.
- R. M. Karp, "Reducibility Among Combinatorial Problems," in *50 Years of Integer Programming
  1958–2008* (originally 1972), Springer, 2009, DOI `10.1007/978-3-540-68279-0_8`.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, ISBN `978-0-521-42426-4`.
-/

public section

namespace PaperLib.Computability

open _root_.Computability

/-! ### Section 1: Local Polynomial-Time Combinators and Encoding Helpers -/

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

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

end LocalCombinators

private lemma getElem?_flatMap_const_ms {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const_ms hf as k j hj

private lemma encodeFinGraph_getD_entry_ms (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const_ms (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma encodeFinGraph_getD_div_mod_ms (G : SimpleGraph.FinGraph) (x : Fin (G.1 * G.1)) :
    (SimpleGraph.encodeFinGraph G).getD x.1 false =
      let _ := Classical.decRel G.2.Adj
      decide (G.2.Adj ⟨x.1 / G.1, Nat.div_lt_of_lt_mul x.2⟩
        ⟨x.1 % G.1, Nat.mod_lt x.1 (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt x.2))⟩) := by
  let i : Fin G.1 := ⟨x.1 / G.1, Nat.div_lt_of_lt_mul x.2⟩
  let j : Fin G.1 := ⟨x.1 % G.1, Nat.mod_lt x.1 (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt x.2))⟩
  have hij : i.1 * G.1 + j.1 = x.1 := by
    have hdiv := Nat.div_add_mod x.1 G.1
    rw [Nat.mul_comm] at hdiv
    exact hdiv
  simpa [i, j, hij] using encodeFinGraph_getD_entry_ms G i j

private lemma flatMap_finRange_eq_range_ms {β : Type*} (n : ℕ) (f : Fin n → List β)
    (g : ℕ → List β) (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma filter_finRange_length_eq_range {n : ℕ} (p : Fin n → Bool) (q : ℕ → Bool)
    (h : ∀ i : Fin n, p i = q i.1) :
    ((List.finRange n).filter p).length = ((List.range n).filter q).length := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.filter_map, List.length_map]
  congr 1; refine List.filter_congr fun i _ ↦ ?_; exact h i

private lemma filter_flatMap_eq_flatMap_ite {α β : Type*} (L : List α) (p : α → Bool)
    (f : α → List β) :
    (L.filter p).flatMap f = L.flatMap (fun a ↦ if p a then f a else []) := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    cases hp : p a <;> simp [hp, List.flatMap_cons, ih]

private lemma encodeUnaryNat_zero : encodeUnaryNat 0 = [false] := rfl

private lemma encodeUnaryNat_one : encodeUnaryNat 1 = [true, false] := rfl

private lemma flatMap_replicate_clause {n : ℕ} (k : ℕ) (c : TwoMinSATClause n) :
    ((List.replicate k c).flatMap clauseTokens).flatMap encodeUnaryNat =
      (List.range k).flatMap (fun _ ↦ (clauseTokens c).flatMap encodeUnaryNat) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', List.flatMap_append, List.flatMap_append, ih, List.range_succ,
      List.flatMap_append]
    simp

/-! ### Section 2: Clause Counting Helpers -/

private def countUnsat {n : ℕ} (cs : List (TwoMinSATClause n)) (τ : Fin n → Bool) : ℕ :=
  (cs.filter fun c ↦ !decide (c.Satisfies τ)).length

private lemma countUnsat_eq_numUnsatisfied {Φ : TwoMinSATInstance} (τ : Fin Φ.numVars → Bool) :
    countUnsat Φ.clauses τ = Φ.numUnsatisfied τ := by
  rw [TwoMinSATInstance.numUnsatisfied_def]; rfl

private lemma countUnsat_append {n : ℕ} (cs₁ cs₂ : List (TwoMinSATClause n))
    (τ : Fin n → Bool) :
    countUnsat (cs₁ ++ cs₂) τ = countUnsat cs₁ τ + countUnsat cs₂ τ := by
  simp [countUnsat, List.filter_append]

private lemma countUnsat_flatMap {α : Type*} {n : ℕ} (L : List α) (f : α → List (TwoMinSATClause n))
    (τ : Fin n → Bool) :
    countUnsat (L.flatMap f) τ = (L.map fun a ↦ countUnsat (f a) τ).sum := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, countUnsat_append, List.map_cons, List.sum_cons, ih]

private lemma countUnsat_replicate {n : ℕ} (k : ℕ) (c : TwoMinSATClause n) (τ : Fin n → Bool) :
    countUnsat (List.replicate k c) τ = if c.Satisfies τ then 0 else k := by
  induction k with
  | zero => simp [countUnsat]
  | succ k ih =>
    rw [List.replicate_succ]
    by_cases h : c.Satisfies τ <;> simp [countUnsat, h] at ih ⊢

/-! ### Section 3: Reduction from Independent Set to 2-MIN-SAT -/

/-- Row-major ordered edge list of `G : SimpleGraph.FinGraph`, listing all pairs `(u, v)` with
`u < v` and `G.2.Adj u v`. -/
noncomputable def graphOrderedEdges (G : SimpleGraph.FinGraph) : List (Fin G.1 × Fin G.1) :=
  let _ := Classical.decRel G.2.Adj
  ((List.finRange (G.1 * G.1)).filter fun x ↦
    decide (x.1 / G.1 < x.1 % G.1) &&
      decide (G.2.Adj ⟨x.1 / G.1, Nat.div_lt_of_lt_mul x.2⟩
        ⟨x.1 % G.1, Nat.mod_lt x.1 (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt x.2))⟩)).map
    fun x ↦
      (⟨x.1 / G.1, Nat.div_lt_of_lt_mul x.2⟩,
       ⟨x.1 % G.1, Nat.mod_lt x.1 (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt x.2))⟩)

lemma graphOrderedEdges_def (G : SimpleGraph.FinGraph) :
    graphOrderedEdges G =
      (let _ := Classical.decRel G.2.Adj
      ((List.finRange (G.1 * G.1)).filter fun x ↦
        decide (x.1 / G.1 < x.1 % G.1) &&
          decide (G.2.Adj ⟨x.1 / G.1, Nat.div_lt_of_lt_mul x.2⟩
            ⟨x.1 % G.1, Nat.mod_lt x.1 (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt x.2))⟩)).map
        fun x ↦
          (⟨x.1 / G.1, Nat.div_lt_of_lt_mul x.2⟩,
           ⟨x.1 % G.1, Nat.mod_lt x.1 (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt x.2))⟩)) := by
  rfl

/-- Membership characterization for `graphOrderedEdges`: `(u, v) ∈ graphOrderedEdges G` if and only
if `u < v` and `G.2.Adj u v`. -/
theorem mem_graphOrderedEdges_iff (G : SimpleGraph.FinGraph) (u v : Fin G.1) :
    (u, v) ∈ graphOrderedEdges G ↔ u < v ∧ G.2.Adj u v := by
  classical
  dsimp only [graphOrderedEdges]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨x, ⟨hlt, hadj⟩, heq⟩
    have hu : (⟨x.1 / G.1, Nat.div_lt_of_lt_mul x.2⟩ : Fin G.1) = u := congrArg Prod.fst heq
    have hv : (⟨x.1 % G.1, Nat.mod_lt x.1
        (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt x.2))⟩ : Fin G.1) = v := congrArg Prod.snd heq
    subst hu; subst hv
    exact ⟨hlt, hadj⟩
  · rintro ⟨hlt, hadj⟩
    have hn : 0 < G.1 := Nat.zero_lt_of_lt u.2
    have hx_lt : u.1 * G.1 + v.1 < G.1 * G.1 := by nlinarith [u.2, v.2]
    let x : Fin (G.1 * G.1) := ⟨u.1 * G.1 + v.1, hx_lt⟩
    have hdiv : x.1 / G.1 = u.1 := by
      dsimp only [x]; rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt v.2, Nat.add_zero]
    have hmod : x.1 % G.1 = v.1 := by
      dsimp only [x]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2]
    refine ⟨x, ⟨?_, ?_⟩, ?_⟩
    · rw [hdiv, hmod]; exact hlt
    · have hu_eq : (⟨x.1 / G.1, Nat.div_lt_of_lt_mul x.2⟩ : Fin G.1) = u := Fin.ext hdiv
      have hv_eq : (⟨x.1 % G.1,
          Nat.mod_lt x.1 (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt x.2))⟩ : Fin G.1) = v :=
        Fin.ext hmod
      rw [hu_eq, hv_eq]; exact hadj
    · exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)

/-- Unit-clause family `[.unit (v, true) | v ∈ Fin n]` penalizing each vertex `v` assigned `false`
with `1` unsatisfied clause. -/
def vertexUnitClauses (n : ℕ) : List (TwoMinSATClause n) :=
  (List.finRange n).map fun v ↦ .unit (v, true)

lemma vertexUnitClauses_def (n : ℕ) :
    vertexUnitClauses n = (List.finRange n).map fun v ↦ .unit (v, true) := by rfl

/-- Three-clause edge gadget for an ordered pair `(u, v)`:
`(¬u ∨ v) ∧ (u ∨ ¬v) ∧ (¬u ∨ ¬v)`. Under `(false, false)` it leaves `0` clauses unsatisfied; under
the remaining three Boolean pairs it leaves exactly `1` clause unsatisfied. -/
def edgeGadgetClauses {n : ℕ} (u v : Fin n) : List (TwoMinSATClause n) :=
  [.binary (u, false) (v, true),
   .binary (u, true) (v, false),
   .binary (u, false) (v, false)]

lemma edgeGadgetClauses_def {n : ℕ} (u v : Fin n) :
    edgeGadgetClauses u v =
      [.binary (u, false) (v, true),
       .binary (u, true) (v, false),
       .binary (u, false) (v, false)] := by rfl

/-- Polynomial-time Karp reduction mapping `I = (⟨n, G⟩, k) : IndependentSetInstance` to a
`TwoMinSATInstance` on `n` variables with unit clauses `vertexUnitClauses n`, edge gadgets
`edgeGadgetClauses u v` for `(u, v) ∈ graphOrderedEdges I.1`, and
`target := (graphOrderedEdges I.1).length + I.2`. -/
noncomputable def independentSetToTwoMinSAT (I : IndependentSetInstance) : TwoMinSATInstance :=
  let edges := graphOrderedEdges I.1
  ⟨I.1.1,
   vertexUnitClauses I.1.1 ++ edges.flatMap (fun e ↦ edgeGadgetClauses e.1 e.2),
   edges.length + I.2⟩

lemma independentSetToTwoMinSAT_def (I : IndependentSetInstance) :
    independentSetToTwoMinSAT I =
      (let edges := graphOrderedEdges I.1
      ⟨I.1.1,
       vertexUnitClauses I.1.1 ++ edges.flatMap (fun e ↦ edgeGadgetClauses e.1 e.2),
       edges.length + I.2⟩) := by rfl

@[simp, grind =]
lemma independentSetToTwoMinSAT_numVars (I : IndependentSetInstance) :
    (independentSetToTwoMinSAT I).numVars = I.1.1 := by rfl

@[simp, grind =]
lemma independentSetToTwoMinSAT_target (I : IndependentSetInstance) :
    (independentSetToTwoMinSAT I).target = (graphOrderedEdges I.1).length + I.2 := by rfl

private lemma countUnsat_vertexUnitClauses (n : ℕ) (τ : Fin n → Bool) :
    countUnsat (vertexUnitClauses n) τ =
      ((Finset.univ : Finset (Fin n)).filter fun v ↦ τ v = false).card := by
  rw [vertexUnitClauses_def, countUnsat, List.filter_map, List.length_map]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1; ext v
  simp [Function.comp_def, TwoMinSATClause.satisfies_unit]

private lemma countUnsat_edgeGadgetClauses {n : ℕ} (u v : Fin n) (τ : Fin n → Bool) :
    countUnsat (edgeGadgetClauses u v) τ = if τ u = false ∧ τ v = false then 0 else 1 := by
  rw [edgeGadgetClauses_def, countUnsat]
  cases hu : τ u <;> cases hv : τ v <;> simp [TwoMinSATClause.satisfies_binary, hu, hv]

private lemma sum_edgeGadget_add_bad {n : ℕ} (E : List (Fin n × Fin n)) (τ : Fin n → Bool) :
    (E.map fun e ↦ if τ e.1 = false ∧ τ e.2 = false then 0 else 1).sum +
      (E.filter fun e ↦ decide (τ e.1 = false) && decide (τ e.2 = false)).length =
      E.length := by
  induction E with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
    by_cases h1 : τ e.1 = false
    · by_cases h2 : τ e.2 = false
      · have htrue : (decide (τ e.1 = false) && decide (τ e.2 = false)) = true := by
          simp [h1, h2]
        rw [ite_eq_left ⟨h1, h2⟩, htrue, ite_eq_left rfl, List.length_cons]
        omega
      · have hfalse : (decide (τ e.1 = false) && decide (τ e.2 = false)) = false := by
          simp [h1, h2]
        rw [ite_eq_right (by tauto), hfalse, ite_eq_right Bool.false_ne_true]
        omega
    · have hfalse : (decide (τ e.1 = false) && decide (τ e.2 = false)) = false := by
        simp [h1]
      rw [ite_eq_right (by tauto), hfalse, ite_eq_right Bool.false_ne_true]
      omega

private lemma numUnsatisfied_independentSetToTwoMinSAT (I : IndependentSetInstance)
    (τ : Fin I.1.1 → Bool) :
    (independentSetToTwoMinSAT I).numUnsatisfied τ +
      ((graphOrderedEdges I.1).filter fun e ↦
        decide (τ e.1 = false) && decide (τ e.2 = false)).length =
      ((Finset.univ : Finset (Fin I.1.1)).filter fun v ↦ τ v = false).card +
        (graphOrderedEdges I.1).length := by
  dsimp only [independentSetToTwoMinSAT]
  rw [← countUnsat_eq_numUnsatisfied]
  rw [countUnsat_append, countUnsat_vertexUnitClauses, countUnsat_flatMap]
  have hmap :
      ((graphOrderedEdges I.1).map fun e ↦ countUnsat (edgeGadgetClauses e.1 e.2) τ) =
        ((graphOrderedEdges I.1).map fun e ↦ if τ e.1 = false ∧ τ e.2 = false then 0 else 1) :=
    List.map_congr_left fun e _ ↦ countUnsat_edgeGadgetClauses e.1 e.2 τ
  rw [hmap, Nat.add_assoc, sum_edgeGadget_add_bad]

/-- Exact soundness and completeness of `independentSetToTwoMinSAT` for all
`I : IndependentSetInstance`. -/
theorem independentSetToTwoMinSAT_mem_iff (I : IndependentSetInstance) :
    independentSetToTwoMinSAT I ∈ twoMinSATLanguage ↔ I ∈ independentSetLanguage := by
  rw [mem_twoMinSATLanguage_iff, TwoMinSATInstance.isFeasible_iff,
    mem_independentSetLanguage_iff_exists_isIndepSet_le]
  rcases I with ⟨⟨n, G⟩, k⟩
  dsimp only
  let E := graphOrderedEdges ⟨n, G⟩
  constructor
  · rintro ⟨τ, hτ⟩
    change Fin n → Bool at τ
    have hid := numUnsatisfied_independentSetToTwoMinSAT (⟨n, G⟩, k) τ
    rw [independentSetToTwoMinSAT_target] at hτ
    change _ + _ = _ + E.length at hid
    let S : Finset (Fin n) := Finset.univ.filter fun v ↦ τ v = false
    let bad := E.filter fun e ↦ decide (τ e.1 = false) && decide (τ e.2 = false)
    have hcard_le : k + bad.length ≤ S.card := by
      change (independentSetToTwoMinSAT (⟨n, G⟩, k)).numUnsatisfied τ + bad.length =
        S.card + E.length at hid
      change E.length + k ≤ (independentSetToTwoMinSAT (⟨n, G⟩, k)).numUnsatisfied τ at hτ
      omega
    let B : Finset (Fin n) := (bad.map Prod.fst).toFinset
    have hB_le : B.card ≤ bad.length :=
      (List.toFinset_card_le _).trans_eq (List.length_map _)
    let T : Finset (Fin n) := S \ B
    have hS_le : S.card ≤ T.card + B.card := by
      have hsub : S ⊆ T ∪ B := fun v hv ↦ by
        by_cases hvB : v ∈ B
        · exact Finset.mem_union_right _ hvB
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvB⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le T B)
    have hT_card : k ≤ T.card := by omega
    refine ⟨T, fun u hu v hv hne hadj ↦ ?_, hT_card⟩
    have huS : τ u = false := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2
    have hvS : τ v = false := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
    have huB : u ∉ B := (Finset.mem_sdiff.mp hu).2
    have hvB : v ∉ B := (Finset.mem_sdiff.mp hv).2
    rcases lt_or_gt_of_ne hne with huv | hvu
    · have heE : (u, v) ∈ E := (mem_graphOrderedEdges_iff ⟨n, G⟩ u v).mpr ⟨huv, hadj⟩
      have heBad : (u, v) ∈ bad := by
        simp [bad, heE, huS, hvS]
      exact huB (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(u, v), heBad, rfl⟩))
    · have heE : (v, u) ∈ E := (mem_graphOrderedEdges_iff ⟨n, G⟩ v u).mpr ⟨hvu, hadj.symm⟩
      have heBad : (v, u) ∈ bad := by
        simp [bad, heE, hvS, huS]
      exact hvB (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(v, u), heBad, rfl⟩))
  · rintro ⟨s, hs_indep, hk⟩
    classical
    let τ : Fin n → Bool := fun v ↦ decide (v ∉ s)
    have hid := numUnsatisfied_independentSetToTwoMinSAT (⟨n, G⟩, k) τ
    dsimp only [independentSetToTwoMinSAT_numVars] at τ hid
    have hS : (Finset.univ.filter fun v ↦ τ v = false) = s := by
      ext v; simp [τ]
    have hbad :
        (E.filter fun e ↦ decide (τ e.1 = false) && decide (τ e.2 = false)) = [] := by
      rw [List.filter_eq_nil_iff]
      rintro ⟨u, v⟩ he
      have ⟨hlt, hadj⟩ := (mem_graphOrderedEdges_iff ⟨n, G⟩ u v).mp he
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, τ, decide_eq_false_iff_not,
        not_not]
      intro hu hv
      exact hs_indep hu hv (ne_of_lt hlt) hadj
    change _ + _ = _ + E.length at hid
    rw [hS, hbad, List.length_nil, Nat.add_zero] at hid
    refine ⟨τ, ?_⟩
    change E.length + k ≤ (independentSetToTwoMinSAT (⟨n, G⟩, k)).numUnsatisfied τ
    omega

private def unitVertexBits (v : ℕ) : List Bool :=
  [false] ++ encodeUnaryNat v ++ [true, false, false, false]

private def edgeGadgetBits (u v : ℕ) : List Bool :=
  [true, false] ++ encodeUnaryNat u ++ [false] ++ encodeUnaryNat v ++ [true, false] ++
    ([true, false] ++ encodeUnaryNat u ++ [true, false] ++ encodeUnaryNat v ++ [false]) ++
    ([true, false] ++ encodeUnaryNat u ++ [false] ++ encodeUnaryNat v ++ [false])

private lemma flatMap_clauseTokens_unit_vertex {n : ℕ} (v : Fin n) :
    (clauseTokens (.unit (v, true))).flatMap encodeUnaryNat = unitVertexBits v.1 := by
  simp only [clauseTokens_unit, Bool.cond_true, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, encodeUnaryNat_zero, encodeUnaryNat_one, unitVertexBits, List.cons_append,
    List.nil_append]

private lemma flatMap_clauseTokens_edgeGadget {n : ℕ} (u v : Fin n) :
    ((edgeGadgetClauses u v).flatMap clauseTokens).flatMap encodeUnaryNat =
      edgeGadgetBits u.1 v.1 := by
  simp only [edgeGadgetClauses_def, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    clauseTokens_binary, Bool.cond_true, Bool.cond_false, encodeUnaryNat_zero, encodeUnaryNat_one,
    edgeGadgetBits, List.cons_append, List.nil_append, List.append_assoc]

/-- `independentSetToTwoMinSAT` is computable in deterministic polynomial time from
`encodeIndependentSet` to `encodeTwoMinSAT`. -/
theorem computableInPolyTime_independentSetToTwoMinSAT :
    ComputableInPolyTime encodeIndependentSet encodeTwoMinSAT independentSetToTwoMinSAT := by
  let enc1 := encodeProdList encodeIndependentSet unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbits : ComputableInPolyTime encodeIndependentSet (id : List Bool → List Bool)
      (fun I ↦ SimpleGraph.encodeFinGraph I.1) :=
    computableInPolyTime_graph_independentSet.comp hbits0
  have hn := computableInPolyTime_numVertices_independentSet
  have hk := computableInPolyTime_target_independentSet
  have hn2 := pmul hn hn
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun p : IndependentSetInstance × ℕ ↦ p.1.1.1) :=
    pfst.comp hn
  have hbits1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p : IndependentSetInstance × ℕ ↦ SimpleGraph.encodeFinGraph p.1.1) :=
    pfst.comp hbits
  have hdiv := pdiv psnd hn1
  have hmod := pmod psnd hn1
  have hedgeCond := (plt hdiv hmod).and (pgetD hbits1 psnd)
  have hedgeCount := hn2.count_lt hedgeCond
  have hnumVarsBits := hn.comp computableInPolyTime_encodeUnaryNat
  have htargetBits := (padd hedgeCount hk).comp computableInPolyTime_encodeUnaryNat
  have hunitVar : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p : IndependentSetInstance × ℕ ↦ encodeUnaryNat p.2) :=
    psnd.comp computableInPolyTime_encodeUnaryNat
  have hunitRow : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p : IndependentSetInstance × ℕ ↦ unitVertexBits p.2) :=
    (papp (papp (pconst [false]) hunitVar) (pconst [true, false, false, false])).of_eq fun _ ↦ rfl
  have hunitBits := hn.build_flatMap_bool hunitRow
  have heu := hdiv.comp computableInPolyTime_encodeUnaryNat
  have hev := hmod.comp computableInPolyTime_encodeUnaryNat
  have hc1 := papp (papp (papp (papp (pconst [true, false]) heu) (pconst [false])) hev)
    (pconst [true, false])
  have hc2 := papp (papp (papp (papp (pconst [true, false]) heu) (pconst [true, false])) hev)
    (pconst [false])
  have hc3 := papp (papp (papp (papp (pconst [true, false]) heu) (pconst [false])) hev)
    (pconst [false])
  have hedgeBody : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p : IndependentSetInstance × ℕ ↦ edgeGadgetBits (p.2 / p.1.1.1) (p.2 % p.1.1.1)) :=
    (papp (papp hc1 hc2) hc3).of_eq fun _ ↦ rfl
  have hedgeBits :=
    hn2.build_flatMap_bool (ComputableInPolyTime.ite hedgeCond hedgeBody (pconst []))
  refine (papp (papp (papp hnumVarsBits htargetBits) hunitBits) hedgeBits).of_encode_eq fun I ↦ ?_
  dsimp only [Function.comp_apply]
  rw [encodeTwoMinSAT_def, twoMinSATTokens_def]
  simp only [List.flatMap_cons, independentSetToTwoMinSAT_numVars, independentSetToTwoMinSAT_target]
  have hunit_eq :
      ((vertexUnitClauses I.1.1).flatMap clauseTokens).flatMap encodeUnaryNat =
        (List.range I.1.1).flatMap fun v ↦ unitVertexBits v := by
    rw [vertexUnitClauses_def, List.flatMap_map, List.flatMap_assoc]
    exact flatMap_finRange_eq_range_ms I.1.1 _ _ fun v ↦ flatMap_clauseTokens_unit_vertex v
  have hcond_eq : ∀ x : Fin (I.1.1 * I.1.1),
      (let _ := Classical.decRel I.1.2.Adj
      decide (x.1 / I.1.1 < x.1 % I.1.1) &&
        decide (I.1.2.Adj ⟨x.1 / I.1.1, Nat.div_lt_of_lt_mul x.2⟩
          ⟨x.1 % I.1.1, Nat.mod_lt x.1 (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt x.2))⟩)) =
      (decide (x.1 / I.1.1 < x.1 % I.1.1) && (SimpleGraph.encodeFinGraph I.1).getD x.1 false) :=
    fun x ↦ by rw [encodeFinGraph_getD_div_mod_ms I.1 x]
  have hcnt_eq :
      (graphOrderedEdges I.1).length =
        ((List.range (I.1.1 * I.1.1)).filter fun x ↦
          decide (x / I.1.1 < x % I.1.1) &&
            (SimpleGraph.encodeFinGraph I.1).getD x false).length := by
    rw [graphOrderedEdges_def, List.length_map]
    exact filter_finRange_length_eq_range _ _ hcond_eq
  have hedge_eq :
      (((graphOrderedEdges I.1).flatMap fun e ↦ edgeGadgetClauses e.1 e.2).flatMap
          clauseTokens).flatMap encodeUnaryNat =
        (List.range (I.1.1 * I.1.1)).flatMap fun x ↦
          if decide (x / I.1.1 < x % I.1.1) && (SimpleGraph.encodeFinGraph I.1).getD x false then
            edgeGadgetBits (x / I.1.1) (x % I.1.1)
          else [] := by
    rw [graphOrderedEdges_def, List.flatMap_map, List.flatMap_assoc, List.flatMap_assoc]
    rw [filter_flatMap_eq_flatMap_ite]
    refine flatMap_finRange_eq_range_ms (I.1.1 * I.1.1) _ _ fun x ↦ ?_
    rw [hcond_eq x]
    cases decide (x.1 / I.1.1 < x.1 % I.1.1) && (SimpleGraph.encodeFinGraph I.1).getD x.1 false
    · rfl
    · simp only [↓reduceIte]
      rw [← List.flatMap_assoc, flatMap_clauseTokens_edgeGadget]
  dsimp only [independentSetToTwoMinSAT]
  rw [List.flatMap_append, List.flatMap_append, hunit_eq, hedge_eq, ← hcnt_eq, List.append_assoc,
    List.append_assoc]

/-- Polynomial-time many-one reduction from `independentSetLanguage` to `twoMinSATLanguage`. -/
theorem polyTimeManyOneReducible_independentSet_twoMinSAT :
    PolyTimeManyOneReducible encodeIndependentSet encodeTwoMinSAT
      independentSetLanguage twoMinSATLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨independentSetToTwoMinSAT, computableInPolyTime_independentSetToTwoMinSAT,
      fun I ↦ (independentSetToTwoMinSAT_mem_iff I).symm⟩

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `twoMinSATLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_twoMinSAT :
    PolyTimeManyOneReducible encodeThreeSAT encodeTwoMinSAT
      threeSATLanguage twoMinSATLanguage :=
  polyTimeManyOneReducible_threeSAT_independentSet.trans
    polyTimeManyOneReducible_independentSet_twoMinSAT

/-- `twoMinSATLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeTwoMinSAT`. -/
theorem twoMinSATLanguage_isNPHard : IsNPHard encodeTwoMinSAT twoMinSATLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_twoMinSAT

/-- `twoMinSATLanguage` is unconditionally $\mathrm{NP}$-complete under `encodeTwoMinSAT`. -/
theorem twoMinSATLanguage_isNPComplete : IsNPComplete encodeTwoMinSAT twoMinSATLanguage :=
  IsNPComplete.of_threeSAT_reducible twoMinSATLanguage_inNP
    polyTimeManyOneReducible_threeSAT_twoMinSAT

/-- Cook–Karp $\mathrm{P} = \mathrm{NP}$ collapse criterion for 2-MIN-SAT: `twoMinSATLanguage`
belongs to `InP encodeTwoMinSAT` if and only if `InP encodeTwoMinSAT` and `InNP encodeTwoMinSAT`
coincide on all decision languages over `TwoMinSATInstance`. -/
theorem inP_twoMinSATLanguage_iff_eq :
    InP encodeTwoMinSAT twoMinSATLanguage ↔
      {S : Set TwoMinSATInstance | InP encodeTwoMinSAT S} =
        {S : Set TwoMinSATInstance | InNP encodeTwoMinSAT S} :=
  twoMinSATLanguage_isNPComplete.inP_iff_eq

/-! ### Section 4: Reduction from 2-MIN-SAT to Symmetric 2-MIN-SAT -/

namespace TwoMinSATClause

/-- Lifts a 2-MIN-SAT clause over `n` variables to `n + 1` variables via `Fin.castSucc`, leaving
the fresh variable `Fin.last n` unused. -/
def lift {n : ℕ} : TwoMinSATClause n → TwoMinSATClause (n + 1)
  | .unit l => .unit (l.1.castSucc, l.2)
  | .binary l₁ l₂ => .binary (l₁.1.castSucc, l₁.2) (l₂.1.castSucc, l₂.2)

lemma lift_def {n : ℕ} (c : TwoMinSATClause n) :
    c.lift =
      (match c with
      | .unit l => .unit (l.1.castSucc, l.2)
      | .binary l₁ l₂ => .binary (l₁.1.castSucc, l₁.2) (l₂.1.castSucc, l₂.2)) := by
  cases c <;> rfl

@[simp, grind =]
lemma lift_unit {n : ℕ} (l : MinSATLiteral n) :
    (TwoMinSATClause.unit l).lift = TwoMinSATClause.unit (l.1.castSucc, l.2) := by rfl

@[simp, grind =]
lemma lift_binary {n : ℕ} (l₁ l₂ : MinSATLiteral n) :
    (TwoMinSATClause.binary l₁ l₂).lift =
      TwoMinSATClause.binary (l₁.1.castSucc, l₁.2) (l₂.1.castSucc, l₂.2) := by rfl

/-- Satisfaction of a lifted clause under `τ' : Fin (n + 1) → Bool` coincides with satisfaction
of the original clause under `τ' ∘ Fin.castSucc`. -/
@[simp, grind =]
theorem satisfies_lift {n : ℕ} (c : TwoMinSATClause n) (τ' : Fin (n + 1) → Bool) :
    c.lift.Satisfies τ' ↔ c.Satisfies (τ' ∘ Fin.castSucc) := by
  cases c <;> simp

/-- Lifting a clause via `Fin.castSucc` preserves its 5-token representation identically. -/
@[simp, grind =]
theorem clauseTokens_lift {n : ℕ} (c : TwoMinSATClause n) :
    clauseTokens c.lift = clauseTokens c := by
  cases c <;> simp

end TwoMinSATClause

/-- Polynomial-time Karp reduction from `twoMinSATLanguage` to `symmTwoMinSATLanguage`.
Given `Φ : TwoMinSATInstance`, introduces one fresh variable `y := Fin.last Φ.numVars`, lifts all
clauses of `Φ` via `TwoMinSATClause.lift`, appends `a := (2 * Φ.target - Φ.clauses.length) + 1`
tautology clauses `(y ∨ ¬y)` and `c := (Φ.clauses.length - 2 * Φ.target) + 1` unit clauses `(y)`,
and sets `target := Φ.target + c`. -/
def twoMinSATToSymmTwoMinSAT (Φ : TwoMinSATInstance) : TwoMinSATInstance :=
  let y : Fin (Φ.numVars + 1) := Fin.last Φ.numVars
  let a : ℕ := (2 * Φ.target - Φ.clauses.length) + 1
  let c : ℕ := (Φ.clauses.length - 2 * Φ.target) + 1
  ⟨Φ.numVars + 1,
   Φ.clauses.map TwoMinSATClause.lift ++
     List.replicate a (.binary (y, true) (y, false)) ++
     List.replicate c (.unit (y, true)),
   Φ.target + c⟩

lemma twoMinSATToSymmTwoMinSAT_def (Φ : TwoMinSATInstance) :
    twoMinSATToSymmTwoMinSAT Φ =
      (let y : Fin (Φ.numVars + 1) := Fin.last Φ.numVars
      let a : ℕ := (2 * Φ.target - Φ.clauses.length) + 1
      let c : ℕ := (Φ.clauses.length - 2 * Φ.target) + 1
      ⟨Φ.numVars + 1,
       Φ.clauses.map TwoMinSATClause.lift ++
         List.replicate a (.binary (y, true) (y, false)) ++
         List.replicate c (.unit (y, true)),
       Φ.target + c⟩) := by rfl

@[simp, grind =]
lemma twoMinSATToSymmTwoMinSAT_numVars (Φ : TwoMinSATInstance) :
    (twoMinSATToSymmTwoMinSAT Φ).numVars = Φ.numVars + 1 := by rfl

@[simp, grind =]
lemma twoMinSATToSymmTwoMinSAT_target (Φ : TwoMinSATInstance) :
    (twoMinSATToSymmTwoMinSAT Φ).target =
      Φ.target + ((Φ.clauses.length - 2 * Φ.target) + 1) := by rfl

/-- The target of `twoMinSATToSymmTwoMinSAT Φ` is strictly positive for every `Φ`. -/
theorem zero_lt_target_twoMinSATToSymmTwoMinSAT (Φ : TwoMinSATInstance) :
    0 < (twoMinSATToSymmTwoMinSAT Φ).target := by
  dsimp only [twoMinSATToSymmTwoMinSAT]; omega

/-- The symmetric clause-count invariant `2 * target' = clauses'.length` holds unconditionally for
`twoMinSATToSymmTwoMinSAT Φ` on every `Φ : TwoMinSATInstance`. -/
theorem two_mul_target_twoMinSATToSymmTwoMinSAT (Φ : TwoMinSATInstance) :
    2 * (twoMinSATToSymmTwoMinSAT Φ).target = (twoMinSATToSymmTwoMinSAT Φ).clauses.length := by
  simp only [twoMinSATToSymmTwoMinSAT, List.length_append, List.length_map, List.length_replicate]
  omega

private lemma countUnsat_map_lift (Φ : TwoMinSATInstance) (τ' : Fin (Φ.numVars + 1) → Bool) :
    countUnsat (Φ.clauses.map TwoMinSATClause.lift) τ' =
      Φ.numUnsatisfied (τ' ∘ Fin.castSucc) := by
  rw [countUnsat, List.filter_map, List.length_map, TwoMinSATInstance.numUnsatisfied_def]
  congr 1; refine List.filter_congr fun cl _ ↦ ?_
  simp [Function.comp_def]

private lemma satisfies_taut_y {n : ℕ} (y : Fin n) (τ' : Fin n → Bool) :
    (TwoMinSATClause.binary (y, true) (y, false)).Satisfies τ' := by
  rw [TwoMinSATClause.satisfies_binary]
  cases τ' y <;> simp

/-- Exact soundness and completeness of `twoMinSATToSymmTwoMinSAT` for every
`Φ : TwoMinSATInstance`. -/
theorem twoMinSATToSymmTwoMinSAT_mem_iff (Φ : TwoMinSATInstance) :
    twoMinSATToSymmTwoMinSAT Φ ∈ symmTwoMinSATLanguage ↔ Φ ∈ twoMinSATLanguage := by
  rw [mem_symmTwoMinSATLanguage_iff, mem_twoMinSATLanguage_iff, TwoMinSATInstance.isFeasible_iff,
    TwoMinSATInstance.isFeasible_iff]
  have hpos := zero_lt_target_twoMinSATToSymmTwoMinSAT Φ
  have hlen := two_mul_target_twoMinSATToSymmTwoMinSAT Φ
  let y : Fin (Φ.numVars + 1) := Fin.last Φ.numVars
  let c : ℕ := (Φ.clauses.length - 2 * Φ.target) + 1
  have hcount : ∀ τ' : Fin (Φ.numVars + 1) → Bool,
      (twoMinSATToSymmTwoMinSAT Φ).numUnsatisfied τ' =
        Φ.numUnsatisfied (τ' ∘ Fin.castSucc) + (if τ' y = true then 0 else c) := fun τ' ↦ by
    dsimp only [twoMinSATToSymmTwoMinSAT]
    rw [← countUnsat_eq_numUnsatisfied]
    rw [countUnsat_append, countUnsat_append, countUnsat_map_lift, countUnsat_replicate,
      countUnsat_replicate, ite_eq_left (satisfies_taut_y y τ')]
    simp only [TwoMinSATClause.satisfies_unit, Nat.add_zero]
    rfl
  constructor
  · rintro ⟨_, _, τ', hτ'⟩
    let τ₁ : Fin (Φ.numVars + 1) → Bool := τ'
    refine ⟨τ₁ ∘ Fin.castSucc, ?_⟩
    have hc := hcount τ₁
    change (twoMinSATToSymmTwoMinSAT Φ).target ≤
      (twoMinSATToSymmTwoMinSAT Φ).numUnsatisfied τ₁ at hτ'
    rw [hc, twoMinSATToSymmTwoMinSAT_target] at hτ'
    by_cases hy : τ₁ y = true <;> simp [hy] at hτ' <;> omega
  · rintro ⟨τ, hτ⟩
    refine ⟨hpos, hlen, ?_⟩
    let τ' : Fin (Φ.numVars + 1) → Bool := fun i ↦
      if hi : i.1 < Φ.numVars then τ ⟨i.1, hi⟩ else false
    have hcomp : τ' ∘ Fin.castSucc = τ := funext fun v ↦ by
      simp [τ', v.2]
    have hy : τ' y = false := by simp [τ', y]
    refine ⟨τ', ?_⟩
    have hc := hcount τ'
    rw [hcomp, hy] at hc
    rw [twoMinSATToSymmTwoMinSAT_target]
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    omega

private def tautYBits (n : ℕ) : List Bool :=
  [true, false] ++ encodeUnaryNat n ++ [true, false] ++ encodeUnaryNat n ++ [false]

private def unitYBits (n : ℕ) : List Bool :=
  [false] ++ encodeUnaryNat n ++ [true, false, false, false]

private lemma flatMap_clauseTokens_tautY (n : ℕ) :
    (clauseTokens (TwoMinSATClause.binary (Fin.last n, true) (Fin.last n, false))).flatMap
        encodeUnaryNat = tautYBits n := by
  simp only [clauseTokens_binary, Fin.val_last, Bool.cond_true, Bool.cond_false, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, encodeUnaryNat_zero, encodeUnaryNat_one, tautYBits,
    List.cons_append, List.nil_append, List.append_assoc]

private lemma flatMap_clauseTokens_unitY (n : ℕ) :
    (clauseTokens (TwoMinSATClause.unit (Fin.last n, true))).flatMap encodeUnaryNat =
      unitYBits n := by
  simp only [clauseTokens_unit, Fin.val_last, Bool.cond_true, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, encodeUnaryNat_zero, encodeUnaryNat_one, unitYBits, List.cons_append,
    List.nil_append]

/-- `twoMinSATToSymmTwoMinSAT` is computable in deterministic polynomial time from
`encodeTwoMinSAT` to `encodeTwoMinSAT`. -/
theorem computableInPolyTime_twoMinSATToSymmTwoMinSAT :
    ComputableInPolyTime encodeTwoMinSAT encodeTwoMinSAT twoMinSATToSymmTwoMinSAT := by
  let enc1 := encodeProdList encodeTwoMinSAT unaryUnit
  have hn := computableInPolyTime_numVars_twoMinSAT
  have ht := computableInPolyTime_target_twoMinSAT
  have hm := computableInPolyTime_numClauses_twoMinSAT
  have h2t := pmul (pconst 2) ht
  have ha := (psub h2t hm).comp computableInPolyTime_succ_unary
  have hc := (psub hm h2t).comp computableInPolyTime_succ_unary
  have hn1Bits := (hn.comp computableInPolyTime_succ_unary).comp computableInPolyTime_encodeUnaryNat
  have ht1Bits := (padd ht hc).comp computableInPolyTime_encodeUnaryNat
  let boolBit (f : TwoMinSATInstance × ℕ → Bool)
      (hf : ComputableInPolyTime enc1 encodeBool f) :
      ComputableInPolyTime enc1 (id : List Bool → List Bool)
        (fun p ↦ encodeUnaryNat (cond (f p) 1 0)) :=
    (ComputableInPolyTime.ite hf
      (pconst (eb := (id : List Bool → List Bool)) [true, false])
      (pconst (eb := (id : List Bool → List Bool)) [false])).of_eq fun p ↦ by
      cases f p <;> rfl
  have hb := boolBit (fun p ↦ p.1.clauseIsBinary p.2)
    computableInPolyTime_clauseIsBinary_twoMinSAT
  have hv1 := computableInPolyTime_clauseLit1Var_twoMinSAT.comp computableInPolyTime_encodeUnaryNat
  have hp1 := boolBit (fun p ↦ p.1.clauseLit1Pol p.2)
    computableInPolyTime_clauseLit1Pol_twoMinSAT
  have hv2 := computableInPolyTime_clauseLit2Var_twoMinSAT.comp computableInPolyTime_encodeUnaryNat
  have hp2 := boolBit (fun p ↦ p.1.clauseLit2Pol p.2)
    computableInPolyTime_clauseLit2Pol_twoMinSAT
  have hclauseBody := papp (papp (papp (papp hb hv1) hp1) hv2) hp2
  have horigBits := hm.build_flatMap_bool hclauseBody
  have hnEnc1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p : TwoMinSATInstance × ℕ ↦ encodeUnaryNat p.1.numVars) :=
    (pfst.comp hn).comp computableInPolyTime_encodeUnaryNat
  have htautBody : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p : TwoMinSATInstance × ℕ ↦ tautYBits p.1.numVars) :=
    (papp (papp (papp (papp (pconst [true, false]) hnEnc1) (pconst [true, false])) hnEnc1)
      (pconst [false])).of_eq fun _ ↦ rfl
  have htautBits := ha.build_flatMap_bool htautBody
  have hunitBody : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p : TwoMinSATInstance × ℕ ↦ unitYBits p.1.numVars) :=
    (papp (papp (pconst [false]) hnEnc1) (pconst [true, false, false, false])).of_eq fun _ ↦ rfl
  have hunitBits := hc.build_flatMap_bool hunitBody
  refine (papp (papp (papp (papp hn1Bits ht1Bits) horigBits) htautBits) hunitBits).of_encode_eq
    fun Φ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [encodeTwoMinSAT_def, twoMinSATTokens_def]
  simp only [List.flatMap_cons, twoMinSATToSymmTwoMinSAT_numVars, twoMinSATToSymmTwoMinSAT_target]
  have horig_eq :
      (((Φ.clauses.map TwoMinSATClause.lift).flatMap clauseTokens).flatMap encodeUnaryNat) =
        (List.range Φ.clauses.length).flatMap fun j ↦
          encodeUnaryNat (cond (Φ.clauseIsBinary j) 1 0) ++
            encodeUnaryNat (Φ.clauseLit1Var j) ++
            encodeUnaryNat (cond (Φ.clauseLit1Pol j) 1 0) ++
            encodeUnaryNat (Φ.clauseLit2Var j) ++
            encodeUnaryNat (cond (Φ.clauseLit2Pol j) 1 0) := by
    have hmapLift : (Φ.clauses.map TwoMinSATClause.lift).flatMap clauseTokens =
        Φ.clauses.flatMap clauseTokens := by
      rw [List.flatMap_map]
      exact List.flatMap_congr fun cl _ ↦ TwoMinSATClause.clauseTokens_lift cl
    have hfinClauses : Φ.clauses =
        (List.finRange Φ.clauses.length).map fun j ↦ Φ.clauses[j.1]'j.2 :=
      List.ext_getElem (by simp) fun i hi _ ↦ by simp
    conv_lhs => rw [hmapLift, hfinClauses, List.flatMap_map, List.flatMap_assoc]
    refine flatMap_finRange_eq_range_ms Φ.clauses.length _ _ fun j ↦ ?_
    simp only [TwoMinSATInstance.clauseIsBinary_of_lt j.2,
      TwoMinSATInstance.clauseLit1Var_of_lt j.2, TwoMinSATInstance.clauseLit1Pol_of_lt j.2,
      TwoMinSATInstance.clauseLit2Var_of_lt j.2, TwoMinSATInstance.clauseLit2Pol_of_lt j.2]
    cases Φ.clauses[j.1]'j.2 <;> simp [List.append_assoc]
  have htaut_eq :
      ((List.replicate ((2 * Φ.target - Φ.clauses.length) + 1)
          (TwoMinSATClause.binary (Fin.last Φ.numVars, true) (Fin.last Φ.numVars, false))).flatMap
          clauseTokens).flatMap encodeUnaryNat =
        (List.range ((2 * Φ.target - Φ.clauses.length) + 1)).flatMap fun _ ↦
          tautYBits Φ.numVars := by
    rw [flatMap_replicate_clause, flatMap_clauseTokens_tautY]
  have hunit_eq :
      ((List.replicate ((Φ.clauses.length - 2 * Φ.target) + 1)
          (TwoMinSATClause.unit (Fin.last Φ.numVars, true))).flatMap clauseTokens).flatMap
          encodeUnaryNat =
        (List.range ((Φ.clauses.length - 2 * Φ.target) + 1)).flatMap fun _ ↦
          unitYBits Φ.numVars := by
    rw [flatMap_replicate_clause, flatMap_clauseTokens_unitY]
  dsimp only [twoMinSATToSymmTwoMinSAT]
  rw [List.flatMap_append, List.flatMap_append, List.flatMap_append, List.flatMap_append,
    horig_eq, htaut_eq, hunit_eq, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]

/-- Polynomial-time many-one reduction from `twoMinSATLanguage` to `symmTwoMinSATLanguage`. -/
theorem polyTimeManyOneReducible_twoMinSAT_symmTwoMinSAT :
    PolyTimeManyOneReducible encodeTwoMinSAT encodeTwoMinSAT
      twoMinSATLanguage symmTwoMinSATLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨twoMinSATToSymmTwoMinSAT, computableInPolyTime_twoMinSATToSymmTwoMinSAT,
      fun Φ ↦ (twoMinSATToSymmTwoMinSAT_mem_iff Φ).symm⟩

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `symmTwoMinSATLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_symmTwoMinSAT :
    PolyTimeManyOneReducible encodeThreeSAT encodeTwoMinSAT
      threeSATLanguage symmTwoMinSATLanguage :=
  polyTimeManyOneReducible_threeSAT_twoMinSAT.trans
    polyTimeManyOneReducible_twoMinSAT_symmTwoMinSAT

/-- `symmTwoMinSATLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeTwoMinSAT`. -/
theorem symmTwoMinSATLanguage_isNPHard : IsNPHard encodeTwoMinSAT symmTwoMinSATLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_symmTwoMinSAT

/-- `symmTwoMinSATLanguage` is unconditionally $\mathrm{NP}$-complete under `encodeTwoMinSAT`. -/
theorem symmTwoMinSATLanguage_isNPComplete : IsNPComplete encodeTwoMinSAT symmTwoMinSATLanguage :=
  IsNPComplete.of_threeSAT_reducible symmTwoMinSATLanguage_inNP
    polyTimeManyOneReducible_threeSAT_symmTwoMinSAT

/-- Cook–Karp $\mathrm{P} = \mathrm{NP}$ collapse criterion for symmetric 2-MIN-SAT:
`symmTwoMinSATLanguage` belongs to `InP encodeTwoMinSAT` if and only if `InP encodeTwoMinSAT` and
`InNP encodeTwoMinSAT` coincide on all decision languages over `TwoMinSATInstance`. -/
theorem inP_symmTwoMinSATLanguage_iff_eq :
    InP encodeTwoMinSAT symmTwoMinSATLanguage ↔
      {S : Set TwoMinSATInstance | InP encodeTwoMinSAT S} =
        {S : Set TwoMinSATInstance | InNP encodeTwoMinSAT S} :=
  symmTwoMinSATLanguage_isNPComplete.inP_iff_eq

/-! ### Section 5: Non-Vacuity, Reduction Witnesses, and Padding Sharpness -/

/-- Concrete positive reduction witness: `independentSetToTwoMinSAT yesWitnessIndependentSet`
belongs to `twoMinSATLanguage`. -/
theorem independentSetToTwoMinSAT_yesWitness_mem :
    independentSetToTwoMinSAT yesWitnessIndependentSet ∈ twoMinSATLanguage :=
  (independentSetToTwoMinSAT_mem_iff yesWitnessIndependentSet).mpr yesWitnessIndependentSet_mem

/-- Concrete negative reduction witness: `independentSetToTwoMinSAT noWitnessIndependentSet`
does not belong to `twoMinSATLanguage`. -/
theorem independentSetToTwoMinSAT_noWitness_not_mem :
    independentSetToTwoMinSAT noWitnessIndependentSet ∉ twoMinSATLanguage :=
  fun h ↦
    noWitnessIndependentSet_not_mem
      ((independentSetToTwoMinSAT_mem_iff noWitnessIndependentSet).mp h)

/-- Concrete positive reduction witness: `twoMinSATToSymmTwoMinSAT yesWitnessTwoMinSAT`
belongs to `symmTwoMinSATLanguage`. -/
theorem twoMinSATToSymmTwoMinSAT_yesWitness_mem :
    twoMinSATToSymmTwoMinSAT yesWitnessTwoMinSAT ∈ symmTwoMinSATLanguage :=
  (twoMinSATToSymmTwoMinSAT_mem_iff yesWitnessTwoMinSAT).mpr yesWitnessTwoMinSAT_mem

/-- Concrete negative reduction witness: `twoMinSATToSymmTwoMinSAT noWitnessTwoMinSAT`
does not belong to `symmTwoMinSATLanguage`. -/
theorem twoMinSATToSymmTwoMinSAT_noWitness_not_mem :
    twoMinSATToSymmTwoMinSAT noWitnessTwoMinSAT ∉ symmTwoMinSATLanguage :=
  fun h ↦
    noWitnessTwoMinSAT_not_mem ((twoMinSATToSymmTwoMinSAT_mem_iff noWitnessTwoMinSAT).mp h)

/-- Degenerate 2-MIN-SAT instance with `target > clauses.length` (`1` unit clause, target `3`),
illustrating the asymmetric padding branch `2 * target > clauses.length`. -/
def degenerateWitnessTwoMinSAT : TwoMinSATInstance :=
  ⟨1, [.unit (⟨0, by omega⟩, true)], 3⟩

lemma degenerateWitnessTwoMinSAT_def :
    degenerateWitnessTwoMinSAT = ⟨1, [.unit (⟨0, by omega⟩, true)], 3⟩ := by rfl

/-- `degenerateWitnessTwoMinSAT` satisfies `clauses.length < target`, is infeasible, and its image
under `twoMinSATToSymmTwoMinSAT` preserves infeasibility while satisfying both symmetric bounds
`0 < target'` and `2 * target' = clauses'.length`. -/
theorem degenerateWitnessTwoMinSAT_spec :
    degenerateWitnessTwoMinSAT.clauses.length < degenerateWitnessTwoMinSAT.target ∧
      degenerateWitnessTwoMinSAT ∉ twoMinSATLanguage ∧
      0 < (twoMinSATToSymmTwoMinSAT degenerateWitnessTwoMinSAT).target ∧
      2 * (twoMinSATToSymmTwoMinSAT degenerateWitnessTwoMinSAT).target =
        (twoMinSATToSymmTwoMinSAT degenerateWitnessTwoMinSAT).clauses.length ∧
      twoMinSATToSymmTwoMinSAT degenerateWitnessTwoMinSAT ∉ symmTwoMinSATLanguage := by
  have hnot : degenerateWitnessTwoMinSAT ∉ twoMinSATLanguage := by
    rw [mem_twoMinSATLanguage_iff, TwoMinSATInstance.isFeasible_iff]
    rintro ⟨τ, hτ⟩
    have hle := degenerateWitnessTwoMinSAT.numUnsatisfied_le_length τ
    dsimp only [degenerateWitnessTwoMinSAT] at hle hτ
    simp only [List.length_cons, List.length_nil] at hle
    omega
  exact ⟨by decide, hnot, zero_lt_target_twoMinSATToSymmTwoMinSAT _,
    two_mul_target_twoMinSATToSymmTwoMinSAT _,
    fun h ↦ hnot ((twoMinSATToSymmTwoMinSAT_mem_iff _).mp h)⟩

/-- Boundary 2-MIN-SAT instance with `target = 0` and `2 * target < clauses.length` (`1` unit
clause, target `0`), illustrating the opposite padding branch `clauses.length > 2 * target`. -/
def zeroTargetWitnessTwoMinSAT : TwoMinSATInstance :=
  ⟨1, [.unit (⟨0, by omega⟩, true)], 0⟩

lemma zeroTargetWitnessTwoMinSAT_def :
    zeroTargetWitnessTwoMinSAT = ⟨1, [.unit (⟨0, by omega⟩, true)], 0⟩ := by rfl

/-- `zeroTargetWitnessTwoMinSAT` satisfies `2 * target < clauses.length`, belongs to
`twoMinSATLanguage` (though not `symmTwoMinSATLanguage`), and its image under
`twoMinSATToSymmTwoMinSAT` belongs to `symmTwoMinSATLanguage`. -/
theorem zeroTargetWitnessTwoMinSAT_spec :
    2 * zeroTargetWitnessTwoMinSAT.target < zeroTargetWitnessTwoMinSAT.clauses.length ∧
      zeroTargetWitnessTwoMinSAT ∈ twoMinSATLanguage ∧
      zeroTargetWitnessTwoMinSAT ∉ symmTwoMinSATLanguage ∧
      twoMinSATToSymmTwoMinSAT zeroTargetWitnessTwoMinSAT ∈ symmTwoMinSATLanguage := by
  have hmem : zeroTargetWitnessTwoMinSAT ∈ twoMinSATLanguage := by
    rw [mem_twoMinSATLanguage_iff, TwoMinSATInstance.isFeasible_iff]
    exact ⟨fun _ ↦ false, Nat.zero_le _⟩
  exact ⟨by decide, hmem, fun h ↦ by
    rw [mem_symmTwoMinSATLanguage_iff] at h
    simp [zeroTargetWitnessTwoMinSAT] at h,
    (twoMinSATToSymmTwoMinSAT_mem_iff _).mpr hmem⟩

end PaperLib.Computability
