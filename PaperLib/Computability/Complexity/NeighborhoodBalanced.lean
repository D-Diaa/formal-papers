module

public import PaperLib.Combinatorics.SimpleGraph.NeighborhoodBalanced.Basic
public import PaperLib.Computability.Complexity.ThreeSAT

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Neighborhood Balanced Coloring: $\mathrm{NP}$-Membership and $\mathrm{NP}$-Completeness

Formalizes the Neighborhood Balanced Coloring decision language (`Computability.nbcLanguage`) over
`SimpleGraph.FinGraph` and `SimpleGraph.encodeFinGraph`, proves its membership in
`Computability.InNP`, constructs the polynomial-time Karp reduction `Computability.threeSATToNBC`
from canonical 3-SAT (`Computability.threeSATLanguage`), and deduces unconditional
$\mathrm{NP}$-hardness, $\mathrm{NP}$-completeness, and the $\mathrm{P} = \mathrm{NP}$ collapse
criterion under standard Lean axioms.

## Main declarations

- **Language & non-vacuity witnesses**: `Computability.nbcLanguage`,
  `Computability.nbcLanguage_def`, `Computability.mem_nbcLanguage_iff`,
  `Computability.c4FinGraph`, `Computability.k3FinGraph`,
  `Computability.c4FinGraph_mem_nbcLanguage`, `Computability.k3FinGraph_not_mem_nbcLanguage`,
  `Computability.exists_mem_and_not_mem_nbcLanguage`.
- **$\mathrm{NP}$ membership**: `Computability.nbcLanguage_inNP`.
- **Karp reduction & $\mathrm{NP}$-completeness**: `Computability.threeSATToNBCDirAdj`,
  `Computability.threeSATToNBCDirAdj_def`, `Computability.threeSATToNBC`,
  `Computability.threeSATToNBC_def`, `Computability.threeSATToNBC_mem_iff`,
  `Computability.computableInPolyTime_threeSATToNBC`,
  `Computability.polyTimeManyOneReducible_threeSAT_nbc`,
  `Computability.nbcLanguage_isNPHard`, `Computability.nbcLanguage_isNPComplete`,
  `Computability.inP_nbcLanguage_iff_eq`, `Computability.threeSATToNBC_satWitness_mem`,
  `Computability.threeSATToNBC_unsatWitness_not_mem`.
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Neighborhood Balanced Coloring Language and Non-Vacuity Witnesses -/

/-- The canonical Neighborhood Balanced Coloring decision language over `SimpleGraph.FinGraph`:
finite simple graphs `I = ⟨n, G⟩` admitting a neighborhood balanced two-coloring
(`PaperLib.SimpleGraph.AdmitsNBC G`). -/
def nbcLanguage : Set SimpleGraph.FinGraph := {I | PaperLib.SimpleGraph.AdmitsNBC I.2}

/-- Definitional unfolding of `Computability.nbcLanguage`. -/
lemma nbcLanguage_def :
    nbcLanguage = {I : SimpleGraph.FinGraph | PaperLib.SimpleGraph.AdmitsNBC I.2} := rfl

/-- Membership characterization for `Computability.nbcLanguage`. -/
@[simp, grind =]
lemma mem_nbcLanguage_iff {I : SimpleGraph.FinGraph} :
    I ∈ nbcLanguage ↔ PaperLib.SimpleGraph.AdmitsNBC I.2 := Iff.rfl

/-- Concrete positive NBC witness: the 4-cycle $C_4 = \langle 4, C_4 \rangle$. -/
def c4FinGraph : SimpleGraph.FinGraph := ⟨4, SimpleGraph.cycleGraph 4⟩

/-- Concrete negative NBC witness: the triangle $K_3 = \langle 3, \top \rangle$. -/
def k3FinGraph : SimpleGraph.FinGraph := ⟨3, ⊤⟩

/-- `c4FinGraph` belongs to `nbcLanguage`. -/
theorem c4FinGraph_mem_nbcLanguage : c4FinGraph ∈ nbcLanguage :=
  PaperLib.SimpleGraph.admitsNBC_cycleGraph_four

/-- `k3FinGraph` does not belong to `nbcLanguage`. -/
theorem k3FinGraph_not_mem_nbcLanguage : k3FinGraph ∉ nbcLanguage :=
  PaperLib.SimpleGraph.not_admitsNBC_top_fin_three

/-- Non-vacuity: `nbcLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_nbcLanguage :
    ∃ I₁ I₂ : SimpleGraph.FinGraph, I₁ ∈ nbcLanguage ∧ I₂ ∉ nbcLanguage :=
  ⟨c4FinGraph, k3FinGraph, c4FinGraph_mem_nbcLanguage, k3FinGraph_not_mem_nbcLanguage⟩

/-! ### Section 2: Local `ArrayMachine` Combinators and Encoding Helpers -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) (hg :
    ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) (hg :
    ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) (hg :
    ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) (hg :
    ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) (hg :
    ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) (hg :
    ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea encodeBool
      (fun x ↦ decide (f x ≤ g x)) := (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) (hg :
    ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea encodeBool
      (fun x ↦ decide (f x < g x)) := (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) (hg :
    ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea encodeBool
      (fun x ↦ decide (f x = g x)) := (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea encodeBool
      (fun x ↦ (f x).getD (g x) false) := (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]; simp [i.2, j.2]

private lemma encodeFinGraph_getElem (I : SimpleGraph.FinGraph) (i j : Fin I.1) :
    (SimpleGraph.encodeFinGraph I)[i.1 * I.1 + j.1]'(by
        rw [SimpleGraph.length_encodeFinGraph]; nlinarith [i.2, j.2]) =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj i j) := by
  have hk : i.1 * I.1 + j.1 < (SimpleGraph.encodeFinGraph I).length := by
    rw [SimpleGraph.length_encodeFinGraph]; nlinarith [i.2, j.2]
  rw [← encodeFinGraph_getD_entry I i j, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk, Option.getD_some]

private lemma count_range_finset_filter (n : ℕ) (p : Fin n → Bool) :
    ((List.range n).filter (fun u ↦ if h : u < n then p ⟨u, h⟩ else false)).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
  have hlen : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)]; congr 1; ext x; simp
  rw [← hlen, show List.range n = (List.finRange n).map Fin.val from
    List.ext_getElem (by simp) fun i _ _ ↦ by simp, List.filter_map, List.length_map]
  congr 1; exact List.filter_congr fun u _ ↦ by simp [u.2]

/-! ### Section 3: $\mathrm{NP}$ Membership of Neighborhood Balanced Coloring -/

private lemma count_range_neighbor_eq (I : SimpleGraph.FinGraph) (v : Fin I.1)
    (w : List Bool) (b : Bool) : ((List.range I.1).filter (fun u ↦
      (SimpleGraph.encodeFinGraph I).getD (v.1 * I.1 + u) false &&
        (if b then w.getD u false else !(w.getD u false)))).length =
      PaperLib.SimpleGraph.colorNeighborCount I.2 (fun u ↦ w.getD u.1 false) b v := by
  classical
  let p : Fin I.1 → Bool := fun u ↦ decide (I.2.Adj v u) && decide (w.getD u.1 false = b)
  have hflt : (List.range I.1).filter (fun u ↦ (SimpleGraph.encodeFinGraph I).getD
        (v.1 * I.1 + u) false && (if b then w.getD u false else !(w.getD u false))) =
      (List.range I.1).filter (fun u ↦ if h : u < I.1 then p ⟨u, h⟩ else false) := by
    refine List.filter_congr fun u hu ↦ ?_; have hlt : u < I.1 := List.mem_range.mp hu
    simp only [hlt, ↓reduceDIte, p, encodeFinGraph_getD_entry I v ⟨u, hlt⟩]
    cases b <;> cases w.getD u false <;> simp
  rw [hflt, count_range_finset_filter, PaperLib.SimpleGraph.colorNeighborCount_eq_card_filter]
  congr 1; ext u; simp [p, SimpleGraph.mem_neighborFinset]

/-- Neighborhood Balanced Coloring belongs to `InNP SimpleGraph.encodeFinGraph`. -/
theorem nbcLanguage_inNP : InNP SimpleGraph.encodeFinGraph nbcLanguage := by
  let enc := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  let encV := encodeProdList enc unaryUnit; let encVU := encodeProdList encV unaryUnit
  have hG : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : SimpleGraph.FinGraph × List Bool ↦ SimpleGraph.encodeFinGraph p.1) :=
    pfst.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : SimpleGraph.FinGraph × List Bool ↦ p.2) := psnd
  have hN : ComputableInPolyTime enc unaryUnit (fun p : SimpleGraph.FinGraph × List Bool ↦ p.1.1) :=
    ((pfst.comp (computableInPolyTime_length SimpleGraph.encodeFinGraph)).comp
      computableInPolyTime_isqrt_unary).of_eq fun p ↦ by
        dsimp only [Function.comp_apply]; rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]
  have hlenCheck := ple hN (hw.comp (computableInPolyTime_length (id : List Bool → List Bool)))
  have hGVU : ComputableInPolyTime encVU (id : List Bool → List Bool)
      (fun r : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ ↦
        SimpleGraph.encodeFinGraph r.1.1.1) := (pfst.comp pfst).comp hG
  have hNVU : ComputableInPolyTime encVU unaryUnit
      (fun r : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ ↦ r.1.1.1.1) :=
    (pfst.comp pfst).comp hN
  have hwVU : ComputableInPolyTime encVU (id : List Bool → List Bool)
      (fun r : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ ↦ r.1.1.2) :=
    (pfst.comp pfst).comp hw
  have hvVU : ComputableInPolyTime encVU unaryUnit
      (fun r : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ ↦ r.1.2) := pfst.comp psnd
  have huVU : ComputableInPolyTime encVU unaryUnit
      (fun r : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ ↦ r.2) := psnd
  have hadjVU := pgetD hGVU (padd (pmul hvVU hNVU) huVU); have hwuVU := pgetD hwVU huVU
  refine inNP_iff.mpr ⟨Polynomial.X, _, hlenCheck.and (hN.forall_lt (peq
    ((pfst.comp hN).count_lt (hadjVU.and hwuVU))
    ((pfst.comp hN).count_lt (hadjVU.and hwuVU.not)))), fun I ↦ ?_⟩
  simp only [mem_nbcLanguage_iff, PaperLib.SimpleGraph.admitsNBC_iff,
    PaperLib.SimpleGraph.isNBC_iff,
    Polynomial.eval_X, SimpleGraph.length_encodeFinGraph, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Function.comp_apply]; constructor
  · rintro ⟨c, hc⟩; let w : List Bool := (List.finRange I.1).map c
    have hw_len : w.length = I.1 := by simp [w]
    have hw_getD : ∀ u : Fin I.1, w.getD u.1 false = c u := fun u ↦ by
      simp [w, List.getD_eq_getElem?_getD, u.2]
    refine ⟨w, hw_len ▸ Nat.le_mul_self I.1, hw_len.ge, fun v hv ↦ ?_⟩
    have h1 := count_range_neighbor_eq I ⟨v, hv⟩ w true
    have h2 := count_range_neighbor_eq I ⟨v, hv⟩ w false
    simp only [Bool.false_eq_true, ↓reduceIte,
      show (fun u : Fin I.1 ↦ w.getD u.1 false) = c from funext hw_getD] at h1 h2
    rw [h1, h2]; exact hc ⟨v, hv⟩
  · rintro ⟨w, _, _, hbal⟩; refine ⟨fun u ↦ w.getD u.1 false, fun v ↦ ?_⟩
    have h1 := count_range_neighbor_eq I v w true; have h2 := count_range_neighbor_eq I v w false
    simp only [↓reduceIte] at h1 h2; rw [← h1, ← h2]; exact hbal v.1 v.2

/-! ### Section 4: Karp Reduction `threeSATToNBC` -/

private def t5Dir (s t : ℕ) : Bool :=
  (decide (s = 0) && (decide (t = 1) || decide (t = 2) || decide (t = 3) || decide (t = 6))) ||
  (decide (s = 1) && decide (t = 2)) || (decide (s = 3) && decide (t = 4)) ||
  (decide (s = 4) && decide (t = 5)) || (decide (s = 5) && decide (t = 6))

private def wireBodyDir (a b : ℕ) : Bool :=
  (decide (a = 0) && (decide (b = 1) || decide (b = 2))) || (decide (a = 1) && decide (b = 2)) ||
  (decide (a = 3) && (decide (b = 4) || decide (b = 7))) || (decide (a = 4) && decide (b = 5)) ||
  (decide (a = 5) && decide (b = 6)) || (decide (a = 6) && decide (b = 7))

private def naeBodyDir (a b : ℕ) : Bool :=
  ((decide (a = 0) || decide (a = 1)) && decide (b = 4)) ||
  ((decide (a = 2) || decide (a = 3)) && decide (b = 7)) ||
  (decide (a = 4) && (decide (b = 5) || decide (b = 6))) || (decide (a = 5) && decide (b = 6)) ||
  (decide (a = 7) && (decide (b = 8) || decide (b = 11))) || (decide (a = 8) && decide (b = 9)) ||
  (decide (a = 9) && decide (b = 10)) || (decide (a = 10) && decide (b = 11))

private def clauseIntDir (r s : ℕ) : Bool :=
  (decide (r = 0) && (decide (s = 3) || decide (s = 6))) ||
  (decide (r = 1) && (decide (s = 11) || decide (s = 14))) ||
  (decide (r = 2) && (decide (s = 19) || decide (s = 22))) ||
  (decide (3 ≤ r) && decide (r < 11) && decide (3 ≤ s) && decide (s < 11) &&
    wireBodyDir (r - 3) (s - 3)) || (decide (11 ≤ r) && decide (r < 19) && decide (11 ≤ s) &&
    decide (s < 19) && wireBodyDir (r - 11) (s - 11)) || (decide (19 ≤ r) && decide (r < 27) &&
    decide (19 ≤ s) && decide (s < 27) && wireBodyDir (r - 19) (s - 19)) || (decide (27 ≤ r) &&
    decide (r < 34) && decide (27 ≤ s) && decide (s < 34) && t5Dir (r - 27) (s - 27)) ||
  ((decide (r = 0) || decide (r = 1) || decide (r = 27)) && (decide (s = 34) ||
    decide (s = 35) || decide (s = 36) || decide (s = 37))) || (decide (34 ≤ r) &&
    decide (r < 46) && decide (34 ≤ s) && decide (s < 46) && naeBodyDir (r - 34) (s - 34)) ||
  ((decide (r = 2) || decide (r = 28)) && (decide (s = 46) || decide (s = 47) ||
    decide (s = 48) || decide (s = 49))) || (decide (46 ≤ r) && decide (r < 58) &&
    decide (46 ≤ s) && decide (s < 58) && naeBodyDir (r - 46) (s - 46))

/-- Directed adjacency indicator for the 3-SAT to Neighborhood Balanced Coloring reduction. -/
def threeSATToNBCDirAdj (Φ : ThreeSATInstance) (u v : ℕ) : Bool :=
  let n := Φ.numVars; let m := Φ.clauses.length; let off := 7 + 7 * n
  let t5 (s t : ℕ) : Bool := (decide (s = 0) && (decide (t = 1) || decide (t = 2) ||
    decide (t = 3) || decide (t = 6))) || (decide (s = 1) && decide (t = 2)) || (decide (s = 3) &&
    decide (t = 4)) || (decide (s = 4) && decide (t = 5)) || (decide (s = 5) && decide (t = 6))
  let wireBody (a b : ℕ) : Bool := (decide (a = 0) && (decide (b = 1) || decide (b = 2))) ||
    (decide (a = 1) && decide (b = 2)) || (decide (a = 3) && (decide (b = 4) || decide (b = 7))) ||
    (decide (a = 4) && decide (b = 5)) || (decide (a = 5) && decide (b = 6)) ||
    (decide (a = 6) && decide (b = 7))
  let naeBody (a b : ℕ) : Bool := ((decide (a = 0) || decide (a = 1)) && decide (b = 4)) ||
    ((decide (a = 2) || decide (a = 3)) && decide (b = 7)) || (decide (a = 4) && (decide (b = 5) ||
    decide (b = 6))) || (decide (a = 5) && decide (b = 6)) || (decide (a = 7) && (decide (b = 8) ||
    decide (b = 11))) || (decide (a = 8) && decide (b = 9)) ||
    (decide (a = 9) && decide (b = 10)) || (decide (a = 10) && decide (b = 11))
  let clInt (r s : ℕ) : Bool := (decide (r = 0) && (decide (s = 3) || decide (s = 6))) ||
    (decide (r = 1) && (decide (s = 11) || decide (s = 14))) || (decide (r = 2) &&
    (decide (s = 19) || decide (s = 22))) || (decide (3 ≤ r) && decide (r < 11) && decide (3 ≤ s) &&
    decide (s < 11) && wireBody (r - 3) (s - 3)) || (decide (11 ≤ r) && decide (r < 19) &&
    decide (11 ≤ s) && decide (s < 19) && wireBody (r - 11) (s - 11)) || (decide (19 ≤ r) &&
    decide (r < 27) && decide (19 ≤ s) && decide (s < 27) && wireBody (r - 19) (s - 19)) ||
    (decide (27 ≤ r) && decide (r < 34) && decide (27 ≤ s) && decide (s < 34) && t5 (r - 27)
    (s - 27)) || ((decide (r = 0) || decide (r = 1) || decide (r = 27)) && (decide (s = 34) ||
    decide (s = 35) || decide (s = 36) || decide (s = 37))) ||
    (decide (34 ≤ r) && decide (r < 46) && decide (34 ≤ s) && decide (s < 46) &&
    naeBody (r - 34) (s - 34)) || ((decide (r = 2) || decide (r = 28)) && (decide (s = 46) ||
    decide (s = 47) || decide (s = 48) || decide (s = 49))) || (decide (46 ≤ r) &&
    decide (r < 58) && decide (46 ≤ s) && decide (s < 58) && naeBody (r - 46) (s - 46))
  let tv := decide (u < off) && decide (v < off) && decide (u / 7 = v / 7) && t5 (u % 7) (v % 7)
  let j := (u - off) / 58; let r := (u - off) % 58
  let l0 := 7 + 7 * clauseLit1Var Φ j + cond (clauseLit1Pol Φ j) 0 1
  let l1 := 7 + 7 * clauseLit2Var Φ j + cond (clauseLit2Pol Φ j) 0 1
  let l2 := 7 + 7 * clauseLit3Var Φ j + cond (clauseLit3Pol Φ j) 0 1
  let clIntB := decide (off ≤ u) && decide (u < off + 58 * m) && decide (off ≤ v) &&
    decide (v < off + 58 * m) && decide (j = (v - off) / 58) && clInt r ((v - off) % 58)
  let clExt := decide (off ≤ u) && decide (u < off + 58 * m) && (((decide (r = 3) ||
    decide (r = 6)) && decide (v = l0)) || ((decide (r = 11) || decide (r = 14)) &&
    decide (v = l1)) || ((decide (r = 19) || decide (r = 22)) && decide (v = l2)) ||
    ((decide (r = 46) || decide (r = 47) || decide (r = 48) || decide (r = 49)) && decide (v = 1)))
  tv || clIntB || clExt

/-- Definitional unfolding of `Computability.threeSATToNBCDirAdj`. -/
lemma threeSATToNBCDirAdj_def (Φ : ThreeSATInstance) (u v : ℕ) :
    threeSATToNBCDirAdj Φ u v =
      (let n := Φ.numVars; let m := Φ.clauses.length; let off := 7 + 7 * n
       let t5 (s t : ℕ) : Bool := (decide (s = 0) && (decide (t = 1) || decide (t = 2) ||
         decide (t = 3) || decide (t = 6))) || (decide (s = 1) && decide (t = 2)) ||
         (decide (s = 3) && decide (t = 4)) || (decide (s = 4) && decide (t = 5)) ||
         (decide (s = 5) && decide (t = 6))
       let wireBody (a b : ℕ) : Bool := (decide (a = 0) && (decide (b = 1) || decide (b = 2))) ||
         (decide (a = 1) && decide (b = 2)) || (decide (a = 3) && (decide (b = 4) ||
         decide (b = 7))) || (decide (a = 4) && decide (b = 5)) || (decide (a = 5) &&
         decide (b = 6)) || (decide (a = 6) && decide (b = 7))
       let naeBody (a b : ℕ) : Bool := ((decide (a = 0) || decide (a = 1)) && decide (b = 4)) ||
         ((decide (a = 2) || decide (a = 3)) && decide (b = 7)) || (decide (a = 4) &&
         (decide (b = 5) || decide (b = 6))) || (decide (a = 5) && decide (b = 6)) ||
         (decide (a = 7) && (decide (b = 8) || decide (b = 11))) || (decide (a = 8) &&
         decide (b = 9)) || (decide (a = 9) && decide (b = 10)) || (decide (a = 10) &&
         decide (b = 11))
       let clInt (r s : ℕ) : Bool := (decide (r = 0) && (decide (s = 3) || decide (s = 6))) ||
         (decide (r = 1) && (decide (s = 11) || decide (s = 14))) || (decide (r = 2) &&
         (decide (s = 19) || decide (s = 22))) || (decide (3 ≤ r) && decide (r < 11) &&
         decide (3 ≤ s) && decide (s < 11) && wireBody (r - 3) (s - 3)) || (decide (11 ≤ r) &&
         decide (r < 19) && decide (11 ≤ s) && decide (s < 19) && wireBody (r - 11) (s - 11)) ||
         (decide (19 ≤ r) && decide (r < 27) && decide (19 ≤ s) && decide (s < 27) &&
         wireBody (r - 19) (s - 19)) || (decide (27 ≤ r) && decide (r < 34) && decide (27 ≤ s) &&
         decide (s < 34) && t5 (r - 27) (s - 27)) || ((decide (r = 0) || decide (r = 1) ||
         decide (r = 27)) && (decide (s = 34) || decide (s = 35) || decide (s = 36) ||
         decide (s = 37))) || (decide (34 ≤ r) && decide (r < 46) && decide (34 ≤ s) &&
         decide (s < 46) && naeBody (r - 34) (s - 34)) || ((decide (r = 2) || decide (r = 28)) &&
         (decide (s = 46) || decide (s = 47) || decide (s = 48) || decide (s = 49))) ||
         (decide (46 ≤ r) && decide (r < 58) && decide (46 ≤ s) && decide (s < 58) &&
         naeBody (r - 46) (s - 46))
       let tv := decide (u < off) && decide (v < off) && decide (u / 7 = v / 7) &&
         t5 (u % 7) (v % 7)
       let j := (u - off) / 58; let r := (u - off) % 58
       let l0 := 7 + 7 * clauseLit1Var Φ j + cond (clauseLit1Pol Φ j) 0 1
       let l1 := 7 + 7 * clauseLit2Var Φ j + cond (clauseLit2Pol Φ j) 0 1
       let l2 := 7 + 7 * clauseLit3Var Φ j + cond (clauseLit3Pol Φ j) 0 1
       let clIntB := decide (off ≤ u) && decide (u < off + 58 * m) && decide (off ≤ v) &&
         decide (v < off + 58 * m) && decide (j = (v - off) / 58) && clInt r ((v - off) % 58)
       let clExt := decide (off ≤ u) && decide (u < off + 58 * m) && (((decide (r = 3) ||
         decide (r = 6)) && decide (v = l0)) || ((decide (r = 11) || decide (r = 14)) &&
         decide (v = l1)) || ((decide (r = 19) || decide (r = 22)) && decide (v = l2)) ||
         ((decide (r = 46) || decide (r = 47) || decide (r = 48) || decide (r = 49)) &&
           decide (v = 1)))
       tv || clIntB || clExt) := rfl

private lemma threeSATToNBCDirAdj_eq (Φ : ThreeSATInstance) (u v : ℕ) :
    threeSATToNBCDirAdj Φ u v =
      (let n := Φ.numVars; let m := Φ.clauses.length; let off := 7 + 7 * n
       let tv := decide (u < off) && decide (v < off) && decide (u / 7 = v / 7) &&
         t5Dir (u % 7) (v % 7)
       let j := (u - off) / 58; let r := (u - off) % 58
       let l0 := 7 + 7 * clauseLit1Var Φ j + cond (clauseLit1Pol Φ j) 0 1
       let l1 := 7 + 7 * clauseLit2Var Φ j + cond (clauseLit2Pol Φ j) 0 1
       let l2 := 7 + 7 * clauseLit3Var Φ j + cond (clauseLit3Pol Φ j) 0 1
       let clInt := decide (off ≤ u) && decide (u < off + 58 * m) && decide (off ≤ v) &&
         decide (v < off + 58 * m) && decide (j = (v - off) / 58) && clauseIntDir r ((v - off) % 58)
       let clExt := decide (off ≤ u) && decide (u < off + 58 * m) && (((decide (r = 3) ||
         decide (r = 6)) && decide (v = l0)) || ((decide (r = 11) || decide (r = 14)) &&
         decide (v = l1)) || ((decide (r = 19) || decide (r = 22)) && decide (v = l2)) ||
         ((decide (r = 46) || decide (r = 47) || decide (r = 48) || decide (r = 49)) &&
           decide (v = 1)))
       tv || clInt || clExt) := rfl

/-- Karp's polynomial-time reduction from canonical 3-SAT (`ThreeSATInstance`) to Neighborhood
Balanced Coloring (`SimpleGraph.FinGraph`) on `N = 7 + 7 * Φ.numVars + 58 * Φ.clauses.length`
vertices: a 7-vertex `T5` truth-anchor `(0=T, 1=F)`, 7-vertex `T5` variable gadgets, and 58-vertex
clause gadgets (three 8-vertex literal wires, a 7-vertex auxiliary `T5`, and two 12-vertex
not-all-equal gadgets). -/
def threeSATToNBC (Φ : ThreeSATInstance) : SimpleGraph.FinGraph :=
  ⟨7 + 7 * Φ.numVars + 58 * Φ.clauses.length,
    { Adj := fun u v ↦
        u ≠ v ∧ (threeSATToNBCDirAdj Φ u.1 v.1 || threeSATToNBCDirAdj Φ v.1 u.1) = true
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, Bool.or_comm _ _ ▸ h⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }⟩

/-- Definitional unfolding of `Computability.threeSATToNBC`. -/
lemma threeSATToNBC_def (Φ : ThreeSATInstance) :
    threeSATToNBC Φ =
      ⟨7 + 7 * Φ.numVars + 58 * Φ.clauses.length,
        { Adj := fun u v ↦
            u ≠ v ∧ (threeSATToNBCDirAdj Φ u.1 v.1 || threeSATToNBCDirAdj Φ v.1 u.1) = true
          symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, Bool.or_comm _ _ ▸ h⟩⟩
          loopless := ⟨fun _ h ↦ h.1 rfl⟩ }⟩ := rfl

private lemma threeSATToNBC_fst (Φ : ThreeSATInstance) :
    (threeSATToNBC Φ).1 = 7 + 7 * Φ.numVars + 58 * Φ.clauses.length := rfl

private lemma threeSATToNBC_adj_iff (Φ : ThreeSATInstance)
    (u v : Fin (threeSATToNBC Φ).1) :
    (threeSATToNBC Φ).2.Adj u v ↔
      u.1 ≠ v.1 ∧ (threeSATToNBCDirAdj Φ u.1 v.1 || threeSATToNBCDirAdj Φ v.1 u.1) = true := by
  change (u ≠ v ∧ (threeSATToNBCDirAdj Φ u.1 v.1 || threeSATToNBCDirAdj Φ v.1 u.1) = true) ↔ _
  simp [Fin.ext_iff]

private def nbcAdjBool (Φ : ThreeSATInstance) (u v : ℕ) : Bool :=
  decide (u ≠ v) && (threeSATToNBCDirAdj Φ u v || threeSATToNBCDirAdj Φ v u)

private lemma threeSATToNBC_adj_iff_bool (Φ : ThreeSATInstance)
    (u v : Fin (threeSATToNBC Φ).1) :
    (threeSATToNBC Φ).2.Adj u v ↔ nbcAdjBool Φ u.1 v.1 = true := by
  rw [threeSATToNBC_adj_iff]; simp [nbcAdjBool]

private lemma nbcAdjBool_symm (Φ : ThreeSATInstance) (a b : ℕ) :
    nbcAdjBool Φ a b = nbcAdjBool Φ b a := by
  simp only [nbcAdjBool, ne_comm, Bool.or_comm]

private lemma ne_of_isNBC_pair {N : ℕ} {G : SimpleGraph (Fin N)} {c : Fin N → Bool}
    (hc : PaperLib.SimpleGraph.IsNBC G c) {v a b : Fin N} (hab : a ≠ b)
    (hnb : ∀ u : Fin N, G.Adj v u ↔ u = a ∨ u = b) : c a ≠ c b := by
  classical
  have hcnt := PaperLib.SimpleGraph.isNBC_iff.mp hc v
  rw [PaperLib.SimpleGraph.colorNeighborCount_eq_card_filter,
    PaperLib.SimpleGraph.colorNeighborCount_eq_card_filter,
    show G.neighborFinset v = {a, b} from by ext u; simp [hnb]] at hcnt
  cases ha : c a <;> cases hb : c b <;>
    simp_all [Finset.filter_insert, Finset.filter_singleton, Finset.card_pair hab]

private lemma not_all_eq_of_isNBC_quad {N : ℕ} {G : SimpleGraph (Fin N)} {c : Fin N → Bool}
    (hc : PaperLib.SimpleGraph.IsNBC G c) {v a b d e : Fin N} (hab : a ≠ b) (had : a ≠ d)
    (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e)
    (hnb : ∀ u : Fin N, G.Adj v u ↔ u = a ∨ u = b ∨ u = d ∨ u = e) (z : Bool) :
    ¬ (c a = z ∧ c b = z ∧ c d = z) := by
  classical
  rintro ⟨hca, hcb, hcd⟩
  have hcnt := PaperLib.SimpleGraph.isNBC_iff.mp hc v
  rw [PaperLib.SimpleGraph.colorNeighborCount_eq_card_filter,
    PaperLib.SimpleGraph.colorNeighborCount_eq_card_filter] at hcnt
  have hnf : G.neighborFinset v = {a, b, d, e} := by ext u; simp [hnb]
  have hsub1 : {a, b, d} ⊆ (G.neighborFinset v).filter (fun u ↦ c u = z) := fun u hu ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    simp only [Finset.mem_filter, hnf, Finset.mem_insert, Finset.mem_singleton]
    rcases hu with rfl | rfl | rfl <;> simp [hca, hcb, hcd]
  have hcard1 : 3 ≤ ((G.neighborFinset v).filter (fun u ↦ c u = z)).card :=
    (by rw [Finset.card_insert_of_notMem (by simp [hab, had]), Finset.card_pair hbd] :
      3 = ({a, b, d} : Finset (Fin N)).card).trans_le (Finset.card_le_card hsub1)
  have hsub2 : (G.neighborFinset v).filter (fun u ↦ c u = !z) ⊆ {e} := fun u hu ↦ by
    simp only [Finset.mem_filter, hnf, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with ⟨rfl | rfl | rfl | rfl, hcu⟩
    · simp [hca] at hcu
    · simp [hcb] at hcu
    · simp [hcd] at hcu
    · exact Finset.mem_singleton_self _
  have hcard2 := (Finset.card_le_card hsub2).trans (by simp : ({e} : Finset (Fin N)).card ≤ 1)
  cases z <;> simp only [Bool.not_false, Bool.not_true] at hcard2 <;> omega

private lemma eq_neg_of_isNBC_quad {N : ℕ} {G : SimpleGraph (Fin N)} {c : Fin N → Bool}
    (hc : PaperLib.SimpleGraph.IsNBC G c) {v a b d e : Fin N} (hab : a ≠ b) (had : a ≠ d)
    (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e)
    (hnb : ∀ u : Fin N, G.Adj v u ↔ u = a ∨ u = b ∨ u = d ∨ u = e)
    (hceq : c a = c b) : c d = !c a ∧ c e = !c a := by
  have hd := not_all_eq_of_isNBC_quad hc hab had hae hbd hbe hde hnb (c a)
  have he := not_all_eq_of_isNBC_quad hc hab hae had hbe hbd hde.symm
    (fun u ↦ by rw [hnb u]; tauto) (c a)
  refine ⟨?_, ?_⟩ <;> cases ha : c a <;> simp_all

private lemma dirAdj_from_lt_off (Φ : ThreeSATInstance) {u v : ℕ}
    (hu : u < 7 + 7 * Φ.numVars) (h : threeSATToNBCDirAdj Φ u v = true) :
    v < 7 + 7 * Φ.numVars ∧ u / 7 = v / 7 ∧ t5Dir (u % 7) (v % 7) = true := by
  rw [threeSATToNBCDirAdj_eq] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (⟨⟨⟨_, hv⟩, hdiv⟩, ht5⟩ | ⟨⟨⟨huoff, _⟩, _⟩, _⟩) | ⟨⟨huoff, _⟩, _⟩
  · exact ⟨hv, hdiv, ht5⟩
  · omega
  · omega

private lemma dirAdj_ge_off_iff (Φ : ThreeSATInstance) {u v : ℕ}
    (hu1 : 7 + 7 * Φ.numVars ≤ u) (hu2 : u < 7 + 7 * Φ.numVars + 58 * Φ.clauses.length) :
    threeSATToNBCDirAdj Φ u v = true ↔
      let off := 7 + 7 * Φ.numVars; let j := (u - off) / 58; let r := (u - off) % 58
      let l0 := 7 + 7 * clauseLit1Var Φ j + cond (clauseLit1Pol Φ j) 0 1
      let l1 := 7 + 7 * clauseLit2Var Φ j + cond (clauseLit2Pol Φ j) 0 1
      let l2 := 7 + 7 * clauseLit3Var Φ j + cond (clauseLit3Pol Φ j) 0 1
      (off ≤ v ∧ v < off + 58 * Φ.clauses.length ∧ j = (v - off) / 58 ∧
        clauseIntDir r ((v - off) % 58) = true) ∨ (((r = 3 ∨ r = 6) ∧ v = l0) ∨
        ((r = 11 ∨ r = 14) ∧ v = l1) ∨ ((r = 19 ∨ r = 22) ∧ v = l2) ∨
        ((r = 46 ∨ r = 47 ∨ r = 48 ∨ r = 49) ∧ v = 1)) := by
  rw [threeSATToNBCDirAdj_eq]; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((⟨⟨⟨hu, _⟩, _⟩, _⟩ | ⟨⟨⟨⟨⟨_, _⟩, hv1⟩, hv2⟩, hdiv⟩, hcl⟩) | ⟨⟨_, _⟩, hext⟩)
    · omega
    · exact Or.inl ⟨hv1, hv2, hdiv, hcl⟩
    · refine Or.inr ?_; rcases hext with ((h | h) | h) | h <;> tauto
  · rintro (⟨hv1, hv2, hdiv, hcl⟩ | hext)
    · exact Or.inl (Or.inr ⟨⟨⟨⟨⟨hu1, hu2⟩, hv1⟩, hv2⟩, hdiv⟩, hcl⟩)
    · refine Or.inr ⟨⟨hu1, hu2⟩, ?_⟩; rcases hext with h | h | h | h <;> tauto

private lemma clauseLit_bounds (Φ : ThreeSATInstance) {j : ℕ} (hj : j < Φ.clauses.length) :
    7 ≤ 7 + 7 * clauseLit1Var Φ j + cond (clauseLit1Pol Φ j) 0 1 ∧
    7 + 7 * clauseLit1Var Φ j + cond (clauseLit1Pol Φ j) 0 1 < 7 + 7 * Φ.numVars ∧
    (7 + 7 * clauseLit1Var Φ j + cond (clauseLit1Pol Φ j) 0 1) % 7 < 2 ∧
    7 ≤ 7 + 7 * clauseLit2Var Φ j + cond (clauseLit2Pol Φ j) 0 1 ∧
    7 + 7 * clauseLit2Var Φ j + cond (clauseLit2Pol Φ j) 0 1 < 7 + 7 * Φ.numVars ∧
    (7 + 7 * clauseLit2Var Φ j + cond (clauseLit2Pol Φ j) 0 1) % 7 < 2 ∧
    7 ≤ 7 + 7 * clauseLit3Var Φ j + cond (clauseLit3Pol Φ j) 0 1 ∧
    7 + 7 * clauseLit3Var Φ j + cond (clauseLit3Pol Φ j) 0 1 < 7 + 7 * Φ.numVars ∧
    (7 + 7 * clauseLit3Var Φ j + cond (clauseLit3Pol Φ j) 0 1) % 7 < 2 := by
  simp only [clauseLit1Var_of_lt hj, clauseLit2Var_of_lt hj, clauseLit3Var_of_lt hj,
    clauseLit1Pol_of_lt hj, clauseLit2Pol_of_lt hj, clauseLit3Pol_of_lt hj]
  have h1 := (Φ.clauses[j]'hj).1.1.2; have h2 := (Φ.clauses[j]'hj).2.1.1.2
  have h3 := (Φ.clauses[j]'hj).2.2.1.2
  refine ⟨by omega, ?_, ?_, by omega, ?_, ?_, by omega, ?_, ?_⟩
  all_goals first
    | (cases (Φ.clauses[j]'hj).1.2 <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega)
    | (cases (Φ.clauses[j]'hj).2.1.2 <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega)
    | (cases (Φ.clauses[j]'hj).2.2.2 <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega)

private lemma nbcAdjBool_t5_t5 (Φ : ThreeSATInstance) {u v : ℕ} (hu : u < 7 + 7 * Φ.numVars)
    (hv : v < 7 + 7 * Φ.numVars) : nbcAdjBool Φ u v = true ↔
      u ≠ v ∧ u / 7 = v / 7 ∧ (t5Dir (u % 7) (v % 7) = true ∨ t5Dir (v % 7) (u % 7) = true) := by
  simp only [nbcAdjBool, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]; constructor
  · rintro ⟨hne, h1 | h1⟩
    · obtain ⟨_, hdiv, ht⟩ := dirAdj_from_lt_off Φ hu h1; exact ⟨hne, hdiv, Or.inl ht⟩
    · obtain ⟨_, hdiv, ht⟩ := dirAdj_from_lt_off Φ hv h1; exact ⟨hne, hdiv.symm, Or.inr ht⟩
  · rintro ⟨hne, hdiv, ht | ht⟩ <;> refine ⟨hne, ?_⟩
    · left; rw [threeSATToNBCDirAdj_eq]; simp only [Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]; exact Or.inl (Or.inl ⟨⟨⟨hu, hv⟩, hdiv⟩, ht⟩)
    · right; rw [threeSATToNBCDirAdj_eq]; simp only [Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]; exact Or.inl (Or.inl ⟨⟨⟨hv, hu⟩, hdiv.symm⟩, ht⟩)

private lemma nbcAdjBool_lt_off_clause (Φ : ThreeSATInstance) {v j r : ℕ}
    (hv : v < 7 + 7 * Φ.numVars) (hj : j < Φ.clauses.length) (hr : r < 58) :
    nbcAdjBool Φ v (7 + 7 * Φ.numVars + 58 * j + r) = true ↔
      ((r = 3 ∨ r = 6) ∧ v = 7 + 7 * clauseLit1Var Φ j + cond (clauseLit1Pol Φ j) 0 1) ∨
      ((r = 11 ∨ r = 14) ∧ v = 7 + 7 * clauseLit2Var Φ j + cond (clauseLit2Pol Φ j) 0 1) ∨
      ((r = 19 ∨ r = 22) ∧ v = 7 + 7 * clauseLit3Var Φ j + cond (clauseLit3Pol Φ j) 0 1) ∨
      ((r = 46 ∨ r = 47 ∨ r = 48 ∨ r = 49) ∧ v = 1) := by
  let off := 7 + 7 * Φ.numVars; rw [nbcAdjBool_symm]
  simp only [nbcAdjBool, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
  have hc1 : off ≤ off + 58 * j + r := by omega
  have hc2 : off + 58 * j + r < off + 58 * Φ.clauses.length := by omega
  have hdiv : (off + 58 * j + r - off) / 58 = j := by omega
  have hmod : (off + 58 * j + r - off) % 58 = r := by omega
  constructor
  · rintro ⟨_, h1 | h2⟩
    · rw [dirAdj_ge_off_iff Φ hc1 hc2] at h1; dsimp only at h1; rw [hdiv, hmod] at h1
      rcases h1 with ⟨_, _⟩ | hext
      · omega
      · exact hext
    · obtain ⟨_, _⟩ := dirAdj_from_lt_off Φ hv h2; omega
  · intro hext; refine ⟨by omega, Or.inl ?_⟩
    rw [dirAdj_ge_off_iff Φ hc1 hc2]; dsimp only; rw [hdiv, hmod]; exact Or.inr hext

private lemma nbcAdjBool_clause_clause (Φ : ThreeSATInstance) {u v : ℕ}
    (hu1 : 7 + 7 * Φ.numVars ≤ u) (hu2 : u < 7 + 7 * Φ.numVars + 58 * Φ.clauses.length)
    (hv1 : 7 + 7 * Φ.numVars ≤ v) (hv2 : v < 7 + 7 * Φ.numVars + 58 * Φ.clauses.length) :
    nbcAdjBool Φ u v = true ↔ u ≠ v ∧
      (u - (7 + 7 * Φ.numVars)) / 58 = (v - (7 + 7 * Φ.numVars)) / 58 ∧
      (clauseIntDir ((u - (7 + 7 * Φ.numVars)) % 58) ((v - (7 + 7 * Φ.numVars)) % 58) = true ∨
        clauseIntDir ((v - (7 + 7 * Φ.numVars)) % 58) ((u - (7 + 7 * Φ.numVars)) % 58) = true) := by
  simp only [nbcAdjBool, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
  rw [dirAdj_ge_off_iff Φ hu1 hu2, dirAdj_ge_off_iff Φ hv1 hv2]
  have hb1 := clauseLit_bounds Φ (by omega : (u - (7 + 7 * Φ.numVars)) / 58 < Φ.clauses.length)
  have hb2 := clauseLit_bounds Φ (by omega : (v - (7 + 7 * Φ.numVars)) / 58 < Φ.clauses.length)
  dsimp only at *; constructor
  · rintro ⟨hne, (⟨_, _, hdiv, hcl⟩ | hext) | (⟨_, _, hdiv, hcl⟩ | hext)⟩
    · exact ⟨hne, hdiv, Or.inl hcl⟩
    · exfalso; rcases hext with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    · exact ⟨hne, hdiv.symm, Or.inr hcl⟩
    · exfalso; rcases hext with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  · rintro ⟨hne, hdiv, hcl | hcl⟩
    · exact ⟨hne, Or.inl (Or.inl ⟨hv1, hv2, hdiv, hcl⟩)⟩
    · exact ⟨hne, Or.inr (Or.inl ⟨hu1, hu2, hdiv.symm, hcl⟩)⟩

private lemma nbc_t5_v2_adj (Φ : ThreeSATInstance) {k : ℕ} (hk : k < 1 + Φ.numVars) :
    ∀ u : Fin (threeSATToNBC Φ).1, (threeSATToNBC Φ).2.Adj
      ⟨7 * k + 2, by rw [threeSATToNBC_fst]; omega⟩ u ↔
      u = ⟨7 * k, by rw [threeSATToNBC_fst]; omega⟩ ∨
      u = ⟨7 * k + 1, by rw [threeSATToNBC_fst]; omega⟩ := by
  intro u; let v : Fin (threeSATToNBC Φ).1 := ⟨7 * k + 2, by rw [threeSATToNBC_fst]; omega⟩
  have hv_off : v.1 < 7 + 7 * Φ.numVars := by dsimp [v]; omega
  rw [threeSATToNBC_adj_iff_bool]; constructor
  · intro hadj; by_cases huo : u.1 < 7 + 7 * Φ.numVars
    · obtain ⟨_, hdiv, ht | ht⟩ := (nbcAdjBool_t5_t5 Φ hv_off huo).mp hadj
      · simp [v, show v.1 % 7 = 2 by dsimp [v]; omega, t5Dir] at ht
      · have : v.1 % 7 = 2 := by dsimp [v]; omega
        rw [this] at ht
        have h01 := (by decide : ∀ s : Fin 7, t5Dir s.1 2 = true → s.1 = 0 ∨ s.1 = 1)
          ⟨u.1 % 7, Nat.mod_lt _ (by omega)⟩ ht
        have : u.1 / 7 = k := by rw [← hdiv]; dsimp [v]; omega
        rcases h01 with hm | hm <;> [left; right] <;>
          (dsimp only at hm; apply Fin.ext; dsimp only; omega)
    · let j := (u.1 - (7 + 7 * Φ.numVars)) / 58; let r := (u.1 - (7 + 7 * Φ.numVars)) % 58
      have hu2 : u.1 < 7 + 7 * Φ.numVars + 58 * Φ.clauses.length := (threeSATToNBC_fst Φ) ▸ u.2
      have hj : j < Φ.clauses.length := by dsimp [j]; omega
      have hu_eq : u.1 = 7 + 7 * Φ.numVars + 58 * j + r := by dsimp [j, r]; omega
      rw [hu_eq, nbcAdjBool_lt_off_clause Φ hv_off hj (Nat.mod_lt _ (by omega))] at hadj
      have hb := clauseLit_bounds Φ hj; have hvmod : v.1 % 7 = 2 := by dsimp [v]; omega
      rcases hadj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exfalso <;>
        (have := congrArg (· % 7) h; omega)
  · rintro (rfl | rfl) <;> rw [nbcAdjBool_t5_t5 Φ hv_off (by dsimp only; omega)] <;>
      refine ⟨by dsimp [v]; omega, by dsimp [v]; omega, Or.inr ?_⟩
    · change t5Dir ((7 * k) % 7) (v.1 % 7) = true
      rw [Nat.mul_mod_right, show v.1 % 7 = 2 by dsimp [v]; omega]; decide
    · change t5Dir ((7 * k + 1) % 7) (v.1 % 7) = true
      rw [show (7 * k + 1) % 7 = 1 by omega, show v.1 % 7 = 2 by dsimp [v]; omega]; decide

private lemma clauseIntDir_irrefl : ∀ r : Fin 58, clauseIntDir r.1 r.1 = false := by decide

private lemma clause_int_match {Φ : ThreeSATInstance} {j k s₀ : ℕ}
    (hj : j < Φ.clauses.length) (hk : k < 58) (hs₀ : s₀ < 58)
    (hdir : (clauseIntDir k s₀ || clauseIntDir s₀ k) = true) :
    nbcAdjBool Φ (7 + 7 * Φ.numVars + 58 * j + k) (7 + 7 * Φ.numVars + 58 * j + s₀) = true := by
  have hks : k ≠ s₀ := by rintro rfl; have := clauseIntDir_irrefl ⟨k, hk⟩; simp_all
  let off := 7 + 7 * Φ.numVars
  change nbcAdjBool Φ (off + 58 * j + k) (off + 58 * j + s₀) = true
  rw [nbcAdjBool_clause_clause Φ (by dsimp [off]; omega) (by dsimp [off]; omega)
    (by dsimp [off]; omega) (by dsimp [off]; omega)]
  refine ⟨by omega, by dsimp [off]; omega, ?_⟩
  rw [show (off + 58 * j + k - (7 + 7 * Φ.numVars)) % 58 = k by dsimp [off]; omega,
    show (off + 58 * j + s₀ - (7 + 7 * Φ.numVars)) % 58 = s₀ by dsimp [off]; omega]
  exact (Bool.or_eq_true _ _).mp hdir

private lemma clause_int_decode {Φ : ThreeSATInstance} {j k : ℕ} (hj : j < Φ.clauses.length)
    (hk : k < 58) {u : Fin (threeSATToNBC Φ).1} (hu : 7 + 7 * Φ.numVars ≤ u.1)
    (hadj : nbcAdjBool Φ (7 + 7 * Φ.numVars + 58 * j + k) u.1 = true) :
    (clauseIntDir k ((u.1 - (7 + 7 * Φ.numVars)) % 58) ||
      clauseIntDir ((u.1 - (7 + 7 * Φ.numVars)) % 58) k) = true ∧
      u.1 = 7 + 7 * Φ.numVars + 58 * j + (u.1 - (7 + 7 * Φ.numVars)) % 58 := by
  have hu2 : u.1 < 7 + 7 * Φ.numVars + 58 * Φ.clauses.length := (threeSATToNBC_fst Φ) ▸ u.2
  rw [nbcAdjBool_clause_clause Φ (by omega) (by omega) hu hu2] at hadj
  have hdiv : (u.1 - (7 + 7 * Φ.numVars)) / 58 = j := by rw [← hadj.2.1]; omega
  have hmod : (7 + 7 * Φ.numVars + 58 * j + k - (7 + 7 * Φ.numVars)) % 58 = k := by omega
  exact ⟨(Bool.or_eq_true _ _).mpr (by simpa [hmod] using hadj.2.2), by omega⟩

private lemma clause_int_only_adj (Φ : ThreeSATInstance) {j k : ℕ} (hj : j < Φ.clauses.length)
    (hk : k < 58) (S : Finset ℕ) (hS : ∀ s ∈ S, s < 58) (hno : k ≠ 3 ∧ k ≠ 6 ∧ k ≠ 11 ∧
      k ≠ 14 ∧ k ≠ 19 ∧ k ≠ 22 ∧ k ≠ 46 ∧ k ≠ 47 ∧ k ≠ 48 ∧ k ≠ 49)
    (hchk : ∀ s : Fin 58, (clauseIntDir k s.1 || clauseIntDir s.1 k) = true ↔ s.1 ∈ S) :
    ∀ u : Fin (threeSATToNBC Φ).1, (threeSATToNBC Φ).2.Adj
      ⟨7 + 7 * Φ.numVars + 58 * j + k, by rw [threeSATToNBC_fst]; omega⟩ u ↔
      ∃ s, ∃ (hs : s ∈ S), u = ⟨7 + 7 * Φ.numVars + 58 * j + s,
        by have := hS s hs; rw [threeSATToNBC_fst]; omega⟩ := by
  intro u; rw [threeSATToNBC_adj_iff_bool]; constructor
  · intro hadj; by_cases huo : u.1 < 7 + 7 * Φ.numVars
    · rw [nbcAdjBool_symm, nbcAdjBool_lt_off_clause Φ huo hj hk] at hadj
      rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · obtain ⟨hch, hu_eq⟩ := clause_int_decode hj hk (by omega) hadj
      have hm := (hchk ⟨(u.1 - (7 + 7 * Φ.numVars)) % 58, Nat.mod_lt _ (by omega)⟩).mp hch
      dsimp only at hm
      exact ⟨(u.1 - (7 + 7 * Φ.numVars)) % 58, hm, Fin.ext (by dsimp only; omega)⟩
  · rintro ⟨s, hs, rfl⟩
    exact clause_int_match hj hk (hS s hs) ((hchk ⟨s, hS s hs⟩).mpr hs)

private lemma clause_pair_adj (Φ : ThreeSATInstance) {j k a b : ℕ} (hj : j < Φ.clauses.length)
    (hk : k < 58) (ha : a < 58) (hb : b < 58) (hno : k ≠ 3 ∧ k ≠ 6 ∧ k ≠ 11 ∧ k ≠ 14 ∧
      k ≠ 19 ∧ k ≠ 22 ∧ k ≠ 46 ∧ k ≠ 47 ∧ k ≠ 48 ∧ k ≠ 49)
    (hchk : ∀ s : Fin 58, (clauseIntDir k s.1 || clauseIntDir s.1 k) = true ↔ s.1 = a ∨ s.1 = b) :
    ∀ u : Fin (threeSATToNBC Φ).1, (threeSATToNBC Φ).2.Adj
      ⟨7 + 7 * Φ.numVars + 58 * j + k, by rw [threeSATToNBC_fst]; omega⟩ u ↔
      u = ⟨7 + 7 * Φ.numVars + 58 * j + a, by rw [threeSATToNBC_fst]; omega⟩ ∨
      u = ⟨7 + 7 * Φ.numVars + 58 * j + b, by rw [threeSATToNBC_fst]; omega⟩ := by
  intro u; have hS : ∀ s ∈ ({a, b} : Finset ℕ), s < 58 := fun s hs ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> assumption
  rw [clause_int_only_adj Φ hj hk {a, b} hS hno
    (fun s ↦ by simpa only [Finset.mem_insert, Finset.mem_singleton] using hchk s)]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hs :
      s = a ∨ s = b) with rfl | rfl <;> [left; right] <;> rfl
  · rintro (rfl | rfl) <;> [exact ⟨a, by simp, rfl⟩; exact ⟨b, by simp, rfl⟩]

private lemma clause_one_ext_adj (Φ : ThreeSATInstance) {j k a b d : ℕ}
    (hj : j < Φ.clauses.length) (hk : k < 58) (ha : a < 58) (hb : b < 58) (hd : d < 58)
    (extV : Fin (threeSATToNBC Φ).1) (hext_lt : extV.1 < 7 + 7 * Φ.numVars)
    (hext_iff : ∀ w : Fin (threeSATToNBC Φ).1, w.1 < 7 + 7 * Φ.numVars →
      (nbcAdjBool Φ (7 + 7 * Φ.numVars + 58 * j + k) w.1 = true ↔ w = extV))
    (hchk : ∀ s : Fin 58, (clauseIntDir k s.1 || clauseIntDir s.1 k) = true ↔
      s.1 = a ∨ s.1 = b ∨ s.1 = d) :
    ∀ u : Fin (threeSATToNBC Φ).1, (threeSATToNBC Φ).2.Adj
      ⟨7 + 7 * Φ.numVars + 58 * j + k, by rw [threeSATToNBC_fst]; omega⟩ u ↔
      u = ⟨7 + 7 * Φ.numVars + 58 * j + a, by rw [threeSATToNBC_fst]; omega⟩ ∨
      u = ⟨7 + 7 * Φ.numVars + 58 * j + b, by rw [threeSATToNBC_fst]; omega⟩ ∨ u = extV ∨
      u = ⟨7 + 7 * Φ.numVars + 58 * j + d, by rw [threeSATToNBC_fst]; omega⟩ := by
  intro u; rw [threeSATToNBC_adj_iff_bool]; constructor
  · intro hadj; by_cases huo : u.1 < 7 + 7 * Φ.numVars
    · exact Or.inr (Or.inr (Or.inl ((hext_iff u huo).mp hadj)))
    · obtain ⟨hch, hu_eq⟩ := clause_int_decode hj hk (by omega) hadj
      rcases (hchk ⟨(u.1 - (7 + 7 * Φ.numVars)) % 58, Nat.mod_lt _ (by omega)⟩).mp hch with
        h | h | h
      · left; dsimp only at h; apply Fin.ext; dsimp only; omega
      · right; left; dsimp only at h; apply Fin.ext; dsimp only; omega
      · right; right; right; dsimp only at h; apply Fin.ext; dsimp only; omega
  · rintro (rfl | rfl | h_ext | rfl)
    · exact clause_int_match hj hk ha ((hchk ⟨a, ha⟩).mpr (Or.inl rfl))
    · exact clause_int_match hj hk hb ((hchk ⟨b, hb⟩).mpr (Or.inr (Or.inl rfl)))
    · rw [h_ext]; exact (hext_iff extV hext_lt).mpr rfl
    · exact clause_int_match hj hk hd ((hchk ⟨d, hd⟩).mpr (Or.inr (Or.inr rfl)))

private lemma threeSATToNBC_sound (Φ : ThreeSATInstance)
    (h : threeSATToNBC Φ ∈ nbcLanguage) : Φ ∈ threeSATLanguage := by
  rw [mem_nbcLanguage_iff, PaperLib.SimpleGraph.admitsNBC_iff] at h; obtain ⟨c, hc⟩ := h
  let off := 7 + 7 * Φ.numVars
  let cNat (k : ℕ) : Bool := if hk : k < (threeSATToNBC Φ).1 then c ⟨k, hk⟩ else false
  have hcNat : ∀ {k : ℕ} (hk : k < (threeSATToNBC Φ).1), c ⟨k, hk⟩ = cNat k := fun hk ↦ by
    simp only [cNat, hk, ↓reduceDIte]
  have hc_ne_of_pair : ∀ (v a b : ℕ) (hv : v < (threeSATToNBC Φ).1) (ha : a < (threeSATToNBC Φ).1)
      (hb : b < (threeSATToNBC Φ).1) (hab : a ≠ b) (hnb : ∀ u : Fin (threeSATToNBC Φ).1,
        (threeSATToNBC Φ).2.Adj ⟨v, hv⟩ u ↔ u = ⟨a, ha⟩ ∨ u = ⟨b, hb⟩), cNat b = !(cNat a) := by
    intro v a b hv ha hb hab hnb
    have hne := ne_of_isNBC_pair hc (by simp [Fin.ext_iff, hab]) hnb
    rw [hcNat ha, hcNat hb] at hne; cases hca : cNat a <;> cases hcb : cNat b <;> simp_all
  have hvF : cNat 1 = !(cNat 0) := hc_ne_of_pair 2 0 1 (by rw [threeSATToNBC_fst]; omega)
    (by rw [threeSATToNBC_fst]; omega) (by rw [threeSATToNBC_fst]; omega) (by omega)
    (nbc_t5_v2_adj Φ (k := 0) (by omega))
  have hvar : ∀ i : Fin Φ.numVars, cNat (7 + 7 * i.1 + 1) = !(cNat (7 + 7 * i.1)) := fun i ↦ by
    have hv := hc_ne_of_pair (7 * (i.1 + 1) + 2) (7 * (i.1 + 1)) (7 * (i.1 + 1) + 1)
      (by rw [threeSATToNBC_fst]; omega) (by rw [threeSATToNBC_fst]; omega)
      (by rw [threeSATToNBC_fst]; omega) (by omega) (nbc_t5_v2_adj Φ (k := i.1 + 1) (by omega))
    rwa [show 7 * (i.1 + 1) = 7 + 7 * i.1 by omega] at hv
  let τ : Fin Φ.numVars → Bool := fun i ↦ (cNat (7 + 7 * i.1) == cNat 0)
  have hlit_sat : ∀ (v : Fin Φ.numVars) (pol : Bool),
      cNat (7 + 7 * v.1 + cond pol 0 1) = cNat 0 → τ v = pol := fun v pol hcol ↦ by
    cases pol
    · simp only [Bool.cond_false] at hcol; have hnv := hvar v; rw [hcol] at hnv
      have hneq : cNat (7 + 7 * v.1) ≠ cNat 0 := by cases hct : cNat 0 <;> simp_all
      simp [τ, hneq]
    · simp only [Bool.cond_true, add_zero] at hcol; simp [τ, hcol]
  rw [mem_threeSATLanguage_iff]; refine ⟨τ, fun cl hcl ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcl
  let cb := off + 58 * j; have hb := clauseLit_bounds Φ hj
  have hchk1 : ∀ r' : Fin 3, ∀ s : Fin 58, (clauseIntDir (3 + 8 * r'.1 + 1) s.1 || clauseIntDir
      s.1 (3 + 8 * r'.1 + 1)) = true ↔ s.1 = 3 + 8 * r'.1 ∨ s.1 = 3 + 8 * r'.1 + 2 := by decide
  have hchk2 : ∀ r' : Fin 3, ∀ s : Fin 58, (clauseIntDir (3 + 8 * r'.1 + 2) s.1 || clauseIntDir
      s.1 (3 + 8 * r'.1 + 2)) = true ↔ s.1 = 3 + 8 * r'.1 ∨ s.1 = 3 + 8 * r'.1 + 1 := by decide
  have hchk0 : ∀ r' : Fin 3, ∀ s : Fin 58, (clauseIntDir (3 + 8 * r'.1) s.1 || clauseIntDir s.1
      (3 + 8 * r'.1)) = true ↔ s.1 = 3 + 8 * r'.1 + 1 ∨ s.1 = 3 + 8 * r'.1 + 2 ∨ s.1 = r'.1 := by
    decide
  have h29 : ∀ s : Fin 58, (clauseIntDir 29 s.1 || clauseIntDir s.1 29) = true ↔
      s.1 = 27 ∨ s.1 = 28 := by decide
  have h34 : ∀ s : Fin 58, (clauseIntDir 34 s.1 || clauseIntDir s.1 34) = true ↔
      s.1 ∈ ({0, 1, 27, 38} : Finset ℕ) := by decide
  have h46 : ∀ s : Fin 58, (clauseIntDir 46 s.1 || clauseIntDir s.1 46) = true ↔
      s.1 = 28 ∨ s.1 = 2 ∨ s.1 = 50 := by decide
  have hwire : ∀ r : Fin 3, cNat (cb + r.1) = cNat (7 + 7 * (if r.1 = 0 then clauseLit1Var Φ j
      else if r.1 = 1 then clauseLit2Var Φ j else clauseLit3Var Φ j) + cond (if r.1 = 0 then
      clauseLit1Pol Φ j else if r.1 = 1 then clauseLit2Pol Φ j else clauseLit3Pol Φ j) 0 1) := by
    intro r; let wb := cb + 3 + 8 * r.1
    let litVal := 7 + 7 * (if r.1 = 0 then clauseLit1Var Φ j else if r.1 = 1 then
      clauseLit2Var Φ j else clauseLit3Var Φ j) + cond (if r.1 = 0 then clauseLit1Pol Φ j
      else if r.1 = 1 then clauseLit2Pol Φ j else clauseLit3Pol Φ j) 0 1
    have hlit_lt_off : litVal < off := by
      fin_cases r <;> dsimp [litVal, off] <;> [cases clauseLit1Pol Φ j; cases clauseLit2Pol Φ j;
        cases clauseLit3Pol Φ j] <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
    have hlit_lt : litVal < (threeSATToNBC Φ).1 := by rw [threeSATToNBC_fst]; omega
    let lit : Fin (threeSATToNBC Φ).1 := ⟨litVal, hlit_lt⟩
    have hwb0 : wb < (threeSATToNBC Φ).1 := by dsimp [wb, cb, off]; rw [threeSATToNBC_fst]; omega
    have hwb1 : wb + 1 < (threeSATToNBC Φ).1 := by
      dsimp [wb, cb, off]; rw [threeSATToNBC_fst]; omega
    have hwb2 : wb + 2 < (threeSATToNBC Φ).1 := by
      dsimp [wb, cb, off]; rw [threeSATToNBC_fst]; omega
    have hpr : cb + r.1 < (threeSATToNBC Φ).1 := by dsimp [cb, off]; rw [threeSATToNBC_fst]; omega
    have hnw1 := hc_ne_of_pair (wb + 1) wb (wb + 2) hwb1 hwb0 hwb2 (by omega) fun u ↦ by
      simpa [wb, cb, off, add_assoc] using clause_pair_adj Φ hj
        (by omega : 3 + 8 * r.1 + 1 < 58) (by omega) (by omega) (by omega) (hchk1 r) u
    have hnw2 := hc_ne_of_pair (wb + 2) wb (wb + 1) hwb2 hwb0 hwb1 (by omega) fun u ↦ by
      simpa [wb, cb, off, add_assoc] using clause_pair_adj Φ hj
        (by omega : 3 + 8 * r.1 + 2 < 58) (by omega) (by omega) (by omega) (hchk2 r) u
    have hh1 : ∀ u : Fin (threeSATToNBC Φ).1, (threeSATToNBC Φ).2.Adj ⟨wb, hwb0⟩ u ↔
        u = ⟨wb + 1, hwb1⟩ ∨ u = ⟨wb + 2, hwb2⟩ ∨ u = lit ∨ u = ⟨cb + r.1, hpr⟩ := fun u ↦ by
      simpa [wb, cb, off, add_assoc] using clause_one_ext_adj Φ hj (by omega : 3 + 8 * r.1 < 58)
        (by omega) (by omega) (by omega) lit hlit_lt_off (fun w hw ↦ by
          rw [nbcAdjBool_symm, nbcAdjBool_lt_off_clause Φ hw hj (by omega)]
          fin_cases r <;> dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at * <;>
            simp [Fin.ext_iff, lit, litVal]) (hchk0 r) u
    have hweq : c ⟨wb + 1, hwb1⟩ = c ⟨wb + 2, hwb2⟩ := by rw [hcNat hwb1, hcNat hwb2, hnw1, hnw2]
    have hwb_cb : wb ≥ off := by dsimp [wb, cb]; omega
    have hq := eq_neg_of_isNBC_quad hc (Fin.ne_of_val_ne (by dsimp only; omega))
      (Fin.ne_of_val_ne (by dsimp only [lit]; omega)) (Fin.ne_of_val_ne (by dsimp only [wb]; omega))
      (Fin.ne_of_val_ne (by dsimp only [lit]; omega)) (Fin.ne_of_val_ne (by dsimp only [wb]; omega))
      (Fin.ne_of_val_ne (by dsimp only [lit]; omega)) hh1 hweq
    rw [hcNat hpr, hcNat hlit_lt] at hq; exact hq.2.trans hq.1.symm
  have hy_ne : cNat (cb + 28) = !(cNat (cb + 27)) :=
    hc_ne_of_pair (cb + 29) (cb + 27) (cb + 28) (by dsimp [cb, off]; rw [threeSATToNBC_fst]; omega)
      (by dsimp [cb, off]; rw [threeSATToNBC_fst]; omega)
      (by dsimp [cb, off]; rw [threeSATToNBC_fst]; omega) (by omega)
      (clause_pair_adj Φ hj (by omega : 29 < 58) (by omega) (by omega) (by omega) h29)
  have hnae1 : ∀ u : Fin (threeSATToNBC Φ).1, (threeSATToNBC Φ).2.Adj
      ⟨7 + 7 * Φ.numVars + 58 * j + 34, by rw [threeSATToNBC_fst]; omega⟩ u ↔
      u = ⟨7 + 7 * Φ.numVars + 58 * j + 0, by rw [threeSATToNBC_fst]; omega⟩ ∨
      u = ⟨7 + 7 * Φ.numVars + 58 * j + 1, by rw [threeSATToNBC_fst]; omega⟩ ∨
      u = ⟨7 + 7 * Φ.numVars + 58 * j + 27, by rw [threeSATToNBC_fst]; omega⟩ ∨
      u = ⟨7 + 7 * Φ.numVars + 58 * j + 38, by rw [threeSATToNBC_fst]; omega⟩ := fun u ↦ by
    rw [clause_int_only_adj Φ hj (by omega : 34 < 58) {0, 1, 27, 38} (fun s hs ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> omega) (by omega) h34]
    exact ⟨fun ⟨s, hs, hu⟩ ↦ by rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton]
      using hs : s = 0 ∨ s = 1 ∨ s = 27 ∨ s = 38) with rfl | rfl | rfl | rfl <;>
      [left; (right; left); (right; right; left); (right; right; right)] <;> exact hu,
      fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> [exact ⟨0, by simp, rfl⟩;
        exact ⟨1, by simp, rfl⟩; exact ⟨27, by simp, rfl⟩; exact ⟨38, by simp, rfl⟩]⟩
  have hnae2 := clause_one_ext_adj Φ hj (by omega : 46 < 58) (by omega) (by omega) (by omega)
    ⟨1, by rw [threeSATToNBC_fst]; omega⟩ (by dsimp [off]; omega)
    (fun w hw ↦ by
      rw [nbcAdjBool_symm, nbcAdjBool_lt_off_clause Φ hw hj (by omega)]; simp [Fin.ext_iff]) h46
  have hn1 := not_all_eq_of_isNBC_quad hc (Fin.ne_of_val_ne (by dsimp only; omega))
    (Fin.ne_of_val_ne (by dsimp only; omega)) (Fin.ne_of_val_ne (by dsimp only; omega))
    (Fin.ne_of_val_ne (by dsimp only; omega)) (Fin.ne_of_val_ne (by dsimp only; omega))
    (Fin.ne_of_val_ne (by dsimp only; omega)) hnae1 (!(cNat 0))
  have hn2 := not_all_eq_of_isNBC_quad hc (Fin.ne_of_val_ne (by dsimp only; omega))
    (Fin.ne_of_val_ne (by dsimp only [cb, off]; omega)) (Fin.ne_of_val_ne (by dsimp only; omega))
    (Fin.ne_of_val_ne (by dsimp only [cb, off]; omega)) (Fin.ne_of_val_ne (by dsimp only; omega))
    (Fin.ne_of_val_ne (by dsimp only [cb, off]; omega)) hnae2 (!(cNat 0))
  rw [hcNat (by rw [threeSATToNBC_fst]; omega), hcNat (by rw [threeSATToNBC_fst]; omega),
    hcNat (by rw [threeSATToNBC_fst]; omega)] at hn1
  rw [hcNat (by rw [threeSATToNBC_fst]; omega), hcNat (by rw [threeSATToNBC_fst]; omega),
    hcNat (by rw [threeSATToNBC_fst]; omega)] at hn2
  have hp0 := hwire 0; have hp1 := hwire 1; have hp2 := hwire 2
  have eq_not : ∀ {a b : Bool}, a ≠ b → a = !b := by decide
  have hor : cNat (cb + 0) = cNat 0 ∨ cNat (cb + 1) = cNat 0 ∨ cNat (cb + 2) = cNat 0 := by
    by_contra hcon
    have h0 := eq_not fun h ↦ hcon (Or.inl h); have h1 := eq_not fun h ↦ hcon (Or.inr (Or.inl h))
    have h2 := eq_not fun h ↦ hcon (Or.inr (Or.inr h))
    have hy27 : cNat (cb + 27) = cNat 0 := by by_contra hy; exact hn1 ⟨h0, h1, eq_not hy⟩
    exact hn2 ⟨by rw [hy_ne, hy27], h2, hvF⟩
  rw [ThreeSATClause.satisfies_iff]; rcases hor with h0 | h1 | h2
  · refine Or.inl (hlit_sat _ _ ?_)
    simpa [clauseLit1Var_of_lt hj, clauseLit1Pol_of_lt hj] using hp0.symm.trans h0
  · refine Or.inr (Or.inl (hlit_sat _ _ ?_))
    simpa [clauseLit2Var_of_lt hj, clauseLit2Pol_of_lt hj] using hp1.symm.trans h1
  · refine Or.inr (Or.inr (hlit_sat _ _ ?_))
    simpa [clauseLit3Var_of_lt hj, clauseLit3Pol_of_lt hj] using hp2.symm.trans h2

private def signInt (b : Bool) : ℤ := if b then 1 else -1

private def t5Col (b : Bool) : ℕ → Bool | 0 | 3 => b | 1 | 2 | 4 | 5 => !b | _ => b

private def wireCol (b : Bool) : ℕ → Bool | 0 | 5 | 6 => b | _ => !b

private def naeCol (A B C : Bool) (r : ℕ) : Bool :=
  let t := (A && B) || (A && C) || (B && C)
  match r with | 2 | 3 | 5 | 6 | 9 | 10 => t | _ => !t

private def clauseCol (b0 b1 b2 : Bool) (r : ℕ) : Bool :=
  let y := !(b0 || b1)
  if r = 0 then b0 else if r = 1 then b1 else if r = 2 then b2
  else if r < 11 then wireCol b0 (r - 3) else if r < 19 then wireCol b1 (r - 11)
  else if r < 27 then wireCol b2 (r - 19) else if r < 34 then t5Col y (r - 27)
  else if r < 46 then naeCol b0 b1 y (r - 34) else naeCol (!y) b2 false (r - 46)

private def nbcColorNat (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) (u : ℕ) : Bool :=
  let off := 7 + 7 * Φ.numVars
  if h7 : u < 7 then t5Col true u
  else if h : u < off then t5Col (τ ⟨(u - 7) / 7, by omega⟩) ((u - 7) % 7)
  else let j := (u - off) / 58
       if hj : j < Φ.clauses.length then clauseCol
         (τ (Φ.clauses[j]'hj).1.1 == (Φ.clauses[j]'hj).1.2)
         (τ (Φ.clauses[j]'hj).2.1.1 == (Φ.clauses[j]'hj).2.1.2)
         (τ (Φ.clauses[j]'hj).2.2.1 == (Φ.clauses[j]'hj).2.2.2) ((u - off) % 58)
         else clauseCol false false false ((u - off) % 58)

private lemma sum_signInt_eq_sub {α : Type*} (s : Finset α) (f : α → Bool) :
    ∑ x ∈ s, signInt (f x) =
      ((s.filter fun x ↦ f x = true).card : ℤ) - (s.filter fun x ↦ f x = false).card := by
  have hflt : s.filter (fun x ↦ f x = false) = s.filter (fun x ↦ ¬ f x = true) := by
    ext x; simp only [Finset.mem_filter]; cases f x <;> simp
  have hsplit := (Finset.sum_filter_add_sum_filter_not s (fun x ↦ f x = true)
    (fun x ↦ signInt (f x))).symm
  have h1 : ∑ x ∈ s.filter (fun x ↦ f x = true), signInt (f x) =
      ((s.filter fun x ↦ f x = true).card : ℤ) := by
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]]; simp [signInt]
  have h2 : ∑ x ∈ s.filter (fun x ↦ ¬ f x = true), signInt (f x) =
      -((s.filter fun x ↦ f x = false).card : ℤ) := by
    rw [← hflt, Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]]; simp [signInt]
  rw [h1, h2] at hsplit; rw [hsplit, sub_eq_add_neg]

private lemma neighborBalance_eq_sum_range {N : ℕ} (G : SimpleGraph (Fin N)) (adjB : ℕ → ℕ → Bool)
    (hadj : ∀ u v : Fin N, G.Adj u v ↔ adjB u.1 v.1 = true) (c : ℕ → Bool) (v : Fin N) :
    PaperLib.SimpleGraph.neighborBalance G (fun u ↦ c u.1) v =
      ∑ u ∈ Finset.range N, if adjB v.1 u then signInt (c u) else 0 := by
  classical
  rw [PaperLib.SimpleGraph.neighborBalance_def,
    PaperLib.SimpleGraph.colorNeighborCount_eq_card_filter,
    PaperLib.SimpleGraph.colorNeighborCount_eq_card_filter, ← sum_signInt_eq_sub]
  have hnb : ∑ u ∈ G.neighborFinset v, signInt (c u.1) =
      ∑ u : Fin N, if adjB v.1 u.1 then signInt (c u.1) else 0 := by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u; simp [SimpleGraph.mem_neighborFinset, hadj]
  rw [hnb]; exact Finset.sum_bij (fun (u : Fin N) _ ↦ u.1) (fun u _ ↦ Finset.mem_range.mpr u.2)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun u hu ↦ ⟨⟨u, Finset.mem_range.mp hu⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ rfl

private lemma sum_range_mul (k p : ℕ) (g : ℕ → ℤ) : ∑ u ∈ Finset.range (k * p), g u =
    ∑ i ∈ Finset.range p, ∑ s ∈ Finset.range k, g (k * i + s) := by
  induction p with
  | zero => simp
  | succ p ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma t5_balance (b : Bool) (s₀ : Fin 7) : ∑ s ∈ Finset.range 7,
    (if s₀.1 ≠ s ∧ (t5Dir s₀.1 s || t5Dir s s₀.1) = true then signInt (t5Col b s) else 0) =
      0 := by cases b <;> fin_cases s₀ <;> decide

private def clauseNbrs : ℕ → List ℕ
  | 0 => [3, 6, 34, 35, 36, 37] | 1 => [11, 14, 34, 35, 36, 37] | 2 => [19, 22, 46, 47, 48, 49]
  | 3 => [0, 4, 5] | 4 => [3, 5] | 5 => [3, 4] | 6 => [0, 7, 10]
  | 7 => [6, 8] | 8 => [7, 9] | 9 => [8, 10] | 10 => [6, 9] | 11 => [1, 12, 13]
  | 12 => [11, 13] | 13 => [11, 12] | 14 => [1, 15, 18] | 15 => [14, 16] | 16 => [15, 17]
  | 17 => [16, 18] | 18 => [14, 17] | 19 => [2, 20, 21] | 20 => [19, 21] | 21 => [19, 20]
  | 22 => [2, 23, 26] | 23 => [22, 24] | 24 => [23, 25] | 25 => [24, 26] | 26 => [22, 25]
  | 27 => [28, 29, 30, 33, 34, 35, 36, 37] | 28 => [27, 29, 46, 47, 48, 49] | 29 => [27, 28]
  | 30 => [27, 31] | 31 => [30, 32] | 32 => [31, 33] | 33 => [27, 32]
  | 34 | 35 => [0, 1, 27, 38] | 36 | 37 => [0, 1, 27, 41] | 38 => [34, 35, 39, 40]
  | 39 => [38, 40] | 40 => [38, 39] | 41 => [36, 37, 42, 45] | 42 => [41, 43] | 43 => [42, 44]
  | 44 => [43, 45] | 45 => [41, 44] | 46 | 47 => [2, 28, 50] | 48 | 49 => [2, 28, 53]
  | 50 => [46, 47, 51, 52] | 51 => [50, 52] | 52 => [50, 51] | 53 => [48, 49, 54, 57]
  | 54 => [53, 55] | 55 => [54, 56] | 56 => [55, 57] | 57 => [53, 56] | _ => []

private lemma sum_toFinset_eq {α : Type*} [DecidableEq α] (g : α → ℤ) :
    ∀ L : List α, L.Nodup → ∑ x ∈ L.toFinset, g x = (L.map g).sum
  | [], _ => by simp
  | a :: t, h => by
    rw [List.nodup_cons] at h; rw [List.toFinset_cons, Finset.sum_insert (by simp [h.1]),
      sum_toFinset_eq g t h.2, List.map_cons, List.sum_cons]

private lemma clauseCol_internal_balance (b0 b1 b2 : Bool)
    (hsat : b0 = true ∨ b1 = true ∨ b2 = true) (r₀ : Fin 58) :
    (if r₀.1 = 46 ∨ r₀.1 = 47 ∨ r₀.1 = 48 ∨ r₀.1 = 49 then (-1 : ℤ) else 0) +
    (if r₀.1 = 3 ∨ r₀.1 = 6 then signInt b0 else if r₀.1 = 11 ∨ r₀.1 = 14 then signInt b1 else
     if r₀.1 = 19 ∨ r₀.1 = 22 then signInt b2 else 0) +
    ∑ r ∈ Finset.range 58, (if r₀.1 ≠ r ∧ (clauseIntDir r₀.1 r || clauseIntDir r r₀.1) = true
       then signInt (clauseCol b0 b1 b2 r) else 0) = 0 := by
  have hnd : ∀ x : Fin 58, (clauseNbrs x.1).Nodup := by decide
  have hbd : ∀ x : Fin 58, ∀ r ∈ clauseNbrs x.1, r < 58 := by decide
  have hiff : ∀ x r : Fin 58, (decide (x.1 ≠ r.1) && (clauseIntDir x.1 r.1 ||
      clauseIntDir r.1 x.1)) = true ↔ r.1 ∈ clauseNbrs x.1 := by intro x; fin_cases x <;> decide
  have hsum : ∑ r ∈ Finset.range 58, (if r₀.1 ≠ r ∧ (clauseIntDir r₀.1 r ||
        clauseIntDir r r₀.1) = true then signInt (clauseCol b0 b1 b2 r) else 0) =
      ((clauseNbrs r₀.1).map (fun r ↦ signInt (clauseCol b0 b1 b2 r))).sum := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, show (Finset.range 58).filter
        (fun r ↦ r₀.1 ≠ r ∧ (clauseIntDir r₀.1 r || clauseIntDir r r₀.1) = true) =
        (clauseNbrs r₀.1).toFinset from by
      ext r; simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      refine ⟨fun ⟨hr, h1, h2⟩ ↦ (hiff r₀ ⟨r, hr⟩).mp (by simp [h1, h2]), fun h ↦ ?_⟩
      have hr : r < 58 := hbd r₀ r h; have hm := (hiff r₀ ⟨r, hr⟩).mpr h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hm
      exact ⟨hr, hm.1, (Bool.or_eq_true _ _).mpr hm.2⟩, sum_toFinset_eq _ _ (hnd r₀)]
  rw [hsum]; cases b0 <;> cases b1 <;> cases b2; · simp at hsat
  all_goals fin_cases r₀ <;> decide

private def clauseExtMask (eq0 eq1 eq2 eqF : Bool) (r : ℕ) : Bool :=
  (eq0 && (decide (r = 3) || decide (r = 6))) || (eq1 && (decide (r = 11) || decide (r = 14))) ||
  (eq2 && (decide (r = 19) || decide (r = 22))) ||
  (eqF && (decide (r = 46) || decide (r = 47) || decide (r = 48) || decide (r = 49)))

private lemma sum_range58_pair_ite (a c : ℕ) (ha : a < 58) (hc : c < 58) (hac : a ≠ c)
    (x : Bool) (g : ℕ → ℤ) : ∑ r ∈ Finset.range 58,
      (if x && (decide (r = a) || decide (r = c)) then g r else 0) =
      if x then g a + g c else 0 := by
  cases x; · simp
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hflt : (Finset.range 58).filter (fun r ↦ decide (r = a) || decide (r = c)) = {a, c} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Bool.or_eq_true,
        decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]; omega
    simp only [Bool.true_and, ↓reduceIte]; rw [hflt, Finset.sum_pair hac]

private lemma clauseExtMask_sum_zero (eq0 eq1 eq2 eqF b0 b1 b2 : Bool) : ∑ r ∈ Finset.range 58,
    (if clauseExtMask eq0 eq1 eq2 eqF r then signInt (clauseCol b0 b1 b2 r) else 0) = 0 := by
  have hpt : ∀ r ∈ Finset.range 58, (if clauseExtMask eq0 eq1 eq2 eqF r then
      signInt (clauseCol b0 b1 b2 r) else 0) = (if eq0 && (decide (r = 3) || decide (r = 6))
      then signInt (clauseCol b0 b1 b2 r) else 0) + (if eq1 && (decide (r = 11) || decide (r = 14))
      then signInt (clauseCol b0 b1 b2 r) else 0) + (if eq2 && (decide (r = 19) || decide (r = 22))
      then signInt (clauseCol b0 b1 b2 r) else 0) + (if eqF && (decide (r = 46) || decide (r = 47))
      then signInt (clauseCol b0 b1 b2 r) else 0) + (if eqF && (decide (r = 48) || decide (r = 49))
      then signInt (clauseCol b0 b1 b2 r) else 0) := fun r _ ↦ by
    by_cases hr : r = 3 ∨ r = 6 ∨ r = 11 ∨ r = 14 ∨ r = 19 ∨ r = 22 ∨ r = 46 ∨ r = 47 ∨
        r = 48 ∨ r = 49
    · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [clauseExtMask]
    · push Not at hr; simp [clauseExtMask, hr]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, sum_range58_pair_ite 3 6 (by omega) (by omega)
    (by omega), sum_range58_pair_ite 11 14 (by omega) (by omega) (by omega), sum_range58_pair_ite 19
    22 (by omega) (by omega) (by omega), sum_range58_pair_ite 46 47 (by omega) (by omega)
    (by omega), sum_range58_pair_ite 48 49 (by omega) (by omega) (by omega)]
  have hpairs : (signInt (clauseCol b0 b1 b2 3) + signInt (clauseCol b0 b1 b2 6) = 0) ∧
      (signInt (clauseCol b0 b1 b2 11) + signInt (clauseCol b0 b1 b2 14) = 0) ∧
      (signInt (clauseCol b0 b1 b2 19) + signInt (clauseCol b0 b1 b2 22) = 0) ∧
      (signInt (clauseCol b0 b1 b2 46) + signInt (clauseCol b0 b1 b2 47) +
        (signInt (clauseCol b0 b1 b2 48) + signInt (clauseCol b0 b1 b2 49)) = 0) := by
    cases b0 <;> cases b1 <;> cases b2 <;> decide
  cases eq0 <;> cases eq1 <;> cases eq2 <;> cases eqF <;> simp [hpairs]

private lemma nbcColorNat_var (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (i : Fin Φ.numVars) {s : ℕ} (hs : s < 7) :
    nbcColorNat Φ τ (7 + 7 * i.1 + s) = t5Col (τ i) s := by
  have hi2 := i.2; dsimp only [nbcColorNat]
  simp only [show ¬ (7 + 7 * i.1 + s < 7) by omega, show 7 + 7 * i.1 + s < 7 + 7 * Φ.numVars by
    omega, ↓reduceDIte, show (7 + 7 * i.1 + s - 7) % 7 = s by omega]
  exact congrArg (fun x ↦ t5Col (τ x) s) (Fin.ext (by dsimp only; omega))

private lemma nbcColorNat_lit (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (w : Fin Φ.numVars) (pol : Bool) :
    nbcColorNat Φ τ (7 + 7 * w.1 + cond pol 0 1) = (τ w == pol) := by
  cases pol
  · simp only [Bool.cond_false]; rw [nbcColorNat_var Φ τ w (by omega)]; cases τ w <;> rfl
  · simp only [Bool.cond_true, add_zero]
    have h := nbcColorNat_var Φ τ w (s := 0) (by omega); rw [add_zero] at h; rw [h]
    cases τ w <;> rfl

private lemma nbcColorNat_clause (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    {j r : ℕ} (hj : j < Φ.clauses.length) (hr : r < 58) : nbcColorNat Φ τ
      (7 + 7 * Φ.numVars + 58 * j + r) = clauseCol
      (τ (Φ.clauses[j]'hj).1.1 == (Φ.clauses[j]'hj).1.2)
      (τ (Φ.clauses[j]'hj).2.1.1 == (Φ.clauses[j]'hj).2.1.2)
      (τ (Φ.clauses[j]'hj).2.2.1 == (Φ.clauses[j]'hj).2.2.2) r := by
  dsimp only [nbcColorNat]; simp only [show ¬ (7 + 7 * Φ.numVars + 58 * j + r < 7) by omega,
    show ¬ (7 + 7 * Φ.numVars + 58 * j + r < 7 + 7 * Φ.numVars) by omega, ↓reduceDIte,
    show (7 + 7 * Φ.numVars + 58 * j + r - (7 + 7 * Φ.numVars)) / 58 = j by omega,
    show (7 + 7 * Φ.numVars + 58 * j + r - (7 + 7 * Φ.numVars)) % 58 = r by omega, hj]

private lemma nbcAdjBool_lt_off_diff_block (Φ : ThreeSATInstance) {v w : ℕ}
    (hv : v < 7 + 7 * Φ.numVars) (hw : w < 7 + 7 * Φ.numVars) (hdiv : v / 7 ≠ w / 7) :
    nbcAdjBool Φ v w = false := by
  rw [Bool.eq_false_iff, ne_eq, nbcAdjBool_t5_t5 Φ hv hw]; exact fun ⟨_, h, _⟩ ↦ hdiv h

private lemma nbc_complete_clause_lt_off (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    {v j : ℕ} (hv : v < 7 + 7 * Φ.numVars) (hj : j < Φ.clauses.length) : ∑ r ∈ Finset.range 58,
      (if nbcAdjBool Φ v (7 + 7 * Φ.numVars + 58 * j + r) then signInt (nbcColorNat Φ τ
        (7 + 7 * Φ.numVars + 58 * j + r)) else 0) = 0 := by
  let off := 7 + 7 * Φ.numVars
  let b0 := (τ (Φ.clauses[j]'hj).1.1 == (Φ.clauses[j]'hj).1.2)
  let b1 := (τ (Φ.clauses[j]'hj).2.1.1 == (Φ.clauses[j]'hj).2.1.2)
  let b2 := (τ (Φ.clauses[j]'hj).2.2.1 == (Φ.clauses[j]'hj).2.2.2)
  let l0 := 7 + 7 * clauseLit1Var Φ j + cond (clauseLit1Pol Φ j) 0 1
  let l1 := 7 + 7 * clauseLit2Var Φ j + cond (clauseLit2Pol Φ j) 0 1
  let l2 := 7 + 7 * clauseLit3Var Φ j + cond (clauseLit3Pol Φ j) 0 1
  have heq : ∀ r ∈ Finset.range 58, (if nbcAdjBool Φ v (off + 58 * j + r) then signInt
      (nbcColorNat Φ τ (off + 58 * j + r)) else 0) = if clauseExtMask (decide (v = l0))
      (decide (v = l1)) (decide (v = l2)) (decide (v = 1)) r then signInt (clauseCol b0 b1 b2 r)
      else 0 := fun r hr ↦ by
    have hr58 : r < 58 := Finset.mem_range.mp hr
    rw [nbcColorNat_clause Φ τ hj hr58, show nbcAdjBool Φ v (off + 58 * j + r) =
        clauseExtMask (decide (v = l0)) (decide (v = l1)) (decide (v = l2)) (decide (v = 1)) r by
      apply Bool.eq_iff_iff.mpr; rw [nbcAdjBool_lt_off_clause Φ hv hj hr58]
      simp only [clauseExtMask, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; tauto]
  rw [Finset.sum_congr rfl heq]; exact clauseExtMask_sum_zero _ _ _ _ b0 b1 b2

private lemma nbc_complete_t5_block (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    {v k : ℕ} (hv : v < 7 + 7 * Φ.numVars) (hk : v / 7 = k) (hk2 : 7 * k + 6 < 7 + 7 * Φ.numVars)
    (b : Bool) (hcol : ∀ s < 7, nbcColorNat Φ τ (7 * k + s) = t5Col b s) : ∑ s ∈ Finset.range 7,
      (if nbcAdjBool Φ v (7 * k + s) then signInt (nbcColorNat Φ τ (7 * k + s)) else 0) = 0 := by
  let s₀ : Fin 7 := ⟨v % 7, Nat.mod_lt _ (by omega)⟩
  have heq : ∀ s ∈ Finset.range 7, (if nbcAdjBool Φ v (7 * k + s) then signInt (nbcColorNat Φ τ
      (7 * k + s)) else 0) = if s₀.1 ≠ s ∧ (t5Dir s₀.1 s || t5Dir s s₀.1) = true then
      signInt (t5Col b s) else 0 := by
    intro s hs; have hs7 : s < 7 := Finset.mem_range.mp hs; rw [hcol s hs7]
    have hbadj : nbcAdjBool Φ v (7 * k + s) = true ↔
        s₀.1 ≠ s ∧ (t5Dir s₀.1 s || t5Dir s s₀.1) = true := by
      rw [nbcAdjBool_t5_t5 Φ hv (by omega), show (7 * k + s) / 7 = k by omega,
        show (7 * k + s) % 7 = s by omega, Bool.or_eq_true]
      have hv_eq : v = 7 * k + s₀.1 := by dsimp [s₀]; omega
      have hs0 : s₀.1 = v % 7 := rfl
      refine ⟨fun ⟨hne, _, ht⟩ ↦ ⟨by omega, ht⟩, fun ⟨hne, ht⟩ ↦ ⟨by omega, by omega, ht⟩⟩
    by_cases hbt : nbcAdjBool Φ v (7 * k + s) = true
    · simp [hbt, hbadj.mp hbt]
    · have hbf : nbcAdjBool Φ v (7 * k + s) = false := Bool.eq_false_iff.mpr hbt
      have hnot : ¬ (s₀.1 ≠ s ∧ (t5Dir s₀.1 s || t5Dir s s₀.1) = true) := mt hbadj.mpr hbt
      simp only [hbf, Bool.false_eq_true, hnot, ↓reduceIte]
  rw [Finset.sum_congr rfl heq]; exact t5_balance b s₀

private lemma nbc_sum_var_target (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (v w : ℕ) (hw1 : 7 ≤ w) (hw2 : w < 7 + 7 * Φ.numVars) (b : Bool) (hcol : nbcColorNat Φ τ w = b)
    (hiff : ∀ u, 7 ≤ u → u < 7 + 7 * Φ.numVars → (nbcAdjBool Φ v u = true ↔ u = w)) :
    (∑ i ∈ Finset.range Φ.numVars, ∑ s ∈ Finset.range 7, if nbcAdjBool Φ v (7 + 7 * i + s) then
      signInt (nbcColorNat Φ τ (7 + 7 * i + s)) else 0) = signInt b := by
  let iw := (w - 7) / 7; let sw := (w - 7) % 7
  have hiw : iw < Φ.numVars := by dsimp [iw]; omega
  have hsw : sw < 7 := Nat.mod_lt _ (by omega)
  have hw_eq : 7 + 7 * iw + sw = w := by dsimp [iw, sw]; omega
  rw [← hcol, Finset.sum_eq_single iw]
  · rw [Finset.sum_eq_single sw]
    · rw [(hiff _ (by omega) (by omega)).mpr hw_eq, hw_eq]; simp
    · intro s hs hne; have := Finset.mem_range.mp hs
      have hf : nbcAdjBool Φ v (7 + 7 * iw + s) = false := Bool.eq_false_iff.mpr fun h ↦ hne (by
        have := (hiff _ (by omega) (by omega)).mp h; omega)
      simp [hf]
    · intro h; exact (h (Finset.mem_range.mpr hsw)).elim
  · intro i hi_mem hi; have hi_lt : i < Φ.numVars := Finset.mem_range.mp hi_mem
    refine Finset.sum_eq_zero fun s hs ↦ ?_; have := Finset.mem_range.mp hs
    have hf : nbcAdjBool Φ v (7 + 7 * i + s) = false := Bool.eq_false_iff.mpr fun h ↦ hi (by
      have heq := (hiff _ (by omega) (by omega)).mp h; dsimp only [iw] at *; omega)
    simp [hf]
  · intro h; exact (h (Finset.mem_range.mpr hiw)).elim

private lemma nbc_complete_clause_vertex (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ) {v : ℕ} (hv1 : 7 + 7 * Φ.numVars ≤ v)
    (hv2 : v < 7 + 7 * Φ.numVars + 58 * Φ.clauses.length) :
    let off := 7 + 7 * Φ.numVars
    let f := fun u ↦ if nbcAdjBool Φ v u then signInt (nbcColorNat Φ τ u) else 0
    (∑ s ∈ Finset.range 7, f s) + (∑ i ∈ Finset.range Φ.numVars, ∑ s ∈ Finset.range 7,
      f (7 + 7 * i + s)) + (∑ j ∈ Finset.range Φ.clauses.length, ∑ r ∈ Finset.range 58,
      f (off + 58 * j + r)) = 0 := by
  intro off f; let j₀ := (v - off) / 58
  let r₀ : Fin 58 := ⟨(v - off) % 58, Nat.mod_lt _ (by omega)⟩
  have hj₀ : j₀ < Φ.clauses.length := by dsimp [j₀]; omega
  have hv_eq : v = off + 58 * j₀ + r₀.1 := by dsimp [j₀, r₀]; omega
  let b0 := (τ (Φ.clauses[j₀]'hj₀).1.1 == (Φ.clauses[j₀]'hj₀).1.2)
  let b1 := (τ (Φ.clauses[j₀]'hj₀).2.1.1 == (Φ.clauses[j₀]'hj₀).2.1.2)
  let b2 := (τ (Φ.clauses[j₀]'hj₀).2.2.1 == (Φ.clauses[j₀]'hj₀).2.2.2)
  let l0 := 7 + 7 * clauseLit1Var Φ j₀ + cond (clauseLit1Pol Φ j₀) 0 1
  let l1 := 7 + 7 * clauseLit2Var Φ j₀ + cond (clauseLit2Pol Φ j₀) 0 1
  let l2 := 7 + 7 * clauseLit3Var Φ j₀ + cond (clauseLit3Pol Φ j₀) 0 1
  have hadj_lt : ∀ {w : ℕ}, w < off → (nbcAdjBool Φ v w = true ↔ ((r₀.1 = 3 ∨ r₀.1 = 6) ∧
      w = l0) ∨ ((r₀.1 = 11 ∨ r₀.1 = 14) ∧ w = l1) ∨ ((r₀.1 = 19 ∨ r₀.1 = 22) ∧ w = l2) ∨
      ((r₀.1 = 46 ∨ r₀.1 = 47 ∨ r₀.1 = 48 ∨ r₀.1 = 49) ∧ w = 1)) := fun hw ↦ by
    rw [hv_eq, nbcAdjBool_symm]; exact nbcAdjBool_lt_off_clause Φ hw hj₀ r₀.2
  have hb := clauseLit_bounds Φ hj₀
  have ha_val : ∑ s ∈ Finset.range 7, f s = if r₀.1 = 46 ∨ r₀.1 = 47 ∨ r₀.1 = 48 ∨ r₀.1 = 49
      then (-1 : ℤ) else 0 := by
    rw [Finset.sum_eq_single 1 (fun s hs hs1 ↦ by
      have := Finset.mem_range.mp hs; have hf : nbcAdjBool Φ v s = false := by
        rw [Bool.eq_false_iff, ne_eq, hadj_lt (w := s) (by dsimp [off]; omega)]
        rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> [omega; omega; omega; exact hs1 h]
      simp [f, hf]) (by simp)]
    dsimp only [f]; by_cases hr46 : r₀.1 = 46 ∨ r₀.1 = 47 ∨ r₀.1 = 48 ∨ r₀.1 = 49
    · rw [(hadj_lt (w := 1) (by dsimp [off]; omega)).mpr (Or.inr (Or.inr (Or.inr ⟨hr46, rfl⟩)))]
      simp [hr46, nbcColorNat, t5Col, signInt]
    · have hf : nbcAdjBool Φ v 1 = false := by
        rw [Bool.eq_false_iff, ne_eq, hadj_lt (w := 1) (by dsimp [off]; omega)]
        rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hr', _⟩) <;> [omega; omega; omega; exact hr46 hr']
      simp [hf, hr46]
  have hvar_hit : ∀ (w : ℕ) (hw1 : 7 ≤ w) (hw2 : w < off) (b : Bool), nbcColorNat Φ τ w = b →
      (∀ u < off, nbcAdjBool Φ v u = true ↔ u = w) → ∑ i ∈ Finset.range Φ.numVars,
        ∑ s ∈ Finset.range 7, f (7 + 7 * i + s) = signInt b :=
    fun w hw1 hw2 b hbcol hiff ↦ nbc_sum_var_target Φ τ v w hw1 hw2 b hbcol fun u _ hu2 ↦ hiff u hu2
  have hvar_val : ∑ i ∈ Finset.range Φ.numVars, ∑ s ∈ Finset.range 7, f (7 + 7 * i + s) =
      if r₀.1 = 3 ∨ r₀.1 = 6 then signInt b0 else if r₀.1 = 11 ∨ r₀.1 = 14 then signInt b1 else
      if r₀.1 = 19 ∨ r₀.1 = 22 then signInt b2 else 0 := by
    by_cases h0 : r₀.1 = 3 ∨ r₀.1 = 6
    · simpa [f, h0] using hvar_hit l0 hb.1 hb.2.1 b0 (by
        dsimp only [l0, b0]; rw [clauseLit1Var_of_lt hj₀, clauseLit1Pol_of_lt hj₀]
        exact nbcColorNat_lit Φ τ _ _)
        fun u hu2 ↦ by rw [hadj_lt hu2]; exact ⟨fun h ↦ by
          rcases h with ⟨_, h⟩ | ⟨hr', _⟩ | ⟨hr', _⟩ | ⟨_, h⟩ <;> first | exact h | omega,
          fun h ↦ Or.inl ⟨h0, h⟩⟩
    · by_cases h1 : r₀.1 = 11 ∨ r₀.1 = 14
      · simpa [f, h0, h1] using hvar_hit l1 hb.2.2.2.1 hb.2.2.2.2.1 b1 (by
          dsimp only [l1, b1]; rw [clauseLit2Var_of_lt hj₀, clauseLit2Pol_of_lt hj₀]
          exact nbcColorNat_lit Φ τ _ _)
          fun u hu2 ↦ by rw [hadj_lt hu2]; exact ⟨fun h ↦ by
            rcases h with ⟨hr', _⟩ | ⟨_, h⟩ | ⟨hr', _⟩ | ⟨_, h⟩ <;> first | exact h | omega,
            fun h ↦ Or.inr (Or.inl ⟨h1, h⟩)⟩
      · by_cases h2 : r₀.1 = 19 ∨ r₀.1 = 22
        · simpa [f, h0, h1, h2] using hvar_hit l2 hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.1 b2
            (by dsimp only [l2, b2]; rw [clauseLit3Var_of_lt hj₀, clauseLit3Pol_of_lt hj₀]
                exact nbcColorNat_lit Φ τ _ _)
            fun u hu2 ↦ by rw [hadj_lt hu2]; exact ⟨fun h ↦ by
              rcases h with ⟨hr', _⟩ | ⟨hr', _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> first | exact h | omega,
              fun h ↦ Or.inr (Or.inr (Or.inl ⟨h2, h⟩))⟩
        · simp only [h0, h1, h2, ↓reduceIte]
          refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun s hs ↦ ?_
          have hi_lt : i < Φ.numVars := Finset.mem_range.mp hi
          have hs7 : s < 7 := Finset.mem_range.mp hs
          have hf : nbcAdjBool Φ v (7 + 7 * i + s) = false := by
            rw [Bool.eq_false_iff, ne_eq, hadj_lt (w := 7 + 7 * i + s) (by dsimp [off]; omega)]
            rintro (⟨hr', _⟩ | ⟨hr', _⟩ | ⟨hr', _⟩ | ⟨_, h⟩) <;> omega
          simp [f, hf]
  have hcl_val : ∑ j ∈ Finset.range Φ.clauses.length, ∑ r ∈ Finset.range 58,
      f (off + 58 * j + r) = ∑ r ∈ Finset.range 58, if r₀.1 ≠ r ∧
        (clauseIntDir r₀.1 r || clauseIntDir r r₀.1) = true then signInt (clauseCol b0 b1 b2 r)
        else 0 := by
    rw [Finset.sum_eq_single j₀]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_; have hr58 : r < 58 := Finset.mem_range.mp hr
      dsimp only [f]; rw [nbcColorNat_clause Φ τ hj₀ hr58]
      have hbadj : nbcAdjBool Φ v (off + 58 * j₀ + r) = true ↔
          r₀.1 ≠ r ∧ (clauseIntDir r₀.1 r || clauseIntDir r r₀.1) = true := by
        rw [nbcAdjBool_clause_clause Φ hv1 hv2 (by dsimp [off]; omega) (by dsimp [off]; omega),
          show (v - (7 + 7 * Φ.numVars)) / 58 = j₀ by rfl, show (v - (7 + 7 * Φ.numVars)) % 58 =
            r₀.1 by rfl, show (off + 58 * j₀ + r - (7 + 7 * Φ.numVars)) / 58 = j₀ by
            dsimp [off]; omega, show (off + 58 * j₀ + r - (7 + 7 * Φ.numVars)) % 58 = r by
            dsimp [off]; omega, Bool.or_eq_true]
        simp [hv_eq]
      by_cases hbt : nbcAdjBool Φ v (off + 58 * j₀ + r) = true
      · simp only [hbt, ↓reduceIte, b0, b1, b2]; split_ifs with hcond
        · rfl
        · exact (hcond (hbadj.mp hbt)).elim
      · simp only [hbt, Bool.false_eq_true, mt hbadj.mpr hbt, ↓reduceIte]
    · intro j hj hne; refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hj_lt : j < Φ.clauses.length := Finset.mem_range.mp hj
      have hr58 : r < 58 := Finset.mem_range.mp hr
      have hf : nbcAdjBool Φ v (off + 58 * j + r) = false := by
        rw [Bool.eq_false_iff, ne_eq, nbcAdjBool_clause_clause Φ hv1 hv2 (by dsimp [off]; omega)
          (by dsimp [off]; omega)]
        rintro ⟨_, hdiv, _⟩; exact hne ((by dsimp [off]; omega :
          (off + 58 * j + r - (7 + 7 * Φ.numVars)) / 58 = j).symm.trans hdiv.symm)
      simp [f, hf]
    · intro h; exact (h (Finset.mem_range.mpr hj₀)).elim
  rw [ha_val, hvar_val, hcl_val]
  have hsat_b : b0 = true ∨ b1 = true ∨ b2 = true := by
    simpa [b0, b1, b2, beq_iff_eq] using
      ThreeSATClause.satisfies_iff.mp (hτ (Φ.clauses[j₀]'hj₀) (List.getElem_mem hj₀))
  exact clauseCol_internal_balance b0 b1 b2 hsat_b r₀

private lemma threeSATToNBC_complete (Φ : ThreeSATInstance)
    (h : Φ ∈ threeSATLanguage) : threeSATToNBC Φ ∈ nbcLanguage := by
  rw [mem_threeSATLanguage_iff] at h; obtain ⟨τ, hτ⟩ := h
  rw [mem_nbcLanguage_iff, PaperLib.SimpleGraph.admitsNBC_iff]
  let off := 7 + 7 * Φ.numVars; let N := (threeSATToNBC Φ).1
  refine ⟨fun u ↦ nbcColorNat Φ τ u.1,
    PaperLib.SimpleGraph.isNBC_iff_neighborBalance_eq_zero.mpr fun v ↦ ?_⟩
  rw [neighborBalance_eq_sum_range _ (nbcAdjBool Φ) (threeSATToNBC_adj_iff_bool Φ)
    (nbcColorNat Φ τ) v]
  let f : ℕ → ℤ := fun u ↦ if nbcAdjBool Φ v.1 u then signInt (nbcColorNat Φ τ u) else 0
  have hsplit : ∑ u ∈ Finset.range N, f u = (∑ s ∈ Finset.range 7, f s) + (∑ i ∈
      Finset.range Φ.numVars, ∑ s ∈ Finset.range 7, f (7 + 7 * i + s)) +
      (∑ j ∈ Finset.range Φ.clauses.length, ∑ r ∈ Finset.range 58, f (off + 58 * j + r)) := by
    have hN : N = 7 + 7 * Φ.numVars + 58 * Φ.clauses.length := rfl
    rw [hN, Finset.sum_range_add, Finset.sum_range_add, sum_range_mul, sum_range_mul]
    simp only [off, add_assoc]
  rw [hsplit]; by_cases hv7 : v.1 < 7
  · have ha : ∑ s ∈ Finset.range 7, f s = 0 := by
      simpa [f] using nbc_complete_t5_block Φ τ (v := v.1) (k := 0) (by omega)
        (Nat.div_eq_of_lt hv7) (by omega) true fun s hs ↦ by simp [nbcColorNat, hs]
    have hv0 : ∀ i ∈ Finset.range Φ.numVars, ∑ s ∈ Finset.range 7, f (7 + 7 * i + s) = 0 :=
      fun i hi ↦ Finset.sum_eq_zero fun s hs ↦ by
        have hi_lt : i < Φ.numVars := Finset.mem_range.mp hi
        have hs7 : s < 7 := Finset.mem_range.mp hs
        simp [f, nbcAdjBool_lt_off_diff_block Φ (v := v.1) (w := 7 + 7 * i + s) (by omega)
          (by omega) (by omega)]
    have hcl0 : ∀ j ∈ Finset.range Φ.clauses.length, ∑ r ∈ Finset.range 58, f (off + 58 * j + r) =
        0 := fun j hj ↦ nbc_complete_clause_lt_off Φ τ (by omega) (Finset.mem_range.mp hj)
    rw [ha, Finset.sum_eq_zero hv0, Finset.sum_eq_zero hcl0]; ring
  · by_cases hvoff : v.1 < off
    · let i₀ : Fin Φ.numVars := ⟨(v.1 - 7) / 7, by dsimp [off] at hvoff; omega⟩
      have ha0 : ∑ s ∈ Finset.range 7, f s = 0 := Finset.sum_eq_zero fun s hs ↦ by
        have hs7 : s < 7 := Finset.mem_range.mp hs
        simp [f, nbcAdjBool_lt_off_diff_block Φ (v := v.1) (w := s) hvoff (by omega) (by omega)]
      have hv_sum : ∑ i ∈ Finset.range Φ.numVars, ∑ s ∈ Finset.range 7, f (7 + 7 * i + s) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi_lt : i < Φ.numVars := Finset.mem_range.mp hi
        by_cases hii : i = i₀.1
        · subst hii
          simpa [f, show ∀ s, 7 + 7 * i₀.1 + s = 7 * (i₀.1 + 1) + s by intro s; omega] using
            nbc_complete_t5_block Φ τ (v := v.1) (k := i₀.1 + 1) hvoff
              (by dsimp only [i₀]; omega) (by dsimp [off] at hvoff; omega) (τ i₀) fun s hs ↦ by
                rw [show 7 * (i₀.1 + 1) + s = 7 + 7 * i₀.1 + s by omega]
                exact nbcColorNat_var Φ τ i₀ hs
        · refine Finset.sum_eq_zero fun s hs ↦ ?_; have hs7 : s < 7 := Finset.mem_range.mp hs
          simp [f, nbcAdjBool_lt_off_diff_block Φ (v := v.1) (w := 7 + 7 * i + s) hvoff
            (by omega) (by dsimp [i₀] at hii; omega)]
      have hcl0 : ∀ j ∈ Finset.range Φ.clauses.length, ∑ r ∈ Finset.range 58, f (off + 58 * j + r) =
          0 := fun j hj ↦ nbc_complete_clause_lt_off Φ τ hvoff (Finset.mem_range.mp hj)
      rw [ha0, hv_sum, Finset.sum_eq_zero hcl0]; ring
    · exact nbc_complete_clause_vertex Φ τ hτ (by omega) ((threeSATToNBC_fst Φ) ▸ v.2)

/-- Exact Karp soundness and completeness: `threeSATToNBC Φ` admits a neighborhood balanced
coloring if and only if `Φ` is satisfiable. -/
theorem threeSATToNBC_mem_iff (Φ : ThreeSATInstance) :
    threeSATToNBC Φ ∈ nbcLanguage ↔ Φ ∈ threeSATLanguage :=
  ⟨threeSATToNBC_sound Φ, threeSATToNBC_complete Φ⟩

/-! ### Section 5: Polynomial-Time Computability and Unconditional $\mathrm{NP}$-Completeness -/

private lemma computableInPolyTime_t5Dir : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit)
    encodeBool (fun p : ℕ × ℕ ↦ t5Dir p.1 p.2) := by
  let ha : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit Prod.fst := pfst
  let hb : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit Prod.snd := psnd
  have hc0 := (peq ha (pconst 0)).and ((((peq hb (pconst 1)).or (peq hb (pconst 2))).or
    (peq hb (pconst 3))).or (peq hb (pconst 6)))
  exact ((((hc0.or ((peq ha (pconst 1)).and (peq hb (pconst 2)))).or ((peq ha (pconst 3)).and
    (peq hb (pconst 4)))).or ((peq ha (pconst 4)).and (peq hb (pconst 5)))).or
    ((peq ha (pconst 5)).and (peq hb (pconst 6)))).of_eq fun ⟨_, _⟩ ↦ rfl

private lemma computableInPolyTime_wireBodyDir : ComputableInPolyTime
    (encodeProdList unaryUnit unaryUnit) encodeBool (fun p : ℕ × ℕ ↦ wireBodyDir p.1 p.2) := by
  let ha : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit Prod.fst := pfst
  let hb : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit Prod.snd := psnd
  have hc0 := (peq ha (pconst 0)).and ((peq hb (pconst 1)).or (peq hb (pconst 2)))
  have hc3 := (peq ha (pconst 3)).and ((peq hb (pconst 4)).or (peq hb (pconst 7)))
  exact (((((hc0.or ((peq ha (pconst 1)).and (peq hb (pconst 2)))).or hc3).or
    ((peq ha (pconst 4)).and (peq hb (pconst 5)))).or ((peq ha (pconst 5)).and
    (peq hb (pconst 6)))).or ((peq ha (pconst 6)).and (peq hb (pconst 7)))).of_eq
    fun ⟨_, _⟩ ↦ rfl

private lemma computableInPolyTime_naeBodyDir : ComputableInPolyTime
    (encodeProdList unaryUnit unaryUnit) encodeBool (fun p : ℕ × ℕ ↦ naeBodyDir p.1 p.2) := by
  let ha : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit Prod.fst := pfst
  let hb : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit Prod.snd := psnd
  have hc01 := ((peq ha (pconst 0)).or (peq ha (pconst 1))).and (peq hb (pconst 4))
  have hc23 := ((peq ha (pconst 2)).or (peq ha (pconst 3))).and (peq hb (pconst 7))
  have hc4 := (peq ha (pconst 4)).and ((peq hb (pconst 5)).or (peq hb (pconst 6)))
  have hc7 := (peq ha (pconst 7)).and ((peq hb (pconst 8)).or (peq hb (pconst 11)))
  exact (((((((hc01.or hc23).or hc4).or ((peq ha (pconst 5)).and (peq hb (pconst 6)))).or hc7).or
    ((peq ha (pconst 8)).and (peq hb (pconst 9)))).or ((peq ha (pconst 9)).and
    (peq hb (pconst 10)))).or ((peq ha (pconst 10)).and (peq hb (pconst 11)))).of_eq
    fun ⟨_, _⟩ ↦ rfl

private lemma computableInPolyTime_clauseIntDir : ComputableInPolyTime
    (encodeProdList unaryUnit unaryUnit) encodeBool (fun p : ℕ × ℕ ↦ clauseIntDir p.1 p.2) := by
  let enc := encodeProdList unaryUnit unaryUnit
  let hr : ComputableInPolyTime enc unaryUnit Prod.fst := pfst
  let hs : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  let inR a b f (hf : ComputableInPolyTime enc unaryUnit f) := (ple (pconst a) hf).and (plt hf
    (pconst b))
  let shifted {g : ℕ → ℕ → Bool} (hg : ComputableInPolyTime enc encodeBool (fun p ↦ g p.1 p.2))
      a b := ((inR a b _ hr).and (inR a b _ hs)).and
    (((psub hr (pconst a)).prodMk (psub hs (pconst a))).comp hg)
  have hw0a := (peq hr (pconst 0)).and ((peq hs (pconst 3)).or (peq hs (pconst 6)))
  have hw1a := (peq hr (pconst 1)).and ((peq hs (pconst 11)).or (peq hs (pconst 14)))
  have hw2a := (peq hr (pconst 2)).and ((peq hs (pconst 19)).or (peq hs (pconst 22)))
  have hn1a := (((peq hr (pconst 0)).or (peq hr (pconst 1))).or (peq hr (pconst 27))).and
    ((((peq hs (pconst 34)).or (peq hs (pconst 35))).or (peq hs (pconst 36))).or
      (peq hs (pconst 37)))
  have hn2a := ((peq hr (pconst 2)).or (peq hr (pconst 28))).and ((((peq hs (pconst 46)).or
    (peq hs (pconst 47))).or (peq hs (pconst 48))).or (peq hs (pconst 49)))
  exact ((((((((((hw0a.or hw1a).or hw2a).or (shifted computableInPolyTime_wireBodyDir 3 11)).or
    (shifted computableInPolyTime_wireBodyDir 11 19)).or (shifted computableInPolyTime_wireBodyDir
    19 27)).or (shifted computableInPolyTime_t5Dir 27 34)).or hn1a).or
    (shifted computableInPolyTime_naeBodyDir 34 46)).or hn2a).or
    (shifted computableInPolyTime_naeBodyDir 46 58)).of_eq fun ⟨_, _⟩ ↦ by
      simp only [clauseIntDir, Function.comp_apply, Bool.and_assoc]

private lemma computableInPolyTime_threeSATToNBCDirAdj :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q : ThreeSATInstance × ℕ × ℕ ↦ threeSATToNBCDirAdj q.1 q.2.1 q.2.2) := by
  let enc := encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit)
  let hΦ : ComputableInPolyTime enc encodeThreeSAT Prod.fst := pfst
  let hu : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.2.1) :=
    psnd.comp pfst
  let hv : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.2.2) :=
    psnd.comp psnd
  have hoff := padd (pconst 7) (pmul (pconst 7) (hΦ.comp computableInPolyTime_numVars_threeSAT))
  have hN := padd hoff (pmul (pconst 58) (hΦ.comp computableInPolyTime_numClauses_threeSAT))
  have htv := (((plt hu hoff).and (plt hv hoff)).and (peq (pdiv hu (pconst 7)) (pdiv hv
    (pconst 7)))).and (((pmod hu (pconst 7)).prodMk (pmod hv (pconst 7))).comp
    computableInPolyTime_t5Dir)
  have hj := pdiv (psub hu hoff) (pconst 58); have hr := pmod (psub hu hoff) (pconst 58)
  let litC {vf pf} (hvf : ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit)
      unaryUnit vf) (hpf : ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit)
      encodeBool pf) := padd (padd (pconst 7) (pmul (pconst 7) ((hΦ.prodMk hj).comp hvf)))
    (ComputableInPolyTime.ite ((hΦ.prodMk hj).comp hpf) (pconst 0) (pconst 1))
  have hclInt := (((((ple hoff hu).and (plt hu hN)).and (ple hoff hv)).and (plt hv hN)).and
    (peq hj (pdiv (psub hv hoff) (pconst 58)))).and ((hr.prodMk (pmod (psub hv hoff)
    (pconst 58))).comp computableInPolyTime_clauseIntDir)
  have hclExt := ((ple hoff hu).and (plt hu hN)).and ((((((peq hr (pconst 3)).or (peq hr
    (pconst 6))).and (peq hv (litC computableInPolyTime_clauseLit1Var
    computableInPolyTime_clauseLit1Pol))).or (((peq hr (pconst 11)).or (peq hr (pconst 14))).and
    (peq hv (litC computableInPolyTime_clauseLit2Var computableInPolyTime_clauseLit2Pol)))).or
    (((peq hr (pconst 19)).or (peq hr (pconst 22))).and (peq hv (litC
    computableInPolyTime_clauseLit3Var computableInPolyTime_clauseLit3Pol)))).or (((((peq hr
    (pconst 46)).or (peq hr (pconst 47))).or (peq hr (pconst 48))).or (peq hr (pconst 49))).and
    (peq hv (pconst 1))))
  refine ((htv.or hclInt).or hclExt).of_eq fun ⟨Φ, u, v⟩ ↦ ?_
  simp only [threeSATToNBCDirAdj_eq, Function.comp_apply, Bool.cond_eq_ite]

/-- The Karp reduction `threeSATToNBC` is computable in polynomial time from `encodeThreeSAT`
to `SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_threeSATToNBC :
    ComputableInPolyTime encodeThreeSAT SimpleGraph.encodeFinGraph threeSATToNBC := by
  let enc := encodeProdList encodeThreeSAT unaryUnit
  have hΦ : ComputableInPolyTime enc encodeThreeSAT (fun q : ThreeSATInstance × ℕ ↦ q.1) := pfst
  have hk : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ ↦ q.2) := psnd
  have hN0 : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun Φ ↦ 7 + 7 * Φ.numVars + 58 * Φ.clauses.length) :=
    padd (padd (pconst 7) (pmul (pconst 7) computableInPolyTime_numVars_threeSAT))
      (pmul (pconst 58) computableInPolyTime_numClauses_threeSAT)
  have hN := hΦ.comp hN0; have hu := pdiv hk hN; have hv := pmod hk hN
  have hdirUV := (hΦ.prodMk (hu.prodMk hv)).comp computableInPolyTime_threeSATToNBCDirAdj
  have hdirVU := (hΦ.prodMk (hv.prodMk hu)).comp computableInPolyTime_threeSATToNBCDirAdj
  refine ((pmul hN0 hN0).build_bool_list ((peq hu hv).not.and (hdirUV.or hdirVU))).of_encode_eq
    fun Φ ↦ ?_
  let I := threeSATToNBC Φ; have hI1 : I.1 = 7 + 7 * Φ.numVars + 58 * Φ.clauses.length := rfl
  have hpos : 0 < I.1 := by rw [hI1]; omega
  refine List.ext_getElem
      (by simp only [SimpleGraph.length_encodeFinGraph, List.length_map, List.length_range]; rfl)
      fun k hk1 hk2 ↦ ?_
  rw [SimpleGraph.length_encodeFinGraph] at hk1
  let u : Fin I.1 := ⟨k / I.1, Nat.div_lt_of_lt_mul hk1⟩
  let v : Fin I.1 := ⟨k % I.1, Nat.mod_lt k hpos⟩
  have hmul : u.1 * I.1 + v.1 = k := by
    dsimp only [u, v]; rw [Nat.mul_comm]; exact Nat.div_add_mod k I.1
  have hget := encodeFinGraph_getElem I u v; simp only [hmul] at hget
  rw [hget, List.getElem_map, List.getElem_range]; apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.or_eq_true, Function.comp_apply]
  rw [threeSATToNBC_adj_iff Φ u v]; simp only [ne_eq, Bool.or_eq_true, u, v, ← hI1]

/-- Polynomial-time many-one reduction from canonical 3-SAT to Neighborhood Balanced Coloring. -/
theorem polyTimeManyOneReducible_threeSAT_nbc :
    PolyTimeManyOneReducible encodeThreeSAT SimpleGraph.encodeFinGraph
      threeSATLanguage nbcLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToNBC, computableInPolyTime_threeSATToNBC,
      fun Φ ↦ (threeSATToNBC_mem_iff Φ).symm⟩

/-- Neighborhood Balanced Coloring (`nbcLanguage`) is unconditionally $\mathrm{NP}$-hard under
`SimpleGraph.encodeFinGraph`. -/
theorem nbcLanguage_isNPHard :
    IsNPHard SimpleGraph.encodeFinGraph nbcLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_nbc

/-- Neighborhood Balanced Coloring (`nbcLanguage`) is unconditionally $\mathrm{NP}$-complete under
`SimpleGraph.encodeFinGraph`. -/
theorem nbcLanguage_isNPComplete :
    IsNPComplete SimpleGraph.encodeFinGraph nbcLanguage :=
  IsNPComplete.of_threeSAT_reducible nbcLanguage_inNP polyTimeManyOneReducible_threeSAT_nbc

/-- $\mathrm{P} = \mathrm{NP}$ collapse criterion for Neighborhood Balanced Coloring:
`nbcLanguage` belongs to `InP SimpleGraph.encodeFinGraph` if and only if
`InP SimpleGraph.encodeFinGraph` and `InNP SimpleGraph.encodeFinGraph` coincide. -/
theorem inP_nbcLanguage_iff_eq :
    InP SimpleGraph.encodeFinGraph nbcLanguage ↔
      {S : Set SimpleGraph.FinGraph | InP SimpleGraph.encodeFinGraph S} =
        {S : Set SimpleGraph.FinGraph | InNP SimpleGraph.encodeFinGraph S} :=
  nbcLanguage_isNPComplete.inP_iff_eq

/-- Concrete positive reduction witness: `threeSATToNBC satWitnessThreeSAT` belongs to
`nbcLanguage`. -/
theorem threeSATToNBC_satWitness_mem :
    threeSATToNBC satWitnessThreeSAT ∈ nbcLanguage :=
  (threeSATToNBC_mem_iff satWitnessThreeSAT).mpr satWitnessThreeSAT_mem

/-- Concrete negative reduction witness: `threeSATToNBC unsatWitnessThreeSAT` does not belong to
`nbcLanguage`. -/
theorem threeSATToNBC_unsatWitness_not_mem :
    threeSATToNBC unsatWitnessThreeSAT ∉ nbcLanguage :=
  fun h ↦ unsatWitnessThreeSAT_not_mem ((threeSATToNBC_mem_iff unsatWitnessThreeSAT).mp h)

end Computability
