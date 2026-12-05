module

public import PaperLib.Computability.Complexity.NotAllEqualSAT.Defs
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Canonical $s$--$t$ Hamiltonian Path: Carrier, Encoding, Witnesses, and $\mathrm{NP}$ Membership

Defines the canonical $s$--$t$ Hamiltonian Path decision problem
(`Computability.HamiltonianPathInstance`, `Computability.hamiltonianPathLanguage`) and its
triangle-free restriction (`Computability.triangleFreeHamiltonianPathLanguage`) under row-major
graph-plus-unary encoding (`Computability.encodeHamiltonianPath`), supplies concrete positive,
negative, and non-vacuity witnesses, and proves `Computability.hamiltonianPathLanguage_inNP` and
`Computability.triangleFreeHamiltonianPathLanguage_inNP` via bounded `ArrayMachine` verifiers.

## Main declarations

- `Computability.HamiltonianPathInstance`, `Computability.encodeHamiltonianPath`,
  `Computability.encodeHamiltonianPath_def`, `Computability.encodeHamiltonianPath_apply`,
  `Computability.length_encodeHamiltonianPath`, `Computability.encodeHamiltonianPath_injective`.
- `Computability.hamiltonianPathLanguage`, `Computability.hamiltonianPathLanguage_def`,
  `Computability.mem_hamiltonianPathLanguage_iff`,
  `Computability.triangleFreeHamiltonianPathLanguage`,
  `Computability.triangleFreeHamiltonianPathLanguage_def`,
  `Computability.mem_triangleFreeHamiltonianPathLanguage_iff`.
- `Computability.yesWitnessHamiltonianPath`, `Computability.noWitnessHamiltonianPath`,
  `Computability.yesWitnessHamiltonianPath_mem`, `Computability.noWitnessHamiltonianPath_not_mem`,
  `Computability.exists_mem_and_not_mem_hamiltonianPathLanguage`,
  `Computability.exists_mem_and_not_mem_triangleFreeHamiltonianPathLanguage`.
- `Computability.walkOfFun`, `Computability.isHamiltonian_walkOfFun`,
  `Computability.encodeFinGraph_getD_entry`, `Computability.hamiltonianPathLanguage_inNP`,
  `Computability.triangleFreeHamiltonianPathLanguage_inNP`.
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Carrier, Encoding, Languages, and Non-Vacuity Witnesses -/

/-- Canonical carrier for the $s$--$t$ Hamiltonian Path decision problem: a finite simple graph
`⟨n, G⟩ : SimpleGraph.FinGraph` paired with start and target vertex indices `s, t : ℕ`. -/
abbrev HamiltonianPathInstance : Type := (SimpleGraph.FinGraph × ℕ) × ℕ

/-- Canonical bit-and-unary encoding of `((G, s), t) : HamiltonianPathInstance`, nesting
`encodeProdList` with `SimpleGraph.encodeFinGraph` and `unaryUnit`. -/
noncomputable def encodeHamiltonianPath : HamiltonianPathInstance → List ((Bool ⊕ Unit) ⊕ Unit) :=
  encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit

lemma encodeHamiltonianPath_def (I : HamiltonianPathInstance) : encodeHamiltonianPath I =
    encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit I := rfl

@[simp, grind =] lemma encodeHamiltonianPath_apply (G : SimpleGraph.FinGraph) (s t : ℕ) :
    encodeHamiltonianPath ((G, s), t) = ((SimpleGraph.encodeFinGraph G).map Sum.inl ++
      (unaryUnit s).map Sum.inr).map Sum.inl ++ (unaryUnit t).map Sum.inr := by
  rw [encodeHamiltonianPath_def, encodeProdList_apply, encodeProdList_apply]

@[simp, grind =] lemma length_encodeHamiltonianPath (I : HamiltonianPathInstance) :
    (encodeHamiltonianPath I).length = I.1.1.1 * I.1.1.1 + I.1.2 + I.2 := by
  simp [encodeHamiltonianPath_def]

/-- `encodeHamiltonianPath` is injective on `HamiltonianPathInstance`. -/
theorem encodeHamiltonianPath_injective : Function.Injective encodeHamiltonianPath := by
  rintro ⟨⟨G₁, s₁⟩, t₁⟩ ⟨⟨G₂, s₂⟩, t₂⟩ h
  have h1 : encodeProdList SimpleGraph.encodeFinGraph unaryUnit (G₁, s₁) =
      encodeProdList SimpleGraph.encodeFinGraph unaryUnit (G₂, s₂) := by
    simpa [encodeHamiltonianPath_def, encodeProdList_apply, List.filterMap_append,
      List.filterMap_map, Function.comp_def] using congrArg (List.filterMap Sum.getLeft?) h
  have ht : t₁ = t₂ := by
    simpa [encodeHamiltonianPath_def, encodeProdList_apply, List.filterMap_append,
      List.filterMap_map, Function.comp_def] using
      congrArg (fun l : List ((Bool ⊕ Unit) ⊕ Unit) ↦ (l.filterMap Sum.getRight?).length) h
  have hG : SimpleGraph.encodeFinGraph G₁ = SimpleGraph.encodeFinGraph G₂ := by
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using congrArg (List.filterMap Sum.getLeft?) h1
  have hs : s₁ = s₂ := by
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using
      congrArg (fun l : List (Bool ⊕ Unit) ↦ (l.filterMap Sum.getRight?).length) h1
  exact Prod.ext (Prod.ext (SimpleGraph.encodeFinGraph_injective hG) hs) ht

/-- The canonical $s$--$t$ Hamiltonian Path decision language: instances `((⟨n, G⟩, s), t)` with
`s < n`, `t < n`, and a Hamiltonian walk in `G` from `⟨s, hs⟩` to `⟨t, ht⟩`. -/
def hamiltonianPathLanguage : Set HamiltonianPathInstance :=
  {I | ∃ (hs : I.1.2 < I.1.1.1) (ht : I.2 < I.1.1.1)
    (p : I.1.1.2.Walk ⟨I.1.2, hs⟩ ⟨I.2, ht⟩), p.IsHamiltonian}

lemma hamiltonianPathLanguage_def : hamiltonianPathLanguage =
    {I : HamiltonianPathInstance | ∃ (hs : I.1.2 < I.1.1.1) (ht : I.2 < I.1.1.1)
      (p : I.1.1.2.Walk ⟨I.1.2, hs⟩ ⟨I.2, ht⟩), p.IsHamiltonian} := rfl

@[simp, grind =] lemma mem_hamiltonianPathLanguage_iff {I : HamiltonianPathInstance} :
    I ∈ hamiltonianPathLanguage ↔ ∃ (hs : I.1.2 < I.1.1.1) (ht : I.2 < I.1.1.1)
      (p : I.1.1.2.Walk ⟨I.1.2, hs⟩ ⟨I.2, ht⟩), p.IsHamiltonian := Iff.rfl

/-- The Triangle-Free $s$--$t$ Hamiltonian Path decision language: instances `((⟨n, G⟩, s), t)`
whose graph is triangle-free (`G.CliqueFree 3`) and admits an $s$--$t$ Hamiltonian path. -/
def triangleFreeHamiltonianPathLanguage : Set HamiltonianPathInstance :=
  {I | I.1.1.2.CliqueFree 3 ∧ I ∈ hamiltonianPathLanguage}

lemma triangleFreeHamiltonianPathLanguage_def : triangleFreeHamiltonianPathLanguage =
    {I : HamiltonianPathInstance | I.1.1.2.CliqueFree 3 ∧ I ∈ hamiltonianPathLanguage} := rfl

@[simp, grind =] lemma mem_triangleFreeHamiltonianPathLanguage_iff {I : HamiltonianPathInstance} :
    I ∈ triangleFreeHamiltonianPathLanguage ↔
      I.1.1.2.CliqueFree 3 ∧ I ∈ hamiltonianPathLanguage := Iff.rfl

/-- Concrete positive witness for both `hamiltonianPathLanguage` and
`triangleFreeHamiltonianPathLanguage`: the single-edge path $P_2$ on `Fin 2` from `0` to `1`. -/
def yesWitnessHamiltonianPath : HamiltonianPathInstance := ((⟨2, ⊤⟩, 0), 1)

/-- Concrete negative witness for both `hamiltonianPathLanguage` and
`triangleFreeHamiltonianPathLanguage`: the edgeless graph on `Fin 2` with endpoints `0` and `1`. -/
def noWitnessHamiltonianPath : HamiltonianPathInstance := ((⟨2, ⊥⟩, 0), 1)

/-- `yesWitnessHamiltonianPath` belongs to `triangleFreeHamiltonianPathLanguage`. -/
theorem yesWitnessHamiltonianPath_mem :
    yesWitnessHamiltonianPath ∈ triangleFreeHamiltonianPathLanguage := by
  refine ⟨SimpleGraph.cliqueFree_of_card_lt (by dsimp [yesWitnessHamiltonianPath]; decide),
    by dsimp [yesWitnessHamiltonianPath]; omega, by dsimp [yesWitnessHamiltonianPath]; omega,
    SimpleGraph.Walk.cons (by dsimp [yesWitnessHamiltonianPath]; simp) SimpleGraph.Walk.nil,
    fun v ↦ ?_⟩
  dsimp [yesWitnessHamiltonianPath] at v ⊢; fin_cases v <;> decide

/-- `noWitnessHamiltonianPath` does not belong to `hamiltonianPathLanguage`. -/
theorem noWitnessHamiltonianPath_not_mem : noWitnessHamiltonianPath ∉ hamiltonianPathLanguage := by
  rintro ⟨_, _, p, _⟩; cases p with | cons hadj _ => exact hadj

/-- Non-vacuity: `hamiltonianPathLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_hamiltonianPathLanguage : ∃ I₁ I₂ : HamiltonianPathInstance,
    I₁ ∈ hamiltonianPathLanguage ∧ I₂ ∉ hamiltonianPathLanguage :=
  ⟨yesWitnessHamiltonianPath, noWitnessHamiltonianPath,
    yesWitnessHamiltonianPath_mem.2, noWitnessHamiltonianPath_not_mem⟩

/-- Non-vacuity: `triangleFreeHamiltonianPathLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_triangleFreeHamiltonianPathLanguage :
    ∃ I₁ I₂ : HamiltonianPathInstance,
      I₁ ∈ triangleFreeHamiltonianPathLanguage ∧ I₂ ∉ triangleFreeHamiltonianPathLanguage :=
  ⟨yesWitnessHamiltonianPath, noWitnessHamiltonianPath,
    yesWitnessHamiltonianPath_mem, fun h ↦ noWitnessHamiltonianPath_not_mem h.2⟩

/-! ### Section 2: Walk Synthesis, Local Combinators, and $\mathrm{NP}$ Membership -/

/-- Synthesize a graph walk of length `d` in `G` along a function `f : Fin n → Fin n` whose
consecutive values are adjacent. -/
def walkOfFun {n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin n → Fin n)
    (hf : ∀ i : ℕ, (hi : i + 1 < n) → G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) :
    ∀ (a d : ℕ) (had : a + d < n), G.Walk (f ⟨a, by omega⟩) (f ⟨a + d, had⟩)
  | _, 0, _ => SimpleGraph.Walk.nil
  | a, d + 1, had => SimpleGraph.Walk.cons (hf a (by omega))
      ((walkOfFun f hf (a + 1) d (by omega)).copy rfl (congrArg f (Fin.ext (by dsimp; omega))))

private lemma walkOfFun_support {n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin n → Fin n)
    (hf : ∀ i : ℕ, (hi : i + 1 < n) → G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) :
    ∀ (d a : ℕ) (had : a + d < n), (walkOfFun f hf a d had).support =
      (List.range (d + 1)).map fun k ↦ if hk : a + k < n then f ⟨a + k, hk⟩ else f ⟨a, by omega⟩
  | 0, _, _ => by simp [walkOfFun]
  | d + 1, a, had => by
    rw [walkOfFun, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy,
      walkOfFun_support f hf d (a + 1) (by omega), List.range_succ_eq_map (n := d + 1),
      List.map_cons]
    congr 1; · simp
    · rw [List.map_map]; refine List.map_congr_left fun k hk ↦ ?_
      have hk' : k < d + 1 := List.mem_range.mp hk
      simp only [Function.comp_apply, show a + 1 + k < n by omega, show a + (k + 1) < n by omega,
        ↓reduceDIte]; exact congrArg f (Fin.ext (by dsimp; omega))

/-- If `f : Fin n → Fin n` is bijective and maps consecutive indices to adjacent vertices of `G`,
then `walkOfFun f hf 0 (n - 1) _` is a Hamiltonian walk. -/
lemma isHamiltonian_walkOfFun {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 0 < n)
    (f : Fin n → Fin n) (hf_bij : Function.Bijective f)
    (hf : ∀ i : ℕ, (hi : i + 1 < n) → G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) :
    (walkOfFun f hf 0 (n - 1) (by omega)).IsHamiltonian := by
  intro v
  have hsup : (walkOfFun f hf 0 (n - 1) (by omega)).support = (List.finRange n).map f := by
    rw [walkOfFun_support, show n - 1 + 1 = n by omega, show List.range n =
        (List.finRange n).map Fin.val from List.ext_getElem (by simp) fun i _ _ ↦ by simp,
      List.map_map]; exact List.map_congr_left fun i _ ↦ by simp [i.2]
  obtain ⟨x, rfl⟩ := hf_bij.surjective v
  rw [hsup, List.count_map_of_injective _ _ hf_bij.injective]
  exact List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange x)

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] : ComputableInPolyTime
    (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] : ComputableInPolyTime
    (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea encodeBool
      (fun x ↦ decide (f x < g x)) := (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea encodeBool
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

/-- Entry `(i, j)` of the row-major `SimpleGraph.encodeFinGraph G` equals `decide (G.2.Adj i j)`
under classical decidability of `G.2.Adj`. -/
lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]; simp [i.2, j.2]

private lemma filter_range_eq_one_length (n x : ℕ) (hx : x < n) :
    ((List.range n).filter (fun u ↦ decide (x = u))).length = 1 := by
  induction n with | zero => omega | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases hxn : x = n
    · subst hxn; have h0 : (List.range x).filter (fun u ↦ decide (x = u)) = [] :=
        List.filter_eq_nil_iff.mpr fun u hu ↦ by simp [Nat.ne_of_gt (List.mem_range.mp hu)]
      simp [h0]
    · simp [ih (by omega), hxn]

private lemma poly_hpGraph :
    ComputableInPolyTime encodeHamiltonianPath SimpleGraph.encodeFinGraph (fun I ↦ I.1.1) :=
  (computableInPolyTime_fst (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit).comp
    (computableInPolyTime_fst SimpleGraph.encodeFinGraph unaryUnit)

private lemma poly_hpS : ComputableInPolyTime encodeHamiltonianPath unaryUnit (fun I ↦ I.1.2) :=
  (computableInPolyTime_fst (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit).comp
    (computableInPolyTime_snd SimpleGraph.encodeFinGraph unaryUnit)

private lemma poly_hpT : ComputableInPolyTime encodeHamiltonianPath unaryUnit (fun I ↦ I.2) :=
  computableInPolyTime_snd (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit

private lemma poly_hpNumVerts :
    ComputableInPolyTime encodeHamiltonianPath unaryUnit (fun I ↦ I.1.1.1) :=
  (poly_hpGraph.comp ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
      computableInPolyTime_isqrt_unary)).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]; rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

/-- `hamiltonianPathLanguage` belongs to `InNP encodeHamiltonianPath`. -/
theorem hamiltonianPathLanguage_inNP : InNP encodeHamiltonianPath hamiltonianPathLanguage := by
  let enc := encodeProdList encodeHamiltonianPath (id : List Bool → List Bool)
  let encKUV := encodeProdList (encodeProdList (encodeProdList enc unaryUnit) unaryUnit) unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : HamiltonianPathInstance × List Bool ↦ SimpleGraph.encodeFinGraph p.1.1.1) :=
    (pfst.comp poly_hpGraph).comp hbits0
  have hn : ComputableInPolyTime enc unaryUnit (fun p : HamiltonianPathInstance × List Bool ↦
      p.1.1.1.1) := pfst.comp poly_hpNumVerts
  have hs : ComputableInPolyTime enc unaryUnit
      (fun p : HamiltonianPathInstance × List Bool ↦ p.1.1.2) := pfst.comp poly_hpS
  have ht : ComputableInPolyTime enc unaryUnit
      (fun p : HamiltonianPathInstance × List Bool ↦ p.1.2) := pfst.comp poly_hpT
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : HamiltonianPathInstance × List Bool ↦ p.2) := psnd
  have hRow := hn.forall_lt (peq ((pfst.comp hn).count_lt (pgetD ((pfst.comp pfst).comp hw)
      (padd (pmul (pfst.comp psnd) ((pfst.comp pfst).comp hn)) psnd))) (pconst 1))
  have hCol := hn.forall_lt ((pfst.comp hn).exists_lt (pgetD ((pfst.comp pfst).comp hw)
      (padd (pmul psnd ((pfst.comp pfst).comp hn)) (pfst.comp psnd))))
  have hwK : ComputableInPolyTime encKUV (id : List Bool → List Bool) (fun q ↦ q.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp hw
  have hbitsK : ComputableInPolyTime encKUV (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.1.1.1.1) := ((pfst.comp pfst).comp pfst).comp hbits
  have hnK : ComputableInPolyTime encKUV unaryUnit (fun q ↦ q.1.1.1.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp hn
  have hkK : ComputableInPolyTime encKUV unaryUnit
      (fun q : (((HamiltonianPathInstance × List Bool) × ℕ) × ℕ) × ℕ ↦ q.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have huK : ComputableInPolyTime encKUV unaryUnit
      (fun q : (((HamiltonianPathInstance × List Bool) × ℕ) × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hvK : ComputableInPolyTime encKUV unaryUnit
      (fun q : (((HamiltonianPathInstance × List Bool) × ℕ) × ℕ) × ℕ ↦ q.2) := psnd
  have hstepK := ((plt (padd hkK (pconst 1)) hnK).and ((pgetD hwK (padd (pmul hkK hnK) huK)).and
      (pgetD hwK (padd (pmul (padd hkK (pconst 1)) hnK) hvK)))).not.or
    (pgetD hbitsK (padd (pmul huK hnK) hvK))
  have hV := (((((plt hs hn).and (plt ht hn)).and (pgetD hw hs)).and
    (pgetD hw (padd (pmul (psub hn (pconst 1)) hn) ht))).and hRow).and hCol |>.and
    (hn.forall_lt ((pfst.comp hn).forall_lt ((pfst.comp (pfst.comp hn)).forall_lt hstepK)))
  refine inNP_iff.mpr ⟨Polynomial.X, _, hV, fun I ↦ ?_⟩
  simp only [mem_hamiltonianPathLanguage_iff, Polynomial.eval_X, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, Function.comp_apply]
  constructor
  · rintro ⟨hs, ht, p, hp⟩
    let n := I.1.1.1; have hlen : p.length = n - 1 := by simpa [n] using hp.length_eq
    let w : List Bool := (List.range (n * n)).map fun idx ↦
      decide ((p.getVert (idx / n)).1 = idx % n)
    have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hs
    have hw_get : ∀ {k u : ℕ}, k < n → u < n →
        w.getD (k * n + u) false = decide ((p.getVert k).1 = u) := fun {k u} hk hu ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [w]; nlinarith),
        Option.getD_some]; simp only [w, List.getElem_map, List.getElem_range]
      rw [show (k * n + u) / n = k by rw [Nat.mul_comm, Nat.mul_add_div hpos,
        Nat.div_eq_of_lt hu, add_zero],
        show (k * n + u) % n = u by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]]
    refine ⟨w, by rw [length_encodeHamiltonianPath]; simp [w, n]; omega,
      ⟨⟨⟨⟨⟨hs, ht⟩, ?_⟩, ?_⟩, fun k hk ↦ ?_⟩, fun u hu ↦ ?_⟩, fun k hk u hu v hv ↦ ?_⟩
    · have h0 := hw_get hpos hs; rw [zero_mul, zero_add] at h0; rw [h0]; simp [p.getVert_zero]
    · rw [hw_get (by omega) ht, ← hlen, p.getVert_length]; simp
    · rw [List.filter_congr fun u hu ↦ hw_get hk (List.mem_range.mp hu)]
      exact filter_range_eq_one_length n (p.getVert k).1 (p.getVert k).2
    · obtain ⟨i, hi_eq, _⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp
        (hp.mem_support ⟨u, hu⟩); exact ⟨i, by omega, by rw [hw_get (by omega) hu, hi_eq]; simp⟩
    · by_cases hkn : k + 1 < n <;> [skip; exact Or.inl (Or.inl (decide_eq_false hkn))]
      by_cases hku : w.getD (k * n + u) false = true
      · by_cases hkv : w.getD ((k + 1) * n + v) false = true
        · right; rw [hw_get hk hu, decide_eq_true_eq] at hku
          rw [hw_get hkn hv, decide_eq_true_eq] at hkv
          rw [encodeFinGraph_getD_entry I.1.1 ⟨u, hu⟩ ⟨v, hv⟩]
          let _ := Classical.decRel I.1.1.2.Adj
          have h1 : p.getVert k = ⟨u, hu⟩ := Fin.ext hku
          have h2 : p.getVert (k + 1) = ⟨v, hv⟩ := Fin.ext hkv
          exact decide_eq_true (h1 ▸ h2 ▸ p.adj_getVert_succ (by omega))
        · exact Or.inl (Or.inr (Or.inr (Bool.eq_false_iff.mpr hkv)))
      · exact Or.inl (Or.inr (Or.inl (Bool.eq_false_iff.mpr hku)))
  · rintro ⟨w, _, ⟨⟨⟨⟨⟨hs, ht⟩, hstart⟩, hend⟩, hrow⟩, hcol⟩, hadj⟩
    let n := I.1.1.1; have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hs
    have hex_row : ∀ k : Fin n, ∃ u : Fin n, w.getD (k.1 * n + u.1) false = true := fun k ↦ by
      have hne : (List.range n).filter (fun u ↦ w.getD (k.1 * n + u) false) ≠ [] := by
        intro he; have h1 := hrow k.1 k.2; rw [he] at h1; simp at h1
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hne
      rw [List.mem_filter, List.mem_range] at hu; exact ⟨⟨u, hu.1⟩, hu.2⟩
    let f : Fin n → Fin n := fun k ↦ Classical.choose (hex_row k)
    have hf_true : ∀ k : Fin n, w.getD (k.1 * n + (f k).1) false = true := fun k ↦
      Classical.choose_spec (hex_row k)
    have hf_uniq : ∀ (k u : Fin n), w.getD (k.1 * n + u.1) false = true → f k = u :=
      fun k u hu ↦ by
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (hrow k.1 k.2)
        have hm1 : (f k).1 ∈ (List.range n).filter (fun y ↦ w.getD (k.1 * n + y) false) :=
          List.mem_filter.mpr ⟨List.mem_range.mpr (f k).2, hf_true k⟩
        have hm2 : u.1 ∈ (List.range n).filter (fun y ↦ w.getD (k.1 * n + y) false) :=
          List.mem_filter.mpr ⟨List.mem_range.mpr u.2, hu⟩
        rw [hx, List.mem_singleton] at hm1 hm2; exact Fin.ext (hm1.trans hm2.symm)
    have hf_surj : Function.Surjective f := fun u ↦ by
      obtain ⟨k, hk, hku⟩ := hcol u.1 u.2; exact ⟨⟨k, hk⟩, hf_uniq ⟨k, hk⟩ u hku⟩
    have hf_adj : ∀ i : ℕ, (hi : i + 1 < n) →
        I.1.1.2.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩) := fun i hi ↦ by
      rcases hadj i (by omega) (f ⟨i, by omega⟩).1 (f ⟨i, by omega⟩).2
          (f ⟨i + 1, hi⟩).1 (f ⟨i + 1, hi⟩).2 with (h | (h | h)) | h
      · exact Bool.noConfusion ((decide_eq_true hi).symm.trans h)
      · exact Bool.noConfusion (h.symm.trans (hf_true ⟨i, by omega⟩))
      · exact Bool.noConfusion (h.symm.trans (hf_true ⟨i + 1, hi⟩))
      · rw [encodeFinGraph_getD_entry I.1.1 (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)] at h
        let _ := Classical.decRel I.1.1.2.Adj; exact of_decide_eq_true h
    refine ⟨hs, ht, (walkOfFun f hf_adj 0 (n - 1) (by omega)).copy
      (hf_uniq ⟨0, hpos⟩ ⟨I.1.2, hs⟩ (by simpa using hstart))
      ((congrArg f (Fin.ext (by dsimp; omega))).trans (hf_uniq ⟨n - 1, by omega⟩ ⟨I.2, ht⟩ hend)),
      ?_⟩
    rw [SimpleGraph.Walk.isHamiltonian_copy]
    exact isHamiltonian_walkOfFun hpos f ⟨Finite.injective_iff_surjective.mpr hf_surj, hf_surj⟩
      hf_adj

private lemma triangleFree_inP :
    InP encodeHamiltonianPath {I : HamiltonianPathInstance | I.1.1.2.CliqueFree 3} := by
  let encUVW := encodeProdList (encodeProdList (encodeProdList encodeHamiltonianPath unaryUnit)
    unaryUnit) unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbits : ComputableInPolyTime encUVW (id : List Bool → List Bool)
      (fun q : ((HamiltonianPathInstance × ℕ) × ℕ) × ℕ ↦
        SimpleGraph.encodeFinGraph q.1.1.1.1.1) :=
    (((pfst.comp pfst).comp pfst).comp poly_hpGraph).comp hbits0
  have hn : ComputableInPolyTime encUVW unaryUnit
      (fun q : ((HamiltonianPathInstance × ℕ) × ℕ) × ℕ ↦ q.1.1.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp poly_hpNumVerts
  have hu : ComputableInPolyTime encUVW unaryUnit
      (fun q : ((HamiltonianPathInstance × ℕ) × ℕ) × ℕ ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hv : ComputableInPolyTime encUVW unaryUnit
      (fun q : ((HamiltonianPathInstance × ℕ) × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hw : ComputableInPolyTime encUVW unaryUnit
      (fun q : ((HamiltonianPathInstance × ℕ) × ℕ) × ℕ ↦ q.2) := psnd
  have htri := ((pgetD hbits (padd (pmul hu hn) hv)).and
    (pgetD hbits (padd (pmul hu hn) hw))).and (pgetD hbits (padd (pmul hv hn) hw))
  refine inP_iff.mpr ⟨_, fun I ↦ ?_, poly_hpNumVerts.forall_lt
    ((pfst.comp poly_hpNumVerts).forall_lt
      ((pfst.comp (pfst.comp poly_hpNumVerts)).forall_lt htri.not))⟩
  simp only [Set.mem_ofPred_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_false_iff, Function.comp_apply]
  constructor
  · intro hcf u hu v hv w hw; by_contra hnot; push Not at hnot
    rcases hnot with ⟨⟨huv, huw⟩, hvw⟩
    have hget : ∀ a b (ha : a < I.1.1.1) (hb : b < I.1.1.1),
        (SimpleGraph.encodeFinGraph I.1.1).getD (a * I.1.1.1 + b) false ≠ false →
          I.1.1.2.Adj ⟨a, ha⟩ ⟨b, hb⟩ := fun a b ha hb h ↦ by
      rw [encodeFinGraph_getD_entry I.1.1 ⟨a, ha⟩ ⟨b, hb⟩] at h
      let _ := Classical.decRel I.1.1.2.Adj; exact of_decide_eq_true (Bool.eq_true_of_ne_false h)
    exact hcf {⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨hget u v hu hv huv, hget u w hu hw huw, hget v w hv hw hvw⟩)
  · intro h s hs; obtain ⟨u, v, w, huv, huw, hvw, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    rcases h u.1 u.2 v.1 v.2 w.1 w.2 with (hno | hno) | hno <;>
      [rw [encodeFinGraph_getD_entry I.1.1 u v] at hno;
       rw [encodeFinGraph_getD_entry I.1.1 u w] at hno;
       rw [encodeFinGraph_getD_entry I.1.1 v w] at hno] <;>
      (let _ := Classical.decRel I.1.1.2.Adj; exact Bool.noConfusion (hno.symm.trans (decide_eq_true
        (by first | exact huv | exact huw | exact hvw))))

/-- `triangleFreeHamiltonianPathLanguage` belongs to `InNP encodeHamiltonianPath`. -/
theorem triangleFreeHamiltonianPathLanguage_inNP :
    InNP encodeHamiltonianPath triangleFreeHamiltonianPathLanguage := by
  have heq : triangleFreeHamiltonianPathLanguage =
      hamiltonianPathLanguage ∩ {I : HamiltonianPathInstance | I.1.1.2.CliqueFree 3} := by
    ext I; exact and_comm
  rw [heq]; exact hamiltonianPathLanguage_inNP.inter_inP triangleFree_inP

end Computability
