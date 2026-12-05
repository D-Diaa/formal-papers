module

public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import PaperLib.Computability.Complexity.HamiltonianPath.Reduction

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Undirected Hamiltonian Path Decision Language and Unconditional $\mathrm{NP}$-Completeness

Formalizes the canonical undirected Hamiltonian path decision language
(`Computability.undirectedHamiltonianPathLanguage`) on `SimpleGraph.FinGraph` encoded via
`SimpleGraph.encodeFinGraph`, proves unconditional membership in $\mathrm{NP}$ via
permutation-matrix certificates (`Computability.undirectedHamiltonianPathLanguage_inNP`), and
establishes unconditional $\mathrm{NP}$-hardness and $\mathrm{NP}$-completeness
(`Computability.undirectedHamiltonianPathLanguage_isNPHard`,
`Computability.undirectedHamiltonianPathLanguage_isNPComplete`) under standard Lean axioms via the
polynomial-time two-pendant reduction (`Computability.hamSTToHamiltonianPath`) from
`Computability.hamSTLanguage`.

## Main declarations

- **Undirected Hamiltonian Path language & basic witnesses**:
  `Computability.undirectedHamiltonianPathLanguage`,
  `Computability.undirectedHamiltonianPathLanguage_def`,
  `Computability.mem_undirectedHamiltonianPathLanguage_iff_hasHamiltonianPath`,
  `Computability.mem_undirectedHamiltonianPathLanguage_iff`,
  `Computability.not_mem_undirectedHamiltonianPathLanguage_zero`,
  `Computability.one_mem_undirectedHamiltonianPathLanguage`,
  `Computability.yesWitnessUndirectedHamiltonianPath`,
  `Computability.yesWitnessUndirectedHamiltonianPath_def`,
  `Computability.noWitnessUndirectedHamiltonianPath`,
  `Computability.noWitnessUndirectedHamiltonianPath_def`,
  `Computability.yesWitnessUndirectedHamiltonianPath_mem`,
  `Computability.noWitnessUndirectedHamiltonianPath_not_mem`,
  `Computability.exists_mem_and_not_mem_undirectedHamiltonianPathLanguage`.
- **Vertex-count extractor & unconditional $\mathrm{NP}$-membership**:
  `Computability.computableInPolyTime_finGraph_numVertices`,
  `Computability.undirectedHamiltonianPathLanguage_inNP`.
- **Two-pendant reduction & unconditional $\mathrm{NP}$-completeness**:
  `Computability.pendantAdj`, `Computability.pendantAdj_def`,
  `Computability.hamSTToHamiltonianPath`, `Computability.hamSTToHamiltonianPath_def`,
  `Computability.hamSTToHamiltonianPath_numVertices`,
  `Computability.hamSTToHamiltonianPath_mem_iff`,
  `Computability.computableInPolyTime_hamSTToHamiltonianPath`,
  `Computability.polyTimeManyOneReducible_hamST_undirectedHamiltonianPath`,
  `Computability.undirectedHamiltonianPathLanguage_isNPHard`,
  `Computability.undirectedHamiltonianPathLanguage_isNPComplete`,
  `Computability.inP_undirectedHamiltonianPathLanguage_iff_eq`,
  `Computability.IsNPHard.of_undirectedHamiltonianPath_reducible`,
  `Computability.IsNPComplete.of_undirectedHamiltonianPath_reducible`,
  `Computability.hamSTToHamiltonianPath_yesWitness_mem`,
  `Computability.hamSTToHamiltonianPath_noWitness_not_mem`.
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Undirected Hamiltonian Path Language and Basic Witnesses -/

/-- Canonical Undirected Hamiltonian Path decision language on finite simple graphs `FinGraph`. -/
def undirectedHamiltonianPathLanguage : Set SimpleGraph.FinGraph :=
  {I | I.2.HasHamiltonianPath}

lemma undirectedHamiltonianPathLanguage_def :
    undirectedHamiltonianPathLanguage =
      {I : SimpleGraph.FinGraph | I.2.HasHamiltonianPath} := rfl

@[simp, grind =]
lemma mem_undirectedHamiltonianPathLanguage_iff_hasHamiltonianPath {I : SimpleGraph.FinGraph} :
    I ∈ undirectedHamiltonianPathLanguage ↔ I.2.HasHamiltonianPath := Iff.rfl

lemma mem_undirectedHamiltonianPathLanguage_iff {I : SimpleGraph.FinGraph} :
    I ∈ undirectedHamiltonianPathLanguage ↔
      ∃ (a b : Fin I.1) (p : I.2.Walk a b), p.IsHamiltonian := Iff.rfl

/-- Every graph on `Fin 0` fails to lie in `undirectedHamiltonianPathLanguage`. -/
theorem not_mem_undirectedHamiltonianPathLanguage_zero (G : SimpleGraph (Fin 0)) :
    (⟨0, G⟩ : SimpleGraph.FinGraph) ∉ undirectedHamiltonianPathLanguage := by
  rintro ⟨u, _⟩
  exact Fin.elim0 u

/-- Every graph on `Fin 1` lies in `undirectedHamiltonianPathLanguage`. -/
theorem one_mem_undirectedHamiltonianPathLanguage (G : SimpleGraph (Fin 1)) :
    (⟨1, G⟩ : SimpleGraph.FinGraph) ∈ undirectedHamiltonianPathLanguage :=
  SimpleGraph.hasHamiltonianPath_of_unique G

/-- Concrete positive Undirected Hamiltonian Path witness: $K_3$ on `Fin 3`. -/
def yesWitnessUndirectedHamiltonianPath : SimpleGraph.FinGraph := ⟨3, ⊤⟩

lemma yesWitnessUndirectedHamiltonianPath_def :
    yesWitnessUndirectedHamiltonianPath = (⟨3, ⊤⟩ : SimpleGraph.FinGraph) := rfl

/-- Concrete negative Undirected Hamiltonian Path witness: empty graph $\overline{K}_3$ on
`Fin 3`. -/
def noWitnessUndirectedHamiltonianPath : SimpleGraph.FinGraph := ⟨3, ⊥⟩

lemma noWitnessUndirectedHamiltonianPath_def :
    noWitnessUndirectedHamiltonianPath = (⟨3, ⊥⟩ : SimpleGraph.FinGraph) := rfl

/-- `yesWitnessUndirectedHamiltonianPath` belongs to `undirectedHamiltonianPathLanguage`. -/
theorem yesWitnessUndirectedHamiltonianPath_mem :
    yesWitnessUndirectedHamiltonianPath ∈ undirectedHamiltonianPathLanguage :=
  SimpleGraph.hasHamiltonianPath_top (V := Fin 3)

/-- `noWitnessUndirectedHamiltonianPath` does not belong to
`undirectedHamiltonianPathLanguage`. -/
theorem noWitnessUndirectedHamiltonianPath_not_mem :
    noWitnessUndirectedHamiltonianPath ∉ undirectedHamiltonianPathLanguage :=
  SimpleGraph.not_hasHamiltonianPath_bot (V := Fin 3)

/-- Non-vacuity: `undirectedHamiltonianPathLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_undirectedHamiltonianPathLanguage :
    ∃ I₁ I₂ : SimpleGraph.FinGraph,
      I₁ ∈ undirectedHamiltonianPathLanguage ∧ I₂ ∉ undirectedHamiltonianPathLanguage :=
  ⟨yesWitnessUndirectedHamiltonianPath, noWitnessUndirectedHamiltonianPath,
    yesWitnessUndirectedHamiltonianPath_mem, noWitnessUndirectedHamiltonianPath_not_mem⟩

/-! ### Section 2: Vertex-Count Extractor and Unconditional $\mathrm{NP}$-Membership -/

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

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

/-- Extracting `I.1` (number of vertices in unary) from `SimpleGraph.encodeFinGraph I` is
computable in deterministic polynomial time. -/
theorem computableInPolyTime_finGraph_numVertices :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun I ↦ I.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
      simp [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

private lemma getElem?_flatMap_const_fin {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const_fin hf as k j hj

private lemma encodeFinGraph_getD_entry_undir (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const_fin (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma count_range_fin_eq_undir {n : ℕ} (p : Fin n → Bool) :
    ((List.range n).filter (fun k ↦ if hk : k < n then p ⟨k, hk⟩ else false)).length =
      ((Finset.univ : Finset (Fin n)).filter (fun k ↦ p k = true)).card := by
  have h1 : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun k ↦ p k = true)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)]
    congr 1; ext x; simp
  rw [← h1]
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map]
  congr 1
  exact List.filter_congr fun k _ ↦ by simp [k.2]

private lemma count_range_eq_one_of_fin_undir {n : ℕ} (a : Fin n) :
    ((List.range n).filter (fun k ↦ decide (a.1 = k))).length = 1 := by
  let p : Fin n → Bool := fun k ↦ decide (a = k)
  have hcongr : (List.range n).filter (fun k ↦ decide (a.1 = k)) =
      (List.range n).filter (fun k ↦ if hk : k < n then p ⟨k, hk⟩ else false) :=
    List.filter_congr fun k hk ↦ by
      have hkn : k < n := List.mem_range.mp hk
      simp [p, hkn, Fin.ext_iff]
  rw [hcongr, count_range_fin_eq_undir]
  have hflt : (Finset.univ : Finset (Fin n)).filter (fun k ↦ p k = true) = {a} := by
    ext k; simp [p, eq_comm]
  rw [hflt, Finset.card_singleton]

private lemma fin_hasHamiltonianPath_iff_exists_equiv {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.HasHamiltonianPath ↔
      0 < n ∧ ∃ f : Fin n ≃ Fin n,
        ∀ i : Fin (n - 1),
          G.Adj (f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩)
            (f ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) := by
  constructor
  · rintro ⟨u, v, p, hp⟩
    have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.2
    have hbw : G.HasHamiltonianPathBetween u v :=
      SimpleGraph.hasHamiltonianPathBetween_iff.mpr ⟨p, hp⟩
    obtain ⟨f, _, _, hadj⟩ :=
      (SimpleGraph.hasHamiltonianPathBetween_fin_iff_exists_equiv G u v).mp hbw
    exact ⟨hpos, f, hadj⟩
  · rintro ⟨hpos, f, hadj⟩
    let u := f ⟨0, hpos⟩
    let v := f ⟨n - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
    have hbw : G.HasHamiltonianPathBetween u v :=
      (SimpleGraph.hasHamiltonianPathBetween_fin_iff_exists_equiv G u v).mpr ⟨f, rfl, rfl, hadj⟩
    obtain ⟨p, hp⟩ := SimpleGraph.hasHamiltonianPathBetween_iff.mp hbw
    exact ⟨u, v, p, hp⟩

private lemma permMatrix_noEndpoint_witness_iff {n : ℕ} (hn : 0 < n)
    (R : Fin n → Fin n → Prop) [DecidableRel R] :
    (∃ f : Fin n ≃ Fin n,
        ∀ i : Fin (n - 1),
          R (f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩)
            (f ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩)) ↔
      ∃ w : List Bool, w.length ≤ n * n ∧
        (∀ i < n, ((List.range n).filter (fun u ↦ w.getD (i * n + u) false)).length = 1) ∧
        (∀ u < n, ((List.range n).filter (fun i ↦ w.getD (i * n + u) false)).length = 1) ∧
        (∀ i < n - 1, ∀ u (hu : u < n) v (hv : v < n),
          !(w.getD (i * n + u) false && w.getD ((i + 1) * n + v) false) ||
            decide (R ⟨u, hu⟩ ⟨v, hv⟩) = true) := by
  constructor
  · rintro ⟨f, hR⟩
    let row : ℕ → List Bool := fun i ↦
      if hi : i < n then (List.range n).map fun u ↦ decide ((f ⟨i, hi⟩).1 = u)
      else List.replicate n false
    have hrow_len : ∀ i, (row i).length = n := fun i ↦ by
      by_cases hi : i < n <;> simp [row, hi]
    let w : List Bool := (List.range n).flatMap row
    have hw_len : w.length = n * n := by
      rw [List.length_flatMap, List.map_congr_left fun i _ ↦ hrow_len i, List.map_const',
        List.length_range, List.sum_replicate, smul_eq_mul, mul_comm]
    have hw_get : ∀ {i u : ℕ} (hi : i < n) (hu : u < n),
        w.getD (i * n + u) false = decide ((f ⟨i, hi⟩).1 = u) := fun {i u} hi hu ↦ by
      dsimp only [w]
      rw [List.getD_eq_getElem?_getD, getElem?_flatMap_const_fin hrow_len (List.range n) i u hu]
      simp [row, hi, hu]
    refine ⟨w, by omega, fun i hi ↦ ?_, fun u hu ↦ ?_, fun i hi u hu v hv ↦ ?_⟩
    · have hcongr : (List.range n).filter (fun u ↦ w.getD (i * n + u) false) =
          (List.range n).filter (fun u ↦ decide ((f ⟨i, hi⟩).1 = u)) :=
        List.filter_congr fun u hu ↦ hw_get hi (List.mem_range.mp hu)
      rw [hcongr]
      exact count_range_eq_one_of_fin_undir (f ⟨i, hi⟩)
    · have hcongr : (List.range n).filter (fun i ↦ w.getD (i * n + u) false) =
          (List.range n).filter (fun i ↦ decide ((f.symm ⟨u, hu⟩).1 = i)) :=
        List.filter_congr fun i hi ↦ by
          have hin : i < n := List.mem_range.mp hi
          rw [hw_get hin hu]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          constructor
          · intro heq
            have hfeq : f ⟨i, hin⟩ = ⟨u, hu⟩ := Fin.ext heq
            exact congrArg Fin.val ((f.symm_apply_eq).mpr hfeq.symm)
          · intro heq
            have hfin : (⟨i, hin⟩ : Fin n) = f.symm ⟨u, hu⟩ := Fin.ext heq.symm
            rw [hfin, f.apply_symm_apply]
      rw [hcongr]
      exact count_range_eq_one_of_fin_undir (f.symm ⟨u, hu⟩)
    · have hi1 : i < n := by omega
      have hi2 : i + 1 < n := by omega
      rw [hw_get hi1 hu, hw_get hi2 hv]
      by_cases h1 : (f ⟨i, hi1⟩).1 = u <;> by_cases h2 : (f ⟨i + 1, hi2⟩).1 = v
      · have hu' : (⟨u, hu⟩ : Fin n) = f ⟨i, hi1⟩ := Fin.ext h1.symm
        have hv' : (⟨v, hv⟩ : Fin n) = f ⟨i + 1, hi2⟩ := Fin.ext h2.symm
        rw [hu', hv']
        simp [hR ⟨i, hi⟩]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
  · rintro ⟨w, _, hrow, hcol, hedge⟩
    have hrow_card : ∀ i : Fin n,
        ((Finset.univ : Finset (Fin n)).filter
          (fun u ↦ w.getD (i.1 * n + u.1) false = true)).card = 1 := fun i ↦ by
      let p : Fin n → Bool := fun u ↦ w.getD (i.1 * n + u.1) false
      rw [← count_range_fin_eq_undir p]
      have hcongr : (List.range n).filter (fun k ↦ if hk : k < n then p ⟨k, hk⟩ else false) =
          (List.range n).filter (fun u ↦ w.getD (i.1 * n + u) false) :=
        List.filter_congr fun u hu ↦ by simp [p, List.mem_range.mp hu]
      rw [hcongr]
      exact hrow i.1 i.2
    have hcol_card : ∀ u : Fin n,
        ((Finset.univ : Finset (Fin n)).filter
          (fun i ↦ w.getD (i.1 * n + u.1) false = true)).card = 1 := fun u ↦ by
      let p : Fin n → Bool := fun i ↦ w.getD (i.1 * n + u.1) false
      rw [← count_range_fin_eq_undir p]
      have hcongr : (List.range n).filter (fun k ↦ if hk : k < n then p ⟨k, hk⟩ else false) =
          (List.range n).filter (fun i ↦ w.getD (i * n + u.1) false) :=
        List.filter_congr fun i hi ↦ by simp [p, List.mem_range.mp hi]
      rw [hcongr]
      exact hcol u.1 u.2
    let fFun : Fin n → Fin n := fun i ↦ Classical.choose (Finset.card_eq_one.mp (hrow_card i))
    have hfSpec : ∀ i u : Fin n, w.getD (i.1 * n + u.1) false = true ↔ fFun i = u := fun i u ↦ by
      have hsng := Classical.choose_spec (Finset.card_eq_one.mp (hrow_card i))
      have hmem : u ∈ (Finset.univ : Finset (Fin n)).filter
          (fun v ↦ w.getD (i.1 * n + v.1) false = true) ↔
          w.getD (i.1 * n + u.1) false = true := by simp
      rw [← hmem, hsng, Finset.mem_singleton, eq_comm]
    have hfInj : Function.Injective fFun := fun i₁ i₂ heq ↦ by
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (hcol_card (fFun i₁))
      have h1 : i₁ ∈ (Finset.univ : Finset (Fin n)).filter
          (fun i ↦ w.getD (i.1 * n + (fFun i₁).1) false = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfSpec i₁ (fFun i₁)).mpr rfl⟩
      have h2 : i₂ ∈ (Finset.univ : Finset (Fin n)).filter
          (fun i ↦ w.getD (i.1 * n + (fFun i₁).1) false = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfSpec i₂ (fFun i₁)).mpr heq.symm⟩
      rw [hi₀, Finset.mem_singleton] at h1 h2
      exact h1.trans h2.symm
    let f : Fin n ≃ Fin n :=
      Equiv.ofBijective fFun ((Fintype.bijective_iff_injective_and_card fFun).mpr ⟨hfInj, rfl⟩)
    refine ⟨f, fun i ↦ ?_⟩
    have hi1 : i.1 < n := Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)
    have hi2 : i.1 + 1 < n := Nat.add_lt_of_lt_sub i.2
    let u := f ⟨i.1, hi1⟩
    let v := f ⟨i.1 + 1, hi2⟩
    have huw : w.getD (i.1 * n + u.1) false = true := (hfSpec ⟨i.1, hi1⟩ u).mpr rfl
    have hvw : w.getD ((i.1 + 1) * n + v.1) false = true := (hfSpec ⟨i.1 + 1, hi2⟩ v).mpr rfl
    have hdec := hedge i.1 i.2 u u.2 v v.2
    rw [huw, hvw] at hdec
    exact of_decide_eq_true (by simpa using hdec)

/-- `undirectedHamiltonianPathLanguage` belongs unconditionally to
`InNP SimpleGraph.encodeFinGraph`. -/
theorem undirectedHamiltonianPathLanguage_inNP :
    InNP SimpleGraph.encodeFinGraph undirectedHamiltonianPathLanguage := by
  let encW := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  let enc1 := encodeProdList encW unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  have hxW : ComputableInPolyTime encW SimpleGraph.encodeFinGraph
      (fun p : SimpleGraph.FinGraph × List Bool ↦ p.1) := pfst
  have hwW : ComputableInPolyTime encW (id : List Bool → List Bool)
      (fun p : SimpleGraph.FinGraph × List Bool ↦ p.2) := psnd
  have hnW : ComputableInPolyTime encW unaryUnit
      (fun p : SimpleGraph.FinGraph × List Bool ↦ p.1.1) :=
    hxW.comp computableInPolyTime_finGraph_numVertices
  have hposChk : ComputableInPolyTime encW encodeBool
      (fun p : SimpleGraph.FinGraph × List Bool ↦ decide (0 < p.1.1)) :=
    plt (pconst 0) hnW
  have hn1 : ComputableInPolyTime enc1 unaryUnit
      (fun q : (SimpleGraph.FinGraph × List Bool) × ℕ ↦ q.1.1.1) := pfst.comp hnW
  have hw1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q : (SimpleGraph.FinGraph × List Bool) × ℕ ↦ q.1.2) := pfst.comp hwW
  have hi1 : ComputableInPolyTime enc1 unaryUnit
      (fun q : (SimpleGraph.FinGraph × List Bool) × ℕ ↦ q.2) := psnd
  have hrowCnt := hn1.count_lt
    (pgetD (pfst.comp hw1) (padd (pmul (pfst.comp hi1) (pfst.comp hn1)) psnd))
  have hrowChk := hnW.forall_lt (peq hrowCnt (pconst 1))
  have hcolCnt := hn1.count_lt
    (pgetD (pfst.comp hw1) (padd (pmul psnd (pfst.comp hn1)) (pfst.comp hi1)))
  have hcolChk := hnW.forall_lt (peq hcolCnt (pconst 1))
  have hx3 : ComputableInPolyTime enc3 SimpleGraph.encodeFinGraph
      (fun r : (((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp hxW
  have hw3 : ComputableInPolyTime enc3 (id : List Bool → List Bool)
      (fun r : (((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp hwW
  have hn3 : ComputableInPolyTime enc3 unaryUnit
      (fun r : (((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp hnW
  have hi3 : ComputableInPolyTime enc3 unaryUnit
      (fun r : (((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ) × ℕ ↦ r.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hu3 : ComputableInPolyTime enc3 unaryUnit
      (fun r : (((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ) × ℕ ↦ r.1.2) := pfst.comp psnd
  have hv3 : ComputableInPolyTime enc3 unaryUnit
      (fun r : (((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ) × ℕ ↦ r.2) := psnd
  have henc3 : ComputableInPolyTime enc3 (id : List Bool → List Bool)
      (fun r : (((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ) × ℕ ↦
        SimpleGraph.encodeFinGraph r.1.1.1.1) :=
    hx3.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hb1 := pgetD hw3 (padd (pmul hi3 hn3) hu3)
  have hb2 := pgetD hw3 (padd (pmul (padd hi3 (pconst 1)) hn3) hv3)
  have hadj3 := pgetD henc3 (padd (pmul hu3 hn3) hv3)
  have hinnerV := (pfst.comp (pfst.comp hnW)).forall_lt ((hb1.and hb2).not.or hadj3)
  have hinnerU := (pfst.comp hnW).forall_lt hinnerV
  have hedgeChk := (psub hnW (pconst 1)).forall_lt hinnerU
  refine inNP_iff.mpr
    ⟨Polynomial.X, _, ((hposChk.and hrowChk).and hcolChk).and hedgeChk, fun I ↦ ?_⟩
  classical
  rw [mem_undirectedHamiltonianPathLanguage_iff_hasHamiltonianPath,
    fin_hasHamiltonianPath_iff_exists_equiv]
  have hiff : (0 < I.1 ∧ ∃ f : Fin I.1 ≃ Fin I.1,
        ∀ i : Fin (I.1 - 1),
          I.2.Adj (f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩)
            (f ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩)) ↔
      ∃ w : List Bool, w.length ≤ (SimpleGraph.encodeFinGraph I).length ∧
        0 < I.1 ∧
        (∀ i < I.1, ((List.range I.1).filter (fun u ↦ w.getD (i * I.1 + u) false)).length = 1) ∧
        (∀ u < I.1, ((List.range I.1).filter (fun i ↦ w.getD (i * I.1 + u) false)).length = 1) ∧
        (∀ i < I.1 - 1, ∀ u (hu : u < I.1) v (hv : v < I.1),
          !(w.getD (i * I.1 + u) false && w.getD ((i + 1) * I.1 + v) false) ||
            (SimpleGraph.encodeFinGraph I).getD (u * I.1 + v) false = true) := by
    constructor
    · rintro ⟨hpos, hf⟩
      obtain ⟨w, hwlen, hrow, hcol, hedge⟩ :=
        (permMatrix_noEndpoint_witness_iff hpos I.2.Adj).mp hf
      refine ⟨w, by rw [SimpleGraph.length_encodeFinGraph]; exact hwlen, hpos, hrow, hcol,
        fun i hi u hu v hv ↦ ?_⟩
      have h := Bool.or_eq_true_iff.mp (hedge i hi u hu v hv)
      refine Bool.or_eq_true_iff.mpr (h.imp_right fun hr ↦ ?_)
      exact (encodeFinGraph_getD_entry_undir I ⟨u, hu⟩ ⟨v, hv⟩).trans hr
    · rintro ⟨w, hwlen, hpos, hrow, hcol, hedge⟩
      refine ⟨hpos, (permMatrix_noEndpoint_witness_iff hpos I.2.Adj).mpr ⟨w, ?_, hrow, hcol,
        fun i hi u hu v hv ↦ ?_⟩⟩
      · simpa [SimpleGraph.length_encodeFinGraph] using hwlen
      · have h := Bool.or_eq_true_iff.mp (hedge i hi u hu v hv)
        refine Bool.or_eq_true_iff.mpr (h.imp_right fun hr ↦ ?_)
        exact (encodeFinGraph_getD_entry_undir I ⟨u, hu⟩ ⟨v, hv⟩).symm.trans hr
  rw [hiff]
  simp only [Polynomial.eval_X, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    Function.comp_apply, and_assoc]

/-! ### Section 3: Two-Pendant Reduction and Unconditional $\mathrm{NP}$-Completeness -/

/-- Undirected adjacency relation on `Fin (I.n + 2)` obtained from `I : HamSTInstance` by adding
two degree-1 pendant vertices: `I.n` adjacent solely to `I.source` and `I.n + 1` adjacent solely
to `I.target`. -/
def pendantAdj (I : HamSTInstance) (u v : Fin (I.n + 2)) : Prop :=
  (∃ (hu : u.1 < I.n) (hv : v.1 < I.n), I.graph.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩) ∨
    (u.1 = I.n ∧ v.1 = I.source.1) ∨ (v.1 = I.n ∧ u.1 = I.source.1) ∨
    (u.1 = I.n + 1 ∧ v.1 = I.target.1) ∨ (v.1 = I.n + 1 ∧ u.1 = I.target.1)

lemma pendantAdj_def (I : HamSTInstance) (u v : Fin (I.n + 2)) :
    pendantAdj I u v =
      ((∃ (hu : u.1 < I.n) (hv : v.1 < I.n), I.graph.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩) ∨
        (u.1 = I.n ∧ v.1 = I.source.1) ∨ (v.1 = I.n ∧ u.1 = I.source.1) ∨
        (u.1 = I.n + 1 ∧ v.1 = I.target.1) ∨ (v.1 = I.n + 1 ∧ u.1 = I.target.1)) := rfl

private lemma pendantAdj_symm {I : HamSTInstance} {u v : Fin (I.n + 2)}
    (h : pendantAdj I u v) : pendantAdj I v u := by
  rcases h with ⟨hu, hv, hadj⟩ | h1 | h2 | h3 | h4
  · exact Or.inl ⟨hv, hu, hadj.symm⟩
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))

/-- Two-pendant Karp reduction mapping `I : HamSTInstance` on $n$ vertices to a finite simple
graph on $n + 2$ vertices by attaching pendant leaf `n` to `I.source` and pendant leaf `n + 1` to
`I.target`. -/
def hamSTToHamiltonianPath (I : HamSTInstance) : SimpleGraph.FinGraph :=
  ⟨I.n + 2,
    { Adj := pendantAdj I
      symm := ⟨fun _ _ h ↦ by
        rcases h with ⟨hu, hv, hadj⟩ | h1 | h2 | h3 | h4
        · exact Or.inl ⟨hv, hu, hadj.symm⟩
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨_, _, hadj⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact I.graph.ne_of_adj hadj rfl
        · have := I.source.2; omega
        · have := I.source.2; omega
        · have := I.target.2; omega
        · have := I.target.2; omega⟩ }⟩

lemma hamSTToHamiltonianPath_def (I : HamSTInstance) :
    hamSTToHamiltonianPath I =
      ⟨I.n + 2,
        { Adj := pendantAdj I
          symm := ⟨fun _ _ h ↦ by
            rcases h with ⟨hu, hv, hadj⟩ | h1 | h2 | h3 | h4
            · exact Or.inl ⟨hv, hu, hadj.symm⟩
            · exact Or.inr (Or.inr (Or.inl h1))
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩
          loopless := ⟨fun _ h ↦ by
            rcases h with ⟨_, _, hadj⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact I.graph.ne_of_adj hadj rfl
            · have := I.source.2; omega
            · have := I.source.2; omega
            · have := I.target.2; omega
            · have := I.target.2; omega⟩ }⟩ := rfl

@[simp, grind =] lemma hamSTToHamiltonianPath_numVertices (I : HamSTInstance) :
    (hamSTToHamiltonianPath I).1 = I.n + 2 := rfl

private lemma pendantAdj_source_neighbor {I : HamSTInstance} {z : Fin (I.n + 2)}
    (hadj : pendantAdj I ⟨I.n, by omega⟩ z) : z.1 = I.source.1 := by
  rcases hadj with ⟨hu, _, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
  · change I.n < I.n at hu; omega
  · exact h2
  · change I.n = I.source.1 at h2; have := I.source.2; omega
  · change I.n = I.n + 1 at h1; omega
  · change I.n = I.target.1 at h2; have := I.target.2; omega

private lemma pendantAdj_target_neighbor {I : HamSTInstance} {z : Fin (I.n + 2)}
    (hadj : pendantAdj I ⟨I.n + 1, by omega⟩ z) : z.1 = I.target.1 := by
  rcases hadj with ⟨hu, _, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
  · change I.n + 1 < I.n at hu; omega
  · change I.n + 1 = I.n at h1; omega
  · change I.n + 1 = I.source.1 at h2; have := I.source.2; omega
  · exact h2
  · change I.n + 1 = I.target.1 at h2; have := I.target.2; omega

private lemma pendant_at_boundary {I : HamSTInstance} {f : Fin (I.n + 2) ≃ Fin (I.n + 2)}
    (hfadj : ∀ i : Fin (I.n + 1),
      pendantAdj I (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        (f ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩))
    {x : Fin (I.n + 2)} {y : ℕ} (huniq : ∀ z, pendantAdj I x z → z.1 = y) :
    (f.symm x).1 = 0 ∨ (f.symm x).1 = I.n + 1 := by
  let k := (f.symm x).1
  have hk_lt : k < I.n + 2 := (f.symm x).2
  by_contra hnot
  have hk1 : 0 < k := by omega
  have hk2 : k < I.n + 1 := by omega
  have hfx : f ⟨k, hk_lt⟩ = x := f.apply_symm_apply x
  have hadj1 : pendantAdj I x (f ⟨k - 1, by omega⟩) := by
    have h1 := hfadj ⟨k - 1, by omega⟩
    have heq1 : (⟨(k - 1) + 1, Nat.add_lt_of_lt_sub (by omega : k - 1 < I.n + 1)⟩ :
        Fin (I.n + 2)) = ⟨k, hk_lt⟩ := Fin.ext (by dsimp only; omega)
    rw [heq1, hfx] at h1
    exact pendantAdj_symm h1
  have hadj2 : pendantAdj I x (f ⟨k + 1, by omega⟩) := by
    have h2 := hfadj ⟨k, hk2⟩
    have heq2 : (⟨k, Nat.lt_succ_of_lt hk2⟩ :
        Fin (I.n + 2)) = ⟨k, hk_lt⟩ := Fin.ext rfl
    rw [heq2, hfx] at h2
    exact h2
  have hz1 := huniq _ hadj1
  have hz2 := huniq _ hadj2
  have hfin := f.injective (Fin.ext (hz1.trans hz2.symm))
  have hval := Fin.ext_iff.mp hfin
  dsimp only at hval
  omega

/-- Exact soundness and completeness of the two-pendant reduction:
`hamSTToHamiltonianPath I ∈ undirectedHamiltonianPathLanguage` if and only if
`I ∈ hamSTLanguage`. -/
theorem hamSTToHamiltonianPath_mem_iff (I : HamSTInstance) :
    hamSTToHamiltonianPath I ∈ undirectedHamiltonianPathLanguage ↔ I ∈ hamSTLanguage := by
  rw [mem_undirectedHamiltonianPathLanguage_iff_hasHamiltonianPath, mem_hamSTLanguage_iff,
    fin_hasHamiltonianPath_iff_exists_equiv,
    SimpleGraph.hasHamiltonianPathBetween_fin_iff_exists_equiv]
  dsimp only [hamSTToHamiltonianPath]
  have hpos : 0 < I.n := Nat.lt_of_le_of_lt (Nat.zero_le _) I.source.2
  constructor
  · rintro ⟨_, f, hfadj⟩
    have hfadj' : ∀ i : Fin (I.n + 1),
        pendantAdj I (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
          (f ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) := fun i ↦ hfadj i
    let pA : Fin (I.n + 2) := ⟨I.n, by omega⟩
    let pB : Fin (I.n + 2) := ⟨I.n + 1, by omega⟩
    have hpA_bd : (f.symm pA).1 = 0 ∨ (f.symm pA).1 = I.n + 1 :=
      pendant_at_boundary hfadj' fun z hz ↦ pendantAdj_source_neighbor hz
    have hpB_bd : (f.symm pB).1 = 0 ∨ (f.symm pB).1 = I.n + 1 :=
      pendant_at_boundary hfadj' fun z hz ↦ pendantAdj_target_neighbor hz
    have hAB_ne : f.symm pA ≠ f.symm pB := fun h ↦ by
      have h' := congrArg Fin.val (f.symm.injective h); dsimp only [pA, pB] at h'; omega
    have hrev_exists : ∃ e : Fin (I.n + 2) ≃ Fin (I.n + 2),
        e ⟨0, Nat.succ_pos _⟩ = pA ∧
        e ⟨I.n + 1, by omega⟩ = pB ∧
        ∀ i : Fin (I.n + 1),
          pendantAdj I (e ⟨i.1, by omega⟩) (e ⟨i.1 + 1, by omega⟩) := by
      rcases hpA_bd with hA0 | hAn <;> rcases hpB_bd with hB0 | hBn
      · exact absurd (Fin.ext (hA0.trans hB0.symm)) hAB_ne
      · refine ⟨f, ?_, ?_, fun i ↦ hfadj' i⟩
        · have heq : (⟨0, Nat.succ_pos _⟩ : Fin (I.n + 2)) = f.symm pA := Fin.ext hA0.symm
          rw [heq, f.apply_symm_apply]
        · have heq : (⟨I.n + 1, by omega⟩ : Fin (I.n + 2)) = f.symm pB := Fin.ext hBn.symm
          rw [heq, f.apply_symm_apply]
      · let revFn : Fin (I.n + 2) → Fin (I.n + 2) := fun k ↦ ⟨I.n + 1 - k.1, by omega⟩
        have hrev_inv : ∀ k : Fin (I.n + 2), revFn (revFn k) = k := fun k ↦ by
          ext; dsimp only [revFn]; omega
        let rev : Fin (I.n + 2) ≃ Fin (I.n + 2) := ⟨revFn, revFn, hrev_inv, hrev_inv⟩
        refine ⟨rev.trans f, ?_, ?_, fun i ↦ ?_⟩
        · have heq : revFn ⟨0, Nat.succ_pos _⟩ = f.symm pA := Fin.ext (by dsimp [revFn]; omega)
          change f (revFn ⟨0, Nat.succ_pos _⟩) = pA
          rw [heq, f.apply_symm_apply]
        · have heq : revFn ⟨I.n + 1, by omega⟩ = f.symm pB := Fin.ext (by dsimp [revFn]; omega)
          change f (revFn ⟨I.n + 1, by omega⟩) = pB
          rw [heq, f.apply_symm_apply]
        · let j : Fin (I.n + 1) := ⟨I.n - i.1, by omega⟩
          have hj1 : (⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ : Fin (I.n + 2)) =
              revFn ⟨i.1, by omega⟩ := Fin.ext (by dsimp [j, revFn]; omega)
          have hj0 : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (I.n + 2)) =
              revFn ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp [j, revFn]; omega)
          change pendantAdj I (f (revFn ⟨i.1, by omega⟩)) (f (revFn ⟨i.1 + 1, by omega⟩))
          rw [← hj1, ← hj0]
          exact pendantAdj_symm (hfadj' j)
      · exact absurd (Fin.ext (hAn.trans hBn.symm)) hAB_ne
    obtain ⟨e, he0, heLast, headj⟩ := hrev_exists
    have he_lt : ∀ j : Fin I.n, (e ⟨j.1 + 1, by omega⟩).1 < I.n := fun j ↦ by
      have hneA : e ⟨j.1 + 1, by omega⟩ ≠ pA := fun h ↦ by
        have := Fin.ext_iff.mp (e.injective (h.trans he0.symm)); dsimp only at this; omega
      have hneB : e ⟨j.1 + 1, by omega⟩ ≠ pB := fun h ↦ by
        have := Fin.ext_iff.mp (e.injective (h.trans heLast.symm)); dsimp only at this; omega
      have hvA : (e ⟨j.1 + 1, by omega⟩).1 ≠ I.n := fun h ↦ hneA (Fin.ext h)
      have hvB : (e ⟨j.1 + 1, by omega⟩).1 ≠ I.n + 1 := fun h ↦ hneB (Fin.ext h)
      have hbd := (e ⟨j.1 + 1, by omega⟩).2
      omega
    let gFun : Fin I.n → Fin I.n := fun j ↦ ⟨(e ⟨j.1 + 1, by omega⟩).1, he_lt j⟩
    have hgInj : Function.Injective gFun := fun j₁ j₂ heq ↦ by
      have hval1 : (e ⟨j₁.1 + 1, by omega⟩).1 = (e ⟨j₂.1 + 1, by omega⟩).1 :=
        congrArg (Fin.val : Fin I.n → ℕ) heq
      have hfin := e.injective (Fin.ext hval1)
      have hval2 := Fin.ext_iff.mp hfin; dsimp only at hval2
      exact Fin.ext (by omega)
    let g : Fin I.n ≃ Fin I.n :=
      Equiv.ofBijective gFun ((Fintype.bijective_iff_injective_and_card gFun).mpr ⟨hgInj, rfl⟩)
    refine ⟨g, ?_, ?_, fun i ↦ ?_⟩
    · have h01 := headj ⟨0, Nat.succ_pos _⟩
      have he0' : (⟨0, by omega⟩ : Fin (I.n + 2)) = ⟨0, Nat.succ_pos _⟩ := Fin.ext rfl
      rw [he0', he0] at h01
      have hs := pendantAdj_source_neighbor h01
      exact Fin.ext (by change (e ⟨0 + 1, by omega⟩).1 = I.source.1; exact hs)
    · have hlast := headj ⟨I.n, by omega⟩
      have heL' : (⟨I.n + 1, by omega⟩ : Fin (I.n + 2)) = ⟨I.n + 1, by omega⟩ := Fin.ext rfl
      rw [heL', heLast] at hlast
      have ht := pendantAdj_target_neighbor (pendantAdj_symm hlast)
      have hidx : (⟨(I.n - 1) + 1, by omega⟩ : Fin (I.n + 2)) = ⟨I.n, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      exact Fin.ext ((congrArg (fun x ↦ (e x).1) hidx).trans ht)
    · have hi1 : i.1 < I.n := Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)
      have hi2 : i.1 + 1 < I.n := Nat.add_lt_of_lt_sub i.2
      have hadj := headj ⟨i.1 + 1, by omega⟩
      have hlt1 := he_lt ⟨i.1, hi1⟩
      have hlt2 := he_lt ⟨i.1 + 1, hi2⟩
      change (e ⟨i.1 + 1, by omega⟩).1 < I.n at hlt1
      change (e ⟨i.1 + 1 + 1, by omega⟩).1 < I.n at hlt2
      rcases hadj with ⟨_, _, hadjG⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hadjG
      · dsimp only at h1; omega
      · dsimp only at h1; omega
      · dsimp only at h1; omega
      · dsimp only at h1; omega
  · rintro ⟨g, hg0, hglast, hgadj⟩
    let toFn : Fin (I.n + 2) → Fin (I.n + 2) := fun k ↦
      if _ : k.1 = 0 then ⟨I.n, by omega⟩
      else if _ : k.1 = I.n + 1 then ⟨I.n + 1, by omega⟩
      else ⟨(g ⟨k.1 - 1, by omega⟩).1, by have := (g ⟨k.1 - 1, by omega⟩).2; omega⟩
    have htoInj : Function.Injective toFn := fun k₁ k₂ heq ↦ by
      by_cases h10 : k₁.1 = 0
      · by_cases h20 : k₂.1 = 0
        · exact Fin.ext (h10.trans h20.symm)
        · by_cases h21 : k₂.1 = I.n + 1
          · simp only [toFn, h10, h21, add_eq_zero, one_ne_zero, and_false,
              ↓reduceDIte, Fin.ext_iff] at heq; omega
          · simp only [toFn, h10, h20, h21, ↓reduceDIte, Fin.ext_iff] at heq
            have := (g ⟨k₂.1 - 1, by omega⟩).2; omega
      · by_cases h11 : k₁.1 = I.n + 1
        · by_cases h20 : k₂.1 = 0
          · simp only [toFn, h11, h20, add_eq_zero, one_ne_zero, and_false,
              ↓reduceDIte, Fin.ext_iff] at heq; omega
          · by_cases h21 : k₂.1 = I.n + 1
            · exact Fin.ext (h11.trans h21.symm)
            · simp only [toFn, h11, h20, h21, add_eq_zero, one_ne_zero, and_false,
                ↓reduceDIte, Fin.ext_iff] at heq
              have := (g ⟨k₂.1 - 1, by omega⟩).2; omega
        · by_cases h20 : k₂.1 = 0
          · simp only [toFn, h10, h11, h20, ↓reduceDIte, Fin.ext_iff] at heq
            have := (g ⟨k₁.1 - 1, by omega⟩).2; omega
          · by_cases h21 : k₂.1 = I.n + 1
            · simp only [toFn, h10, h11, h21, add_eq_zero, one_ne_zero, and_false,
                ↓reduceDIte, Fin.ext_iff] at heq
              have := (g ⟨k₁.1 - 1, by omega⟩).2; omega
            · simp only [toFn, h10, h11, h20, h21, ↓reduceDIte, Fin.ext_iff] at heq
              have hgin := Fin.ext_iff.mp (g.injective (Fin.ext heq))
              dsimp only at hgin; exact Fin.ext (by omega)
    let f : Fin (I.n + 2) ≃ Fin (I.n + 2) :=
      Equiv.ofBijective toFn ((Fintype.bijective_iff_injective_and_card toFn).mpr ⟨htoInj, rfl⟩)
    refine ⟨Nat.succ_pos _, f, fun i ↦ ?_⟩
    have hi_lt : i.1 < I.n + 1 := i.2
    change pendantAdj I (toFn ⟨i.1, by omega⟩) (toFn ⟨i.1 + 1, by omega⟩)
    by_cases hi0 : i.1 = 0
    · have h1_ne0 : i.1 + 1 ≠ 0 := by omega
      have h1_nen : i.1 + 1 ≠ I.n + 1 := by omega
      dsimp only [toFn]
      rw [dite_eq_left hi0, dite_eq_right h1_ne0, dite_eq_right h1_nen]
      refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      have hfin0 : (⟨(i.1 + 1) - 1, by omega⟩ : Fin I.n) =
          ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) I.source.2⟩ := Fin.ext (by dsimp only; omega)
      have hg_val : (g ⟨(i.1 + 1) - 1, by omega⟩).1 = (g ⟨0, _⟩).1 :=
        congrArg Fin.val (congrArg g hfin0)
      dsimp only; rw [hg_val, hg0]
    · by_cases hin : i.1 = I.n
      · have h0_nen : i.1 ≠ I.n + 1 := by omega
        have h1_ne0 : i.1 + 1 ≠ 0 := by omega
        have h1_eqn : i.1 + 1 = I.n + 1 := by omega
        dsimp only [toFn]
        rw [dite_eq_right hi0, dite_eq_right h0_nen, dite_eq_right h1_ne0, dite_eq_left h1_eqn]
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩)))
        have hfinL : (⟨i.1 - 1, by omega⟩ : Fin I.n) =
            ⟨I.n - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ := Fin.ext (by dsimp only; omega)
        have hg_val : (g ⟨i.1 - 1, by omega⟩).1 = (g ⟨I.n - 1, _⟩).1 :=
          congrArg Fin.val (congrArg g hfinL)
        dsimp only; rw [hg_val, hglast]
      · have h0_nen : i.1 ≠ I.n + 1 := by omega
        have h1_ne0 : i.1 + 1 ≠ 0 := by omega
        have h1_nen : i.1 + 1 ≠ I.n + 1 := by omega
        dsimp only [toFn]
        rw [dite_eq_right hi0, dite_eq_right h0_nen, dite_eq_right h1_ne0, dite_eq_right h1_nen]
        refine Or.inl ⟨(g ⟨i.1 - 1, by omega⟩).2, (g ⟨(i.1 + 1) - 1, by omega⟩).2, ?_⟩
        have hadj := hgadj ⟨i.1 - 1, by omega⟩
        convert hadj using 2
        exact congrArg Fin.val (congrArg g (Fin.ext (by dsimp only; omega)))

private lemma flatMap_finRange_eq_range_mul_undir {N : ℕ} (R : Fin N → Fin N → Bool) :
    ((List.finRange N).flatMap fun i ↦ (List.finRange N).map fun j ↦ R i j) =
      (List.range (N * N)).map fun idx ↦
        if h : idx < N * N then
          R ⟨idx / N, Nat.div_lt_of_lt_mul h⟩
            ⟨idx % N, Nat.mod_lt idx (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h))⟩
        else false := by
  have hlen1 : ((List.finRange N).flatMap fun i ↦ (List.finRange N).map fun j ↦ R i j).length =
      N * N := by simp [List.length_flatMap, List.sum_replicate]
  refine List.ext_getElem (by simp [hlen1]) fun idx h1 _ ↦ ?_
  have h1' : idx < N * N := by simpa [hlen1] using h1
  have hNpos : 0 < N := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h1')
  have hdiv : idx / N < N := Nat.div_lt_of_lt_mul h1'
  have hmod : idx % N < N := Nat.mod_lt idx hNpos
  simp only [List.getElem_map, List.getElem_range, dite_eq_left h1']
  have hget : ((List.finRange N).flatMap fun i ↦ (List.finRange N).map fun j ↦ R i j)[idx]? =
      some (R ⟨idx / N, hdiv⟩ ⟨idx % N, hmod⟩) := by
    have hflat : ∀ (L : List (Fin N)) (k j : ℕ), j < N →
        (L.flatMap fun i ↦ (List.finRange N).map fun j' ↦ R i j')[k * N + j]? =
          (L[k]?).bind fun i ↦ ((List.finRange N).map fun j' ↦ R i j')[j]? := by
      intro L; induction L with
      | nil => intro _ _ _; simp
      | cons a as ih =>
        intro k j hj; cases k with
        | zero =>
          simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero,
            Option.bind_some]
          exact List.getElem?_append_left (by simp [hj])
        | succ k' =>
          have hle : N ≤ (k' + 1) * N := Nat.le_mul_of_pos_left N (Nat.succ_pos k')
          rw [List.flatMap_cons, List.getElem?_append_right (by simp; omega)]
          have hsub : (k' + 1) * N + j - ((List.finRange N).map fun j' ↦ R a j').length =
              k' * N + j := by
            rw [List.length_map, List.length_finRange, Nat.succ_mul]; omega
          rw [hsub]; exact ih k' j hj
    conv_lhs => rw [← Nat.div_add_mod idx N, Nat.mul_comm N (idx / N)]
    rw [hflat (List.finRange N) (idx / N) (idx % N) hmod]; simp [hdiv, hmod]
  rw [List.getElem?_eq_getElem (hlen1 ▸ h1'), Option.some.injEq] at hget; exact hget

private noncomputable def pendantAdjBool (I : HamSTInstance) (u v : ℕ) : Bool :=
  let adjG := (encodeHamST I).getD (2 * I.n + (u * I.n + v)) false
  (decide (u < I.n) && decide (v < I.n) && adjG) ||
    (decide (u = I.n) && decide (v = I.source.1)) ||
    (decide (v = I.n) && decide (u = I.source.1)) ||
    (decide (u = I.n + 1) && decide (v = I.target.1)) ||
    (decide (v = I.n + 1) && decide (u = I.target.1))

private lemma computableInPolyTime_pendantAdjBool :
    ComputableInPolyTime (encodeProdList encodeHamST (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q : HamSTInstance × ℕ × ℕ ↦ pendantAdjBool q.1 q.2.1 q.2.2) := by
  let encQ := encodeProdList encodeHamST (encodeProdList unaryUnit unaryUnit)
  have hI : ComputableInPolyTime encQ encodeHamST (fun q : HamSTInstance × ℕ × ℕ ↦ q.1) := pfst
  have hu : ComputableInPolyTime encQ unaryUnit (fun q : HamSTInstance × ℕ × ℕ ↦ q.2.1) :=
    psnd.comp pfst
  have hv : ComputableInPolyTime encQ unaryUnit (fun q : HamSTInstance × ℕ × ℕ ↦ q.2.2) :=
    psnd.comp psnd
  have hn := hI.comp computableInPolyTime_numVertices_hamST
  have hsrc := hI.comp computableInPolyTime_source_hamST
  have htgt := hI.comp computableInPolyTime_target_hamST
  have hadj := computableInPolyTime_adj_hamST
  have hb := (((plt hu hn).and (plt hv hn)).and hadj).or
    ((peq hu hn).and (peq hv hsrc)) |>.or
    ((peq hv hn).and (peq hu hsrc)) |>.or
    ((peq hu (padd hn (pconst 1))).and (peq hv htgt)) |>.or
    ((peq hv (padd hn (pconst 1))).and (peq hu htgt))
  exact hb.of_eq fun _ ↦ rfl

private lemma pendantAdjBool_eq_decide (I : HamSTInstance) {u v : ℕ}
    (hu : u < I.n + 2) (hv : v < I.n + 2) :
    @decide (pendantAdj I ⟨u, hu⟩ ⟨v, hv⟩) (Classical.propDecidable _) =
      pendantAdjBool I u v := by
  dsimp only [pendantAdjBool]
  apply Bool.eq_iff_iff.mpr
  rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
  simp only [pendantAdj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc]
  constructor
  · rintro (⟨hu', hv', hadjG⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine Or.inl ⟨⟨hu', hv'⟩, ?_⟩
      rw [getD_encodeHamST_adj I hu' hv']
      exact @decide_eq_true _ (Classical.propDecidable _) hadjG
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
  · rintro (⟨⟨hu', hv'⟩, hadjG⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [getD_encodeHamST_adj I hu' hv'] at hadjG
      exact Or.inl ⟨hu', hv', @of_decide_eq_true _ (Classical.propDecidable _) hadjG⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))

/-- `hamSTToHamiltonianPath` is computable in polynomial time from `encodeHamST` to
`SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_hamSTToHamiltonianPath :
    ComputableInPolyTime encodeHamST SimpleGraph.encodeFinGraph hamSTToHamiltonianPath := by
  have hn2 := padd computableInPolyTime_numVertices_hamST (pconst 2)
  let enc1 := encodeProdList encodeHamST unaryUnit
  have hn2_1 : ComputableInPolyTime enc1 unaryUnit (fun p : HamSTInstance × ℕ ↦ p.1.n + 2) :=
    pfst.comp hn2
  have hbuild := (pmul hn2 hn2).build_bool_list
    ((pfst.prodMk ((pdiv psnd hn2_1).prodMk (pmod psnd hn2_1))).comp
      computableInPolyTime_pendantAdjBool)
  refine hbuild.of_encode_eq fun I ↦ ?_
  rw [SimpleGraph.encodeFinGraph_def]; dsimp only [hamSTToHamiltonianPath]
  rw [flatMap_finRange_eq_range_mul_undir (N := I.n + 2)]
  refine List.map_congr_left fun idx hidx ↦ ?_
  have hidx_lt : idx < (I.n + 2) * (I.n + 2) := List.mem_range.mp hidx
  have hpos : 0 < I.n + 2 := Nat.succ_pos _
  rw [dite_eq_left hidx_lt]
  exact pendantAdjBool_eq_decide I (Nat.div_lt_of_lt_mul hidx_lt) (Nat.mod_lt idx hpos)

/-- Polynomial-time many-one reduction from `hamSTLanguage` to
`undirectedHamiltonianPathLanguage`. -/
theorem polyTimeManyOneReducible_hamST_undirectedHamiltonianPath :
    PolyTimeManyOneReducible encodeHamST SimpleGraph.encodeFinGraph
      hamSTLanguage undirectedHamiltonianPathLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨hamSTToHamiltonianPath, computableInPolyTime_hamSTToHamiltonianPath,
      fun I ↦ (hamSTToHamiltonianPath_mem_iff I).symm⟩

/-- `undirectedHamiltonianPathLanguage` is unconditionally $\mathrm{NP}$-hard under
`SimpleGraph.encodeFinGraph`. -/
theorem undirectedHamiltonianPathLanguage_isNPHard :
    IsNPHard SimpleGraph.encodeFinGraph undirectedHamiltonianPathLanguage :=
  IsNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_dirHamST.trans
      polyTimeManyOneReducible_dirHamST_hamST).trans
        polyTimeManyOneReducible_hamST_undirectedHamiltonianPath)

/-- `undirectedHamiltonianPathLanguage` is unconditionally $\mathrm{NP}$-complete under
`SimpleGraph.encodeFinGraph`. -/
theorem undirectedHamiltonianPathLanguage_isNPComplete :
    IsNPComplete SimpleGraph.encodeFinGraph undirectedHamiltonianPathLanguage :=
  isNPComplete_iff.mpr
    ⟨undirectedHamiltonianPathLanguage_inNP, undirectedHamiltonianPathLanguage_isNPHard⟩

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion for Undirected Hamiltonian Path**. -/
theorem inP_undirectedHamiltonianPathLanguage_iff_eq :
    InP SimpleGraph.encodeFinGraph undirectedHamiltonianPathLanguage ↔
      {S : Set SimpleGraph.FinGraph | InP SimpleGraph.encodeFinGraph S} =
        {S : Set SimpleGraph.FinGraph | InNP SimpleGraph.encodeFinGraph S} :=
  undirectedHamiltonianPathLanguage_isNPComplete.inP_iff_eq

/-- General $\mathrm{NP}$-hardness transfer from `undirectedHamiltonianPathLanguage` to any
finite-alphabet encoding `eb : β → List βΓ`. -/
theorem IsNPHard.of_undirectedHamiltonianPath_reducible {β βΓ : Type} [Finite βΓ]
    {eb : β → List βΓ} {L : Set β}
    (hred : PolyTimeManyOneReducible SimpleGraph.encodeFinGraph eb
      undirectedHamiltonianPathLanguage L) :
    IsNPHard eb L :=
  IsNPHard.of_threeSAT_reducible
    (((polyTimeManyOneReducible_threeSAT_dirHamST.trans
      polyTimeManyOneReducible_dirHamST_hamST).trans
        polyTimeManyOneReducible_hamST_undirectedHamiltonianPath).trans hred)

/-- General $\mathrm{NP}$-completeness transfer from `undirectedHamiltonianPathLanguage` to any
finite-alphabet encoding `eb : β → List βΓ`. -/
theorem IsNPComplete.of_undirectedHamiltonianPath_reducible {β βΓ : Type} [Finite βΓ]
    {eb : β → List βΓ} {L : Set β} (hNP : InNP eb L)
    (hred : PolyTimeManyOneReducible SimpleGraph.encodeFinGraph eb
      undirectedHamiltonianPathLanguage L) :
    IsNPComplete eb L :=
  isNPComplete_iff.mpr ⟨hNP, IsNPHard.of_undirectedHamiltonianPath_reducible hred⟩

/-- Concrete yes-instance witness under the two-pendant reduction:
`hamSTToHamiltonianPath yesWitnessHamST ∈ undirectedHamiltonianPathLanguage`. -/
theorem hamSTToHamiltonianPath_yesWitness_mem :
    hamSTToHamiltonianPath yesWitnessHamST ∈ undirectedHamiltonianPathLanguage :=
  (hamSTToHamiltonianPath_mem_iff yesWitnessHamST).mpr yesWitnessHamST_mem

/-- Concrete no-instance witness under the two-pendant reduction:
`hamSTToHamiltonianPath noWitnessHamST ∉ undirectedHamiltonianPathLanguage`. -/
theorem hamSTToHamiltonianPath_noWitness_not_mem :
    hamSTToHamiltonianPath noWitnessHamST ∉ undirectedHamiltonianPathLanguage :=
  fun h ↦ noWitnessHamST_not_mem ((hamSTToHamiltonianPath_mem_iff noWitnessHamST).mp h)

end Computability
