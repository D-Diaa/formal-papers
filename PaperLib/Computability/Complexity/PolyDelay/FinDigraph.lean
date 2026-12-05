module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.DirectedClique
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialHierarchy

/-!
# Finite Digraph Row-Major Encoding, Subset Bit-Strings, and Polynomial-Time Primitives

This module introduces the canonical carrier `Digraph.FinDigraph` of finite directed graphs on
`Fin n` (allowing self-loops unless excluded), its injective $n \times n$ row-major adjacency-matrix
bit-string encoding `Digraph.encodeFinDigraph`, polynomial-time vertex-count and bounded
adjacency-lookup primitives (`PaperLib.Digraph.computableInPolyTime_numVertices_finDigraph`,
`PaperLib.Digraph.finDigraphAdjBool`, `PaperLib.Digraph.computableInPolyTime_finDigraphAdjBool`), a
polynomial-time section-retraction pair between `List Bool` and `Digraph.FinDigraph`,
characteristic bit-string codecs (`PaperLib.Digraph.decodeFinSetBool`,
`PaperLib.Digraph.encodeFinSetBool`) for subsets `Set (Fin n)`, and polynomial-time recognition
benchmarks (`PaperLib.Digraph.inP_isSymmetric_finDigraph`,
`PaperLib.Digraph.inP_isLoopless_finDigraph`, `PaperLib.Digraph.inP_isOriented_finDigraph`).

## Main declarations

- **Carrier and row-major encoding**:
  `Digraph.FinDigraph`, `Digraph.encodeFinDigraph`, `Digraph.length_encodeFinDigraph`,
  `PaperLib.Digraph.encodeFinDigraph_getD_entry`, `Digraph.encodeFinDigraph_injective`.
- **Polynomial-time finite-digraph primitives and `List Bool` retract**:
  `PaperLib.Digraph.computableInPolyTime_encodeFinDigraph_bits`,
  `PaperLib.Digraph.computableInPolyTime_numVertices_finDigraph`,
  `PaperLib.Digraph.finDigraphAdjBool`, `PaperLib.Digraph.finDigraphAdjBool_fin`,
  `PaperLib.Digraph.finDigraphAdjBool_of_ge_left`,
  `PaperLib.Digraph.finDigraphAdjBool_of_ge_right`,
  `PaperLib.Digraph.computableInPolyTime_finDigraphAdjBool`,
  `PaperLib.Digraph.computableInPolyTime_finDigraphAdjBool_comp`,
  `PaperLib.Digraph.embedBoolListToFinDigraph`,
  `PaperLib.Digraph.retractFinDigraphToBoolList`,
  `PaperLib.Digraph.retractFinDigraphToBoolList_embedBoolListToFinDigraph`,
  `PaperLib.Digraph.computableInPolyTime_embedBoolListToFinDigraph`,
  `PaperLib.Digraph.computableInPolyTime_retractFinDigraphToBoolList`.
- **Characteristic subset bit-string codecs**:
  `PaperLib.Digraph.decodeFinSetBool`, `PaperLib.Digraph.encodeFinSetBool`,
  `PaperLib.Digraph.mem_decodeFinSetBool_iff`,
  `PaperLib.Digraph.length_encodeFinSetBool`,
  `PaperLib.Digraph.decodeFinSetBool_encodeFinSetBool`,
  `PaperLib.Digraph.encodeFinSetBool_decodeFinSetBool_of_length`,
  `PaperLib.Digraph.decodeFinSetBool_take`.
- **Polynomial-time recognition benchmarks and witnesses**:
  `PaperLib.Digraph.inP_isSymmetric_finDigraph`, `PaperLib.Digraph.inP_isLoopless_finDigraph`,
  `PaperLib.Digraph.inP_isOriented_finDigraph`,
  `PaperLib.Digraph.exists_mem_and_not_mem_isSymmetric_and_isLoopless_finDigraph`,
  `PaperLib.Digraph.exists_not_inNP_encodeFinDigraph`.
-/

public section

namespace PaperLib.Digraph

open _root_.Digraph _root_.Computability

/-! ### 1. Finite Digraph Carrier and Row-Major Adjacency-Matrix Encoding -/

@[simp]
theorem encodeFinDigraph_zero (D : Digraph (Fin 0)) : encodeFinDigraph ⟨0, D⟩ = [] := by
  simp [encodeFinDigraph_def]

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

/-- Entry lookup in `encodeFinDigraph D`: bit `i * D.1 + j` equals `decide (D.2.Adj i j)` for all
`i, j : Fin D.1`. -/
theorem encodeFinDigraph_getD_entry (D : FinDigraph) (i j : Fin D.1) :
    (encodeFinDigraph D).getD (i.1 * D.1 + j.1) false =
      (let _ := Classical.decRel D.2.Adj; decide (D.2.Adj i j)) := by
  rw [List.getD_eq_getElem?_getD, encodeFinDigraph_def]
  rw [getElem?_flatMap_const (m := D.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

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

/-- Exposing the underlying row-major bit-string of `D : FinDigraph` under `id : List Bool →
List Bool` is computable in polynomial time. -/
theorem computableInPolyTime_encodeFinDigraph_bits :
    ComputableInPolyTime encodeFinDigraph (id : List Bool → List Bool) encodeFinDigraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Extracting the vertex count `D.1 : ℕ` (in unary) from `D : FinDigraph` via `Nat.sqrt` on the
row-major bit-length is computable in polynomial time. -/
theorem computableInPolyTime_numVertices_finDigraph :
    ComputableInPolyTime encodeFinDigraph unaryUnit (fun D : FinDigraph ↦ D.1) :=
  ((computableInPolyTime_length encodeFinDigraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun D ↦ by
    dsimp only [Function.comp_apply]
    rw [length_encodeFinDigraph, Nat.sqrt_eq]

/-- Totalized Boolean adjacency lookup on `D : FinDigraph` at natural-number indices `u, v : ℕ`,
returning `decide (D.2.Adj ⟨u, hu⟩ ⟨v, hv⟩)` when `u < D.1` and `v < D.1`, and `false` out of
bounds. -/
@[expose] noncomputable def finDigraphAdjBool (D : FinDigraph) (u v : ℕ) : Bool :=
  if hu : u < D.1 then
    if hv : v < D.1 then
      (let _ := Classical.decRel D.2.Adj; decide (D.2.Adj ⟨u, hu⟩ ⟨v, hv⟩))
    else false
  else false

lemma finDigraphAdjBool_def (D : FinDigraph) (u v : ℕ) :
    finDigraphAdjBool D u v =
      if hu : u < D.1 then
        if hv : v < D.1 then
          (let _ := Classical.decRel D.2.Adj; decide (D.2.Adj ⟨u, hu⟩ ⟨v, hv⟩))
        else false
      else false := rfl

@[simp, grind =]
theorem finDigraphAdjBool_fin (D : FinDigraph) (u v : Fin D.1) :
    finDigraphAdjBool D u.1 v.1 = (let _ := Classical.decRel D.2.Adj; decide (D.2.Adj u v)) := by
  simp [finDigraphAdjBool_def, u.2, v.2]

/-- `finDigraphAdjBool D u v` evaluates to `false` whenever `D.1 ≤ u`. -/
theorem finDigraphAdjBool_of_ge_left (D : FinDigraph) {u : ℕ} (hu : D.1 ≤ u) (v : ℕ) :
    finDigraphAdjBool D u v = false := by
  simp [finDigraphAdjBool_def, Nat.not_lt.mpr hu]

/-- `finDigraphAdjBool D u v` evaluates to `false` whenever `D.1 ≤ v`. -/
theorem finDigraphAdjBool_of_ge_right (D : FinDigraph) (u : ℕ) {v : ℕ} (hv : D.1 ≤ v) :
    finDigraphAdjBool D u v = false := by
  simp [finDigraphAdjBool_def, Nat.not_lt.mpr hv]

/-- Bounded Boolean adjacency lookup `(D, (u, v)) ↦ finDigraphAdjBool D u v` is computable in
polynomial time under `encodeProdList encodeFinDigraph (encodeProdList unaryUnit unaryUnit)`. -/
theorem computableInPolyTime_finDigraphAdjBool :
    ComputableInPolyTime
      (encodeProdList encodeFinDigraph (encodeProdList unaryUnit unaryUnit))
      encodeBool
      (fun p : FinDigraph × (ℕ × ℕ) ↦ finDigraphAdjBool p.1 p.2.1 p.2.2) := by
  let enc := encodeProdList encodeFinDigraph (encodeProdList unaryUnit unaryUnit)
  have hbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : FinDigraph × (ℕ × ℕ) ↦ encodeFinDigraph p.1) :=
    pfst.comp computableInPolyTime_encodeFinDigraph_bits
  have hn : ComputableInPolyTime enc unaryUnit (fun p : FinDigraph × (ℕ × ℕ) ↦ p.1.1) :=
    pfst.comp computableInPolyTime_numVertices_finDigraph
  have hu : ComputableInPolyTime enc unaryUnit (fun p : FinDigraph × (ℕ × ℕ) ↦ p.2.1) :=
    psnd.comp pfst
  have hv : ComputableInPolyTime enc unaryUnit (fun p : FinDigraph × (ℕ × ℕ) ↦ p.2.2) :=
    psnd.comp psnd
  have hcomb := ((plt hu hn).and (plt hv hn)).and (pgetD hbits (padd (pmul hu hn) hv))
  refine hcomb.of_eq fun ⟨D, u, v⟩ ↦ ?_
  dsimp only
  by_cases hu_lt : u < D.1
  · by_cases hv_lt : v < D.1
    · have hent := encodeFinDigraph_getD_entry D ⟨u, hu_lt⟩ ⟨v, hv_lt⟩
      change (encodeFinDigraph D).getD (u * D.1 + v) false = _ at hent
      rw [hent]
      simp [finDigraphAdjBool_def, hu_lt, hv_lt]
    · simp [finDigraphAdjBool_def, hu_lt, hv_lt]
  · simp [finDigraphAdjBool_def, hu_lt]

/-- Composition combinator for `finDigraphAdjBool`: if `fD`, `fu`, and `fv` are computable in
polynomial time, then `x ↦ finDigraphAdjBool (fD x) (fu x) (fv x)` is computable in polynomial
time. -/
theorem computableInPolyTime_finDigraphAdjBool_comp {α αΓ : Type} {ea : α → List αΓ}
    {fD : α → FinDigraph} {fu fv : α → ℕ}
    (hD : ComputableInPolyTime ea encodeFinDigraph fD)
    (hu : ComputableInPolyTime ea unaryUnit fu)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool (fun x ↦ finDigraphAdjBool (fD x) (fu x) (fv x)) :=
  (hD.prodMk (hu.prodMk hv)).comp computableInPolyTime_finDigraphAdjBool

/-- Canonical loopless star-digraph embedding of `w : List Bool` into `FinDigraph` on `w.length + 1`
vertices, placing an arc `(0, j + 1)` whenever `w[j] = true`. -/
@[expose] def embedBoolListToFinDigraph (w : List Bool) : FinDigraph :=
  ⟨w.length + 1, ⟨fun u v ↦ u.1 = 0 ∧ 0 < v.1 ∧ w.getD (v.1 - 1) false = true⟩⟩

lemma embedBoolListToFinDigraph_def (w : List Bool) :
    embedBoolListToFinDigraph w =
      ⟨w.length + 1, ⟨fun u v ↦ u.1 = 0 ∧ 0 < v.1 ∧ w.getD (v.1 - 1) false = true⟩⟩ := rfl

/-- Retraction from `FinDigraph` to `List Bool` reading out-arcs `(0, j + 1)` for
`0 ≤ j < D.1 - 1`. -/
@[expose] noncomputable def retractFinDigraphToBoolList (D : FinDigraph) : List Bool :=
  (List.range (D.1 - 1)).map fun j ↦ finDigraphAdjBool D 0 (j + 1)

lemma retractFinDigraphToBoolList_def (D : FinDigraph) :
    retractFinDigraphToBoolList D =
      (List.range (D.1 - 1)).map fun j ↦ finDigraphAdjBool D 0 (j + 1) := rfl

/-- `retractFinDigraphToBoolList` is a left inverse to `embedBoolListToFinDigraph`. -/
@[simp, grind =]
theorem retractFinDigraphToBoolList_embedBoolListToFinDigraph (w : List Bool) :
    retractFinDigraphToBoolList (embedBoolListToFinDigraph w) = w := by
  refine List.ext_getElem (by simp [retractFinDigraphToBoolList_def, embedBoolListToFinDigraph_def])
    fun j hj₁ hj₂ ↦ ?_
  have h0 : 0 < (embedBoolListToFinDigraph w).1 := Nat.succ_pos _
  have hj_lt : j + 1 < (embedBoolListToFinDigraph w).1 := Nat.succ_lt_succ hj₂
  simp only [retractFinDigraphToBoolList_def, List.getElem_map, List.getElem_range]
  have hfin := finDigraphAdjBool_fin (embedBoolListToFinDigraph w) ⟨0, h0⟩ ⟨j + 1, hj_lt⟩
  change finDigraphAdjBool (embedBoolListToFinDigraph w) 0 (j + 1) = _ at hfin
  rw [hfin]
  dsimp only [embedBoolListToFinDigraph_def]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₂]

/-- `embedBoolListToFinDigraph` is computable in polynomial time under `(id, encodeFinDigraph)`. -/
theorem computableInPolyTime_embedBoolListToFinDigraph :
    ComputableInPolyTime (id : List Bool → List Bool) encodeFinDigraph
      embedBoolListToFinDigraph := by
  let enc0 := (id : List Bool → List Bool)
  let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hlen1 : ComputableInPolyTime enc0 unaryUnit (fun w : List Bool ↦ w.length + 1) :=
    (computableInPolyTime_length enc0).comp computableInPolyTime_succ_unary
  have hw2 : ComputableInPolyTime enc2 enc0 (fun q : (List Bool × ℕ) × ℕ ↦ q.1.1) :=
    pfst.comp pfst
  have hi2 : ComputableInPolyTime enc2 unaryUnit (fun q : (List Bool × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp psnd
  have hj2 : ComputableInPolyTime enc2 unaryUnit (fun q : (List Bool × ℕ) × ℕ ↦ q.2) := psnd
  have hcell : ComputableInPolyTime enc2 encodeBool
      (fun q : (List Bool × ℕ) × ℕ ↦
        (decide (q.1.2 = 0) && decide (0 < q.2)) && q.1.1.getD (q.2 - 1) false) :=
    ((peq hi2 (pconst 0)).and (plt (pconst 0) hj2)).and (pgetD hw2 (psub hj2 (pconst 1)))
  have hrow := (pfst.comp hlen1).build_bool_list hcell
  have hmat := hlen1.build_flatMap_bool hrow
  refine hmat.reencode fun w ↦ ?_
  have hfr : ∀ n : ℕ, List.range n = (List.finRange n).map Fin.val := fun n ↦
    List.ext_getElem (by simp) fun k hk _ ↦ by simp
  rw [encodeFinDigraph_def]
  dsimp only [embedBoolListToFinDigraph_def, id_eq, Function.comp_apply]
  rw [hfr (w.length + 1), List.flatMap_map]
  refine List.flatMap_congr fun u _ ↦ ?_
  rw [List.map_map]
  refine List.map_congr_left fun v _ ↦ ?_
  let _ := Classical.decRel (embedBoolListToFinDigraph w).2.Adj
  by_cases hu : u.1 = 0 <;> by_cases hv : 0 < v.1 <;>
    simp [hu, hv]

/-- `retractFinDigraphToBoolList` is computable in polynomial time under
`(encodeFinDigraph, id)`. -/
theorem computableInPolyTime_retractFinDigraphToBoolList :
    ComputableInPolyTime encodeFinDigraph (id : List Bool → List Bool)
      retractFinDigraphToBoolList := by
  let enc := encodeProdList encodeFinDigraph unaryUnit
  have hbd : ComputableInPolyTime encodeFinDigraph unaryUnit (fun D : FinDigraph ↦ D.1 - 1) :=
    psub computableInPolyTime_numVertices_finDigraph (pconst 1)
  have hbit : ComputableInPolyTime enc encodeBool
      (fun p : FinDigraph × ℕ ↦ finDigraphAdjBool p.1 0 (p.2 + 1)) :=
    computableInPolyTime_finDigraphAdjBool_comp pfst (pconst 0) (padd psnd (pconst 1))
  exact (hbd.build_bool_list hbit).of_eq fun _ ↦ rfl

/-! ### 3. Characteristic Bit-String Codecs for Vertex Subsets `Set (Fin n)` -/

/-- Decodes a Boolean bit-string `w : List Bool` as the subset of vertices `u : Fin n` whose
`u.1`-th bit (defaulting to `false` beyond `w.length`) is `true`. -/
@[expose] def decodeFinSetBool (n : ℕ) (w : List Bool) : Set (Fin n) :=
  {u : Fin n | w.getD u.1 false = true}

lemma decodeFinSetBool_def (n : ℕ) (w : List Bool) :
    decodeFinSetBool n w = {u : Fin n | w.getD u.1 false = true} := rfl

@[simp, grind =]
theorem mem_decodeFinSetBool_iff {n : ℕ} {w : List Bool} {u : Fin n} :
    u ∈ decodeFinSetBool n w ↔ w.getD u.1 false = true := Iff.rfl

@[simp]
theorem decodeFinSetBool_nil (n : ℕ) : decodeFinSetBool n [] = ∅ := by
  ext u; simp

/-- Encodes a vertex subset `S : Set (Fin n)` as its characteristic bit-string of length `n`. -/
@[expose] noncomputable def encodeFinSetBool {n : ℕ} (S : Set (Fin n)) : List Bool :=
  let _ := Classical.decPred (· ∈ S)
  (List.finRange n).map fun u ↦ decide (u ∈ S)

lemma encodeFinSetBool_def {n : ℕ} (S : Set (Fin n)) :
    encodeFinSetBool S =
      (let _ := Classical.decPred (· ∈ S); (List.finRange n).map fun u ↦ decide (u ∈ S)) := rfl

@[simp, grind =]
theorem length_encodeFinSetBool {n : ℕ} (S : Set (Fin n)) :
    (encodeFinSetBool S).length = n := by
  simp [encodeFinSetBool_def]

/-- Entry lookup in `encodeFinSetBool S`: bit `u.1` equals `decide (u ∈ S)` for every
`u : Fin n`. -/
theorem encodeFinSetBool_getD {n : ℕ} (S : Set (Fin n)) (u : Fin n) :
    (encodeFinSetBool S).getD u.1 false =
      (let _ := Classical.decPred (· ∈ S); decide (u ∈ S)) := by
  simp [encodeFinSetBool_def, List.getD_eq_getElem?_getD, u.2]

@[simp, grind =]
theorem decodeFinSetBool_encodeFinSetBool {n : ℕ} (S : Set (Fin n)) :
    decodeFinSetBool n (encodeFinSetBool S) = S := by
  ext u
  rw [mem_decodeFinSetBool_iff, encodeFinSetBool_getD]
  let _ := Classical.decPred (· ∈ S)
  simp

/-- Characteristic bit-string encoding `encodeFinSetBool` is injective on `Set (Fin n)`. -/
theorem encodeFinSetBool_injective {n : ℕ} :
    Function.Injective (encodeFinSetBool (n := n)) :=
  Function.LeftInverse.injective decodeFinSetBool_encodeFinSetBool

/-- Round-trip law for `encodeFinSetBool ∘ decodeFinSetBool` on bit-strings of exact length `n`. -/
theorem encodeFinSetBool_decodeFinSetBool_of_length {n : ℕ} {w : List Bool}
    (hw : w.length = n) :
    encodeFinSetBool (decodeFinSetBool n w) = w := by
  refine List.ext_getElem (by simp [hw]) fun i hi₁ hi₂ ↦ ?_
  have hi : i < n := by simpa [hw] using hi₂
  have hget := encodeFinSetBool_getD (decodeFinSetBool n w) ⟨i, hi⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some] at hget
  rw [hget]
  let _ := Classical.decPred (· ∈ decodeFinSetBool n w)
  simp [mem_decodeFinSetBool_iff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂]

@[simp]
theorem decodeFinSetBool_take (n : ℕ) (w : List Bool) :
    decodeFinSetBool n (w.take n) = decodeFinSetBool n w := by
  ext u
  simp [mem_decodeFinSetBool_iff, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt u.2]

/-! ### 4. Polynomial-Time Recognition Benchmarks and Non-Vacuity Witnesses -/

/-- Recognizing symmetric finite digraphs `{D : FinDigraph | D.2.IsSymmetric}` belongs to
`Computability.InP encodeFinDigraph`. -/
theorem inP_isSymmetric_finDigraph :
    InP encodeFinDigraph {D : FinDigraph | D.2.IsSymmetric} := by
  let encU := encodeProdList encodeFinDigraph unaryUnit
  let encUV := encodeProdList encU unaryUnit
  have hn : ComputableInPolyTime encodeFinDigraph unaryUnit (fun D : FinDigraph ↦ D.1) :=
    computableInPolyTime_numVertices_finDigraph
  have hD : ComputableInPolyTime encUV encodeFinDigraph
      (fun q : (FinDigraph × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hu : ComputableInPolyTime encUV unaryUnit (fun q : (FinDigraph × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp psnd
  have hv : ComputableInPolyTime encUV unaryUnit (fun q : (FinDigraph × ℕ) × ℕ ↦ q.2) := psnd
  have huv := computableInPolyTime_finDigraphAdjBool_comp hD hu hv
  have hvu := computableInPolyTime_finDigraphAdjBool_comp hD hv hu
  have hchk := hn.forall_lt ((pfst.comp hn).forall_lt (huv.not.or hvu))
  refine inP_iff.mpr ⟨_, fun D ↦ ?_, hchk⟩
  let _ := Classical.decRel D.2.Adj
  simp only [Set.mem_ofPred_eq, isSymmetric_iff, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨fun h u hu_lt v hv_lt ↦ ?_, fun h u v huv_adj ↦ ?_⟩
  · have h1 := finDigraphAdjBool_fin D ⟨u, hu_lt⟩ ⟨v, hv_lt⟩
    have h2 := finDigraphAdjBool_fin D ⟨v, hv_lt⟩ ⟨u, hu_lt⟩
    change finDigraphAdjBool D u v = _ at h1
    change finDigraphAdjBool D v u = _ at h2
    rw [h1, h2]
    by_cases hadj : D.2.Adj ⟨u, hu_lt⟩ ⟨v, hv_lt⟩
    · exact .inr (decide_eq_true (h hadj))
    · exact .inl (decide_eq_false hadj)
  · have hpair := h u.1 u.2 v.1 v.2
    rw [finDigraphAdjBool_fin D u v, finDigraphAdjBool_fin D v u] at hpair
    exact of_decide_eq_true (hpair.resolve_left (by simp [huv_adj]))

/-- Recognizing loopless finite digraphs `{D : FinDigraph | D.2.IsLoopless}` belongs to
`Computability.InP encodeFinDigraph`. -/
theorem inP_isLoopless_finDigraph :
    InP encodeFinDigraph {D : FinDigraph | D.2.IsLoopless} := by
  let encU := encodeProdList encodeFinDigraph unaryUnit
  have hn : ComputableInPolyTime encodeFinDigraph unaryUnit (fun D : FinDigraph ↦ D.1) :=
    computableInPolyTime_numVertices_finDigraph
  have hdiag := computableInPolyTime_finDigraphAdjBool_comp (ea := encU) pfst psnd psnd
  have hchk := hn.forall_lt hdiag.not
  refine inP_iff.mpr ⟨_, fun D ↦ ?_, hchk⟩
  let _ := Classical.decRel D.2.Adj
  simp only [Set.mem_ofPred_eq, isLoopless_iff, List.all_eq_true, List.mem_range,
    Bool.not_eq_true']
  refine ⟨fun h u hu_lt ↦ ?_, fun h u hadj ↦ ?_⟩
  · have h1 := finDigraphAdjBool_fin D ⟨u, hu_lt⟩ ⟨u, hu_lt⟩
    change finDigraphAdjBool D u u = _ at h1
    rw [h1]
    exact decide_eq_false (h ⟨u, hu_lt⟩)
  · have hdiag_u := h u.1 u.2
    rw [finDigraphAdjBool_fin D u u] at hdiag_u
    exact of_decide_eq_false hdiag_u hadj

/-- Recognizing oriented (asymmetric) finite digraphs `{D : FinDigraph | D.2.IsOriented}` belongs to
`Computability.InP encodeFinDigraph`. -/
theorem inP_isOriented_finDigraph :
    InP encodeFinDigraph {D : FinDigraph | D.2.IsOriented} := by
  let encU := encodeProdList encodeFinDigraph unaryUnit
  let encUV := encodeProdList encU unaryUnit
  have hn : ComputableInPolyTime encodeFinDigraph unaryUnit (fun D : FinDigraph ↦ D.1) :=
    computableInPolyTime_numVertices_finDigraph
  have hD : ComputableInPolyTime encUV encodeFinDigraph
      (fun q : (FinDigraph × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hu : ComputableInPolyTime encUV unaryUnit (fun q : (FinDigraph × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp psnd
  have hv : ComputableInPolyTime encUV unaryUnit (fun q : (FinDigraph × ℕ) × ℕ ↦ q.2) := psnd
  have huv := computableInPolyTime_finDigraphAdjBool_comp hD hu hv
  have hvu := computableInPolyTime_finDigraphAdjBool_comp hD hv hu
  have hchk := hn.forall_lt ((pfst.comp hn).forall_lt (huv.and hvu).not)
  refine inP_iff.mpr ⟨_, fun D ↦ ?_, hchk⟩
  let _ := Classical.decRel D.2.Adj
  simp only [Set.mem_ofPred_eq, isOriented_iff, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', Bool.and_eq_false_iff]
  refine ⟨fun h u hu_lt v hv_lt ↦ ?_, fun h u v huv_adj hvu_adj ↦ ?_⟩
  · have h1 := finDigraphAdjBool_fin D ⟨u, hu_lt⟩ ⟨v, hv_lt⟩
    have h2 := finDigraphAdjBool_fin D ⟨v, hv_lt⟩ ⟨u, hu_lt⟩
    change finDigraphAdjBool D u v = _ at h1
    change finDigraphAdjBool D v u = _ at h2
    rw [h1, h2]
    by_cases hadj : D.2.Adj ⟨u, hu_lt⟩ ⟨v, hv_lt⟩
    · exact .inr (decide_eq_false (h hadj))
    · exact .inl (decide_eq_false hadj)
  · have hpair := h u.1 u.2 v.1 v.2
    rw [finDigraphAdjBool_fin D u v, finDigraphAdjBool_fin D v u] at hpair
    rcases hpair with hf | hf
    · exact of_decide_eq_false hf huv_adj
    · exact of_decide_eq_false hf hvu_adj

/-- Concrete non-vacuity separation witness for `inP_isSymmetric_finDigraph` and
`inP_isLoopless_finDigraph`: both decision languages contain concrete yes- and no-instances on
`Fin 2`. -/
theorem exists_mem_and_not_mem_isSymmetric_and_isLoopless_finDigraph :
    (∃ D₁ D₂ : FinDigraph,
      D₁ ∈ {D : FinDigraph | D.2.IsSymmetric} ∧ D₂ ∉ {D : FinDigraph | D.2.IsSymmetric}) ∧
    (∃ E₁ E₂ : FinDigraph,
      E₁ ∈ {D : FinDigraph | D.2.IsLoopless} ∧ E₂ ∉ {D : FinDigraph | D.2.IsLoopless}) := by
  obtain ⟨D₀, _, hloop₀, _, hnsym₀⟩ := exists_fin_two_isOriented_and_not_isSymmetric
  obtain ⟨⟨D₁, _, hsym₁, _⟩, ⟨E₂, hnloop₂⟩⟩ :=
    exists_fin_two_isSymmetric_and_not_isOriented_and_not_isLoopless
  exact ⟨⟨⟨2, D₁⟩, ⟨2, D₀⟩, hsym₁, hnsym₀⟩, ⟨⟨2, D₀⟩, ⟨2, E₂⟩, hloop₀, hnloop₂⟩⟩

/-- Non-triviality witness for `Computability.InNP encodeFinDigraph`: there exists a finite-digraph
decision language outside `InNP encodeFinDigraph`. -/
theorem exists_not_inNP_encodeFinDigraph :
    ∃ L : Set FinDigraph, ¬ InNP encodeFinDigraph L := by
  obtain ⟨_, K, hK⟩ := exists_inPSPACE_and_not_inPSPACE
  let g : ℕ → FinDigraph := embedBoolListToFinDigraph ∘ encodingNatBool.encode
  have hg_inj : Function.Injective g :=
    (Function.LeftInverse.injective retractFinDigraphToBoolList_embedBoolListToFinDigraph).comp
      encodingNatBool.encode_injective
  have henc : ComputableInPolyTime encodingNatBool.encode (id : List Bool → List Bool)
      encodingNatBool.encode :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hg_poly : ComputableInPolyTime encodingNatBool.encode encodeFinDigraph g :=
    henc.comp computableInPolyTime_embedBoolListToFinDigraph
  refine ⟨g '' K, fun hNP ↦ hK ?_⟩
  refine (InNP.of_manyOneReducible ?_ hNP).inPSPACE
  exact polyTimeManyOneReducible_iff.mpr ⟨g, hg_poly, fun n ↦ (hg_inj.mem_set_image).symm⟩

end PaperLib.Digraph
