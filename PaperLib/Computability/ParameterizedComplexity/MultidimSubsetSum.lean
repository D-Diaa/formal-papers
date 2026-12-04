module

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
public import CslibFrontier.Computability.Complexity.Problems.Clique

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Multidimensional Subset Sum and W[1]-Hardness of Relaxed Subset Sum

Textbook definitions and parameterized hardness of Multidimensional Subset Sum (`MSS`) and
Multidimensional Relaxed Subset Sum (`MRSS`) under standard Lean axioms, proving Ganian, Klute, and
Ordyniak's (2020) theorem that `MRSS` parameterized by the combined parameter `k + k'` (dimension
plus subset-size budget) is `W[1]`-hard even when all input integers are encoded in unary.

The proof gives a polynomial-time FPT reduction from `Clique` parameterized by the clique size `m`
(`Cslib.Complexity.Clique_wHard`). Given `(G, m)` on `n = |V(G)|` distinct vertices (with `2 ≤ m`
and `m ≤ n`), let `E_m` be the `m * (m - 1) / 2` pairs `(i, j)` with `i < j < m` and `D_m` be the
`m * (m - 1)` ordered distinct pairs `(i, j)` with `i ≠ j` in `{0, …, m - 1}`:

* Items: one vector `vVec(i, u)` for each `i < m` and `u < n`, and one vector `eVec(i, j, u, v)`
  for each `i < j < m` and `u, v < n` adjacent in `G`.
* Budget: `k' = m + m * (m - 1) / 2`.
* Coordinates (`k = m + m * (m - 1) / 2 + 2 * m * (m - 1)`):
  1. `m` vertex-selection coordinates (`1` on `vVec(i, u)`, target `1`);
  2. `|E_m|` edge-selection coordinates (`1` on `eVec(i, j, u, v)`, target `1`);
  3. for each `(i, j) ∈ D_m`, two incidence coordinates:
     * upper: `u + 1` on `vVec(i, u)` and `n - u` on edges whose `i`-endpoint is `u` (target
       `n + 1`);
     * lower: `n - u` on `vVec(i, u)` and `u + 1` on edges whose `i`-endpoint is `u` (target
       `n + 1`).

Any selection of at most `k'` items reaching the target picks exactly one vertex `(i, u_i)` per
slot `i < m` and exactly one adjacent pair `(a_{i,j}, b_{i,j})` per pair `i < j < m`; the two
incidence coordinates force `u_i = a_{i,j}` and `u_j = b_{i,j}`, yielding an `m`-clique in `G`. All
entries lie in `{0, …, n + 1}`, so the unary encoding has polynomial length, and the combined
parameter satisfies `k + k' = 3 * m ^ 2 - m`.

## Main definitions

* `PaperLib.Computability.MSSInstance`, `PaperLib.Computability.encUnaryMSS`,
  `PaperLib.Computability.encMSS`, `PaperLib.Computability.MSS`: Multidimensional Subset Sum with
  unary and binary encodings.
* `PaperLib.Computability.MRSSInstance`, `PaperLib.Computability.encUnaryMRSS`,
  `PaperLib.Computability.encMRSS`, `PaperLib.Computability.MRSS`: Multidimensional Relaxed Subset
  Sum with unary and binary encodings.
* `PaperLib.Computability.cliqueToMRSS`: the polynomial-time FPT reduction from `Clique` to unary
  `MRSS`.

## Main results

* `PaperLib.Computability.cliqueToMRSS_mem_iff`: exact correctness of `cliqueToMRSS`.
* `PaperLib.Computability.computableInPolyTime_cliqueToMRSS`: `cliqueToMRSS` runs in polynomial
  time into `encUnaryMRSS`.
* `PaperLib.Computability.fptReducible_clique_unaryMRSS`,
  `PaperLib.Computability.unaryMRSS_wHard`, `PaperLib.Computability.mrss_wHard`: `MRSS`
  parameterized by `dim + budget` is `W[1]`-hard under both unary and binary integer encodings.

## References

* R. Ganian, F. Klute, and S. Ordyniak, *On structural parameterizations of the bounded-degree
  vertex deletion problem*, Algorithmica 83 (2021), no. 1, 297–336 (first online 2020),
  doi:10.1007/s00453-020-00758-8.
* M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk, and
  S. Saurabh, *Parameterized Algorithms*, Springer, 2015, Chapter 13,
  doi:10.1007/978-3-319-21275-3.
-/

public section

namespace PaperLib.Computability

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Problem instances, encodings, and languages -/

/-- Named abbreviation for lists of unary-encoded nonnegative integers (`ℕ^k` vectors in unary). -/
abbrev encUnaryVec : List ℕ ↪ List Bool := encList encUnary

/-- Named abbreviation for lists of binary-encoded nonnegative integers (`ℕ^k` vectors in
binary). -/
abbrev encBinaryVec : List ℕ ↪ List Bool := encList encNat

/-- Named abbreviation for lists of unary-encoded vectors. -/
abbrev encUnaryVecList : List (List ℕ) ↪ List Bool := encList encUnaryVec

/-- Named abbreviation for lists of binary-encoded vectors. -/
abbrev encBinaryVecList : List (List ℕ) ↪ List Bool := encList encBinaryVec

/-- An instance `(dim, vectors, target)` of **Multidimensional Subset Sum** (`MSS`): dimension `k`,
a finite set `S` of vectors in `ℕ^k` (represented as a duplicate-free list of length-`dim` lists),
and a target vector `t ∈ ℕ^k`. -/
@[ext]
structure MSSInstance where
  /-- Dimension `k` of each input vector and the target vector. -/
  dim : ℕ
  /-- Finite collection `S = {s_1, …, s_n}` of vectors in `ℕ^k`. -/
  vectors : List (List ℕ)
  /-- Target vector `t ∈ ℕ^k`. -/
  target : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Unary encoding of `MSSInstance`: `dim`, every coordinate of `vectors`, and every coordinate of
`target` encoded in unary. -/
enc_structure encUnaryMSS : MSSInstance where
  dim : encUnary,
  vectors : encUnaryVecList,
  target : encUnaryVec

attribute [fun_prop] encUnaryMSS_dim_polyTime encUnaryMSS_vectors_polyTime
  encUnaryMSS_target_polyTime encUnaryMSS_mk_polyTime

/-- Binary encoding of `MSSInstance`: `dim`, `vectors`, and `target` encoded in binary. -/
enc_structure encMSS : MSSInstance where
  dim : encNat,
  vectors : encBinaryVecList,
  target : encBinaryVec

attribute [fun_prop] encMSS_dim_polyTime encMSS_vectors_polyTime
  encMSS_target_polyTime encMSS_mk_polyTime

/-- **Multidimensional Subset Sum** (`MSS`): well-formed duplicate-free vector sets `S ⊆ ℕ^k` and
target `t ∈ ℕ^k` admitting a subset `S' ⊆ S` with coordinatewise sum equal to `t`. -/
def MSS : Set MSSInstance :=
  { I | I.vectors.Nodup ∧ I.target.length = I.dim ∧ (∀ s ∈ I.vectors, s.length = I.dim) ∧
      ∃ S' : Finset (List ℕ), (∀ s ∈ S', s ∈ I.vectors) ∧
        ∀ j < I.dim, ∑ s ∈ S', s.getD j 0 = I.target.getD j 0 }

/-- Logical characterization of membership in `MSS`. -/
theorem mem_mss_iff {I : MSSInstance} :
    I ∈ MSS ↔
      I.vectors.Nodup ∧ I.target.length = I.dim ∧ (∀ s ∈ I.vectors, s.length = I.dim) ∧
        ∃ S' : Finset (List ℕ), (∀ s ∈ S', s ∈ I.vectors) ∧
          ∀ j < I.dim, ∑ s ∈ S', s.getD j 0 = I.target.getD j 0 :=
  Iff.rfl

/-- An instance `(dim, budget, vectors, target)` of **Multidimensional Relaxed Subset Sum**
(`MRSS`): dimension `k`, subset-size budget `k'`, finite set `S ⊆ ℕ^k`, and target `t ∈ ℕ^k`. -/
@[ext]
structure MRSSInstance where
  /-- Dimension `k` of each vector and the target. -/
  dim : ℕ
  /-- Maximum cardinality `k'` of the chosen subset `S' ⊆ S`. -/
  budget : ℕ
  /-- Finite set `S = {s_1, …, s_n}` of vectors in `ℕ^k`. -/
  vectors : List (List ℕ)
  /-- Target vector `t ∈ ℕ^k`. -/
  target : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Unary encoding of `MRSSInstance`: `dim`, `budget`, all entries of `vectors`, and all entries of
`target` encoded in unary. -/
enc_structure encUnaryMRSS : MRSSInstance where
  dim : encUnary,
  budget : encUnary,
  vectors : encUnaryVecList,
  target : encUnaryVec

attribute [fun_prop] encUnaryMRSS_dim_polyTime encUnaryMRSS_budget_polyTime
  encUnaryMRSS_vectors_polyTime encUnaryMRSS_target_polyTime encUnaryMRSS_mk_polyTime

/-- Binary encoding of `MRSSInstance`: `dim`, `budget`, `vectors`, and `target` encoded in
binary. -/
enc_structure encMRSS : MRSSInstance where
  dim : encNat,
  budget : encNat,
  vectors : encBinaryVecList,
  target : encBinaryVec

attribute [fun_prop] encMRSS_dim_polyTime encMRSS_budget_polyTime
  encMRSS_vectors_polyTime encMRSS_target_polyTime encMRSS_mk_polyTime

/-- Combined parameter `k + k'` (`dim + budget`) of an `MRSSInstance`. -/
@[expose] def MRSSInstance.param (I : MRSSInstance) : ℕ :=
  I.dim + I.budget

/-- **Multidimensional Relaxed Subset Sum** (`MRSS`): well-formed duplicate-free vector sets
`S ⊆ ℕ^k`, target `t ∈ ℕ^k`, and budget `k'` admitting a subset `S' ⊆ S` with `|S'| ≤ k'` and
coordinatewise sum `∑ s ∈ S', s(j) ≥ t(j)` for all `j < k`. -/
def MRSS : Set MRSSInstance :=
  { I | I.vectors.Nodup ∧ I.target.length = I.dim ∧ (∀ s ∈ I.vectors, s.length = I.dim) ∧
      ∃ S' : Finset (List ℕ), (∀ s ∈ S', s ∈ I.vectors) ∧ S'.card ≤ I.budget ∧
        ∀ j < I.dim, I.target.getD j 0 ≤ ∑ s ∈ S', s.getD j 0 }

/-- Logical characterization of membership in `MRSS`. -/
theorem mem_mrss_iff {I : MRSSInstance} :
    I ∈ MRSS ↔
      I.vectors.Nodup ∧ I.target.length = I.dim ∧ (∀ s ∈ I.vectors, s.length = I.dim) ∧
        ∃ S' : Finset (List ℕ), (∀ s ∈ S', s ∈ I.vectors) ∧ S'.card ≤ I.budget ∧
          ∀ j < I.dim, I.target.getD j 0 ≤ ∑ s ∈ S', s.getD j 0 :=
  Iff.rfl

/-- Index-set characterization of membership in `MRSS`. -/
theorem mem_mrss_iff_finset_fin {I : MRSSInstance} :
    I ∈ MRSS ↔
      I.vectors.Nodup ∧ I.target.length = I.dim ∧ (∀ s ∈ I.vectors, s.length = I.dim) ∧
        ∃ idx : Finset (Fin I.vectors.length), idx.card ≤ I.budget ∧
          ∀ j < I.dim, I.target.getD j 0 ≤ ∑ r ∈ idx, (I.vectors[r.1]).getD j 0 := by
  refine and_congr_right fun hnd ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hinj : Function.Injective (fun r : Fin I.vectors.length ↦ I.vectors[r.1]) :=
    fun a b hab ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
  constructor
  · rintro ⟨S', hsub, hcard, hsum⟩
    classical
    let idx : Finset (Fin I.vectors.length) := Finset.univ.filter fun r ↦ I.vectors[r.1] ∈ S'
    have himg : idx.image (fun r : Fin I.vectors.length ↦ I.vectors[r.1]) = S' := by
      ext s; simp only [idx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨r, hr, hsr⟩ ↦ hsr ▸ hr, fun hs ↦ ?_⟩
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem (hsub s hs)
      exact ⟨⟨r, hr⟩, hs, rfl⟩
    refine ⟨idx, ?_, fun j hj ↦ ?_⟩
    · rw [← Finset.card_image_of_injective idx hinj, himg]; exact hcard
    · have hs : ∑ s ∈ S', s.getD j 0 = ∑ r ∈ idx, (I.vectors[r.1]).getD j 0 := by
        rw [← himg, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
      rw [← hs]; exact hsum j hj
  · rintro ⟨idx, hcard, hsum⟩
    classical
    refine ⟨idx.image (fun r : Fin I.vectors.length ↦ I.vectors[r.1]),
      fun s hs ↦ by
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hs; exact List.getElem_mem r.2,
      (Finset.card_image_le).trans hcard,
      fun j hj ↦ ?_⟩
    rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
    exact hsum j hj

/-- Canonical yes-instance of `MRSS` (`dim = 1`, `budget = 1`, `S = {[1]}`, `t = [1]`). -/
def mrssYesInstance : MRSSInstance := ⟨1, 1, [[1]], [1]⟩

/-- Canonical no-instance of `MRSS` (`dim = 1`, `budget = 1`, `S = {[1]}`, `t = [2]`). -/
def mrssNoInstance : MRSSInstance := ⟨1, 1, [[1]], [2]⟩

/-- `mrssYesInstance` is in `MRSS`. -/
theorem mrssYesInstance_mem : mrssYesInstance ∈ MRSS := by
  refine ⟨by decide, rfl, by decide, {[1]}, by simp [mrssYesInstance], by decide, fun j hj ↦ ?_⟩
  have hj0 : j = 0 := by dsimp [mrssYesInstance] at hj; omega
  subst hj0; simp [mrssYesInstance]

/-- `mrssNoInstance` is not in `MRSS`. -/
theorem mrssNoInstance_not_mem : mrssNoInstance ∉ MRSS := by
  rintro ⟨_, _, _, S', hsub, _, hsum⟩
  have hsub' : S' ⊆ {[1]} := fun s hs ↦ by
    simpa [mrssNoInstance] using hsub s hs
  have hle : ∑ s ∈ S', s.getD 0 0 ≤ ∑ s ∈ ({[1]} : Finset (List ℕ)), s.getD 0 0 :=
    Finset.sum_le_sum_of_subset hsub'
  have h0 := hsum 0 (by decide)
  simp [mrssNoInstance] at hle h0
  omega

/-! ### 2. Polynomial-time FPT reduction from `Clique` to unary `MRSS` -/

/-- Ordered pairs `(i, j)` with `0 ≤ i < j < m`. -/
private def upperPairs (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun i ↦
    ((List.range m).filter fun j ↦ decide (i < j)).map fun j ↦ (i, j)

/-- Ordered distinct pairs `(i, j)` with `i, j < m` and `i ≠ j`. -/
private def neqPairs (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun i ↦
    ((List.range m).filter fun j ↦ decide (i ≠ j)).map fun j ↦ (i, j)

private lemma mem_upperPairs {m : ℕ} {p : ℕ × ℕ} :
    p ∈ upperPairs m ↔ p.1 < m ∧ p.2 < m ∧ p.1 < p.2 := by
  rcases p with ⟨i, j⟩
  simp only [upperPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  exact ⟨fun ⟨_, hi, _, ⟨hj, hij⟩, rfl, rfl⟩ ↦ ⟨hi, hj, hij⟩,
    fun ⟨hi, hj, hij⟩ ↦ ⟨i, hi, j, ⟨hj, hij⟩, rfl, rfl⟩⟩

private lemma mem_neqPairs {m : ℕ} {p : ℕ × ℕ} :
    p ∈ neqPairs m ↔ p.1 < m ∧ p.2 < m ∧ p.1 ≠ p.2 := by
  rcases p with ⟨i, j⟩
  simp only [neqPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  exact ⟨fun ⟨_, hi, _, ⟨hj, hij⟩, rfl, rfl⟩ ↦ ⟨hi, hj, hij⟩,
    fun ⟨hi, hj, hij⟩ ↦ ⟨i, hi, j, ⟨hj, hij⟩, rfl, rfl⟩⟩

private lemma nodup_upperPairs (m : ℕ) : (upperPairs m).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ ↦ ?_, List.nodup_range.imp fun {i₁ i₂} hne ↦ ?_⟩
  · exact (List.nodup_range.filter _).map fun a b h ↦ (Prod.mk.inj h).2
  · refine List.disjoint_left.mpr fun p h1 h2 ↦ ?_
    simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, heq⟩ := h2
    exact hne (Prod.mk.inj heq).1.symm

private lemma length_upperPairs_le (m : ℕ) : (upperPairs m).length ≤ m * m := by
  unfold upperPairs
  rw [List.length_flatMap]
  have hle : ∀ x ∈ (List.range m).map (fun i ↦
      (((List.range m).filter fun j ↦ decide (i < j)).map fun j ↦ (i, j)).length), x ≤ m := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  exact (List.sum_le_length_nsmul _ m hle).trans (by simp)

private lemma length_neqPairs_le (m : ℕ) : (neqPairs m).length ≤ m * m := by
  unfold neqPairs
  rw [List.length_flatMap]
  have hle : ∀ x ∈ (List.range m).map (fun i ↦
      (((List.range m).filter fun j ↦ decide (i ≠ j)).map fun j ↦ (i, j)).length), x ≤ m := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  exact (List.sum_le_length_nsmul _ m hle).trans (by simp)

/-- Vector in `MRSS` representing selecting vertex `u < n` in clique slot `i < m`. -/
private def vertexVec (m n i u : ℕ) : List ℕ :=
  ((List.range m).map fun i' ↦ if i' == i then 1 else 0) ++
  ((upperPairs m).map fun _ ↦ 0) ++
  ((neqPairs m).map fun p ↦ if p.1 == i then u + 1 else 0) ++
  ((neqPairs m).map fun p ↦ if p.1 == i then n - u else 0)

/-- Vector in `MRSS` representing selecting adjacent edge `(u, v)` for slot pair `(i, j)` with
`i < j < m`. -/
private def edgeVec (m n i j u v : ℕ) : List ℕ :=
  ((List.range m).map fun _ ↦ 0) ++
  ((upperPairs m).map fun p ↦ if p.1 == i && p.2 == j then 1 else 0) ++
  ((neqPairs m).map fun p ↦
    if p.1 == i && p.2 == j then n - u
    else if p.1 == j && p.2 == i then n - v
    else 0) ++
  ((neqPairs m).map fun p ↦
    if p.1 == i && p.2 == j then u + 1
    else if p.1 == j && p.2 == i then v + 1
    else 0)

/-- Target vector of the `Clique → MRSS` reduction. -/
private def cliqueTarget (m n : ℕ) : List ℕ :=
  ((List.range m).map fun _ ↦ 1) ++
  ((upperPairs m).map fun _ ↦ 1) ++
  ((neqPairs m).map fun _ ↦ n + 1) ++
  ((neqPairs m).map fun _ ↦ n + 1)

private def mrssDim (m : ℕ) : ℕ :=
  m + (upperPairs m).length + (neqPairs m).length + (neqPairs m).length

private def mrssBudget (m : ℕ) : ℕ :=
  m + (upperPairs m).length

private lemma length_vertexVec (m n i u : ℕ) : (vertexVec m n i u).length = mrssDim m := by
  simp [vertexVec, mrssDim, Nat.add_assoc]

private lemma length_edgeVec (m n i j u v : ℕ) : (edgeVec m n i j u v).length = mrssDim m := by
  simp [edgeVec, mrssDim, Nat.add_assoc]

private lemma length_cliqueTarget (m n : ℕ) : (cliqueTarget m n).length = mrssDim m := by
  simp [cliqueTarget, mrssDim, Nat.add_assoc]

private lemma getD_quad {a b c d : List ℕ} :
    (∀ k < a.length, (a ++ b ++ c ++ d).getD k 0 = a.getD k 0) ∧
    (∀ k < b.length, (a ++ b ++ c ++ d).getD (a.length + k) 0 = b.getD k 0) ∧
    (∀ k < c.length, (a ++ b ++ c ++ d).getD (a.length + b.length + k) 0 = c.getD k 0) ∧
    (∀ k < d.length,
      (a ++ b ++ c ++ d).getD (a.length + b.length + c.length + k) 0 = d.getD k 0) := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · simp only [List.getD_eq_getElem?_getD, List.append_assoc]
    rw [List.getElem?_append_left hk]
  · simp only [List.getD_eq_getElem?_getD, List.append_assoc]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hk]
  · simp only [List.getD_eq_getElem?_getD, List.append_assoc]
    rw [List.getElem?_append_right (by omega),
      show a.length + b.length + k - a.length = b.length + k by omega,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hk]
  · simp only [List.getD_eq_getElem?_getD, List.append_assoc]
    rw [List.getElem?_append_right (by omega),
      show a.length + b.length + c.length + k - a.length = b.length + c.length + k by omega,
      List.getElem?_append_right (by omega),
      show b.length + c.length + k - b.length = c.length + k by omega,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

private lemma vertexVec_coord1 {m n i u k : ℕ} (hk : k < m) :
    (vertexVec m n i u).getD k 0 = if k = i then 1 else 0 := by
  have h := (getD_quad (a := (List.range m).map fun i' ↦ if i' == i then 1 else 0)
    (b := (upperPairs m).map fun _ ↦ 0)
    (c := (neqPairs m).map fun p ↦ if p.1 == i then u + 1 else 0)
    (d := (neqPairs m).map fun p ↦ if p.1 == i then n - u else 0)).1 k (by simp [hk])
  simpa [vertexVec, List.getD_eq_getElem?_getD, hk, beq_iff_eq] using h

private lemma vertexVec_coord2 {m n i u k : ℕ} (hk : k < (upperPairs m).length) :
    (vertexVec m n i u).getD (m + k) 0 = 0 := by
  have h := (getD_quad (a := (List.range m).map fun i' ↦ if i' == i then 1 else 0)
    (b := (upperPairs m).map fun _ ↦ 0)
    (c := (neqPairs m).map fun p ↦ if p.1 == i then u + 1 else 0)
    (d := (neqPairs m).map fun p ↦ if p.1 == i then n - u else 0)).2.1 k (by simp [hk])
  simpa [vertexVec, List.getD_eq_getElem?_getD, hk] using h

private lemma vertexVec_coord3 {m n i u k : ℕ} (hk : k < (neqPairs m).length) :
    (vertexVec m n i u).getD (m + (upperPairs m).length + k) 0 =
      if ((neqPairs m)[k]).1 = i then u + 1 else 0 := by
  have h := (getD_quad (a := (List.range m).map fun i' ↦ if i' == i then 1 else 0)
    (b := (upperPairs m).map fun _ ↦ 0)
    (c := (neqPairs m).map fun p ↦ if p.1 == i then u + 1 else 0)
    (d := (neqPairs m).map fun p ↦ if p.1 == i then n - u else 0)).2.2.1 k (by simp [hk])
  simpa [vertexVec, List.getD_eq_getElem?_getD, hk, beq_iff_eq] using h

private lemma vertexVec_coord4 {m n i u k : ℕ} (hk : k < (neqPairs m).length) :
    (vertexVec m n i u).getD (m + (upperPairs m).length + (neqPairs m).length + k) 0 =
      if ((neqPairs m)[k]).1 = i then n - u else 0 := by
  have h := (getD_quad (a := (List.range m).map fun i' ↦ if i' == i then 1 else 0)
    (b := (upperPairs m).map fun _ ↦ 0)
    (c := (neqPairs m).map fun p ↦ if p.1 == i then u + 1 else 0)
    (d := (neqPairs m).map fun p ↦ if p.1 == i then n - u else 0)).2.2.2 k (by simp [hk])
  simpa [vertexVec, List.getD_eq_getElem?_getD, hk, beq_iff_eq] using h

private lemma edgeVec_quad (m n i j u v : ℕ) :
    let e := edgeVec m n i j u v
    let b := (upperPairs m).map fun p ↦ if p.1 == i && p.2 == j then 1 else 0
    let c := (neqPairs m).map fun p ↦
      if p.1 == i && p.2 == j then n - u else if p.1 == j && p.2 == i then n - v else 0
    let d := (neqPairs m).map fun p ↦
      if p.1 == i && p.2 == j then u + 1 else if p.1 == j && p.2 == i then v + 1 else 0
    (∀ k < m, e.getD k 0 = 0) ∧
    (∀ k < b.length, e.getD (m + k) 0 = b.getD k 0) ∧
    (∀ k < c.length, e.getD (m + (upperPairs m).length + k) 0 = c.getD k 0) ∧
    (∀ k < d.length, e.getD (m + (upperPairs m).length + (neqPairs m).length + k) 0 =
      d.getD k 0) := by
  intro e b c d
  have h := getD_quad (a := (List.range m).map fun _ ↦ 0) (b := b) (c := c) (d := d)
  have ha : ((List.range m).map fun _ ↦ 0).length = m := by simp
  have hb : b.length = (upperPairs m).length := by simp [b]
  have hc : c.length = (neqPairs m).length := by simp [c]
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have h1 := h.1 k (ha.symm ▸ hk)
    dsimp only [e, edgeVec]; rw [List.getD_eq_getElem?_getD] at h1 ⊢; rw [h1]; simp [hk]
  · have h2 := h.2.1 k hk; rw [ha] at h2; dsimp only [e, edgeVec, b, c, d] at h2 ⊢; exact h2
  · have h3 := h.2.2.1 k hk; rw [ha, hb] at h3; dsimp only [e, edgeVec, b, c, d] at h3 ⊢; exact h3
  · have h4 := h.2.2.2 k hk
    rw [ha, hb, hc] at h4; dsimp only [e, edgeVec, b, c, d] at h4 ⊢; exact h4

private lemma prod_eq_iff {x : ℕ × ℕ} {a b : ℕ} : (x.1 = a ∧ x.2 = b) ↔ x = (a, b) := by
  cases x; simp

private lemma edgeVec_coord1 {m n i j u v k : ℕ} (hk : k < m) :
    (edgeVec m n i j u v).getD k 0 = 0 :=
  (edgeVec_quad m n i j u v).1 k hk

private lemma edgeVec_coord2 {m n i j u v k : ℕ} (hk : k < (upperPairs m).length) :
    (edgeVec m n i j u v).getD (m + k) 0 = if (upperPairs m)[k] = (i, j) then 1 else 0 := by
  have h := (edgeVec_quad m n i j u v).2.1 k (by simp [hk])
  simpa [List.getD_eq_getElem?_getD, hk, Bool.and_eq_true, beq_iff_eq, prod_eq_iff] using h

private lemma edgeVec_coord3 {m n i j u v k : ℕ} (hk : k < (neqPairs m).length) :
    (edgeVec m n i j u v).getD (m + (upperPairs m).length + k) 0 =
      if (neqPairs m)[k] = (i, j) then n - u
      else if (neqPairs m)[k] = (j, i) then n - v else 0 := by
  have h := (edgeVec_quad m n i j u v).2.2.1 k (by simp [hk])
  simpa [List.getD_eq_getElem?_getD, hk, Bool.and_eq_true, beq_iff_eq, prod_eq_iff] using h

private lemma edgeVec_coord4 {m n i j u v k : ℕ} (hk : k < (neqPairs m).length) :
    (edgeVec m n i j u v).getD (m + (upperPairs m).length + (neqPairs m).length + k) 0 =
      if (neqPairs m)[k] = (i, j) then u + 1
      else if (neqPairs m)[k] = (j, i) then v + 1 else 0 := by
  have h := (edgeVec_quad m n i j u v).2.2.2 k (by simp [hk])
  simpa [List.getD_eq_getElem?_getD, hk, Bool.and_eq_true, beq_iff_eq, prod_eq_iff] using h

private lemma cliqueTarget_coords (m n : ℕ) :
    (∀ k < m, (cliqueTarget m n).getD k 0 = 1) ∧
    (∀ k < (upperPairs m).length, (cliqueTarget m n).getD (m + k) 0 = 1) ∧
    (∀ k < (neqPairs m).length, (cliqueTarget m n).getD (m + (upperPairs m).length + k) 0 = n + 1) ∧
    (∀ k < (neqPairs m).length,
      (cliqueTarget m n).getD (m + (upperPairs m).length + (neqPairs m).length + k) 0 = n + 1) := by
  have h := getD_quad (a := (List.range m).map fun _ ↦ 1)
    (b := (upperPairs m).map fun _ ↦ 1)
    (c := (neqPairs m).map fun _ ↦ n + 1)
    (d := (neqPairs m).map fun _ ↦ n + 1)
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · simpa [cliqueTarget, List.getD_eq_getElem?_getD, hk] using h.1 k (by simp [hk])
  · simpa [cliqueTarget, List.getD_eq_getElem?_getD, hk] using h.2.1 k (by simp [hk])
  · simpa [cliqueTarget, List.getD_eq_getElem?_getD, hk] using h.2.2.1 k (by simp [hk])
  · simpa [cliqueTarget, List.getD_eq_getElem?_getD, hk] using h.2.2.2 k (by simp [hk])

private lemma vertexVec_ne_edgeVec {m n i u a b x y : ℕ} (hi : i < m) :
    vertexVec m n i u ≠ edgeVec m n a b x y := fun h ↦ by
  have hc := congrArg (fun l : List ℕ ↦ l.getD i 0) h
  rw [vertexVec_coord1 hi, edgeVec_coord1 hi] at hc
  simp at hc

private lemma vertexVec_inj {m n : ℕ} (hm : 2 ≤ m) {i₁ u₁ i₂ u₂ : ℕ}
    (hi₁ : i₁ < m) (hi₂ : i₂ < m) (h : vertexVec m n i₁ u₁ = vertexVec m n i₂ u₂) :
    i₁ = i₂ ∧ u₁ = u₂ := by
  have hi : i₁ = i₂ := by
    by_contra hne
    have hc := congrArg (fun l : List ℕ ↦ l.getD i₁ 0) h
    rw [vertexVec_coord1 hi₁, vertexVec_coord1 hi₁] at hc
    simp [hne] at hc
  subst hi
  let j : ℕ := if i₁ = 0 then 1 else 0
  have hmem : (i₁, j) ∈ neqPairs m := mem_neqPairs.mpr ⟨hi₁, by dsimp [j]; split_ifs <;> omega,
    by dsimp [j]; split_ifs <;> omega⟩
  obtain ⟨k, hk, hkp⟩ := List.getElem_of_mem hmem
  have hc := congrArg (fun l : List ℕ ↦ l.getD (m + (upperPairs m).length + k) 0) h
  rw [vertexVec_coord3 hk, vertexVec_coord3 hk, hkp] at hc
  simp only [↓reduceIte, Nat.add_right_cancel_iff] at hc
  exact ⟨rfl, hc⟩

private lemma edgeVec_inj {m n i₁ j₁ u₁ v₁ i₂ j₂ u₂ v₂ : ℕ}
    (h1 : i₁ < j₁) (hj₁ : j₁ < m) (h2 : i₂ < j₂) (hj₂ : j₂ < m)
    (h : edgeVec m n i₁ j₁ u₁ v₁ = edgeVec m n i₂ j₂ u₂ v₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  have hmemU : (i₁, j₁) ∈ upperPairs m := mem_upperPairs.mpr ⟨by omega, hj₁, h1⟩
  obtain ⟨k, hk, hkp⟩ := List.getElem_of_mem hmemU
  have hc := congrArg (fun l : List ℕ ↦ l.getD (m + k) 0) h
  rw [edgeVec_coord2 hk, edgeVec_coord2 hk, hkp] at hc
  have hij : (i₁, j₁) = (i₂, j₂) := by
    by_contra hne; simp [hne] at hc
  rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
  have hne_ji : (i₁, j₁) ≠ (j₁, i₁) := fun heq ↦ by have := (Prod.mk.inj heq).1; omega
  obtain ⟨ka, hka, hkpa⟩ :=
    List.getElem_of_mem (mem_neqPairs.mpr ⟨by omega, hj₁, by omega⟩ : (i₁, j₁) ∈ neqPairs m)
  obtain ⟨kb, hkb, hkpb⟩ :=
    List.getElem_of_mem (mem_neqPairs.mpr ⟨hj₁, by omega, by omega⟩ : (j₁, i₁) ∈ neqPairs m)
  have hu := congrArg
    (fun l : List ℕ ↦ l.getD (m + (upperPairs m).length + (neqPairs m).length + ka) 0) h
  rw [edgeVec_coord4 hka, edgeVec_coord4 hka, hkpa] at hu
  simp only [↓reduceIte, Nat.add_right_cancel_iff] at hu
  have hv := congrArg
    (fun l : List ℕ ↦ l.getD (m + (upperPairs m).length + (neqPairs m).length + kb) 0) h
  rw [edgeVec_coord4 hkb, edgeVec_coord4 hkb, hkpb] at hv
  simp only [hne_ji.symm, ↓reduceIte, Nat.add_right_cancel_iff] at hv
  exact ⟨rfl, rfl, hu, hv⟩

/-- Ordered pairs `(u, v)` with `u, v < |V|` whose corresponding distinct vertices of `G` are
adjacent in `G`. -/
private def adjIndexPairs (G : Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  let n := V.length
  (List.range n).flatMap fun u ↦
    ((List.range n).filter fun v ↦ G.adjBool (V.getD u 0) (V.getD v 0)).map fun v ↦ (u, v)

private lemma mem_adjIndexPairs {G : Graph} {e : ℕ × ℕ} :
    e ∈ adjIndexPairs G ↔
      e.1 < G.distinctVertices.length ∧ e.2 < G.distinctVertices.length ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD e.1 0) (G.distinctVertices.getD e.2 0) := by
  rcases e with ⟨u, v⟩
  simp only [adjIndexPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Graph.adjBool_eq_true_iff, Prod.mk.injEq]
  exact ⟨fun ⟨_, hu, _, ⟨hv, hadj⟩, rfl, rfl⟩ ↦ ⟨hu, hv, hadj⟩,
    fun ⟨hu, hv, hadj⟩ ↦ ⟨u, hu, v, ⟨hv, hadj⟩, rfl, rfl⟩⟩

private lemma nodup_adjIndexPairs (G : Graph) : (adjIndexPairs G).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun u _ ↦ ?_, List.nodup_range.imp fun {u₁ u₂} hne ↦ ?_⟩
  · exact (List.nodup_range.filter _).map fun a b h ↦ (Prod.mk.inj h).2
  · refine List.disjoint_left.mpr fun p h1 h2 ↦ ?_
    simp only [List.mem_map, List.mem_filter, List.mem_range] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, heq⟩ := h2
    exact hne (Prod.mk.inj heq).1.symm

/-- All vectors emitted by the `Clique → MRSS` reduction for `2 ≤ m ≤ n`. -/
private def cliqueVectors (G : Graph) (m : ℕ) : List (List ℕ) :=
  let n := G.distinctVertices.length
  let vPart := (List.range m).flatMap fun i ↦ (List.range n).map fun u ↦ vertexVec m n i u
  let ePart := (upperPairs m).flatMap fun p ↦
    (adjIndexPairs G).map fun e ↦ edgeVec m n p.1 p.2 e.1 e.2
  vPart ++ ePart

private lemma nodup_cliqueVectors (G : Graph) {m : ℕ} (hm : 2 ≤ m) :
    (cliqueVectors G m).Nodup := by
  set n := G.distinctVertices.length
  have hvNd :
      ((List.range m).flatMap fun i ↦ (List.range n).map fun u ↦ vertexVec m n i u).Nodup := by
    refine List.nodup_flatMap.mpr
      ⟨fun i hi ↦ ?_, List.nodup_range.imp_of_mem fun {i₁ i₂} h1 h2 hne ↦ ?_⟩
    · have him := List.mem_range.mp hi
      exact List.nodup_range.map fun u₁ u₂ h ↦ (vertexVec_inj hm him him h).2
    · refine List.disjoint_left.mpr fun s hs1 hs2 ↦ ?_
      simp only [List.mem_map, List.mem_range] at h1 h2 hs1 hs2
      obtain ⟨u₁, _, rfl⟩ := hs1; obtain ⟨u₂, _, heq⟩ := hs2
      exact hne (vertexVec_inj hm h1 h2 heq.symm).1
  have heNd : ((upperPairs m).flatMap fun p ↦
      (adjIndexPairs G).map fun e ↦ edgeVec m n p.1 p.2 e.1 e.2).Nodup := by
    refine List.nodup_flatMap.mpr
      ⟨fun p hp ↦ ?_, (nodup_upperPairs m).imp_of_mem fun {p₁ p₂} hp1 hp2 hne ↦ ?_⟩
    · obtain ⟨_, hj, hij⟩ := mem_upperPairs.mp hp
      exact (nodup_adjIndexPairs G).map fun e₁ e₂ h ↦
        Prod.ext (edgeVec_inj hij hj hij hj h).2.2.1 (edgeVec_inj hij hj hij hj h).2.2.2
    · refine List.disjoint_left.mpr fun s hs1 hs2 ↦ ?_
      obtain ⟨_, hj1, hij1⟩ := mem_upperPairs.mp hp1
      obtain ⟨_, hj2, hij2⟩ := mem_upperPairs.mp hp2
      simp only [List.mem_map] at hs1 hs2
      obtain ⟨e₁, _, rfl⟩ := hs1; obtain ⟨e₂, _, heq⟩ := hs2
      have h := edgeVec_inj hij1 hj1 hij2 hj2 heq.symm
      exact hne (Prod.ext h.1 h.2.1)
  refine hvNd.append heNd fun s hs1 hs2 ↦ ?_
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hs1 hs2
  obtain ⟨i, hi, u, _, rfl⟩ := hs1
  obtain ⟨p, _, e, _, heq⟩ := hs2
  exact vertexVec_ne_edgeVec hi heq.symm

/-- Polynomial-time FPT reduction from `Clique` (`CliqueInstance`) to unary-encoded `MRSS`. -/
def cliqueToMRSS (x : CliqueInstance) : MRSSInstance :=
  let n := x.graph.distinctVertices.length
  let m := x.m
  if m == 0 then mrssYesInstance
  else if m == 1 then
    if n == 0 then mrssNoInstance else mrssYesInstance
  else if decide (m ≤ n) then
    ⟨mrssDim m, mrssBudget m, cliqueVectors x.graph m, cliqueTarget m n⟩
  else mrssNoInstance

/-- Combined parameter upper bound `(cliqueToMRSS x).param ≤ 6 * x.m * x.m + 2`. -/
theorem cliqueToMRSS_param_le (x : CliqueInstance) :
    (cliqueToMRSS x).param ≤ 6 * x.m * x.m + 2 := by
  simp only [cliqueToMRSS, MRSSInstance.param]
  split_ifs
  · simp [mrssYesInstance]
  · simp [mrssNoInstance]
  · simp [mrssYesInstance]
  · have hu := length_upperPairs_le x.m
    have hn := length_neqPairs_le x.m
    have hm2 : x.m ≤ x.m * x.m := Nat.le_mul_self x.m
    have h6 : 6 * x.m * x.m = 6 * (x.m * x.m) := Nat.mul_assoc 6 x.m x.m
    dsimp [mrssDim, mrssBudget]
    omega
  · simp [mrssNoInstance]

private lemma clique_iff_fin_map (G : Graph) (m : ℕ) :
    (⟨G, m⟩ : CliqueInstance) ∈ Clique ↔
      ∃ f : Fin m → Fin G.distinctVertices.length,
        ∀ i j : Fin m, i < j →
          G.toSimpleGraph.Adj (G.distinctVertices.getD (f i).1 0)
            (G.distinctVertices.getD (f j).1 0) := by
  classical
  constructor
  · rintro ⟨S, hS⟩
    have hcard : S.card = m := hS.2
    let iso := S.orderIsoOfFin hcard
    refine ⟨fun i ↦ G.vertexEquiv.symm (iso i).1, fun i j hij ↦ ?_⟩
    have hne : (iso i : {v // v ∈ G.vertices}) ≠ (iso j : {v // v ∈ G.vertices}) :=
      fun heq ↦ (ne_of_lt hij) (iso.injective (Subtype.ext heq))
    have hadj : G.induced.Adj (iso i).1 (iso j).1 := hS.1 (iso i).2 (iso j).2 hne
    rw [Graph.induced_adj] at hadj
    have hi := G.vertexEquiv_apply (G.vertexEquiv.symm (iso i).1)
    have hj := G.vertexEquiv_apply (G.vertexEquiv.symm (iso j).1)
    simp only [Equiv.apply_symm_apply] at hi hj
    rwa [← hi, ← hj]
  · rintro ⟨f, hf⟩
    have hinj : Function.Injective f := fun i j hij ↦ by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact (G.toSimpleGraph.loopless.irrefl _ (hij ▸ hf i j hlt)).elim
      · rfl
      · exact (G.toSimpleGraph.loopless.irrefl _ (hij ▸ hf j i hgt)).elim
    let g : Fin m → {v // v ∈ G.vertices} := fun i ↦ G.vertexEquiv (f i)
    have hginj : Function.Injective g := G.vertexEquiv.injective.comp hinj
    let S : Finset {v // v ∈ G.vertices} := Finset.univ.image g
    refine ⟨S, ⟨fun a ha b hb hab ↦ ?_, ?_⟩⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
      have hij : i ≠ j := fun h ↦ hab (congrArg g h)
      rw [Graph.induced_adj]
      dsimp [g]
      rw [G.vertexEquiv_apply, G.vertexEquiv_apply]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hf i j hlt
      · exact (hf j i hgt).symm
    · rw [Finset.card_image_of_injective _ hginj, Finset.card_fin]

/-- Exact correctness of `cliqueToMRSS`: `cliqueToMRSS x ∈ MRSS ↔ x ∈ Clique`. -/
theorem cliqueToMRSS_mem_iff (x : CliqueInstance) :
    cliqueToMRSS x ∈ MRSS ↔ x ∈ Clique := by
  classical
  rcases x with ⟨G, m⟩
  set n := G.distinctVertices.length
  rcases m with _ | _ | m'
  · simp only [cliqueToMRSS, beq_self_eq_true, ↓reduceIte, mrssYesInstance_mem, true_iff,
      mem_Clique_iff_mk]
    exact ⟨∅, by simp, by simp⟩
  · by_cases hn0 : n = 0
    · have hemp : G.vertices = [] := by
        cases hV : G.vertices with
        | nil => rfl
        | cons a tl =>
            have : a ∈ G.distinctVertices := G.mem_distinctVertices.mpr (by simp [hV])
            have hpos := List.length_pos_of_mem this
            omega
      have hred1 : cliqueToMRSS ⟨G, 1⟩ = mrssNoInstance := by
        simp [cliqueToMRSS, show G.distinctVertices.length = 0 from hn0]
      rw [hred1, mem_Clique_iff_mk]
      refine ⟨fun h ↦ (mrssNoInstance_not_mem h).elim, fun ⟨S, hsub, hcl⟩ ↦ ?_⟩
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by have := hcl.2; omega : 0 < S.card)
      simpa [hemp] using hsub v hv
    · have hred1 : cliqueToMRSS ⟨G, 1⟩ = mrssYesInstance := by
        simp [cliqueToMRSS, show G.distinctVertices.length ≠ 0 from hn0]
      rw [hred1, mem_Clique_iff_mk]
      refine ⟨fun _ ↦ ?_, fun _ ↦ mrssYesInstance_mem⟩
      have hpos : 0 < G.distinctVertices.length := by omega
      let v := G.distinctVertices[0]
      exact ⟨{v}, fun u hu ↦ by
        rcases Finset.mem_singleton.mp hu with rfl
        exact G.mem_distinctVertices.mp (List.getElem_mem hpos), by simp⟩
  · set m := m' + 2
    have hm2 : 2 ≤ m := by omega
    have hm0 : (m == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hm1 : (m == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
    by_cases hmn : m ≤ n
    · have hred : cliqueToMRSS ⟨G, m⟩ =
          ⟨mrssDim m, mrssBudget m, cliqueVectors G m, cliqueTarget m n⟩ := by
        simp [cliqueToMRSS, hm0, hm1, hmn, n]
      rw [hred, clique_iff_fin_map]
      have hwf1 : (cliqueVectors G m).Nodup := nodup_cliqueVectors G hm2
      have hwf2 : (cliqueTarget m n).length = mrssDim m := length_cliqueTarget m n
      have hwf3 : ∀ s ∈ cliqueVectors G m, s.length = mrssDim m := by
        intro s hs
        simp only [cliqueVectors, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_map] at hs
        rcases hs with ⟨i, _, u, _, rfl⟩ | ⟨p, _, e, _, rfl⟩
        · exact length_vertexVec m n i u
        · exact length_edgeVec m n p.1 p.2 e.1 e.2
      rw [mem_mrss_iff]
      have ht := cliqueTarget_coords m n
      constructor
      · -- Reverse direction: MRSS solution -> m-clique in G
        rintro ⟨_, _, _, S', hsub, hcard, hsum⟩
        let BV (i : ℕ) : Finset (List ℕ) :=
          S'.filter fun s ↦ ∃ u < n, s = vertexVec m n i u
        let BE (p : ℕ × ℕ) : Finset (List ℕ) :=
          S'.filter fun s ↦ ∃ e ∈ adjIndexPairs G, s = edgeVec m n p.1 p.2 e.1 e.2
        have hBV_pos : ∀ i < m, 1 ≤ (BV i).card := by
          intro i hi
          by_contra h0
          have hemp : BV i = ∅ := Finset.card_eq_zero.mp (by omega)
          have hzero : ∀ s ∈ S', s.getD i 0 = 0 := by
            intro s hs
            have hmem := hsub s hs
            simp only [cliqueVectors, List.mem_append, List.mem_flatMap, List.mem_range,
              List.mem_map] at hmem
            rcases hmem with ⟨i', hi', u, hu, rfl⟩ | ⟨p, _, e, _, rfl⟩
            · rw [vertexVec_coord1 hi]
              split_ifs with hki
              · subst hki
                have hmemB : vertexVec m n i u ∈ BV i := Finset.mem_filter.mpr ⟨hs, u, hu, rfl⟩
                rw [hemp] at hmemB
                exact (Finset.notMem_empty _ hmemB).elim
              · rfl
            · exact edgeVec_coord1 hi
          have hs0 : ∑ s ∈ S', s.getD i 0 = 0 := Finset.sum_eq_zero hzero
          have hge := hsum i (by dsimp [mrssDim]; omega)
          rw [ht.1 i hi, hs0] at hge; omega
        have hBE_pos : ∀ p ∈ upperPairs m, 1 ≤ (BE p).card := by
          intro p hp
          obtain ⟨k, hk, hkp⟩ := List.getElem_of_mem hp
          by_contra h0
          have hemp : BE p = ∅ := Finset.card_eq_zero.mp (by omega)
          have hzero : ∀ s ∈ S', s.getD (m + k) 0 = 0 := by
            intro s hs
            have hmem := hsub s hs
            simp only [cliqueVectors, List.mem_append, List.mem_flatMap, List.mem_range,
              List.mem_map] at hmem
            rcases hmem with ⟨i', _, u, _, rfl⟩ | ⟨q, _, e, he, rfl⟩
            · exact vertexVec_coord2 hk
            · rw [edgeVec_coord2 hk, hkp]
              split_ifs with hpq
              · have hmemB : edgeVec m n q.1 q.2 e.1 e.2 ∈ BE p :=
                  Finset.mem_filter.mpr ⟨hs, e, he, by rw [hpq]⟩
                rw [hemp] at hmemB
                exact (Finset.notMem_empty _ hmemB).elim
              · rfl
          have hs0 : ∑ s ∈ S', s.getD (m + k) 0 = 0 := Finset.sum_eq_zero hzero
          have hge := hsum (m + k) (by dsimp [mrssDim]; omega)
          rw [ht.2.1 k hk, hs0] at hge; omega
        have hBV_disj : ∀ i₁ < m, ∀ i₂ < m, i₁ ≠ i₂ → Disjoint (BV i₁) (BV i₂) :=
          fun i₁ h1 i₂ h2 hne ↦ Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
            obtain ⟨_, u₁, _, rfl⟩ := Finset.mem_filter.mp hs1
            obtain ⟨_, u₂, _, heq⟩ := Finset.mem_filter.mp hs2
            exact hne (vertexVec_inj hm2 h1 h2 heq).1
        have hBE_disj : ∀ p₁ ∈ upperPairs m, ∀ p₂ ∈ upperPairs m, p₁ ≠ p₂ →
            Disjoint (BE p₁) (BE p₂) :=
          fun p₁ hp1 p₂ hp2 hne ↦ Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
            obtain ⟨_, hj1, hij1⟩ := mem_upperPairs.mp hp1
            obtain ⟨_, hj2, hij2⟩ := mem_upperPairs.mp hp2
            obtain ⟨_, e₁, _, rfl⟩ := Finset.mem_filter.mp hs1
            obtain ⟨_, e₂, _, heq⟩ := Finset.mem_filter.mp hs2
            have h := edgeVec_inj hij1 hj1 hij2 hj2 heq
            exact hne (Prod.ext h.1 h.2.1)
        have hVE_disj : ∀ i < m, ∀ p ∈ upperPairs m, Disjoint (BV i) (BE p) :=
          fun i hi p _ ↦ Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
            obtain ⟨_, u, _, rfl⟩ := Finset.mem_filter.mp hs1
            obtain ⟨_, e, _, heq⟩ := Finset.mem_filter.mp hs2
            exact vertexVec_ne_edgeVec hi heq
        let Uset := (upperPairs m).toFinset
        have hUcard : Uset.card = (upperPairs m).length :=
          List.toFinset_card_of_nodup (nodup_upperPairs m)
        let allV := (Finset.range m).biUnion BV
        let allE := Uset.biUnion BE
        have hdisjVE : Disjoint allV allE := Finset.disjoint_left.mpr fun s hsV hsE ↦ by
          obtain ⟨i, hi, hsi⟩ := Finset.mem_biUnion.mp hsV
          obtain ⟨p, hp, hsp⟩ := Finset.mem_biUnion.mp hsE
          exact Finset.disjoint_left.mp
            (hVE_disj i (Finset.mem_range.mp hi) p (List.mem_toFinset.mp hp)) hsi hsp
        have hcardV : allV.card = ∑ i ∈ Finset.range m, (BV i).card :=
          Finset.card_biUnion fun i₁ h1 i₂ h2 hne ↦
            hBV_disj i₁ (Finset.mem_range.mp h1) i₂ (Finset.mem_range.mp h2) hne
        have hcardE : allE.card = ∑ p ∈ Uset, (BE p).card :=
          Finset.card_biUnion fun p₁ h1 p₂ h2 hne ↦
            hBE_disj p₁ (List.mem_toFinset.mp h1) p₂ (List.mem_toFinset.mp h2) hne
        have hsubAll : allV ∪ allE ⊆ S' := fun s hs ↦ by
          rcases Finset.mem_union.mp hs with hsV | hsE
          · obtain ⟨i, _, hsi⟩ := Finset.mem_biUnion.mp hsV; exact (Finset.mem_filter.mp hsi).1
          · obtain ⟨p, _, hsp⟩ := Finset.mem_biUnion.mp hsE; exact (Finset.mem_filter.mp hsp).1
        have hgeV : m ≤ ∑ i ∈ Finset.range m, (BV i).card := by
          calc m = ∑ _i ∈ Finset.range m, 1 := by simp
            _ ≤ ∑ i ∈ Finset.range m, (BV i).card :=
                Finset.sum_le_sum fun i hi ↦ hBV_pos i (Finset.mem_range.mp hi)
        have hgeE : (upperPairs m).length ≤ ∑ p ∈ Uset, (BE p).card := by
          calc (upperPairs m).length = ∑ _p ∈ Uset, 1 := by simp [hUcard]
            _ ≤ ∑ p ∈ Uset, (BE p).card :=
                Finset.sum_le_sum fun p hp ↦ hBE_pos p (List.mem_toFinset.mp hp)
        have htot : (allV ∪ allE).card ≤ m + (upperPairs m).length :=
          (Finset.card_le_card hsubAll).trans hcard
        rw [Finset.card_union_of_disjoint hdisjVE, hcardV, hcardE] at htot
        have heqAll : S' = allV ∪ allE := (Finset.eq_of_subset_of_card_le hsubAll (by
          rw [Finset.card_union_of_disjoint hdisjVE, hcardV, hcardE]; dsimp [mrssBudget] at hcard
          omega)).symm
        have hBV_one : ∀ i < m, (BV i).card = 1 := fun i hi ↦ by
          by_contra hne1
          have hgt : 1 < (BV i).card := by have := hBV_pos i hi; omega
          have hsumGt : m < ∑ i' ∈ Finset.range m, (BV i').card := by
            have := Finset.sum_lt_sum (fun i' hi' ↦ hBV_pos i' (Finset.mem_range.mp hi'))
              ⟨i, Finset.mem_range.mpr hi, hgt⟩
            simpa using this
          omega
        have hBE_one : ∀ p ∈ upperPairs m, (BE p).card = 1 := fun p hp ↦ by
          by_contra hne1
          have hgt : 1 < (BE p).card := by have := hBE_pos p hp; omega
          have hsumGt : (upperPairs m).length < ∑ q ∈ Uset, (BE q).card := by
            have hlt := Finset.sum_lt_sum (fun q hq ↦ hBE_pos q (List.mem_toFinset.mp hq))
              ⟨p, List.mem_toFinset.mpr hp, hgt⟩
            rw [Finset.sum_const, smul_eq_mul, mul_one, hUcard] at hlt
            exact hlt
          omega
        have hexV (i : Fin m) : ∃ u : Fin n, BV i.1 = {vertexVec m n i.1 u.1} := by
          obtain ⟨s, hs⟩ := Finset.card_eq_one.mp (hBV_one i.1 i.2)
          have hmem : s ∈ BV i.1 := hs ▸ Finset.mem_singleton_self s
          obtain ⟨_, u, hu, rfl⟩ := Finset.mem_filter.mp hmem
          exact ⟨⟨u, hu⟩, hs⟩
        choose f hf using hexV
        refine ⟨f, fun i j hij ↦ ?_⟩
        have hp : (i.1, j.1) ∈ upperPairs m := mem_upperPairs.mpr ⟨i.2, j.2, hij⟩
        obtain ⟨se, hse⟩ := Finset.card_eq_one.mp (hBE_one (i.1, j.1) hp)
        obtain ⟨_, e, he, rfl⟩ := Finset.mem_filter.mp (hse ▸ Finset.mem_singleton_self se)
        obtain ⟨heu, hev, headj⟩ := mem_adjIndexPairs.mp he
        -- Check consistency at (i, j) ∈ neqPairs m and (j, i) ∈ neqPairs m
        have hcheck (a b : Fin m) (hab : a.1 ≠ b.1) (endpt : ℕ)
            (he3 : ∀ k (hk : k < (neqPairs m).length), (neqPairs m)[k] = (a.1, b.1) →
              (edgeVec m n i.1 j.1 e.1 e.2).getD (m + (upperPairs m).length + k) 0 = n - endpt)
            (he4 : ∀ k (hk : k < (neqPairs m).length), (neqPairs m)[k] = (a.1, b.1) →
              (edgeVec m n i.1 j.1 e.1 e.2).getD
                (m + (upperPairs m).length + (neqPairs m).length + k) 0 = endpt + 1)
            (honly : ∀ q ∈ upperPairs m, q ≠ (i.1, j.1) →
              (a.1, b.1) ≠ q ∧ (a.1, b.1) ≠ (q.2, q.1)) :
            (f a).1 = endpt := by
          obtain ⟨k, hk, hkp⟩ :=
            List.getElem_of_mem (mem_neqPairs.mpr ⟨a.2, b.2, hab⟩ : (a.1, b.1) ∈ neqPairs m)
          have hevalSum (idx : ℕ)
              (hvZero : ∀ i' < m, i' ≠ a.1 → ∀ u, (vertexVec m n i' u).getD idx 0 = 0)
              (heZero : ∀ q ∈ upperPairs m, q ≠ (i.1, j.1) → ∀ d : ℕ × ℕ,
                (edgeVec m n q.1 q.2 d.1 d.2).getD idx 0 = 0) :
              ∑ s ∈ S', s.getD idx 0 =
                (vertexVec m n a.1 (f a).1).getD idx 0 +
                  (edgeVec m n i.1 j.1 e.1 e.2).getD idx 0 := by
            rw [heqAll, Finset.sum_union hdisjVE,
              Finset.sum_biUnion (fun i₁ h1 i₂ h2 hne ↦
                hBV_disj i₁ (Finset.mem_range.mp h1) i₂ (Finset.mem_range.mp h2) hne),
              Finset.sum_biUnion (fun p₁ h1 p₂ h2 hne ↦
                hBE_disj p₁ (List.mem_toFinset.mp h1) p₂ (List.mem_toFinset.mp h2) hne)]
            have hsV : ∑ i' ∈ Finset.range m, ∑ s ∈ BV i', s.getD idx 0 =
                (vertexVec m n a.1 (f a).1).getD idx 0 := by
              rw [Finset.sum_eq_single a.1]
              · rw [hf a, Finset.sum_singleton]
              · intro i' hi' hne
                refine Finset.sum_eq_zero fun s hs ↦ ?_
                obtain ⟨_, u, _, rfl⟩ := Finset.mem_filter.mp hs
                exact hvZero i' (Finset.mem_range.mp hi') hne u
              · intro ha; exact (ha (Finset.mem_range.mpr a.2)).elim
            have hsE : ∑ q ∈ Uset, ∑ s ∈ BE q, s.getD idx 0 =
                (edgeVec m n i.1 j.1 e.1 e.2).getD idx 0 := by
              rw [Finset.sum_eq_single (i.1, j.1)]
              · rw [hse, Finset.sum_singleton]
              · intro q hq hne
                refine Finset.sum_eq_zero fun s hs ↦ ?_
                obtain ⟨_, d, _, rfl⟩ := Finset.mem_filter.mp hs
                exact heZero q (List.mem_toFinset.mp hq) hne d
              · intro hnot; exact (hnot (List.mem_toFinset.mpr hp)).elim
            rw [hsV, hsE]
          have hs3 := hevalSum (m + (upperPairs m).length + k)
            (fun i' _ hne u ↦ by rw [vertexVec_coord3 hk, hkp]; simp [hne.symm])
            (fun q hq hne d ↦ by
              obtain ⟨hn1, hn2⟩ := honly q hq hne
              rw [edgeVec_coord3 hk, hkp]; simp [hn1, hn2])
          rw [vertexVec_coord3 hk, hkp, he3 k hk hkp] at hs3
          simp only [↓reduceIte] at hs3
          have hs4 := hevalSum (m + (upperPairs m).length + (neqPairs m).length + k)
            (fun i' _ hne u ↦ by rw [vertexVec_coord4 hk, hkp]; simp [hne.symm])
            (fun q hq hne d ↦ by
              obtain ⟨hn1, hn2⟩ := honly q hq hne
              rw [edgeVec_coord4 hk, hkp]; simp [hn1, hn2])
          rw [vertexVec_coord4 hk, hkp, he4 k hk hkp] at hs4
          simp only [↓reduceIte] at hs4
          have hge3 := hsum (m + (upperPairs m).length + k) (by dsimp [mrssDim]; omega)
          have hge4 := hsum (m + (upperPairs m).length + (neqPairs m).length + k)
            (by dsimp [mrssDim]; omega)
          rw [ht.2.2.1 k hk, hs3] at hge3
          rw [ht.2.2.2 k hk, hs4] at hge4
          have hfa := (f a).2
          omega
        have hfi : (f i).1 = e.1 := hcheck i j (ne_of_lt hij) e.1
          (fun k hk hkp ↦ by rw [edgeVec_coord3 hk, hkp]; simp only [↓reduceIte])
          (fun k hk hkp ↦ by rw [edgeVec_coord4 hk, hkp]; simp only [↓reduceIte])
          (fun q hq hne ↦ ⟨hne.symm, fun heq ↦ by
            have := (mem_upperPairs.mp hq).2.2
            rcases Prod.mk.inj heq with ⟨h1, h2⟩; omega⟩)
        have hfj : (f j).1 = e.2 := hcheck j i (ne_of_gt hij) e.2
          (fun k hk hkp ↦ by
            have hne' : (j.1, i.1) ≠ (i.1, j.1) := fun h ↦ by
              have := (Prod.mk.inj h).1; omega
            rw [edgeVec_coord3 hk, hkp]; simp only [hne', ↓reduceIte])
          (fun k hk hkp ↦ by
            have hne' : (j.1, i.1) ≠ (i.1, j.1) := fun h ↦ by
              have := (Prod.mk.inj h).1; omega
            rw [edgeVec_coord4 hk, hkp]; simp only [hne', ↓reduceIte])
          (fun q hq hne ↦ ⟨fun heq ↦ by
              have := (mem_upperPairs.mp hq).2.2
              rcases Prod.mk.inj heq with ⟨h1, h2⟩; omega,
            fun heq ↦ hne (Prod.ext (Prod.mk.inj heq).2.symm (Prod.mk.inj heq).1.symm)⟩)
        rwa [hfi, hfj]
      · -- Forward direction: m-clique in G -> MRSS solution
        rintro ⟨f, hf⟩
        let SV : Finset (List ℕ) :=
          (Finset.univ : Finset (Fin m)).image fun i ↦ vertexVec m n i.1 (f i).1
        let SE : Finset (List ℕ) :=
          (upperPairs m).toFinset.attach.image fun p ↦
            have hp := mem_upperPairs.mp (List.mem_toFinset.mp p.2)
            edgeVec m n p.1.1 p.1.2 (f ⟨p.1.1, hp.1⟩).1 (f ⟨p.1.2, hp.2.1⟩).1
        have hdisj : Disjoint SV SE := Finset.disjoint_left.mpr fun s hsV hsE ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hsV
          obtain ⟨p, _, heq⟩ := Finset.mem_image.mp hsE
          exact vertexVec_ne_edgeVec i.2 heq.symm
        refine ⟨hwf1, hwf2, hwf3, SV ∪ SE, fun s hs ↦ ?_, ?_, fun idx hidx ↦ ?_⟩
        · simp only [cliqueVectors, List.mem_append, List.mem_flatMap, List.mem_range,
            List.mem_map]
          rcases Finset.mem_union.mp hs with hsV | hsE
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hsV
            exact .inl ⟨i.1, i.2, (f i).1, (f i).2, rfl⟩
          · obtain ⟨⟨p, hp⟩, _, rfl⟩ := Finset.mem_image.mp hsE
            have hpm := List.mem_toFinset.mp hp
            obtain ⟨h1, h2, h12⟩ := mem_upperPairs.mp hpm
            exact .inr ⟨p, hpm, ((f ⟨p.1, h1⟩).1, (f ⟨p.2, h2⟩).1),
              mem_adjIndexPairs.mpr ⟨(f _).2, (f _).2, hf ⟨p.1, h1⟩ ⟨p.2, h2⟩ h12⟩, rfl⟩
        · rw [Finset.card_union_of_disjoint hdisj]
          have hc1 : SV.card ≤ m := Finset.card_image_le.trans (by simp)
          have hc2 : SE.card ≤ (upperPairs m).length := Finset.card_image_le.trans
            (by rw [Finset.card_attach, List.toFinset_card_of_nodup (nodup_upperPairs m)])
          dsimp [mrssBudget]; omega
        · dsimp [mrssDim] at hidx
          by_cases h1 : idx < m
          · rw [ht.1 idx h1]
            have hmem : vertexVec m n idx (f ⟨idx, h1⟩).1 ∈ SV ∪ SE :=
              Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨idx, h1⟩, Finset.mem_univ _, rfl⟩)
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
            rw [vertexVec_coord1 h1]; simp only [↓reduceIte, le_refl]
          · by_cases h2 : idx < m + (upperPairs m).length
            · set k := idx - m
              have hk : k < (upperPairs m).length := by omega
              have hidx_eq : idx = m + k := by omega
              rw [hidx_eq, ht.2.1 k hk]
              let p := (upperPairs m)[k]
              have hp : p ∈ (upperPairs m).toFinset := List.mem_toFinset.mpr (List.getElem_mem hk)
              have hpm := mem_upperPairs.mp (List.mem_toFinset.mp hp)
              let se := edgeVec m n p.1 p.2 (f ⟨p.1, hpm.1⟩).1 (f ⟨p.2, hpm.2.1⟩).1
              have hmem : se ∈ SV ∪ SE :=
                Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩)
              refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
              dsimp [se]; rw [edgeVec_coord2 hk]
              have hpeq : (upperPairs m)[k] = ((upperPairs m)[k].1, (upperPairs m)[k].2) := rfl
              rw [← hpeq]; simp only [↓reduceIte, le_refl]
            · by_cases h3 : idx < m + (upperPairs m).length + (neqPairs m).length
              · set k := idx - (m + (upperPairs m).length)
                have hk : k < (neqPairs m).length := by omega
                have hidx_eq : idx = m + (upperPairs m).length + k := by omega
                rw [hidx_eq, ht.2.2.1 k hk]
                rcases hq : (neqPairs m)[k] with ⟨a, b⟩
                obtain ⟨ha, hb, hab⟩ := mem_neqPairs.mp (hq ▸ List.getElem_mem hk)
                let sv := vertexVec m n a (f ⟨a, ha⟩).1
                have hsv : sv ∈ SV ∪ SE := Finset.mem_union_left _
                  (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩)
                rcases lt_or_gt_of_ne hab with hlt | hgt
                · have hp : (a, b) ∈ (upperPairs m).toFinset :=
                    List.mem_toFinset.mpr (mem_upperPairs.mpr ⟨ha, hb, hlt⟩)
                  let se := edgeVec m n a b (f ⟨a, ha⟩).1 (f ⟨b, hb⟩).1
                  have hse : se ∈ SV ∪ SE := Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨⟨(a, b), hp⟩, Finset.mem_attach _ _, rfl⟩)
                  have hne_ve : sv ≠ se := vertexVec_ne_edgeVec ha
                  have hpair : ({sv, se} : Finset (List ℕ)) ⊆ SV ∪ SE := by
                    intro s hs; rcases Finset.mem_insert.mp hs with rfl | hs'
                    · exact hsv
                    · exact (Finset.mem_singleton.mp hs') ▸ hse
                  refine le_trans ?_ (Finset.sum_le_sum_of_subset hpair)
                  rw [Finset.sum_pair hne_ve]
                  dsimp [sv, se]
                  rw [vertexVec_coord3 hk, edgeVec_coord3 hk, hq]
                  simp only [↓reduceIte]; have := (f ⟨a, ha⟩).2; omega
                · have hp : (b, a) ∈ (upperPairs m).toFinset :=
                    List.mem_toFinset.mpr (mem_upperPairs.mpr ⟨hb, ha, hgt⟩)
                  let se := edgeVec m n b a (f ⟨b, hb⟩).1 (f ⟨a, ha⟩).1
                  have hse : se ∈ SV ∪ SE := Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨⟨(b, a), hp⟩, Finset.mem_attach _ _, rfl⟩)
                  have hne_ve : sv ≠ se := vertexVec_ne_edgeVec ha
                  have hpair : ({sv, se} : Finset (List ℕ)) ⊆ SV ∪ SE := by
                    intro s hs; rcases Finset.mem_insert.mp hs with rfl | hs'
                    · exact hsv
                    · exact (Finset.mem_singleton.mp hs') ▸ hse
                  have hne_ab : (a, b) ≠ (b, a) := fun h ↦ hab (Prod.mk.inj h).1
                  refine le_trans ?_ (Finset.sum_le_sum_of_subset hpair)
                  rw [Finset.sum_pair hne_ve]
                  dsimp [sv, se]
                  rw [vertexVec_coord3 hk, edgeVec_coord3 hk, hq]
                  simp only [hne_ab, ↓reduceIte]
                  have := (f ⟨a, ha⟩).2; omega
              · set k := idx - (m + (upperPairs m).length + (neqPairs m).length)
                have hk : k < (neqPairs m).length := by omega
                have hidx_eq : idx = m + (upperPairs m).length + (neqPairs m).length + k := by
                  omega
                rw [hidx_eq, ht.2.2.2 k hk]
                rcases hq : (neqPairs m)[k] with ⟨a, b⟩
                obtain ⟨ha, hb, hab⟩ := mem_neqPairs.mp (hq ▸ List.getElem_mem hk)
                let sv := vertexVec m n a (f ⟨a, ha⟩).1
                have hsv : sv ∈ SV ∪ SE := Finset.mem_union_left _
                  (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩)
                rcases lt_or_gt_of_ne hab with hlt | hgt
                · have hp : (a, b) ∈ (upperPairs m).toFinset :=
                    List.mem_toFinset.mpr (mem_upperPairs.mpr ⟨ha, hb, hlt⟩)
                  let se := edgeVec m n a b (f ⟨a, ha⟩).1 (f ⟨b, hb⟩).1
                  have hse : se ∈ SV ∪ SE := Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨⟨(a, b), hp⟩, Finset.mem_attach _ _, rfl⟩)
                  have hne_ve : sv ≠ se := vertexVec_ne_edgeVec ha
                  have hpair : ({sv, se} : Finset (List ℕ)) ⊆ SV ∪ SE := by
                    intro s hs; rcases Finset.mem_insert.mp hs with rfl | hs'
                    · exact hsv
                    · exact (Finset.mem_singleton.mp hs') ▸ hse
                  refine le_trans ?_ (Finset.sum_le_sum_of_subset hpair)
                  rw [Finset.sum_pair hne_ve]
                  dsimp [sv, se]
                  rw [vertexVec_coord4 hk, edgeVec_coord4 hk, hq]
                  simp only [↓reduceIte]; have := (f ⟨a, ha⟩).2; omega
                · have hp : (b, a) ∈ (upperPairs m).toFinset :=
                    List.mem_toFinset.mpr (mem_upperPairs.mpr ⟨hb, ha, hgt⟩)
                  let se := edgeVec m n b a (f ⟨b, hb⟩).1 (f ⟨a, ha⟩).1
                  have hse : se ∈ SV ∪ SE := Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨⟨(b, a), hp⟩, Finset.mem_attach _ _, rfl⟩)
                  have hne_ve : sv ≠ se := vertexVec_ne_edgeVec ha
                  have hpair : ({sv, se} : Finset (List ℕ)) ⊆ SV ∪ SE := by
                    intro s hs; rcases Finset.mem_insert.mp hs with rfl | hs'
                    · exact hsv
                    · exact (Finset.mem_singleton.mp hs') ▸ hse
                  have hne_ab : (a, b) ≠ (b, a) := fun h ↦ hab (Prod.mk.inj h).1
                  refine le_trans ?_ (Finset.sum_le_sum_of_subset hpair)
                  rw [Finset.sum_pair hne_ve]
                  dsimp [sv, se]
                  rw [vertexVec_coord4 hk, edgeVec_coord4 hk, hq]
                  simp only [hne_ab, ↓reduceIte]
                  have := (f ⟨a, ha⟩).2; omega
    · have hred : cliqueToMRSS ⟨G, m⟩ = mrssNoInstance := by
        simp [cliqueToMRSS, hm0, hm1, hmn, n]
      rw [hred]
      refine ⟨fun h ↦ (mrssNoInstance_not_mem h).elim, fun h ↦ ?_⟩
      obtain ⟨S, hsub, _, hcard⟩ := mem_Clique_iff_mk.mp h
      have hle : S.card ≤ G.vertices.toFinset.card :=
        Finset.card_le_card fun v hv ↦ List.mem_toFinset.mpr (hsub v hv)
      rw [← G.length_distinctVertices] at hle
      omega

/-! ### 3. Polynomial-time certificate and `W[1]`-hardness -/

private lemma computableInPolyTime_upperPairs :
    ComputableInPolyTime upperPairs encUnary (encList (encPair encUnary encUnary)) := by
  unfold upperPairs; fun_prop

private lemma computableInPolyTime_neqPairs :
    ComputableInPolyTime neqPairs encUnary (encList (encPair encUnary encUnary)) := by
  unfold neqPairs; fun_prop

private lemma computableInPolyTime_vertexVec :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ vertexVec q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnaryVec := by
  have hm : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.1)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary := by fun_prop
  have huP := computableInPolyTime_upperPairs.comp hm
  have hnP := computableInPolyTime_neqPairs.comp hm
  have hp1 : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ (List.range q.1.1.1).map fun i' ↦ if i' == q.1.2 then 1 else 0)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnaryVec := by fun_prop
  have hp2 : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ (upperPairs q.1.1.1).map fun _ ↦ 0)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnaryVec :=
    mapWithInput huP (const 0)
  have hp3 : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦
        (neqPairs q.1.1.1).map fun p ↦ if p.1 == q.1.2 then q.2 + 1 else 0)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnaryVec :=
    mapWithInput hnP (by fun_prop)
  have hp4 : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦
        (neqPairs q.1.1.1).map fun p ↦ if p.1 == q.1.2 then q.1.1.2 - q.2 else 0)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnaryVec :=
    mapWithInput hnP (by fun_prop)
  exact listAppend' (listAppend' (listAppend' hp1 hp2) hp3) hp4

private lemma computableInPolyTime_edgeVec :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) ↦
        edgeVec q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1 q.2.2)
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
        (encPair encUnary encUnary)) encUnaryVec := by
  let encQ := encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
    (encPair encUnary encUnary)
  have hm : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) ↦ q.1.1.1)
      encQ encUnary := by fun_prop
  have huP := computableInPolyTime_upperPairs.comp hm
  have hnP := computableInPolyTime_neqPairs.comp hm
  have hp1 : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) ↦ (List.range q.1.1.1).map fun _ ↦ 0)
      encQ encUnaryVec := by fun_prop
  have hp2 : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) ↦
        (upperPairs q.1.1.1).map fun p ↦ if p.1 == q.1.2.1 && p.2 == q.1.2.2 then 1 else 0)
      encQ encUnaryVec := mapWithInput huP (by fun_prop)
  have hp3 : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) ↦
        (neqPairs q.1.1.1).map fun p ↦
          if p.1 == q.1.2.1 && p.2 == q.1.2.2 then q.1.1.2 - q.2.1
          else if p.1 == q.1.2.2 && p.2 == q.1.2.1 then q.1.1.2 - q.2.2 else 0)
      encQ encUnaryVec := mapWithInput hnP (by fun_prop)
  have hp4 : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) ↦
        (neqPairs q.1.1.1).map fun p ↦
          if p.1 == q.1.2.1 && p.2 == q.1.2.2 then q.2.1 + 1
          else if p.1 == q.1.2.2 && p.2 == q.1.2.1 then q.2.2 + 1 else 0)
      encQ encUnaryVec := mapWithInput hnP (by fun_prop)
  exact listAppend' (listAppend' (listAppend' hp1 hp2) hp3) hp4

private lemma computableInPolyTime_adjIndexPairs :
    ComputableInPolyTime adjIndexPairs encGraph (encList (encPair encUnary encUnary)) := by
  unfold adjIndexPairs
  have hV := Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp hV
  refine flatMapWithInput (range.comp hn) ?_
  refine mapWithInput (filterWithInput (range.comp (hn.comp (fst _ _))) ?_) (by fun_prop)
  exact Graph.computableInPolyTime_adjBool_comp
    ((fst _ _).comp (fst _ _))
    (by fun_prop)
    (by fun_prop)

private lemma computableInPolyTime_cliqueTarget :
    ComputableInPolyTime (fun p : Graph × ℕ ↦ cliqueTarget p.2 p.1.distinctVertices.length)
      (encPair encGraph encUnary) encUnaryVec := by
  let encP := encPair encGraph encUnary
  let encPP := encPair encP (encPair encUnary encUnary)
  have hm : ComputableInPolyTime (fun p : Graph × ℕ ↦ p.2) encP encUnary := snd _ _
  have hn : ComputableInPolyTime (fun p : Graph × ℕ ↦ p.1.distinctVertices.length)
      encP encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp (fst _ _))
  have t1 : ComputableInPolyTime (fun p : Graph × ℕ ↦ (List.range p.2).map fun _ ↦ 1)
      encP encUnaryVec :=
    mapWithInput (range.comp hm) (const (encIn := encPair encP encUnary) (encOut := encUnary) 1)
  have t2 : ComputableInPolyTime (fun p : Graph × ℕ ↦ (upperPairs p.2).map fun _ ↦ 1)
      encP encUnaryVec :=
    mapWithInput (computableInPolyTime_upperPairs.comp hm)
      (const (encIn := encPP) (encOut := encUnary) 1)
  have t3 : ComputableInPolyTime
      (fun p : Graph × ℕ ↦ (neqPairs p.2).map fun _ ↦ p.1.distinctVertices.length + 1)
      encP encUnaryVec :=
    mapWithInput (computableInPolyTime_neqPairs.comp hm)
      (unary_add' (hn.comp (fst encP _)) (const 1))
  exact listAppend' (listAppend' (listAppend' t1 t2) t3) t3

private lemma computableInPolyTime_cliqueVectors :
    ComputableInPolyTime (fun p : Graph × ℕ ↦ cliqueVectors p.1 p.2)
      (encPair encGraph encUnary) encUnaryVecList := by
  let encP := encPair encGraph encUnary
  let encPU := encPair encP encUnary
  let encPUU := encPair encPU encUnary
  let encU2 := encPair encUnary encUnary
  let encPQ := encPair encP encU2
  let encPQE := encPair encPQ encU2
  have hG : ComputableInPolyTime (fun p : Graph × ℕ ↦ p.1) encP encGraph := fst encGraph encUnary
  have hm : ComputableInPolyTime (fun p : Graph × ℕ ↦ p.2) encP encUnary := snd encGraph encUnary
  have hn : ComputableInPolyTime (fun p : Graph × ℕ ↦ p.1.distinctVertices.length)
      encP encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hargV : ComputableInPolyTime
      (fun r : ((Graph × ℕ) × ℕ) × ℕ ↦ (((r.1.1.2, r.1.1.1.distinctVertices.length), r.1.2), r.2))
      encPUU (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) :=
    let p0 : ComputableInPolyTime (fun r : ((Graph × ℕ) × ℕ) × ℕ ↦ r.1.1) encPUU encP :=
      (fst encP encUnary).comp (fst encPU encUnary)
    (((hm.comp p0).prod (hn.comp p0)).prod
      ((snd encP encUnary).comp (fst encPU encUnary))).prod (snd encPU encUnary)
  have hvInner : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ ↦
        (List.range q.1.1.distinctVertices.length).map fun u ↦
          vertexVec q.1.2 q.1.1.distinctVertices.length q.2 u)
      encPU encUnaryVecList :=
    mapWithInput (range.comp (hn.comp (fst encP encUnary)))
      (computableInPolyTime_vertexVec.comp hargV)
  have hvPart : ComputableInPolyTime
      (fun p : Graph × ℕ ↦ (List.range p.2).flatMap fun i ↦
        (List.range p.1.distinctVertices.length).map fun u ↦
          vertexVec p.2 p.1.distinctVertices.length i u)
      encP encUnaryVecList :=
    flatMapWithInput (range.comp hm) hvInner
  have hargE : ComputableInPolyTime
      (fun r : ((Graph × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) ↦
        (((r.1.1.2, r.1.1.1.distinctVertices.length), r.1.2), r.2))
      encPQE (encPair (encPair encU2 encU2) encU2) :=
    let p0 : ComputableInPolyTime (fun r : ((Graph × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) ↦ r.1.1)
        encPQE encP := (fst encP encU2).comp (fst encPQ encU2)
    let q0 : ComputableInPolyTime (fun r : ((Graph × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) ↦ r.1.2)
        encPQE encU2 := (snd encP encU2).comp (fst encPQ encU2)
    let e0 : ComputableInPolyTime (fun r : ((Graph × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) ↦ r.2)
        encPQE encU2 := snd encPQ encU2
    (((hm.comp p0).prod (hn.comp p0)).prod q0).prod e0
  have heInner : ComputableInPolyTime
      (fun q : (Graph × ℕ) × (ℕ × ℕ) ↦
        (adjIndexPairs q.1.1).map fun e ↦
          edgeVec q.1.2 q.1.1.distinctVertices.length q.2.1 q.2.2 e.1 e.2)
      encPQ encUnaryVecList :=
    mapWithInput (computableInPolyTime_adjIndexPairs.comp (hG.comp (fst encP encU2)))
      (computableInPolyTime_edgeVec.comp hargE)
  have hePart : ComputableInPolyTime
      (fun p : Graph × ℕ ↦ (upperPairs p.2).flatMap fun q ↦
        (adjIndexPairs p.1).map fun e ↦
          edgeVec p.2 p.1.distinctVertices.length q.1 q.2 e.1 e.2)
      encP encUnaryVecList :=
    flatMapWithInput (computableInPolyTime_upperPairs.comp hm) heInner
  exact listAppend' hvPart hePart

private def cliqueMainPair (p : Graph × ℕ) : MRSSInstance :=
  ⟨mrssDim p.2, mrssBudget p.2, cliqueVectors p.1 p.2,
    cliqueTarget p.2 p.1.distinctVertices.length⟩

private lemma computableInPolyTime_cliqueMain :
    ComputableInPolyTime cliqueMainPair (encPair encGraph encUnary) encUnaryMRSS := by
  let encP := encPair encGraph encUnary
  have hm : ComputableInPolyTime (fun p : Graph × ℕ ↦ p.2) encP encUnary := snd _ _
  have huLen : ComputableInPolyTime (fun p : Graph × ℕ ↦ (upperPairs p.2).length) encP encUnary :=
    (length_list _).comp (computableInPolyTime_upperPairs.comp hm)
  have hnLen : ComputableInPolyTime (fun p : Graph × ℕ ↦ (neqPairs p.2).length) encP encUnary :=
    (length_list _).comp (computableInPolyTime_neqPairs.comp hm)
  have hdim : ComputableInPolyTime (fun p : Graph × ℕ ↦ mrssDim p.2) encP encUnary :=
    unary_add' (unary_add' (unary_add' hm huLen) hnLen) hnLen
  have hbud : ComputableInPolyTime (fun p : Graph × ℕ ↦ mrssBudget p.2) encP encUnary :=
    unary_add' hm huLen
  exact encUnaryMRSS_mk_polyTime hdim hbud
    computableInPolyTime_cliqueVectors computableInPolyTime_cliqueTarget

private def clampedCliqueM (x : CliqueInstance) : ℕ :=
  if decide (x.m ≤ x.graph.distinctVertices.length) then x.m else 0

private lemma computableInPolyTime_clampedCliqueM :
    ComputableInPolyTime clampedCliqueM encCliqueInstance encUnary := by
  have hG : ComputableInPolyTime CliqueInstance.graph encCliqueInstance encGraph :=
    encCliqueInstance_graph_polyTime id'
  have hm : ComputableInPolyTime CliqueInstance.m encCliqueInstance encNat :=
    encCliqueInstance_m_polyTime id'
  have hn : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph.distinctVertices.length)
      encCliqueInstance encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hr : ComputableInPolyTime
      (fun x : CliqueInstance ↦ List.range (x.graph.distinctVertices.length + 1))
      encCliqueInstance (encList encUnary) :=
    range.comp (unary_add' hn (const 1))
  let encCU := encPair encCliqueInstance encUnary
  have hpred : ComputableInPolyTime (fun p : CliqueInstance × ℕ ↦ decide (p.2 = p.1.m))
      encCU encBool :=
    decide_eq'
      (show ComputableInPolyTime (fun p : CliqueInstance × ℕ ↦ p.2) encCU encNat from
        unary_to_binary.comp (snd _ _))
      (show ComputableInPolyTime (fun p : CliqueInstance × ℕ ↦ p.1.m) encCU encNat from
        hm.comp (fst _ _))
  have hflt : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        ((List.range (x.graph.distinctVertices.length + 1)).filter fun k ↦
          decide (k = x.m)).headD 0)
      encCliqueInstance encUnary :=
    (headD 0).comp (filterWithInput hr hpred)
  have heq : clampedCliqueM = fun x : CliqueInstance ↦
      ((List.range (x.graph.distinctVertices.length + 1)).filter fun k ↦
        decide (k = x.m)).headD 0 := by
    funext x
    dsimp only [clampedCliqueM]
    by_cases h : x.m ≤ x.graph.distinctVertices.length
    · have hf : ((List.range (x.graph.distinctVertices.length + 1)).filter fun k ↦
          decide (k = x.m)) = [x.m] := by
        have hsub : ∀ a ∈ (List.range (x.graph.distinctVertices.length + 1)).filter
            (fun k ↦ decide (k = x.m)), a = x.m := fun a ha ↦ by
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at ha; exact ha.2
        have hnd : ((List.range (x.graph.distinctVertices.length + 1)).filter
            (fun k ↦ decide (k = x.m))).Nodup := List.nodup_range.filter _
        have hmem : x.m ∈ (List.range (x.graph.distinctVertices.length + 1)).filter
            (fun k ↦ decide (k = x.m)) := by simp; omega
        cases hl : (List.range (x.graph.distinctVertices.length + 1)).filter
            (fun k ↦ decide (k = x.m)) with
        | nil => simp [hl] at hmem
        | cons a tl =>
            have ha : a = x.m := hsub a (by simp [hl])
            cases tl with
            | nil => rw [ha]
            | cons b _ =>
                have hb : b = x.m := hsub b (by simp [hl])
                rw [hl, ha, hb] at hnd; simp at hnd
      simp [h, hf]
    · have hf : ((List.range (x.graph.distinctVertices.length + 1)).filter fun k ↦
          decide (k = x.m)) = [] := by
        rw [List.filter_eq_nil_iff]; intro a ha
        simp only [List.mem_range] at ha; simp only [decide_eq_true_eq]; omega
      simp [h, hf]
  exact heq ▸ hflt

private def cliqueMainOf (x : CliqueInstance) : MRSSInstance :=
  cliqueMainPair (x.graph, clampedCliqueM x)

private lemma computableInPolyTime_cliqueMainOf :
    ComputableInPolyTime cliqueMainOf encCliqueInstance encUnaryMRSS := by
  have hG : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph) encCliqueInstance encGraph :=
    encCliqueInstance_graph_polyTime id'
  exact computableInPolyTime_cliqueMain.comp (hG.prod computableInPolyTime_clampedCliqueM)

/-- `cliqueToMRSS` is computable in polynomial time into the unary encoding `encUnaryMRSS`. -/
@[fun_prop]
theorem computableInPolyTime_cliqueToMRSS :
    ComputableInPolyTime cliqueToMRSS encCliqueInstance encUnaryMRSS := by
  have hG : ComputableInPolyTime CliqueInstance.graph encCliqueInstance encGraph :=
    encCliqueInstance_graph_polyTime id'
  have hm : ComputableInPolyTime CliqueInstance.m encCliqueInstance encNat :=
    encCliqueInstance_m_polyTime id'
  have hn : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph.distinctVertices.length)
      encCliqueInstance encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hnB : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph.distinctVertices.length)
      encCliqueInstance encNat := unary_to_binary.comp hn
  have hle : ComputableInPolyTime
      (fun x : CliqueInstance ↦ decide (x.m ≤ x.graph.distinctVertices.length))
      encCliqueInstance encBool := by fun_prop
  have hc0 : ComputableInPolyTime (fun x : CliqueInstance ↦ decide (x.m = 0))
      encCliqueInstance encBool := decide_eq' hm (const 0)
  have hc1 : ComputableInPolyTime (fun x : CliqueInstance ↦ decide (x.m = 1))
      encCliqueInstance encBool := decide_eq' hm (const 1)
  have hcn : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph.distinctVertices.length == 0)
      encCliqueInstance encBool := unary_beq hn (const 0)
  have hbr2 : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        if decide (x.m ≤ x.graph.distinctVertices.length) then cliqueMainOf x
        else mrssNoInstance)
      encCliqueInstance encUnaryMRSS :=
    ite' hle computableInPolyTime_cliqueMainOf (const mrssNoInstance)
  have hbr1 : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        if x.graph.distinctVertices.length == 0 then mrssNoInstance else mrssYesInstance)
      encCliqueInstance encUnaryMRSS :=
    ite' hcn (const mrssNoInstance) (const mrssYesInstance)
  have hall : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        if decide (x.m = 0) then mrssYesInstance
        else if decide (x.m = 1) then
          if x.graph.distinctVertices.length == 0 then mrssNoInstance else mrssYesInstance
        else if decide (x.m ≤ x.graph.distinctVertices.length) then cliqueMainOf x
        else mrssNoInstance)
      encCliqueInstance encUnaryMRSS :=
    ite' hc0 (const mrssYesInstance) (ite' hc1 hbr1 hbr2)
  have heq : (fun x : CliqueInstance ↦
      if decide (x.m = 0) then mrssYesInstance
      else if decide (x.m = 1) then
        if x.graph.distinctVertices.length == 0 then mrssNoInstance else mrssYesInstance
      else if decide (x.m ≤ x.graph.distinctVertices.length) then cliqueMainOf x
      else mrssNoInstance) = cliqueToMRSS := by
    funext x
    unfold cliqueToMRSS
    by_cases h0 : x.m = 0
    · simp [h0]
    · by_cases h1 : x.m = 1
      · simp [h1]
      · have hb0 : (x.m == 0) = false := beq_eq_false_iff_ne.mpr h0
        have hb1 : (x.m == 1) = false := beq_eq_false_iff_ne.mpr h1
        have hd0 : decide (x.m = 0) = false := decide_eq_false h0
        have hd1 : decide (x.m = 1) = false := decide_eq_false h1
        by_cases hmn : x.m ≤ x.graph.distinctVertices.length
        · have hdm : decide (x.m ≤ x.graph.distinctVertices.length) = true := decide_eq_true hmn
          simp only [hd0, hd1, hb0, hb1, hdm, Bool.false_eq_true, ↓reduceIte,
            cliqueMainOf, cliqueMainPair, clampedCliqueM]
        · have hdm : decide (x.m ≤ x.graph.distinctVertices.length) = false := decide_eq_false hmn
          simp only [hd0, hd1, hb0, hb1, hdm, Bool.false_eq_true, ↓reduceIte]
  exact heq ▸ hall

/-- Converting an `MRSSInstance` from `encUnaryMRSS` to `encMRSS` is computable in polynomial
time. -/
@[fun_prop]
theorem computableInPolyTime_unaryToBinary_mrss :
    ComputableInPolyTime id encUnaryMRSS encMRSS := by
  have hvec : ComputableInPolyTime (fun l : List ℕ ↦ l) encUnaryVec encBinaryVec := by
    have hm : ComputableInPolyTime (fun l : List ℕ ↦ l.map fun x ↦ x) encUnaryVec encBinaryVec :=
      mapWithInput id' (show ComputableInPolyTime (fun p : List ℕ × ℕ ↦ p.2)
        (encPair encUnaryVec encUnary) encNat from unary_to_binary.comp (snd _ _))
    simpa using hm
  have hvecs : ComputableInPolyTime (fun L : List (List ℕ) ↦ L)
      encUnaryVecList encBinaryVecList := by
    have hm : ComputableInPolyTime (fun L : List (List ℕ) ↦ L.map fun l ↦ l)
        encUnaryVecList encBinaryVecList :=
      mapWithInput id' (show ComputableInPolyTime (fun p : List (List ℕ) × List ℕ ↦ p.2)
        (encPair encUnaryVecList encUnaryVec) encBinaryVec from hvec.comp (snd _ _))
    simpa using hm
  have hmk : ComputableInPolyTime
      (fun I : MRSSInstance ↦ (⟨I.dim, I.budget, I.vectors, I.target⟩ : MRSSInstance))
      encUnaryMRSS encMRSS :=
    encMRSS_mk_polyTime
      (unary_to_binary.comp (encUnaryMRSS_dim_polyTime id'))
      (unary_to_binary.comp (encUnaryMRSS_budget_polyTime id'))
      (hvecs.comp (encUnaryMRSS_vectors_polyTime id'))
      (hvec.comp (encUnaryMRSS_target_polyTime id'))
  exact hmk

/-- `Clique` parameterized by clique size `m` is FPT-reducible to unary-encoded `MRSS`
parameterized by `dim + budget`. -/
theorem fptReducible_clique_unaryMRSS :
    FPTReducible encCliqueInstance encUnaryMRSS CliqueInstance.m MRSSInstance.param Clique MRSS :=
  FPTReducible.of_computableInPolyTime computableInPolyTime_cliqueToMRSS
    (h := fun m ↦ 6 * m * m + 2) cliqueToMRSS_param_le fun x ↦ (cliqueToMRSS_mem_iff x).symm

/-- **Ganian–Klute–Ordyniak Theorem (2020)**: Multidimensional Relaxed Subset Sum (`MRSS`) is
`W[1]`-hard when parameterized by the combined parameter `k + k'` (`dim + budget`), even when all
integers in the input are given in unary (`encUnaryMRSS`). -/
theorem unaryMRSS_wHard : WHard 1 encUnaryMRSS MRSSInstance.param MRSS :=
  Clique_wHard.trans fptReducible_clique_unaryMRSS

/-- Multidimensional Relaxed Subset Sum (`MRSS`) under binary integer encoding (`encMRSS`) is also
`W[1]`-hard when parameterized by the combined parameter `k + k'` (`dim + budget`). -/
theorem mrss_wHard : WHard 1 encMRSS MRSSInstance.param MRSS :=
  unaryMRSS_wHard.trans <|
    FPTReducible.of_computableInPolyTime computableInPolyTime_unaryToBinary_mrss
      (h := id) (fun _ ↦ le_rfl) (fun _ ↦ Iff.rfl)

end PaperLib.Computability
