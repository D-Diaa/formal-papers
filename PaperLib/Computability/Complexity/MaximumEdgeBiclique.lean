module

public import PaperLib.Computability.Complexity.BinaryNat
public import PaperLib.Computability.Complexity.IndependentSet

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximum Edge Biclique: Binary-Target Encoding and $\mathrm{NP}$-Completeness

Formalizes the Maximum Edge Biclique decision problem
(`Computability.MaximumEdgeBicliqueInstance`, `Computability.HasEdgeBiclique`,
`Computability.maximumEdgeBicliqueLanguage`) with unary vertex counts, row-major biadjacency
matrix, and binary-encoded edge-count threshold `target`
(`Computability.encodeMaximumEdgeBiclique`), proves unconditional $\mathrm{NP}$ membership
(`Computability.maximumEdgeBicliqueLanguage_inNP`) using bounded `ArrayMachine` combinators and
binary arithmetic from `PaperLib.Computability.Complexity.BinaryNat`, constructs Peeters'
reduction (`Computability.independentSetToMaximumEdgeBiclique`; R. Peeters, "The maximum edge
biclique problem is NP-complete", *Discrete Appl. Math.* 131(3), 2003, 651–654) from
`Computability.independentSetLanguage`, and proves unconditional $\mathrm{NP}$-hardness
(`Computability.maximumEdgeBicliqueLanguage_isNPHard`), unconditional $\mathrm{NP}$-completeness
(`Computability.maximumEdgeBicliqueLanguage_isNPComplete`), and the $\mathrm{P} = \mathrm{NP}$
collapse criterion (`Computability.inP_maximumEdgeBicliqueLanguage_iff_eq`) under standard Lean
axioms.

## Main declarations

- **Carrier, language, encoding, & witnesses**: `Computability.MaximumEdgeBicliqueInstance`,
  `Computability.MaximumEdgeBicliqueInstance.adjBit`, `Computability.HasEdgeBiclique`,
  `Computability.maximumEdgeBicliqueLanguage`, `Computability.encodeMaximumEdgeBiclique`,
  `Computability.length_encodeMaximumEdgeBiclique`,
  `Computability.encodeMaximumEdgeBiclique_injective`, `Computability.yesWitnessMEB`,
  `Computability.noWitnessMEB`,
  `Computability.exists_mem_and_not_mem_maximumEdgeBicliqueLanguage`.
- **Polynomial-time extractors & $\mathrm{NP}$ membership**:
  `Computability.computableInPolyTime_numLeft`, `Computability.computableInPolyTime_numRight`,
  `Computability.computableInPolyTime_adjBit`, `Computability.computableInPolyTime_target`,
  `Computability.maximumEdgeBicliqueLanguage_inNP`.
- **Peeters reduction & $\mathrm{NP}$-completeness**:
  `Computability.independentSetToMaximumEdgeBiclique`,
  `Computability.independentSetToMaximumEdgeBiclique_mem_iff`,
  `Computability.computableInPolyTime_independentSetToMaximumEdgeBiclique`,
  `Computability.polyTimeManyOneReducible_independentSet_maximumEdgeBiclique`,
  `Computability.maximumEdgeBicliqueLanguage_isNPHard`,
  `Computability.maximumEdgeBicliqueLanguage_isNPComplete`,
  `Computability.inP_maximumEdgeBicliqueLanguage_iff_eq`,
  `Computability.independentSetToMaximumEdgeBiclique_yesWitness_mem`,
  `Computability.independentSetToMaximumEdgeBiclique_noWitness_not_mem`.
-/

public section

namespace Computability

/-! ### Section 1: Carrier, Language, Encoding, and Non-Vacuity Witnesses -/

/-- Canonical carrier for the Maximum Edge Biclique decision problem: a bipartite graph with
`numLeft` left vertices (`Fin numLeft`), `numRight` right vertices (`Fin numRight`), Boolean
biadjacency predicate `adj`, and binary-encoded edge threshold `target : ℕ`. -/
structure MaximumEdgeBicliqueInstance where
  /-- Number of vertices on the left side of the bipartition. -/
  numLeft : ℕ
  /-- Number of vertices on the right side of the bipartition. -/
  numRight : ℕ
  /-- Bipartite adjacency predicate from `Fin numLeft` to `Fin numRight`. -/
  adj : Fin numLeft → Fin numRight → Bool
  /-- Positive edge-count threshold `k` encoded in binary. -/
  target : ℕ

/-- Extensionality for `Computability.MaximumEdgeBicliqueInstance`. -/
@[ext] theorem MaximumEdgeBicliqueInstance.ext {G₁ G₂ : MaximumEdgeBicliqueInstance}
    (hl : G₁.numLeft = G₂.numLeft) (hr : G₁.numRight = G₂.numRight)
    (ha : HEq G₁.adj G₂.adj) (ht : G₁.target = G₂.target) : G₁ = G₂ := by
  cases G₁; cases G₂; simp only at hl hr ha ht; subst hl hr ht; cases ha; rfl

namespace MaximumEdgeBicliqueInstance

/-- Totalized Boolean biadjacency lookup on `G : MaximumEdgeBicliqueInstance` for natural-number
indices `u v : ℕ`, returning `G.adj ⟨u, hu⟩ ⟨v, hv⟩` when `u < G.numLeft` and `v < G.numRight`
and `false` otherwise. -/
def adjBit (G : MaximumEdgeBicliqueInstance) (u v : ℕ) : Bool :=
  if h : u < G.numLeft ∧ v < G.numRight then G.adj ⟨u, h.1⟩ ⟨v, h.2⟩ else false

/-- Definitional unfolding of `Computability.MaximumEdgeBicliqueInstance.adjBit`. -/
lemma adjBit_def (G : MaximumEdgeBicliqueInstance) (u v : ℕ) :
    G.adjBit u v = if h : u < G.numLeft ∧ v < G.numRight then G.adj ⟨u, h.1⟩ ⟨v, h.2⟩
      else false := by rfl

/-- Exact characterization of `G.adjBit u v = true`. -/
@[simp, grind =]
lemma adjBit_eq_true_iff (G : MaximumEdgeBicliqueInstance) (u v : ℕ) :
    G.adjBit u v = true ↔
      ∃ (hu : u < G.numLeft) (hv : v < G.numRight), G.adj ⟨u, hu⟩ ⟨v, hv⟩ = true := by
  rw [adjBit_def]
  split_ifs with h
  · exact ⟨fun hadj ↦ ⟨h.1, h.2, hadj⟩, fun ⟨_, _, hadj⟩ ↦ hadj⟩
  · exact ⟨fun hf ↦ False.elim hf, fun ⟨hu, hv, _⟩ ↦ (h ⟨hu, hv⟩).elim⟩

/-- In-bounds evaluation of `G.adjBit u v`. -/
@[simp, grind =]
lemma adjBit_of_lt (G : MaximumEdgeBicliqueInstance) {u v : ℕ}
    (hu : u < G.numLeft) (hv : v < G.numRight) :
    G.adjBit u v = G.adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  simp [adjBit_def, hu, hv]

end MaximumEdgeBicliqueInstance

/-- Predicate asserting that `(A, B)` is a nonempty biclique in `G` with at least `G.target`
edges (`G.target ≤ A.card * B.card`). -/
def HasEdgeBiclique (G : MaximumEdgeBicliqueInstance) (A : Finset (Fin G.numLeft))
    (B : Finset (Fin G.numRight)) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ (∀ u ∈ A, ∀ v ∈ B, G.adj u v = true) ∧ G.target ≤ A.card * B.card

/-- Definitional unfolding of `Computability.HasEdgeBiclique`. -/
lemma hasEdgeBiclique_def (G : MaximumEdgeBicliqueInstance) (A : Finset (Fin G.numLeft))
    (B : Finset (Fin G.numRight)) :
    HasEdgeBiclique G A B = (A.Nonempty ∧ B.Nonempty ∧
      (∀ u ∈ A, ∀ v ∈ B, G.adj u v = true) ∧ G.target ≤ A.card * B.card) := by rfl

/-- Equivalence characterization of `Computability.HasEdgeBiclique`. -/
@[simp, grind =]
lemma hasEdgeBiclique_iff {G : MaximumEdgeBicliqueInstance} {A : Finset (Fin G.numLeft)}
    {B : Finset (Fin G.numRight)} :
    HasEdgeBiclique G A B ↔ A.Nonempty ∧ B.Nonempty ∧
      (∀ u ∈ A, ∀ v ∈ B, G.adj u v = true) ∧ G.target ≤ A.card * B.card := by rfl

/-- Canonical Maximum Edge Biclique decision language: instances `G` with positive threshold
`1 ≤ G.target` admitting a biclique `(A, B)` with at least `G.target` edges. -/
def maximumEdgeBicliqueLanguage : Set MaximumEdgeBicliqueInstance :=
  {G | 1 ≤ G.target ∧ ∃ A B, HasEdgeBiclique G A B}

/-- Definitional unfolding of `Computability.maximumEdgeBicliqueLanguage`. -/
lemma maximumEdgeBicliqueLanguage_def : maximumEdgeBicliqueLanguage =
    {G : MaximumEdgeBicliqueInstance | 1 ≤ G.target ∧ ∃ A B, HasEdgeBiclique G A B} := by rfl

/-- Membership characterization for `Computability.maximumEdgeBicliqueLanguage`. -/
@[simp, grind =]
lemma mem_maximumEdgeBicliqueLanguage_iff {G : MaximumEdgeBicliqueInstance} :
    G ∈ maximumEdgeBicliqueLanguage ↔ 1 ≤ G.target ∧ ∃ A B, HasEdgeBiclique G A B := by rfl

/-- Canonical Boolean bit-string encoding of `G : MaximumEdgeBicliqueInstance`: unary left and
right vertex counts (`encodeUnaryNat`), row-major `numLeft × numRight` biadjacency matrix, and
LSB-first binary edge-count threshold (`encodeBinaryNat G.target`). -/
def encodeMaximumEdgeBiclique (G : MaximumEdgeBicliqueInstance) : List Bool :=
  encodeUnaryNat G.numLeft ++ encodeUnaryNat G.numRight ++
    ((List.finRange G.numLeft).flatMap fun u ↦
      (List.finRange G.numRight).map fun v ↦ G.adj u v) ++
    encodeBinaryNat G.target

/-- Definitional unfolding of `Computability.encodeMaximumEdgeBiclique`. -/
lemma encodeMaximumEdgeBiclique_def (G : MaximumEdgeBicliqueInstance) :
    encodeMaximumEdgeBiclique G =
      encodeUnaryNat G.numLeft ++ encodeUnaryNat G.numRight ++
        ((List.finRange G.numLeft).flatMap fun u ↦
          (List.finRange G.numRight).map fun v ↦ G.adj u v) ++
        encodeBinaryNat G.target := by rfl

/-- Exact bit-length of `encodeMaximumEdgeBiclique G`. -/
@[simp, grind =]
lemma length_encodeMaximumEdgeBiclique (G : MaximumEdgeBicliqueInstance) :
    (encodeMaximumEdgeBiclique G).length =
      (G.numLeft + 1) + (G.numRight + 1) + G.numLeft * G.numRight +
        (encodeBinaryNat G.target).length := by
  simp only [encodeMaximumEdgeBiclique_def, List.length_append, List.length_flatMap,
    List.length_map, List.length_finRange, List.map_const', List.sum_replicate, smul_eq_mul,
    length_encodeUnaryNat]

/-- Lower bound on the encoding length in terms of vertex counts and matrix size. -/
theorem le_length_encodeMaximumEdgeBiclique (G : MaximumEdgeBicliqueInstance) :
    G.numLeft + G.numRight + G.numLeft * G.numRight ≤ (encodeMaximumEdgeBiclique G).length := by
  rw [length_encodeMaximumEdgeBiclique]; omega

/-- Binary target bit-length is bounded by `(encodeMaximumEdgeBiclique G).length`. -/
theorem length_encodeBinaryNat_target_le (G : MaximumEdgeBicliqueInstance) :
    (encodeBinaryNat G.target).length ≤ (encodeMaximumEdgeBiclique G).length := by
  rw [length_encodeMaximumEdgeBiclique]; omega

private lemma encodeUnaryNat_append_inj :
    ∀ {a b : ℕ} {r₁ r₂ : List Bool},
      encodeUnaryNat a ++ r₁ = encodeUnaryNat b ++ r₂ → a = b ∧ r₁ = r₂
  | 0, 0, r₁, r₂, h => ⟨rfl, by simpa [encodeUnaryNat_def] using h⟩
  | 0, b + 1, r₁, r₂, h => by
    simp [encodeUnaryNat_def, List.replicate_succ] at h
  | a + 1, 0, r₁, r₂, h => by
    simp [encodeUnaryNat_def, List.replicate_succ] at h
  | a + 1, b + 1, r₁, r₂, h => by
    simp only [encodeUnaryNat_def, List.replicate_succ, List.cons_append] at h
    have ⟨ha, hr⟩ := encodeUnaryNat_append_inj (List.cons.inj h).2
    exact ⟨congrArg Nat.succ ha, hr⟩

private lemma adjBits_getD_entry (G : MaximumEdgeBicliqueInstance)
    (u : Fin G.numLeft) (v : Fin G.numRight) :
    ((List.finRange G.numLeft).flatMap fun a ↦
        (List.finRange G.numRight).map fun b ↦ G.adj a b).getD
      (u.val * G.numRight + v.val) false = G.adj u v := by
  rw [List.getD_eq_getElem?_getD,
    PaperLib.Computability.getElem?_flatMap_const (m := G.numRight) (fun _ ↦ by simp) _
      u.val v.val v.isLt]
  simp [u.isLt, v.isLt]

/-- `encodeMaximumEdgeBiclique` is injective on `MaximumEdgeBicliqueInstance`. -/
theorem encodeMaximumEdgeBiclique_injective : Function.Injective encodeMaximumEdgeBiclique := by
  intro G₁ G₂ h
  simp only [encodeMaximumEdgeBiclique_def, List.append_assoc] at h
  obtain ⟨hl, h₁⟩ := encodeUnaryNat_append_inj h
  obtain ⟨hr, h₂⟩ := encodeUnaryNat_append_inj h₁
  have hlen :
      ((List.finRange G₁.numLeft).flatMap fun u ↦
          (List.finRange G₁.numRight).map fun v ↦ G₁.adj u v).length =
        ((List.finRange G₂.numLeft).flatMap fun u ↦
          (List.finRange G₂.numRight).map fun v ↦ G₂.adj u v).length := by
    simp [List.length_flatMap, List.map_const', List.sum_replicate, hl, hr]
  obtain ⟨hm, ht⟩ := List.append_inj h₂ hlen
  have htgt : G₁.target = G₂.target := encodeBinaryNat_injective ht
  rcases G₁ with ⟨m₁, n₁, a₁, k₁⟩
  rcases G₂ with ⟨m₂, n₂, a₂, k₂⟩
  dsimp only at hl hr htgt hm
  subst hl hr htgt
  refine MaximumEdgeBicliqueInstance.ext rfl rfl (heq_of_eq ?_) rfl
  ext u v
  have h₁' := adjBits_getD_entry ⟨m₁, n₁, a₁, k₁⟩ u v
  have h₂' := adjBits_getD_entry ⟨m₁, n₁, a₂, k₁⟩ u v
  change (List.flatMap (fun a ↦ List.map (fun b ↦ a₁ a b) (List.finRange n₁))
    (List.finRange m₁)).getD (u.1 * n₁ + v.1) false = a₁ u v at h₁'
  change (List.flatMap (fun a ↦ List.map (fun b ↦ a₂ a b) (List.finRange n₁))
    (List.finRange m₁)).getD (u.1 * n₁ + v.1) false = a₂ u v at h₂'
  change a₁ u v = a₂ u v
  rw [← h₁', ← h₂', hm]

/-- Concrete positive Maximum Edge Biclique witness: complete bipartite graph $K_{2,2}$ with
edge threshold `target = 4`. -/
def yesWitnessMEB : MaximumEdgeBicliqueInstance := ⟨2, 2, (fun _ _ ↦ true), 4⟩

/-- Definitional unfolding of `Computability.yesWitnessMEB`. -/
lemma yesWitnessMEB_def : yesWitnessMEB = ⟨2, 2, (fun _ _ ↦ true), 4⟩ := by rfl

/-- Concrete negative Maximum Edge Biclique witness: disjoint union $K_2 \sqcup K_2$ (`adj u v =
decide (u.1 = v.1)`) with edge threshold `target = 3`. -/
def noWitnessMEB : MaximumEdgeBicliqueInstance := ⟨2, 2, (fun u v ↦ decide (u.1 = v.1)), 3⟩

/-- Definitional unfolding of `Computability.noWitnessMEB`. -/
lemma noWitnessMEB_def : noWitnessMEB = ⟨2, 2, (fun u v ↦ decide (u.1 = v.1)), 3⟩ := by rfl

/-- `yesWitnessMEB` belongs to `maximumEdgeBicliqueLanguage`. -/
theorem yesWitnessMEB_mem : yesWitnessMEB ∈ maximumEdgeBicliqueLanguage := by
  rw [mem_maximumEdgeBicliqueLanguage_iff, yesWitnessMEB_def]
  refine ⟨by decide, Finset.univ, Finset.univ, ?_⟩
  simp

/-- `noWitnessMEB` does not belong to `maximumEdgeBicliqueLanguage`. -/
theorem noWitnessMEB_not_mem : noWitnessMEB ∉ maximumEdgeBicliqueLanguage := by
  rw [mem_maximumEdgeBicliqueLanguage_iff, noWitnessMEB_def]
  rintro ⟨_, A, B, ⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩, hadj, hcard⟩
  have h00 : u₀ = v₀ := Fin.ext (by simpa using hadj u₀ hu₀ v₀ hv₀)
  have hA : A ⊆ {u₀} := fun u hu ↦ by
    have huv : u = v₀ := Fin.ext (by simpa using hadj u hu v₀ hv₀)
    simpa [Finset.mem_singleton] using huv.trans h00.symm
  have hB : B ⊆ {v₀} := fun v hv ↦ by
    have huv : u₀ = v := Fin.ext (by simpa using hadj u₀ hu₀ v hv)
    simpa [Finset.mem_singleton] using huv.symm.trans h00
  have hAc : A.card ≤ 1 := (Finset.card_le_card hA).trans (by simp)
  have hBc : B.card ≤ 1 := (Finset.card_le_card hB).trans (by simp)
  have hmul : A.card * B.card ≤ 1 := Nat.mul_le_mul hAc hBc
  dsimp only at hcard
  omega

/-- Non-vacuity: `maximumEdgeBicliqueLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_maximumEdgeBicliqueLanguage :
    ∃ G₁ G₂ : MaximumEdgeBicliqueInstance,
      G₁ ∈ maximumEdgeBicliqueLanguage ∧ G₂ ∉ maximumEdgeBicliqueLanguage :=
  ⟨yesWitnessMEB, noWitnessMEB, yesWitnessMEB_mem, noWitnessMEB_not_mem⟩

/-! ### Section 2: `CslibFrontier` Encoding Bridge, Extractors, and $\mathrm{NP}$ Membership -/

open PaperLib.Computability
open Turing.MultiTapeTM (encBits encBool encUnary encNat encList encPair)

private local instance instHasCslibEncodingBinaryNat :
    HasCslibEncoding encodeBinaryNat encNat :=
  HasCslibEncoding.of_eq fun n ↦ by rw [encodeBinaryNat_def]; rfl

private noncomputable def encFinGraph : SimpleGraph.FinGraph ↪ List Bool :=
  ⟨SimpleGraph.encodeFinGraph, SimpleGraph.encodeFinGraph_injective⟩

private local instance instHasCslibEncodingFinGraph :
    HasCslibEncoding SimpleGraph.encodeFinGraph encFinGraph :=
  HasCslibEncoding.of_eq fun _ ↦ rfl

private local instance instHasCslibEncodingIS :
    HasCslibEncoding encodeIndependentSet (encPair encFinGraph encUnary) :=
  inferInstanceAs (HasCslibEncoding
    (encodeProdList SimpleGraph.encodeFinGraph unaryUnit)
    (encPair encFinGraph encUnary))

private def encMEB : MaximumEdgeBicliqueInstance ↪ List Bool :=
  ⟨encodeMaximumEdgeBiclique, encodeMaximumEdgeBiclique_injective⟩

private local instance instHasCslibEncodingMEB :
    HasCslibEncoding encodeMaximumEdgeBiclique encMEB :=
  HasCslibEncoding.of_eq fun _ ↦ rfl

private lemma idxOf_false_encodeUnaryNat_append (n : ℕ) (rest : List Bool) :
    (encodeUnaryNat n ++ rest).idxOf false = n := by
  induction n with
  | zero => simp [encodeUnaryNat_def]
  | succ n ih =>
    rw [encodeUnaryNat_def, List.replicate_succ, List.cons_append, List.cons_append,
      List.idxOf_cons_ne _ (by decide)]
    exact congrArg Nat.succ (by simpa [encodeUnaryNat_def] using ih)

private theorem bits_idxOf_false_mt :
    Turing.MultiTapeTM.ComputableInPolyTime (fun l : List Bool ↦ l.idxOf false) encBits encUnary :=
  (by polytime : Turing.MultiTapeTM.ComputableInPolyTime (fun l : List Bool ↦ l.idxOf false)
    (encList encBool) encUnary).comp Turing.MultiTapeTM.ComputableInPolyTime.bitsToList

@[local fun_prop]
private theorem meb_bits_mt {α : Type} {enc : α ↪ List Bool}
    {f : α → MaximumEdgeBicliqueInstance}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encMEB) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ encodeMaximumEdgeBiclique (f x))
      enc encBits :=
  Turing.MultiTapeTM.ComputableInPolyTime.encoding_comp hf

@[local fun_prop]
private theorem meb_numLeft_mt {α : Type} {enc : α ↪ List Bool}
    {f : α → MaximumEdgeBicliqueInstance}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encMEB) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ (f x).numLeft) enc encUnary := by
  refine (bits_idxOf_false_mt.comp (meb_bits_mt hf)).of_enc_eq fun x ↦ congrArg encUnary ?_
  dsimp only [Function.comp_apply]
  rw [encodeMaximumEdgeBiclique_def, List.append_assoc, List.append_assoc,
    idxOf_false_encodeUnaryNat_append]

@[local fun_prop]
private theorem meb_numRight_mt {α : Type} {enc : α ↪ List Bool}
    {f : α → MaximumEdgeBicliqueInstance}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encMEB) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ (f x).numRight) enc encUnary := by
  have hdrop : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x ↦ (encodeMaximumEdgeBiclique (f x)).drop ((f x).numLeft + 1)) enc encBits := by
    polytime
  refine (bits_idxOf_false_mt.comp hdrop).of_enc_eq fun x ↦ congrArg encUnary ?_
  dsimp only [Function.comp_apply]
  rw [encodeMaximumEdgeBiclique_def, List.append_assoc, List.append_assoc,
    List.drop_left' (length_encodeUnaryNat _), idxOf_false_encodeUnaryNat_append]

/-- Extracting the left vertex count `G.numLeft` (in unary) from `encodeMaximumEdgeBiclique G`
is computable in polynomial time. -/
theorem computableInPolyTime_numLeft :
    ComputableInPolyTime encodeMaximumEdgeBiclique unaryUnit (fun G ↦ G.numLeft) :=
  computableInPolyTime_of_cslib (by polytime)

/-- Extracting the right vertex count `G.numRight` (in unary) from `encodeMaximumEdgeBiclique G`
is computable in polynomial time. -/
theorem computableInPolyTime_numRight :
    ComputableInPolyTime encodeMaximumEdgeBiclique unaryUnit (fun G ↦ G.numRight) :=
  computableInPolyTime_of_cslib (by polytime)

private lemma encodeMaximumEdgeBiclique_getD_adj (G : MaximumEdgeBicliqueInstance)
    {u v : ℕ} (hu : u < G.numLeft) (hv : v < G.numRight) :
    (encodeMaximumEdgeBiclique G).getD
      ((G.numLeft + 1) + (G.numRight + 1) + (u * G.numRight + v)) false =
      G.adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  let p := encodeUnaryNat G.numLeft ++ encodeUnaryNat G.numRight
  let m := (List.finRange G.numLeft).flatMap fun a ↦
    (List.finRange G.numRight).map fun b ↦ G.adj a b
  have hp : p.length = (G.numLeft + 1) + (G.numRight + 1) := by
    simp [p, length_encodeUnaryNat]
  have hm : m.length = G.numLeft * G.numRight := by
    simp [m, List.length_flatMap, List.map_const', List.sum_replicate]
  have hidx : u * G.numRight + v < m.length := by rw [hm]; nlinarith
  have hlt_pm : (G.numLeft + 1) + (G.numRight + 1) + (u * G.numRight + v) < (p ++ m).length := by
    rw [List.length_append, hp]; omega
  rw [encodeMaximumEdgeBiclique_def, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simpa [p, m] using hlt_pm),
    List.getElem?_append_right (by simp only [List.length_append, length_encodeUnaryNat]; omega),
    show (G.numLeft + 1) + (G.numRight + 1) + (u * G.numRight + v) -
        (encodeUnaryNat G.numLeft ++ encodeUnaryNat G.numRight).length =
      u * G.numRight + v by simp only [List.length_append, length_encodeUnaryNat]; omega,
    ← List.getD_eq_getElem?_getD]
  exact adjBits_getD_entry G ⟨u, hu⟩ ⟨v, hv⟩

@[local fun_prop]
private theorem meb_adjBit_mt {α : Type} {enc : α ↪ List Bool}
    {f : α → MaximumEdgeBicliqueInstance} {fu fv : α → ℕ}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encMEB)
    (hfu : Turing.MultiTapeTM.ComputableInPolyTime fu enc encUnary)
    (hfv : Turing.MultiTapeTM.ComputableInPolyTime fv enc encUnary) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ (f x).adjBit (fu x) (fv x)) enc encBool := by
  have h : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x ↦ decide (fu x < (f x).numLeft) && decide (fv x < (f x).numRight) &&
        (encodeMaximumEdgeBiclique (f x)).getD
          (((f x).numLeft + 1) + ((f x).numRight + 1) + (fu x * (f x).numRight + fv x)) false)
      enc encBool := by polytime
  refine h.of_enc_eq fun x ↦ congrArg encBool <| Bool.eq_iff_iff.mpr ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, MaximumEdgeBicliqueInstance.adjBit_eq_true_iff]
  constructor
  · rintro ⟨hu', hv', hadj⟩; refine ⟨⟨hu', hv'⟩, ?_⟩
    rwa [encodeMaximumEdgeBiclique_getD_adj (f x) hu' hv']
  · rintro ⟨⟨hu', hv'⟩, hbit⟩; refine ⟨hu', hv', ?_⟩
    rwa [encodeMaximumEdgeBiclique_getD_adj (f x) hu' hv'] at hbit

/-- Totalized biadjacency lookup `(G, (u, v)) ↦ G.adjBit u v` is computable in polynomial time
under `encodeProdList encodeMaximumEdgeBiclique (encodeProdList unaryUnit unaryUnit)`. -/
theorem computableInPolyTime_adjBit :
    ComputableInPolyTime
      (encodeProdList encodeMaximumEdgeBiclique (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q ↦ q.1.adjBit q.2.1 q.2.2) :=
  computableInPolyTime_of_cslib (by polytime)

@[local fun_prop]
private theorem meb_target_mt {α : Type} {enc : α ↪ List Bool}
    {f : α → MaximumEdgeBicliqueInstance}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encMEB) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ (f x).target) enc encNat := by
  have hdrop : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x ↦ (encodeMaximumEdgeBiclique (f x)).drop
        (((f x).numLeft + 1) + ((f x).numRight + 1) + (f x).numLeft * (f x).numRight))
      enc encBits := by polytime
  refine (Turing.MultiTapeTM.ComputableInPolyTime.bitsToNat.comp hdrop).of_enc_eq fun x ↦ ?_
  dsimp only [Function.comp_apply]
  have hpref : (encodeUnaryNat (f x).numLeft ++ encodeUnaryNat (f x).numRight ++
      ((List.finRange (f x).numLeft).flatMap fun u ↦
        (List.finRange (f x).numRight).map fun v ↦ (f x).adj u v)).length =
      ((f x).numLeft + 1) + ((f x).numRight + 1) + (f x).numLeft * (f x).numRight := by
    simp only [List.length_append, length_encodeUnaryNat, List.length_flatMap, List.length_map,
      List.length_finRange, List.map_const', List.sum_replicate, smul_eq_mul]
  rw [encodeMaximumEdgeBiclique_def, List.drop_left' hpref, encodeBinaryNat_def]
  exact congrArg encNat (Turing.MultiTapeTM.Decoder.nat.decode_enc (f x).target).symm

/-- Extracting the binary-encoded edge threshold `G.target` from `encodeMaximumEdgeBiclique G`
is computable in polynomial time (`encodeMaximumEdgeBiclique → encodeBinaryNat`). -/
theorem computableInPolyTime_target :
    ComputableInPolyTime encodeMaximumEdgeBiclique encodeBinaryNat (fun G ↦ G.target) :=
  computableInPolyTime_of_cslib (by polytime)

private lemma count_range_eq_card_filter {n : ℕ} (f : ℕ → Bool) :
    ((List.range n).filter f).length =
      ((Finset.univ : Finset (Fin n)).filter fun u ↦ f u.val = true).card := by
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1; ext x; simp

/-- `maximumEdgeBicliqueLanguage` unconditionally belongs to `InNP encodeMaximumEdgeBiclique`. -/
theorem maximumEdgeBicliqueLanguage_inNP :
    InNP encodeMaximumEdgeBiclique maximumEdgeBicliqueLanguage := by
  let V₁ : MaximumEdgeBicliqueInstance × List Bool → Bool := fun p ↦
    decide (1 ≤ p.fst.target) &&
    decide (p.fst.numLeft + p.fst.numRight ≤ p.snd.length) &&
    ((List.range p.fst.numLeft).any fun u ↦ p.snd.getD u false) &&
    ((List.range p.fst.numRight).any fun v ↦ p.snd.getD (p.fst.numLeft + v) false) &&
    ((List.range p.fst.numLeft).all fun u ↦ (List.range p.fst.numRight).all fun v ↦
      !(p.snd.getD u false && p.snd.getD (p.fst.numLeft + v) false) || p.fst.adjBit u v)
  let V₂ : MaximumEdgeBicliqueInstance × List Bool → Bool := fun p ↦
    decide (p.fst.target ≤
      ((List.range p.fst.numLeft).countP fun u ↦ p.snd.getD u false) *
      ((List.range p.fst.numRight).countP fun v ↦ p.snd.getD (p.fst.numLeft + v) false))
  have hV₁ : Turing.MultiTapeTM.ComputableInPolyTime V₁ (encPair encMEB encBits) encBool := by
    polytime [V₁]
  have hV₂ : Turing.MultiTapeTM.ComputableInPolyTime V₂ (encPair encMEB encBits) encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_le' (by polytime)
      (Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp (by polytime))
  have hV : ComputableInPolyTime
      (encodeProdList encodeMaximumEdgeBiclique (id : List Bool → List Bool)) encodeBool
      (fun p ↦ V₁ p && V₂ p) :=
    computableInPolyTime_of_cslib (Turing.MultiTapeTM.ComputableInPolyTime.bool_and.comp
      (hV₁.prod hV₂))
  refine inNP_iff.mpr ⟨Polynomial.X, _, hV, fun G ↦ ?_⟩
  simp only [V₁, V₂, List.countP_eq_length_filter, mem_maximumEdgeBicliqueLanguage_iff,
    hasEdgeBiclique_iff, Polynomial.eval_X, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_true_eq, List.any_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨htgt, A, B, ⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩, hadj, hcard⟩
    let w : List Bool :=
      ((List.finRange G.numLeft).map fun u ↦ decide (u ∈ A)) ++
      ((List.finRange G.numRight).map fun v ↦ decide (v ∈ B))
    have hw_len : w.length = G.numLeft + G.numRight := by simp [w]
    have hgetA : ∀ (u : ℕ) (hu : u < G.numLeft), w.getD u false = decide (⟨u, hu⟩ ∈ A) :=
      fun u hu ↦ by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hu]),
          ← List.getD_eq_getElem?_getD, getD_map_finRange _ false hu]
    have hgetB : ∀ (v : ℕ) (hv : v < G.numRight),
        w.getD (G.numLeft + v) false = decide (⟨v, hv⟩ ∈ B) := fun v hv ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
        List.length_map, List.length_finRange, Nat.add_sub_cancel_left,
        ← List.getD_eq_getElem?_getD, getD_map_finRange _ false hv]
    refine ⟨w, ?_, ⟨⟨⟨⟨htgt, hw_len.ge⟩, ⟨u₀.val, u₀.isLt, ?_⟩⟩, ⟨v₀.val, v₀.isLt, ?_⟩⟩, ?_⟩, ?_⟩
    · rw [hw_len, length_encodeMaximumEdgeBiclique]; omega
    · rw [hgetA u₀.val u₀.isLt]; simp [hu₀]
    · rw [hgetB v₀.val v₀.isLt]; simp [hv₀]
    · intro u hu v hv
      by_cases hA : w.getD u false = true
      · by_cases hB : w.getD (G.numLeft + v) false = true
        · right
          rw [MaximumEdgeBicliqueInstance.adjBit_of_lt G hu hv]
          rw [hgetA u hu, decide_eq_true_eq] at hA
          rw [hgetB v hv, decide_eq_true_eq] at hB
          exact hadj ⟨u, hu⟩ hA ⟨v, hv⟩ hB
        · left; right; exact Bool.eq_false_iff.mpr hB
      · left; left; exact Bool.eq_false_iff.mpr hA
    · rw [count_range_eq_card_filter, count_range_eq_card_filter,
        show (Finset.univ.filter fun u : Fin G.numLeft ↦ w.getD u.val false = true) = A by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hgetA u.val u.isLt]; simp,
        show (Finset.univ.filter fun v : Fin G.numRight ↦
            w.getD (G.numLeft + v.val) false = true) = B by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hgetB v.val v.isLt]; simp]
      exact hcard
  · rintro ⟨w, _, ⟨⟨⟨⟨htgt, _⟩, ⟨u₀, hu₀, hwu₀⟩⟩, ⟨v₀, hv₀, hwv₀⟩⟩, hbic⟩, hcard⟩
    let A : Finset (Fin G.numLeft) :=
      Finset.univ.filter fun u ↦ w.getD u.val false = true
    let B : Finset (Fin G.numRight) :=
      Finset.univ.filter fun v ↦ w.getD (G.numLeft + v.val) false = true
    refine ⟨htgt, A, B,
      ⟨⟨u₀, hu₀⟩, by simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; exact hwu₀⟩,
      ⟨⟨v₀, hv₀⟩, by simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; exact hwv₀⟩,
      ?_, ?_⟩
    · intro u hu v hv
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      rcases hbic u.val u.isLt v.val v.isLt with (h | h) | h
      · exact Bool.noConfusion (h.symm.trans hu)
      · exact Bool.noConfusion (h.symm.trans hv)
      · rwa [MaximumEdgeBicliqueInstance.adjBit_of_lt G u.isLt v.isLt] at h
    · rwa [count_range_eq_card_filter, count_range_eq_card_filter] at hcard

/-! ### Section 3: Peeters (2003) Reduction and Unconditional $\mathrm{NP}$-Completeness -/

private noncomputable def gadgetAdj (I : IndependentSetInstance) (l r : ℕ) : Bool :=
  let _ := Classical.decRel I.1.2.Adj
  let n := I.1.1
  let M := 3 * n ^ 3 + 1
  if r < n * n then
    let u := r / n
    let v := r % n
    let valid := decide (u ≠ v) &&
      !(if h : u < n ∧ v < n then decide (I.1.2.Adj ⟨u, h.1⟩ ⟨v, h.2⟩) else false)
    if l < n then valid && decide (l ≠ u) && decide (l ≠ v) else valid
  else if r < n * n + n * M then
    let w := (r - n * n) / M
    if l < n then decide (l ≠ w) else true
  else
    true

/-- Peeters' (2003) polynomial-time many-one reduction from `independentSetLanguage` to
`maximumEdgeBicliqueLanguage`. For `1 ≤ k ≤ n`, maps `(⟨n, G⟩, k)` to the bipartite graph with
left side `Fin (n + 2 * k)`, right side consisting of ordered pairs `Fin n × Fin n`, vertex
copies `Fin n × Fin M` (`M = 3 * n^3 + 1`), and pad `Q` (`|Q| = M * n`), with edge threshold
`target = M * (n + k)^2 + (n + k) * (k * (k - 1))`. -/
noncomputable def independentSetToMaximumEdgeBiclique (I : IndependentSetInstance) :
    MaximumEdgeBicliqueInstance :=
  let n := I.1.1
  let k := I.2
  if k = 0 then
    ⟨1, 1, (fun _ _ ↦ true), 1⟩
  else if n < k then
    ⟨1, 1, (fun _ _ ↦ false), 1⟩
  else
    let C := 2 * k
    let M := 3 * n ^ 3 + 1
    let D := M * n
    ⟨n + C, n * n + n * M + D, fun l r ↦ gadgetAdj I l.1 r.1,
      M * (n + k) ^ 2 + (n + k) * (k * (k - 1))⟩

/-- Definitional unfolding of `Computability.independentSetToMaximumEdgeBiclique`. -/
lemma independentSetToMaximumEdgeBiclique_def (I : IndependentSetInstance) :
    independentSetToMaximumEdgeBiclique I =
      (let _ := Classical.decRel I.1.2.Adj
       let n := I.1.1
       let k := I.2
       if k = 0 then
         ⟨1, 1, (fun _ _ ↦ true), 1⟩
       else if n < k then
         ⟨1, 1, (fun _ _ ↦ false), 1⟩
       else
         let C := 2 * k
         let M := 3 * n ^ 3 + 1
         let D := M * n
         ⟨n + C, n * n + n * M + D, fun l r ↦
           if r.1 < n * n then
             let u := r.1 / n
             let v := r.1 % n
             let valid := decide (u ≠ v) &&
               !(if h : u < n ∧ v < n then decide (I.1.2.Adj ⟨u, h.1⟩ ⟨v, h.2⟩) else false)
             if l.1 < n then valid && decide (l.1 ≠ u) && decide (l.1 ≠ v) else valid
           else if r.1 < n * n + n * M then
             let w := (r.1 - n * n) / M
             if l.1 < n then decide (l.1 ≠ w) else true
           else
             true,
           M * (n + k) ^ 2 + (n + k) * (k * (k - 1))⟩) := by
  rfl

private lemma independentSetToMaximumEdgeBiclique_main_branch (I : IndependentSetInstance)
    (hk0 : I.2 ≠ 0) (hnk : ¬ I.1.1 < I.2) :
    independentSetToMaximumEdgeBiclique I =
      ⟨I.1.1 + 2 * I.2,
        I.1.1 * I.1.1 + I.1.1 * (3 * I.1.1 ^ 3 + 1) + (3 * I.1.1 ^ 3 + 1) * I.1.1,
        fun l r ↦ gadgetAdj I l.1 r.1,
        (3 * I.1.1 ^ 3 + 1) * (I.1.1 + I.2) ^ 2 + (I.1.1 + I.2) * (I.2 * (I.2 - 1))⟩ := by
  simp [independentSetToMaximumEdgeBiclique, hk0, hnk]

private lemma gadgetAdj_lt_sq (I : IndependentSetInstance) (l r : ℕ)
    (hr : r < I.1.1 * I.1.1) :
    gadgetAdj I l r = true ↔
      ((r / I.1.1 ≠ r % I.1.1 ∧
        ∀ (hu : r / I.1.1 < I.1.1) (hv : r % I.1.1 < I.1.1),
          ¬ I.1.2.Adj ⟨r / I.1.1, hu⟩ ⟨r % I.1.1, hv⟩) ∧
        (l < I.1.1 → l ≠ r / I.1.1 ∧ l ≠ r % I.1.1)) := by
  classical
  have hn0 : 0 < I.1.1 := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hr
  have hu : r / I.1.1 < I.1.1 := Nat.div_lt_of_lt_mul hr
  have hv : r % I.1.1 < I.1.1 := Nat.mod_lt r hn0
  have hL : gadgetAdj I l r =
      let u := r / I.1.1
      let v := r % I.1.1
      let valid := decide (u ≠ v) && !decide (I.1.2.Adj ⟨u, hu⟩ ⟨v, hv⟩)
      if l < I.1.1 then valid && decide (l ≠ u) && decide (l ≠ v) else valid := by
    dsimp only [gadgetAdj]
    simp only [hr, ↓reduceIte, hu, hv, and_self, ↓reduceDIte]
  rw [hL]; dsimp only
  by_cases hl : l < I.1.1
  · constructor
    · intro h
      simp only [hl, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not] at h
      exact ⟨⟨h.1.1.1, fun _ _ ↦ h.1.1.2⟩, fun _ ↦ ⟨h.1.2, h.2⟩⟩
    · rintro ⟨⟨hne, hna⟩, hlr⟩
      simp only [hl, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not]
      exact ⟨⟨⟨hne, hna hu hv⟩, (hlr hl).1⟩, (hlr hl).2⟩
  · constructor
    · intro h
      simp only [hl, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not] at h
      exact ⟨⟨h.1, fun _ _ ↦ h.2⟩, fun hlt ↦ (hl hlt).elim⟩
    · rintro ⟨⟨hne, hna⟩, _⟩
      simp only [hl, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not]
      exact ⟨hne, hna hu hv⟩

private lemma gadgetAdj_mid (I : IndependentSetInstance) (l r : ℕ)
    (hr1 : ¬ r < I.1.1 * I.1.1)
    (hr2 : r < I.1.1 * I.1.1 + I.1.1 * (3 * I.1.1 ^ 3 + 1)) :
    gadgetAdj I l r = true ↔
      (l < I.1.1 → l ≠ (r - I.1.1 * I.1.1) / (3 * I.1.1 ^ 3 + 1)) := by
  dsimp only [gadgetAdj]; simp only [hr1, ↓reduceIte, hr2]
  by_cases hl : l < I.1.1 <;> simp [hl]

private lemma gadgetAdj_pad (I : IndependentSetInstance) (l r : ℕ)
    (hr2 : I.1.1 * I.1.1 + I.1.1 * (3 * I.1.1 ^ 3 + 1) ≤ r) :
    gadgetAdj I l r = true := by
  have hr1 : ¬ r < I.1.1 * I.1.1 := by omega
  have hr2' : ¬ r < I.1.1 * I.1.1 + I.1.1 * (3 * I.1.1 ^ 3 + 1) := by omega
  dsimp only [gadgetAdj]; simp [hr1, hr2']

private lemma finset_offDiag_card_eq {α : Type*} (s : Finset α) :
    s.offDiag.card = s.card * (s.card - 1) := by
  rw [Finset.offDiag_card]
  cases hc : s.card with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    omega

private lemma card_fin_split {n C : ℕ} (A : Finset (Fin (n + C))) :
    (A.filter fun l ↦ l.1 < n).card + (A.filter fun l ↦ ¬ l.1 < n).card = A.card := by
  classical
  convert Finset.card_filter_add_card_filter_not (s := A) (fun l : Fin (n + C) ↦ l.1 < n)

private lemma card_fin_tripartition {a b R : ℕ} (B : Finset (Fin R)) :
    B.card = (B.filter fun r ↦ r.1 < a).card +
      (B.filter fun r ↦ ¬ r.1 < a ∧ r.1 < a + b).card +
      (B.filter fun r ↦ a + b ≤ r.1).card := by
  classical
  have h1 : (B.filter fun r ↦ r.1 < a).card + (B.filter fun r ↦ ¬ r.1 < a).card = B.card := by
    convert Finset.card_filter_add_card_filter_not (s := B) (fun r : Fin R ↦ r.1 < a)
  let B' := B.filter fun r ↦ ¬ r.1 < a
  have h2 : (B'.filter fun r ↦ r.1 < a + b).card +
      (B'.filter fun r ↦ ¬ r.1 < a + b).card = B'.card := by
    convert Finset.card_filter_add_card_filter_not (s := B') (fun r : Fin R ↦ r.1 < a + b)
  have hf2 : B'.filter (fun r ↦ r.1 < a + b) =
      B.filter (fun r ↦ ¬ r.1 < a ∧ r.1 < a + b) := by
    ext r; simp only [Finset.mem_filter, B']; tauto
  have hf3 : B'.filter (fun r ↦ ¬ r.1 < a + b) = B.filter (fun r ↦ a + b ≤ r.1) := by
    ext r; simp only [Finset.mem_filter, B']; constructor
    · rintro ⟨⟨hr, _⟩, h⟩; exact ⟨hr, by omega⟩
    · rintro ⟨hr, h⟩; exact ⟨⟨hr, by omega⟩, by omega⟩
  rw [hf2, hf3] at h2; dsimp only [B'] at h2; omega

private lemma biclique_size_bound_eq (n k s a b : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hs : s ≤ n)
    (ha : a ≤ 2 * k + (n - s))
    (hb : b ≤ (3 * n ^ 3 + 1) * (n + s) + s * (s - 1))
    (htgt : (3 * n ^ 3 + 1) * (n + k) ^ 2 + (n + k) * (k * (k - 1)) ≤ a * b) :
    s = k := by
  by_contra hne
  let M : ℕ := 3 * n ^ 3 + 1
  have hsk_sq : (1 : ℤ) ≤ ((s : ℤ) - (k : ℤ)) ^ 2 := by
    have hsk : (s : ℤ) ≠ (k : ℤ) := fun h ↦ hne (Int.ofNat.inj h)
    rcases lt_or_gt_of_ne hsk with hlt | hgt <;> nlinarith
  have haZ : (a : ℤ) ≤ 2 * (k : ℤ) + (n : ℤ) - (s : ℤ) := by omega
  have hs_sub : ((s * (s - 1) : ℕ) : ℤ) = (s : ℤ) * ((s : ℤ) - 1) := by
    cases s with | zero => simp | succ s' => simp [Nat.cast_mul]
  have hk_sub : ((k * (k - 1) : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
    cases k with | zero => omega | succ k' => simp [Nat.cast_mul]
  have hbZ : (b : ℤ) ≤ (M : ℤ) * ((n : ℤ) + (s : ℤ)) + (s : ℤ) * ((s : ℤ) - 1) := by
    have h := Int.ofNat_le.mpr hb; push_cast at h; rwa [← Nat.cast_mul s (s - 1), hs_sub] at h
  have hmulZ : (a : ℤ) * (b : ℤ) ≤
      (2 * (k : ℤ) + (n : ℤ) - (s : ℤ)) *
        ((M : ℤ) * ((n : ℤ) + (s : ℤ)) + (s : ℤ) * ((s : ℤ) - 1)) :=
    mul_le_mul haZ hbZ (Int.natCast_nonneg b) (by linarith)
  have hpoly : (2 * (k : ℤ) + (n : ℤ) - (s : ℤ)) *
        ((M : ℤ) * ((n : ℤ) + (s : ℤ)) + (s : ℤ) * ((s : ℤ) - 1)) =
      (M : ℤ) * ((n : ℤ) + (k : ℤ)) ^ 2 - (M : ℤ) * ((s : ℤ) - (k : ℤ)) ^ 2 +
        (2 * (k : ℤ) + (n : ℤ) - (s : ℤ)) * ((s : ℤ) * ((s : ℤ) - 1)) := by ring
  have htgtZ : (M : ℤ) * ((n : ℤ) + (k : ℤ)) ^ 2 +
        ((n : ℤ) + (k : ℤ)) * ((k : ℤ) * ((k : ℤ) - 1)) ≤ (a : ℤ) * (b : ℤ) := by
    have h := Int.ofNat_le.mpr htgt; push_cast at h; rwa [← Nat.cast_mul k (k - 1), hk_sub] at h
  have hrem_nat : (2 * k + (n - s)) * (s * (s - 1)) < M := by
    have h1 : 2 * k + (n - s) ≤ 3 * n := by omega
    have h2 : s * (s - 1) ≤ n * n := Nat.mul_le_mul hs (by omega)
    calc (2 * k + (n - s)) * (s * (s - 1))
        ≤ 3 * n * (n * n) := Nat.mul_le_mul h1 h2
      _ = 3 * n ^ 3 := by ring
      _ < M := Nat.lt_succ_self _
  have hremZ : (2 * (k : ℤ) + (n : ℤ) - (s : ℤ)) * ((s : ℤ) * ((s : ℤ) - 1)) < (M : ℤ) := by
    have hltZ := Int.ofNat_lt.mpr hrem_nat
    push_cast at hltZ
    rw [← Nat.cast_mul s (s - 1), hs_sub, Int.ofNat_sub hs] at hltZ
    linarith only [hltZ]
  have hk_nonneg : (0 : ℤ) ≤ ((n : ℤ) + (k : ℤ)) * ((k : ℤ) * ((k : ℤ) - 1)) := by
    have : (0 : ℤ) ≤ (k : ℤ) - 1 := by omega
    positivity
  have hM_nonneg : (0 : ℤ) ≤ (M : ℤ) := Int.natCast_nonneg M
  have hMsq : (M : ℤ) ≤ (M : ℤ) * ((s : ℤ) - (k : ℤ)) ^ 2 := by nlinarith only [hsk_sq, hM_nonneg]
  linarith

private lemma independentSetToMaximumEdgeBiclique_mem_forward (I : IndependentSetInstance)
    (hk1 : 1 ≤ I.2) (hkn : I.2 ≤ I.1.1) (hIS : I ∈ independentSetLanguage) :
    independentSetToMaximumEdgeBiclique I ∈ maximumEdgeBicliqueLanguage := by
  classical
  let n := I.1.1
  let G := I.1.2
  let k := I.2
  let C := 2 * k
  let M := 3 * n ^ 3 + 1
  let D := M * n
  let R := n * n + n * M + D
  have hn1 : 1 ≤ n := hk1.trans hkn
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  rw [mem_independentSetLanguage_iff] at hIS
  obtain ⟨S, hS⟩ := hIS
  have hSk : S.card = k := hS.card_eq
  have hSindep : G.IsIndepSet (S : Set (Fin n)) := hS.isIndepSet
  have hred := independentSetToMaximumEdgeBiclique_main_branch I (by omega) (by omega)
  change independentSetToMaximumEdgeBiclique I =
    ⟨n + C, R, fun l r ↦ gadgetAdj I l.1 r.1, M * (n + k) ^ 2 + (n + k) * (k * (k - 1))⟩ at hred
  rcases hG_eq : independentSetToMaximumEdgeBiclique I with ⟨nL, nR, adjG, tgtG⟩
  rw [hG_eq] at hred; injection hred with hnL hnR hadj_eq htgt_eq; subst hnL hnR htgt_eq
  rw [mem_maximumEdgeBicliqueLanguage_iff]; dsimp only
  have hadj_g : ∀ (l : Fin (n + C)) (r : Fin R), adjG l r = gadgetAdj I l.1 r.1 := fun l r ↦
    congrFun (congrFun (eq_of_heq hadj_eq) l) r
  have hMpos : 1 ≤ M * (n + k) ^ 2 + (n + k) * (k * (k - 1)) := by
    have := Nat.mul_pos hM1 (Nat.one_le_pow 2 (n + k) (by omega)); omega
  refine ⟨hMpos, ?_⟩
  let A : Finset (Fin (n + C)) :=
    (Finset.univ : Finset (Fin (n + C))).filter fun l ↦
      if h : l.1 < n then ⟨l.1, h⟩ ∉ S else true
  let B : Finset (Fin R) :=
    (Finset.univ : Finset (Fin R)).filter fun r ↦
      if r.1 < n * n then
        let u := r.1 / n
        let v := r.1 % n
        u ≠ v ∧ (∃ (hu : u < n) (hv : v < n), ⟨u, hu⟩ ∈ S ∧ ⟨v, hv⟩ ∈ S)
      else if r.1 < n * n + n * M then
        let w := (r.1 - n * n) / M
        ∃ hw : w < n, ⟨w, hw⟩ ∈ S
      else true
  refine ⟨A, B, ?_⟩
  have hA1 : (A.filter fun l ↦ l.1 < n).card = n - k := by
    let f : Fin n → Fin (n + C) := fun v ↦ ⟨v.1, by omega⟩
    have hf : Function.Injective f := fun a b h ↦ Fin.ext (congrArg (Fin.val : Fin (n + C) → ℕ) h)
    have heq : A.filter (fun l ↦ l.1 < n) = Sᶜ.image f := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_compl, A, f]
      constructor
      · rintro ⟨hlS, hlt⟩; refine ⟨⟨l.1, hlt⟩, ?_, Fin.ext rfl⟩; simpa [hlt] using hlS
      · rintro ⟨v, hvS, rfl⟩; simp [v.2, hvS]
    rw [heq, Finset.card_image_of_injective _ hf, Finset.card_compl, Fintype.card_fin, hSk]
  have hA2 : (A.filter fun l ↦ ¬ l.1 < n).card = C := by
    let f : Fin C → Fin (n + C) := fun i ↦ ⟨n + i.1, by omega⟩
    have hf : Function.Injective f := fun a b h ↦ by
      have := congrArg (Fin.val : Fin (n + C) → ℕ) h
      dsimp only [f] at this; exact Fin.ext (by omega)
    have heq : A.filter (fun l ↦ ¬ l.1 < n) = Finset.univ.image f := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, A, f]
      constructor
      · rintro ⟨_, hge⟩
        have hl_lt : l.1 < n + C := l.2
        refine ⟨⟨l.1 - n, by omega⟩, Fin.ext (by simp only; omega)⟩
      · rintro ⟨i, rfl⟩; simp [show ¬ n + i.1 < n by omega]
    rw [heq, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hAcard : A.card = n + k := by
    have hsp := card_fin_split A; rw [hA1, hA2] at hsp; dsimp only [C] at hsp; omega
  have hB1 : (B.filter fun r ↦ r.1 < n * n).card = k * (k - 1) := by
    let f : Fin n × Fin n → Fin R := fun p ↦
      ⟨p.1.1 * n + p.2.1, by
        have h1 : p.1.1 * n + p.2.1 < n * n := by nlinarith [p.1.2, p.2.2]
        dsimp only [R]; omega⟩
    have hfinj : Function.Injective f := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      have hv := congrArg (Fin.val : Fin R → ℕ) h; dsimp only [f] at hv
      have ha : a₁.1 = a₂.1 := by
        have h1 := congrArg (· / n) hv
        rw [mul_comm a₁.1 n, mul_comm a₂.1 n, Nat.mul_add_div hn1, Nat.mul_add_div hn1,
          Nat.div_eq_of_lt b₁.2, Nat.div_eq_of_lt b₂.2, add_zero, add_zero] at h1
        exact h1
      have hb : b₁.1 = b₂.1 := by nlinarith only [hv, ha]
      exact Prod.ext (Fin.ext ha) (Fin.ext hb)
    have heq : B.filter (fun r ↦ r.1 < n * n) = S.offDiag.image f := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_offDiag, B, f]
      constructor
      · rintro ⟨hr, hlt⟩; simp only [hlt, ↓reduceIte] at hr
        rcases hr with ⟨hne, hu, hv, huS, hvS⟩
        refine ⟨(⟨r.1 / n, hu⟩, ⟨r.1 % n, hv⟩),
          ⟨huS, hvS, fun h ↦ hne (congrArg Fin.val h)⟩, Fin.ext (Nat.div_add_mod' r.1 n)⟩
      · rintro ⟨⟨u, v⟩, ⟨huS, hvS, huv⟩, rfl⟩
        have hlt : u.1 * n + v.1 < n * n := by nlinarith [u.2, v.2]
        have hdiv : (u.1 * n + v.1) / n = u.1 := by
          rw [mul_comm u.1 n, Nat.mul_add_div hn1, Nat.div_eq_of_lt v.2, add_zero]
        have hmod : (u.1 * n + v.1) % n = v.1 := by
          rw [mul_comm u.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2]
        refine ⟨?_, hlt⟩; simp only [hlt, ↓reduceIte, hdiv, hmod]
        exact ⟨fun h ↦ huv (Fin.ext h), u.2, v.2, huS, hvS⟩
    rw [heq, Finset.card_image_of_injective _ hfinj, finset_offDiag_card_eq, hSk]
  have hB2 : (B.filter fun r ↦ ¬ r.1 < n * n ∧ r.1 < n * n + n * M).card = M * k := by
    let f : Fin n × Fin M → Fin R := fun p ↦
      ⟨n * n + (p.1.1 * M + p.2.1), by
        have h1 : p.1.1 * M + p.2.1 < n * M := by nlinarith [p.1.2, p.2.2]
        dsimp only [R]; omega⟩
    have hfinj : Function.Injective f := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      have hv := congrArg (Fin.val : Fin R → ℕ) h; dsimp only [f] at hv
      have hv' : a₁.1 * M + b₁.1 = a₂.1 * M + b₂.1 := by omega
      have ha : a₁.1 = a₂.1 := by
        have h1 := congrArg (· / M) hv'
        rw [mul_comm a₁.1 M, mul_comm a₂.1 M, Nat.mul_add_div hM1, Nat.mul_add_div hM1,
          Nat.div_eq_of_lt b₁.2, Nat.div_eq_of_lt b₂.2, add_zero, add_zero] at h1
        exact h1
      have hb : b₁.1 = b₂.1 := by nlinarith only [hv', ha]
      exact Prod.ext (Fin.ext ha) (Fin.ext hb)
    have heq : (B.filter fun r ↦ ¬ r.1 < n * n ∧ r.1 < n * n + n * M) =
        (S ×ˢ (Finset.univ : Finset (Fin M))).image f := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_product, and_true, B, f]
      constructor
      · rintro ⟨hr, hge, hlt⟩; have hge' : ¬ r.1 < n * n := hge
        simp only [hge', ↓reduceIte, hlt] at hr; rcases hr with ⟨hw, hwS⟩
        have hj : (r.1 - n * n) % M < M := Nat.mod_lt _ hM1
        refine ⟨(⟨(r.1 - n * n) / M, hw⟩, ⟨(r.1 - n * n) % M, hj⟩), hwS, Fin.ext ?_⟩
        dsimp only; have hdm := Nat.div_add_mod' (r.1 - n * n) M; omega
      · rintro ⟨⟨w, j⟩, hwS, rfl⟩
        have h1 : w.1 * M + j.1 < n * M := by nlinarith [w.2, j.2]
        have hge : ¬ n * n + (w.1 * M + j.1) < n * n := by omega
        have hlt : n * n + (w.1 * M + j.1) < n * n + n * M := by omega
        have hdiv : (n * n + (w.1 * M + j.1) - n * n) / M = w.1 := by
          rw [show n * n + (w.1 * M + j.1) - n * n = w.1 * M + j.1 by omega,
            mul_comm w.1 M, Nat.mul_add_div hM1, Nat.div_eq_of_lt j.2, add_zero]
        refine ⟨?_, hge, hlt⟩; simp only [hge, ↓reduceIte, hlt, hdiv]; exact ⟨w.2, hwS⟩
    rw [heq, Finset.card_image_of_injective _ hfinj, Finset.card_product, Finset.card_univ,
      Fintype.card_fin, hSk, mul_comm]
  have hB3 : (B.filter fun r ↦ n * n + n * M ≤ r.1).card = D := by
    let f : Fin D → Fin R := fun t ↦ ⟨n * n + n * M + t.1, by dsimp only [R]; omega⟩
    have hfinj : Function.Injective f := fun a b h ↦ by
      have := congrArg (Fin.val : Fin R → ℕ) h; dsimp only [f] at this; exact Fin.ext (by omega)
    have heq : (B.filter fun r ↦ n * n + n * M ≤ r.1) = Finset.univ.image f := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, B, f]
      constructor
      · rintro ⟨_, hge⟩; have hr_lt : r.1 < R := r.2
        refine ⟨⟨r.1 - (n * n + n * M), by dsimp only [R] at hr_lt; omega⟩,
          Fin.ext (by simp only; omega)⟩
      · rintro ⟨t, rfl⟩
        have h1 : ¬ n * n + n * M + t.1 < n * n := by omega
        have h2 : ¬ n * n + n * M + t.1 < n * n + n * M := by omega
        simp [h1, h2]
    rw [heq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hBcard : B.card = M * (n + k) + k * (k - 1) := by
    have htri := card_fin_tripartition (a := n * n) (b := n * M) B
    rw [hB1, hB2, hB3] at htri; dsimp only [D] at htri; rw [htri]; ring
  have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hAcard]; omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by
    rw [hBcard]; have hpos : 1 ≤ M * (n + k) := Nat.mul_pos hM1 (by omega); omega)
  refine ⟨hAne, hBne, ?_, ?_⟩
  · intro l hl r hr; dsimp only; rw [hadj_g l r]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hl hr
    by_cases hr1 : r.1 < n * n
    · rw [gadgetAdj_lt_sq I l.1 r.1 hr1]; simp only [hr1, ↓reduceIte] at hr
      rcases hr with ⟨hne, hu, hv, huS, hvS⟩
      refine ⟨⟨hne, fun hu' hv' ↦ hSindep huS hvS (fun h ↦ hne (congrArg Fin.val h))⟩,
        fun hl1 ↦ ?_⟩
      dsimp only [n] at hl; simp only [hl1, ↓reduceDIte] at hl
      exact ⟨fun h ↦ hl (by convert huS), fun h ↦ hl (by convert hvS)⟩
    · by_cases hr2 : r.1 < n * n + n * M
      · rw [gadgetAdj_mid I l.1 r.1 hr1 hr2]; simp only [hr1, ↓reduceIte, hr2] at hr
        rcases hr with ⟨hw, hwS⟩; intro hl1
        dsimp only [n] at hl; simp only [hl1, ↓reduceDIte] at hl
        exact fun h ↦ hl (by convert hwS)
      · exact gadgetAdj_pad I l.1 r.1 (by dsimp only [n, M] at hr2 ⊢; omega)
  · rw [hAcard, hBcard]; exact le_of_eq (by ring)

private lemma independentSetToMaximumEdgeBiclique_mem_backward (I : IndependentSetInstance)
    (hk1 : 1 ≤ I.2) (hkn : I.2 ≤ I.1.1)
    (hMEB : independentSetToMaximumEdgeBiclique I ∈ maximumEdgeBicliqueLanguage) :
    I ∈ independentSetLanguage := by
  classical
  let n := I.1.1
  let G := I.1.2
  let k := I.2
  let C := 2 * k
  let M := 3 * n ^ 3 + 1
  let D := M * n
  let R := n * n + n * M + D
  have hn1 : 1 ≤ n := hk1.trans hkn
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hred := independentSetToMaximumEdgeBiclique_main_branch I (by omega) (by omega)
  change independentSetToMaximumEdgeBiclique I =
    ⟨n + C, R, fun l r ↦ gadgetAdj I l.1 r.1, M * (n + k) ^ 2 + (n + k) * (k * (k - 1))⟩ at hred
  rcases hG_eq : independentSetToMaximumEdgeBiclique I with ⟨nL, nR, adjG, tgtG⟩
  rw [hG_eq] at hred; injection hred with hnL hnR hadj_eq htgt_eq; subst hnL hnR htgt_eq
  rw [mem_maximumEdgeBicliqueLanguage_iff, hG_eq] at hMEB
  rcases hMEB with ⟨_, A, B, ⟨l₀, hl₀⟩, ⟨r₀, hr₀⟩, hadj, htgt⟩
  dsimp only at hadj htgt
  have hadj_g : ∀ (l : Fin (n + C)) (r : Fin R), adjG l r = gadgetAdj I l.1 r.1 := fun l r ↦
    congrFun (congrFun (eq_of_heq hadj_eq) l) r
  let A_V : Finset (Fin n) := Finset.univ.filter fun v ↦ (⟨v.1, by omega⟩ : Fin (n + C)) ∈ A
  let S : Finset (Fin n) := A_Vᶜ
  let s : ℕ := S.card
  have hS_add : A_V.card + s = n := by
    simpa only [Fintype.card_fin] using Finset.card_add_card_compl A_V
  have hs_le : s ≤ n := by omega
  have hA1 : (A.filter fun l ↦ l.1 < n).card = n - s := by
    let f : Fin n → Fin (n + C) := fun v ↦ ⟨v.1, by omega⟩
    have hf : Function.Injective f := fun a b h ↦ Fin.ext (congrArg (Fin.val : Fin (n + C) → ℕ) h)
    have heq : A.filter (fun l ↦ l.1 < n) = A_V.image f := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, A_V, f]
      constructor
      · rintro ⟨hlA, hlt⟩; exact ⟨⟨l.1, hlt⟩, hlA, Fin.ext rfl⟩
      · rintro ⟨v, hvA, rfl⟩; exact ⟨hvA, v.2⟩
    rw [heq, Finset.card_image_of_injective _ hf]; omega
  have hA2 : (A.filter fun l ↦ ¬ l.1 < n).card ≤ C := by
    let g : Fin (n + C) → ℕ := fun l ↦ l.1 - n
    have hginj : Set.InjOn g (A.filter fun l ↦ ¬ l.1 < n) := by
      intro l₁ hl₁ l₂ hl₂ heq; simp only [Finset.mem_coe, Finset.mem_filter, not_lt] at hl₁ hl₂
      exact Fin.ext (by dsimp only [g] at heq; omega)
    have himg : (A.filter fun l ↦ ¬ l.1 < n).image g ⊆ Finset.range C := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
      simp only [Finset.mem_filter, not_lt] at hl
      have hl_lt : l.1 < n + C := l.2; simp only [Finset.mem_range, g]; omega
    rw [← Finset.card_image_of_injOn hginj]; exact (Finset.card_le_card himg).trans (by simp)
  have hAcard : A.card ≤ 2 * k + (n - s) := by
    calc A.card = (A.filter fun l ↦ l.1 < n).card + (A.filter fun l ↦ ¬ l.1 < n).card := by
          convert (card_fin_split A).symm
      _ ≤ (n - s) + C := Nat.add_le_add (le_of_eq hA1) (by convert hA2)
      _ = 2 * k + (n - s) := by dsimp only [C]; ring
  let B₁ := B.filter (fun r ↦ r.1 < n * n)
  let B₂ := B.filter (fun r ↦ ¬ r.1 < n * n ∧ r.1 < n * n + n * M)
  let B₃ := B.filter (fun r ↦ n * n + n * M ≤ r.1)
  have hBcard_eq : B.card = B₁.card + B₂.card + B₃.card :=
    card_fin_tripartition (a := n * n) (b := n * M) B
  let F : Finset (Fin n × Fin n) := S.offDiag.filter fun p ↦ ¬ G.Adj p.1 p.2
  have hB₁_le_F : B₁.card ≤ F.card := by
    let g : Fin R → Fin n × Fin n := fun r ↦
      if h : r.1 < n * n then
        (⟨r.1 / n, Nat.div_lt_of_lt_mul h⟩, ⟨r.1 % n, Nat.mod_lt _ hn1⟩)
      else (⟨0, hn1⟩, ⟨0, hn1⟩)
    have hginj : Set.InjOn g B₁ := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁.1 < n * n := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).2
      have h2 : r₂.1 < n * n := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).2
      simp only [g, h1, ↓reduceDIte, h2, Prod.mk.injEq, Fin.ext_iff] at heq
      exact Fin.ext (by
        have hd1 := Nat.div_add_mod' r₁.1 n; have hd2 := Nat.div_add_mod' r₂.1 n
        rw [heq.1, heq.2] at hd1; omega)
    have himg : B₁.image g ⊆ F := by
      intro p hp; rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
      rcases Finset.mem_filter.mp hr with ⟨hrB, hrlt⟩
      have hgl₀ : gadgetAdj I l₀.1 r.1 = true := by rw [← hadj_g l₀ r]; exact hadj l₀ hl₀ r hrB
      rw [gadgetAdj_lt_sq I l₀.1 r.1 hrlt] at hgl₀
      have hu_lt : r.1 / n < n := Nat.div_lt_of_lt_mul hrlt
      have hv_lt : r.1 % n < n := Nat.mod_lt _ hn1
      have hne : r.1 / n ≠ r.1 % n := hgl₀.1.1
      have hnadj : ¬ G.Adj ⟨r.1 / n, hu_lt⟩ ⟨r.1 % n, hv_lt⟩ := hgl₀.1.2 hu_lt hv_lt
      have huS : ⟨r.1 / n, hu_lt⟩ ∈ S := by
        simp only [S, Finset.mem_compl, A_V, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hmem
        have hbad : gadgetAdj I (r.1 / n) r.1 = true := by
          have hbad' := hadj ⟨r.1 / n, hu_lt.trans_le (Nat.le_add_right n C)⟩ hmem r hrB
          rwa [hadj_g] at hbad'
        rw [gadgetAdj_lt_sq I (r.1 / n) r.1 hrlt] at hbad; exact (hbad.2 hu_lt).1 rfl
      have hvS : ⟨r.1 % n, hv_lt⟩ ∈ S := by
        simp only [S, Finset.mem_compl, A_V, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hmem
        have hbad : gadgetAdj I (r.1 % n) r.1 = true := by
          have hbad' := hadj ⟨r.1 % n, hv_lt.trans_le (Nat.le_add_right n C)⟩ hmem r hrB
          rwa [hadj_g] at hbad'
        rw [gadgetAdj_lt_sq I (r.1 % n) r.1 hrlt] at hbad; exact (hbad.2 hv_lt).2 rfl
      simp only [F, Finset.mem_filter, Finset.mem_offDiag, g, hrlt, ↓reduceDIte]
      exact ⟨⟨huS, hvS, fun h ↦ hne (congrArg Fin.val h)⟩, hnadj⟩
    rw [← Finset.card_image_of_injOn hginj]; exact Finset.card_le_card himg
  have hF_le : F.card ≤ s * (s - 1) :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (finset_offDiag_card_eq S)
  have hB₁_le : B₁.card ≤ s * (s - 1) := hB₁_le_F.trans hF_le
  have hB₂_le : B₂.card ≤ M * s := by
    let g : Fin R → Fin n × Fin M := fun r ↦
      if h : r.1 < n * n + n * M then
        (⟨(r.1 - n * n) / M, Nat.div_lt_of_lt_mul
          (by have hpos : 0 < n * M := Nat.mul_pos hn1 hM1; rw [mul_comm M n]; omega)⟩,
          ⟨(r.1 - n * n) % M, Nat.mod_lt _ hM1⟩)
      else (⟨0, hn1⟩, ⟨0, hM1⟩)
    have hginj : Set.InjOn g B₂ := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).2
      simp only [g, h1.2, ↓reduceDIte, h2.2, Prod.mk.injEq, Fin.ext_iff] at heq
      exact Fin.ext (by
        have hd1 := Nat.div_add_mod' (r₁.1 - n * n) M
        have hd2 := Nat.div_add_mod' (r₂.1 - n * n) M
        rw [heq.1, heq.2] at hd1; omega)
    have himg : B₂.image g ⊆ S ×ˢ (Finset.univ : Finset (Fin M)) := by
      intro p hp; rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
      rcases Finset.mem_filter.mp hr with ⟨hrB, hge, hlt⟩
      have hw_lt : (r.1 - n * n) / M < n :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm M n]; omega)
      have hwS : ⟨(r.1 - n * n) / M, hw_lt⟩ ∈ S := by
        simp only [S, Finset.mem_compl, A_V, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hmem
        have hbad : gadgetAdj I ((r.1 - n * n) / M) r.1 = true := by
          have hbad' :=
            hadj ⟨(r.1 - n * n) / M, hw_lt.trans_le (Nat.le_add_right n C)⟩ hmem r hrB
          rwa [hadj_g] at hbad'
        rw [gadgetAdj_mid I ((r.1 - n * n) / M) r.1 hge hlt] at hbad; exact hbad hw_lt rfl
      simp [g, hlt, hwS]
    rw [← Finset.card_image_of_injOn hginj]
    exact (Finset.card_le_card himg).trans (by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm])
  have hB₃_le : B₃.card ≤ M * n := by
    let g : Fin R → ℕ := fun r ↦ r.1 - (n * n + n * M)
    have hginj : Set.InjOn g B₃ := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).2
      exact Fin.ext (by dsimp only [g] at heq; omega)
    have himg : B₃.image g ⊆ Finset.range D := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
      have h1 := (Finset.mem_filter.mp hr).2
      have h2 : r.1 < R := r.2; dsimp only [R] at h2; simp only [Finset.mem_range, g]; omega
    rw [← Finset.card_image_of_injOn hginj]
    exact (Finset.card_le_card himg).trans (by simp [D])
  have hB_le : B.card ≤ (3 * n ^ 3 + 1) * (n + s) + s * (s - 1) := by
    change B.card ≤ M * (n + s) + s * (s - 1)
    have hM_mul : M * s + M * n = M * (n + s) := by ring
    rw [hBcard_eq]; omega
  have hs_eq_k : s = k :=
    biclique_size_bound_eq n k s A.card B.card hk1 hkn hs_le hAcard hB_le htgt
  have hA_le_nk : A.card ≤ n + k := by rw [← hs_eq_k]; omega
  have hB₁_ge : k * (k - 1) ≤ B₁.card := by
    by_contra hlt
    have hB₁_lt : B₁.card + 1 ≤ s * (s - 1) := by rw [hs_eq_k]; omega
    have hM_mul : M * s + M * n = M * (n + s) := by ring
    have hB_lt : B.card < M * (n + k) + k * (k - 1) := by
      rw [hBcard_eq, ← hs_eq_k]; omega
    have hmul_lt : A.card * B.card < (n + k) * (M * (n + k) + k * (k - 1)) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right B.card hA_le_nk)
        (Nat.mul_lt_mul_of_pos_left hB_lt (by omega))
    have hprod : (n + k) * (M * (n + k) + k * (k - 1)) =
        M * (n + k) ^ 2 + (n + k) * (k * (k - 1)) := by ring
    rw [hprod] at hmul_lt
    exact (Nat.not_lt_of_ge htgt hmul_lt).elim
  have hF_eq : F = S.offDiag := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
    rw [finset_offDiag_card_eq, show S.card = k from hs_eq_k]
    exact hB₁_ge.trans hB₁_le_F)
  have hSindep : G.IsIndepSet (S : Set (Fin n)) := by
    intro u hu v hv hne
    have hp : (u, v) ∈ F := by rw [hF_eq, Finset.mem_offDiag]; exact ⟨hu, hv, hne⟩
    exact (Finset.mem_filter.mp hp).2
  exact (mem_independentSetLanguage_iff).mpr ⟨S, hSindep, hs_eq_k⟩

/-- Exact soundness and completeness of Peeters' reduction:
`independentSetToMaximumEdgeBiclique I ∈ maximumEdgeBicliqueLanguage` if and only if
`I ∈ independentSetLanguage`. -/
theorem independentSetToMaximumEdgeBiclique_mem_iff (I : IndependentSetInstance) :
    independentSetToMaximumEdgeBiclique I ∈ maximumEdgeBicliqueLanguage ↔
      I ∈ independentSetLanguage := by
  by_cases hk0 : I.2 = 0
  · have hmem : I ∈ independentSetLanguage := by
      rcases I with ⟨G, k⟩; dsimp only at hk0; subst hk0; exact zero_mem_independentSetLanguage G
    have hred : independentSetToMaximumEdgeBiclique I = ⟨1, 1, (fun _ _ ↦ true), 1⟩ := by
      simp [independentSetToMaximumEdgeBiclique_def, hk0]
    have hMEB : independentSetToMaximumEdgeBiclique I ∈ maximumEdgeBicliqueLanguage := by
      rw [mem_maximumEdgeBicliqueLanguage_iff, hred]
      refine ⟨le_rfl, Finset.univ, Finset.univ, ?_⟩; simp
    exact ⟨fun _ ↦ hmem, fun _ ↦ hMEB⟩
  · by_cases hnk : I.1.1 < I.2
    · have hnmem : I ∉ independentSetLanguage := by
        rw [mem_independentSetLanguage_iff]; rintro ⟨s, hs⟩
        have hsc : s.card = I.2 := hs.card_eq
        have hle : s.card ≤ I.1.1 := (Finset.card_le_univ s).trans (by simp); omega
      have hred : independentSetToMaximumEdgeBiclique I = ⟨1, 1, (fun _ _ ↦ false), 1⟩ := by
        simp [independentSetToMaximumEdgeBiclique_def, hk0, hnk]
      have hnMEB : independentSetToMaximumEdgeBiclique I ∉ maximumEdgeBicliqueLanguage := by
        rw [mem_maximumEdgeBicliqueLanguage_iff, hred]
        rintro ⟨_, A, B, ⟨u, hu⟩, ⟨v, hv⟩, hadj, _⟩; have h := hadj u hu v hv; simp at h
      exact ⟨fun h ↦ (hnMEB h).elim, fun h ↦ (hnmem h).elim⟩
    · have hk1 : 1 ≤ I.2 := Nat.pos_of_ne_zero hk0
      have hkn : I.2 ≤ I.1.1 := by omega
      exact ⟨independentSetToMaximumEdgeBiclique_mem_backward I hk1 hkn,
        independentSetToMaximumEdgeBiclique_mem_forward I hk1 hkn⟩

@[local fun_prop]
private theorem finGraph_bits_mt {α : Type} {enc : α ↪ List Bool}
    {f : α → SimpleGraph.FinGraph}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encFinGraph) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ SimpleGraph.encodeFinGraph (f x))
      enc encBits :=
  Turing.MultiTapeTM.ComputableInPolyTime.encoding_comp hf

@[local fun_prop]
private theorem finGraph_numVertices_mt {α : Type} {enc : α ↪ List Bool}
    {f : α → SimpleGraph.FinGraph}
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f enc encFinGraph) :
    Turing.MultiTapeTM.ComputableInPolyTime (fun x ↦ (f x).fst) enc encUnary := by
  have hsq : Turing.MultiTapeTM.ComputableInPolyTime
      (fun l : List Bool ↦ ((List.range l.length).filter
        fun k ↦ decide ((k + 1) * (k + 1) ≤ l.length)).length)
      encBits encUnary := by polytime
  refine (hsq.comp (finGraph_bits_mt hf)).of_enc_eq fun x ↦ congrArg encUnary ?_
  dsimp only [Function.comp_apply]
  rw [SimpleGraph.length_encodeFinGraph, List.filter_congr (q := fun k ↦ decide (k < (f x).fst))
    fun k _ ↦ Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]; exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩),
    length_filter_range_lt _ _ (Nat.le_mul_self _)]

private lemma flatMap_finRange_eq_range' {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range' {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

private lemma encodeFinGraph_getD_nat (G : SimpleGraph.FinGraph) (u v : ℕ) :
    ((u < G.fst ∧ v < G.fst) ∧ (SimpleGraph.encodeFinGraph G).getD (u * G.fst + v) false = true) ↔
      ∃ (hu : u < G.fst) (hv : v < G.fst), G.snd.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  constructor
  · rintro ⟨⟨hu, hv⟩, hbit⟩; refine ⟨hu, hv, ?_⟩
    rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
      PaperLib.Computability.getElem?_flatMap_const (m := G.fst) (fun _ ↦ by simp) _ u v hv]
      at hbit
    simpa [hu, hv] using hbit
  · rintro ⟨hu, hv, hadj⟩; refine ⟨⟨hu, hv⟩, ?_⟩
    rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
      PaperLib.Computability.getElem?_flatMap_const (m := G.fst) (fun _ ↦ by simp) _ u v hv]
    simp [hu, hv, hadj]

/-- Peeters' reduction `independentSetToMaximumEdgeBiclique` is computable in polynomial time
from `encodeIndependentSet` to `encodeMaximumEdgeBiclique`. -/
theorem computableInPolyTime_independentSetToMaximumEdgeBiclique :
    ComputableInPolyTime encodeIndependentSet encodeMaximumEdgeBiclique
      independentSetToMaximumEdgeBiclique := by
  refine computableInPolyTime_of_cslib ?_
  let encIS := encPair encFinGraph encUnary
  let gadFn : (IndependentSetInstance × ℕ) × ℕ → Bool := fun q ↦
    let n := q.fst.fst.fst.fst
    let M := 3 * n ^ 3 + 1
    let l := q.fst.snd
    let r := q.snd
    if decide (r < n * n) then
      let u := r / n
      let v := r % n
      let adj := decide (u < n) && decide (v < n) &&
        (SimpleGraph.encodeFinGraph q.fst.fst.fst).getD (u * n + v) false
      let valid := !(u == v) && !adj
      if decide (l < n) then valid && !(l == u) && !(l == v) else valid
    else if decide (r < n * n + n * M) then
      let w := (r - n * n) / M
      if decide (l < n) then !(l == w) else true
    else true
  have hgad : Turing.MultiTapeTM.ComputableInPolyTime gadFn
      (encPair (encPair encIS encUnary) encUnary) encBool := by
    polytime [gadFn]
  have hgad_eq : ∀ I l r, gadFn ((I, l), r) = gadgetAdj I l r := fun I l r ↦ by
    classical
    dsimp only [gadFn, gadgetAdj]
    have hadjEq :
        ((decide (r / I.fst.fst < I.fst.fst) && decide (r % I.fst.fst < I.fst.fst)) &&
            (SimpleGraph.encodeFinGraph I.fst).getD
              ((r / I.fst.fst) * I.fst.fst + r % I.fst.fst) false) =
          if h : r / I.fst.fst < I.fst.fst ∧ r % I.fst.fst < I.fst.fst then
            decide (I.fst.snd.Adj ⟨r / I.fst.fst, h.left⟩ ⟨r % I.fst.fst, h.right⟩)
          else false := by
      apply Bool.eq_iff_iff.mpr
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
        encodeFinGraph_getD_nat]
      split_ifs with h
      · exact ⟨fun ⟨_, _, hadj⟩ ↦ decide_eq_true hadj,
          fun hd ↦ ⟨h.left, h.right, of_decide_eq_true hd⟩⟩
      · exact ⟨fun ⟨hu, hv, _⟩ ↦ (h ⟨hu, hv⟩).elim, fun hf ↦ False.elim hf⟩
    rw [hadjEq]
    apply Bool.eq_iff_iff.mpr
    by_cases hr1 : r < I.fst.fst * I.fst.fst <;>
      by_cases hr2 : r < I.fst.fst * I.fst.fst + I.fst.fst * (3 * I.fst.fst ^ 3 + 1) <;>
      by_cases hl : l < I.fst.fst <;>
      simp [hr1, hr2, hl]
  let numL (I : IndependentSetInstance) : ℕ := I.fst.fst + 2 * I.snd
  let numR (I : IndependentSetInstance) : ℕ :=
    I.fst.fst * I.fst.fst + I.fst.fst * (3 * I.fst.fst ^ 3 + 1) +
      (3 * I.fst.fst ^ 3 + 1) * I.fst.fst
  let tgt (I : IndependentSetInstance) : ℕ :=
    (3 * I.fst.fst ^ 3 + 1) * (I.fst.fst + I.snd) ^ 2 +
      (I.fst.fst + I.snd) * (I.snd * (I.snd - 1))
  have hnumL : Turing.MultiTapeTM.ComputableInPolyTime numL encIS encUnary := by polytime [numL]
  have hnumR : Turing.MultiTapeTM.ComputableInPolyTime numR encIS encUnary := by polytime [numR]
  have hmat : Turing.MultiTapeTM.ComputableInPolyTime
      (fun I : IndependentSetInstance ↦
        (List.range (numL I)).flatMap fun l ↦ (List.range (numR I)).map fun r ↦ gadFn ((I, l), r))
      encIS encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.flatMapToBitsWithInput
      (Turing.MultiTapeTM.ComputableInPolyTime.range.comp hnumL)
      (Turing.MultiTapeTM.ComputableInPolyTime.mapToBitsWithInput
        (Turing.MultiTapeTM.ComputableInPolyTime.range.comp
          (hnumR.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst encIS encUnary))) hgad)
  have htgtBin : Turing.MultiTapeTM.ComputableInPolyTime tgt encIS encNat := by
    have hnB : Turing.MultiTapeTM.ComputableInPolyTime
        (fun I : IndependentSetInstance ↦ I.fst.fst) encIS encNat :=
      Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp (by polytime)
    have hkB : Turing.MultiTapeTM.ComputableInPolyTime
        (fun I : IndependentSetInstance ↦ I.snd) encIS encNat :=
      Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp (by polytime)
    polytime [tgt]
  have htgtBits : Turing.MultiTapeTM.ComputableInPolyTime
      (fun I : IndependentSetInstance ↦ (tgt I).bits) encIS encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.natBits.comp htgtBin
  let elseBits (I : IndependentSetInstance) : List Bool :=
    List.replicate (numL I) true ++ [false] ++ (List.replicate (numR I) true ++ [false]) ++
      ((List.range (numL I)).flatMap fun l ↦ (List.range (numR I)).map fun r ↦ gadFn ((I, l), r)) ++
      (tgt I).bits
  have helseBits : Turing.MultiTapeTM.ComputableInPolyTime elseBits encIS encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend
      (Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend
        (Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend
          (Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend
            ((Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate true).comp hnumL)
            (.const [false]))
          (Turing.MultiTapeTM.ComputableInPolyTime.bitsAppend
            ((Turing.MultiTapeTM.ComputableInPolyTime.bitsReplicate true).comp hnumR)
            (.const [false])))
        hmat)
      htgtBits
  let yesBits : List Bool := encodeMaximumEdgeBiclique ⟨1, 1, (fun _ _ ↦ true), 1⟩
  let noBits : List Bool := encodeMaximumEdgeBiclique ⟨1, 1, (fun _ _ ↦ false), 1⟩
  have hmain : Turing.MultiTapeTM.ComputableInPolyTime
      (fun I : IndependentSetInstance ↦
        if I.snd == 0 then yesBits else if decide (I.fst.fst < I.snd) then noBits else elseBits I)
      encIS encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.ite (by polytime) (.const yesBits)
      (Turing.MultiTapeTM.ComputableInPolyTime.ite (by polytime) (.const noBits) helseBits)
  refine hmain.of_enc_eq fun I ↦ ?_
  change encodeMaximumEdgeBiclique (independentSetToMaximumEdgeBiclique I) = _
  by_cases hk0 : I.snd = 0
  · simp [independentSetToMaximumEdgeBiclique_def, hk0, yesBits]
  · by_cases hnk : I.fst.fst < I.snd
    · simp [independentSetToMaximumEdgeBiclique_def, hk0, hnk, noBits,
        beq_eq_false_iff_ne.mpr hk0]
    · simp only [beq_eq_false_iff_ne.mpr hk0, Bool.false_eq_true, ↓reduceIte, hnk, decide_false]
      rw [independentSetToMaximumEdgeBiclique_main_branch I hk0 hnk,
        encodeMaximumEdgeBiclique_def, encodeUnaryNat_def, encodeUnaryNat_def,
        encodeBinaryNat_def]
      dsimp only [elseBits, numL, numR, tgt]
      congr 1; congr 1
      exact flatMap_finRange_eq_range' _ _ _ fun l ↦
        map_finRange_eq_range' _ _ _ fun r ↦ (hgad_eq I l.val r.val).symm

/-- Polynomial-time many-one reduction from `independentSetLanguage` to
`maximumEdgeBicliqueLanguage`. -/
theorem polyTimeManyOneReducible_independentSet_maximumEdgeBiclique :
    PolyTimeManyOneReducible encodeIndependentSet encodeMaximumEdgeBiclique
      independentSetLanguage maximumEdgeBicliqueLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨independentSetToMaximumEdgeBiclique,
      computableInPolyTime_independentSetToMaximumEdgeBiclique,
      fun I ↦ (independentSetToMaximumEdgeBiclique_mem_iff I).symm⟩

/-- **Peeters' Theorem (2003)**: `maximumEdgeBicliqueLanguage` is unconditionally
$\mathrm{NP}$-hard under `encodeMaximumEdgeBiclique`. -/
theorem maximumEdgeBicliqueLanguage_isNPHard :
    IsNPHard encodeMaximumEdgeBiclique maximumEdgeBicliqueLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_independentSet.trans
      polyTimeManyOneReducible_independentSet_maximumEdgeBiclique)

/-- **Peeters' Theorem (2003)**: `maximumEdgeBicliqueLanguage` is unconditionally
$\mathrm{NP}$-complete under `encodeMaximumEdgeBiclique`. -/
theorem maximumEdgeBicliqueLanguage_isNPComplete :
    IsNPComplete encodeMaximumEdgeBiclique maximumEdgeBicliqueLanguage :=
  IsNPComplete.of_threeSAT_reducible maximumEdgeBicliqueLanguage_inNP
    (polyTimeManyOneReducible_threeSAT_independentSet.trans
      polyTimeManyOneReducible_independentSet_maximumEdgeBiclique)

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion for Maximum Edge Biclique**:
`maximumEdgeBicliqueLanguage` belongs to `InP encodeMaximumEdgeBiclique` if and only if
`InP encodeMaximumEdgeBiclique` and `InNP encodeMaximumEdgeBiclique` coincide on all decision
languages over `MaximumEdgeBicliqueInstance`. -/
theorem inP_maximumEdgeBicliqueLanguage_iff_eq :
    InP encodeMaximumEdgeBiclique maximumEdgeBicliqueLanguage ↔
      {S : Set MaximumEdgeBicliqueInstance | InP encodeMaximumEdgeBiclique S} =
        {S : Set MaximumEdgeBicliqueInstance | InNP encodeMaximumEdgeBiclique S} :=
  maximumEdgeBicliqueLanguage_isNPComplete.inP_iff_eq

/-- Concrete yes-instance witness under Peeters' reduction:
`independentSetToMaximumEdgeBiclique yesWitnessIndependentSet ∈ maximumEdgeBicliqueLanguage`. -/
theorem independentSetToMaximumEdgeBiclique_yesWitness_mem :
    independentSetToMaximumEdgeBiclique yesWitnessIndependentSet ∈
      maximumEdgeBicliqueLanguage :=
  (independentSetToMaximumEdgeBiclique_mem_iff _).mpr yesWitnessIndependentSet_mem

/-- Concrete no-instance witness under Peeters' reduction:
`independentSetToMaximumEdgeBiclique noWitnessIndependentSet ∉ maximumEdgeBicliqueLanguage`. -/
theorem independentSetToMaximumEdgeBiclique_noWitness_not_mem :
    independentSetToMaximumEdgeBiclique noWitnessIndependentSet ∉
      maximumEdgeBicliqueLanguage :=
  fun h ↦ noWitnessIndependentSet_not_mem ((independentSetToMaximumEdgeBiclique_mem_iff _).mp h)

end Computability
