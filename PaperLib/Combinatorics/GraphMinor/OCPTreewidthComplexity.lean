module

public import PaperLib.Combinatorics.GraphMinor.TameOCPTreewidth
public import PaperLib.Combinatorics.SignedGraph.SignedIncidence
public import PaperLib.Optimization.IntegerProgramming.DeltaModular
public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Computability.Complexity.BitChunkList

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

/-!
# Finite Encodings, Decision Languages, and Complexity Carriers for OCP Treewidth and Signed IPs

This module provides transparent, injective binary and unary bit-string encodings, finite graph and
optimization carriers, semantic predicates, decision languages, polynomial-time structural
extractors, and concrete 0-axiom witnesses connecting tame OCP treewidth, signed multigraphs, and
two-nonzero-per-row integer linear programs:

1. **Binary natural and integer encodings (`Computability.encodeNatBool`,
   `Computability.encodeIntBool`)**: least-significant-bit-first binary encodings on `ℕ` and `ℤ`
   with exact length bounds and injectivity theorems.
2. **Weighted graphs, OCP treewidth languages, and explicit decompositions
   (`SimpleGraph.FinVertexWeightedGraph`, `SimpleGraph.encodeFinGraphNatPair`,
   `SimpleGraph.ocpTreewidthLeLanguage`, `SimpleGraph.tameOCPTreewidthLeLanguage`,
   `SimpleGraph.FinOCPTreeDecomp`)**: finite vertex-weighted simple graphs with
   `IsMaxWeightedIndepMask`, `(FinGraph × ℕ)` decision languages for OCP and tame OCP treewidth,
   finite OCP tree decompositions `FinOCPTreeDecomp` with representation predicates and
   equivalence to language membership, and polynomial-time size/parameter extractors and slice
   reductions.
3. **Finite signed multigraphs (`SignedGraph.FinSignedGraph`, `SignedGraph.encodeFinSignedGraph`)**:
   finite-index signed multigraph carrier realizing `SignedGraph (Fin n) (Fin m)` together with an
   injective bit-chunked encoding and polynomial-time edge-count extractor.
4. **Finite signed integer programs (`Optimization.IntegerProgramming.FinSignedIPInstance`,
   `Optimization.IntegerProgramming.SignedIPOutcome`)**: integer linear programming instances with
   `IsFeasible`, `IsOptimal`, `IsUnbounded`, `IsInfeasible`, `HasOutcome`, `IsTwoNonzero`,
   `IsTotallyDeltaModular`, signed-incidence realization, injective encodings, and extractors.
5. **Concrete witnesses**: membership and separation witnesses for `ocpTreewidthLeLanguage` and
   `tameOCPTreewidthLeLanguage` on `cycleGraph 4` and `cycleGraph 3`, explicit positive and
   negative `FinOCPTreeDecomp` witnesses, a maximum weighted independent mask witness on
   `cycleGraph 3`, a non-balanced `FinSignedGraph` triangle witness, and concrete optimal,
   infeasible, and unbounded `FinSignedIPInstance` witnesses.
-/

public section

namespace Computability

section BinaryEncodings

/-- Least-significant-bit-first binary bit-list encoding of a natural number `n : ℕ`. -/
@[expose]
def encodeNatBool : ℕ → List Bool
  | 0 => []
  | n + 1 => decide ((n + 1) % 2 = 1) :: encodeNatBool ((n + 1) / 2)

/-- Definitional unfolding of `Computability.encodeNatBool`. -/
lemma encodeNatBool_def (n : ℕ) :
    encodeNatBool n =
      match n with
      | 0 => []
      | m + 1 => decide ((m + 1) % 2 = 1) :: encodeNatBool ((m + 1) / 2) := by
  cases n <;> rw [encodeNatBool]

@[simp, grind =]
lemma encodeNatBool_zero : encodeNatBool 0 = [] := by
  rw [encodeNatBool]

@[simp, grind =]
lemma encodeNatBool_succ (n : ℕ) :
    encodeNatBool (n + 1) = decide ((n + 1) % 2 = 1) :: encodeNatBool ((n + 1) / 2) := by
  rw [encodeNatBool]

/-- The binary bit-list length `(encodeNatBool n).length` is at most `n`. -/
theorem length_encodeNatBool_le (n : ℕ) : (encodeNatBool n).length ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [encodeNatBool_succ, List.length_cons]
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      have hle := ih ((m + 1) / 2) hdiv
      omega

/-- Injectivity of `Computability.encodeNatBool`. -/
theorem encodeNatBool_injective : Function.Injective encodeNatBool := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m h
    cases n with
    | zero =>
      cases m with
      | zero => rfl
      | succ m' => simp at h
    | succ n' =>
      cases m with
      | zero => simp at h
      | succ m' =>
        rw [encodeNatBool_succ, encodeNatBool_succ] at h
        obtain ⟨hbit, htail⟩ := List.cons.inj h
        have hdiv : (n' + 1) / 2 = (m' + 1) / 2 :=
          ih ((n' + 1) / 2) (Nat.div_lt_self (Nat.succ_pos n') (by decide)) htail
        have hmod : (n' + 1) % 2 = (m' + 1) % 2 := by
          rcases Nat.mod_two_eq_zero_or_one (n' + 1) with hn | hn <;>
            rcases Nat.mod_two_eq_zero_or_one (m' + 1) with hm | hm <;>
            simp [hn, hm] at hbit ⊢
        omega

/-- Sign-magnitude binary encoding of an integer `z : ℤ`, placing `decide (z < 0)` in front of
`encodeNatBool z.natAbs`. -/
@[expose]
def encodeIntBool (z : ℤ) : List Bool :=
  decide (z < 0) :: encodeNatBool z.natAbs

/-- Definitional unfolding of `Computability.encodeIntBool`. -/
lemma encodeIntBool_def (z : ℤ) :
    encodeIntBool z = decide (z < 0) :: encodeNatBool z.natAbs := by
  rfl

/-- Exact bit-length formula for `Computability.encodeIntBool`. -/
@[simp, grind =]
lemma length_encodeIntBool (z : ℤ) :
    (encodeIntBool z).length = (encodeNatBool z.natAbs).length + 1 := by
  rfl

/-- Upper bound on the bit-length of `Computability.encodeIntBool z`. -/
theorem length_encodeIntBool_le (z : ℤ) : (encodeIntBool z).length ≤ z.natAbs + 1 := by
  rw [length_encodeIntBool]
  exact Nat.add_le_add_right (length_encodeNatBool_le z.natAbs) 1

/-- Injectivity of `Computability.encodeIntBool`. -/
theorem encodeIntBool_injective : Function.Injective encodeIntBool := by
  intro z₁ z₂ h
  rw [encodeIntBool_def, encodeIntBool_def] at h
  obtain ⟨hsgn, habs⟩ := List.cons.inj h
  have hnat : z₁.natAbs = z₂.natAbs := encodeNatBool_injective habs
  have hlt : z₁ < 0 ↔ z₂ < 0 := by simpa using congrArg (· = true) hsgn
  omega

/-- Concrete bit-list evaluation witnesses for `encodeNatBool` and `encodeIntBool`. -/
theorem encodeNatIntBool_witness :
    encodeNatBool 0 = [] ∧ encodeNatBool 5 = [true, false, true] ∧
      encodeIntBool 0 = [false] ∧ encodeIntBool (-1) = [true, true] := by
  have h1 : encodeNatBool 1 = [true] := by
    rw [encodeNatBool_succ]
    change decide ((0 + 1) % 2 = 1) :: encodeNatBool 0 = [true]
    rw [encodeNatBool_zero]
    rfl
  have h2 : encodeNatBool 2 = [false, true] := by
    rw [encodeNatBool_succ]
    change decide ((1 + 1) % 2 = 1) :: encodeNatBool 1 = [false, true]
    rw [h1]
    rfl
  have h5 : encodeNatBool 5 = [true, false, true] := by
    rw [encodeNatBool_succ]
    change decide ((4 + 1) % 2 = 1) :: encodeNatBool 2 = [true, false, true]
    rw [h2]
    rfl
  refine ⟨encodeNatBool_zero, h5, ?_, ?_⟩
  · simp [encodeIntBool_def, encodeNatBool_zero]
  · simp [encodeIntBool_def]

end BinaryEncodings

end Computability

section PrivateEncodingHelpers

private lemma filterMap_left_encodeProdList {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ) (p : α × β) :
    (Computability.encodeProdList ea eb p).filterMap Sum.getLeft? = ea p.1 := by
  simp [Computability.encodeProdList_def, List.filterMap_append, List.filterMap_map,
    Function.comp_def]

private lemma filterMap_right_encodeProdList {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (eb : β → List βΓ) (p : α × β) :
    (Computability.encodeProdList ea eb p).filterMap Sum.getRight? = eb p.2 := by
  simp [Computability.encodeProdList_def, List.filterMap_append, List.filterMap_map,
    Function.comp_def]

private lemma encodeProdList_injective_of {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ}
    (ha : Function.Injective ea) (hb : Function.Injective eb) :
    Function.Injective (Computability.encodeProdList ea eb) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h1 := congrArg (List.filterMap Sum.getLeft?) h
  have h2 := congrArg (List.filterMap Sum.getRight?) h
  rw [filterMap_left_encodeProdList, filterMap_left_encodeProdList] at h1
  rw [filterMap_right_encodeProdList, filterMap_right_encodeProdList] at h2
  exact Prod.ext (ha h1) (hb h2)

private lemma unaryUnit_injective_local : Function.Injective Computability.unaryUnit := by
  intro a b h
  have hl := congrArg List.length h
  simpa [Computability.length_unaryUnit] using hl

private lemma map_finRange_eq_imp {α : Type*} {n : ℕ} {f g : Fin n → α}
    (h : (List.finRange n).map f = (List.finRange n).map g) (i : Fin n) : f i = g i := by
  have helem := congrArg (fun L : List α ↦ L[i.1]?) h
  simp only [List.getElem?_map,
    List.getElem?_eq_getElem (by simp [i.2] : i.1 < (List.finRange n).length),
    List.getElem_finRange, Option.map_some, Option.some.injEq] at helem
  exact helem

end PrivateEncodingHelpers

namespace SimpleGraph

open Computability Optimization.IntegerProgramming

section VertexWeightedGraph

/-- Finite simple graph on `Fin numVertices` equipped with integer vertex weights. -/
structure FinVertexWeightedGraph where
  /-- Number of vertices of the finite graph. -/
  numVertices : ℕ
  /-- Underlying simple graph on `Fin numVertices`. -/
  graph : SimpleGraph (Fin numVertices)
  /-- Integer weight assigned to each vertex. -/
  weight : Fin numVertices → ℤ

/-- Extensionality for `SimpleGraph.FinVertexWeightedGraph`. -/
@[ext] theorem FinVertexWeightedGraph.ext {x y : FinVertexWeightedGraph}
    (hn : x.numVertices = y.numVertices) (hg : HEq x.graph y.graph)
    (hw : HEq x.weight y.weight) : x = y := by
  cases x; cases y; simp only at hn hg hw; subst hn; cases hg; cases hw; rfl

/-- Forget vertex weights to obtain a `SimpleGraph.FinGraph`. -/
@[expose]
def FinVertexWeightedGraph.toFinGraph (I : FinVertexWeightedGraph) : FinGraph :=
  ⟨I.numVertices, I.graph⟩

lemma FinVertexWeightedGraph.toFinGraph_def (I : FinVertexWeightedGraph) :
    I.toFinGraph = ⟨I.numVertices, I.graph⟩ := by
  rfl

@[simp, grind =]
lemma FinVertexWeightedGraph.toFinGraph_fst (I : FinVertexWeightedGraph) :
    I.toFinGraph.1 = I.numVertices := by
  rfl

/-- Canonical bit-string encoding of `FinVertexWeightedGraph`, pairing `encodeFinGraph` with a
chunked list of binary vertex weights via `encodeBitChunks` and `encodeProdList`. -/
@[expose]
noncomputable def encodeFinVertexWeightedGraph (I : FinVertexWeightedGraph) :
    List (Bool ⊕ Bool) :=
  encodeProdList encodeFinGraph encodeBitChunks
    (I.toFinGraph, (List.finRange I.numVertices).map fun v ↦ encodeIntBool (I.weight v))

lemma encodeFinVertexWeightedGraph_def (I : FinVertexWeightedGraph) :
    encodeFinVertexWeightedGraph I =
      encodeProdList encodeFinGraph encodeBitChunks
        (I.toFinGraph, (List.finRange I.numVertices).map fun v ↦ encodeIntBool (I.weight v)) := by
  rfl

/-- Injectivity of `SimpleGraph.encodeFinVertexWeightedGraph`. -/
theorem encodeFinVertexWeightedGraph_injective :
    Function.Injective encodeFinVertexWeightedGraph := by
  rintro ⟨n₁, G₁, w₁⟩ ⟨n₂, G₂, w₂⟩ h
  have hp := encodeProdList_injective_of encodeFinGraph_injective encodeBitChunks_injective h
  obtain ⟨hg, hw⟩ := Prod.ext_iff.mp hp
  have hn : n₁ = n₂ := congrArg Sigma.fst hg
  subst hn
  have hG : G₁ = G₂ := eq_of_heq (Sigma.ext_iff.mp hg).2
  subst hG
  have hw' : w₁ = w₂ := funext fun v ↦
    encodeIntBool_injective (map_finRange_eq_imp hw v)
  subst hw'
  rfl

/-- Vertex subset `Finset (Fin I.numVertices)` selected by a Boolean vertex mask. -/
@[expose]
def FinVertexWeightedGraph.maskSet (I : FinVertexWeightedGraph)
    (mask : Fin I.numVertices → Bool) : Finset (Fin I.numVertices) :=
  Finset.univ.filter fun v ↦ mask v = true

lemma FinVertexWeightedGraph.maskSet_def (I : FinVertexWeightedGraph)
    (mask : Fin I.numVertices → Bool) :
    I.maskSet mask = Finset.univ.filter fun v ↦ mask v = true := by
  rfl

@[simp, grind =]
lemma FinVertexWeightedGraph.mem_maskSet_iff {I : FinVertexWeightedGraph}
    {mask : Fin I.numVertices → Bool} {v : Fin I.numVertices} :
    v ∈ I.maskSet mask ↔ mask v = true := by
  simp [maskSet]

/-- Predicate asserting that the Boolean mask `mask` selects a maximum weighted independent set
of `I`. -/
@[expose]
def FinVertexWeightedGraph.IsMaxWeightedIndepMask (I : FinVertexWeightedGraph)
    (mask : Fin I.numVertices → Bool) : Prop :=
  IsMaxWeightedIndepSet I.graph I.weight (I.maskSet mask)

lemma FinVertexWeightedGraph.isMaxWeightedIndepMask_def (I : FinVertexWeightedGraph)
    (mask : Fin I.numVertices → Bool) :
    I.IsMaxWeightedIndepMask mask = IsMaxWeightedIndepSet I.graph I.weight (I.maskSet mask) := by
  rfl

@[simp, grind =]
lemma FinVertexWeightedGraph.isMaxWeightedIndepMask_iff {I : FinVertexWeightedGraph}
    {mask : Fin I.numVertices → Bool} :
    I.IsMaxWeightedIndepMask mask ↔ IsMaxWeightedIndepSet I.graph I.weight (I.maskSet mask) := by
  rfl

theorem FinVertexWeightedGraph.IsMaxWeightedIndepMask.isIndepSet {I : FinVertexWeightedGraph}
    {mask : Fin I.numVertices → Bool} (h : I.IsMaxWeightedIndepMask mask) :
    I.graph.IsIndepSet (I.maskSet mask : Set (Fin I.numVertices)) :=
  h.1

theorem FinVertexWeightedGraph.IsMaxWeightedIndepMask.sum_le {I : FinVertexWeightedGraph}
    {mask : Fin I.numVertices → Bool} (h : I.IsMaxWeightedIndepMask mask)
    {T : Finset (Fin I.numVertices)} (hT : I.graph.IsIndepSet (T : Set (Fin I.numVertices))) :
    (∑ v ∈ T, I.weight v) ≤ ∑ v ∈ I.maskSet mask, I.weight v :=
  h.2 T hT

/-- Every `FinVertexWeightedGraph` admits a maximum weighted independent set mask. -/
theorem FinVertexWeightedGraph.exists_isMaxWeightedIndepMask (I : FinVertexWeightedGraph) :
    ∃ mask : Fin I.numVertices → Bool, I.IsMaxWeightedIndepMask mask := by
  obtain ⟨S, hS⟩ := exists_isMaxWeightedIndepSet I.graph I.weight
  refine ⟨fun v ↦ decide (v ∈ S), ?_⟩
  have hmask : I.maskSet (fun v ↦ decide (v ∈ S)) = S := by
    ext v; simp
  rwa [FinVertexWeightedGraph.isMaxWeightedIndepMask_iff, hmask]

end VertexWeightedGraph

section OCPTreewidthLanguagesAndDecomps

/-- Canonical encoding of `(FinGraph × ℕ)` pairing row-major adjacency encoding with unary `k`. -/
@[expose]
noncomputable def encodeFinGraphNatPair : FinGraph × ℕ → List (Bool ⊕ Unit) :=
  encodeProdList encodeFinGraph unaryUnit

lemma encodeFinGraphNatPair_def (p : FinGraph × ℕ) :
    encodeFinGraphNatPair p = encodeProdList encodeFinGraph unaryUnit p := by
  rfl

@[simp, grind =]
lemma encodeFinGraphNatPair_apply (I : FinGraph) (k : ℕ) :
    encodeFinGraphNatPair (I, k) = encodeProdList encodeFinGraph unaryUnit (I, k) := by
  rfl

@[simp, grind =]
lemma length_encodeFinGraphNatPair (p : FinGraph × ℕ) :
    (encodeFinGraphNatPair p).length = p.1.1 * p.1.1 + p.2 := by
  simp [encodeFinGraphNatPair]

/-- Injectivity of `SimpleGraph.encodeFinGraphNatPair`. -/
theorem encodeFinGraphNatPair_injective : Function.Injective encodeFinGraphNatPair :=
  encodeProdList_injective_of encodeFinGraph_injective unaryUnit_injective_local

/-- Decision language of `(I, k) : FinGraph × ℕ` such that `I.2` has OCP treewidth at most `k`.
-/
@[expose]
def ocpTreewidthLeLanguage : Set (FinGraph × ℕ) :=
  {p : FinGraph × ℕ | p.1.2.HasOCPTreewidthLe p.2}

lemma ocpTreewidthLeLanguage_def :
    ocpTreewidthLeLanguage = {p : FinGraph × ℕ | p.1.2.HasOCPTreewidthLe p.2} := by
  rfl

@[simp, grind =]
lemma mem_ocpTreewidthLeLanguage_iff {p : FinGraph × ℕ} :
    p ∈ ocpTreewidthLeLanguage ↔ p.1.2.HasOCPTreewidthLe p.2 := by
  rfl

theorem ocpTreewidthLeLanguage_mono_k {I : FinGraph} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : (I, k₁) ∈ ocpTreewidthLeLanguage) : (I, k₂) ∈ ocpTreewidthLeLanguage :=
  h.mono hk

/-- Decision language of `(I, k) : FinGraph × ℕ` such that `I.2` has tame OCP treewidth at most
`k`. -/
@[expose]
def tameOCPTreewidthLeLanguage : Set (FinGraph × ℕ) :=
  {p : FinGraph × ℕ | p.1.2.HasTameOCPTreewidthLe p.2}

lemma tameOCPTreewidthLeLanguage_def :
    tameOCPTreewidthLeLanguage = {p : FinGraph × ℕ | p.1.2.HasTameOCPTreewidthLe p.2} := by
  rfl

@[simp, grind =]
lemma mem_tameOCPTreewidthLeLanguage_iff {p : FinGraph × ℕ} :
    p ∈ tameOCPTreewidthLeLanguage ↔ p.1.2.HasTameOCPTreewidthLe p.2 := by
  rfl

theorem tameOCPTreewidthLeLanguage_subset_ocpTreewidthLeLanguage :
    tameOCPTreewidthLeLanguage ⊆ ocpTreewidthLeLanguage :=
  fun _ h ↦ h.hasOCPTreewidthLe

/-- Finite witness carrier for an OCP tree decomposition on `Fin numTreeNodes` of a graph on
`Fin numGraphVertices`. -/
structure FinOCPTreeDecomp where
  /-- Number of vertices of the decomposed finite graph. -/
  numGraphVertices : ℕ
  /-- Number of nodes in the decomposition index tree. -/
  numTreeNodes : ℕ
  /-- Underlying index graph on `Fin numTreeNodes`. -/
  tree : SimpleGraph (Fin numTreeNodes)
  /-- Boolean membership indicator for bags `β t`. -/
  bag : Fin numTreeNodes → Fin numGraphVertices → Bool
  /-- Boolean membership indicator for apex sets `α t`. -/
  apex : Fin numTreeNodes → Fin numGraphVertices → Bool

/-- Extensionality for `SimpleGraph.FinOCPTreeDecomp`. -/
@[ext] theorem FinOCPTreeDecomp.ext {x y : FinOCPTreeDecomp}
    (hg : x.numGraphVertices = y.numGraphVertices) (ht : x.numTreeNodes = y.numTreeNodes)
    (hT : HEq x.tree y.tree) (hb : HEq x.bag y.bag) (ha : HEq x.apex y.apex) : x = y := by
  cases x; cases y; simp only at hg ht hT hb ha
  subst hg; subst ht; cases hT; cases hb; cases ha; rfl

/-- Bag set at tree node `t` induced by `D.bag t`. -/
@[expose]
def FinOCPTreeDecomp.bagSet (D : FinOCPTreeDecomp) (t : Fin D.numTreeNodes) :
    Set (Fin D.numGraphVertices) :=
  {v : Fin D.numGraphVertices | D.bag t v = true}

/-- Apex set at tree node `t` induced by `D.apex t`. -/
@[expose]
def FinOCPTreeDecomp.apexSet (D : FinOCPTreeDecomp) (t : Fin D.numTreeNodes) :
    Set (Fin D.numGraphVertices) :=
  {v : Fin D.numGraphVertices | D.apex t v = true}

@[simp, grind =]
lemma FinOCPTreeDecomp.mem_bagSet_iff {D : FinOCPTreeDecomp} {t : Fin D.numTreeNodes}
    {v : Fin D.numGraphVertices} : v ∈ D.bagSet t ↔ D.bag t v = true := by
  rfl

@[simp, grind =]
lemma FinOCPTreeDecomp.mem_apexSet_iff {D : FinOCPTreeDecomp} {t : Fin D.numTreeNodes}
    {v : Fin D.numGraphVertices} : v ∈ D.apexSet t ↔ D.apex t v = true := by
  rfl

/-- Canonical bit-string encoding of `D : FinOCPTreeDecomp` combining `encodeFinGraph` for the
index tree, `encodeNatBool` for `numGraphVertices`, and `encodeBitChunks` for bag/apex tables. -/
@[expose]
noncomputable def encodeFinOCPTreeDecomp (D : FinOCPTreeDecomp) :
    List ((Bool ⊕ Bool) ⊕ (Bool ⊕ Bool)) :=
  encodeProdList
    (encodeProdList encodeFinGraph encodeNatBool)
    (encodeProdList encodeBitChunks encodeBitChunks)
    ((⟨D.numTreeNodes, D.tree⟩, D.numGraphVertices),
      ((List.finRange D.numTreeNodes).map fun t ↦ (List.finRange D.numGraphVertices).map (D.bag t),
       (List.finRange D.numTreeNodes).map fun t ↦
         (List.finRange D.numGraphVertices).map (D.apex t)))

lemma encodeFinOCPTreeDecomp_def (D : FinOCPTreeDecomp) :
    encodeFinOCPTreeDecomp D =
      encodeProdList
        (encodeProdList encodeFinGraph encodeNatBool)
        (encodeProdList encodeBitChunks encodeBitChunks)
        ((⟨D.numTreeNodes, D.tree⟩, D.numGraphVertices),
          ((List.finRange D.numTreeNodes).map
              (fun t ↦ (List.finRange D.numGraphVertices).map (D.bag t)),
           (List.finRange D.numTreeNodes).map
              (fun t ↦ (List.finRange D.numGraphVertices).map (D.apex t)))) := by
  rfl

/-- Injectivity of `SimpleGraph.encodeFinOCPTreeDecomp`. -/
theorem encodeFinOCPTreeDecomp_injective : Function.Injective encodeFinOCPTreeDecomp := by
  rintro ⟨ng₁, nt₁, T₁, b₁, a₁⟩ ⟨ng₂, nt₂, T₂, b₂, a₂⟩ h
  have hp := encodeProdList_injective_of
    (encodeProdList_injective_of encodeFinGraph_injective encodeNatBool_injective)
    (encodeProdList_injective_of encodeBitChunks_injective encodeBitChunks_injective) h
  obtain ⟨hleft, hright⟩ := Prod.ext_iff.mp hp
  obtain ⟨hTree, hng⟩ := Prod.ext_iff.mp hleft
  have hnt : nt₁ = nt₂ := congrArg Sigma.fst hTree
  subst hng; subst hnt
  have hT : T₁ = T₂ := eq_of_heq (Sigma.ext_iff.mp hTree).2
  subst hT
  obtain ⟨hbag, hapex⟩ := Prod.ext_iff.mp hright
  have hb : b₁ = b₂ := funext fun t ↦ funext fun v ↦
    map_finRange_eq_imp (map_finRange_eq_imp hbag t) v
  have ha : a₁ = a₂ := funext fun t ↦ funext fun v ↦
    map_finRange_eq_imp (map_finRange_eq_imp hapex t) v
  subst hb; subst ha
  rfl

/-- Predicate asserting that `D` represents an OCP tree decomposition of `I : FinGraph`. -/
@[expose]
def FinOCPTreeDecomp.IsOCPDecompOf (D : FinOCPTreeDecomp) (I : FinGraph) : Prop :=
  ∃ h : D.numGraphVertices = I.1,
    I.2.IsOCPTreeDecomposition D.tree
      (fun t ↦ {v : Fin I.1 | D.bag t (Fin.cast h.symm v) = true})
      (fun t ↦ {v : Fin I.1 | D.apex t (Fin.cast h.symm v) = true})

lemma FinOCPTreeDecomp.isOCPDecompOf_def (D : FinOCPTreeDecomp) (I : FinGraph) :
    D.IsOCPDecompOf I =
      (∃ h : D.numGraphVertices = I.1,
        I.2.IsOCPTreeDecomposition D.tree
          (fun t ↦ {v : Fin I.1 | D.bag t (Fin.cast h.symm v) = true})
          (fun t ↦ {v : Fin I.1 | D.apex t (Fin.cast h.symm v) = true})) := by
  rfl

@[simp, grind =]
lemma FinOCPTreeDecomp.isOCPDecompOf_iff {D : FinOCPTreeDecomp} {I : FinGraph} :
    D.IsOCPDecompOf I ↔
      ∃ h : D.numGraphVertices = I.1,
        I.2.IsOCPTreeDecomposition D.tree
          (fun t ↦ {v : Fin I.1 | D.bag t (Fin.cast h.symm v) = true})
          (fun t ↦ {v : Fin I.1 | D.apex t (Fin.cast h.symm v) = true}) := by
  rfl

theorem FinOCPTreeDecomp.isOCPDecompOf_mk_iff (D : FinOCPTreeDecomp)
    (G : SimpleGraph (Fin D.numGraphVertices)) :
    D.IsOCPDecompOf ⟨D.numGraphVertices, G⟩ ↔
      G.IsOCPTreeDecomposition D.tree D.bagSet D.apexSet :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩

/-- Predicate asserting that `D` represents an OCP tree decomposition of `I` of width `≤ k`. -/
@[expose]
def FinOCPTreeDecomp.IsOCPDecompOfWidthLe (D : FinOCPTreeDecomp) (I : FinGraph) (k : ℕ) :
    Prop :=
  ∃ h : D.numGraphVertices = I.1,
    I.2.IsOCPTreeDecompositionOfWidthLe D.tree
      (fun t ↦ {v : Fin I.1 | D.bag t (Fin.cast h.symm v) = true})
      (fun t ↦ {v : Fin I.1 | D.apex t (Fin.cast h.symm v) = true}) k

lemma FinOCPTreeDecomp.isOCPDecompOfWidthLe_def (D : FinOCPTreeDecomp) (I : FinGraph) (k : ℕ) :
    D.IsOCPDecompOfWidthLe I k =
      (∃ h : D.numGraphVertices = I.1,
        I.2.IsOCPTreeDecompositionOfWidthLe D.tree
          (fun t ↦ {v : Fin I.1 | D.bag t (Fin.cast h.symm v) = true})
          (fun t ↦ {v : Fin I.1 | D.apex t (Fin.cast h.symm v) = true}) k) := by
  rfl

@[simp, grind =]
lemma FinOCPTreeDecomp.isOCPDecompOfWidthLe_iff {D : FinOCPTreeDecomp} {I : FinGraph} {k : ℕ} :
    D.IsOCPDecompOfWidthLe I k ↔
      ∃ h : D.numGraphVertices = I.1,
        I.2.IsOCPTreeDecompositionOfWidthLe D.tree
          (fun t ↦ {v : Fin I.1 | D.bag t (Fin.cast h.symm v) = true})
          (fun t ↦ {v : Fin I.1 | D.apex t (Fin.cast h.symm v) = true}) k := by
  rfl

theorem FinOCPTreeDecomp.IsOCPDecompOfWidthLe.isOCPDecompOf {D : FinOCPTreeDecomp} {I : FinGraph}
    {k : ℕ} (h : D.IsOCPDecompOfWidthLe I k) : D.IsOCPDecompOf I :=
  let ⟨heq, hD⟩ := h
  ⟨heq, hD.isOCPTreeDecomposition⟩

/-- Predicate asserting that `D` represents a tame OCP tree decomposition of `I` of width
`≤ k`. -/
@[expose]
def FinOCPTreeDecomp.IsTameOCPDecompOfWidthLe (D : FinOCPTreeDecomp) (I : FinGraph) (k : ℕ) :
    Prop :=
  ∃ h : D.numGraphVertices = I.1,
    I.2.IsTameOCPTreeDecompositionOfWidthLe D.tree
      (fun t ↦ {v : Fin I.1 | D.bag t (Fin.cast h.symm v) = true})
      (fun t ↦ {v : Fin I.1 | D.apex t (Fin.cast h.symm v) = true}) k

lemma FinOCPTreeDecomp.isTameOCPDecompOfWidthLe_def (D : FinOCPTreeDecomp) (I : FinGraph)
    (k : ℕ) :
    D.IsTameOCPDecompOfWidthLe I k =
      (∃ h : D.numGraphVertices = I.1,
        I.2.IsTameOCPTreeDecompositionOfWidthLe D.tree
          (fun t ↦ {v : Fin I.1 | D.bag t (Fin.cast h.symm v) = true})
          (fun t ↦ {v : Fin I.1 | D.apex t (Fin.cast h.symm v) = true}) k) := by
  rfl

@[simp, grind =]
lemma FinOCPTreeDecomp.isTameOCPDecompOfWidthLe_iff {D : FinOCPTreeDecomp} {I : FinGraph}
    {k : ℕ} :
    D.IsTameOCPDecompOfWidthLe I k ↔
      ∃ h : D.numGraphVertices = I.1,
        I.2.IsTameOCPTreeDecompositionOfWidthLe D.tree
          (fun t ↦ {v : Fin I.1 | D.bag t (Fin.cast h.symm v) = true})
          (fun t ↦ {v : Fin I.1 | D.apex t (Fin.cast h.symm v) = true}) k := by
  rfl

theorem FinOCPTreeDecomp.IsTameOCPDecompOfWidthLe.isOCPDecompOfWidthLe {D : FinOCPTreeDecomp}
    {I : FinGraph} {k : ℕ} (h : D.IsTameOCPDecompOfWidthLe I k) : D.IsOCPDecompOfWidthLe I k :=
  let ⟨heq, hD⟩ := h
  ⟨heq, hD.isOCPTreeDecompositionOfWidthLe⟩

/-- Characterization of `ocpTreewidthLeLanguage` via existence of an OCP tree decomposition
carrier `FinOCPTreeDecomp`. -/
theorem mem_ocpTreewidthLeLanguage_iff_exists_isOCPDecompOfWidthLe {I : FinGraph} {k : ℕ} :
    (I, k) ∈ ocpTreewidthLeLanguage ↔ ∃ D : FinOCPTreeDecomp, D.IsOCPDecompOfWidthLe I k := by
  classical
  refine ⟨fun ⟨n, T, β, α, hD⟩ ↦ ?_, fun ⟨D, h, hD⟩ ↦ ⟨D.numTreeNodes, D.tree, _, _, hD⟩⟩
  refine ⟨⟨I.1, n, T, fun t v ↦ decide (v ∈ β t), fun t v ↦ decide (v ∈ α t)⟩, rfl, ?_⟩
  simpa using hD

/-- Characterization of `tameOCPTreewidthLeLanguage` via existence of a tame OCP tree
decomposition carrier `FinOCPTreeDecomp`. -/
theorem mem_tameOCPTreewidthLeLanguage_iff_exists_isTameOCPDecompOfWidthLe
    {I : FinGraph} {k : ℕ} :
    (I, k) ∈ tameOCPTreewidthLeLanguage ↔
      ∃ D : FinOCPTreeDecomp, D.IsTameOCPDecompOfWidthLe I k := by
  classical
  rw [mem_tameOCPTreewidthLeLanguage_iff, hasTameOCPTreewidthLe_iff]
  refine ⟨fun ⟨n, T, β, α, hD⟩ ↦ ?_, fun ⟨D, h, hD⟩ ↦ ⟨D.numTreeNodes, D.tree, _, _, hD⟩⟩
  refine ⟨⟨I.1, n, T, fun t v ↦ decide (v ∈ β t), fun t v ↦ decide (v ∈ α t)⟩, rfl, ?_⟩
  simpa using hD

end OCPTreewidthLanguagesAndDecomps

section PolyTimeExtractors

/-- Computing the vertex count `I.1` of a `FinGraph` from `encodeFinGraph` in polynomial time. -/
theorem computableInPolyTime_numVertices_finGraph :
    ComputableInPolyTime encodeFinGraph unaryUnit (fun I : FinGraph ↦ I.1) := by
  have hlen := computableInPolyTime_length encodeFinGraph
  have hsqrt := hlen.comp computableInPolyTime_isqrt_unary
  refine hsqrt.of_eq fun I ↦ ?_
  dsimp only [Function.comp_def]
  rw [length_encodeFinGraph, Nat.sqrt_eq]

/-- Projecting `FinVertexWeightedGraph` to `FinGraph` is polynomial-time computable. -/
theorem computableInPolyTime_toFinGraph_weighted :
    ComputableInPolyTime encodeFinVertexWeightedGraph encodeFinGraph
      FinVertexWeightedGraph.toFinGraph := by
  refine ComputableInPolyTime.reencode
    (g := List.filterMap Sum.getLeft?)
    (computableInPolyTime_filterMap Sum.getLeft?) fun I ↦ ?_
  rw [encodeFinVertexWeightedGraph_def, filterMap_left_encodeProdList]

/-- Extracting `numVertices` from `FinVertexWeightedGraph` is polynomial-time computable. -/
theorem computableInPolyTime_numVertices_weighted :
    ComputableInPolyTime encodeFinVertexWeightedGraph unaryUnit
      FinVertexWeightedGraph.numVertices :=
  (computableInPolyTime_toFinGraph_weighted.comp computableInPolyTime_numVertices_finGraph).of_eq
    fun _ ↦ rfl

/-- Extracting the threshold parameter `k` from `(I, k) : FinGraph × ℕ` is polynomial-time
computable. -/
theorem computableInPolyTime_param_finGraphNatPair :
    ComputableInPolyTime encodeFinGraphNatPair unaryUnit Prod.snd :=
  computableInPolyTime_snd encodeFinGraph unaryUnit

/-- Every fixed-parameter slice `{I : FinGraph | I.2.HasOCPTreewidthLe k}` reduces in polynomial
time to `ocpTreewidthLeLanguage`. -/
theorem polyTimeManyOneReducible_ocpTreewidthSlice (k : ℕ) :
    PolyTimeManyOneReducible encodeFinGraph encodeFinGraphNatPair
      {I : FinGraph | I.2.HasOCPTreewidthLe k} ocpTreewidthLeLanguage := by
  rw [polyTimeManyOneReducible_iff]
  refine ⟨fun I ↦ (I, k), ?_, fun _ ↦ Iff.rfl⟩
  exact (computableInPolyTime_id encodeFinGraph).prodMk
    (computableInPolyTime_const encodeFinGraph unaryUnit k)

end PolyTimeExtractors

end SimpleGraph

namespace SignedGraph

open Computability
open scoped Graph

section FinSignedGraphSection

/-- Finite signed multigraph carrier on `Fin numVertices` and `Fin numEdges` with explicit
endpoint maps `src`, `dst` and edge signs `sign`. -/
structure FinSignedGraph where
  /-- Number of vertices. -/
  numVertices : ℕ
  /-- Number of edges. -/
  numEdges : ℕ
  /-- First endpoint of each edge. -/
  src : Fin numEdges → Fin numVertices
  /-- Second endpoint of each edge. -/
  dst : Fin numEdges → Fin numVertices
  /-- Sign assigned to each edge. -/
  sign : Fin numEdges → Graph.Sign

/-- Extensionality for `SignedGraph.FinSignedGraph`. -/
@[ext] theorem FinSignedGraph.ext {x y : FinSignedGraph}
    (hv : x.numVertices = y.numVertices) (he : x.numEdges = y.numEdges)
    (hs : HEq x.src y.src) (hd : HEq x.dst y.dst) (hg : HEq x.sign y.sign) : x = y := by
  cases x; cases y; simp only at hv he hs hd hg
  subst hv; subst he; cases hs; cases hd; cases hg; rfl

/-- Realize a `FinSignedGraph` as a `SignedGraph (Fin S.numVertices) (Fin S.numEdges)`. -/
@[expose]
def FinSignedGraph.toSignedGraph (S : FinSignedGraph) :
    SignedGraph (Fin S.numVertices) (Fin S.numEdges) where
  graph :=
    { vertexSet := Set.univ
      edgeSet := Set.univ
      IsLink e u v := (S.src e = u ∧ S.dst e = v) ∨ (S.src e = v ∧ S.dst e = u)
      isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
      eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
        rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases h₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      edge_mem_iff_exists_isLink e :=
        ⟨fun _ ↦ ⟨S.src e, S.dst e, .inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
      left_mem_of_isLink _ _ _ _ := trivial }
  sign := S.sign

@[simp] lemma FinSignedGraph.toSignedGraph_vertexSet (S : FinSignedGraph) :
    V(S.toSignedGraph.graph) = Set.univ := rfl

@[simp] lemma FinSignedGraph.toSignedGraph_edgeSet (S : FinSignedGraph) :
    E(S.toSignedGraph.graph) = Set.univ := rfl

@[simp] lemma FinSignedGraph.toSignedGraph_isLink (S : FinSignedGraph)
    (e : Fin S.numEdges) (u v : Fin S.numVertices) :
    S.toSignedGraph.graph.IsLink e u v ↔
      (S.src e = u ∧ S.dst e = v) ∨ (S.src e = v ∧ S.dst e = u) := Iff.rfl

@[simp] lemma FinSignedGraph.toSignedGraph_sign (S : FinSignedGraph) (e : Fin S.numEdges) :
    S.toSignedGraph.sign e = S.sign e := rfl

/-- Canonical bit-string encoding of `S : FinSignedGraph` using `encodeProdList`,
`encodeNatBool`, and `encodeBitChunks`. -/
@[expose]
def encodeFinSignedGraph (S : FinSignedGraph) : List ((Bool ⊕ Bool) ⊕ Bool) :=
  encodeProdList (encodeProdList encodeNatBool encodeNatBool) encodeBitChunks
    ((S.numVertices, S.numEdges),
      (List.finRange S.numEdges).map fun e ↦
        (match S.sign e with | .pos => true | .neg => false) ::
          encodeBitChunks [encodeNatBool (S.src e).1, encodeNatBool (S.dst e).1])

lemma encodeFinSignedGraph_def (S : FinSignedGraph) :
    encodeFinSignedGraph S =
      encodeProdList (encodeProdList encodeNatBool encodeNatBool) encodeBitChunks
        ((S.numVertices, S.numEdges),
          (List.finRange S.numEdges).map fun e ↦
            (match S.sign e with | .pos => true | .neg => false) ::
              encodeBitChunks [encodeNatBool (S.src e).1, encodeNatBool (S.dst e).1]) := by
  rfl

/-- Injectivity of `SignedGraph.encodeFinSignedGraph`. -/
theorem encodeFinSignedGraph_injective : Function.Injective encodeFinSignedGraph := by
  rintro ⟨v₁, e₁, s₁, d₁, g₁⟩ ⟨v₂, e₂, s₂, d₂, g₂⟩ h
  have hp := encodeProdList_injective_of
    (encodeProdList_injective_of encodeNatBool_injective encodeNatBool_injective)
    encodeBitChunks_injective h
  obtain ⟨hdims, he⟩ := Prod.ext_iff.mp hp
  obtain ⟨hv, hne⟩ := Prod.ext_iff.mp hdims
  subst hv; subst hne
  have hg : g₁ = g₂ := funext fun e ↦ by
    have hrow := map_finRange_eq_imp he e
    have hsgn := (List.cons.inj hrow).1
    cases h1 : g₁ e <;> cases h2 : g₂ e <;> simp [h1, h2] at hsgn ⊢
  have hs : s₁ = s₂ := funext fun e ↦ by
    have hrow := map_finRange_eq_imp he e
    have hchunks := encodeBitChunks_injective (List.cons.inj hrow).2
    have hsval := encodeNatBool_injective (List.cons.inj hchunks).1
    exact Fin.ext hsval
  have hd : d₁ = d₂ := funext fun e ↦ by
    have hrow := map_finRange_eq_imp he e
    have hchunks := encodeBitChunks_injective (List.cons.inj hrow).2
    have hdval := encodeNatBool_injective (List.cons.inj (List.cons.inj hchunks).2).1
    exact Fin.ext hdval
  subst hg; subst hs; subst hd
  rfl

/-- Extracting the edge count `S.numEdges` from `encodeFinSignedGraph` in polynomial time. -/
theorem computableInPolyTime_numEdges_finSignedGraph :
    ComputableInPolyTime encodeFinSignedGraph unaryUnit FinSignedGraph.numEdges := by
  let f : FinSignedGraph → List (List Bool) := fun S ↦
    (List.finRange S.numEdges).map fun e ↦
      (match S.sign e with | .pos => true | .neg => false) ::
        encodeBitChunks [encodeNatBool (S.src e).1, encodeNatBool (S.dst e).1]
  have hf : ComputableInPolyTime encodeFinSignedGraph encodeBitChunks f :=
    ComputableInPolyTime.reencode (g := List.filterMap Sum.getRight?)
      (computableInPolyTime_filterMap Sum.getRight?) fun S ↦ by
        rw [encodeFinSignedGraph_def, filterMap_right_encodeProdList]
  exact (hf.comp computableInPolyTime_bitChunks_length).of_eq fun S ↦ by
    simp [f]

end FinSignedGraphSection

end SignedGraph

namespace Optimization.IntegerProgramming

open Computability
open scoped Matrix

section FinSignedIPSection

/-- Outcome of a finite integer linear programming problem: infeasible, unbounded, or optimal
with an integer optimal objective value `optValue`. -/
inductive SignedIPOutcome : Type
  | infeasible
  | unbounded
  | optimal (optValue : ℤ)
  deriving DecidableEq

/-- Canonical bit-string encoding of `SignedIPOutcome`. -/
@[expose]
def encodeSignedIPOutcome : SignedIPOutcome → List Bool
  | .infeasible => [false, false]
  | .unbounded => [false, true]
  | .optimal v => true :: encodeIntBool v

lemma encodeSignedIPOutcome_def (out : SignedIPOutcome) :
    encodeSignedIPOutcome out =
      match out with
      | .infeasible => [false, false]
      | .unbounded => [false, true]
      | .optimal v => true :: encodeIntBool v := by
  cases out <;> rfl

/-- Injectivity of `Optimization.IntegerProgramming.encodeSignedIPOutcome`. -/
theorem encodeSignedIPOutcome_injective : Function.Injective encodeSignedIPOutcome := by
  intro o₁ o₂ h
  cases o₁ <;> cases o₂ <;> simp only [encodeSignedIPOutcome] at h
  · rfl
  · cases h
  · cases h
  · cases h
  · rfl
  · cases h
  · cases h
  · cases h
  · simp only [List.cons.injEq, true_and] at h
    exact congrArg SignedIPOutcome.optimal (encodeIntBool_injective h)

/-- Finite signed integer linear programming instance `max objective ⬝ᵥ x` subject to
`matrix *ᵥ x ≤ rhs`, `x : Fin numVars → ℤ`. -/
structure FinSignedIPInstance where
  /-- Number of linear inequality constraints. -/
  numConstraints : ℕ
  /-- Number of integer decision variables. -/
  numVars : ℕ
  /-- Integer constraint matrix `A : Matrix (Fin numConstraints) (Fin numVars) ℤ`. -/
  matrix : Matrix (Fin numConstraints) (Fin numVars) ℤ
  /-- Right-hand side vector `b : Fin numConstraints → ℤ`. -/
  rhs : Fin numConstraints → ℤ
  /-- Objective vector `w : Fin numVars → ℤ`. -/
  objective : Fin numVars → ℤ

/-- Extensionality for `Optimization.IntegerProgramming.FinSignedIPInstance`. -/
@[ext] theorem FinSignedIPInstance.ext {x y : FinSignedIPInstance}
    (hm : x.numConstraints = y.numConstraints) (hn : x.numVars = y.numVars)
    (hA : HEq x.matrix y.matrix) (hb : HEq x.rhs y.rhs) (hw : HEq x.objective y.objective) :
    x = y := by
  cases x; cases y; simp only at hm hn hA hb hw
  subst hm; subst hn; cases hA; cases hb; cases hw; rfl

/-- Canonical bit-string encoding of `I : FinSignedIPInstance` using `encodeProdList`,
`encodeNatBool`, `encodeIntBool`, and `encodeBitChunks`. -/
@[expose]
def encodeFinSignedIPInstance (I : FinSignedIPInstance) :
    List ((Bool ⊕ Bool) ⊕ (Bool ⊕ Bool)) :=
  encodeProdList
    (encodeProdList encodeNatBool encodeNatBool)
    (encodeProdList encodeBitChunks encodeBitChunks)
    ((I.numConstraints, I.numVars),
      ((List.finRange I.numConstraints).map fun i ↦
          encodeBitChunks (encodeIntBool (I.rhs i) ::
            (List.finRange I.numVars).map fun j ↦ encodeIntBool (I.matrix i j)),
       (List.finRange I.numVars).map fun j ↦ encodeIntBool (I.objective j)))

lemma encodeFinSignedIPInstance_def (I : FinSignedIPInstance) :
    encodeFinSignedIPInstance I =
      encodeProdList
        (encodeProdList encodeNatBool encodeNatBool)
        (encodeProdList encodeBitChunks encodeBitChunks)
        ((I.numConstraints, I.numVars),
          ((List.finRange I.numConstraints).map fun i ↦
              encodeBitChunks (encodeIntBool (I.rhs i) ::
                (List.finRange I.numVars).map fun j ↦ encodeIntBool (I.matrix i j)),
           (List.finRange I.numVars).map fun j ↦ encodeIntBool (I.objective j))) := by
  rfl

/-- Injectivity of `Optimization.IntegerProgramming.encodeFinSignedIPInstance`. -/
theorem encodeFinSignedIPInstance_injective : Function.Injective encodeFinSignedIPInstance := by
  rintro ⟨m₁, n₁, A₁, b₁, w₁⟩ ⟨m₂, n₂, A₂, b₂, w₂⟩ h
  have hp := encodeProdList_injective_of
    (encodeProdList_injective_of encodeNatBool_injective encodeNatBool_injective)
    (encodeProdList_injective_of encodeBitChunks_injective encodeBitChunks_injective) h
  obtain ⟨hdims, hdata⟩ := Prod.ext_iff.mp hp
  obtain ⟨hm, hn⟩ := Prod.ext_iff.mp hdims
  subst hm; subst hn
  obtain ⟨hrows, hobj⟩ := Prod.ext_iff.mp hdata
  have hw : w₁ = w₂ := funext fun j ↦ encodeIntBool_injective (map_finRange_eq_imp hobj j)
  have hb : b₁ = b₂ := funext fun i ↦ by
    have hri := encodeBitChunks_injective (map_finRange_eq_imp hrows i)
    exact encodeIntBool_injective (List.cons.inj hri).1
  have hA : A₁ = A₂ := by
    ext i j
    have hri := encodeBitChunks_injective (map_finRange_eq_imp hrows i)
    have hmat := (List.cons.inj hri).2
    exact encodeIntBool_injective (map_finRange_eq_imp hmat j)
  subst hw; subst hb; subst hA
  rfl

/-- Feasibility of an integer vector `x : Fin I.numVars → ℤ` for `I : FinSignedIPInstance`. -/
@[expose]
def FinSignedIPInstance.IsFeasible (I : FinSignedIPInstance) (x : Fin I.numVars → ℤ) : Prop :=
  IsIntegerProgramFeasible I.matrix I.rhs x

lemma FinSignedIPInstance.isFeasible_def (I : FinSignedIPInstance) (x : Fin I.numVars → ℤ) :
    I.IsFeasible x = IsIntegerProgramFeasible I.matrix I.rhs x := by
  rfl

@[simp, grind =]
lemma FinSignedIPInstance.isFeasible_iff {I : FinSignedIPInstance} {x : Fin I.numVars → ℤ} :
    I.IsFeasible x ↔ IsIntegerProgramFeasible I.matrix I.rhs x := by
  rfl

/-- Optimality of an integer vector `x : Fin I.numVars → ℤ` for `I : FinSignedIPInstance`. -/
@[expose]
def FinSignedIPInstance.IsOptimal (I : FinSignedIPInstance) (x : Fin I.numVars → ℤ) : Prop :=
  IsIntegerProgramOptimum I.matrix I.rhs I.objective x

lemma FinSignedIPInstance.isOptimal_def (I : FinSignedIPInstance) (x : Fin I.numVars → ℤ) :
    I.IsOptimal x = IsIntegerProgramOptimum I.matrix I.rhs I.objective x := by
  rfl

@[simp, grind =]
lemma FinSignedIPInstance.isOptimal_iff {I : FinSignedIPInstance} {x : Fin I.numVars → ℤ} :
    I.IsOptimal x ↔ IsIntegerProgramOptimum I.matrix I.rhs I.objective x := by
  rfl

theorem FinSignedIPInstance.IsOptimal.isFeasible {I : FinSignedIPInstance}
    {x : Fin I.numVars → ℤ} (h : I.IsOptimal x) : I.IsFeasible x :=
  h.1

theorem FinSignedIPInstance.IsOptimal.le_dotProduct {I : FinSignedIPInstance}
    {x y : Fin I.numVars → ℤ} (h : I.IsOptimal x) (hy : I.IsFeasible y) :
    I.objective ⬝ᵥ y ≤ I.objective ⬝ᵥ x :=
  h.2 y hy

theorem FinSignedIPInstance.IsOptimal.dotProduct_eq {I : FinSignedIPInstance}
    {x y : Fin I.numVars → ℤ} (hx : I.IsOptimal x) (hy : I.IsOptimal y) :
    I.objective ⬝ᵥ x = I.objective ⬝ᵥ y :=
  le_antisymm (hy.le_dotProduct hx.isFeasible) (hx.le_dotProduct hy.isFeasible)

/-- Unboundedness of `I : FinSignedIPInstance`: `I` is feasible and its objective attains
arbitrarily large integer values. -/
@[expose]
def FinSignedIPInstance.IsUnbounded (I : FinSignedIPInstance) : Prop :=
  (∃ x : Fin I.numVars → ℤ, I.IsFeasible x) ∧
    ∀ B : ℤ, ∃ x : Fin I.numVars → ℤ, I.IsFeasible x ∧ B < I.objective ⬝ᵥ x

lemma FinSignedIPInstance.isUnbounded_def (I : FinSignedIPInstance) :
    I.IsUnbounded =
      ((∃ x : Fin I.numVars → ℤ, I.IsFeasible x) ∧
        ∀ B : ℤ, ∃ x : Fin I.numVars → ℤ, I.IsFeasible x ∧ B < I.objective ⬝ᵥ x) := by
  rfl

@[simp, grind =]
lemma FinSignedIPInstance.isUnbounded_iff {I : FinSignedIPInstance} :
    I.IsUnbounded ↔
      (∃ x : Fin I.numVars → ℤ, I.IsFeasible x) ∧
        ∀ B : ℤ, ∃ x : Fin I.numVars → ℤ, I.IsFeasible x ∧ B < I.objective ⬝ᵥ x := by
  rfl

/-- Infeasibility of `I : FinSignedIPInstance`: no integer vector satisfies `I.matrix *ᵥ x ≤ I.rhs`.
-/
@[expose]
def FinSignedIPInstance.IsInfeasible (I : FinSignedIPInstance) : Prop :=
  ∀ x : Fin I.numVars → ℤ, ¬ I.IsFeasible x

lemma FinSignedIPInstance.isInfeasible_def (I : FinSignedIPInstance) :
    I.IsInfeasible = ∀ x : Fin I.numVars → ℤ, ¬ I.IsFeasible x := by
  rfl

@[simp, grind =]
lemma FinSignedIPInstance.isInfeasible_iff {I : FinSignedIPInstance} :
    I.IsInfeasible ↔ ∀ x : Fin I.numVars → ℤ, ¬ I.IsFeasible x := by
  rfl

theorem FinSignedIPInstance.IsOptimal.not_isUnbounded {I : FinSignedIPInstance}
    {x : Fin I.numVars → ℤ} (hx : I.IsOptimal x) : ¬ I.IsUnbounded := by
  intro ⟨_, hub⟩
  obtain ⟨y, hy, hgt⟩ := hub (I.objective ⬝ᵥ x)
  have hle := hx.le_dotProduct hy
  omega

theorem FinSignedIPInstance.IsUnbounded.not_isOptimal {I : FinSignedIPInstance}
    (h : I.IsUnbounded) (x : Fin I.numVars → ℤ) : ¬ I.IsOptimal x :=
  fun hx ↦ hx.not_isUnbounded h

/-- Semantic outcome characterization associating `SignedIPOutcome` to `FinSignedIPInstance`. -/
@[expose]
def FinSignedIPInstance.HasOutcome (I : FinSignedIPInstance) : SignedIPOutcome → Prop
  | .infeasible => I.IsInfeasible
  | .unbounded => I.IsUnbounded
  | .optimal v => ∃ x : Fin I.numVars → ℤ, I.IsOptimal x ∧ I.objective ⬝ᵥ x = v

/-- Every `FinSignedIPInstance` has at most one outcome. -/
theorem FinSignedIPInstance.HasOutcome.unique {I : FinSignedIPInstance}
    {o₁ o₂ : SignedIPOutcome} (h₁ : I.HasOutcome o₁) (h₂ : I.HasOutcome o₂) : o₁ = o₂ := by
  cases o₁ with
  | infeasible =>
    cases o₂ with
    | infeasible => rfl
    | unbounded => obtain ⟨⟨x, hx⟩, _⟩ := h₂; exact absurd hx (h₁ x)
    | optimal _ => obtain ⟨x, hx, _⟩ := h₂; exact absurd hx.isFeasible (h₁ x)
  | unbounded =>
    cases o₂ with
    | infeasible => obtain ⟨⟨x, hx⟩, _⟩ := h₁; exact absurd hx (h₂ x)
    | unbounded => rfl
    | optimal _ => obtain ⟨x, hx, _⟩ := h₂; exact absurd h₁ hx.not_isUnbounded
  | optimal v₁ =>
    cases o₂ with
    | infeasible => obtain ⟨x, hx, _⟩ := h₁; exact absurd hx.isFeasible (h₂ x)
    | unbounded => obtain ⟨x, hx, _⟩ := h₁; exact absurd h₂ hx.not_isUnbounded
    | optimal v₂ =>
      obtain ⟨x₁, hx₁, rfl⟩ := h₁
      obtain ⟨x₂, hx₂, rfl⟩ := h₂
      exact congrArg SignedIPOutcome.optimal (hx₁.dotProduct_eq hx₂)

/-- Predicate asserting that `I.matrix` has at most two nonzero entries per row. -/
@[expose]
def FinSignedIPInstance.IsTwoNonzero (I : FinSignedIPInstance) : Prop :=
  I.matrix.HasAtMostTwoNonzeroPerRow

lemma FinSignedIPInstance.isTwoNonzero_def (I : FinSignedIPInstance) :
    I.IsTwoNonzero = I.matrix.HasAtMostTwoNonzeroPerRow := by
  rfl

@[simp, grind =]
lemma FinSignedIPInstance.isTwoNonzero_iff {I : FinSignedIPInstance} :
    I.IsTwoNonzero ↔ I.matrix.HasAtMostTwoNonzeroPerRow := by
  rfl

/-- Predicate asserting that `I.matrix` is totally `Δ`-modular. -/
@[expose]
def FinSignedIPInstance.IsTotallyDeltaModular (I : FinSignedIPInstance) (Δ : ℕ) : Prop :=
  I.matrix.IsTotallyDeltaModular Δ

/-- `I` realizes a finite signed multigraph `S` if its constraint matrix reindexes to a signed
edge-vertex incidence matrix of `S.toSignedGraph`. -/
@[expose]
def FinSignedIPInstance.RealizesSignedGraph (I : FinSignedIPInstance)
    (S : SignedGraph.FinSignedGraph) : Prop :=
  ∃ (he : I.numConstraints = S.numEdges) (hv : I.numVars = S.numVertices),
    S.toSignedGraph.IsSignedEdgeVertexIncidence
      (I.matrix.reindex ⟨Fin.cast he, Fin.cast he.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
        ⟨Fin.cast hv, Fin.cast hv.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩)

/-- Any integer program realizing a signed multigraph has at most two nonzero entries per row. -/
theorem FinSignedIPInstance.RealizesSignedGraph.isTwoNonzero {I : FinSignedIPInstance}
    {S : SignedGraph.FinSignedGraph} (h : I.RealizesSignedGraph S) : I.IsTwoNonzero := by
  obtain ⟨he, hv, hinc⟩ := h
  exact (Matrix.hasAtMostTwoNonzeroPerRow_reindex_iff I.matrix
    ⟨Fin.cast he, Fin.cast he.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
    ⟨Fin.cast hv, Fin.cast hv.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩).mp
    hinc.hasAtMostTwoNonzeroPerRow

/-- Extracting `numConstraints` from `encodeFinSignedIPInstance` in polynomial time. -/
theorem computableInPolyTime_numConstraints_finSignedIP :
    ComputableInPolyTime encodeFinSignedIPInstance unaryUnit
      FinSignedIPInstance.numConstraints := by
  let f : FinSignedIPInstance → List (List Bool) := fun I ↦
    (List.finRange I.numConstraints).map fun i ↦
      encodeBitChunks (encodeIntBool (I.rhs i) ::
        (List.finRange I.numVars).map fun j ↦ encodeIntBool (I.matrix i j))
  have hr : ComputableInPolyTime encodeFinSignedIPInstance
      (encodeProdList encodeBitChunks encodeBitChunks)
      (fun I ↦ (f I, (List.finRange I.numVars).map fun j ↦ encodeIntBool (I.objective j))) :=
    ComputableInPolyTime.reencode (g := List.filterMap Sum.getRight?)
      (computableInPolyTime_filterMap Sum.getRight?) fun I ↦ by
        rw [encodeFinSignedIPInstance_def, filterMap_right_encodeProdList]
  have hf := hr.comp (computableInPolyTime_fst encodeBitChunks encodeBitChunks)
  exact (hf.comp computableInPolyTime_bitChunks_length).of_eq fun I ↦ by
    simp [f]

/-- Extracting `numVars` from `encodeFinSignedIPInstance` in polynomial time. -/
theorem computableInPolyTime_numVars_finSignedIP :
    ComputableInPolyTime encodeFinSignedIPInstance unaryUnit FinSignedIPInstance.numVars := by
  let g : FinSignedIPInstance → List (List Bool) := fun I ↦
    (List.finRange I.numVars).map fun j ↦ encodeIntBool (I.objective j)
  have hr : ComputableInPolyTime encodeFinSignedIPInstance
      (encodeProdList encodeBitChunks encodeBitChunks)
      (fun I ↦ ((List.finRange I.numConstraints).map fun i ↦
          encodeBitChunks (encodeIntBool (I.rhs i) ::
            (List.finRange I.numVars).map fun j ↦ encodeIntBool (I.matrix i j)), g I)) :=
    ComputableInPolyTime.reencode (g := List.filterMap Sum.getRight?)
      (computableInPolyTime_filterMap Sum.getRight?) fun I ↦ by
        rw [encodeFinSignedIPInstance_def, filterMap_right_encodeProdList]
  have hg := hr.comp (computableInPolyTime_snd encodeBitChunks encodeBitChunks)
  exact (hg.comp computableInPolyTime_bitChunks_length).of_eq fun I ↦ by
    simp [g]

end FinSignedIPSection

end Optimization.IntegerProgramming

namespace SimpleGraph

section Witnesses

/-- Positive witness: `(cycleGraph 4, 0)` belongs to `ocpTreewidthLeLanguage` and
`tameOCPTreewidthLeLanguage`. -/
theorem mem_ocpTreewidthLeLanguage_cycleGraph_four_zero :
    ((⟨4, cycleGraph 4⟩ : FinGraph), 0) ∈ ocpTreewidthLeLanguage ∧
      ((⟨4, cycleGraph 4⟩ : FinGraph), 0) ∈ tameOCPTreewidthLeLanguage :=
  ⟨hasOCPTreewidthLe_cycleGraph_four_zero, hasTameOCPTreewidthLe_cycleGraph_four_zero⟩

/-- Positive and negative witnesses on `cycleGraph 3`: width `1` is feasible, while width `0` is
excluded. -/
theorem ocpTreewidthLeLanguage_cycleGraph_three_witness :
    ((⟨3, cycleGraph 3⟩ : FinGraph), 1) ∈ ocpTreewidthLeLanguage ∧
      ((⟨3, cycleGraph 3⟩ : FinGraph), 0) ∉ ocpTreewidthLeLanguage :=
  ⟨hasOCPTreewidthLe_cycleGraph_three_one, not_hasOCPTreewidthLe_cycleGraph_three_zero⟩

/-- Concrete valid `FinOCPTreeDecomp` witnessing `(⟨4, cycleGraph 4⟩, 0) ∈
tameOCPTreewidthLeLanguage`. -/
@[expose]
def trivialCycleFourDecomp : FinOCPTreeDecomp where
  numGraphVertices := 4
  numTreeNodes := 1
  tree := ⊥
  bag := fun _ _ ↦ true
  apex := fun _ _ ↦ false

theorem isTameOCPDecompOfWidthLe_trivialCycleFourDecomp :
    trivialCycleFourDecomp.IsTameOCPDecompOfWidthLe ⟨4, cycleGraph 4⟩ 0 := by
  refine ⟨rfl, isTameOCPTreeDecompositionOfWidthLe_iff_isOCPTreeDecompositionOfWidthLe.mpr
    ⟨⟨?_, fun _ _ h ↦ False.elim h, fun t ↦ ⟨Set.toFinite _, fun m hm ↦ ?_⟩⟩,
      fun _ _ h ↦ False.elim h⟩⟩
  · simpa [trivialCycleFourDecomp] using (cycleGraph 4).isOCPTreeDecomposition_trivial
  · dsimp only at hm ⊢
    have hbag : {v : Fin 4 | trivialCycleFourDecomp.bag t v = true} = Set.univ := by
      ext v; simp [trivialCycleFourDecomp]
    have hapex : {v : Fin 4 | trivialCycleFourDecomp.apex t v = true} = ∅ := by
      ext v; simp [trivialCycleFourDecomp]
    change ((cycleGraph 4).induce ({v : Fin 4 | trivialCycleFourDecomp.bag t v = true} \
      {v : Fin 4 | trivialCycleFourDecomp.apex t v = true})).HasOddCyclePacking m at hm
    change ({v : Fin 4 | trivialCycleFourDecomp.apex t v = true}).ncard + m ≤ 0
    rw [hbag, hapex, Set.sdiff_empty] at hm
    rw [hapex, Set.ncard_empty, zero_add]
    let e : (cycleGraph 4).induce Set.univ ≃g cycleGraph 4 :=
      { toEquiv := ⟨fun x ↦ x.1, fun v ↦ ⟨v, trivial⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        map_rel_iff' := Iff.rfl }
    have hm' := (e.hasOddCyclePacking_iff).mp hm
    have hle := (cycleGraph 4).le_oddCyclePackingNum hm'
    rw [oddCyclePackingNum_cycleGraph_four] at hle
    exact hle

/-- Negative witness: an empty-bag `FinOCPTreeDecomp` does not realize `cycleGraph 3`. -/
theorem not_isOCPDecompOf_emptyCycleThreeDecomp :
    let D : FinOCPTreeDecomp := ⟨3, 1, ⊥, fun _ _ ↦ false, fun _ _ ↦ false⟩
    ¬ D.IsOCPDecompOf ⟨3, cycleGraph 3⟩ := by
  intro D ⟨_, hD⟩
  obtain ⟨t, ht⟩ := hD.isTreeDecomposition.exists_mem_of_vertex 0
  simp [D] at ht

/-- Concrete `FinVertexWeightedGraph` on `cycleGraph 3` with vertex weights `![2, 5, 3]`. -/
@[expose]
def cycleThreeWeightedGraph : FinVertexWeightedGraph where
  numVertices := 3
  graph := cycleGraph 3
  weight := ![2, 5, 3]

/-- Positive and negative `IsMaxWeightedIndepMask` witnesses on `cycleThreeWeightedGraph`. -/
theorem cycleThreeWeightedGraph_mask_witness :
    cycleThreeWeightedGraph.IsMaxWeightedIndepMask (fun v : Fin 3 ↦ decide (v = 1)) ∧
      ¬ cycleThreeWeightedGraph.IsMaxWeightedIndepMask (fun v : Fin 3 ↦ decide (v = 0)) := by
  have h1 : (Finset.univ.filter fun v : Fin 3 ↦ decide (v = 1) = true) = {(1 : Fin 3)} := by
    decide
  have h0 : (Finset.univ.filter fun v : Fin 3 ↦ decide (v = 0) = true) = {(0 : Fin 3)} := by
    decide
  refine ⟨?_, ?_⟩
  · have hopt : Optimization.IntegerProgramming.IsMaxWeightedIndepSet
        (cycleGraph 3) (![2, 5, 3] : Fin 3 → ℤ)
        (Finset.univ.filter fun v : Fin 3 ↦ decide (v = 1) = true) := by
      rw [h1]
      exact Optimization.IntegerProgramming.isMaxWeightedIndepSet_cycleGraph_three
    exact hopt
  · intro h
    have hnot : Optimization.IntegerProgramming.IsMaxWeightedIndepSet
        (cycleGraph 3) (![2, 5, 3] : Fin 3 → ℤ)
        (Finset.univ.filter fun v : Fin 3 ↦ decide (v = 0) = true) := h
    rw [h0] at hnot
    exact Optimization.IntegerProgramming.not_isMaxWeightedIndepSet_cycleGraph_three_zero hnot

end Witnesses

end SimpleGraph

namespace SignedGraph

section Witnesses

/-- Concrete all-negative signed triangle as a `SignedGraph.FinSignedGraph`. -/
@[expose]
def allNegTriangleFinSignedGraph : FinSignedGraph where
  numVertices := 3
  numEdges := 3
  src := ![0, 1, 2]
  dst := ![1, 2, 0]
  sign := fun _ ↦ .neg

theorem not_isBalanced_allNegTriangleFinSignedGraph :
    ¬ allNegTriangleFinSignedGraph.toSignedGraph.IsBalanced := by
  let Sg : SignedGraph (Fin 3) (Fin 3) := allNegTriangleFinSignedGraph.toSignedGraph
  change ¬ Sg.IsBalanced
  rw [isBalanced_iff_forall_isCycle]; push Not
  have h01 : Sg.graph.IsLink 0 0 1 := by simp [Sg, allNegTriangleFinSignedGraph]
  have h12 : Sg.graph.IsLink 1 1 2 := by simp [Sg, allNegTriangleFinSignedGraph]
  have h20 : Sg.graph.IsLink 2 2 0 := by simp [Sg, allNegTriangleFinSignedGraph]
  let c : Sg.graph.Walk 0 0 := .cons 0 h01 (.cons 1 h12 h20.toWalk)
  have hc : c.IsCycle := by
    rw [Graph.Walk.cons_isCycle_iff, Graph.Walk.isPath_cons]
    exact ⟨⟨h20.isPath_toWalk_iff.mpr (by decide), by simp⟩, by simp⟩
  exact ⟨0, c, hc, by
    rw [walkSign_cons, walkSign_cons, walkSign_toWalk]
    simp [Sg, allNegTriangleFinSignedGraph]⟩

end Witnesses

end SignedGraph

namespace Optimization.IntegerProgramming

open scoped Matrix

section Witnesses

/-- Concrete two-nonzero-per-row integer program on `3` variables and `3` constraints realizing
the all-negative triangle edge-inequality system `x₀ + x₁ ≤ 1`, `x₁ + x₂ ≤ 1`, `x₀ + x₂ ≤ 1`. -/
@[expose]
def triangleSignedIP : FinSignedIPInstance where
  numConstraints := 3
  numVars := 3
  matrix := Matrix.of ![![1, 1, 0], ![0, 1, 1], ![1, 0, 1]]
  rhs := ![1, 1, 1]
  objective := ![1, 1, 1]

private lemma isSignedEdgeVertexIncidence_triangle :
    SignedGraph.allNegTriangleFinSignedGraph.toSignedGraph.IsSignedEdgeVertexIncidence
      (triangleSignedIP.matrix.reindex (Equiv.refl (Fin 3)) (Equiv.refl (Fin 3))) := by
  let Sg : SignedGraph (Fin 3) (Fin 3) := SignedGraph.allNegTriangleFinSignedGraph.toSignedGraph
  change Sg.IsSignedEdgeVertexIncidence
    (triangleSignedIP.matrix.reindex (Equiv.refl (Fin 3)) (Equiv.refl (Fin 3)))
  intro e
  have hloop : Sg.graph.Loopless := ⟨fun e' u h ↦ by
    dsimp only [Graph.IsLoopAt, Sg, SignedGraph.FinSignedGraph.toSignedGraph,
      SignedGraph.allNegTriangleFinSignedGraph] at h
    fin_cases e' <;> fin_cases u <;> revert h <;> decide⟩
  refine ⟨fun he ↦ False.elim (he (by
      rw [SignedGraph.FinSignedGraph.toSignedGraph_edgeSet]; exact Set.mem_univ e)),
    fun _ _ _ _ hs ↦ by simp [Sg, SignedGraph.allNegTriangleFinSignedGraph] at hs,
    fun u v huv huv_ne _ ↦ ?_,
    fun u hu _ _ ↦ (hloop.not_isLoopAt e u hu).elim,
    fun u hu _ ↦ (hloop.not_isLoopAt e u hu).elim⟩
  fin_cases e
  · simp only [Sg, SignedGraph.FinSignedGraph.toSignedGraph_isLink,
      SignedGraph.allNegTriangleFinSignedGraph] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨Or.inl (by decide), by decide, fun w h0 h1 ↦ ?_⟩
      fin_cases w <;> first | exact absurd rfl h0 | exact absurd rfl h1 | decide
    · refine ⟨Or.inl (by decide), by decide, fun w h1 h0 ↦ ?_⟩
      fin_cases w <;> first | exact absurd rfl h1 | exact absurd rfl h0 | decide
  · simp only [Sg, SignedGraph.FinSignedGraph.toSignedGraph_isLink,
      SignedGraph.allNegTriangleFinSignedGraph] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨Or.inl (by decide), by decide, fun w h1 h2 ↦ ?_⟩
      fin_cases w <;> first | exact absurd rfl h1 | exact absurd rfl h2 | decide
    · refine ⟨Or.inl (by decide), by decide, fun w h2 h1 ↦ ?_⟩
      fin_cases w <;> first | exact absurd rfl h2 | exact absurd rfl h1 | decide
  · simp only [Sg, SignedGraph.FinSignedGraph.toSignedGraph_isLink,
      SignedGraph.allNegTriangleFinSignedGraph] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨Or.inl (by decide), by decide, fun w h2 h0 ↦ ?_⟩
      fin_cases w <;> first | exact absurd rfl h2 | exact absurd rfl h0 | decide
    · refine ⟨Or.inl (by decide), by decide, fun w h0 h2 ↦ ?_⟩
      fin_cases w <;> first | exact absurd rfl h0 | exact absurd rfl h2 | decide

/-- Concrete witnesses for `triangleSignedIP`: feasibility, optimality at `![1, 0, 0]`,
non-optimality at `0`, non-unboundedness, unique outcome `.optimal 1`, two-nonzero structure, and
realization of `allNegTriangleFinSignedGraph`. -/
theorem triangleSignedIP_witness :
    triangleSignedIP.IsFeasible ![1, 0, 0] ∧
      triangleSignedIP.IsOptimal ![1, 0, 0] ∧
      triangleSignedIP.IsFeasible 0 ∧
      ¬ triangleSignedIP.IsOptimal 0 ∧
      ¬ triangleSignedIP.IsUnbounded ∧
      triangleSignedIP.HasOutcome (.optimal 1) ∧
      triangleSignedIP.RealizesSignedGraph SignedGraph.allNegTriangleFinSignedGraph ∧
      triangleSignedIP.IsTwoNonzero := by
  have hopt : triangleSignedIP.IsOptimal ![1, 0, 0] := isIntegerProgramOptimum_triangle
  have hnot : ¬ triangleSignedIP.IsOptimal 0 := not_isIntegerProgramOptimum_triangle_zero
  have hfeas0 : triangleSignedIP.IsFeasible (0 : Fin 3 → ℤ) := by
    intro i
    change (Matrix.of ![![1, 1, 0], ![0, 1, 1], ![1, 0, 1]] *ᵥ (0 : Fin 3 → ℤ)) i ≤
      (![1, 1, 1] : Fin 3 → ℤ) i
    fin_cases i <;> (rw [Matrix.mulVec_zero]; decide)
  have hreal : triangleSignedIP.RealizesSignedGraph SignedGraph.allNegTriangleFinSignedGraph :=
    ⟨rfl, rfl, isSignedEdgeVertexIncidence_triangle⟩
  have hval : (triangleSignedIP.objective ⬝ᵥ ![1, 0, 0]) = 1 := by
    change (![1, 1, 1] : Fin 3 → ℤ) ⬝ᵥ ![1, 0, 0] = 1
    simp [dotProduct, Fin.sum_univ_three]
  exact ⟨hopt.isFeasible, hopt, hfeas0, hnot, hopt.not_isUnbounded,
    ⟨![1, 0, 0], hopt, hval⟩, hreal, hreal.isTwoNonzero⟩

/-- Concrete infeasible integer program witness (`x₀ ≤ 0` and `-x₀ ≤ -1`). -/
@[expose]
def infeasibleSignedIP : FinSignedIPInstance where
  numConstraints := 2
  numVars := 1
  matrix := Matrix.of ![![1], ![-1]]
  rhs := ![0, -1]
  objective := ![1]

theorem infeasibleSignedIP_witness :
    infeasibleSignedIP.IsInfeasible ∧ infeasibleSignedIP.HasOutcome .infeasible := by
  have hinf : infeasibleSignedIP.IsInfeasible := by
    intro x hx
    have h0 : (Matrix.of ![![1], ![-1]] *ᵥ (x : Fin 1 → ℤ)) 0 ≤ (![0, -1] : Fin 2 → ℤ) 0 :=
      hx (0 : Fin 2)
    have h1 : (Matrix.of ![![1], ![-1]] *ᵥ (x : Fin 1 → ℤ)) 1 ≤ (![0, -1] : Fin 2 → ℤ) 1 :=
      hx (1 : Fin 2)
    dsimp only [Matrix.mulVec, dotProduct] at h0 h1
    rw [Fin.sum_univ_one] at h0 h1
    simp at h0 h1
    omega
  exact ⟨hinf, hinf⟩

/-- Concrete unbounded integer program witness (`0 * x₀ ≤ 0`, maximizing `x₀`). -/
@[expose]
def unboundedSignedIP : FinSignedIPInstance where
  numConstraints := 1
  numVars := 1
  matrix := 0
  rhs := 0
  objective := ![1]

theorem unboundedSignedIP_witness :
    unboundedSignedIP.IsUnbounded ∧ unboundedSignedIP.HasOutcome .unbounded := by
  have hunb : unboundedSignedIP.IsUnbounded := by
    refine ⟨⟨0, fun (i : Fin 1) ↦ ?_⟩, fun B ↦ ?_⟩
    · change ((0 : Matrix (Fin 1) (Fin 1) ℤ) *ᵥ (0 : Fin 1 → ℤ)) i ≤ (0 : Fin 1 → ℤ) i
      simp
    · refine ⟨fun _ ↦ B + 1, fun (i : Fin 1) ↦ ?_, ?_⟩
      · change ((0 : Matrix (Fin 1) (Fin 1) ℤ) *ᵥ fun _ ↦ B + 1) i ≤ (0 : Fin 1 → ℤ) i
        simp
      · change (![1] : Fin 1 → ℤ) ⬝ᵥ (fun _ ↦ B + 1) > B
        simp [dotProduct]
  exact ⟨hunb, hunb⟩

end Witnesses

end Optimization.IntegerProgramming
