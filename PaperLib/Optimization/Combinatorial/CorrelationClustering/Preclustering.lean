module

public import PaperLib.Optimization.Combinatorial.CorrelationClustering.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Preclustered Instances for Correlation Clustering

Foundational definitions, structural properties, zero-cost construction, and positive/negative
sharpness witnesses for preclustered correlation clustering instances $(\mathcal{K},
E_{\mathrm{adm}})$,
$\varepsilon$-similar preclusterings, and $\varepsilon$-large clusters and clusterings. All
definitions operate directly on canonical Mathlib types (`Finset (Finset V)` for the atom family
and `SimpleGraph V` for the admissible edge graph) and all results are proved under standard Lean
axioms.

## Main declarations

- `IsAtomicPair`, `IsNonAdmissiblePair`, `edge_trichotomy`: atomic, admissible, and non-admissible
  vertex pairs.
- `atomVertices`, `IsProperPreclustering`, `IsSingletonAtom`, `atomOf`, `DoesNotSplitAtoms`:
  properness invariants and atom structure for a preclustering `(atoms, adm)`.
- `posNeigh`, `IsDegreeSimilar`, `degSimilarCommonNeighbors`: self-loop-inclusive neighborhoods,
  degree similarity, and degree-similar common neighbors.
- `IsEpsSimilarPreclustering`, `IsEpsLargeCluster`, `IsEpsLargeClustering`: $\varepsilon$-similar
  preclusterings and $\varepsilon$-large clusters and clusterings.
- `exists_preclustering_of_optCost_eq_zero`: unconditional zero-optimum preclustering theorem.
- Positive and negative sharpness witnesses: `exists_isEpsSimilarPreclustering_nonempty_atoms_fin3`,
  `exists_isEpsSimilarPreclustering_nonempty_adm_fin3`,
  `not_isProperPreclustering_of_singleton_atom`,
  `not_isEpsSimilarPreclustering_of_adm_between_atoms`,
  `not_isEpsLargeCluster_of_nonAdmissiblePair`.
-/

public section

namespace PaperLib.Optimization.CorrelationClustering

open Finset SimpleGraph

private lemma degree_bot_eq_zero {V : Type*} [Fintype V] (v : V) :
    (⊥ : SimpleGraph V).degree v = 0 := by
  rw [← card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
  intro u hu; rw [mem_neighborFinset] at hu; exact hu

/-! ### Atomic, admissible, and non-admissible pairs -/

section Pairs

variable {V : Type*} (atoms : Finset (Finset V)) (adm : SimpleGraph V)

/-- Distinct vertices `u`, `v` form an atomic pair if they share an atom $K \in \mathcal{K}$. -/
@[expose] def IsAtomicPair (u v : V) : Prop :=
  u ≠ v ∧ ∃ K ∈ atoms, u ∈ K ∧ v ∈ K

/-- Distinct vertices `u`, `v` form a non-admissible pair if neither atomic nor admissible. -/
@[expose] def IsNonAdmissiblePair (u v : V) : Prop :=
  u ≠ v ∧ ¬ IsAtomicPair atoms u v ∧ ¬ adm.Adj u v

lemma isAtomicPair_iff (u v : V) :
    IsAtomicPair atoms u v ↔ u ≠ v ∧ ∃ K ∈ atoms, u ∈ K ∧ v ∈ K := Iff.rfl

lemma isNonAdmissiblePair_iff (u v : V) :
    IsNonAdmissiblePair atoms adm u v ↔ u ≠ v ∧ ¬ IsAtomicPair atoms u v ∧ ¬ adm.Adj u v :=
  Iff.rfl

lemma IsAtomicPair.symm {atoms : Finset (Finset V)} {u v : V} (h : IsAtomicPair atoms u v) :
    IsAtomicPair atoms v u :=
  ⟨h.1.symm, let ⟨K, hK, hu, hv⟩ := h.2; ⟨K, hK, hv, hu⟩⟩

lemma IsNonAdmissiblePair.symm {atoms : Finset (Finset V)} {adm : SimpleGraph V} {u v : V}
    (h : IsNonAdmissiblePair atoms adm u v) : IsNonAdmissiblePair atoms adm v u :=
  ⟨h.1.symm, fun ha ↦ h.2.1 ha.symm, fun hadm ↦ h.2.2 (adm.symm.symm _ _ hadm)⟩

lemma not_isAtomicPair_and_isNonAdmissiblePair (u v : V) :
    ¬ (IsAtomicPair atoms u v ∧ IsNonAdmissiblePair atoms adm u v) :=
  fun ⟨h₁, _, h₂, _⟩ ↦ h₂ h₁

lemma not_adm_and_isNonAdmissiblePair (u v : V) :
    ¬ (adm.Adj u v ∧ IsNonAdmissiblePair atoms adm u v) :=
  fun ⟨h₁, _, _, h₂⟩ ↦ h₂ h₁

/-- Edge trichotomy: every distinct pair of vertices is atomic, admissible, or non-admissible. -/
theorem edge_trichotomy {u v : V} (hne : u ≠ v) :
    IsAtomicPair atoms u v ∨ adm.Adj u v ∨ IsNonAdmissiblePair atoms adm u v := by
  by_cases ha : IsAtomicPair atoms u v
  · exact Or.inl ha
  · by_cases hadm : adm.Adj u v
    · exact Or.inr (Or.inl hadm)
    · exact Or.inr (Or.inr ⟨hne, ha, hadm⟩)

end Pairs

/-! ### Atom vertices, properness, and atom containment -/

section ProperPreclustering

variable {V : Type*} [DecidableEq V]

/-- Set of vertices $V_{\mathcal{K}} = \bigcup_{K \in \mathcal{K}} K$ lying in non-singleton
atoms. -/
@[expose] def atomVertices (atoms : Finset (Finset V)) : Finset V := atoms.biUnion id

lemma atomVertices_def (atoms : Finset (Finset V)) : atomVertices atoms = atoms.biUnion id := rfl

lemma mem_atomVertices_iff (atoms : Finset (Finset V)) {v : V} :
    v ∈ atomVertices atoms ↔ ∃ K ∈ atoms, v ∈ K := by
  simp [atomVertices_def]

@[simp] lemma atomVertices_empty : atomVertices (∅ : Finset (Finset V)) = ∅ := by
  simp [atomVertices_def]

lemma subset_atomVertices_of_mem_atoms {atoms : Finset (Finset V)} {K : Finset V}
    (hK : K ∈ atoms) : K ⊆ atomVertices atoms :=
  fun _ hv ↦ (mem_atomVertices_iff atoms).mpr ⟨K, hK, hv⟩

/-- Properness predicate for a preclustering $(\mathcal{K}, E_{\mathrm{adm}})$: every atom has
size at least $2$, atoms are pairwise disjoint, and every admissible edge has at least one
endpoint outside $V_{\mathcal{K}}$. -/
@[expose] def IsProperPreclustering (atoms : Finset (Finset V)) (adm : SimpleGraph V) : Prop :=
  (∀ K ∈ atoms, 2 ≤ #K) ∧ (atoms : Set (Finset V)).PairwiseDisjoint id ∧
    ∀ u v : V, adm.Adj u v → u ∉ atomVertices atoms ∨ v ∉ atomVertices atoms

lemma isProperPreclustering_iff (atoms : Finset (Finset V)) (adm : SimpleGraph V) :
    IsProperPreclustering atoms adm ↔
      (∀ K ∈ atoms, 2 ≤ #K) ∧ (atoms : Set (Finset V)).PairwiseDisjoint id ∧
        ∀ u v : V, adm.Adj u v → u ∉ atomVertices atoms ∨ v ∉ atomVertices atoms := Iff.rfl

lemma isProperPreclustering_empty :
    IsProperPreclustering (∅ : Finset (Finset V)) (⊥ : SimpleGraph V) :=
  ⟨fun _ h ↦ False.elim (notMem_empty _ h), fun _ h ↦ False.elim (notMem_empty _ h),
    fun _ _ h ↦ False.elim h⟩

/-- A vertex $v \in V$ is a singleton atom if $v \notin V_{\mathcal{K}}$. -/
@[expose] def IsSingletonAtom (atoms : Finset (Finset V)) (v : V) : Prop :=
  v ∉ atomVertices atoms

@[simp] lemma isSingletonAtom_iff (atoms : Finset (Finset V)) (v : V) :
    IsSingletonAtom atoms v ↔ v ∉ atomVertices atoms := Iff.rfl

/-- Atom $K(v)$ containing $v$: the unique $K \in \mathcal{K}$ containing $v$ when
$v \in V_{\mathcal{K}}$ (for a proper preclustering), or $\{v\}$ when $v \notin V_{\mathcal{K}}$. -/
@[expose] def atomOf (atoms : Finset (Finset V)) (v : V) : Finset V :=
  insert v ((atoms.filter (v ∈ ·)).biUnion id)

lemma atomOf_def (atoms : Finset (Finset V)) (v : V) :
    atomOf atoms v = insert v ((atoms.filter (v ∈ ·)).biUnion id) := rfl

@[simp] lemma mem_atomOf_self (atoms : Finset (Finset V)) (v : V) :
    v ∈ atomOf atoms v := mem_insert_self v _

@[simp] lemma atomOf_nonempty (atoms : Finset (Finset V)) (v : V) :
    (atomOf atoms v).Nonempty := ⟨v, mem_atomOf_self atoms v⟩

lemma one_le_card_atomOf (atoms : Finset (Finset V)) (v : V) :
    1 ≤ #(atomOf atoms v) := card_pos.mpr (atomOf_nonempty atoms v)

lemma atomOf_eq_singleton_of_notMem {atoms : Finset (Finset V)} {v : V}
    (hv : v ∉ atomVertices atoms) : atomOf atoms v = {v} := by
  have hfilt : atoms.filter (v ∈ ·) = ∅ :=
    filter_eq_empty_iff.mpr fun K hK hvK ↦ hv ((mem_atomVertices_iff atoms).mpr ⟨K, hK, hvK⟩)
  rw [atomOf_def, hfilt, biUnion_empty, insert_empty_eq]

/-- A vertex subset `S` does not split atoms if $K(v) \subseteq S$ for every $v \in S$. -/
@[expose] def DoesNotSplitAtoms (atoms : Finset (Finset V)) (S : Finset V) : Prop :=
  ∀ v ∈ S, atomOf atoms v ⊆ S

lemma doesNotSplitAtoms_iff (atoms : Finset (Finset V)) (S : Finset V) :
    DoesNotSplitAtoms atoms S ↔ ∀ v ∈ S, atomOf atoms v ⊆ S := Iff.rfl

lemma doesNotSplitAtoms_empty (atoms : Finset (Finset V)) : DoesNotSplitAtoms atoms ∅ :=
  fun _ h ↦ False.elim (notMem_empty _ h)

section ProperAPI

variable {atoms : Finset (Finset V)} {adm : SimpleGraph V}

lemma IsProperPreclustering.two_le_card (hP : IsProperPreclustering atoms adm)
    {K : Finset V} (hK : K ∈ atoms) : 2 ≤ #K := hP.1 K hK

lemma IsProperPreclustering.pairwiseDisjoint (hP : IsProperPreclustering atoms adm) :
    (atoms : Set (Finset V)).PairwiseDisjoint id := hP.2.1

lemma IsProperPreclustering.notMem_atomVertices_or_of_adm (hP : IsProperPreclustering atoms adm)
    {u v : V} (hadm : adm.Adj u v) : u ∉ atomVertices atoms ∨ v ∉ atomVertices atoms :=
  hP.2.2 u v hadm

lemma IsProperPreclustering.nonempty_of_mem_atoms (hP : IsProperPreclustering atoms adm)
    {K : Finset V} (hK : K ∈ atoms) : K.Nonempty :=
  card_pos.mp (by have := hP.two_le_card hK; omega)

lemma IsProperPreclustering.not_adm_of_mem_atomVertices (hP : IsProperPreclustering atoms adm)
    {u v : V} (hu : u ∈ atomVertices atoms) (hv : v ∈ atomVertices atoms) : ¬ adm.Adj u v :=
  fun hadm ↦ (hP.notMem_atomVertices_or_of_adm hadm).elim (· hu) (· hv)

lemma IsProperPreclustering.eq_of_mem_atoms_of_mem (hP : IsProperPreclustering atoms adm)
    {K₁ K₂ : Finset V} (hK₁ : K₁ ∈ atoms) (hK₂ : K₂ ∈ atoms)
    {v : V} (hv₁ : v ∈ K₁) (hv₂ : v ∈ K₂) : K₁ = K₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (hP.pairwiseDisjoint hK₁ hK₂ hne) hv₁ hv₂

lemma not_isAtomicPair_and_adm (hP : IsProperPreclustering atoms adm) (u v : V) :
    ¬ (IsAtomicPair atoms u v ∧ adm.Adj u v) := by
  rintro ⟨⟨_, K, hK, hu, hv⟩, hadm⟩
  exact hP.not_adm_of_mem_atomVertices (subset_atomVertices_of_mem_atoms hK hu)
    (subset_atomVertices_of_mem_atoms hK hv) hadm

lemma atomOf_eq_of_mem (hP : IsProperPreclustering atoms adm) {K : Finset V} (hK : K ∈ atoms)
    {v : V} (hv : v ∈ K) : atomOf atoms v = K := by
  have hfilt : atoms.filter (v ∈ ·) = {K} := by
    ext K'; simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hK', hv'⟩ ↦ hP.eq_of_mem_atoms_of_mem hK' hK hv' hv, fun h ↦ h ▸ ⟨hK, hv⟩⟩
  rw [atomOf_def, hfilt, singleton_biUnion, id_eq, insert_eq_of_mem hv]

lemma atomOf_mem_atoms_of_mem (hP : IsProperPreclustering atoms adm) {v : V}
    (hv : v ∈ atomVertices atoms) : atomOf atoms v ∈ atoms := by
  rcases (mem_atomVertices_iff atoms).mp hv with ⟨K, hK, hvK⟩
  rwa [atomOf_eq_of_mem hP hK hvK]

lemma two_le_card_atomOf_of_mem (hP : IsProperPreclustering atoms adm) {v : V}
    (hv : v ∈ atomVertices atoms) : 2 ≤ #(atomOf atoms v) :=
  hP.two_le_card (atomOf_mem_atoms_of_mem hP hv)

lemma atomOf_eq_or_eq_singleton (hP : IsProperPreclustering atoms adm) (v : V) :
    (∃ K ∈ atoms, v ∈ K ∧ atomOf atoms v = K) ∨
      (v ∉ atomVertices atoms ∧ atomOf atoms v = {v}) := by
  by_cases hv : v ∈ atomVertices atoms
  · rcases (mem_atomVertices_iff atoms).mp hv with ⟨K, hK, hvK⟩
    exact Or.inl ⟨K, hK, hvK, atomOf_eq_of_mem hP hK hvK⟩
  · exact Or.inr ⟨hv, atomOf_eq_singleton_of_notMem hv⟩

lemma mem_atomOf_iff (hP : IsProperPreclustering atoms adm) {u v : V} :
    u ∈ atomOf atoms v ↔ u = v ∨ ∃ K ∈ atoms, u ∈ K ∧ v ∈ K := by
  rcases atomOf_eq_or_eq_singleton hP v with ⟨K, hK, hvK, heq⟩ | ⟨hv, heq⟩
  · rw [heq]; refine ⟨fun huK ↦ Or.inr ⟨K, hK, huK, hvK⟩, ?_⟩
    rintro (rfl | ⟨K', hK', huK', hvK'⟩)
    · exact hvK
    · rwa [hP.eq_of_mem_atoms_of_mem hK hK' hvK hvK']
  · rw [heq, mem_singleton]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨K, hK, _, hvK⟩ ↦
      False.elim (hv ((mem_atomVertices_iff atoms).mpr ⟨K, hK, hvK⟩))⟩

lemma atomOf_eq_of_mem_atomOf (hP : IsProperPreclustering atoms adm) {u v : V}
    (h : u ∈ atomOf atoms v) : atomOf atoms u = atomOf atoms v := by
  rcases (mem_atomOf_iff hP).mp h with rfl | ⟨K, hK, hu, hv⟩
  · rfl
  · rw [atomOf_eq_of_mem hP hK hu, atomOf_eq_of_mem hP hK hv]

lemma atomOf_eq_iff (hP : IsProperPreclustering atoms adm) {u v : V} :
    atomOf atoms u = atomOf atoms v ↔ u ∈ atomOf atoms v :=
  ⟨fun h ↦ h ▸ mem_atomOf_self atoms u, atomOf_eq_of_mem_atomOf hP⟩

lemma disjoint_atomOf_of_ne (hP : IsProperPreclustering atoms adm) {u v : V}
    (hne : atomOf atoms u ≠ atomOf atoms v) : Disjoint (atomOf atoms u) (atomOf atoms v) :=
  Finset.disjoint_left.mpr fun _ hwu hwv ↦
    hne ((atomOf_eq_of_mem_atomOf hP hwu).symm.trans (atomOf_eq_of_mem_atomOf hP hwv))

/-- For a proper preclustering, `DoesNotSplitAtoms atoms S` is equivalent to every non-singleton
atom being either contained in `S` or disjoint from `S`. -/
theorem doesNotSplitAtoms_iff_forall_atoms (hP : IsProperPreclustering atoms adm) (S : Finset V) :
    DoesNotSplitAtoms atoms S ↔ ∀ K ∈ atoms, K ⊆ S ∨ Disjoint K S := by
  constructor
  · intro hS K hK
    by_cases hne : (K ∩ S).Nonempty
    · rcases hne with ⟨v, hv⟩; rw [mem_inter] at hv
      left; rw [← atomOf_eq_of_mem hP hK hv.1]; exact hS v hv.2
    · right; rwa [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hne
  · intro hS v hv
    rcases atomOf_eq_or_eq_singleton hP v with ⟨K, hK, hvK, heq⟩ | ⟨_, heq⟩
    · rw [heq]; exact (hS K hK).resolve_right fun hd ↦ Finset.disjoint_left.mp hd hvK hv
    · rw [heq, singleton_subset_iff]; exact hv

lemma doesNotSplitAtoms_atomOf (hP : IsProperPreclustering atoms adm) (v : V) :
    DoesNotSplitAtoms atoms (atomOf atoms v) :=
  fun _ hu ↦ (atomOf_eq_of_mem_atomOf hP hu).subset

end ProperAPI

end ProperPreclustering

/-! ### $\varepsilon$-similar preclustering and $\varepsilon$-large clusters -/

section DegreeSimilarity

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Degree similarity: $\varepsilon d^+(u) \le d^+(v) \le d^+(u) / \varepsilon$. -/
@[expose] def IsDegreeSimilar (ε : ℝ) (u v : V) : Prop :=
  ε * (posDeg G u : ℝ) ≤ (posDeg G v : ℝ) ∧ (posDeg G v : ℝ) ≤ (posDeg G u : ℝ) / ε

@[simp] lemma isDegreeSimilar_iff (ε : ℝ) (u v : V) :
    IsDegreeSimilar G ε u v ↔
      ε * (posDeg G u : ℝ) ≤ (posDeg G v : ℝ) ∧ (posDeg G v : ℝ) ≤ (posDeg G u : ℝ) / ε :=
  Iff.rfl

lemma isDegreeSimilar_self {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (u : V) :
    IsDegreeSimilar G ε u u := by
  have hd : (0 : ℝ) ≤ (posDeg G u : ℝ) := Nat.cast_nonneg _
  exact ⟨by nlinarith, (le_div_iff₀ hε₀).mpr (by nlinarith)⟩

lemma isDegreeSimilar_symm {ε : ℝ} (hε₀ : 0 < ε) {u v : V} (h : IsDegreeSimilar G ε u v) :
    IsDegreeSimilar G ε v u := by
  rw [isDegreeSimilar_iff] at h ⊢
  exact ⟨by have := (le_div_iff₀ hε₀).mp h.2; linarith, (le_div_iff₀ hε₀).mpr (by linarith [h.1])⟩

end DegreeSimilarity

section EpsSimilarAndEpsLarge

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Self-loop-inclusive positive neighborhood $N^+(v) = \{v\} \cup N_G(v)$ of a vertex $v$. -/
@[expose] def posNeigh (v : V) : Finset V := insert v (G.neighborFinset v)

lemma posNeigh_def (v : V) : posNeigh G v = insert v (G.neighborFinset v) := rfl

@[simp] lemma mem_posNeigh_iff {v u : V} : u ∈ posNeigh G v ↔ u = v ∨ G.Adj v u := by
  simp [posNeigh_def]

@[simp] lemma card_posNeigh (v : V) : #(posNeigh G v) = posDeg G v := by
  rw [posNeigh_def, card_insert_of_notMem (G.notMem_neighborFinset_self v),
    card_neighborFinset_eq_degree, posDeg_def]

lemma card_posNeigh_inter (v : V) (S : Finset V) : #(posNeigh G v ∩ S) = posDegIn G v S := by
  rw [posDegIn_eq_card_filter]; congr 1; ext u; simp [and_comm]

/-- Common self-loop-inclusive positive neighbors of `u` and `v` degree-similar to both. -/
@[expose] noncomputable def degSimilarCommonNeighbors (ε : ℝ) (u v : V) : Finset V := by
  classical
  exact (posNeigh G u ∩ posNeigh G v).filter fun w ↦
    IsDegreeSimilar G ε u w ∧ IsDegreeSimilar G ε v w

lemma mem_degSimilarCommonNeighbors_iff (ε : ℝ) (u v w : V) :
    w ∈ degSimilarCommonNeighbors G ε u v ↔
      (w = u ∨ G.Adj u w) ∧ (w = v ∨ G.Adj v w) ∧
        IsDegreeSimilar G ε u w ∧ IsDegreeSimilar G ε v w := by
  classical
  simp only [degSimilarCommonNeighbors, mem_filter, mem_inter, mem_posNeigh_iff, and_assoc]

/-- $\varepsilon$-similar preclustering predicate with explicit atom-density constants
$c_1, c_2 \ge 0$. -/
@[expose] def IsEpsSimilarPreclustering (atoms : Finset (Finset V)) (adm : SimpleGraph V)
    [DecidableRel adm.Adj] (ε c₁ c₂ : ℝ) : Prop :=
  IsProperPreclustering atoms adm ∧ (0 < ε ∧ ε ≤ 1 ∧ 0 ≤ c₁ ∧ 0 ≤ c₂) ∧
    (∀ v : V, (adm.degree v : ℝ) ≤ 2 * ε⁻¹ ^ 3 * (posDeg G v : ℝ)) ∧
    (∀ u v : V, adm.Adj u v → (posDeg G u : ℝ) ≤ 2 * ε⁻¹ * (posDeg G v : ℝ) ∧
      ε * min (posDeg G u : ℝ) (posDeg G v : ℝ) ≤ (#(degSimilarCommonNeighbors G ε u v) : ℝ)) ∧
    (∀ K ∈ atoms, ∀ v ∈ K, (1 - c₁ * ε) * (#K : ℝ) ≤ (posDegIn G v K : ℝ) ∧
      ((posDeg G v - posDegIn G v K : ℕ) : ℝ) ≤ c₂ * ε * (#K : ℝ))

lemma isEpsSimilarPreclustering_iff (atoms : Finset (Finset V)) (adm : SimpleGraph V)
    [DecidableRel adm.Adj] (ε c₁ c₂ : ℝ) :
    IsEpsSimilarPreclustering G atoms adm ε c₁ c₂ ↔
      IsProperPreclustering atoms adm ∧ (0 < ε ∧ ε ≤ 1 ∧ 0 ≤ c₁ ∧ 0 ≤ c₂) ∧
        (∀ v : V, (adm.degree v : ℝ) ≤ 2 * ε⁻¹ ^ 3 * (posDeg G v : ℝ)) ∧
        (∀ u v : V, adm.Adj u v → (posDeg G u : ℝ) ≤ 2 * ε⁻¹ * (posDeg G v : ℝ) ∧
          ε * min (posDeg G u : ℝ) (posDeg G v : ℝ) ≤
            (#(degSimilarCommonNeighbors G ε u v) : ℝ)) ∧
        (∀ K ∈ atoms, ∀ v ∈ K, (1 - c₁ * ε) * (#K : ℝ) ≤ (posDegIn G v K : ℝ) ∧
          ((posDeg G v - posDegIn G v K : ℕ) : ℝ) ≤ c₂ * ε * (#K : ℝ)) := Iff.rfl

/-- The empty preclustering `(∅, ⊥)` is $\varepsilon$-similar with $c_1 = c_2 = 0$ for every
$\varepsilon \in (0, 1]$. -/
lemma isEpsSimilarPreclustering_empty {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    IsEpsSimilarPreclustering G ∅ ⊥ ε 0 0 := by
  refine ⟨isProperPreclustering_empty, ⟨hε₀, hε₁, le_rfl, le_rfl⟩, fun v ↦ ?_,
    fun _ _ h ↦ False.elim h, fun _ hK ↦ False.elim (notMem_empty _ hK)⟩
  rw [degree_bot_eq_zero v, Nat.cast_zero]; positivity

/-- $\varepsilon$-large cluster predicate with respect to a preclustering `(atoms, adm)`. -/
@[expose] def IsEpsLargeCluster (atoms : Finset (Finset V)) (adm : SimpleGraph V)
    (ε : ℝ) (C : Finset V) : Prop :=
  DoesNotSplitAtoms atoms C ∧ (∀ u ∈ C, ∀ v ∈ C, ¬ IsNonAdmissiblePair atoms adm u v) ∧
    (1 < #C → ∀ v ∈ C, ε * (posDeg G v : ℝ) ≤ (#C : ℝ))

lemma isEpsLargeCluster_iff (atoms : Finset (Finset V)) (adm : SimpleGraph V)
    (ε : ℝ) (C : Finset V) :
    IsEpsLargeCluster G atoms adm ε C ↔
      DoesNotSplitAtoms atoms C ∧ (∀ u ∈ C, ∀ v ∈ C, ¬ IsNonAdmissiblePair atoms adm u v) ∧
        (1 < #C → ∀ v ∈ C, ε * (posDeg G v : ℝ) ≤ (#C : ℝ)) := Iff.rfl

/-- $\varepsilon$-large clustering predicate: every cluster in the partition is
$\varepsilon$-large. -/
@[expose] def IsEpsLargeClustering (atoms : Finset (Finset V)) (adm : SimpleGraph V)
    (ε : ℝ) (C : Finpartition (Finset.univ : Finset V)) : Prop :=
  ∀ S ∈ C.parts, IsEpsLargeCluster G atoms adm ε S

lemma isEpsLargeClustering_iff (atoms : Finset (Finset V)) (adm : SimpleGraph V)
    (ε : ℝ) (C : Finpartition (Finset.univ : Finset V)) :
    IsEpsLargeClustering G atoms adm ε C ↔ ∀ S ∈ C.parts, IsEpsLargeCluster G atoms adm ε S :=
  Iff.rfl

lemma isEpsLargeCluster_singleton_of_isSingletonAtom {atoms : Finset (Finset V)}
    {adm : SimpleGraph V} {ε : ℝ} {v : V} (hv : IsSingletonAtom atoms v) :
    IsEpsLargeCluster G atoms adm ε {v} := by
  refine ⟨fun u hu ↦ ?_, fun u hu w hw hnon ↦ ?_, fun hcard ↦ by simp at hcard⟩
  · rw [mem_singleton.mp hu, atomOf_eq_singleton_of_notMem hv]
  · rw [mem_singleton] at hu hw; exact hnon.1 (hu.trans hw.symm)

end EpsSimilarAndEpsLarge

/-! ### Unconditional zero-cost preclustering theorem -/

section ZeroCostPreclustering

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma posDeg_and_posDegIn_eq_card_of_clusterCost_eq_zero {S : Finset V}
    (hcost : clusterCost G S = 0) {v : V} (hv : v ∈ S) :
    posDegIn G v S = #S ∧ posDeg G v = #S := by
  rw [clusterCost_def] at hcost
  have hnn1 : (0 : ℝ) ≤ (#(G.interedges S Sᶜ) : ℝ) := Nat.cast_nonneg _
  have hnn2 : (0 : ℝ) ≤ (#(Gᶜ.interedges S S) : ℝ) := Nat.cast_nonneg _
  have hpos0 : #(G.interedges S Sᶜ) = 0 := by
    exact_mod_cast (by linarith : (#(G.interedges S Sᶜ) : ℝ) = 0)
  have hneg0 : #(Gᶜ.interedges S S) = 0 := by
    exact_mod_cast (by linarith : (#(Gᶜ.interedges S S) : ℝ) = 0)
  have hsub : G.neighborFinset v ⊆ S := fun u hu ↦ by
    by_contra huS
    have hmem : (v, u) ∈ G.interedges S Sᶜ :=
      G.mk_mem_interedges_iff.mpr ⟨hv, mem_compl.mpr huS, (mem_neighborFinset G v u).mp hu⟩
    rw [card_eq_zero] at hpos0; exact notMem_empty _ (hpos0 ▸ hmem)
  have hposEq : posDegIn G v S = posDeg G v := by
    rw [posDegIn_def, inter_eq_left.mpr hsub, card_neighborFinset_eq_degree, posDeg_def]
    simp [hv]
  have hnegEq : negDegIn G v S = 0 := by
    rw [negDegIn_def, card_eq_zero, filter_eq_empty_iff]
    intro u huS ⟨hne, hnadj⟩
    have hmem : (v, u) ∈ Gᶜ.interedges S S :=
      Gᶜ.mk_mem_interedges_iff.mpr ⟨hv, huS, ⟨hne.symm, hnadj⟩⟩
    rw [card_eq_zero] at hneg0; exact notMem_empty _ (hneg0 ▸ hmem)
  have hpart := posDegIn_add_negDegIn_eq_card G v S
  exact ⟨by omega, by omega⟩

/-- For any zero-cost clustering `C` and $\varepsilon \in (0, 1]$, taking the non-singleton parts
of `C` as atoms with empty admissible graph yields an $\varepsilon$-similar preclustering with
$c_1 = c_2 = 0$ for which `C` is $\varepsilon$-large. -/
theorem ofClustering_isEpsSimilar_and_isEpsLarge {C : Finpartition (Finset.univ : Finset V)}
    (hcost : clusteringCost G C = 0) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    let atoms := C.parts.filter (2 ≤ #·)
    IsEpsSimilarPreclustering G atoms ⊥ ε 0 0 ∧ IsEpsLargeClustering G atoms ⊥ ε C := by
  intro atoms
  have hprop : IsProperPreclustering atoms (⊥ : SimpleGraph V) :=
    ⟨fun _ hK ↦ (mem_filter.mp hK).2,
      C.disjoint.subset fun _ hK ↦ (mem_filter.mp hK).1, fun _ _ h ↦ False.elim h⟩
  have hpart0 : ∀ S ∈ C.parts, clusterCost G S = 0 := fun S hS ↦
    (sum_eq_zero_iff_of_nonneg fun T _ ↦ clusterCost_nonneg G T).mp
      (by rwa [← clusteringCost_def]) S hS
  constructor
  · refine ⟨hprop, ⟨hε₀, hε₁, le_rfl, le_rfl⟩, fun v ↦ ?_, fun _ _ h ↦ False.elim h,
      fun K hK v hv ↦ ?_⟩
    · rw [degree_bot_eq_zero v, Nat.cast_zero]; positivity
    · obtain ⟨hin, hdeg⟩ := posDeg_and_posDegIn_eq_card_of_clusterCost_eq_zero G
        (hpart0 K (mem_filter.mp hK).1) hv
      rw [hin, hdeg, Nat.sub_self, Nat.cast_zero]; exact ⟨by linarith, by linarith⟩
  · intro S hS; refine ⟨?_, fun u hu v hv hnon ↦ ?_, fun _ v hv ↦ ?_⟩
    · rw [doesNotSplitAtoms_iff_forall_atoms hprop]
      intro K hK; by_cases hKS : K = S
      · exact Or.inl (hKS ▸ Subset.rfl)
      · exact Or.inr (C.disjoint (mem_filter.mp hK).1 hS hKS)
    · exact hnon.2.1 ⟨hnon.1, S,
        mem_filter.mpr ⟨hS, one_lt_card_iff.mpr ⟨u, v, hu, hv, hnon.1⟩⟩, hu, hv⟩
    · rw [(posDeg_and_posDegIn_eq_card_of_clusterCost_eq_zero G (hpart0 S hS) hv).2]
      have hSnn : (0 : ℝ) ≤ (#S : ℝ) := Nat.cast_nonneg _; nlinarith

/-- Unconditional zero-cost preclustering theorem: whenever `optCost G = 0` and
$0 < \varepsilon \le 1$, taking $\mathcal{K} = \{S \in \mathrm{OPT} \mid |S| \ge 2\}$ and
$E_{\mathrm{adm}} = \emptyset$ produces an $\varepsilon$-similar preclustering with $c_1 = c_2 = 0$
for which `optClustering G` is $\varepsilon$-large. -/
theorem exists_preclustering_of_optCost_eq_zero (hopt : optCost G = 0)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ atoms : Finset (Finset V),
      IsEpsSimilarPreclustering G atoms ⊥ ε 0 0 ∧
        IsEpsLargeClustering G atoms ⊥ ε (optClustering G) :=
  ⟨(optClustering G).parts.filter (2 ≤ #·),
    ofClustering_isEpsSimilar_and_isEpsLarge G
      (by rw [clusteringCost_optClustering, hopt]) hε₀ hε₁⟩

end ZeroCostPreclustering

/-! ### Positive non-degenerate and negative sharpness witnesses -/

section Witnesses

private def pathGraphFin3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

private local instance instDecidableRelPathGraphFin3 : DecidableRel pathGraphFin3.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))

private def oneEdgeGraphFin3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

private local instance instDecidableRelOneEdgeGraphFin3 : DecidableRel oneEdgeGraphFin3.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)))

/-- Positive non-degenerate witness with nonempty `atoms`: on the path graph `0 - 1 - 2` over
`Fin 3`, the preclustering with `atoms = {{0, 1}}` and `adm = ⊥` is `(1 / 2)`-similar with
`c₁ = 0` and `c₂ = 1`. -/
theorem exists_isEpsSimilarPreclustering_nonempty_atoms_fin3 :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (atoms : Finset (Finset (Fin 3))),
      atoms.Nonempty ∧ IsEpsSimilarPreclustering G atoms ⊥ (1 / 2 : ℝ) 0 1 := by
  refine ⟨pathGraphFin3, instDecidableRelPathGraphFin3, {{0, 1}}, ⟨{0, 1}, mem_singleton_self _⟩,
    ?_, ⟨by norm_num, by norm_num, le_rfl, by norm_num⟩, fun v ↦ ?_, fun _ _ h ↦ False.elim h,
    fun K hK v hv ↦ ?_⟩
  · refine ⟨fun K hK ↦ ?_, fun K₁ hK₁ K₂ hK₂ hne ↦ ?_, fun _ _ h ↦ False.elim h⟩
    · rw [mem_singleton.mp hK]; decide
    · rw [mem_coe, mem_singleton] at hK₁ hK₂; exact False.elim (hne (hK₁.trans hK₂.symm))
  · rw [degree_bot_eq_zero v, Nat.cast_zero]; positivity
  · rw [mem_singleton.mp hK] at hv ⊢
    have hcard : (#({0, 1} : Finset (Fin 3)) : ℝ) = 2 := by
      exact_mod_cast (by decide : #({0, 1} : Finset (Fin 3)) = 2)
    have hin : (posDegIn pathGraphFin3 v {0, 1} : ℝ) = 2 := by
      exact_mod_cast (show posDegIn pathGraphFin3 v {0, 1} = 2 by
        fin_cases v <;> simp at hv <;> decide)
    have hsub : ((posDeg pathGraphFin3 v - posDegIn pathGraphFin3 v {0, 1} : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast (show posDeg pathGraphFin3 v - posDegIn pathGraphFin3 v {0, 1} ≤ 1 by
        fin_cases v <;> simp at hv <;> decide)
    rw [hcard, hin]; exact ⟨by norm_num, by linarith⟩

/-- Positive non-degenerate witness with nonempty `adm`: on the one-edge graph `{0, 1}` over
`Fin 3`, taking `atoms = ∅` and `adm = G` yields a `(1 / 2)`-similar preclustering with
`c₁ = c₂ = 0`. -/
theorem exists_isEpsSimilarPreclustering_nonempty_adm_fin3 :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj)
      (adm : SimpleGraph (Fin 3)) (_ : DecidableRel adm.Adj),
      (∃ u v : Fin 3, adm.Adj u v) ∧ IsEpsSimilarPreclustering G ∅ adm (1 / 2 : ℝ) 0 0 := by
  refine ⟨oneEdgeGraphFin3, instDecidableRelOneEdgeGraphFin3,
    oneEdgeGraphFin3, instDecidableRelOneEdgeGraphFin3,
    ⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩, ?_, ⟨by norm_num, by norm_num, le_rfl, le_rfl⟩,
    fun v ↦ ?_, fun u v hadm ↦ ?_, fun _ hK ↦ False.elim (notMem_empty _ hK)⟩
  · exact ⟨fun _ h ↦ False.elim (notMem_empty _ h), fun _ h ↦ False.elim (notMem_empty _ h),
      fun _ _ _ ↦ Or.inl (by simp)⟩
  · have hdeg : (oneEdgeGraphFin3.degree v : ℝ) ≤ 1 := by
      exact_mod_cast (show oneEdgeGraphFin3.degree v ≤ 1 by fin_cases v <;> decide)
    have hpos : (1 : ℝ) ≤ (posDeg oneEdgeGraphFin3 v : ℝ) := by
      exact_mod_cast one_le_posDeg oneEdgeGraphFin3 v
    nlinarith
  · have hdu : (posDeg oneEdgeGraphFin3 u : ℝ) = 2 := by
      exact_mod_cast (show posDeg oneEdgeGraphFin3 u = 2 by
        rcases hadm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    have hdv : (posDeg oneEdgeGraphFin3 v : ℝ) = 2 := by
      exact_mod_cast (show posDeg oneEdgeGraphFin3 v = 2 by
        rcases hadm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    have hmem : u ∈ degSimilarCommonNeighbors oneEdgeGraphFin3 (1 / 2 : ℝ) u v := by
      rw [mem_degSimilarCommonNeighbors_iff]
      refine ⟨Or.inl rfl, Or.inr (oneEdgeGraphFin3.symm.symm _ _ hadm),
        isDegreeSimilar_self oneEdgeGraphFin3 (by norm_num) (by norm_num) u, ?_⟩
      rw [isDegreeSimilar_iff, hdu, hdv]; norm_num
    have hcard : (1 : ℝ) ≤ (#(degSimilarCommonNeighbors oneEdgeGraphFin3 (1 / 2 : ℝ) u v) : ℝ) :=
      by exact_mod_cast (card_pos.mpr ⟨u, hmem⟩)
    rw [hdu, hdv, min_self]; exact ⟨by norm_num, by linarith⟩

/-- Negative sharpness witness: any preclustering containing a singleton atom `{v}` fails
`IsProperPreclustering`. -/
theorem not_isProperPreclustering_of_singleton_atom {V : Type*} [DecidableEq V]
    {atoms : Finset (Finset V)} {adm : SimpleGraph V} {v : V} (hv : {v} ∈ atoms) :
    ¬ IsProperPreclustering atoms adm := fun hP ↦ by
  have h := hP.1 {v} hv; simp at h

/-- Negative sharpness witness: any admissible edge between two vertices in `atomVertices atoms`
violates `IsEpsSimilarPreclustering`. -/
theorem not_isEpsSimilarPreclustering_of_adm_between_atoms {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {atoms : Finset (Finset V)} {adm : SimpleGraph V} [DecidableRel adm.Adj]
    {ε c₁ c₂ : ℝ} {u v : V} (hadm : adm.Adj u v)
    (hu : u ∈ atomVertices atoms) (hv : v ∈ atomVertices atoms) :
    ¬ IsEpsSimilarPreclustering G atoms adm ε c₁ c₂ := fun h ↦
  (h.1.2.2 u v hadm).elim (· hu) (· hv)

/-- Negative sharpness witness: any subset containing a non-admissible pair fails
`IsEpsLargeCluster`. -/
theorem not_isEpsLargeCluster_of_nonAdmissiblePair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {atoms : Finset (Finset V)} {adm : SimpleGraph V} {ε : ℝ} {C : Finset V}
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) (hnon : IsNonAdmissiblePair atoms adm u v) :
    ¬ IsEpsLargeCluster G atoms adm ε C := fun h ↦
  h.2.1 u hu v hv hnon

end Witnesses

end PaperLib.Optimization.CorrelationClustering
