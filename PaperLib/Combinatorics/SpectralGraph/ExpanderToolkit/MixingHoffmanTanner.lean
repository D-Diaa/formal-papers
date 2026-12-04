module

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.RamanujanGraph
public import PaperLib.Combinatorics.SpectralGraph.NormalizedCheeger
public import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Diam

import PaperLib.Combinatorics.SimpleGraph.DistancePower
import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra

/-!
# Expander Mixing Lemma, Bilu--Linial Converse, Hoffman Ratio Bound, Tanner Expansion, and Diameter

Spectral expander toolkit for finite regular and biregular bipartite graphs on
`SimpleGraph.Spectrum`, `RamanujanGraph`, and `NormalizedCheeger` (standard Lean axioms).

## Main declarations

- `orderedEdgesBetween`, `secondAbsEigenvalue`, `secondBipartiteEigenvalue`
- `expander_mixing_lemma`, `expander_mixing_lemma_weak`, `expander_mixing_biregular`,
  `bilu_linial_converse_secondAbsEigenvalue`
- `independentSet_le_of_expander_mixing`, `indepNum_le_of_expander_mixing`,
  `hoffman_ratio_independence_bound`, `hoffman_indepNum_le`, `hoffman_colorable_lowerBound`,
  `hoffman_chromaticNumber_lowerBound`
- `tanner_vertexExpansion_mul_ge`, `tanner_vertexExpansion_lowerBound`,
  `connected_of_secondAbsEigenvalue_lt`, `expander_diameter_upperBound`, sharpness witnesses
-/

public section

namespace SimpleGraph.ExpanderToolkit

open Finset
open scoped BigOperators Matrix

/-! ### 1. Ordered Edge Counts -/

section OrderedEdges
variable {V : Type*}

/-- The number of ordered adjacent pairs `(u, v) ∈ S × T` in a simple graph `G`. -/
@[expose] def orderedEdgesBetween (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) : ℕ :=
  (Rel.interedges G.Adj S T).card

/-- Definitional expansion of `orderedEdgesBetween`. -/
theorem orderedEdgesBetween_def (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    orderedEdgesBetween G S T = (Rel.interedges G.Adj S T).card := rfl

/-- There are no ordered edges leaving the empty vertex set. -/
@[simp] theorem orderedEdgesBetween_empty_left (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) : orderedEdgesBetween G ∅ T = 0 := by simp [orderedEdgesBetween_def]

/-- There are no ordered edges entering the empty vertex set. -/
@[simp] theorem orderedEdgesBetween_empty_right (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : orderedEdgesBetween G S ∅ = 0 := by
  simp [orderedEdgesBetween_def, Finset.eq_empty_iff_forall_notMem, Rel.mem_interedges_iff]

/-- Ordered edge counts are symmetric in the two endpoint sets for undirected simple graphs. -/
theorem orderedEdgesBetween_symm (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    orderedEdgesBetween G S T = orderedEdgesBetween G T S := by
  have hmem : ∀ {A B : Finset V} {p : V × V},
      p ∈ Rel.interedges G.Adj A B → (p.2, p.1) ∈ Rel.interedges G.Adj B A := fun hp ↦ by
    simp only [Rel.mem_interedges_iff] at hp ⊢; exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
  exact Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun _ ↦ hmem)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    (fun _ hp ↦ ⟨_, hmem hp, rfl⟩)

/-- Ordered edges inside `S × S` equal twice the undirected edge count of `G.induce S`. -/
theorem orderedEdgesBetween_self_eq_two_mul_card_edgeFinset_induce (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    orderedEdgesBetween G S S = 2 * (G.induce (S : Set V)).edgeFinset.card := by
  rw [orderedEdgesBetween_def, show (Rel.interedges G.Adj S S).card =
      (G.toDigraph.interedges S S).card by
    congr 1; ext ⟨u, v⟩; simp [Rel.mem_interedges_iff, Digraph.mem_interedges_iff],
    G.card_interedges_self_eq_two_mul_card_edgeFinset_induce S]

/-- An independent vertex set spans zero internal ordered edges. -/
theorem orderedEdgesBetween_eq_zero_of_isIndepSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) : orderedEdgesBetween G S S = 0 := by
  simp only [orderedEdgesBetween_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
    Rel.mem_interedges_iff]
  exact fun _ h ↦ hS h.1 h.2.1 (G.ne_of_adj h.2.2) h.2.2

/-- Quadratic-form identity `e(S, T) = 1_Sᵀ A_G 1_T` over `ℝ`. -/
theorem natCast_orderedEdgesBetween_eq_dotProduct [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    (orderedEdgesBetween G S T : ℝ) = (fun u ↦ if u ∈ S then (1 : ℝ) else 0) ⬝ᵥ
      (G.adjMatrix ℝ *ᵥ fun v ↦ if v ∈ T then (1 : ℝ) else 0) := by
  rw [orderedEdgesBetween_def, show Rel.interedges G.Adj S T = (Finset.univ ×ˢ Finset.univ).filter
      fun p : V × V ↦ p.1 ∈ S ∧ p.2 ∈ T ∧ G.Adj p.1 p.2 by
      ext ⟨u, v⟩; simp [Rel.mem_interedges_iff], Finset.card_filter, Finset.sum_product]
  push_cast; simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ T <;> by_cases hadj : G.Adj u v <;> simp [hu, hv, hadj]

end OrderedEdges

/-! ### 2. Second Absolute Eigenvalue and Bipartite Second Eigenvalue -/

section SecondEigenvalues
variable {V : Type*} [Fintype V]

private lemma zero_sum_indicator_dot [DecidableEq V] (S : Finset V) (hV : Fintype.card V ≠ 0) :
    let n : ℝ := (Fintype.card V : ℝ)
    let x : V → ℝ := fun u ↦ (if u ∈ S then (1 : ℝ) else 0) - (#S : ℝ) / n
    (∑ u : V, x u = 0) ∧ x ⬝ᵥ x = (#S : ℝ) * (1 - (#S : ℝ) / n) := by
  intro n x; have hn : n ≠ 0 := Nat.cast_ne_zero.mpr hV
  have hs : ∑ u : V, (if u ∈ S then (1 : ℝ) else 0) = (#S : ℝ) := by simp
  refine ⟨by simp only [x, Finset.sum_sub_distrib, hs, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]; change (#S : ℝ) - n * ((#S : ℝ) / n) = 0; field_simp [hn]; ring, ?_⟩
  have hexp : ∀ u : V, x u * x u = (if u ∈ S then (1 : ℝ) else 0) -
      2 * ((#S : ℝ) / n) * (if u ∈ S then (1 : ℝ) else 0) + ((#S : ℝ) / n) ^ 2 := fun u ↦ by
    dsimp only [x]; by_cases hu : u ∈ S <;> simp [hu] <;> ring
  simp only [dotProduct, hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (#S : ℝ) - 2 * ((#S : ℝ) / n) * (#S : ℝ) + n * ((#S : ℝ) / n) ^ 2 = _
  field_simp [hn]; ring

private lemma adjMatrix_mulVec_const_regular {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (c : ℝ) :
    G.adjMatrix ℝ *ᵥ (fun _ : V ↦ c) = fun _ : V ↦ (d : ℝ) * c := funext fun u ↦ by
  simpa [Function.const_apply] using
    G.adjMatrix_mulVec_const_apply_of_regular (α := ℝ) (a := c) hreg (v := u)

private lemma adjMatrix_mulVec_ones_regular {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    G.adjMatrix ℝ *ᵥ (fun _ : V ↦ (1 : ℝ)) = (d : ℝ) • fun _ : V ↦ (1 : ℝ) := by
  rw [adjMatrix_mulVec_const_regular hreg 1]; ext u; simp

private lemma dotProduct_const_left (c : ℝ) (w : V → ℝ) :
    (fun _ : V ↦ c) ⬝ᵥ w = c * ∑ u : V, w u := by simp [dotProduct, Finset.mul_sum]

private lemma dotProduct_const_right (w : V → ℝ) (c : ℝ) :
    w ⬝ᵥ (fun _ : V ↦ c) = (∑ u : V, w u) * c := by simp [dotProduct, Finset.sum_mul]

private lemma dotProduct_const_const (c₁ c₂ : ℝ) :
    (fun _ : V ↦ c₁) ⬝ᵥ (fun _ : V ↦ c₂) = (Fintype.card V : ℝ) * (c₁ * c₂) := by simp [dotProduct]

private lemma sum_adjMatrix_mulVec_regular {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (w : V → ℝ) :
    ∑ u : V, (G.adjMatrix ℝ *ᵥ w) u = (d : ℝ) * ∑ u : V, w u := by
  have := congrArg (· ⬝ᵥ w) (adjMatrix_mulVec_const_regular hreg 1)
  rw [← SimpleGraph.transpose_adjMatrix, Matrix.mulVec_transpose,
    ← Matrix.dotProduct_mulVec] at this
  simpa [dotProduct, ← Finset.mul_sum] using this

private lemma eq_zero_of_dotProduct_self_le_zero {x : V → ℝ} (hx : x ⬝ᵥ x ≤ 0) : x = 0 :=
  funext fun u ↦ mul_self_eq_zero.mp (le_antisymm ((Finset.single_le_sum
    (fun z _ ↦ mul_self_nonneg (x z)) (Finset.mem_univ u)).trans hx) (mul_self_nonneg _))

private lemma two_le_card_of_zero_sum_ne_zero {f : V → ℝ} (h0 : Fintype.card V ≠ 0)
    (hs : ∑ a : V, f a = 0) (hn : √(f ⬝ᵥ f) ≠ 0) : 2 ≤ Fintype.card V := by
  by_contra hlt; obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp (by omega : Fintype.card V = 1)
  have hf0 : f a₀ = 0 := by rwa [ha₀, Finset.sum_singleton] at hs
  exact hn (by simp [dotProduct, ha₀, hf0])

private lemma adjSpectralRadius_eq_of_isRegularOfDegree [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) : G.adjSpectralRadius = (d : ℝ) :=
  SimpleGraph.adjSpectralRadius_def G ▸ Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
    (fun _ _ ↦ by simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num)
    (fun _ ↦ zero_lt_one) (adjMatrix_mulVec_ones_regular hreg)

variable [DecidableEq V]

private lemma adjMatrix_pow_mulVec_const {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (k : ℕ) (c : ℝ) :
    (G.adjMatrix ℝ) ^ k *ᵥ (fun _ : V ↦ c) = fun _ : V ↦ (d : ℝ) ^ k * c := by
  induction k with
  | zero => ext u; simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, adjMatrix_mulVec_const_regular hreg]; ext u; ring

private lemma adjEigenvalues_zero_eq_of_isRegularOfDegree [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = (d : ℝ) := by
  rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero, adjSpectralRadius_eq_of_isRegularOfDegree hreg]

/-- Max absolute nontrivial real adjacency eigenvalue `max_{i ≥ 1} |λᵢ|` (or `0` if `|V| ≤ 1`). -/
@[expose] noncomputable def secondAbsEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  if h : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 0 < (i : ℕ)).Nonempty then
    (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 0 < (i : ℕ)).sup' h fun i ↦
      |G.adjEigenvalues i|
  else 0

/-- Definitional expansion of `secondAbsEigenvalue`. -/
theorem secondAbsEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    secondAbsEigenvalue G =
      if h : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 0 < (i : ℕ)).Nonempty then
        (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 0 < (i : ℕ)).sup' h fun i ↦
          |G.adjEigenvalues i|
      else 0 := rfl

/-- `secondAbsEigenvalue G` is always nonnegative. -/
theorem secondAbsEigenvalue_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ secondAbsEigenvalue G := by
  rw [secondAbsEigenvalue_def]; split_ifs with h
  · exact (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |G.adjEigenvalues j|) h.choose_spec)
  · exact le_rfl

/-- Every nontrivial real adjacency eigenvalue satisfies `|λᵢ| ≤ secondAbsEigenvalue G`. -/
theorem abs_adjEigenvalues_le_secondAbsEigenvalue {G : SimpleGraph V} [DecidableRel G.Adj]
    {i : Fin (Fintype.card V)} (hi : 0 < (i : ℕ)) :
    |G.adjEigenvalues i| ≤ secondAbsEigenvalue G := by
  have hm : i ∈ Finset.univ.filter fun j : Fin (Fintype.card V) ↦ 0 < (j : ℕ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  rw [secondAbsEigenvalue_def, dite_eq_left_of_eq_true (eq_true ⟨i, hm⟩)]
  exact Finset.le_sup' (fun j ↦ |G.adjEigenvalues j|) hm

/-- Characterization of upper bounds on `secondAbsEigenvalue G` by nonnegative `M`. -/
theorem secondAbsEigenvalue_le_iff (G : SimpleGraph V) [DecidableRel G.Adj] {M : ℝ} (hM : 0 ≤ M) :
    secondAbsEigenvalue G ≤ M ↔
      ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |G.adjEigenvalues i| ≤ M := by
  refine ⟨fun h i hi ↦ (abs_adjEigenvalues_le_secondAbsEigenvalue hi).trans h, fun h ↦ ?_⟩
  rw [secondAbsEigenvalue_def]; split_ifs with hne
  exacts [Finset.sup'_le hne _ fun i hi ↦ h i (Finset.mem_filter.mp hi).2, hM]

/-- On any graph with at least two vertices, `secondAbsEigenvalue G` equals `max λ₁ (-λ_{n-1})`. -/
theorem secondAbsEigenvalue_eq_max_of_two_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) : secondAbsEigenvalue G =
      max (G.adjEigenvalues ⟨1, hV⟩) (-G.adjEigenvalues ⟨Fintype.card V - 1, by omega⟩) := by
  let i₁ : Fin (Fintype.card V) := ⟨1, hV⟩
  let iL : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  have h1L := G.adjEigenvalues_antitone (Fin.le_def.mpr (by dsimp [i₁, iL]; omega) : i₁ ≤ iL)
  have hnn : 0 ≤ max (G.adjEigenvalues i₁) (-G.adjEigenvalues iL) := by
    rcases le_total 0 (G.adjEigenvalues i₁) with h | h
    · exact h.trans (le_max_left _ _)
    · exact (by linarith : 0 ≤ -G.adjEigenvalues iL).trans (le_max_right _ _)
  refine le_antisymm ((secondAbsEigenvalue_le_iff G hnn).mpr fun i hi ↦ abs_le.mpr
    ⟨by linarith [G.adjEigenvalues_antitone (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt) : i ≤ iL),
      le_max_right (G.adjEigenvalues i₁) (-G.adjEigenvalues iL)],
     (G.adjEigenvalues_antitone (Fin.le_def.mpr hi : i₁ ≤ i)).trans (le_max_left _ _)⟩)
    (max_le ((le_abs_self _).trans
      (abs_adjEigenvalues_le_secondAbsEigenvalue (i := i₁) (by simp [i₁])))
      ((neg_le_abs _).trans
        (abs_adjEigenvalues_le_secondAbsEigenvalue (i := iL) (by dsimp [iL]; omega))))

/-- For any `d`-regular graph, `secondAbsEigenvalue G ≤ d`. -/
theorem secondAbsEigenvalue_le_of_isRegularOfDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) : secondAbsEigenvalue G ≤ (d : ℝ) :=
  (secondAbsEigenvalue_le_iff G (Nat.cast_nonneg d)).mpr fun i _ ↦
    have : Nonempty V :=
      Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero fun _ ↦ absurd i.isLt (by omega))
    adjSpectralRadius_eq_of_isRegularOfDegree hreg ▸ G.abs_adjEigenvalues_le_adjSpectralRadius i

/-- For any nonempty `d`-regular graph with `0 < d`, `secondAbsEigenvalue G > 0`. -/
theorem secondAbsEigenvalue_pos_of_isRegularOfDegree [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    0 < secondAbsEigenvalue G := by
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hrest : ∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i = -(d : ℝ) := by
    have := G.sum_adjEigenvalues_eq_zero; have := adjEigenvalues_zero_eq_of_isRegularOfDegree hreg
    have := Finset.add_sum_erase Finset.univ G.adjEigenvalues (Finset.mem_univ i₀); linarith
  obtain ⟨i, hi_mem, hi_neg⟩ : ∃ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i < 0 := by
    by_contra h; push Not at h; linarith [Finset.sum_nonneg h, Nat.cast_pos (α := ℝ).mpr hd]
  exact (abs_pos.mpr hi_neg.ne).trans_le (abs_adjEigenvalues_le_secondAbsEigenvalue
    (Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hi_mem).1 (Fin.ext h0)))

/-- Every connected `d`-regular graph is a `(d, secondAbsEigenvalue G)`-spectral expander. -/
theorem isSpectralExpander_secondAbsEigenvalue {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hconn : G.Connected) :
    G.IsSpectralExpander d (secondAbsEigenvalue G) :=
  (G.isSpectralExpander_iff d (secondAbsEigenvalue G)).mpr
    ⟨secondAbsEigenvalue_nonneg G, hreg, hconn, fun _ ↦ abs_adjEigenvalues_le_secondAbsEigenvalue⟩

/-- Second largest real adjacency eigenvalue `λ₁` for bipartite graphs (`0` when `|V| < 3`). -/
@[expose] noncomputable def secondBipartiteEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℝ :=
  if h : 3 ≤ Fintype.card V then G.adjEigenvalues ⟨1, by omega⟩ else 0

/-- Definitional expansion of `secondBipartiteEigenvalue`. -/
theorem secondBipartiteEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    secondBipartiteEigenvalue G =
      if h : 3 ≤ Fintype.card V then G.adjEigenvalues ⟨1, by omega⟩ else 0 := rfl

/-- For any bipartite simple graph `G`, `secondBipartiteEigenvalue G ≥ 0`. -/
theorem secondBipartiteEigenvalue_nonneg {G : SimpleGraph V} [DecidableRel G.Adj]
    (hbip : G.IsBipartite) : 0 ≤ secondBipartiteEigenvalue G := by
  rw [secondBipartiteEigenvalue_def]; split_ifs with h
  · let i₁ : Fin (Fintype.card V) := ⟨1, by omega⟩
    have := SimpleGraph.IsBipartite.adjEigenvalues_rev hbip i₁
    have := G.adjEigenvalues_antitone
      (by simp only [Fin.le_def, Fin.val_rev, i₁]; omega : i₁ ≤ Fin.rev i₁)
    linarith
  · exact le_rfl

/-! ### Private Spectral Decomposition Core -/

private noncomputable def adjEigBasis (G : SimpleGraph V) [DecidableRel G.Adj] :
    OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
  G.isHermitian_adjMatrix_real.eigenvectorBasis.reindex
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm

private lemma adjEigBasis_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (j : Fin (Fintype.card V)) :
    (G.adjMatrix ℝ).toEuclideanLin (adjEigBasis G j) = G.adjEigenvalues j • adjEigBasis G j := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have heig : G.isHermitian_adjMatrix_real.eigenvalues (e j) = G.adjEigenvalues j := by
    simp [Matrix.IsHermitian.eigenvalues, e, SimpleGraph.adjEigenvalues_def]
  exact WithLp.ofLp_injective 2 (by
    simpa [Matrix.toLpLin_apply, adjEigBasis, OrthonormalBasis.reindex_apply, heig] using
      G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis (e j))

private lemma inner_eig_eq_zero_of_mulVec_eq_smul (G : SimpleGraph V) [DecidableRel G.Adj]
    {v x : V → ℝ} {ρ : ℝ} (hAv : G.adjMatrix ℝ *ᵥ v = ρ • v) (hv0 : v ≠ 0) (hx : v ⬝ᵥ x = 0)
    (i : Fin (Fintype.card V)) (hother : ∀ j, j ≠ i → G.adjEigenvalues j ≠ ρ) :
    inner ℝ (adjEigBasis G i) (WithLp.toLp 2 x) = 0 := by
  let T := (G.adjMatrix ℝ).toEuclideanLin; let vE : EuclideanSpace ℝ V := WithLp.toLp 2 v
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
  have hTv : T vE = ρ • vE := WithLp.ofLp_injective 2 hAv
  have horth : ∀ j, j ≠ i → inner ℝ (adjEigBasis G j) vE = 0 := fun j hj ↦ by
    have h1 : G.adjEigenvalues j * inner ℝ (adjEigBasis G j) vE =
        ρ * inner ℝ (adjEigBasis G j) vE := by
      have hL : inner ℝ (T (adjEigBasis G j)) vE =
          G.adjEigenvalues j * inner ℝ (adjEigBasis G j) vE := by
        rw [adjEigBasis_apply G j, inner_smul_left]; simp
      rw [← hL, hT (adjEigBasis G j) vE, hTv, inner_smul_right]
    exact (mul_eq_zero.mp (by linarith)).resolve_left (sub_ne_zero.mpr (hother j hj))
  have hv_repr : vE = inner ℝ (adjEigBasis G i) vE • adjEigBasis G i := by
    conv_lhs => rw [← (adjEigBasis G).sum_repr' vE]
    exact Finset.sum_eq_single i (fun j _ hj ↦ by rw [horth j hj, zero_smul])
      (fun h ↦ absurd (Finset.mem_univ i) h)
  have hv_ne : inner ℝ (adjEigBasis G i) vE ≠ 0 := fun h0 ↦ hv0 <| funext fun u ↦ by
    simpa [vE] using congrArg (fun z : EuclideanSpace ℝ V ↦ z.ofLp u)
      (by rw [hv_repr, h0, zero_smul] : vE = 0)
  have hvx : inner ℝ vE (WithLp.toLp 2 x) = 0 := by
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [hv_repr, inner_smul_left, starRingEnd_apply, star_trivial] at hvx
  exact (mul_eq_zero.mp hvx).resolve_left hv_ne

private lemma inner_eig_zero_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hV : 2 ≤ Fintype.card V)
    (hlt : G.adjEigenvalues ⟨1, hV⟩ < (d : ℝ)) {x : V → ℝ} (hx : ∑ u : V, x u = 0) :
    inner ℝ (adjEigBasis G ⟨0, by omega⟩) (WithLp.toLp 2 x) = 0 :=
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  inner_eig_eq_zero_of_mulVec_eq_smul G (adjMatrix_mulVec_ones_regular hreg)
    (fun h ↦ one_ne_zero (congrFun h ‹Nonempty V›.some)) (by simpa [dotProduct] using hx)
    ⟨0, by omega⟩ fun i hi0 ↦ ((G.adjEigenvalues_antitone (Fin.le_def.mpr
      (Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ hi0 (Fin.ext h0))) :
      (⟨1, hV⟩ : Fin _) ≤ i)).trans_lt hlt).ne

private lemma spectral_repr_pow_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (y : V → ℝ) (j : Fin (Fintype.card V)) :
    inner ℝ (adjEigBasis G j) (WithLp.toLp 2 ((G.adjMatrix ℝ) ^ k *ᵥ y)) =
      (G.adjEigenvalues j) ^ k * inner ℝ (adjEigBasis G j) (WithLp.toLp 2 y) := by
  have hT : (G.adjMatrix ℝ).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (G.adjMatrix ℝ) ^ (k + 1) *ᵥ y = G.adjMatrix ℝ *ᵥ ((G.adjMatrix ℝ) ^ k *ᵥ y) from by
      rw [pow_succ', ← Matrix.mulVec_mulVec]]
    change inner ℝ (adjEigBasis G j) ((G.adjMatrix ℝ).toEuclideanLin
      (WithLp.toLp 2 ((G.adjMatrix ℝ) ^ k *ᵥ y))) = _
    rw [← hT (adjEigBasis G j), adjEigBasis_apply G j, inner_smul_left, starRingEnd_apply,
      star_trivial, ih]; ring

private lemma dotProduct_pow_mulVec_spectral (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (x y : V → ℝ) : x ⬝ᵥ ((G.adjMatrix ℝ) ^ k *ᵥ y) = ∑ j : Fin (Fintype.card V),
      (G.adjEigenvalues j) ^ k * inner ℝ (adjEigBasis G j) (WithLp.toLp 2 x) *
        inner ℝ (adjEigBasis G j) (WithLp.toLp 2 y) := by
  let xE : EuclideanSpace ℝ V := WithLp.toLp 2 x
  let zE : EuclideanSpace ℝ V := WithLp.toLp 2 ((G.adjMatrix ℝ) ^ k *ᵥ y)
  rw [show x ⬝ᵥ ((G.adjMatrix ℝ) ^ k *ᵥ y) = inner ℝ xE zE by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm],
    ← (adjEigBasis G).repr.inner_map_map xE zE,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp only [dotProduct, OrthonormalBasis.repr_apply_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show zE = WithLp.toLp 2 ((G.adjMatrix ℝ) ^ k *ᵥ y) from rfl,
    spectral_repr_pow_mulVec G k y j]; ring

private lemma dotProduct_self_spectral (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    x ⬝ᵥ x = ∑ j : Fin (Fintype.card V), (inner ℝ (adjEigBasis G j) (WithLp.toLp 2 x)) ^ 2 := by
  let xE : EuclideanSpace ℝ V := WithLp.toLp 2 x
  rw [show x ⬝ᵥ x = ‖xE‖ ^ 2 by rw [EuclideanSpace.norm_sq_eq]; simp [xE, dotProduct, sq],
    ← (adjEigBasis G).sum_sq_norm_inner_right xE]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma spectral_dotProduct_pow_bound_of_sum_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (k : ℕ)
    {x y : V → ℝ} (hx : ∑ u : V, x u = 0) (_hy : ∑ u : V, y u = 0) :
    |x ⬝ᵥ ((G.adjMatrix ℝ) ^ k *ᵥ y)| ≤ (secondAbsEigenvalue G) ^ k * √(x ⬝ᵥ x) * √(y ⬝ᵥ y) := by
  by_cases hV : 2 ≤ Fintype.card V
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let a : Fin (Fintype.card V) → ℝ := fun j ↦ inner ℝ (adjEigBasis G j) (WithLp.toLp 2 x)
    let c : Fin (Fintype.card V) → ℝ := fun j ↦ inner ℝ (adjEigBasis G j) (WithLp.toLp 2 y)
    have hcase : ∀ j, a j = 0 ∨ |G.adjEigenvalues j| ≤ secondAbsEigenvalue G := fun j ↦ by
      by_cases hlam1 : G.adjEigenvalues ⟨1, hV⟩ = (d : ℝ)
      · have hsec_eq : secondAbsEigenvalue G = (d : ℝ) := le_antisymm
          (secondAbsEigenvalue_le_of_isRegularOfDegree hreg) (by
            have h1 := abs_adjEigenvalues_le_secondAbsEigenvalue (G := G) (i := ⟨1, hV⟩) (by simp)
            rwa [hlam1, abs_of_nonneg (Nat.cast_nonneg d)] at h1)
        exact Or.inr (hsec_eq ▸ adjSpectralRadius_eq_of_isRegularOfDegree hreg ▸
          G.abs_adjEigenvalues_le_adjSpectralRadius j)
      · have hlt : G.adjEigenvalues ⟨1, hV⟩ < (d : ℝ) := lt_of_le_of_ne
          (adjEigenvalues_zero_eq_of_isRegularOfDegree hreg ▸
            G.adjEigenvalues_antitone (Fin.zero_le _)) hlam1
        by_cases hj : j = ⟨0, by omega⟩
        · exact Or.inl (hj ▸ inner_eig_zero_eq_zero hreg hV hlt hx)
        · exact Or.inr (abs_adjEigenvalues_le_secondAbsEigenvalue
            (Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext h0)))
    have hterm : ∀ j, |(G.adjEigenvalues j) ^ k * a j * c j| ≤
        (secondAbsEigenvalue G) ^ k * (|a j| * |c j|) := fun j ↦ by
      rcases hcase j with ha0 | hle; · simp [ha0]
      · rw [abs_mul, abs_mul, abs_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hle k) (by positivity)
    have hcs : ∑ j, |a j| * |c j| ≤ √(∑ j, (a j) ^ 2) * √(∑ j, (c j) ^ 2) := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ by positivity)).symm.trans_le
        (Real.sqrt_le_sqrt (by simpa [sq_abs] using
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (|a ·|) (|c ·|)))
    rw [dotProduct_pow_mulVec_spectral G k x y, dotProduct_self_spectral G x,
      dotProduct_self_spectral G y, mul_assoc]
    exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm j)).trans
      ((Finset.mul_sum ..).symm.trans_le (mul_le_mul_of_nonneg_left hcs
        (pow_nonneg (secondAbsEigenvalue_nonneg G) k)))
  · have hx0 : x = 0 := funext fun u ↦ by
      have hc1 : Fintype.card V = 1 := by have := Fintype.card_pos_iff.mpr ⟨u⟩; omega
      have hu : (Finset.univ : Finset V) = {u} :=
        (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hc1])).symm
      rwa [hu, Finset.sum_singleton] at hx
    simp [hx0]

private lemma centered_indicator_quad {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hV : Fintype.card V ≠ 0) (S T : Finset V) :
    let n : ℝ := (Fintype.card V : ℝ)
    (fun u ↦ (if u ∈ S then (1 : ℝ) else 0) - (#S : ℝ) / n) ⬝ᵥ
      (G.adjMatrix ℝ *ᵥ fun v ↦ (if v ∈ T then (1 : ℝ) else 0) - (#T : ℝ) / n) =
      (orderedEdgesBetween G S T : ℝ) - (d : ℝ) / n * (#S : ℝ) * (#T : ℝ) := by
  intro n; have hn : n ≠ 0 := Nat.cast_ne_zero.mpr hV
  let indS : V → ℝ := fun u ↦ if u ∈ S then 1 else 0
  let indT : V → ℝ := fun u ↦ if u ∈ T then 1 else 0
  change (indS - fun _ ↦ (#S : ℝ) / n) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (indT - fun _ ↦ (#T : ℝ) / n)) = _
  rw [Matrix.mulVec_sub, adjMatrix_mulVec_const_regular hreg, dotProduct_sub, sub_dotProduct,
    sub_dotProduct, ← natCast_orderedEdgesBetween_eq_dotProduct, dotProduct_const_left,
    sum_adjMatrix_mulVec_regular hreg, dotProduct_const_right, dotProduct_const_const]
  simp only [indS, indT, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  change (orderedEdgesBetween G S T : ℝ) - (#S : ℝ) / n * ((d : ℝ) * (#T : ℝ)) -
    ((#S : ℝ) * ((d : ℝ) * ((#T : ℝ) / n)) - n * ((#S : ℝ) / n * ((d : ℝ) * ((#T : ℝ) / n)))) = _
  field_simp [hn]; ring

/-! ### 3. Sharp Alon--Chung Expander Mixing Lemma -/

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- **Sharp Alon--Chung Expander Mixing Lemma** for finite `d`-regular simple graphs. -/
theorem expander_mixing_lemma (hreg : G.IsRegularOfDegree d) (S T : Finset V) :
    |(orderedEdgesBetween G S T : ℝ) - (d : ℝ) / (Fintype.card V : ℝ) * (#S : ℝ) * (#T : ℝ)| ≤
      secondAbsEigenvalue G * Real.sqrt ((#S : ℝ) * (#T : ℝ) *
        (1 - (#S : ℝ) / (Fintype.card V : ℝ)) * (1 - (#T : ℝ) / (Fintype.card V : ℝ))) := by
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    rw [Finset.eq_empty_of_isEmpty S]; simp
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
  obtain ⟨hxS_sum, hxxS⟩ := zero_sum_indicator_dot S hV
  obtain ⟨hxT_sum, hxxT⟩ := zero_sum_indicator_dot T hV
  have hbd := spectral_dotProduct_pow_bound_of_sum_eq_zero hreg 1 hxS_sum hxT_sum
  simp only [pow_one] at hbd; rw [centered_indicator_quad hreg hV S T, hxxS, hxxT] at hbd
  have hS_nn : 0 ≤ (#S : ℝ) * (1 - (#S : ℝ) / (Fintype.card V : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ((div_le_one hn_pos).mpr
      (by exact_mod_cast Finset.card_le_univ S)))
  rw [mul_assoc (secondAbsEigenvalue G), ← Real.sqrt_mul hS_nn] at hbd
  exact hbd.trans_eq (congrArg (secondAbsEigenvalue G * Real.sqrt ·) (by ring))

/-- **Weak Alon--Chung Expander Mixing Lemma** dropping the `(1 - |S|/|V|)(1 - |T|/|V|)` factor. -/
theorem expander_mixing_lemma_weak (hreg : G.IsRegularOfDegree d) (S T : Finset V) :
    |(orderedEdgesBetween G S T : ℝ) - (d : ℝ) / (Fintype.card V : ℝ) * (#S : ℝ) * (#T : ℝ)| ≤
      secondAbsEigenvalue G * Real.sqrt ((#S : ℝ) * (#T : ℝ)) := by
  refine (expander_mixing_lemma hreg S T).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (secondAbsEigenvalue_nonneg G))
  have h1 : 0 ≤ 1 - (#S : ℝ) / (Fintype.card V : ℝ) := by
    by_cases hV : Fintype.card V = 0; · simp [hV]
    · rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV))]
      exact_mod_cast Finset.card_le_univ S
  have hp : (1 - (#S : ℝ) / (Fintype.card V : ℝ)) * (1 - (#T : ℝ) / (Fintype.card V : ℝ)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (sub_le_self 1 (by positivity)) h1).trans
      (by linarith [show (0 : ℝ) ≤ (#S : ℝ) / (Fintype.card V : ℝ) by positivity])
  nlinarith [show (0 : ℝ) ≤ (#S : ℝ) * (#T : ℝ) by positivity]

end SecondEigenvalues

/-! ### 4. Biregular Bipartite Expander Mixing Lemma -/

section BiregularExpanderMixing
variable {L R : Type*} {G : SimpleGraph (L ⊕ R)}

private lemma isBipartite_of_bipartite_sum (hLL : ∀ u₁ u₂ : L, ¬ G.Adj (.inl u₁) (.inl u₂))
    (hRR : ∀ v₁ v₂ : R, ¬ G.Adj (.inr v₁) (.inr v₂)) : G.IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) fun {x y} _ ↦ by
    cases x <;> cases y <;> simp_all⟩

variable [Fintype L] [Fintype R] [DecidableRel G.Adj] {c d : ℕ}

private lemma biregular_deg_sums (hLL : ∀ u₁ u₂ : L, ¬ G.Adj (.inl u₁) (.inl u₂))
    (hRR : ∀ v₁ v₂ : R, ¬ G.Adj (.inr v₁) (.inr v₂))
    (hL : ∀ u : L, G.degree (.inl u) = c) (hR : ∀ v : R, G.degree (.inr v) = d) :
    (∀ u : L, ∑ v : R, (if G.Adj (.inl u) (.inr v) then (1 : ℝ) else 0) = (c : ℝ)) ∧
    (∀ v : R, ∑ u : L, (if G.Adj (.inl u) (.inr v) then (1 : ℝ) else 0) = (d : ℝ)) := by
  classical
  have hdeg : ∀ w : L ⊕ R, ∑ z : L ⊕ R, (if G.Adj w z then (1 : ℕ) else 0) = G.degree w :=
    fun w ↦ by
      rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext z; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl
  refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
  · have h := hdeg (.inl u); rw [hL u, Fintype.sum_sum_type] at h
    rw [show (∑ u' : L, if G.Adj (.inl u) (.inl u') then (1 : ℕ) else 0) = 0 from
      Finset.sum_eq_zero fun u' _ ↦ by simp [hLL u u'], zero_add] at h; exact_mod_cast h
  · have h := hdeg (.inr v); rw [hR v, Fintype.sum_sum_type] at h
    rw [show (∑ v' : R, if G.Adj (.inr v) (.inr v') then (1 : ℕ) else 0) = 0 from
      Finset.sum_eq_zero fun v' _ ↦ by simp [hRR v v'], add_zero] at h
    exact_mod_cast (Finset.sum_congr rfl fun u _ ↦ by simp [G.adj_comm]).trans h

private lemma bipartite_sum_elim_quad (hLL : ∀ u₁ u₂ : L, ¬ G.Adj (.inl u₁) (.inl u₂))
    (hRR : ∀ v₁ v₂ : R, ¬ G.Adj (.inr v₁) (.inr v₂)) (a : L → ℝ) (b : R → ℝ) :
    (Sum.elim a b) ⬝ᵥ (G.adjMatrix ℝ *ᵥ Sum.elim a b) =
      2 * ∑ u : L, ∑ v : R, a u * (if G.Adj (.inl u) (.inr v) then (1 : ℝ) else 0) * b v := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, SimpleGraph.adjMatrix_apply,
    Sum.elim_inl, Sum.elim_inr,
    show ∀ u : L, ∑ u' : L, (if G.Adj (.inl u) (.inl u') then (1 : ℝ) else 0) * a u' = 0 from
      fun u ↦ Finset.sum_eq_zero fun u' _ ↦ by simp [hLL u u'],
    show ∀ v : R, ∑ v' : R, (if G.Adj (.inr v) (.inr v') then (1 : ℝ) else 0) * b v' = 0 from
      fun v ↦ Finset.sum_eq_zero fun v' _ ↦ by simp [hRR v v'], zero_add, add_zero, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun v u ↦ b v * ((if G.Adj (.inr v) (.inl u) then (1 : ℝ) else 0) * a u)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h : G.Adj (.inl u) (.inr v) <;> simp [h, G.adj_comm]; ring

variable [DecidableEq L] [DecidableEq R]

private lemma biregular_quad_bound (hLL : ∀ u₁ u₂ : L, ¬ G.Adj (.inl u₁) (.inl u₂))
    (hRR : ∀ v₁ v₂ : R, ¬ G.Adj (.inr v₁) (.inr v₂))
    (hL : ∀ u : L, G.degree (.inl u) = c) (hR : ∀ v : R, G.degree (.inr v) = d)
    (hc : 0 < c) (hd : 0 < d) (hL2 : 2 ≤ Fintype.card L) (hR2 : 2 ≤ Fintype.card R)
    {x : L → ℝ} {y : R → ℝ} (hx : ∑ u : L, x u = 0) (hy : ∑ v : R, y v = 0) :
    |(Sum.elim x y) ⬝ᵥ (G.adjMatrix ℝ *ᵥ Sum.elim x y)| ≤
      secondBipartiteEigenvalue G * (x ⬝ᵥ x + y ⬝ᵥ y) := by
  obtain ⟨hdL, hdR⟩ := biregular_deg_sums hLL hRR hL hR
  have hbip := isBipartite_of_bipartite_sum hLL hRR
  let N := Fintype.card (L ⊕ R)
  have hN3 : 3 ≤ N := by dsimp [N]; rw [Fintype.card_sum]; omega
  have hsec_eq : secondBipartiteEigenvalue G = G.adjEigenvalues ⟨1, by omega⟩ := by
    rw [secondBipartiteEigenvalue_def, dite_eq_left_of_eq_true (eq_true hN3)]
  have : Nonempty (L ⊕ R) := ⟨.inl (Fintype.card_pos_iff.mp (by omega)).some⟩
  let ρ : ℝ := √((c : ℝ) * (d : ℝ))
  have hρ : ρ = √(c : ℝ) * √(d : ℝ) := Real.sqrt_mul (Nat.cast_nonneg c) _
  have hAv_pm : ∀ s : ℝ, s ^ 2 = 1 →
      G.adjMatrix ℝ *ᵥ Sum.elim (fun _ ↦ √(c : ℝ)) (fun _ ↦ s * √(d : ℝ)) =
        (s * ρ) • Sum.elim (fun _ ↦ √(c : ℝ)) (fun _ ↦ s * √(d : ℝ)) := fun s hs ↦ funext fun w ↦ by
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Fintype.sum_sum_type,
      Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr]
    cases w with
    | inl u =>
      rw [Finset.sum_eq_zero (fun u' _ ↦ by simp [hLL u u']), zero_add, ← Finset.sum_mul, hdL u, hρ]
      calc (c : ℝ) * (s * √↑d) = (√↑c) ^ 2 * (s * √↑d) := by rw [Real.sq_sqrt (Nat.cast_nonneg c)]
        _ = (s * (√↑c * √↑d)) * √↑c := by ring
    | inr v =>
      rw [show (∑ v' : R, (if G.Adj (.inr v) (.inr v') then (1 : ℝ) else 0) * (s * √↑d)) = 0 from
          Finset.sum_eq_zero fun v' _ ↦ by simp [hRR v v'], add_zero, ← Finset.sum_mul,
        show ∑ u : L, (if G.Adj (.inr v) (.inl u) then (1 : ℝ) else 0) = (d : ℝ) by
          simpa [G.adj_comm] using hdR v, hρ]
      calc (d : ℝ) * √↑c = s ^ 2 * ((√↑d) ^ 2 * √↑c) := by
            rw [hs, Real.sq_sqrt (Nat.cast_nonneg d), one_mul]
        _ = (s * (√↑c * √↑d)) * (s * √↑d) := by ring
  have hAvP : G.adjMatrix ℝ *ᵥ Sum.elim (fun _ ↦ √(c : ℝ)) (fun _ ↦ √(d : ℝ)) =
      ρ • Sum.elim (fun _ ↦ √(c : ℝ)) (fun _ ↦ √(d : ℝ)) := by simpa using hAv_pm 1 (by norm_num)
  have hrad : G.adjSpectralRadius = ρ :=
    SimpleGraph.adjSpectralRadius_def G ▸ Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
      (fun _ _ ↦ by simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num)
      (fun w ↦ by cases w <;> exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by assumption))) hAvP
  let z : L ⊕ R → ℝ := Sum.elim x y
  let a : Fin N → ℝ := fun j ↦ inner ℝ (adjEigBasis G j) (WithLp.toLp 2 z)
  have hdot_z : ∀ α β : ℝ, (Sum.elim (fun _ : L ↦ α) (fun _ : R ↦ β)) ⬝ᵥ z = 0 := fun α β ↦ by
    simp [dotProduct, z, Fintype.sum_sum_type, ← Finset.mul_sum, hx, hy]
  rw [show x ⬝ᵥ x + y ⬝ᵥ y = z ⬝ᵥ z by simp [dotProduct, z, Fintype.sum_sum_type],
    show z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) = ∑ j : Fin N, G.adjEigenvalues j * (a j) ^ 2 by
      simpa only [pow_one, mul_assoc, sq] using dotProduct_pow_mulVec_spectral G 1 z z,
    show z ⬝ᵥ z = ∑ j : Fin N, (a j) ^ 2 from dotProduct_self_spectral G z, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  by_cases hlam1 : G.adjEigenvalues ⟨1, by omega⟩ = ρ
  · rw [abs_mul, abs_of_nonneg (sq_nonneg (a j)), hsec_eq, hlam1, ← hrad]
    exact mul_le_mul_of_nonneg_right (G.abs_adjEigenvalues_le_adjSpectralRadius j) (sq_nonneg _)
  · have hlt : G.adjEigenvalues ⟨1, by omega⟩ < ρ := lt_of_le_of_ne
      ((G.adjSpectralRadius_eq_adjEigenvalues_zero.symm.trans hrad) ▸
        G.adjEigenvalues_antitone (Fin.zero_le _)) hlam1
    have hv_ne : ∀ w : L ⊕ R → ℝ, w (.inl (Fintype.card_pos_iff.mp (by omega)).some) = √↑c →
        w ≠ 0 := fun w hw h0 ↦ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hc)).ne' (hw ▸ congrFun h0 _)
    by_cases hj0 : j = ⟨0, by omega⟩
    · subst hj0
      have ha0 : a ⟨0, by omega⟩ = 0 := inner_eig_eq_zero_of_mulVec_eq_smul G hAvP (hv_ne _ rfl)
        (hdot_z √↑c √↑d) ⟨0, by omega⟩ fun i hi0 ↦ ((G.adjEigenvalues_antitone (Fin.le_def.mpr
          (Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ hi0 (Fin.ext h0))) :
          (⟨1, by omega⟩ : Fin N) ≤ i)).trans_lt hlt).ne
      rw [ha0]; simp
    · by_cases hjL : j = ⟨N - 1, by omega⟩
      · subst hjL
        have hrev_lt : -ρ < G.adjEigenvalues ⟨N - 2, by omega⟩ := by
          have hrb := SimpleGraph.IsBipartite.adjEigenvalues_rev hbip ⟨1, by omega⟩
          rw [show Fin.rev (⟨1, by omega⟩ : Fin N) = ⟨N - 2, by omega⟩ from Fin.ext (by simp)]
            at hrb; linarith
        have haL : a ⟨N - 1, by omega⟩ = 0 := inner_eig_eq_zero_of_mulVec_eq_smul G
          (by simpa using hAv_pm (-1) (by norm_num)) (hv_ne _ rfl) (hdot_z √↑c (-√↑d))
          ⟨N - 1, by omega⟩ fun i hiL ↦ (hrev_lt.trans_le (G.adjEigenvalues_antitone
            (Fin.le_def.mpr (by have : i.val ≠ N - 1 := fun h0 ↦ hiL (Fin.ext h0)
                                have := i.isLt; dsimp only; omega)))).ne'
        rw [haL]; simp
      · have habs : |G.adjEigenvalues j| ≤ secondBipartiteEigenvalue G := by
          have h1 := G.adjEigenvalues_antitone (Fin.le_def.mpr (Nat.succ_le_of_lt
            (Nat.pos_of_ne_zero fun h0 ↦ hj0 (Fin.ext h0))) : (⟨1, by omega⟩ : Fin N) ≤ j)
          have h2 : -G.adjEigenvalues j ≤ G.adjEigenvalues ⟨1, by omega⟩ := by
            rw [← SimpleGraph.IsBipartite.adjEigenvalues_rev hbip j]
            exact G.adjEigenvalues_antitone (by simp only [Fin.le_def, Fin.val_rev]
                                                have : j.val ≠ N - 1 := fun h0 ↦ hjL (Fin.ext h0)
                                                omega)
          rw [hsec_eq, abs_le]; exact ⟨by linarith, h1⟩
        rw [abs_mul, abs_of_nonneg (sq_nonneg (a j))]
        exact mul_le_mul_of_nonneg_right habs (sq_nonneg _)

/-- **Biregular Bipartite Expander Mixing Lemma** for `(c, d)`-biregular graphs on `L ⊕ R`. -/
theorem expander_mixing_biregular
    (hLL : ∀ u₁ u₂ : L, ¬ G.Adj (.inl u₁) (.inl u₂))
    (hRR : ∀ v₁ v₂ : R, ¬ G.Adj (.inr v₁) (.inr v₂))
    (hL : ∀ u : L, G.degree (.inl u) = c) (hR : ∀ v : R, G.degree (.inr v) = d)
    (S : Finset L) (T : Finset R) :
    |(orderedEdgesBetween G (S.map ⟨Sum.inl, Sum.inl_injective⟩)
        (T.map ⟨Sum.inr, Sum.inr_injective⟩) : ℝ) -
        (c : ℝ) / (Fintype.card R : ℝ) * (#S : ℝ) * (#T : ℝ)| ≤
      secondBipartiteEigenvalue G * √((#S : ℝ) * (#T : ℝ) *
        (1 - (#S : ℝ) / (Fintype.card L : ℝ)) * (1 - (#T : ℝ) / (Fintype.card R : ℝ))) := by
  let SL : Finset (L ⊕ R) := S.map ⟨Sum.inl, Sum.inl_injective⟩
  let TR : Finset (L ⊕ R) := T.map ⟨Sum.inr, Sum.inr_injective⟩
  obtain ⟨hdL, hdR⟩ := biregular_deg_sums hLL hRR hL hR
  have hrhs_nn : 0 ≤ secondBipartiteEigenvalue G * √((#S : ℝ) * (#T : ℝ) *
      (1 - (#S : ℝ) / (Fintype.card L : ℝ)) * (1 - (#T : ℝ) / (Fintype.card R : ℝ))) :=
    mul_nonneg (secondBipartiteEigenvalue_nonneg (isBipartite_of_bipartite_sum hLL hRR))
      (Real.sqrt_nonneg _)
  by_cases hL0 : Fintype.card L = 0
  · have : IsEmpty L := Fintype.card_eq_zero_iff.mp hL0; simp [Finset.eq_empty_of_isEmpty S]
  by_cases hR0 : Fintype.card R = 0
  · have : IsEmpty R := Fintype.card_eq_zero_iff.mp hR0; simp [Finset.eq_empty_of_isEmpty T]
  by_cases hc0 : c = 0
  · have hed0 : orderedEdgesBetween G SL TR = 0 := by
      rw [orderedEdgesBetween_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      simp only [SL, TR, Rel.mem_interedges_iff, Finset.mem_map, Function.Embedding.coeFn_mk] at hp
      rcases hp.1 with ⟨u, _, hu⟩; rcases hp.2.1 with ⟨v, _, hv⟩
      have : 0 < G.degree (.inl u) := G.card_neighborFinset_eq_degree _ ▸ Finset.card_pos.mpr
        ⟨.inr v, (G.mem_neighborFinset _ _).mpr (hu ▸ hv ▸ hp.2.2)⟩
      have := hL u; omega
    change |(orderedEdgesBetween G SL TR : ℝ) - _| ≤ _; rw [hed0, hc0]; simpa using hrhs_nn
  let adj : L → R → ℝ := fun u v ↦ if G.Adj (.inl u) (.inr v) then 1 else 0
  have hdc : (c : ℝ) * (Fintype.card L : ℝ) = (d : ℝ) * (Fintype.card R : ℝ) := by
    calc (c : ℝ) * (Fintype.card L : ℝ) = ∑ u : L, ∑ v : R, adj u v := by
          simp_rw [adj, hdL]; simp [mul_comm]
      _ = ∑ v : R, ∑ u : L, adj u v := Finset.sum_comm
      _ = (d : ℝ) * (Fintype.card R : ℝ) := by simp_rw [adj, hdR]; simp [mul_comm]
  have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
  have hdpos : 0 < d := by
    by_contra hd0; rw [show d = 0 by omega, Nat.cast_zero, zero_mul] at hdc
    linarith [mul_pos (Nat.cast_pos (α := ℝ).mpr hcpos)
      (Nat.cast_pos (α := ℝ).mpr (Nat.pos_of_ne_zero hL0))]
  let nL : ℝ := (Fintype.card L : ℝ); let nR : ℝ := (Fintype.card R : ℝ)
  have hnL : nL ≠ 0 := Nat.cast_ne_zero.mpr hL0; have hnR : nR ≠ 0 := Nat.cast_ne_zero.mpr hR0
  let indS : L → ℝ := fun u ↦ if u ∈ S then 1 else 0
  let indT : R → ℝ := fun v ↦ if v ∈ T then 1 else 0
  let x : L → ℝ := fun u ↦ indS u - (#S : ℝ) / nL; let y : R → ℝ := fun v ↦ indT v - (#T : ℝ) / nR
  obtain ⟨hx_sum, hxx⟩ := zero_sum_indicator_dot S hL0
  obtain ⟨hy_sum, hyy⟩ := zero_sum_indicator_dot T hR0
  have hBxy_eq : (∑ u : L, ∑ v : R, x u * adj u v * y v) =
      (orderedEdgesBetween G SL TR : ℝ) - (c : ℝ) / nR * (#S : ℝ) * (#T : ℝ) := by
    have hed_sum :
        (orderedEdgesBetween G SL TR : ℝ) = ∑ u : L, ∑ v : R, indS u * adj u v * indT v := by
      rw [natCast_orderedEdgesBetween_eq_dotProduct]
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, SimpleGraph.adjMatrix_apply,
        SL, TR, Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq, Sum.inr.injEq,
        exists_eq_right, reduceCtorEq, and_false, exists_false, ↓reduceIte, zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
        dsimp only [indS, indT, adj]; ring
    simp_rw [x, y, sub_mul, mul_sub, Finset.sum_sub_distrib]
    rw [← hed_sum,
      show ∑ u : L, ∑ v : R, indS u * adj u v * ((#T : ℝ) / nR) =
          (#S : ℝ) * (c : ℝ) * ((#T : ℝ) / nR) by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; simp [adj, hdL, indS],
      show ∑ u : L, ∑ v : R, ((#S : ℝ) / nL) * adj u v * indT v =
          ((#S : ℝ) / nL) * ((#T : ℝ) * (d : ℝ)) by
        rw [Finset.sum_comm]; simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [show (∑ v : R, ∑ u : L, adj u v * indT v) = (#T : ℝ) * (d : ℝ) by
          simp_rw [← Finset.sum_mul, adj, hdR]; simp [indT, mul_comm]],
      show ∑ u : L, ∑ v : R, ((#S : ℝ) / nL) * adj u v * ((#T : ℝ) / nR) =
          ((#S : ℝ) / nL) * (nL * (c : ℝ)) * ((#T : ℝ) / nR) by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
        simp only [adj, hdL, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nL],
      show (d : ℝ) = (c : ℝ) * nL / nR from (eq_div_iff hnR).mpr (by linarith)]
    field_simp [hnL, hnR]; ring
  let nx := √(x ⬝ᵥ x); let ny := √(y ⬝ᵥ y)
  have hxx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun u _ ↦ mul_self_nonneg (x u)
  have hyy_nn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (y v)
  have hxy_sqrt : nx * ny = √((#S : ℝ) * (#T : ℝ) * (1 - (#S : ℝ) / nL) * (1 - (#T : ℝ) / nR)) :=
    by dsimp only [nx, ny]; rw [← Real.sqrt_mul hxx_nn, hxx, hyy]; congr 1; ring
  change |(orderedEdgesBetween G SL TR : ℝ) - (c : ℝ) / nR * (#S : ℝ) * (#T : ℝ)| ≤ _
  by_cases hprod0 : nx * ny = 0
  · have hzero : ∑ u : L, ∑ v : R, x u * adj u v * y v = 0 := by
      rcases mul_eq_zero.mp hprod0 with h0 | h0
      · simp [eq_zero_of_dotProduct_self_le_zero ((Real.sqrt_eq_zero hxx_nn).mp h0).le]
      · simp [eq_zero_of_dotProduct_self_le_zero ((Real.sqrt_eq_zero hyy_nn).mp h0).le]
    rw [← hBxy_eq, hzero, abs_zero]; exact hrhs_nn
  · have hL2 := two_le_card_of_zero_sum_ne_zero hL0 hx_sum (left_ne_zero_of_mul hprod0)
    have hR2 := two_le_card_of_zero_sum_ne_zero hR0 hy_sum (right_ne_zero_of_mul hprod0)
    have hprod_pos : 0 < nx * ny :=
      lt_of_le_of_ne (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm hprod0)
    have hqb := biregular_quad_bound hLL hRR hL hR hcpos hdpos hL2 hR2 (x := ny • x) (y := nx • y)
      (by simp [← Finset.mul_sum, show ∑ u, x u = 0 from hx_sum])
      (by simp [← Finset.mul_sum, show ∑ v, y v = 0 from hy_sum])
    have hbilin : (Sum.elim (ny • x) (nx • y)) ⬝ᵥ (G.adjMatrix ℝ *ᵥ Sum.elim (ny • x) (nx • y)) =
        2 * ny * nx * ∑ u : L, ∑ v : R, x u * adj u v * y v := by
      rw [bipartite_sum_elim_quad hLL hRR, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, adj]; ring
    rw [hbilin, hBxy_eq, show (ny • x) ⬝ᵥ (ny • x) + (nx • y) ⬝ᵥ (nx • y) =
        2 * (nx * ny) ^ 2 by simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul,
          show x ⬝ᵥ x = nx ^ 2 from (Real.sq_sqrt hxx_nn).symm,
          show y ⬝ᵥ y = ny ^ 2 from (Real.sq_sqrt hyy_nn).symm]; ring,
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ny * nx)] at hqb
    simpa only [hxy_sqrt] using le_of_mul_le_mul_left (by linarith : (2 * (nx * ny)) *
      |(orderedEdgesBetween G SL TR : ℝ) - (c : ℝ) / nR * (#S : ℝ) * (#T : ℝ)| ≤
      (2 * (nx * ny)) * (secondBipartiteEigenvalue G * (nx * ny))) (by positivity)

end BiregularExpanderMixing

/-! ### 5. Bilu--Linial Qualitative Converse -/

section BiluLinialConverse
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma harmonic_sum_le_one_add_log (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ]
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hlog : Real.log ((m : ℝ) + 1) - Real.log ((m : ℝ) + 2) ≤ -(1 / ((m : ℝ) + 2)) := by
        rw [← Real.log_div hm.ne' hm2.ne']
        refine (Real.log_le_log (div_pos hm hm2) ?_).trans_eq (Real.log_exp _)
        have h := Real.add_one_le_exp (-(1 / ((m : ℝ) + 2)))
        rwa [show -(1 / ((m : ℝ) + 2)) + 1 = ((m : ℝ) + 1) / ((m : ℝ) + 2) by
          field_simp [hm2.ne']; ring] at h
      push_cast at ih ⊢; rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]; linarith

private lemma exists_unit_zero_sum_attaining_secondAbs {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (hV : 2 ≤ Fintype.card V) :
    ∃ v : V → ℝ, v ⬝ᵥ v = 1 ∧ ∑ u : V, v u = 0 ∧
      |v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v)| = secondAbsEigenvalue G := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let b := adjEigBasis G
  have hb_eig : ∀ j, G.adjMatrix ℝ *ᵥ (b j).ofLp = (G.adjEigenvalues j) • (b j).ofLp := fun j ↦
    congrArg WithLp.ofLp (adjEigBasis_apply G j)
  have hb_dot : ∀ i j, (b i).ofLp ⬝ᵥ (b j).ofLp = if i = j then 1 else 0 := fun i j ↦ by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using
      orthonormal_iff_ite.mp b.orthonormal i j
  by_cases hlam1 : G.adjEigenvalues ⟨1, hV⟩ = (d : ℝ)
  · have hsec : secondAbsEigenvalue G = (d : ℝ) := le_antisymm
      (secondAbsEigenvalue_le_of_isRegularOfDegree hreg) (by
        have := abs_adjEigenvalues_le_secondAbsEigenvalue (G := G) (i := ⟨1, hV⟩) (by simp)
        rwa [hlam1, abs_of_nonneg (Nat.cast_nonneg d)] at this)
    have hlam0 := adjEigenvalues_zero_eq_of_isRegularOfDegree hreg
    let i0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩; let i1 : Fin (Fintype.card V) := ⟨1, hV⟩
    let s0 : ℝ := ∑ u : V, (b i0).ofLp u; let s1 : ℝ := ∑ u : V, (b i1).ofLp u
    let w : V → ℝ := if s0 = 0 then (b i0).ofLp else (b i1).ofLp - (s1 / s0) • (b i0).ofLp
    have hw_sum : ∑ u : V, w u = 0 := by
      dsimp only [w]; split_ifs with hs0; · exact hs0
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum]; change s1 - s1 / s0 * s0 = 0; field_simp [hs0]; ring
    have hw_eig : G.adjMatrix ℝ *ᵥ w = (d : ℝ) • w := by
      dsimp only [w]; split_ifs; · rw [hb_eig i0, hlam0]
      · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hb_eig i1, hb_eig i0, hlam1, hlam0]
        ext u; simp; ring
    have hw_pos : 0 < w ⬝ᵥ w := by
      dsimp only [w]; split_ifs with hs0; · rw [hb_dot i0 i0]; simp
      · have h01 : i1 ≠ i0 := fun h ↦ absurd (congrArg Fin.val h) (by simp [i0, i1])
        simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, hb_dot,
          ↓reduceIte, h01, h01.symm, smul_eq_mul, mul_zero, mul_one, sub_zero]
        nlinarith [sq_nonneg (s1 / s0)]
    let r := Real.sqrt (w ⬝ᵥ w); have hr_pos : 0 < r := Real.sqrt_pos.mpr hw_pos
    have hww : w ⬝ᵥ w = r ^ 2 := (Real.sq_sqrt hw_pos.le).symm
    refine ⟨r⁻¹ • w, ?_,
      by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hw_sum, mul_zero], ?_⟩
    · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hww]; have := hr_pos.ne'; field_simp
    · rw [Matrix.mulVec_smul, hw_eig, smul_comm]; simp only [dotProduct_smul, smul_dotProduct,
        smul_eq_mul, hww]
      rw [show (d : ℝ) * (r⁻¹ * (r⁻¹ * r ^ 2)) = (d : ℝ) by have := hr_pos.ne'; field_simp,
        abs_of_nonneg (Nat.cast_nonneg d), hsec]
  · have hne : (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ 0 < (j : ℕ)).Nonempty :=
      ⟨⟨1, hV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_sup' hne fun j ↦ |G.adjEigenvalues j|
    have hsec : |G.adjEigenvalues i| = secondAbsEigenvalue G := by
      rw [secondAbsEigenvalue_def, dite_eq_left_of_eq_true (eq_true hne), hi_eq]
    have hlt : G.adjEigenvalues i < (d : ℝ) :=
      (G.adjEigenvalues_antitone (Fin.le_def.mpr (Finset.mem_filter.mp hi_mem).2 :
        (⟨1, hV⟩ : Fin _) ≤ i)).trans_lt (lt_of_le_of_ne
          (adjEigenvalues_zero_eq_of_isRegularOfDegree hreg ▸
            G.adjEigenvalues_antitone (Fin.zero_le _)) hlam1)
    have hii : (b i).ofLp ⬝ᵥ (b i).ofLp = 1 := by simpa using hb_dot i i
    refine ⟨(b i).ofLp, hii, ?_, by rw [hb_eig i, dotProduct_smul, smul_eq_mul, hii, mul_one, hsec]⟩
    have h1 : (d : ℝ) * ∑ u : V, (b i).ofLp u = G.adjEigenvalues i * ∑ u : V, (b i).ofLp u := by
      rw [← sum_adjMatrix_mulVec_regular hreg, hb_eig i]; simp [← Finset.mul_sum]
    exact (mul_eq_zero.mp (by linarith)).resolve_left (sub_ne_zero.mpr hlt.ne')

private lemma abel_l1_sqrt_le {x : V → ℝ} (hx0 : ∀ u, 0 ≤ x u) :
    ∃ (c : Fin (Fintype.card V) → ℝ) (S : Fin (Fintype.card V) → Finset V),
      (∀ i, 0 ≤ c i) ∧ (x = ∑ i, c i • fun u ↦ if u ∈ S i then (1 : ℝ) else 0) ∧
      ∑ i, c i * Real.sqrt (#(S i) : ℝ) ≤
        Real.sqrt (x ⬝ᵥ x) * Real.sqrt (1 + Real.log (Fintype.card V : ℝ)) := by
  let n := Fintype.card V; let e0 : Fin n ≃ V := (Fintype.equivFin V).symm
  let e : Fin n ≃ V := (Tuple.sort fun i : Fin n ↦ -x (e0 i)).trans e0
  let g : ℕ → ℝ := fun i ↦ if h : i < n then x (e ⟨i, h⟩) else 0
  let c : Fin n → ℝ := fun i ↦ g i - g ((i : ℕ) + 1)
  let S : Fin n → Finset V := fun i ↦ (Finset.Iic i).map e.toEmbedding
  have hg_nn : ∀ i, 0 ≤ g i := fun i ↦ by dsimp only [g]; split_ifs; exacts [hx0 _, le_rfl]
  have hc_nn : ∀ i, 0 ≤ c i := fun i ↦ by
    dsimp only [c, g]; rw [dite_eq_left_of_eq_true (eq_true i.isLt)]; split_ifs with h
    · exact sub_nonneg.mpr (neg_le_neg_iff.mp ((Tuple.monotone_sort fun j : Fin n ↦ -x (e0 j))
        (Fin.le_def.mpr (Nat.le_succ _) : i ≤ ⟨(i : ℕ) + 1, h⟩)))
    · linarith [hx0 (e i)]
  have hx_eq : x = ∑ i : Fin n, c i • fun u ↦ if u ∈ S i then (1 : ℝ) else 0 := funext fun u ↦ by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have htel : ∀ m k, k ≤ m → ∑ i ∈ Finset.Ico k m, (g i - g (i + 1)) = g k - g m := fun m ↦ by
      induction m with
      | zero => intro k hkm; simp [Nat.le_zero.mp hkm]
      | succ m ih =>
        intro k hkm; rcases eq_or_lt_of_le hkm with rfl | hlt; · simp
        · rw [Finset.sum_Ico_succ_top (by omega), ih k (by omega)]; ring
    have hsum : ∑ i : Fin n, (if u ∈ S i then c i else 0) =
        ∑ i ∈ Finset.Ico (e.symm u : ℕ) n, (g i - g (i + 1)) := by
      rw [← Finset.sum_filter]
      exact Finset.sum_bij (fun i _ ↦ (i : ℕ))
        (fun i hi ↦ Finset.mem_Ico.mpr ⟨Fin.le_def.mp (by simpa [S] using hi), i.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ⟨⟨j, (Finset.mem_Ico.mp hj).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa [S] using Fin.le_def.mp (Finset.mem_Ico.mp hj).1⟩, rfl⟩) (fun _ _ ↦ rfl)
    rw [hsum, htel n (e.symm u) (e.symm u).isLt.le]; simp [g, (e.symm u).isLt]
  have habel : ∀ m, ∑ i ∈ Finset.range m, (g i - g (i + 1)) * √((i : ℝ) + 1) + g m * √(m : ℝ) =
      ∑ i ∈ Finset.range m, g i * (√((i : ℝ) + 1) - √(i : ℝ)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; push_cast; linarith
  have hle : ∑ i : Fin n, c i * √(#(S i) : ℝ) ≤
      ∑ i ∈ Finset.range n, g i * (1 / √((i : ℝ) + 1)) := by
    have h2 := habel n
    rw [show g n = 0 from dite_eq_right_iff.mpr (by omega), zero_mul, add_zero] at h2
    rw [show ∑ i : Fin n, c i * √(#(S i) : ℝ) =
        ∑ i ∈ Finset.range n, g i * (√((i : ℝ) + 1) - √(i : ℝ)) by
      rw [← h2, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [c, S, Fin.card_Iic]]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hg_nn i)
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have hsq1 := Real.mul_self_sqrt (show (0 : ℝ) ≤ (i : ℝ) + 1 by positivity)
    have hsq2 : (i : ℝ) ≤ √(i : ℝ) * √((i : ℝ) + 1) :=
      (Real.mul_self_sqrt (Nat.cast_nonneg i)).symm.trans_le
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _))
    linarith [sub_mul (√((i : ℝ) + 1)) (√(i : ℝ)) (√((i : ℝ) + 1))]
  have hgx : ∑ i ∈ Finset.range n, (g i) ^ 2 = x ⬝ᵥ x := by
    rw [← Fin.sum_univ_eq_sum_range, dotProduct, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [g, i.isLt, sq]
  have hharm : ∑ i ∈ Finset.range n, (1 / √((i : ℝ) + 1)) ^ 2 ≤ 1 + Real.log (n : ℝ) :=
    (Finset.sum_congr rfl fun i _ ↦ by rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]).trans_le
      (harmonic_sum_le_one_add_log n)
  have hsum_nn : 0 ≤ ∑ i : Fin n, c i * √(#(S i) : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc_nn i) (Real.sqrt_nonneg _)
  have hbd : (∑ i : Fin n, c i * √(#(S i) : ℝ)) ^ 2 ≤ (x ⬝ᵥ x) * (1 + Real.log (n : ℝ)) :=
    (sq_le_sq' (by linarith) hle).trans ((Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) g _).trans
      (hgx ▸ mul_le_mul_of_nonneg_left hharm (Finset.sum_nonneg fun i _ ↦ sq_nonneg (g i))))
  exact ⟨c, S, hc_nn, hx_eq,
    (Real.sqrt_mul (Finset.sum_nonneg fun u _ ↦ mul_self_nonneg (x u)) _).symm ▸
      (Real.sqrt_sq hsum_nn).symm.trans_le (Real.sqrt_le_sqrt hbd)⟩

/-- **Bilu--Linial Qualitative Converse**: `α`-mixing implies `λ(G) ≤ 2 α (1 + log |V|)`. -/
theorem bilu_linial_converse_secondAbsEigenvalue {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) {α : ℝ} (hα : 0 ≤ α)
    (hmix : ∀ S T : Finset V,
      |(orderedEdgesBetween G S T : ℝ) -
        (d : ℝ) / (Fintype.card V : ℝ) * (#S : ℝ) * (#T : ℝ)| ≤
      α * Real.sqrt ((#S : ℝ) * (#T : ℝ))) :
    secondAbsEigenvalue G ≤ 2 * α * (1 + Real.log (Fintype.card V : ℝ)) := by
  have hlog_nn : 0 ≤ Real.log (Fintype.card V : ℝ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hp; · simp [h0]
    · exact Real.log_nonneg (by exact_mod_cast hp)
  by_cases hV : Fintype.card V < 2
  · rw [show secondAbsEigenvalue G = 0 by
      rw [secondAbsEigenvalue_def, dite_eq_right_iff]; intro ⟨i, hi⟩
      have := (Finset.mem_filter.mp hi).2; omega]; positivity
  let n : ℝ := (Fintype.card V : ℝ)
  let B : Matrix V V ℝ := G.adjMatrix ℝ - Matrix.of fun _ _ ↦ (d : ℝ) / n
  let ind : Finset V → V → ℝ := fun S u ↦ if u ∈ S then 1 else 0
  have hB_ind : ∀ S T : Finset V,
      ind S ⬝ᵥ (B *ᵥ ind T) = (orderedEdgesBetween G S T : ℝ) - (d : ℝ) / n * (#S : ℝ) * (#T : ℝ) :=
    fun S T ↦ by
      rw [natCast_orderedEdgesBetween_eq_dotProduct, Matrix.sub_mulVec, dotProduct_sub]; congr 1
      simp only [ind, Matrix.mulVec, dotProduct, Matrix.of_apply, ← Finset.mul_sum,
        ← Finset.sum_mul, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]; ring
  have hnonneg : ∀ (x y : V → ℝ), (∀ u, 0 ≤ x u) → (∀ u, 0 ≤ y u) →
      |x ⬝ᵥ (B *ᵥ y)| ≤ α * √(x ⬝ᵥ x) * √(y ⬝ᵥ y) * (1 + Real.log n) := fun x y hx0 hy0 ↦ by
    obtain ⟨cx, Sx, hcx, hx_eq, hx_le⟩ := abel_l1_sqrt_le hx0
    obtain ⟨cy, Sy, hcy, hy_eq, hy_le⟩ := abel_l1_sqrt_le hy0
    have h1 : |x ⬝ᵥ (B *ᵥ y)| ≤
        ∑ i, ∑ j, α * (cx i * √(#(Sx i) : ℝ)) * (cy j * √(#(Sy j) : ℝ)) := by
      rw [show x ⬝ᵥ (B *ᵥ y) = ∑ i, ∑ j, cx i * cy j * (ind (Sx i) ⬝ᵥ (B *ᵥ ind (Sy j))) by
        conv_lhs => rw [hx_eq, hy_eq]
        simp only [ind, Matrix.mulVec_sum, sum_dotProduct, dotProduct_sum, Matrix.mulVec_smul,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hcx i) (hcy j)), hB_ind]
      have hm := (hmix (Sx i) (Sy j)).trans_eq (by rw [Real.sqrt_mul (Nat.cast_nonneg _)])
      exact (mul_le_mul_of_nonneg_left hm (mul_nonneg (hcx i) (hcy j))).trans_eq (by ring)
    have hsum_eq : ∑ i, ∑ j, α * (cx i * √(#(Sx i) : ℝ)) * (cy j * √(#(Sy j) : ℝ)) =
        α * ((∑ i, cx i * √(#(Sx i) : ℝ)) * (∑ j, cy j * √(#(Sy j) : ℝ))) := by
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hmul := (mul_le_mul hx_le hy_le (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hcy j) (Real.sqrt_nonneg _)) (by positivity)).trans_eq (by
        rw [show (√(x ⬝ᵥ x) * √(1 + Real.log n)) * (√(y ⬝ᵥ y) * √(1 + Real.log n)) =
          √(x ⬝ᵥ x) * √(y ⬝ᵥ y) * (√(1 + Real.log n) * √(1 + Real.log n)) by ring,
          Real.mul_self_sqrt (by linarith)])
    exact ((h1.trans_eq hsum_eq).trans (mul_le_mul_of_nonneg_left hmul hα)).trans_eq (by ring)
  obtain ⟨v, hvv, hv_sum, hv_eig⟩ := exists_unit_zero_sum_attaining_secondAbs hreg (by omega)
  let vP : V → ℝ := fun u ↦ max (v u) 0; let vM : V → ℝ := fun u ↦ max (-v u) 0
  have hvp_vm : ∀ u, v u = vP u - vM u ∧ vP u * vP u + vM u * vM u = v u * v u := fun u ↦ by
    rcases le_total (v u) 0 with h | h
    · simp only [vP, vM, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; constructor <;> ring
    · simp only [vP, vM, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; constructor <;> ring
  have hnorm_sum : vP ⬝ᵥ vP + vM ⬝ᵥ vM = 1 := by
    rw [← hvv, dotProduct, dotProduct, dotProduct, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ (hvp_vm u).2
  have htri : secondAbsEigenvalue G ≤
      |vP ⬝ᵥ (B *ᵥ vP)| + |vP ⬝ᵥ (B *ᵥ vM)| + |vM ⬝ᵥ (B *ᵥ vP)| + |vM ⬝ᵥ (B *ᵥ vM)| := by
    rw [← hv_eig, ← show v ⬝ᵥ (B *ᵥ v) = v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) by
      rw [Matrix.sub_mulVec, dotProduct_sub, show v ⬝ᵥ ((Matrix.of fun _ _ ↦ (d : ℝ) / n) *ᵥ v) = 0
        from by simp [Matrix.mulVec, dotProduct, ← Finset.mul_sum, hv_sum], sub_zero],
      show v ⬝ᵥ (B *ᵥ v) = vP ⬝ᵥ (B *ᵥ vP) - vP ⬝ᵥ (B *ᵥ vM) - vM ⬝ᵥ (B *ᵥ vP) + vM ⬝ᵥ (B *ᵥ vM) by
        conv_lhs => rw [show v = vP - vM from funext fun u ↦ (hvp_vm u).1,
          Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct]
        ring]
    linarith [abs_add_le (vP ⬝ᵥ (B *ᵥ vP) - vP ⬝ᵥ (B *ᵥ vM) - vM ⬝ᵥ (B *ᵥ vP)) (vM ⬝ᵥ (B *ᵥ vM)),
      abs_sub (vP ⬝ᵥ (B *ᵥ vP) - vP ⬝ᵥ (B *ᵥ vM)) (vM ⬝ᵥ (B *ᵥ vP)),
      abs_sub (vP ⬝ᵥ (B *ᵥ vP)) (vP ⬝ᵥ (B *ᵥ vM))]
  have hquad : secondAbsEigenvalue G ≤ α * (√(vP ⬝ᵥ vP) + √(vM ⬝ᵥ vM)) ^ 2 * (1 + Real.log n) := by
    have h1 := hnonneg vP vP (fun _ ↦ le_max_right _ 0) (fun _ ↦ le_max_right _ 0)
    have h2 := hnonneg vP vM (fun _ ↦ le_max_right _ 0) (fun _ ↦ le_max_right _ 0)
    have h3 := hnonneg vM vP (fun _ ↦ le_max_right _ 0) (fun _ ↦ le_max_right _ 0)
    have h4 := hnonneg vM vM (fun _ ↦ le_max_right _ 0) (fun _ ↦ le_max_right _ 0)
    linarith [show α * (√(vP ⬝ᵥ vP) * √(vP ⬝ᵥ vP) + 2 * (√(vP ⬝ᵥ vP) * √(vM ⬝ᵥ vM)) +
        √(vM ⬝ᵥ vM) * √(vM ⬝ᵥ vM)) * (1 + Real.log n) =
        α * (√(vP ⬝ᵥ vP) + √(vM ⬝ᵥ vM)) ^ 2 * (1 + Real.log n) by ring]
  have h2ab : (√(vP ⬝ᵥ vP) + √(vM ⬝ᵥ vM)) ^ 2 ≤ 2 := by
    have := Real.mul_self_sqrt (show 0 ≤ vP ⬝ᵥ vP from sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    have := Real.mul_self_sqrt (show 0 ≤ vM ⬝ᵥ vM from sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    nlinarith [sq_nonneg (√(vP ⬝ᵥ vP) - √(vM ⬝ᵥ vM))]
  exact (hquad.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2ab hα)
    (by linarith))).trans_eq (by ring)

/-! ### 6. Independent Set Bounds from Expander Mixing -/

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- Any independent set `S` in a `d`-regular graph (`0 < d`) has `|S| ≤ |V| λ(G) / (d + λ(G))`. -/
theorem independentSet_le_of_expander_mixing (hreg : G.IsRegularOfDegree d) (hd : 0 < d)
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    (#S : ℝ) ≤ (Fintype.card V : ℝ) * secondAbsEigenvalue G /
      ((d : ℝ) + secondAbsEigenvalue G) := by
  have hden : 0 < (d : ℝ) + secondAbsEigenvalue G := by
    linarith [(Nat.cast_pos (α := ℝ)).mpr hd, secondAbsEigenvalue_nonneg G]
  by_cases hS0 : #S = 0
  · rw [hS0, Nat.cast_zero]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (secondAbsEigenvalue_nonneg G)) hden.le
  have hSpos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pos_of_ne_zero hS0) (Finset.card_le_univ S))
  have heml := expander_mixing_lemma hreg S S
  rw [orderedEdgesBetween_eq_zero_of_isIndepSet hS, Nat.cast_zero, zero_sub, abs_neg,
    abs_of_nonneg (by positivity),
    show (#S : ℝ) * (#S : ℝ) * (1 - (#S : ℝ) / (Fintype.card V : ℝ)) *
        (1 - (#S : ℝ) / (Fintype.card V : ℝ)) =
      ((#S : ℝ) * (1 - (#S : ℝ) / (Fintype.card V : ℝ))) ^ 2 by ring,
    Real.sqrt_sq (mul_nonneg hSpos.le (sub_nonneg.mpr ((div_le_one hn).mpr
      (by exact_mod_cast Finset.card_le_univ S))))] at heml
  have hmul := mul_le_mul_of_nonneg_right (by nlinarith : (d : ℝ) / (Fintype.card V : ℝ) * (#S : ℝ)
    ≤ secondAbsEigenvalue G * (1 - (#S : ℝ) / (Fintype.card V : ℝ))) hn.le
  rw [show (d : ℝ) / (Fintype.card V : ℝ) * (#S : ℝ) * (Fintype.card V : ℝ) = (d : ℝ) * (#S : ℝ) by
      field_simp [hn.ne'],
    show secondAbsEigenvalue G * (1 - (#S : ℝ) / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) =
      secondAbsEigenvalue G * ((Fintype.card V : ℝ) - (#S : ℝ)) by field_simp [hn.ne']] at hmul
  rw [le_div_iff₀ hden]; linarith

/-- The independence number of a `d`-regular graph (`0 < d`) satisfies `α(G) ≤ |V| λ / (d + λ)`. -/
theorem indepNum_le_of_expander_mixing (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    (G.indepNum : ℝ) ≤ (Fintype.card V : ℝ) * secondAbsEigenvalue G /
      ((d : ℝ) + secondAbsEigenvalue G) := by
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  rw [← hS.card_eq]; exact independentSet_le_of_expander_mixing hreg hd hS.isIndepSet

/-! ### 7. Hoffman's Delsarte Ratio Bound and Chromatic Number Lower Bound -/

variable [Nonempty V]

/-- In any nonempty `d`-regular graph (`0 < d`), the minimum adjacency eigenvalue is negative. -/
theorem adjEigenvalues_last_neg_of_isRegularOfDegree (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < 0 := by
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hrest : ∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i = -(d : ℝ) := by
    have := G.sum_adjEigenvalues_eq_zero; have := adjEigenvalues_zero_eq_of_isRegularOfDegree hreg
    have := Finset.add_sum_erase Finset.univ G.adjEigenvalues (Finset.mem_univ i₀); linarith
  by_contra hge; push Not at hge
  have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i := Finset.sum_nonneg fun i _ ↦
    hge.trans (G.adjEigenvalues_antitone (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt)))
  linarith [Nat.cast_pos (α := ℝ).mpr hd]

/-- **Hoffman's Delsarte Ratio Bound**: `|S| ≤ |V| (-μ_min) / (d - μ_min)` for independent `S`. -/
theorem hoffman_ratio_independence_bound (hreg : G.IsRegularOfDegree d) (hd : 0 < d)
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    let μ_min : ℝ := G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    (#S : ℝ) ≤ (Fintype.card V : ℝ) * (-μ_min) / ((d : ℝ) - μ_min) := by
  intro μ_min
  have hμ := adjEigenvalues_last_neg_of_isRegularOfDegree hreg hd
  have hden : 0 < (d : ℝ) - μ_min := by linarith [(Nat.cast_pos (α := ℝ)).mpr hd]
  by_cases hS0 : #S = 0
  · rw [hS0, Nat.cast_zero]; exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hden.le
  have hSpos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
  have hV0 : Fintype.card V ≠ 0 := Fintype.card_ne_zero
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let xS : V → ℝ := fun u ↦ (if u ∈ S then (1 : ℝ) else 0) - (#S : ℝ) / (Fintype.card V : ℝ)
  have hray : μ_min * (xS ⬝ᵥ xS) ≤ xS ⬝ᵥ (G.adjMatrix ℝ *ᵥ xS) := by
    have hq := dotProduct_pow_mulVec_spectral G 1 xS xS; simp only [pow_one] at hq
    rw [hq, dotProduct_self_spectral G xS, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right
      (G.adjEigenvalues_antitone (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt))) (sq_nonneg _)
  rw [(zero_sum_indicator_dot S hV0).2, centered_indicator_quad hreg hV0 S S,
    orderedEdgesBetween_eq_zero_of_isIndepSet hS, Nat.cast_zero, zero_sub] at hray
  have h1 : μ_min * (1 - (#S : ℝ) / (Fintype.card V : ℝ)) ≤
      -(d : ℝ) / (Fintype.card V : ℝ) * (#S : ℝ) :=
    le_of_mul_le_mul_left (by ring_nf at hray ⊢; linarith) hSpos
  have hmul := mul_le_mul_of_nonneg_right h1 hn.le
  rw [show μ_min * (1 - (#S : ℝ) / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) =
      μ_min * ((Fintype.card V : ℝ) - (#S : ℝ)) by field_simp [hn.ne'],
    show -(d : ℝ) / (Fintype.card V : ℝ) * (#S : ℝ) * (Fintype.card V : ℝ) = -(d : ℝ) * (#S : ℝ) by
      field_simp [hn.ne']] at hmul
  rw [le_div_iff₀ hden]; linarith

/-- **Hoffman's Independence Number Bound**: `α(G) ≤ |V| (-μ_min) / (d - μ_min)`. -/
theorem hoffman_indepNum_le (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    let μ_min : ℝ := G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    (G.indepNum : ℝ) ≤ (Fintype.card V : ℝ) * (-μ_min) / ((d : ℝ) - μ_min) := by
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  rw [← hS.card_eq]; exact hoffman_ratio_independence_bound hreg hd hS.isIndepSet

/-- **Hoffman's Colorability Lower Bound**: `1 - d / μ_min ≤ k` for any `k`-coloring. -/
theorem hoffman_colorable_lowerBound {k : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 0 < d)
    (hcol : G.Colorable k) :
    let μ_min : ℝ := G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    1 - (d : ℝ) / μ_min ≤ (k : ℝ) := by
  intro μ_min; obtain ⟨C⟩ := hcol
  have hμ := adjEigenvalues_last_neg_of_isRegularOfDegree hreg hd
  have hden : 0 < (d : ℝ) - μ_min := by linarith [(Nat.cast_pos (α := ℝ)).mpr hd]
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hle : (Fintype.card V : ℝ) ≤
      (k : ℝ) * ((Fintype.card V : ℝ) * (-μ_min) / ((d : ℝ) - μ_min)) := by
    have hcard : (Fintype.card V : ℝ) =
        ∑ c : Fin k, (#(Finset.univ.filter fun u : V ↦ C u = c) : ℝ) := by
      exact_mod_cast (by rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
        (f := fun u ↦ C u) (fun u _ ↦ Finset.mem_univ (C u))])
    conv_lhs => rw [hcard]
    exact (Finset.sum_le_sum fun c _ ↦ hoffman_ratio_independence_bound hreg hd
      fun u hu v hv _ hadj ↦ C.valid hadj ((Finset.mem_filter.mp hu).2.trans
        (Finset.mem_filter.mp hv).2.symm)).trans_eq (by simp [μ_min])
  have h3 : (d : ℝ) - μ_min ≤ (k : ℝ) * (-μ_min) := le_of_mul_le_mul_left (by
    have h1 := mul_le_mul_of_nonneg_right hle hden.le
    rw [show (k : ℝ) * ((Fintype.card V : ℝ) * (-μ_min) / ((d : ℝ) - μ_min)) * ((d : ℝ) - μ_min) =
      (Fintype.card V : ℝ) * ((k : ℝ) * (-μ_min)) by field_simp [hden.ne']] at h1; linarith) hn
  rw [show 1 - (d : ℝ) / μ_min = ((d : ℝ) - μ_min) / (-μ_min) by
      rw [sub_div, div_neg, div_neg, div_self hμ.ne]; ring,
    div_le_iff₀ (by linarith : 0 < -μ_min)]; linarith

/-- **Hoffman's Chromatic Number Lower Bound**: `1 - d / μ_min ≤ χ(G)`. -/
theorem hoffman_chromaticNumber_lowerBound (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    let μ_min : ℝ := G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    1 - (d : ℝ) / μ_min ≤ (G.chromaticNumber.toNat : ℝ) :=
  hoffman_colorable_lowerBound hreg hd (G.colorable_chromaticNumber_of_fintype)

/-! ### 8. Tanner's Vertex-Expansion Bound -/

/-- **Tanner's Vertex-Expansion Inequality**: `(λ² + (d² - λ²) |S|/|V|) |N(S)| ≥ d² |S|`. -/
theorem tanner_vertexExpansion_mul_ge (hreg : G.IsRegularOfDegree d) (S : Finset V) :
    let N_S : Finset V := Finset.univ.filter fun v : V ↦ ∃ u ∈ S, G.Adj u v
    (d : ℝ) ^ 2 * (#S : ℝ) ≤ ((secondAbsEigenvalue G) ^ 2 +
      ((d : ℝ) ^ 2 - (secondAbsEigenvalue G) ^ 2) * (#S : ℝ) / (Fintype.card V : ℝ)) *
      (#N_S : ℝ) := by
  intro N_S
  have hdiff_nn : 0 ≤ (d : ℝ) ^ 2 - (secondAbsEigenvalue G) ^ 2 := by
    nlinarith [secondAbsEigenvalue_le_of_isRegularOfDegree hreg, secondAbsEigenvalue_nonneg G]
  by_cases hS0 : #S = 0; · rw [hS0, Nat.cast_zero, mul_zero]; positivity
  have hSpos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let n : ℝ := (Fintype.card V : ℝ); let indS : V → ℝ := fun u ↦ if u ∈ S then 1 else 0
  let xS : V → ℝ := fun u ↦ indS u - (#S : ℝ) / n
  obtain ⟨hxS_sum, hxxS⟩ := zero_sum_indicator_dot S Fintype.card_ne_zero
  have hnorm_AindS : (G.adjMatrix ℝ *ᵥ indS) ⬝ᵥ (G.adjMatrix ℝ *ᵥ indS) ≤ (#S : ℝ) *
      ((secondAbsEigenvalue G) ^ 2 +
        ((d : ℝ) ^ 2 - (secondAbsEigenvalue G) ^ 2) * (#S : ℝ) / n) := by
    have horth : (G.adjMatrix ℝ *ᵥ indS) ⬝ᵥ (G.adjMatrix ℝ *ᵥ indS) =
        (G.adjMatrix ℝ *ᵥ xS) ⬝ᵥ (G.adjMatrix ℝ *ᵥ xS) + (d : ℝ) ^ 2 * (#S : ℝ) ^ 2 / n := by
      have hAeq : G.adjMatrix ℝ *ᵥ indS =
          (G.adjMatrix ℝ *ᵥ xS) + fun _ ↦ (d : ℝ) * ((#S : ℝ) / n) := by
        rw [show indS = xS + fun _ ↦ (#S : ℝ) / n by ext u; simp [xS], Matrix.mulVec_add,
          adjMatrix_mulVec_const_regular hreg]
      rw [hAeq, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_const_right,
        dotProduct_const_left, dotProduct_const_const,
        show ∑ v : V, (G.adjMatrix ℝ *ᵥ xS) v = 0 by
          rw [sum_adjMatrix_mulVec_regular hreg, hxS_sum, mul_zero], zero_mul, mul_zero,
        show (n : ℝ) * ((d : ℝ) * ((#S : ℝ) / n) * ((d : ℝ) * ((#S : ℝ) / n))) =
          (d : ℝ) ^ 2 * (#S : ℝ) ^ 2 / n by field_simp [hn.ne']]; ring
    have hbd : (G.adjMatrix ℝ *ᵥ xS) ⬝ᵥ (G.adjMatrix ℝ *ᵥ xS) ≤
        (secondAbsEigenvalue G) ^ 2 * (xS ⬝ᵥ xS) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, SimpleGraph.transpose_adjMatrix,
        dotProduct_comm, show G.adjMatrix ℝ *ᵥ (G.adjMatrix ℝ *ᵥ xS) = (G.adjMatrix ℝ) ^ 2 *ᵥ xS by
          rw [sq, ← Matrix.mulVec_mulVec]]
      have hnn : 0 ≤ xS ⬝ᵥ xS := Finset.sum_nonneg fun u _ ↦ mul_self_nonneg (xS u)
      calc xS ⬝ᵥ ((G.adjMatrix ℝ) ^ 2 *ᵥ xS) ≤ |xS ⬝ᵥ ((G.adjMatrix ℝ) ^ 2 *ᵥ xS)| := le_abs_self _
        _ ≤ (secondAbsEigenvalue G) ^ 2 * √(xS ⬝ᵥ xS) * √(xS ⬝ᵥ xS) :=
            spectral_dotProduct_pow_bound_of_sum_eq_zero hreg 2 hxS_sum hxS_sum
        _ = _ := by rw [mul_assoc, Real.mul_self_sqrt hnn]
    rw [hxxS] at hbd
    linarith [show (secondAbsEigenvalue G) ^ 2 * ((#S : ℝ) * (1 - (#S : ℝ) / n)) +
      (d : ℝ) ^ 2 * (#S : ℝ) ^ 2 / n = (#S : ℝ) * ((secondAbsEigenvalue G) ^ 2 +
      ((d : ℝ) ^ 2 - (secondAbsEigenvalue G) ^ 2) * (#S : ℝ) / n) by ring]
  have hsupp : ∀ v : V, v ∉ N_S → (G.adjMatrix ℝ *ᵥ indS) v = 0 := fun v hv ↦
    Finset.sum_eq_zero fun u _ ↦ by
      by_cases hu : u ∈ S
      · have : ¬ G.Adj v u := fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, u, hu, h.symm⟩)
        simp [SimpleGraph.adjMatrix_apply, this]
      · simp [indS, hu]
  have hcs : ((d : ℝ) * (#S : ℝ)) ^ 2 ≤
      (#N_S : ℝ) * ((G.adjMatrix ℝ *ᵥ indS) ⬝ᵥ (G.adjMatrix ℝ *ᵥ indS)) := by
    rw [show (d : ℝ) * (#S : ℝ) = ∑ v ∈ N_S, (G.adjMatrix ℝ *ᵥ indS) v from by
          rw [Finset.sum_subset (Finset.subset_univ N_S) fun v _ hv ↦ hsupp v hv,
            sum_adjMatrix_mulVec_regular hreg]; simp [indS],
      show (G.adjMatrix ℝ *ᵥ indS) ⬝ᵥ (G.adjMatrix ℝ *ᵥ indS) =
          ∑ v ∈ N_S, ((G.adjMatrix ℝ *ᵥ indS) v) ^ 2 from by
        simp only [dotProduct, sq]
        exact (Finset.sum_subset (Finset.subset_univ N_S) fun v _ hv ↦ by simp [hsupp v hv]).symm]
    simpa using Finset.sum_mul_sq_le_sq_mul_sq N_S (fun _ ↦ (1 : ℝ)) (G.adjMatrix ℝ *ᵥ indS)
  exact le_of_mul_le_mul_left
    (by nlinarith [mul_le_mul_of_nonneg_left hnorm_AindS (Nat.cast_nonneg (#N_S))]) hSpos

/-- **Tanner's Vertex-Expansion Bound**: `|N(S)| ≥ d² |S| / (λ² + (d² - λ²) |S|/|V|)`. -/
theorem tanner_vertexExpansion_lowerBound (hreg : G.IsRegularOfDegree d) (hd : 0 < d)
    (S : Finset V) :
    let N_S : Finset V := Finset.univ.filter fun v : V ↦ ∃ u ∈ S, G.Adj u v
    (d : ℝ) ^ 2 * (#S : ℝ) / ((secondAbsEigenvalue G) ^ 2 +
      ((d : ℝ) ^ 2 - (secondAbsEigenvalue G) ^ 2) * (#S : ℝ) / (Fintype.card V : ℝ)) ≤
      (#N_S : ℝ) := by
  intro N_S
  have hlp := secondAbsEigenvalue_pos_of_isRegularOfDegree hreg hd
  have hdiff_nn : 0 ≤ (d : ℝ) ^ 2 - (secondAbsEigenvalue G) ^ 2 := by
    nlinarith [secondAbsEigenvalue_le_of_isRegularOfDegree hreg]
  have hden : 0 < (secondAbsEigenvalue G) ^ 2 +
      ((d : ℝ) ^ 2 - (secondAbsEigenvalue G) ^ 2) * (#S : ℝ) / (Fintype.card V : ℝ) := by
    have : 0 ≤ ((d : ℝ) ^ 2 - (secondAbsEigenvalue G) ^ 2) * (#S : ℝ) / (Fintype.card V : ℝ) := by
      positivity
    nlinarith [sq_pos_of_pos hlp]
  rw [div_le_iff₀ hden]; simpa [mul_comm] using tanner_vertexExpansion_mul_ge hreg S

/-! ### 9. Logarithmic Diameter Bound -/

private lemma card_ge_three_of_secondAbs_lt (hreg : G.IsRegularOfDegree d)
    (hlam : secondAbsEigenvalue G < (d : ℝ)) : 3 ≤ Fintype.card V := by
  have hd_pos : 0 < d := by exact_mod_cast (secondAbsEigenvalue_nonneg G).trans_lt hlam
  have hdeg_lt : d < Fintype.card V := by
    obtain ⟨w⟩ := ‹Nonempty V›; have := hreg w; have := G.degree_lt_card_verts w; omega
  by_contra hlt; have hV2 : Fintype.card V = 2 := by omega
  have hsum := G.sum_adjEigenvalues_eq_zero; have hlam0 :=
    adjEigenvalues_zero_eq_of_isRegularOfDegree hreg
  have hu : (Finset.univ : Finset (Fin (Fintype.card V))) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases (by omega : i.val = 0 ∨ i.val = 1) with h0 | h1
    exacts [Or.inl (Fin.ext h0), Or.inr (Fin.ext h1)]
  rw [hu, Finset.sum_pair (fun h ↦ absurd (congrArg Fin.val h) (by simp))] at hsum
  have h1 := abs_adjEigenvalues_le_secondAbsEigenvalue (G := G) (i := ⟨1, by omega⟩) (by simp)
  rw [show G.adjEigenvalues ⟨1, by omega⟩ = -(d : ℝ) by linarith, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg d)] at h1; linarith

private lemma edist_le_of_pow_le (hreg : G.IsRegularOfDegree d)
    (hlam : secondAbsEigenvalue G < (d : ℝ)) {k : ℕ} (hk : 1 ≤ k)
    (hpow : (secondAbsEigenvalue G) ^ k * ((Fintype.card V : ℝ) - 1) ≤ (d : ℝ) ^ k)
    {u v : V} (huv : u ≠ v) : G.edist u v ≤ k := by
  have hd_pos : 0 < d := by exact_mod_cast (secondAbsEigenvalue_nonneg G).trans_lt hlam
  have hV3 : 3 ≤ Fintype.card V := card_ge_three_of_secondAbs_lt hreg hlam
  let n : ℝ := (Fintype.card V : ℝ); have hn : 0 < n := Nat.cast_pos.mpr (by omega)
  let xu : V → ℝ := fun w ↦ (if w = u then (1 : ℝ) else 0) - 1 / n
  let xv : V → ℝ := fun w ↦ (if w = v then (1 : ℝ) else 0) - 1 / n
  have hxv_sum : ∑ w : V, xv w = 0 := by simp [xv, n]
  have hdot : ∀ a : V, (fun w ↦ (if w = a then (1 : ℝ) else 0) - 1 / n) ⬝ᵥ
      (fun w ↦ (if w = a then (1 : ℝ) else 0) - 1 / n) = (n - 1) / n := fun a ↦ by
    have h := (zero_sum_indicator_dot ({a} : Finset V) (by omega)).2
    simp only [Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at h
    rw [h]; dsimp only [n]; field_simp [hn.ne']
  have hT : ∀ m : ℕ, ((G.adjMatrix ℝ) ^ m)ᵀ = (G.adjMatrix ℝ) ^ m := fun m ↦ by
    rw [Matrix.transpose_pow, SimpleGraph.transpose_adjMatrix]
  have hAm_apply : ∀ (m : ℕ) (w : V),
      ((G.adjMatrix ℝ) ^ m *ᵥ xv) w = ((G.adjMatrix ℝ) ^ m) w v - (d : ℝ) ^ m / n := fun m w ↦ by
    rw [show xv = (fun w ↦ if w = v then (1 : ℝ) else 0) - fun _ ↦ 1 / n from rfl,
      Matrix.mulVec_sub, adjMatrix_pow_mulVec_const hreg m (1 / n)]
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have hAk_eq : xu ⬝ᵥ ((G.adjMatrix ℝ) ^ k *ᵥ xv) = ((G.adjMatrix ℝ) ^ k) u v - (d : ℝ) ^ k / n :=
    by
    have hsum0 : ∑ w : V, ((G.adjMatrix ℝ) ^ k *ᵥ xv) w = 0 := by
      have := congrArg (· ⬝ᵥ xv) (adjMatrix_pow_mulVec_const hreg k 1)
      rw [← hT k, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec] at this
      simpa [dotProduct, ← Finset.mul_sum, hxv_sum] using this
    rw [show xu = (fun w ↦ if w = u then (1 : ℝ) else 0) - fun _ ↦ 1 / n from rfl, sub_dotProduct,
      dotProduct_const_left, hsum0, mul_zero, sub_zero]
    simpa [dotProduct] using hAm_apply k u
  by_cases hpos_k : 0 < ((G.adjMatrix ℝ) ^ k) u v
  · by_contra hnot
    linarith [SimpleGraph.adjMatrix_pow_apply_eq_zero_of_lt_edist (R := ℝ) (lt_of_not_ge hnot)]
  have hzero : ((G.adjMatrix ℝ) ^ k) u v = 0 := le_antisymm (not_lt.mp hpos_k)
    (by rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk]; exact Nat.cast_nonneg _)
  have hquad_le : xu ⬝ᵥ ((G.adjMatrix ℝ) ^ k *ᵥ xv) ≤
      -(secondAbsEigenvalue G) ^ k * ((n - 1) / n) := by
    rw [hAk_eq, hzero, zero_sub]; dsimp only [n]
    have := div_le_div_of_nonneg_right hpow hn.le
    linarith [show -(secondAbsEigenvalue G) ^ k * (((Fintype.card V : ℝ) - 1) /
      (Fintype.card V : ℝ)) = -((secondAbsEigenvalue G) ^ k * ((Fintype.card V : ℝ) - 1) /
      (Fintype.card V : ℝ)) by ring]
  have hA2k_le : ((G.adjMatrix ℝ) ^ k *ᵥ xv) ⬝ᵥ ((G.adjMatrix ℝ) ^ k *ᵥ xv) ≤
      (secondAbsEigenvalue G) ^ (2 * k) * ((n - 1) / n) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT k, dotProduct_comm,
      show (G.adjMatrix ℝ) ^ k *ᵥ ((G.adjMatrix ℝ) ^ k *ᵥ xv) = (G.adjMatrix ℝ) ^ (2 * k) *ᵥ xv
        from by rw [two_mul, pow_add, ← Matrix.mulVec_mulVec]]
    have hnn : 0 ≤ (n - 1) / n := div_nonneg
      (sub_nonneg.mpr (by dsimp [n]; exact_mod_cast (by omega : 1 ≤ Fintype.card V))) hn.le
    exact (le_abs_self _).trans ((spectral_dotProduct_pow_bound_of_sum_eq_zero hreg (2 * k) hxv_sum
      hxv_sum).trans_eq (by rw [hdot v, mul_assoc, Real.mul_self_sqrt hnn]))
  let z : V → ℝ := (secondAbsEigenvalue G) ^ k • xu + (G.adjMatrix ℝ) ^ k *ᵥ xv
  have hzz_eq : z ⬝ᵥ z = (secondAbsEigenvalue G) ^ (2 * k) * ((n - 1) / n) +
      2 * (secondAbsEigenvalue G) ^ k * (xu ⬝ᵥ ((G.adjMatrix ℝ) ^ k *ᵥ xv)) +
      ((G.adjMatrix ℝ) ^ k *ᵥ xv) ⬝ᵥ ((G.adjMatrix ℝ) ^ k *ᵥ xv) := by
    simp only [z, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm ((G.adjMatrix ℝ) ^ k *ᵥ xv) xu, two_mul, pow_add]
    rw [show xu ⬝ᵥ xu = (n - 1) / n from hdot u]; ring
  have h2mul : 2 * (secondAbsEigenvalue G) ^ k * (xu ⬝ᵥ ((G.adjMatrix ℝ) ^ k *ᵥ xv)) ≤
      -2 * (secondAbsEigenvalue G) ^ (2 * k) * ((n - 1) / n) := by
    have := mul_le_mul_of_nonneg_left hquad_le
      (mul_nonneg zero_le_two (pow_nonneg (secondAbsEigenvalue_nonneg G) k))
    rw [show (secondAbsEigenvalue G) ^ (2 * k) =
      (secondAbsEigenvalue G) ^ k * (secondAbsEigenvalue G) ^ k by rw [two_mul, pow_add]]; linarith
  have hz0 : z = 0 := eq_zero_of_dotProduct_self_le_zero (by linarith)
  by_cases hk1 : k = 1
  · subst hk1
    have hv_eq : ((G.adjMatrix ℝ) ^ 1 *ᵥ xv) v = -((secondAbsEigenvalue G) ^ 1 * xu v) := by
      have := congrFun hz0 v
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this; linarith
    rw [hAm_apply 1 v, pow_one, pow_one] at hv_eq
    simp only [show (G.adjMatrix ℝ) v v = 0 by simp [SimpleGraph.adjMatrix_apply], zero_sub, xu,
      huv.symm, ↓reduceIte, mul_neg, neg_neg] at hv_eq
    have : -(d : ℝ) = secondAbsEigenvalue G := by field_simp [hn.ne'] at hv_eq; linarith
    linarith [Nat.cast_pos (α := ℝ).mpr hd_pos, secondAbsEigenvalue_nonneg G]
  have hk2 : 2 ≤ k := by omega
  have hnorm_eq : ((G.adjMatrix ℝ) ^ k *ᵥ xv) ⬝ᵥ ((G.adjMatrix ℝ) ^ k *ᵥ xv) =
      (secondAbsEigenvalue G) ^ (2 * k) * (xv ⬝ᵥ xv) := by
    have : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun w _ ↦ mul_self_nonneg (z w); rw [hdot v]; linarith
  let c : Fin (Fintype.card V) → ℝ := fun j ↦ inner ℝ (adjEigBasis G j) (WithLp.toLp 2 xv)
  have hc0 : c ⟨0, by omega⟩ = 0 := inner_eig_zero_eq_zero hreg (by omega) (by
    exact_mod_cast (le_abs_self _).trans_lt ((abs_adjEigenvalues_le_secondAbsEigenvalue
      (G := G) (i := ⟨1, by omega⟩) (by simp)).trans_lt hlam)) hxv_sum
  have hspec_eq : ∑ j : Fin (Fintype.card V),
      ((secondAbsEigenvalue G) ^ (2 * k) - (G.adjEigenvalues j) ^ (2 * k)) * (c j) ^ 2 = 0 := by
    rw [show ((G.adjMatrix ℝ) ^ k *ᵥ xv) ⬝ᵥ ((G.adjMatrix ℝ) ^ k *ᵥ xv) =
          ∑ j, (G.adjEigenvalues j) ^ (2 * k) * (c j) ^ 2 by
        rw [dotProduct_self_spectral G]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [spectral_repr_pow_mulVec G k xv j, mul_pow, ← pow_mul, mul_comm k 2],
      dotProduct_self_spectral G xv, Finset.mul_sum] at hnorm_eq
    simpa [sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr hnorm_eq.symm
  have hA2_xv : (G.adjMatrix ℝ) ^ 2 *ᵥ xv = (secondAbsEigenvalue G) ^ 2 • xv := by
    apply WithLp.toLp_injective 2; apply (adjEigBasis G).repr.injective; ext j
    simp only [OrthonormalBasis.repr_apply_apply]
    change inner ℝ (adjEigBasis G j) (WithLp.toLp 2 ((G.adjMatrix ℝ) ^ 2 *ᵥ xv)) =
      inner ℝ (adjEigBasis G j) ((secondAbsEigenvalue G) ^ 2 • WithLp.toLp 2 xv)
    rw [spectral_repr_pow_mulVec G 2 xv j, inner_smul_right]
    by_cases hcj : c j = 0; · dsimp only [c] at hcj; rw [hcj]; simp
    · have hnn : ∀ i, 0 ≤ ((secondAbsEigenvalue G) ^ (2 * k) -
          (G.adjEigenvalues i) ^ (2 * k)) * (c i) ^ 2 := fun i ↦ by
        by_cases hi0 : i = ⟨0, by omega⟩; · subst hi0; rw [hc0]; simp
        · have hle : (G.adjEigenvalues i) ^ (2 * k) ≤ (secondAbsEigenvalue G) ^ (2 * k) := by
            rw [show (G.adjEigenvalues i) ^ (2 * k) = |G.adjEigenvalues i| ^ (2 * k) by
              rw [pow_mul, pow_mul, sq_abs]]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_adjEigenvalues_le_secondAbsEigenvalue
              (Nat.pos_of_ne_zero fun h0 ↦ hi0 (Fin.ext h0))) _
          exact mul_nonneg (by linarith) (sq_nonneg _)
      have h0 := le_antisymm ((Finset.single_le_sum (fun i _ ↦ hnn i)
        (Finset.mem_univ j)).trans_eq hspec_eq) (hnn j)
      have hdiff0 : (G.adjEigenvalues j) ^ (2 * k) = (secondAbsEigenvalue G) ^ (2 * k) := by
        have := (mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 hcj); linarith
      have hsq : (G.adjEigenvalues j) ^ 2 = (secondAbsEigenvalue G) ^ 2 :=
        (pow_left_inj₀ (sq_nonneg _) (sq_nonneg _) (by omega : k ≠ 0)).mp
          (by rw [← pow_mul, ← pow_mul, hdiff0]); rw [hsq]
  have hpos2 : 0 < ((G.adjMatrix ℝ) ^ 2) u v := by
    have hu_eq := congrFun hA2_xv u; rw [hAm_apply 2 u] at hu_eq
    simp only [Pi.smul_apply, smul_eq_mul, xv, huv, ↓reduceIte, zero_sub] at hu_eq
    rw [show ((G.adjMatrix ℝ) ^ 2) u v = ((d : ℝ) ^ 2 - (secondAbsEigenvalue G) ^ 2) / n by
      linarith [show (d : ℝ) ^ 2 / n - (secondAbsEigenvalue G) ^ 2 * (1 / n) =
        ((d : ℝ) ^ 2 - (secondAbsEigenvalue G) ^ 2) / n by ring]]
    exact div_pos (by nlinarith [secondAbsEigenvalue_nonneg G]) hn
  have hed2 : G.edist u v ≤ 2 := by
    by_contra hnot
    linarith [SimpleGraph.adjMatrix_pow_apply_eq_zero_of_lt_edist (R := ℝ) (lt_of_not_ge hnot)]
  exact hed2.trans (by exact_mod_cast hk2)

private lemma ediam_le_ceil_log (hreg : G.IsRegularOfDegree d)
    (hlam : secondAbsEigenvalue G < (d : ℝ)) :
    G.ediam ≤ Nat.ceil (Real.log ((Fintype.card V : ℝ) - 1) /
      Real.log ((d : ℝ) / secondAbsEigenvalue G)) := by
  have hd_pos : 0 < d := by exact_mod_cast (secondAbsEigenvalue_nonneg G).trans_lt hlam
  have hlp := secondAbsEigenvalue_pos_of_isRegularOfDegree hreg hd_pos
  have hV3R : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast card_ge_three_of_secondAbs_lt hreg hlam
  let k : ℕ := Nat.ceil (Real.log ((Fintype.card V : ℝ) - 1) /
    Real.log ((d : ℝ) / secondAbsEigenvalue G))
  have hln : 0 < Real.log ((Fintype.card V : ℝ) - 1) := Real.log_pos (by linarith)
  have hlr : 0 < Real.log ((d : ℝ) / secondAbsEigenvalue G) :=
    Real.log_pos ((one_lt_div hlp).mpr hlam)
  have hk_pow : (secondAbsEigenvalue G) ^ k * ((Fintype.card V : ℝ) - 1) ≤ (d : ℝ) ^ k := by
    have h2 : (Fintype.card V : ℝ) - 1 ≤ ((d : ℝ) / secondAbsEigenvalue G) ^ k :=
      (Real.exp_log (by linarith)).symm.trans_le ((Real.exp_le_exp.mpr
        ((div_le_iff₀ hlr).mp (Nat.le_ceil _))).trans_eq
          (by rw [← Real.log_pow, Real.exp_log (by positivity)]))
    rw [div_pow, le_div_iff₀ (pow_pos hlp k)] at h2; linarith
  exact SimpleGraph.ediam_le_of_edist_le fun u v ↦ by
    by_cases huv : u = v; · subst huv; simp
    · exact edist_le_of_pow_le hreg hlam (Nat.ceil_pos.mpr (div_pos hln hlr)) hk_pow huv

/-- Any nonempty `d`-regular graph with `secondAbsEigenvalue G < d` is connected. -/
theorem connected_of_secondAbsEigenvalue_lt (hreg : G.IsRegularOfDegree d)
    (hlam : secondAbsEigenvalue G < (d : ℝ)) : G.Connected :=
  SimpleGraph.connected_iff_ediam_ne_top.mpr
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (ediam_le_ceil_log hreg hlam))

/-- **Logarithmic Diameter Bound**: `G.diam ≤ ⌈log (|V| - 1) / log (d / λ(G))⌉`. -/
theorem expander_diameter_upperBound (hreg : G.IsRegularOfDegree d)
    (hlam : secondAbsEigenvalue G < (d : ℝ)) :
    G.diam ≤ Nat.ceil (Real.log ((Fintype.card V : ℝ) - 1) /
      Real.log ((d : ℝ) / secondAbsEigenvalue G)) := by
  have hed := ediam_le_ceil_log hreg hlam
  exact_mod_cast (SimpleGraph.natCast_diam_eq_ediam_iff.mpr
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed)).trans_le hed

end BiluLinialConverse

/-! ### 10. Sharpness and Non-Vacuity Witnesses -/

/-- Sharpness witness on `K₃`: `λ(K₃) = 1`, `α(K₃) = 1`, `χ(K₃) = 3`, and `diam(K₃) = 1`. -/
theorem completeGraph_fin_three_expander_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    G.IsRegularOfDegree 2 ∧ secondAbsEigenvalue G = 1 ∧ G.indepNum = 1 ∧
      G.chromaticNumber = 3 ∧ G.diam = 1 := by
  intro G
  have hreg : G.IsRegularOfDegree 2 := fun v ↦ by fin_cases v <;> decide
  have hspec := SimpleGraph.isSpectralExpander_top_fin_three
  have hsec : secondAbsEigenvalue G = 1 := le_antisymm
    ((secondAbsEigenvalue_le_iff G zero_le_one).mpr fun i hi ↦ hspec.abs_adjEigenvalues_le hi)
    (by by_contra hlt; push Not at hlt
        linarith [SimpleGraph.isSpectralExpander_top_fin_three_iff.mp
          (isSpectralExpander_secondAbsEigenvalue hreg hspec.connected)])
  have hind : G.indepNum = 1 := by
    have hle := indepNum_le_of_expander_mixing hreg (by decide)
    rw [hsec] at hle; simp only [Fintype.card_fin, Nat.cast_ofNat] at hle
    have hle1 : G.indepNum ≤ 1 := by exact_mod_cast (by linarith : (G.indepNum : ℝ) ≤ 1)
    have hge1 : 1 ≤ G.indepNum := by
      simpa using (show G.IsIndepSet (({0} : Finset (Fin 3)) : Set (Fin 3)) from fun a ha b hb h ↦
        by simp at ha hb; exact absurd (ha.trans hb.symm) h).card_le_indepNum
    omega
  exact ⟨hreg, hsec, hind, by simp [G, SimpleGraph.chromaticNumber_top],
    by simp [G, SimpleGraph.diam_top]⟩

/-- Sharpness witness on `C₄`: `2`-regular with `λ = 2`, `μ_min = -2`, `|N({0})| = 2`. -/
theorem cycleGraph_four_hoffman_tanner_witness :
    let G := SimpleGraph.cycleGraph 4
    G.IsRegularOfDegree 2 ∧ secondAbsEigenvalue G = 2 ∧ G.adjEigenvalues ⟨3, by simp⟩ = -2 ∧
      #(Finset.univ.filter fun v : Fin 4 ↦
        ∃ u ∈ ({(0 : Fin 4)} : Finset (Fin 4)), G.Adj u v) = 2 := by
  intro G
  have hreg : G.IsRegularOfDegree 2 := SimpleGraph.isRegularOfDegree_cycleGraph (by decide)
  have hlast : G.adjEigenvalues ⟨3, by simp⟩ = -2 := by
    simpa [G, adjSpectralRadius_eq_of_isRegularOfDegree hreg] using
      SimpleGraph.adjEigenvalues_last_cycleGraph_four
  have hsec : secondAbsEigenvalue G = 2 := le_antisymm (secondAbsEigenvalue_le_of_isRegularOfDegree
    hreg) (by have := abs_adjEigenvalues_le_secondAbsEigenvalue (G := G) (i := ⟨3, by simp⟩)
                (by decide); rw [hlast] at this; norm_num at this; exact this)
  exact ⟨hreg, hsec, hlast, by decide⟩

/-- Non-vacuity witness on `(3, 2)`-biregular `K_{2, 3}` with exact edge count `e(S, T) = 2`. -/
theorem completeBipartite_biregular_witness :
    let G := completeBipartiteGraph (Fin 2) (Fin 3)
    let _ : DecidableRel G.Adj := fun x y ↦ by
      dsimp only [G, completeBipartiteGraph]; infer_instance
    (∀ u₁ u₂ : Fin 2, ¬ G.Adj (.inl u₁) (.inl u₂)) ∧
    (∀ v₁ v₂ : Fin 3, ¬ G.Adj (.inr v₁) (.inr v₂)) ∧
    (∀ u : Fin 2, G.degree (.inl u) = 3) ∧ (∀ v : Fin 3, G.degree (.inr v) = 2) ∧
    orderedEdgesBetween G (({0} : Finset (Fin 2)).map ⟨Sum.inl, Sum.inl_injective⟩)
      (({0, 1} : Finset (Fin 3)).map ⟨Sum.inr, Sum.inr_injective⟩) = 2 := by
  intro G instDec
  refine ⟨fun _ _ ↦ by simp [G], fun _ _ ↦ by simp [G],
    fun u ↦ by rw [← G.card_neighborFinset_eq_degree, show G.neighborFinset (.inl u) =
      (Finset.univ : Finset (Fin 3)).map ⟨Sum.inr, Sum.inr_injective⟩ by
        ext w; cases w <;> simp [G]]; simp,
    fun v ↦ by rw [← G.card_neighborFinset_eq_degree, show G.neighborFinset (.inr v) =
      (Finset.univ : Finset (Fin 2)).map ⟨Sum.inl, Sum.inl_injective⟩ by
        ext w; cases w <;> simp [G]]; simp, ?_⟩
  rw [orderedEdgesBetween_def, show Rel.interedges G.Adj
      (({0} : Finset (Fin 2)).map ⟨Sum.inl, Sum.inl_injective⟩)
      (({0, 1} : Finset (Fin 3)).map ⟨Sum.inr, Sum.inr_injective⟩) =
      {(Sum.inl (0 : Fin 2), Sum.inr (0 : Fin 3)), (Sum.inl (0 : Fin 2), Sum.inr (1 : Fin 3))} by
    ext ⟨x, y⟩; cases x <;> cases y <;> simp [G, Rel.mem_interedges_iff]; tauto]; decide

end SimpleGraph.ExpanderToolkit
