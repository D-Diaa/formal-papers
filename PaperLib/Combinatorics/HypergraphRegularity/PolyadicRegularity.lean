module

public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicCountingTools
public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicPartition
public import PaperLib.Meta.Megatheorem
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Partition.Equipartition
public import TauCeti.Combinatorics.Hypergraph.Basic
public import TauCeti.Combinatorics.Hypergraph.Complex.Basic

import PaperLib.Combinatorics.HypergraphRegularity.PolyadicCountingProof
import PaperLib.Combinatorics.HypergraphRegularity.PolyadicProof
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma

/-!
# Polyadic Regularity, Rödl–Skokan–Gowers Regularity, and Dense Hypergraph Counting

Under standard Lean axioms, polyadic regularity and slicing inheritance for uniform hypergraphs
and
`TauCeti.HypergraphComplex`, pure-proof under standard Lean axioms of Rödl–Skokan–Gowers strong
`k`-uniform polyadic
regularity, pure-proof under standard Lean axioms of the Nagle–Rödl–Schacht / Gowers dense
`k`-uniform
hypergraph counting lemma, `@[megatheorem_corollary]` consequences, and base cases in Lean with
standard axioms and
sharpness results. Level-1 partitions use `Finpartition (Finset.univ : Finset V)` with
`IsEquipartition`; transversal `partiteSupportedCliques` give exact denominator `n ^ 2` at `j = 2`.

## Main declarations

* General regularity & slicing: `TauCeti.supportedCliques`, `relativeDensity`,
  `tupleSupportedCliques`, `tupleRelativeDensity`, `IsPolyadicRegular`, `IsPolyadicSelfRegular`,
  `abs_relativeDensity_sub_le_of_isPolyadicRegular`, `IsPolyadicRegular.slice`,
  `IsPolyadicRegular.slice_selfRegular`.
* Polyadic partitions & RSG regularity: `TauCeti.crossEdges`, `partCrossEdges`,
  `polyadSupportedCliques`, `IsPolyadRegular`, `IsPolyadSelfRegular`, `polyads`,
  `IsPolyadicPartitionFamily`, `irregularPolyadCliques`,
  `UniformHypergraph.AdmitsRegularPolyadicPartition`,
  `UniformHypergraph.rodl_skokan_gowers_regularity`,
  `UniformHypergraph.rodl_skokan_gowers_regularity_const`.
* Partite complexes & dense counting: `HypergraphComplex.IsPartiteComplex`, `partiteCliques`,
  `partiteSupportedCliques`, `IsPartitePolyadicRegular`, `canonicalPartiteCopies`,
  `expectedPartiteCopies`, `completePartite`, `HypergraphComplex.dense_hypergraph_counting`,
  `HypergraphComplex.exists_canonicalPartiteCopy_of_dense_counting`.
* Base cases (under standard Lean axioms) & sharpness:
  `UniformHypergraph.admitsRegularPolyadicPartition_empty`,
  `UniformHypergraph.rodl_skokan_gowers_regularity_two`, `not_isPolyadicSelfRegular_zero_delta`,
  `HypergraphComplex.card_canonicalPartiteCopies_empty`,
  `HypergraphComplex.card_canonicalPartiteCopies_complete_partite`,
  `HypergraphComplex.not_dense_counting_without_regularity`.
-/

public section

open Finset

namespace TauCeti

/-! ### General polyadic regularity and slicing inheritance -/

section PolyadicRegularity

variable {V : Type*} [DecidableEq V]

/-- Relative density `#(H ∩ K_j(G)) / #K_j(G)` of `H` with respect to `G` on `S`. -/
noncomputable def relativeDensity (S : Finset V) (j : ℕ) (H G : Finset (Finset V)) : ℝ :=
  (#(H ∩ supportedCliques S (j - 1) j G) : ℝ) / (#(supportedCliques S (j - 1) j G) : ℝ)

/-- Definitional equality unfolding `relativeDensity S j H G`. -/
lemma relativeDensity_def (S : Finset V) (j : ℕ) (H G : Finset (Finset V)) :
    relativeDensity S j H G =
      (#(H ∩ supportedCliques S (j - 1) j G) : ℝ) / (#(supportedCliques S (j - 1) j G) : ℝ) := by
  rfl

/-- Union `⋃ s, K_j(Q s)` of supported `j`-cliques across an `r`-tuple `Q`. -/
def tupleSupportedCliques (S : Finset V) (j r : ℕ)
    (Q : Fin r → Finset (Finset V)) : Finset (Finset V) :=
  univ.biUnion fun s ↦ supportedCliques S (j - 1) j (Q s)

/-- Membership characterization for `tupleSupportedCliques S j r Q`. -/
@[simp, grind =] lemma mem_tupleSupportedCliques {S M : Finset V} {j r : ℕ}
    {Q : Fin r → Finset (Finset V)} :
    M ∈ tupleSupportedCliques S j r Q ↔ ∃ s : Fin r, M ∈ supportedCliques S (j - 1) j (Q s) := by
  simp [tupleSupportedCliques]

/-- For `1 ≤ r`, the union of supported cliques over a constant `r`-tuple `fun _ ↦ G` equals
`supportedCliques S (j - 1) j G`. -/
lemma tupleSupportedCliques_const {S : Finset V} {j r : ℕ} (hr : 1 ≤ r) (G : Finset (Finset V)) :
    tupleSupportedCliques S j r (fun _ ↦ G) = supportedCliques S (j - 1) j G := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩; ext M; simp

/-- Every clique in `tupleSupportedCliques S j r Q` is a `j`-element subset of `S`. -/
lemma tupleSupportedCliques_subset_powersetCard (S : Finset V) (j r : ℕ)
    (Q : Fin r → Finset (Finset V)) :
    tupleSupportedCliques S j r Q ⊆ S.powersetCard j := fun _ hM ↦
  (mem_supportedCliques.mp (mem_tupleSupportedCliques.mp hM).choose_spec).1

/-- Relative density `#(H ∩ K_j(Q)) / #K_j(Q)` of `H` over an `r`-tuple `Q` on `S`. -/
noncomputable def tupleRelativeDensity (S : Finset V) (j r : ℕ) (H : Finset (Finset V))
    (Q : Fin r → Finset (Finset V)) : ℝ :=
  (#(H ∩ tupleSupportedCliques S j r Q) : ℝ) / (#(tupleSupportedCliques S j r Q) : ℝ)

/-- Definitional equality unfolding `tupleRelativeDensity S j r H Q`. -/
lemma tupleRelativeDensity_def (S : Finset V) (j r : ℕ) (H : Finset (Finset V))
    (Q : Fin r → Finset (Finset V)) :
    tupleRelativeDensity S j r H Q =
      (#(H ∩ tupleSupportedCliques S j r Q) : ℝ) / (#(tupleSupportedCliques S j r Q) : ℝ) := by
  rfl

/-- For `1 ≤ r`, `tupleRelativeDensity` over a constant `r`-tuple agrees with `relativeDensity`. -/
lemma tupleRelativeDensity_const {S : Finset V} {j r : ℕ} (hr : 1 ≤ r) (H G : Finset (Finset V)) :
    tupleRelativeDensity S j r H (fun _ ↦ G) = relativeDensity S j H G := by
  rw [tupleRelativeDensity_def, relativeDensity_def, tupleSupportedCliques_const hr]

/-- `H` is **`(δ, d, r)`-polyadic-regular** with respect to `G` on `S`. -/
def IsPolyadicRegular (S : Finset V) (j : ℕ) (δ d : ℝ) (r : ℕ)
    (H G : Finset (Finset V)) : Prop :=
  ∀ Q : Fin r → Finset (Finset V), (∀ s, Q s ⊆ G) → 0 < #(tupleSupportedCliques S j r Q) →
    δ * (#(supportedCliques S (j - 1) j G) : ℝ) ≤ (#(tupleSupportedCliques S j r Q) : ℝ) →
    |tupleRelativeDensity S j r H Q - d| ≤ δ

/-- Equivalence characterization of `IsPolyadicRegular S j δ d r H G`. -/
@[grind =] lemma isPolyadicRegular_iff {S : Finset V} {j : ℕ} {δ d : ℝ} {r : ℕ}
    {H G : Finset (Finset V)} :
    IsPolyadicRegular S j δ d r H G ↔
      ∀ Q : Fin r → Finset (Finset V), (∀ s, Q s ⊆ G) → 0 < #(tupleSupportedCliques S j r Q) →
        δ * (#(supportedCliques S (j - 1) j G) : ℝ) ≤ (#(tupleSupportedCliques S j r Q) : ℝ) →
        |tupleRelativeDensity S j r H Q - d| ≤ δ := by rfl

/-- `H` is **`(δ, r)`-polyadic-self-regular** with respect to `G` on `S`. -/
def IsPolyadicSelfRegular (S : Finset V) (j : ℕ) (δ : ℝ) (r : ℕ)
    (H G : Finset (Finset V)) : Prop :=
  IsPolyadicRegular S j δ (relativeDensity S j H G) r H G

/-- Equivalence characterization of `IsPolyadicSelfRegular S j δ r H G`. -/
@[grind =] lemma isPolyadicSelfRegular_iff {S : Finset V} {j : ℕ} {δ : ℝ} {r : ℕ}
    {H G : Finset (Finset V)} :
    IsPolyadicSelfRegular S j δ r H G ↔
      IsPolyadicRegular S j δ (relativeDensity S j H G) r H G := by rfl

/-- **Polyadic slicing (density inheritance)**: if `H` is `(δ, d, r)`-regular on `G` (`#K_j(G) > 0`,
`δ > 0`, `1 ≤ r`) and `G' ⊆ G` retains an `α₀`-fraction of `K_j(G)` with `δ ≤ α₀`, then
`|d(H | G') - d| ≤ δ`. -/
theorem abs_relativeDensity_sub_le_of_isPolyadicRegular {S : Finset V} {j r : ℕ} {δ d α₀ : ℝ}
    {H G G' : Finset (Finset V)} (hK : 0 < #(supportedCliques S (j - 1) j G)) (hδ : 0 < δ)
    (hr : 1 ≤ r) (hreg : IsPolyadicRegular S j δ d r H G) (hG' : G' ⊆ G) (hδα : δ ≤ α₀)
    (hK' : α₀ * (#(supportedCliques S (j - 1) j G) : ℝ) ≤
      (#(supportedCliques S (j - 1) j G') : ℝ)) : |relativeDensity S j H G' - d| ≤ δ := by
  have hpos : (0 : ℝ) < (#(supportedCliques S (j - 1) j G') : ℝ) :=
    lt_of_lt_of_le (mul_pos (hδ.trans_le hδα) (Nat.cast_pos.mpr hK)) hK'
  rw [← tupleRelativeDensity_const hr H G']
  exact hreg (fun _ ↦ G') (fun _ ↦ hG')
    (by rw [tupleSupportedCliques_const hr]; exact_mod_cast hpos)
    (by rw [tupleSupportedCliques_const hr]
        exact (mul_le_mul_of_nonneg_right hδα (Nat.cast_nonneg _)).trans hK')

private lemma slice_bound {S : Finset V} {j r : ℕ} {δ d α₀ : ℝ} {H G G' : Finset (Finset V)}
    {Q : Fin r → Finset (Finset V)} (hδ : 0 < δ) (hreg : IsPolyadicRegular S j δ d r H G)
    (hG' : G' ⊆ G) (hδα : δ ≤ α₀)
    (hK' : α₀ * (#(supportedCliques S (j - 1) j G) : ℝ) ≤ (#(supportedCliques S (j - 1) j G') : ℝ))
    (hQ : ∀ s, Q s ⊆ G') (hKQ_pos : 0 < #(tupleSupportedCliques S j r Q))
    (hKQ : (δ / α₀) * (#(supportedCliques S (j - 1) j G') : ℝ) ≤
      (#(tupleSupportedCliques S j r Q) : ℝ)) : |tupleRelativeDensity S j r H Q - d| ≤ δ :=
  hreg Q (fun s ↦ (hQ s).trans hG') hKQ_pos <| calc
    δ * (#(supportedCliques S (j - 1) j G) : ℝ)
      = (δ / α₀) * (α₀ * (#(supportedCliques S (j - 1) j G) : ℝ)) := by
          rw [← mul_assoc, div_mul_cancel₀ _ (hδ.trans_le hδα).ne']
    _ ≤ (δ / α₀) * (#(supportedCliques S (j - 1) j G') : ℝ) :=
          mul_le_mul_of_nonneg_left hK' (div_nonneg hδ.le (hδ.trans_le hδα).le)
    _ ≤ (#(tupleSupportedCliques S j r Q) : ℝ) := hKQ

/-- **Polyadic slicing (regularity inheritance)**: `H` is `(δ / α₀, d, r)`-regular on `G'`. -/
theorem IsPolyadicRegular.slice {S : Finset V} {j r : ℕ} {δ d α₀ : ℝ} {H G G' : Finset (Finset V)}
    (hδ : 0 < δ) (hreg : IsPolyadicRegular S j δ d r H G) (hG' : G' ⊆ G) (hδα : δ ≤ α₀)
    (hα1 : α₀ ≤ 1) (hK' : α₀ * (#(supportedCliques S (j - 1) j G) : ℝ) ≤
      (#(supportedCliques S (j - 1) j G') : ℝ)) :
    IsPolyadicRegular S j (δ / α₀) d r H G' := fun _ hQ hKQ_pos hKQ ↦
  (slice_bound hδ hreg hG' hδα hK' hQ hKQ_pos hKQ).trans
    ((le_div_iff₀ (hδ.trans_le hδα)).mpr (by nlinarith))

/-- **Polyadic slicing (self-regularity inheritance)**: `H` is `(2 * δ / α₀, r)`-self-regular
on `G'`. -/
theorem IsPolyadicRegular.slice_selfRegular {S : Finset V} {j r : ℕ} {δ d α₀ : ℝ}
    {H G G' : Finset (Finset V)} (hK : 0 < #(supportedCliques S (j - 1) j G)) (hδ : 0 < δ)
    (hr : 1 ≤ r) (hreg : IsPolyadicRegular S j δ d r H G) (hG' : G' ⊆ G) (hδα : δ ≤ α₀)
    (hα1 : α₀ ≤ 1) (hK' : α₀ * (#(supportedCliques S (j - 1) j G) : ℝ) ≤
      (#(supportedCliques S (j - 1) j G') : ℝ)) :
    IsPolyadicSelfRegular S j (2 * δ / α₀) r H G' := by
  have hα : 0 < α₀ := hδ.trans_le hδα
  have hdG' := abs_relativeDensity_sub_le_of_isPolyadicRegular hK hδ hr hreg hG' hδα hK'
  intro Q hQ hKQ_pos hKQ
  have hdQ := slice_bound hδ hreg hG' hδα hK' hQ hKQ_pos <|
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hα.le)
      (Nat.cast_nonneg _)).trans hKQ
  have h2δ : 2 * δ ≤ 2 * δ / α₀ := (le_div_iff₀ hα).mpr (by nlinarith)
  linarith [abs_sub_le (tupleRelativeDensity S j r H Q) d (relativeDensity S j H G'),
    abs_sub_comm d (relativeDensity S j H G')]

/-- Positive witness for `IsPolyadicRegular` on `Fin 4` (`#K_3 = 4 > 0`). -/
theorem isPolyadicRegular_complete_fin4 :
    IsPolyadicRegular (univ : Finset (Fin 4)) 3 (1 / 2) 1 1
      ((univ : Finset (Fin 4)).powersetCard 3) ((univ : Finset (Fin 4)).powersetCard 2) :=
  fun _ _ hQpos _ ↦ by
    rw [tupleRelativeDensity_def, inter_eq_right.mpr (tupleSupportedCliques_subset_powersetCard ..),
      div_self (Nat.cast_pos.mpr hQpos).ne', sub_self, abs_zero]; norm_num

/-- Negative witness for `IsPolyadicRegular` on `Fin 4`. -/
theorem not_isPolyadicRegular_empty_fin4 :
    ¬ IsPolyadicRegular (univ : Finset (Fin 4)) 3 (1 / 4) 1 1
      ∅ ((univ : Finset (Fin 4)).powersetCard 2) := fun h ↦ by
  have hK : #((univ : Finset (Fin 4)).powersetCard 3) = 4 := by decide
  have hb := h (fun _ ↦ (univ : Finset (Fin 4)).powersetCard 2) (fun _ ↦ Subset.rfl)
    (by rw [tupleSupportedCliques_const le_rfl, supportedCliques_powersetCard, hK]; omega)
    (by rw [tupleSupportedCliques_const le_rfl, supportedCliques_powersetCard, hK]; norm_num)
  rw [tupleRelativeDensity_const le_rfl, relativeDensity_def] at hb; norm_num at hb

/-- Positive witness for `IsPolyadicSelfRegular` on `Fin 4`. -/
theorem isPolyadicSelfRegular_complete_fin4 :
    IsPolyadicSelfRegular (univ : Finset (Fin 4)) 3 (1 / 2) 1
      ((univ : Finset (Fin 4)).powersetCard 3) ((univ : Finset (Fin 4)).powersetCard 2) := by
  have hd : relativeDensity (univ : Finset (Fin 4)) 3
      ((univ : Finset (Fin 4)).powersetCard 3) ((univ : Finset (Fin 4)).powersetCard 2) = 1 := by
    rw [relativeDensity_def, supportedCliques_powersetCard, inter_self,
      show #((univ : Finset (Fin 4)).powersetCard 3) = 4 by decide]; norm_num
  simpa only [isPolyadicSelfRegular_iff, hd] using isPolyadicRegular_complete_fin4

/-- **Regularity sharpness (`δ = 0`) and negative witness for `IsPolyadicSelfRegular` on `Fin 4`**:
for every `1 ≤ r`, a single `2`-edge on `Fin 4` fails `(0, r)`-self-regularity on `{{0}, {1}}`
(local density `1` vs global density `1 / 6`). -/
theorem not_isPolyadicSelfRegular_zero_delta {r : ℕ} (hr : 1 ≤ r) :
    ¬ IsPolyadicSelfRegular (univ : Finset (Fin 4)) 2 0 r
      ({{0, 1}} : Finset (Finset (Fin 4))) ((univ : Finset (Fin 4)).powersetCard 1) := fun h ↦ by
  let G₀ : Finset (Finset (Fin 4)) := {{0}, {1}}
  have hb := h (fun _ ↦ G₀) (fun _ f hf ↦ by
      simp only [G₀, mem_insert, mem_singleton] at hf; rcases hf with rfl | rfl <;> decide)
    (by rw [tupleSupportedCliques_const hr]; decide) (by simp)
  rw [tupleRelativeDensity_const hr, relativeDensity_def, relativeDensity_def,
    show #(({{0, 1}} : Finset (Finset (Fin 4))) ∩ supportedCliques univ 1 2 G₀) = 1 by decide,
    show #(supportedCliques (univ : Finset (Fin 4)) 1 2 G₀) = 1 by decide,
    show #(({{0, 1}} : Finset (Finset (Fin 4))) ∩ supportedCliques univ 1 2
      (univ.powersetCard 1)) = 1 by decide,
    show #(supportedCliques (univ : Finset (Fin 4)) 1 2 (univ.powersetCard 1)) = 6 by decide] at hb
  norm_num at hb

end PolyadicRegularity

/-! ### Rödl–Skokan–Gowers strong `k`-uniform polyadic regularity -/

namespace UniformHypergraph

/-- **Rödl–Skokan–Gowers Strong `k`-Uniform Polyadic Regularity Lemma**: for every `2 ≤ k`,
`δk > 0`, `1 ≤ t₀`, arbitrary lower-level regularity functions `δF j : (ℕ → ℕ) → (0, 1]`
(`2 ≤ j ≤ k - 1`), and arbitrary polyad-tuple count function `r : (ℕ → ℕ) → ℕ≥1`, there exist
universal bounds `T₀ ≥ t₀` and `N₀ ≥ k` such that every `k`-uniform hypergraph `H` on a finite
vertex type `V` with `|V| ≥ N₀` admits an equitable regular `(k - 1)`-family of polyadic
partitions with parameters bounded by `T₀`. -/
theorem rodl_skokan_gowers_regularity.{u} {k : ℕ} (hk : 2 ≤ k)
    {δk : ℝ} (hδk : 0 < δk) {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    (δF : ℕ → (ℕ → ℕ) → ℝ)
    (hδF : ∀ j ∈ Icc 2 (k - 1), ∀ a : ℕ → ℕ, (∀ i ∈ Icc 1 (k - 1), 1 ≤ a i) →
      0 < δF j a ∧ δF j a ≤ 1)
    (r : (ℕ → ℕ) → ℕ)
    (hr : ∀ a : ℕ → ℕ, (∀ i ∈ Icc 1 (k - 1), 1 ≤ a i) → 1 ≤ r a) :
    ∃ T₀ N₀ : ℕ, t₀ ≤ T₀ ∧ k ≤ N₀ ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (H : UniformHypergraph k V),
        N₀ ≤ Fintype.card V →
        H.AdmitsRegularPolyadicPartition t₀ T₀ δk δF r :=
  rodl_skokan_gowers_regularity_proof.{u} hk hδk ht₀ δF hδF r hr

/-- Constant-parameter specialization of the Rödl–Skokan–Gowers strong `k`-uniform polyadic
regularity lemma with uniform lower-level error `δ ∈ (0, 1]` and fixed tuple size `r₀ ≥ 1`. -/
theorem rodl_skokan_gowers_regularity_const.{u} {k : ℕ} (hk : 2 ≤ k)
    {δk δ : ℝ} (hδk : 0 < δk) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {t₀ r₀ : ℕ} (ht₀ : 1 ≤ t₀) (hr₀ : 1 ≤ r₀) :
    ∃ T₀ N₀ : ℕ, t₀ ≤ T₀ ∧ k ≤ N₀ ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (H : UniformHypergraph k V),
        N₀ ≤ Fintype.card V →
        H.AdmitsRegularPolyadicPartition t₀ T₀ δk (fun _ _ ↦ δ) (fun _ ↦ r₀) :=
  rodl_skokan_gowers_regularity.{u} hk hδk ht₀ (fun _ _ ↦ δ) (fun _ _ _ _ ↦ ⟨hδ0, hδ1⟩)
    (fun _ ↦ r₀) (fun _ _ ↦ hr₀)

end UniformHypergraph

/-! ### Partite hypergraph complexes and dense hypergraph counting (`megatheorem`) -/

namespace HypergraphComplex

section PartiteComplex

variable {k m : ℕ} {V : Type*} [DecidableEq V]

/-- The complete `m`-partite `k`-complex on vertex parts `P : Fin m → Finset V`. -/
def completePartite (k : ℕ) (P : Fin m → Finset V) : HypergraphComplex k V where
  faces j _ := ((univ.biUnion P).powersetCard j).filter fun f ↦ ∀ i : Fin m, #(f ∩ P i) ≤ 1
  face_card _ _ _ hf := (mem_powersetCard.mp (mem_filter.mp hf).1).2
  down_closed _ _ _ hf t hts _ :=
    mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨hts.trans (mem_powersetCard.mp (mem_filter.mp hf).1).1, rfl⟩,
      fun i ↦ (card_le_card (inter_subset_inter_right hts)).trans ((mem_filter.mp hf).2 i)⟩
  empty_mem := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨empty_subset _, card_empty⟩, fun _ ↦ by simp⟩

/-- Face membership characterization for `completePartite k P`. -/
@[simp, grind =] lemma mem_faces_completePartite (k : ℕ) (P : Fin m → Finset V)
    (j : ℕ) (hj : j ≤ k) {f : Finset V} :
    f ∈ (completePartite k P).faces j hj ↔
      f ∈ (univ.biUnion P).powersetCard j ∧ ∀ i : Fin m, #(f ∩ P i) ≤ 1 := by
  simp [completePartite]

/-- Whenever `P` is pairwise disjoint, `completePartite k P` is an `m`-partite complex. -/
theorem isPartiteComplex_completePartite (k : ℕ) {P : Fin m → Finset V}
    (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i')) :
    (completePartite k P).IsPartiteComplex P := by
  refine isPartiteComplex_iff.mpr ⟨hdisj, fun j hj f hf ↦ ?_, fun h1 ↦ ?_⟩
  · rcases (mem_faces_completePartite k P j hj).mp hf with ⟨hfp, hcross⟩
    exact ⟨(mem_powersetCard.mp hfp).1, hcross⟩
  · ext f; simp only [mem_faces_completePartite, and_iff_left_iff_imp]
    exact fun hf i ↦ (card_le_card inter_subset_left).trans (mem_powersetCard.mp hf).2.le

/-- Positive witness for `IsPartiteComplex` on `Fin 4` split into `{0, 1}` and `{2, 3}`. -/
theorem isPartiteComplex_completePartite_fin4 :
    let P : Fin 2 → Finset (Fin 4) := fun i ↦ if i = 0 then {0, 1} else {2, 3}
    (completePartite 2 P).IsPartiteComplex P :=
  isPartiteComplex_completePartite 2 fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all

/-- Negative witness for `IsPartiteComplex` on `Fin 4`. -/
theorem not_isPartiteComplex_fin4 :
    let P : Fin 2 → Finset (Fin 4) := fun i ↦ if i = 0 then {0, 1} else {2, 3}
    ¬ (⟨fun j _ ↦ if j = 0 then {∅} else ∅, fun j _ s hs ↦ by split_ifs at hs <;> simp_all,
      fun j _ s hs t hts _ ↦ by
        split_ifs at hs with hj
        · subst hj; simp [subset_empty.mp (mem_singleton.mp hs ▸ hts)]
        · exact (notMem_empty s hs).elim,
      by simp⟩ : HypergraphComplex 2 (Fin 4)).IsPartiteComplex P := fun h ↦ by
  have hmem : ({0} : Finset (Fin 4)) ∈ ((univ : Finset (Fin 2)).biUnion fun i ↦
      if i = 0 then ({0, 1} : Finset (Fin 4)) else {2, 3}).powersetCard 1 := by decide
  rw [← (isPartiteComplex_iff.mp h).2.2 (by omega)] at hmem; simp at hmem

/-- **Nagle–Rödl–Schacht / Gowers Dense `k`-Uniform Hypergraph Counting Lemma**: for every `2 ≤ k`,
every `m`-vertex `k`-uniform pattern `F`, and all `ε > 0`, `dk ∈ (0, 1]`, there exists `δk > 0`
(independent of the lower-level densities `d`) such that for every `d : ℕ → ℝ` with
`d j ∈ (0, 1]` (`2 ≤ j ≤ k - 1`), there exist `δ > 0`, `r ≥ 1`, and `n₀ ≥ 1` such that every
equi-sized `m`-partite complex `J : HypergraphComplex k V` on vertex parts `P : Fin m → Finset V`
of size `n ≥ n₀` whose `F`-covered lower tuples are `(δ, d j, 1)`-partite-polyadic-regular and
whose `F`-edges `e` are `(δk, dke e, r)`-partite-polyadic-regular with `dk ≤ dke e ≤ 1` contains
`(1 ± ε) * expectedPartiteCopies F n d dke` canonical partite copies of `F`. -/
theorem dense_hypergraph_counting.{u} {k m : ℕ} (hk : 2 ≤ k)
    (F : UniformHypergraph k (Fin m))
    {ε dk : ℝ} (hε : 0 < ε) (hdk : 0 < dk) (hdk1 : dk ≤ 1) :
    ∃ δk : ℝ, 0 < δk ∧
      ∀ d : ℕ → ℝ, (∀ j ∈ Icc 2 (k - 1), 0 < d j ∧ d j ≤ 1) →
        ∃ (δ : ℝ) (r n₀ : ℕ), 0 < δ ∧ 1 ≤ r ∧ 1 ≤ n₀ ∧
          ∀ (V : Type u) [DecidableEq V] (n : ℕ) (P : Fin m → Finset V)
            (J : HypergraphComplex k V) (dke : Finset (Fin m) → ℝ),
            n₀ ≤ n → (∀ i, #(P i) = n) → J.IsPartiteComplex P →
            (∀ j (hj : j ∈ Icc 2 (k - 1)) (S : Finset (Fin m)) (hSj : #S = j),
              (∃ e ∈ F.edges, S ⊆ e) →
              J.IsPartitePolyadicRegular P S
                (hSj.le.trans ((mem_Icc.mp hj).2.trans (Nat.sub_le k 1))) δ (d j) 1) →
            (∀ e (he : e ∈ F.edges), dk ≤ dke e ∧ dke e ≤ 1 ∧
              J.IsPartitePolyadicRegular P e (F.edge_card e he).le δk (dke e) r) →
            |(#(J.canonicalPartiteCopies P F) : ℝ) - expectedPartiteCopies F n d dke| ≤
              ε * expectedPartiteCopies F n d dke :=
  dense_hypergraph_counting_proof.{u} hk F hε hdk hdk1

/-- Embedding corollary of the dense hypergraph counting lemma: under the same polyadic regularity
hypotheses with positive densities, `J` contains at least one canonical partite copy of `F`. -/
theorem exists_canonicalPartiteCopy_of_dense_counting.{u} {k m : ℕ} (hk : 2 ≤ k)
    (F : UniformHypergraph k (Fin m)) {dk : ℝ} (hdk : 0 < dk) (hdk1 : dk ≤ 1) :
    ∃ δk : ℝ, 0 < δk ∧
      ∀ d : ℕ → ℝ, (∀ j ∈ Icc 2 (k - 1), 0 < d j ∧ d j ≤ 1) →
        ∃ (δ : ℝ) (r n₀ : ℕ), 0 < δ ∧ 1 ≤ r ∧ 1 ≤ n₀ ∧
          ∀ (V : Type u) [DecidableEq V] (n : ℕ) (P : Fin m → Finset V)
            (J : HypergraphComplex k V) (dke : Finset (Fin m) → ℝ),
            n₀ ≤ n → (∀ i, #(P i) = n) → J.IsPartiteComplex P →
            (∀ j (hj : j ∈ Icc 2 (k - 1)) (S : Finset (Fin m)) (hSj : #S = j),
              (∃ e ∈ F.edges, S ⊆ e) →
              J.IsPartitePolyadicRegular P S
                (hSj.le.trans ((mem_Icc.mp hj).2.trans (Nat.sub_le k 1))) δ (d j) 1) →
            (∀ e (he : e ∈ F.edges), dk ≤ dke e ∧ dke e ≤ 1 ∧
              J.IsPartitePolyadicRegular P e (F.edge_card e he).le δk (dke e) r) →
            (J.canonicalPartiteCopies P F).Nonempty := by
  obtain ⟨δk, hδk, hcount⟩ := dense_hypergraph_counting.{u} hk F (by norm_num : (0 : ℝ) < 1 / 2)
    hdk hdk1
  refine ⟨δk, hδk, fun d hd ↦ ?_⟩
  obtain ⟨δ, r, n₀, hδ, hr, hn₀, hmain⟩ := hcount d hd
  refine ⟨δ, r, n₀, hδ, hr, hn₀, fun V _ n P J dke hn hP hpart hlow htop ↦ ?_⟩
  have hbound := hmain V n P J dke hn hP hpart hlow htop
  have hexp_pos : 0 < expectedPartiteCopies F n d dke := by
    rw [expectedPartiteCopies_def]
    exact mul_pos (mul_pos (pow_pos (Nat.cast_pos.mpr (hn₀.trans hn)) _)
      (prod_pos fun j hj ↦ pow_pos (hd j hj).1 _)) (prod_pos fun e he ↦ hdk.trans_le (htop e he).1)
  exact card_pos.mp (Nat.cast_pos.mp (show (0 : ℝ) < _ by linarith [(abs_le.mp hbound).1]))

end PartiteComplex

end HypergraphComplex

/-! ### Base cases and sharpness counterexamples (under standard Lean axioms) -/

section BaseCasesAndSharpness

private lemma pair_injOn_product {V : Type*} [DecidableEq V] {A B : Finset V}
    (hdisj : Disjoint A B) :
    Set.InjOn (fun p : V × V ↦ ({p.1, p.2} : Finset V))
      ((A ×ˢ B : Finset (V × V)) : Set (V × V)) := fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hEq ↦ by
  have hEq' : ({a₁, b₁} : Finset V) = {a₂, b₂} := hEq
  rcases mem_product.mp h₁ with ⟨ha₁, hb₁⟩; rcases mem_product.mp h₂ with ⟨ha₂, hb₂⟩
  exact Prod.ext
    ((mem_insert.mp (hEq' ▸ mem_insert_self a₁ {b₁} : a₁ ∈ ({a₂, b₂} : Finset V))).resolve_right
      fun h ↦ Finset.disjoint_right.mp hdisj hb₂ (mem_singleton.mp h ▸ ha₁))
    (mem_singleton.mp <| (mem_insert.mp (hEq' ▸ mem_insert_of_mem (mem_singleton_self b₁) :
      b₁ ∈ ({a₂, b₂} : Finset V))).resolve_left
      fun h ↦ Finset.disjoint_left.mp hdisj ha₂ (h ▸ hb₁))

namespace UniformHypergraph

/-- **Under standard Lean axioms, regularity base case (empty hypergraph, all `k ≥ 2`)**: the
empty `k`-uniform
hypergraph on any finite vertex type `V` with `t₀ ≤ |V|` admits a regular polyadic partition. -/
theorem admitsRegularPolyadicPartition_empty {k t₀ T₀ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hk : 2 ≤ k) (ht₀ : 1 ≤ t₀) (hT₀ : t₀ ≤ T₀) (hV : t₀ ≤ Fintype.card V)
    {δk : ℝ} (hδk : 0 ≤ δk) (δF : ℕ → (ℕ → ℕ) → ℝ)
    (hδF : ∀ j ∈ Icc 2 (k - 1), ∀ a : ℕ → ℕ, (∀ i ∈ Icc 1 (k - 1), 1 ≤ a i) → 0 ≤ δF j a)
    (r : (ℕ → ℕ) → ℕ) : (empty k V).AdmitsRegularPolyadicPartition t₀ T₀ δk δF r := by
  obtain ⟨P₁, hEq, hcard⟩ :=
    Finpartition.exists_equipartition_card_eq (univ : Finset V) (by omega : t₀ ≠ 0) (by simpa)
  let a : ℕ → ℕ := fun j ↦ if j = 1 then t₀ else 1
  let cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V) :=
    fun j Phat c ↦ if c = 0 then polyadSupportedCliques P₁ j Phat else ∅
  have ha1 : ∀ j ∈ Icc 1 (k - 1), 1 ≤ a j := fun j _ ↦ by dsimp only [a]; split_ifs <;> omega
  refine ⟨a, P₁, cell, ?_, by simp [a], fun j _ ↦ by dsimp only [a]; split_ifs <;> omega, ?_, ?_⟩
  · refine ⟨hk, ha1, hEq, by simp [a, hcard], fun j hj Phat _ ↦ ?_⟩
    rw [show a j = 1 by simp [a, show j ≠ 1 by have := (mem_Icc.mp hj).1; omega],
      range_one, singleton_biUnion]
    exact ⟨by simp [cell], fun c hc c' hc' hne ↦ by omega⟩
  · intro j hj Phat _ c hc
    have haj : a j = 1 := by simp [a, show j ≠ 1 by have := (mem_Icc.mp hj).1; omega]
    obtain rfl : c = 0 := by omega
    intro Q hQ hQpos _
    rw [haj, Nat.cast_one, div_one,
      show cell j Phat 0 = polyadSupportedCliques P₁ j Phat by simp [cell],
      inter_eq_right.mpr (biUnion_subset.mpr fun s _ ↦ polyadSupportedCliques_mono (hQ s)),
      div_self (Nat.cast_pos.mpr hQpos).ne', sub_self, abs_zero]
    exact hδF j hj a ha1
  · rw [eq_empty_iff_forall_notMem.mpr fun _ hM ↦
      (mem_irregularPolyadCliques.mp hM).choose_spec.2.1 fun _ _ _ _ ↦ by simp [hδk],
      card_empty, Nat.cast_zero]; positivity

section RegularityTwoHelpers

private def graphOfTwoUniform {V : Type*} [DecidableEq V] (H : UniformHypergraph 2 V) :
    SimpleGraph V where
  Adj u v := {u, v} ∈ H.edges
  symm := ⟨fun _ _ h ↦ by rwa [pair_comm]⟩
  loopless := ⟨fun u h ↦ by have hc := H.edge_card {u, u} h; simp at hc⟩

private instance instDecidableRelGraphOfTwoUniform {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 2 V) : DecidableRel (graphOfTwoUniform H).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ({u, v} ∈ H.edges))

private lemma polyadSupportedCliques_two_eq_image {V : Type*} [Fintype V] [DecidableEq V]
    (P₁ : Finpartition (univ : Finset V)) {A B : Finset V} (hA : A ∈ P₁.parts) (hB : B ∈ P₁.parts)
    (hAB : A ≠ B) {S : Finset (Finset V)} (hS : S ⊆ (A ∪ B).powersetCard 1) :
    polyadSupportedCliques P₁ 2 S =
      ((A.filter fun a ↦ {a} ∈ S) ×ˢ (B.filter fun b ↦ {b} ∈ S)).image fun p ↦ {p.1, p.2} := by
  have hdisj : Disjoint A B := P₁.disjoint hA hB hAB
  ext e; simp only [mem_polyadSupportedCliques, mem_supportedCliques, mem_crossEdges,
    mem_powersetCard, subset_univ, true_and, mem_image, mem_product, mem_filter, Prod.exists]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨he2, heS⟩, _, hcross⟩
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he2
    have hxS : {x} ∈ S := heS (mem_powersetCard.mpr ⟨by simp, card_singleton x⟩)
    have hyS : {y} ∈ S := heS (mem_powersetCard.mpr ⟨by simp, card_singleton y⟩)
    have hns : ∀ C ∈ P₁.parts, x ∈ C → y ∈ C → False := fun C hC hxC hyC ↦ by
      have := hcross C hC
      rw [inter_eq_left.mpr (insert_subset hxC (singleton_subset_iff.mpr hyC)),
        card_pair hxy] at this; omega
    rcases mem_union.mp ((mem_powersetCard.mp (hS hxS)).1 (mem_singleton_self x)) with hxA | hxB <;>
      rcases mem_union.mp ((mem_powersetCard.mp (hS hyS)).1 (mem_singleton_self y)) with hyA | hyB
    · exact (hns A hA hxA hyA).elim
    · exact ⟨x, y, ⟨⟨hxA, hxS⟩, ⟨hyB, hyS⟩⟩, rfl⟩
    · exact ⟨y, x, ⟨⟨hyA, hyS⟩, ⟨hxB, hxS⟩⟩, pair_comm y x⟩
    · exact (hns B hB hxB hyB).elim
  · rintro ⟨a, b, ⟨⟨haA, haS⟩, ⟨hbB, hbS⟩⟩, rfl⟩
    have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj haA (h ▸ hbB)
    refine ⟨⟨card_pair hab, fun f hf ↦ ?_⟩, card_pair hab, fun C hC ↦ ?_⟩
    · obtain ⟨z, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hf).2
      rcases mem_insert.mp ((mem_powersetCard.mp hf).1 (mem_singleton_self z)) with rfl | hz
      · exact haS
      · rwa [mem_singleton.mp hz]
    · by_cases haC : a ∈ C
      · simp [insert_inter_of_mem haC, singleton_inter_of_notMem
          (P₁.eq_of_mem_parts hC hA haC haA ▸ Finset.disjoint_right.mp hdisj hbB)]
      · rw [insert_inter_of_notMem haC]
        exact (card_le_card inter_subset_left).trans (card_singleton b).le

private lemma polyadDensity_two_eq {V : Type*} [Fintype V] [DecidableEq V]
    (P₁ : Finpartition (univ : Finset V)) (H : UniformHypergraph 2 V)
    {A B : Finset V} (hA : A ∈ P₁.parts) (hB : B ∈ P₁.parts) (hAB : A ≠ B)
    {S : Finset (Finset V)} (hS : S ⊆ (A ∪ B).powersetCard 1) :
    #(polyadSupportedCliques P₁ 2 S) =
      #(A.filter fun a ↦ {a} ∈ S) * #(B.filter fun b ↦ {b} ∈ S) ∧
    (#(H.edges ∩ polyadSupportedCliques P₁ 2 S) : ℝ) / (#(polyadSupportedCliques P₁ 2 S) : ℝ) =
      ((graphOfTwoUniform H).edgeDensity (A.filter fun a ↦ {a} ∈ S)
        (B.filter fun b ↦ {b} ∈ S) : ℝ) := by
  let A' := A.filter fun a ↦ {a} ∈ S; let B' := B.filter fun b ↦ {b} ∈ S
  have hK := polyadSupportedCliques_two_eq_image P₁ hA hB hAB hS
  have hinj := (pair_injOn_product (P₁.disjoint hA hB hAB)).mono (mod_cast product_subset_product
    (filter_subset (fun a ↦ {a} ∈ S) A) (filter_subset (fun b ↦ {b} ∈ S) B))
  have hcardK : #(polyadSupportedCliques P₁ 2 S) = #A' * #B' := by
    rw [hK, card_image_of_injOn hinj, card_product]
  have hE : H.edges ∩ polyadSupportedCliques P₁ 2 S =
      ((graphOfTwoUniform H).interedges A' B').image fun p ↦ {p.1, p.2} := by
    rw [hK]; ext e
    simp only [mem_inter, mem_image, SimpleGraph.mem_interedges_iff, mem_product, Prod.exists]
    exact ⟨fun ⟨heH, a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, b, ⟨ha, hb, by change {a, b} ∈ H.edges; rwa [h]⟩, h⟩,
      fun ⟨a, b, ⟨ha, hb, hadj⟩, h⟩ ↦ ⟨h ▸ hadj, a, b, ⟨ha, hb⟩, h⟩⟩
  refine ⟨hcardK, ?_⟩
  rw [hE, card_image_of_injOn (hinj.mono (mod_cast filter_subset _ _)), hcardK,
    SimpleGraph.edgeDensity_def]
  change _ = ((#((graphOfTwoUniform H).interedges A' B') / ((#A' : ℚ) * (#B' : ℚ)) : ℚ) : ℝ)
  push_cast; rfl

private lemma isPolyadSelfRegular_two_of_isUniform {V : Type*} [Fintype V] [DecidableEq V]
    (P₁ : Finpartition (univ : Finset V)) (H : UniformHypergraph 2 V)
    {A B : Finset V} (hA : A ∈ P₁.parts) (hB : B ∈ P₁.parts) (hAB : A ≠ B)
    {ε δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂) (hε_le : ε ≤ δ₂) (hunif : (graphOfTwoUniform H).IsUniform ε A B) :
    IsPolyadSelfRegular P₁ 2 δ₂ 1 H.edges ((A ∪ B).powersetCard 1) := by
  obtain ⟨hcardK, hdens⟩ := polyadDensity_two_eq P₁ H hA hB hAB Subset.rfl
  rw [filter_true_of_mem fun a ha ↦ mem_powersetCard.mpr
        ⟨singleton_subset_iff.mpr (mem_union_left B ha), card_singleton a⟩,
      filter_true_of_mem fun b hb ↦ mem_powersetCard.mpr
        ⟨singleton_subset_iff.mpr (mem_union_right A hb), card_singleton b⟩] at hcardK hdens
  intro Q hQ hQpos hQge
  have hQ1 : (univ.biUnion fun s : Fin 1 ↦ polyadSupportedCliques P₁ 2 (Q s)) =
      polyadSupportedCliques P₁ 2 (Q 0) := by ext M; simp
  obtain ⟨hcardQ, hdensQ⟩ := polyadDensity_two_eq P₁ H hA hB hAB (hQ 0)
  rw [hQ1, hdensQ, hdens]; rw [hQ1, hcardQ] at hQpos hQge; rw [hcardK] at hQge
  set A' := A.filter fun a ↦ {a} ∈ Q 0; set B' := B.filter fun b ↦ {b} ∈ Q 0
  have hA'pos : (0 : ℝ) < (#A' : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right hQpos)
  have hB'pos : (0 : ℝ) < (#B' : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left hQpos)
  have hQgeR : δ₂ * (#A : ℝ) * (#B : ℝ) ≤ (#A' : ℝ) * (#B' : ℝ) := by push_cast at hQge; linarith
  have hstep : ∀ {x y x' y' : ℝ}, 0 ≤ x → 0 < y' → y' ≤ y → δ₂ * x * y ≤ x' * y' →
      x * ε ≤ x' := fun hx hy' hy hxy ↦ le_of_mul_le_mul_right
    (((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε_le hx) hy'.le).trans
      (mul_le_mul_of_nonneg_left hy (by positivity))).trans (by linarith)) hy'
  refine (hunif (filter_subset _ A) (filter_subset _ B)
    (hstep (Nat.cast_nonneg _) hB'pos (Nat.cast_le.mpr (card_le_card (filter_subset _ B))) hQgeR)
    (hstep (Nat.cast_nonneg _) hA'pos (Nat.cast_le.mpr (card_le_card (filter_subset _ A)))
      (by linarith))).le.trans hε_le

end RegularityTwoHelpers

/-- **Under standard Lean axioms, regularity base case (`k = 2`)**: the `2`-uniform case of
Rödl–Skokan–Gowers
polyadic regularity (`r = 1`), proved unconditionally under standard Lean axioms from
`szemeredi_regularity`. -/
theorem rodl_skokan_gowers_regularity_two.{u} {δ₂ : ℝ} (hδ₂ : 0 < δ₂)
    {t₀ : ℕ} (ht₀ : 1 ≤ t₀) (δF : ℕ → (ℕ → ℕ) → ℝ) :
    ∃ T₀ N₀ : ℕ, t₀ ≤ T₀ ∧ 2 ≤ N₀ ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (H : UniformHypergraph 2 V),
        N₀ ≤ Fintype.card V → H.AdmitsRegularPolyadicPartition t₀ T₀ δ₂ δF (fun _ ↦ 1) := by
  let ε : ℝ := δ₂ / 10; have hε_pos : 0 < ε := by positivity
  let T₀ : ℕ := SzemerediRegularity.bound ε t₀
  have ht₀_T₀ : t₀ ≤ T₀ := SzemerediRegularity.le_bound ε t₀
  refine ⟨T₀, max (2 * T₀) 2, ht₀_T₀, le_max_right _ _, fun V _ _ H hV ↦ ?_⟩
  obtain ⟨P₁, hEq, hlo, hhi, hUnif⟩ := szemeredi_regularity (graphOfTwoUniform H) hε_pos
    (ht₀_T₀.trans ((Nat.le_mul_of_pos_left T₀ (by omega)).trans ((le_max_left _ _).trans hV)))
  let a : ℕ → ℕ := fun j ↦ if j = 1 then #P₁.parts else 1
  refine ⟨a, P₁, fun _ _ _ ↦ ∅,
    ⟨le_rfl, fun j hj ↦ by have : j = 1 := by have := mem_Icc.mp hj; omega
                           subst this; simp only [a, ↓reduceIte]; omega,
      hEq, by simp [a], fun j hj ↦ by have := mem_Icc.mp hj; omega⟩,
    by simpa [a] using hlo,
    fun j hj ↦ by have : j = 1 := by have := mem_Icc.mp hj; omega
                  subst this; simpa [a] using hhi,
    fun j hj ↦ by have := mem_Icc.mp hj; omega, ?_⟩
  let t : ℕ := #P₁.parts; let n : ℕ := Fintype.card V
  have ht_posR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hlo)
  let NU := P₁.nonUniforms (graphOfTwoUniform H) ε
  have hirr_sub : irregularPolyadCliques P₁ (fun _ _ _ ↦ ∅) a 2 δ₂ 1 H.edges ⊆
      NU.biUnion fun p ↦ (p.1 ×ˢ p.2).image fun q ↦ ({q.1, q.2} : Finset V) := fun M hM ↦ by
    rcases mem_irregularPolyadCliques.mp hM with ⟨Phat, hPhat, hnotreg, hMK⟩
    rw [show 2 - 1 = 1 from rfl, polyads_one] at hPhat
    rcases mem_image.mp hPhat with ⟨I, hI, rfl⟩
    obtain ⟨A, B, hAB, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hI).2
    have hA : A ∈ P₁.parts := (mem_powersetCard.mp hI).1 (mem_insert_self A {B})
    have hB : B ∈ P₁.parts := (mem_powersetCard.mp hI).1 (mem_insert_of_mem (mem_singleton_self B))
    rw [show ({A, B} : Finset (Finset V)).biUnion id = A ∪ B by simp] at hnotreg hMK
    rw [polyadSupportedCliques_two_eq_image P₁ hA hB hAB Subset.rfl] at hMK
    exact mem_biUnion.mpr ⟨(A, B), (P₁.mk_mem_nonUniforms _).mpr ⟨hA, hB, hAB, fun hu ↦ hnotreg
        (isPolyadSelfRegular_two_of_isUniform P₁ H hA hB hAB hδ₂.le (by dsimp [ε]; linarith) hu)⟩,
      image_subset_image (product_subset_product (filter_subset _ A) (filter_subset _ B)) hMK⟩
  have hpart_le : ∀ A ∈ P₁.parts, (#A : ℝ) ≤ ((n : ℝ) + (t : ℝ)) / (t : ℝ) := fun A hA ↦
    (le_div_iff₀' ht_posR).mpr <| by
      have h1 : #A ≤ n / t + 1 := by
        simpa [n, t, card_univ] using hEq.card_part_le_average_add_one hA
      exact_mod_cast (Nat.mul_le_mul_left t h1).trans
        (by rw [mul_add, mul_one]; exact Nat.add_le_add_right (Nat.mul_div_le n t) t)
  have h4 : (#NU : ℝ) ≤ (t : ℝ) ^ 2 * ε := hUnif.trans <| mul_le_mul_of_nonneg_right
    (by rw [sq]; exact_mod_cast Nat.mul_le_mul_left t (Nat.sub_le t 1)) hε_pos.le
  have hchoose : (2 : ℝ) * ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have h2 : (2 : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    rw [Nat.choose_two_right, h2, Nat.cast_mul,
      Nat.cast_sub (by have := (le_max_right (2 * T₀) 2).trans hV; omega), Nat.cast_one]
  have hnt : ((n : ℝ) + (t : ℝ)) ^ 2 ≤ 5 * ((n : ℝ) * ((n : ℝ) - 1)) := by
    have : (2 : ℝ) * (t : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left 2 hhi).trans ((le_max_left _ _).trans hV)
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right (2 * T₀) 2).trans hV
    nlinarith
  have hsum_le : (#(irregularPolyadCliques P₁ (fun _ _ _ ↦ ∅) a 2 δ₂ 1 H.edges) : ℝ) ≤
      (#NU : ℝ) * (((n : ℝ) + (t : ℝ)) / (t : ℝ)) ^ 2 := by
    have h1 : (#(irregularPolyadCliques P₁ (fun _ _ _ ↦ ∅) a 2 δ₂ 1 H.edges) : ℝ) ≤
        ∑ p ∈ NU, (#p.1 : ℝ) * (#p.2 : ℝ) := by
      exact_mod_cast (card_le_card hirr_sub).trans
        (card_biUnion_le.trans (sum_le_sum fun p _ ↦ card_image_le.trans (card_product p.1 p.2).le))
    refine h1.trans <| (sum_le_sum fun p hp ↦ ?_).trans_eq (by rw [sum_const, nsmul_eq_mul])
    rcases (P₁.mk_mem_nonUniforms _).mp hp with ⟨h1p, h2p, _, _⟩
    rw [sq]; exact mul_le_mul (hpart_le _ h1p) (hpart_le _ h2p) (Nat.cast_nonneg _) (by positivity)
  calc (#(irregularPolyadCliques P₁ (fun _ _ _ ↦ ∅) a 2 δ₂ 1 H.edges) : ℝ)
      ≤ (#NU : ℝ) * (((n : ℝ) + (t : ℝ)) / (t : ℝ)) ^ 2 := hsum_le
    _ ≤ ((t : ℝ) ^ 2 * ε) * (((n : ℝ) + (t : ℝ)) / (t : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = ε * ((n : ℝ) + (t : ℝ)) ^ 2 := by field_simp [ht_posR.ne']
    _ ≤ ε * (5 * ((n : ℝ) * ((n : ℝ) - 1))) := mul_le_mul_of_nonneg_left hnt hε_pos.le
    _ = δ₂ * ((n.choose 2 : ℕ) : ℝ) := by rw [← hchoose]; dsimp only [ε]; ring

end UniformHypergraph

namespace HypergraphComplex

/-- **Under standard Lean axioms, counting base case (edgeless pattern)**: for `F =
UniformHypergraph.empty k (Fin m)`,
`#copies = n ^ m = expectedPartiteCopies`. -/
theorem card_canonicalPartiteCopies_empty {k m n : ℕ} {V : Type*} [DecidableEq V]
    (J : HypergraphComplex k V) (P : Fin m → Finset V) (hP : ∀ i, #(P i) = n)
    (d : ℕ → ℝ) (dke : Finset (Fin m) → ℝ) :
    (#(J.canonicalPartiteCopies P (UniformHypergraph.empty k (Fin m))) : ℝ) =
      expectedPartiteCopies (UniformHypergraph.empty k (Fin m)) n d dke := by
  rw [show J.canonicalPartiteCopies P (UniformHypergraph.empty k (Fin m)) = Fintype.piFinset P by
        ext v; simp,
    Fintype.card_piFinset, prod_congr rfl fun i _ ↦ hP i, prod_const, card_univ,
    Fintype.card_fin, expectedPartiteCopies_def]; simp

/-- **Under standard Lean axioms, counting base case (complete `m`-partite complex at density
`1`)**: when `P` is
pairwise disjoint with `#(P i) = n`, `#copies = expectedPartiteCopies F n 1 1 = n ^ m`. -/
theorem card_canonicalPartiteCopies_complete_partite {k m n : ℕ} {V : Type*} [DecidableEq V]
    (F : UniformHypergraph k (Fin m)) (P : Fin m → Finset V)
    (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i')) (hP : ∀ i, #(P i) = n) :
    (#((completePartite k P).canonicalPartiteCopies P F) : ℝ) =
      expectedPartiteCopies F n (fun _ ↦ 1) (fun _ ↦ 1) := by
  have hcopies : (completePartite k P).canonicalPartiteCopies P F = Fintype.piFinset P := by
    ext v; simp only [mem_canonicalPartiteCopies, Fintype.mem_piFinset, and_iff_left_iff_imp]
    intro hv e he
    have hvinj : Function.Injective v := fun i j hEq ↦ by
      by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) (hv i) (hEq ▸ hv j)
    refine (mem_faces_completePartite k P k le_rfl).mpr ⟨mem_powersetCard.mpr
      ⟨fun x hx ↦ let ⟨j, _, hj⟩ := mem_image.mp hx; hj ▸ mem_biUnion.mpr ⟨j, mem_univ j, hv j⟩,
       by rw [card_image_of_injective e hvinj, F.edge_card e he]⟩, fun i ↦
      (card_le_card (t := {v i}) fun x hx ↦ by
        rcases mem_image.mp (mem_inter.mp hx).1 with ⟨j, _, rfl⟩
        by_cases hji : j = i
        · subst hji; exact mem_singleton_self (v j)
        · exact absurd (mem_inter.mp hx).2 (Finset.disjoint_left.mp (hdisj hji) (hv j))).trans
        (by simp)⟩
  rw [hcopies, Fintype.card_piFinset, prod_congr rfl fun i _ ↦ hP i, prod_const, card_univ,
    Fintype.card_fin, expectedPartiteCopies_def]; simp

private def flipPair (i j : Fin 3) : Bool := decide (i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 0)

private lemma flipPair_symm (i j : Fin 3) : flipPair j i = flipPair i j := by
  fin_cases i <;> fin_cases j <;> rfl

private def halfEdges (q : ℕ) : Finset (Finset (Fin 3 × Bool × Fin q)) :=
  ((univ : Finset (Fin 3 × Bool × Fin q)).powersetCard 2).filter fun e ↦
    ∀ u ∈ e, ∀ v ∈ e, u ≠ v → u.1 ≠ v.1 ∧ v.2.1 = xor u.2.1 (flipPair u.1 v.1)

private def triangleFreeHalfComplex (q : ℕ) : HypergraphComplex 2 (Fin 3 × Bool × Fin q) where
  faces j _ := if j = 0 then {∅} else if j = 1 then univ.powersetCard 1 else halfEdges q
  face_card j hj _ hs := by
    split_ifs at hs with h0 h1
    · simp [h0, mem_singleton.mp hs]
    · rw [h1]; exact (mem_powersetCard.mp hs).2
    · rw [show j = 2 by omega]; exact (mem_powersetCard.mp (mem_filter.mp hs).1).2
  down_closed j hj s hs t hts _ := by
    have hsc : #s = j := by
      split_ifs at hs with h0 h1
      · simp [h0, mem_singleton.mp hs]
      · rw [h1]; exact (mem_powersetCard.mp hs).2
      · rw [show j = 2 by omega]; exact (mem_powersetCard.mp (mem_filter.mp hs).1).2
    rcases (show #t = 0 ∨ #t = 1 ∨ #t = 2 by have := card_le_card hts; omega) with h0 | h1 | h2
    · simp [card_eq_zero.mp h0]
    · simp [h1]
    · have hj2 : j = 2 := by have := card_le_card hts; omega
      subst hj2; simp only [h2, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
      rw [eq_of_subset_of_card_le hts (by omega)]; simpa using hs
  empty_mem := by simp

/-- **Under standard Lean axioms, counting sharpness (dropping regularity at density `1 / 2`)**:
for `k = 2`,
`F = K_3`, every `ε < 1`, and every `n₀`, there is a `3`-partite complex `J` with part size
`n ≥ n₀` whose `K_3`-edges have exact cross-clique density `1 / 2` yet zero copies of `K_3`. -/
theorem not_dense_counting_without_regularity {ε : ℝ} (hε : ε < 1) (n₀ : ℕ) :
    ∃ (n : ℕ) (P : Fin 3 → Finset (Fin 3 × Bool × Fin (max n₀ 1)))
      (J : HypergraphComplex 2 (Fin 3 × Bool × Fin (max n₀ 1))),
      n₀ ≤ n ∧ (∀ i, #(P i) = n) ∧ J.IsPartiteComplex P ∧
      (∀ e (he : e ∈ (UniformHypergraph.complete 2 (Fin 3)).edges),
        (#(J.faces 2 le_rfl ∩ J.partiteSupportedCliques P e
            ((UniformHypergraph.complete 2 (Fin 3)).edge_card e he).le) : ℝ) /
        (#(J.partiteSupportedCliques P e
            ((UniformHypergraph.complete 2 (Fin 3)).edge_card e he).le) : ℝ) = 1 / 2) ∧
      ε * expectedPartiteCopies (UniformHypergraph.complete 2 (Fin 3)) n
            (fun _ ↦ 1) (fun _ ↦ 1 / 2) <
        |(#(J.canonicalPartiteCopies P (UniformHypergraph.complete 2 (Fin 3))) : ℝ) -
          expectedPartiteCopies (UniformHypergraph.complete 2 (Fin 3)) n
            (fun _ ↦ 1) (fun _ ↦ 1 / 2)| := by
  let q : ℕ := max n₀ 1
  let P : Fin 3 → Finset (Fin 3 × Bool × Fin q) := fun i ↦ univ.image fun p ↦ (i, p)
  let J := triangleFreeHalfComplex q
  have hdisj : Pairwise fun i j : Fin 3 ↦ Disjoint (P i) (P j) := fun i j hij ↦
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      rcases mem_image.mp h₁ with ⟨_, _, rfl⟩; rcases mem_image.mp h₂ with ⟨_, _, hEq⟩
      exact hij (congrArg Prod.fst hEq).symm
  have hunion : (univ : Finset (Fin 3)).biUnion P = univ := by
    ext ⟨i, p⟩
    simp only [P, mem_biUnion, mem_univ, true_and, mem_image, iff_true]; exact ⟨i, p, rfl⟩
  have hPcard : ∀ i : Fin 3, #(P i) = 2 * q := fun i ↦ by
    rw [card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h), card_univ,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have hpart : J.IsPartiteComplex P := isPartiteComplex_iff.mpr ⟨hdisj, fun j hj f hf ↦
    ⟨hunion.symm ▸ subset_univ f, fun t ↦ by
      change f ∈ (if j = 0 then {∅} else if j = 1 then univ.powersetCard 1 else halfEdges q) at hf
      split_ifs at hf with h0 h1
      · simp [mem_singleton.mp hf]
      · exact (card_le_card inter_subset_left).trans (mem_powersetCard.mp hf).2.le
      · by_contra hgt; push Not at hgt; obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hgt
        rcases mem_image.mp (mem_inter.mp hu).2 with ⟨_, _, rfl⟩
        rcases mem_image.mp (mem_inter.mp hv).2 with ⟨_, _, rfl⟩
        exact ((mem_filter.mp hf).2 _ (mem_inter.mp hu).1 _ (mem_inter.mp hv).1 huv).1 rfl⟩,
    fun _ ↦ by simp [J, triangleFreeHalfComplex, hunion]⟩
  have hpair_mem : ∀ (i j : Fin 3) (hij : i ≠ j) (x y : Bool × Fin q),
      ({(i, x), (j, y)} : Finset (Fin 3 × Bool × Fin q)) ∈ halfEdges q ↔
        y.1 = xor x.1 (flipPair i j) := fun i j hij x y ↦ by
    have hne : (i, x) ≠ (j, y) := fun h ↦ hij (congrArg Prod.fst h)
    refine ⟨fun h ↦ ((mem_filter.mp h).2 _ (mem_insert_self _ _) _
        (mem_insert_of_mem (mem_singleton_self _)) hne).2,
      fun hb ↦ mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, card_pair hne⟩,
        fun u hu v hv huv ↦ ?_⟩⟩
    rcases mem_insert.mp hu with rfl | hu <;> rcases mem_insert.mp hv with rfl | hv
    · exact (huv rfl).elim
    · rw [mem_singleton.mp hv]; exact ⟨hij, hb⟩
    · rw [mem_singleton.mp hu]
      exact ⟨hij.symm, by rw [flipPair_symm, hb]; cases x.1 <;> cases flipPair i j <;> rfl⟩
    · exact (huv ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)).elim
  have hdens_pair : ∀ (i j : Fin 3) (hij : i ≠ j),
      let e : Finset (Fin 3) := {i, j}; have he : #e ≤ 2 := by rw [card_pair hij]
      (#(J.faces 2 le_rfl ∩ J.partiteSupportedCliques P e he) : ℝ) /
        (#(J.partiteSupportedCliques P e he) : ℝ) = 1 / 2 := fun i j hij ↦ by
    intro e he
    have hKeq : J.partiteSupportedCliques P e he = (P i ×ˢ P j).image fun p ↦ {p.1, p.2} := by
      ext f; simp only [mem_partiteSupportedCliques, mem_powersetCard, mem_image, mem_product,
        e, card_pair hij]
      refine ⟨fun ⟨⟨hfsub, hf2⟩, hcross, _⟩ ↦ ?_, fun ⟨⟨u, v⟩, ⟨hu, hv⟩, hEq⟩ ↦ ?_⟩
      · obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hf2
        rw [show ({i, j} : Finset (Fin 3)).biUnion P = P i ∪ P j by simp] at hfsub
        have hns : ∀ t ∈ ({i, j} : Finset (Fin 3)), u ∈ P t → v ∈ P t → False := fun t ht hu hv ↦ by
          have := hcross t ht
          rw [inter_eq_left.mpr (insert_subset hu (singleton_subset_iff.mpr hv)),
            card_pair huv] at this; omega
        rcases mem_union.mp (hfsub (mem_insert_self u {v})) with hu | hu <;>
          rcases mem_union.mp (hfsub (mem_insert_of_mem (mem_singleton_self v))) with hv | hv
        · exact (hns i (mem_insert_self i {j}) hu hv).elim
        · exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
        · exact ⟨(v, u), ⟨hv, hu⟩, pair_comm _ _⟩
        · exact (hns j (mem_insert_of_mem (mem_singleton_self j)) hu hv).elim
      · subst hEq; have hne : u ≠ v := fun h ↦ Finset.disjoint_left.mp (hdisj hij) hu (h ▸ hv)
        refine ⟨⟨insert_subset (mem_biUnion.mpr ⟨i, mem_insert_self i {j}, hu⟩)
            (singleton_subset_iff.mpr (mem_biUnion.mpr ⟨j, mem_insert_of_mem (mem_singleton_self j),
              hv⟩)), card_pair hne⟩, fun t ht ↦ ?_,
            fun g hg ↦ by simp [J, triangleFreeHalfComplex, (mem_powersetCard.mp hg).2]⟩
        rcases mem_insert.mp ht with rfl | ht
        · simp [insert_inter_of_mem hu,
            singleton_inter_of_notMem (Finset.disjoint_right.mp (hdisj hij) hv)]
        · simp [mem_singleton.mp ht,
            insert_inter_of_notMem (Finset.disjoint_left.mp (hdisj hij) hu),
            singleton_inter_of_mem hv]
    have hinj := pair_injOn_product (hdisj hij)
    have hmemP : ∀ (p : Bool × Fin q × Fin q),
        ((i, p.1, p.2.1), (j, xor p.1 (flipPair i j), p.2.2)) ∈ P i ×ˢ P j := fun _ ↦
      mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩
    have hIeq : J.faces 2 le_rfl ∩ J.partiteSupportedCliques P e he =
        (univ : Finset (Bool × Fin q × Fin q)).image
          fun p ↦ {(i, p.1, p.2.1), (j, xor p.1 (flipPair i j), p.2.2)} := by
      rw [hKeq, show J.faces 2 le_rfl = halfEdges q by simp [J, triangleFreeHalfComplex]]
      ext f; simp only [mem_inter, mem_image, mem_product, mem_univ, true_and]
      exact ⟨fun ⟨hfJ, ⟨u, v⟩, ⟨hu, hv⟩, hEq⟩ ↦ by
          rcases mem_image.mp hu with ⟨⟨b₁, x⟩, _, rfl⟩
          rcases mem_image.mp hv with ⟨⟨b₂, y⟩, _, rfl⟩
          exact ⟨(b₁, x, y), by
            dsimp only; rw [← (hpair_mem i j hij (b₁, x) (b₂, y)).mp (hEq ▸ hfJ), hEq]⟩,
        fun ⟨p, hEq⟩ ↦ ⟨hEq ▸ (hpair_mem i j hij (p.1, p.2.1)
          (xor p.1 (flipPair i j), p.2.2)).mpr rfl, _, mem_product.mp (hmemP p), hEq⟩⟩
    have hinjB : Function.Injective fun p : Bool × Fin q × Fin q ↦
        ({(i, p.1, p.2.1), (j, xor p.1 (flipPair i j), p.2.2)} : Finset (Fin 3 × Bool × Fin q)) :=
      fun p₁ p₂ hEq ↦ by
        have h := hinj (hmemP p₁) (hmemP p₂) hEq; simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1.2.1 (Prod.ext h.1.2.2 h.2.2.2)
    rw [show #(J.faces 2 le_rfl ∩ J.partiteSupportedCliques P e he) = 2 * q * q by
          rw [hIeq, card_image_of_injective _ hinjB, card_univ]; simp [mul_assoc],
        show #(J.partiteSupportedCliques P e he) = (2 * q) * (2 * q) by
          rw [hKeq, card_image_of_injOn hinj, card_product, hPcard i, hPcard j]]
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    push_cast; field_simp [hqpos.ne']
  have hno_tri : J.canonicalPartiteCopies P (UniformHypergraph.complete 2 (Fin 3)) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
      rcases mem_canonicalPartiteCopies.mp hv with ⟨hvP, hvE⟩
      obtain ⟨p0, _, hp0⟩ := mem_image.mp (hvP 0); obtain ⟨p1, _, hp1⟩ := mem_image.mp (hvP 1)
      obtain ⟨p2, _, hp2⟩ := mem_image.mp (hvP 2)
      have hedge : ∀ (a b : Fin 3) (pa pb : Bool × Fin q), a ≠ b → (a, pa) = v a → (b, pb) = v b →
          pb.1 = xor pa.1 (flipPair a b) := fun a b pa pb hab ha hb ↦
        (hpair_mem a b hab pa pb).mp <| by
          have h := hvE {a, b} (UniformHypergraph.mem_edges_complete.mpr (card_pair hab))
          rw [image_insert, image_singleton, ← ha, ← hb] at h
          simpa [J, triangleFreeHalfComplex] using h
      have s01 : p1.1 = p0.1 := by simpa [flipPair] using hedge 0 1 p0 p1 (by decide) hp0 hp1
      have s12 : p2.1 = p1.1 := by simpa [flipPair] using hedge 1 2 p1 p2 (by decide) hp1 hp2
      have s02 : p2.1 = !p0.1 := by simpa [flipPair] using hedge 0 2 p0 p2 (by decide) hp0 hp2
      rw [s12, s01] at s02; cases p0.1 <;> simp at s02
  refine ⟨2 * q, P, J, by omega, hPcard, hpart, fun e he ↦
    let ⟨i, j, hij, h⟩ := card_eq_two.mp (UniformHypergraph.mem_edges_complete.mp he)
    h ▸ hdens_pair i j hij, ?_⟩
  rw [hno_tri, card_empty, Nat.cast_zero, zero_sub, abs_neg,
    show expectedPartiteCopies (UniformHypergraph.complete 2 (Fin 3)) (2 * q) (fun _ ↦ 1)
        (fun _ ↦ 1 / 2) = (q : ℝ) ^ 3 by
      rw [expectedPartiteCopies_def, prod_const,
        show #(UniformHypergraph.complete 2 (Fin 3)).edges = 3 by
          rw [UniformHypergraph.card_edges_complete, Fintype.card_fin]; decide]
      simp only [show 2 - 1 = 1 from rfl, show Icc 2 1 = ∅ from by decide, prod_empty, mul_one]
      push_cast; ring,
    abs_of_pos (by positivity : (0 : ℝ) < (q : ℝ) ^ 3)]
  exact mul_lt_of_lt_one_left (by positivity) hε

end HypergraphComplex

/-- Under standard Lean axioms, positive and negative witnesses for `IsPolyadRegular` on the
nontrivial carrier
`Fin 2`. -/
theorem exists_nontrivial_isPolyadRegular_and_not :
    let P₁ : Finpartition (univ : Finset (Fin 2)) := ⊥
    let G : Finset (Finset (Fin 2)) := (univ : Finset (Fin 2)).powersetCard 1
    IsPolyadRegular P₁ 2 (1 / 4) 1 1 {{0, 1}} G ∧ ¬ IsPolyadRegular P₁ 2 (1 / 4) 1 1 ∅ G := by
  intro P₁ G
  have hK : polyadSupportedCliques P₁ 2 G = {{0, 1}} := by decide
  refine ⟨fun Q hQ hpos _ ↦ ?_, fun hreg ↦ ?_⟩
  · have hsub : (univ.biUnion fun s : Fin 1 ↦ polyadSupportedCliques P₁ 2 (Q s)) ⊆ {{0, 1}} :=
      biUnion_subset.mpr fun s _ ↦ (polyadSupportedCliques_mono (hQ s)).trans_eq hK
    have heq : (univ.biUnion fun s : Fin 1 ↦ polyadSupportedCliques P₁ 2 (Q s)) = {{0, 1}} := by
      rcases card_pos.mp hpos with ⟨M, hM⟩
      have hM0 : M = {0, 1} := mem_singleton.mp (hsub hM)
      exact Subset.antisymm hsub (singleton_subset_iff.mpr (hM0 ▸ hM))
    rw [heq]; norm_num
  · have hU : (univ.biUnion fun _ : Fin 1 ↦ polyadSupportedCliques P₁ 2 G) = {{0, 1}} := by
      ext M; simp [hK]
    have hbad := hreg (fun _ ↦ G) (fun _ ↦ Subset.rfl) (by rw [hU]; simp)
      (by rw [hU, hK]; norm_num)
    rw [hU] at hbad; norm_num at hbad

/-- Under standard Lean axioms, positive and negative witnesses for `IsPolyadicPartitionFamily` on
the nontrivial
carrier `Fin 2`. -/
theorem exists_nontrivial_isPolyadicPartitionFamily_and_not :
    let P₁ : Finpartition (univ : Finset (Fin 2)) := ⊥
    IsPolyadicPartitionFamily 2 (fun _ ↦ 2) P₁ (fun _ _ _ ↦ ∅) ∧
      ¬ IsPolyadicPartitionFamily 2 (fun _ ↦ 1) P₁ (fun _ _ _ ↦ ∅) := by
  intro P₁
  have hparts : #P₁.parts = 2 := by simp [P₁]
  refine ⟨⟨le_rfl, fun _ _ ↦ Nat.le_succ 1, Finpartition.bot_isEquipartition _, hparts,
      fun j hj ↦ by rcases mem_Icc.mp hj with ⟨h1, h2⟩; omega⟩,
    fun h ↦ by have h1 : #P₁.parts = 1 := h.2.2.2.1; omega⟩

end BaseCasesAndSharpness

end TauCeti
