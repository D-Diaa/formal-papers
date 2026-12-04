/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Regularity.PartiteCounting
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Finite
public import TauCeti.Combinatorics.SimpleGraph.Density

import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Closeness
import TauCeti.Order.Partition.Pi

/-!
# Partite-to-Homomorphism Density and Induced Multipartite Counting Bridge

This module establishes, under standard Lean axioms, the bridges connecting multipartite copy
counts (`SimpleGraph.partiteCopyCount`), finite homomorphism densities in
`TauCeti.DenseGraphLimits`, and two-sided induced multipartite counting in `PaperLib.SimpleGraph`:

1. **Partite-to-homomorphism density bridge and blowup invariance**:
   identifications linking `SimpleGraph.partiteCopyCount` to
   `TauCeti.DenseGraphLimits.homDensityFin` and `SimpleGraph.labelledCopyCount`, blowup invariance
   `PaperLib.SimpleGraph.homDensityFin_comap_fst` and
   `PaperLib.SimpleGraph.abs_injHomDensity_comap_fst_sub_le`, the regularity partition prediction
   `PaperLib.SimpleGraph.regularityHomEstimate`, and the quantitative `ε`-uniform approximation
   bounds `PaperLib.SimpleGraph.abs_homDensityFin_sub_regularityHomEstimate_le` and
   `PaperLib.SimpleGraph.abs_injHomDensity_sub_regularityHomEstimate_le`.
2. **Pair pattern density and two-sided induced multipartite counting**:
   `PaperLib.SimpleGraph.pairPatternDensity`, `PaperLib.SimpleGraph.inducedPartiteCopies`,
   `PaperLib.SimpleGraph.inducedPartiteCopyCount`, and the two-sided induced dense multipartite
   counting lemma `PaperLib.SimpleGraph.abs_inducedPartiteCopyCount_sub_le_of_isUniform` together
   with its uniform `ε`-`δ` form
   `PaperLib.SimpleGraph.exists_eps_abs_inducedPartiteCopyCount_sub_le`.

## Main definitions

* `PaperLib.SimpleGraph.regularityHomEstimate`: regularity homomorphism density estimate
  relative to a finite vertex partition `P`.
* `PaperLib.SimpleGraph.pairPatternDensity`: edge/non-edge pattern density factors lifted to
  `Sym2 U`.
* `PaperLib.SimpleGraph.inducedPartiteCopies`, `PaperLib.SimpleGraph.inducedPartiteCopyCount`:
  canonical induced multipartite copies of `H` in `(G, P)` and their cardinality.

## Main results

* `PaperLib.SimpleGraph.partiteCopyCount_univ_eq_card_hom`,
  `PaperLib.SimpleGraph.homDensityFin_eq_partiteCopyCount_div`: identification of
  `TauCeti.DenseGraphLimits.homDensityFin` with `SimpleGraph.partiteCopyCount`.
* `PaperLib.SimpleGraph.homDensityFin_comap_fst`,
  `PaperLib.SimpleGraph.abs_injHomDensity_comap_fst_sub_le`: blowup invariance of `homDensityFin`
  and asymptotic agreement of `injHomDensity`.
* `PaperLib.SimpleGraph.card_hom_eq_sum_partiteCopyCount`,
  `PaperLib.SimpleGraph.sum_partiteCopyCount_injective_le_labelledCopyCount`,
  `PaperLib.SimpleGraph.labelledCopyCount_le_sum_partiteCopyCount_add`: partition decomposition of
  homomorphisms and embeddings over part assignments.
* `PaperLib.SimpleGraph.regularityHomEstimate_def`,
  `PaperLib.SimpleGraph.regularityHomEstimate_nonneg`,
  `PaperLib.SimpleGraph.regularityHomEstimate_le_one`,
  `PaperLib.SimpleGraph.abs_homDensityFin_sub_regularityHomEstimate_le`,
  `PaperLib.SimpleGraph.abs_injHomDensity_sub_regularityHomEstimate_le`: API and quantitative
  regularity homomorphism approximation bounds.
* `PaperLib.SimpleGraph.pairPatternDensity_def`, `PaperLib.SimpleGraph.pairPatternDensity_mk`,
  `PaperLib.SimpleGraph.pairPatternDensity_nonneg`,
  `PaperLib.SimpleGraph.pairPatternDensity_le_one`: API for edge/non-edge pattern densities on
  `Sym2 U`.
* `PaperLib.SimpleGraph.inducedPartiteCopies_def`, `PaperLib.SimpleGraph.mem_inducedPartiteCopies`,
  `PaperLib.SimpleGraph.inducedPartiteCopies_subset_piFinset`,
  `PaperLib.SimpleGraph.inducedPartiteCopyCount_def`,
  `PaperLib.SimpleGraph.inducedPartiteCopyCount_le_prod_card`,
  `PaperLib.SimpleGraph.inducedPartiteCopyCount_eq_zero_of_empty`: structural API for induced
  multipartite copies and counts.
* `PaperLib.SimpleGraph.abs_inducedPartiteCopyCount_sub_le_of_isUniform`,
  `PaperLib.SimpleGraph.exists_eps_abs_inducedPartiteCopyCount_sub_le`: two-sided induced dense
  multipartite counting lemma and its uniform `ε`-`δ` form.

## References

* [R. Diestel, *Graph Theory*][diestel2025] (2025), 6th ed., Graduate Texts in Mathematics 173,
  Springer, Chapter 7, doi:10.1007/978-3-662-70107-2.
* [T. Tao and V. H. Vu, *Additive combinatorics*][tao-vu] (2006), Cambridge Studies in Advanced
  Mathematics 105, Chapter 10, ISBN 0-521-85386-9, Zbl 1127.11002.
* L. Lovász, *Large Networks and Graph Limits* (2012), AMS Colloquium Publications 60, American
  Mathematical Society, Providence, RI, Sections 5.2 and 10.5.
* N. Alon, E. Fischer, M. Krivelevich, and M. Szegedy, *Efficient testing of large graphs* (2000),
  Combinatorica 20, 451--476, Section 3.

## Tags

regularity lemma, counting lemma, homomorphism density, induced subgraph, blowup invariance
-/

public section

open Finset Finpartition Function SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### Section 1: Partite-to-Homomorphism Density Bridge and Blowup Invariance -/

section HomDensityCountingBasic

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]

/-- Choosing every vertex class to be `univ : Finset V` recovers `Nat.card (H →g G)` from
`H.partiteCopyCount G`. -/
theorem partiteCopyCount_univ_eq_card_hom (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    H.partiteCopyCount G (fun _ : U ↦ (univ : Finset V)) = Nat.card (H →g G) := by
  classical
  rw [partiteCopyCount_def, partiteCopies_def, H.card_hom_eq_card_adjPreservingMaps G]
  rw [Fintype.piFinset_univ, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

/-- `TauCeti.DenseGraphLimits.homDensityFin H G` expressed via `H.partiteCopyCount G`. -/
theorem homDensityFin_eq_partiteCopyCount_div (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    TauCeti.DenseGraphLimits.homDensityFin H G =
      (H.partiteCopyCount G (fun _ : U ↦ (univ : Finset V)) : ℝ) /
        (Fintype.card V : ℝ) ^ Fintype.card U := by
  rw [TauCeti.DenseGraphLimits.homDensityFin_def, partiteCopyCount_univ_eq_card_hom]

end HomDensityCountingBasic

section HomDensityCountingBlowup

variable {U : Type*} [Fintype U]

/-- **Blowup invariance of homomorphism density**: for `0 < m`, blowing up each vertex of `R`
into `Fin m` via `R.comap Prod.fst` leaves `homDensityFin H` unchanged. -/
theorem homDensityFin_comap_fst (H : SimpleGraph U) {k m : ℕ} (hm : 0 < m)
    (R : SimpleGraph (Fin k)) :
    TauCeti.DenseGraphLimits.homDensityFin H (R.comap (Prod.fst : Fin k × Fin m → Fin k)) =
      TauCeti.DenseGraphLimits.homDensityFin H R := by
  classical
  have h_eqv : (H →g (R.comap (Prod.fst : Fin k × Fin m → Fin k))) ≃ (H →g R) × (U → Fin m) :=
    { toFun := fun φ ↦ (⟨fun u ↦ (φ u).1, fun {u w} h ↦ φ.map_rel h⟩, fun u ↦ (φ u).2)
      invFun := fun p ↦ ⟨fun u ↦ (p.1 u, p.2 u), fun {u w} h ↦ p.1.map_rel h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcard : Nat.card (H →g (R.comap (Prod.fst : Fin k × Fin m → Fin k))) =
      Nat.card (H →g R) * m ^ Fintype.card U := by
    rw [Nat.card_congr h_eqv, Nat.card_prod, Nat.card_fun]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [TauCeti.DenseGraphLimits.homDensityFin_def, TauCeti.DenseGraphLimits.homDensityFin_def,
    hcard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [mul_pow, mul_div_mul_right _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne'))]

/-- **Injective homomorphism density of a blowup**: for `0 < m`,
`injHomDensity H (R.comap Prod.fst)` agrees with `homDensityFin H R` up to
`((Fintype.card U).choose 2) / (k * m)`. -/
theorem abs_injHomDensity_comap_fst_sub_le (H : SimpleGraph U) {k m : ℕ} (hm : 0 < m)
    (R : SimpleGraph (Fin k)) :
    |TauCeti.DenseGraphLimits.injHomDensity H (R.comap (Prod.fst : Fin k × Fin m → Fin k)) -
        TauCeti.DenseGraphLimits.homDensityFin H R| ≤
      ((Fintype.card U).choose 2 : ℝ) / ((k : ℝ) * (m : ℝ)) := by
  have h1 := TauCeti.DenseGraphLimits.homDensityFin_sub_injHomDensity_le H
    (R.comap (Prod.fst : Fin k × Fin m → Fin k))
  rw [abs_sub_comm, homDensityFin_comap_fst H hm R] at h1
  simpa [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using h1

end HomDensityCountingBlowup

section HomDensityCountingBridge

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- Decomposing `Nat.card (H →g G)` across all cell assignments `φ : U → P.parts`. -/
theorem card_hom_eq_sum_partiteCopyCount (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finpartition (univ : Finset V)) :
    Nat.card (H →g G) =
      ∑ φ : U → P.parts, H.partiteCopyCount G (fun u ↦ (φ u : Finset V)) := by
  classical
  rw [← partiteCopyCount_univ_eq_card_hom]
  simpa [partiteCopyCount_def, partiteCopies_def] using (P.sum_card_filter_piFinset_parts
    (p := fun x : U → V ↦ ∀ u w : U, H.Adj u w → G.Adj (x u) (x w))).symm

/-- Summing `H.partiteCopyCount G` over injective cell assignments `φ : U → P.parts` gives a
lower bound on `G.labelledCopyCount H`. -/
theorem sum_partiteCopyCount_injective_le_labelledCopyCount (H : SimpleGraph U)
    [DecidableRel H.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset V)) :
    ∑ φ : U → P.parts with Function.Injective φ,
        H.partiteCopyCount G (fun u ↦ (φ u : Finset V)) ≤
      G.labelledCopyCount H := by
  classical
  rw [← H.card_injective_hom_eq_labelledCopyCount G,
    H.card_injective_hom_eq_card_injective_adjPreservingMaps G,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpi :
      #{ψ : U → V | Function.Injective ψ ∧ ∀ a b, H.Adj a b → G.Adj (ψ a) (ψ b)} =
        #{ψ ∈ Fintype.piFinset (fun _ : U ↦ (univ : Finset V)) |
          Function.Injective ψ ∧ ∀ a b, H.Adj a b → G.Adj (ψ a) (ψ b)} := by
    rw [Fintype.piFinset_univ]
  rw [hpi, ← P.sum_card_filter_piFinset_parts]
  refine (Finset.sum_congr rfl fun φ hφ ↦ ?_).trans_le
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  rw [partiteCopyCount_def, partiteCopies_def]
  congr 1; ext x; simp only [Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨fun ⟨hx, hadj⟩ ↦ ⟨hx, P.injective_of_mem_piFinset_parts (Finset.mem_filter.mp hφ).2
    (Fintype.mem_piFinset.mpr hx), hadj⟩, fun ⟨hx, _, hadj⟩ ↦ ⟨hx, hadj⟩⟩

/-- Every labelled copy of `H` in `G` arises either from an injective cell assignment or from a
non-injective cell assignment, bounded when all parts have size at most `m`. -/
theorem labelledCopyCount_le_sum_partiteCopyCount_add (H : SimpleGraph U)
    [DecidableRel H.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset V)) {m : ℕ} (hm : ∀ A ∈ P.parts, #A ≤ m) :
    G.labelledCopyCount H ≤
      (∑ φ : U → P.parts with Function.Injective φ,
        H.partiteCopyCount G (fun u ↦ (φ u : Finset V))) +
      (Fintype.card U).choose 2 * m * Fintype.card V ^ (Fintype.card U - 1) := by
  classical
  have hle_hom : G.labelledCopyCount H ≤
      ∑ φ : U → P.parts, H.partiteCopyCount G (fun u ↦ (φ u : Finset V)) := by
    rw [← card_hom_eq_sum_partiteCopyCount, ← H.card_injective_hom_eq_labelledCopyCount G]
    exact Nat.card_le_card_of_injective (fun φ ↦ φ.1) fun _ _ h ↦ Subtype.ext h
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (U → P.parts)))
    (p := Function.Injective) (f := fun φ ↦ H.partiteCopyCount G (fun u ↦ (φ u : Finset V)))
  have hnoninj :
      ∑ φ : U → P.parts with ¬Function.Injective φ,
          H.partiteCopyCount G (fun u ↦ (φ u : Finset V)) ≤
        (Fintype.card U).choose 2 * m * Fintype.card V ^ (Fintype.card U - 1) := by
    calc _ ≤ ∑ φ : U → P.parts with ¬Function.Injective φ, ∏ u : U, #(φ u : Finset V) :=
            Finset.sum_le_sum fun φ _ ↦ H.partiteCopyCount_le_prod_card G _
      _ ≤ (Fintype.card U).choose 2 * m * (#(univ : Finset V)) ^ (Fintype.card U - 1) :=
          P.sum_prod_card_of_not_injective_le_of_card_le hm
      _ = _ := by simp
  omega

/-- The regularity partition prediction for `TauCeti.DenseGraphLimits.homDensityFin H G` with
respect to a vertex partition `P` of `univ : Finset V`. -/
noncomputable def regularityHomEstimate (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finpartition (univ : Finset V)) : ℝ :=
  (∑ φ : U → P.parts,
    (∏ u : U, (#(φ u : Finset V) : ℝ)) *
      ∏ e ∈ H.edgeFinset, G.pairEdgeDensity (fun u ↦ (φ u : Finset V)) e) /
    (Fintype.card V : ℝ) ^ Fintype.card U

/-- Definitional unfolding of `PaperLib.SimpleGraph.regularityHomEstimate`. -/
lemma regularityHomEstimate_def (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finpartition (univ : Finset V)) :
    regularityHomEstimate H G P =
      (∑ φ : U → P.parts,
        (∏ u : U, (#(φ u : Finset V) : ℝ)) *
          ∏ e ∈ H.edgeFinset, G.pairEdgeDensity (fun u ↦ (φ u : Finset V)) e) /
        (Fintype.card V : ℝ) ^ Fintype.card U := by rfl

/-- `PaperLib.SimpleGraph.regularityHomEstimate` is nonnegative. -/
lemma regularityHomEstimate_nonneg (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finpartition (univ : Finset V)) :
    0 ≤ regularityHomEstimate H G P := by
  rw [regularityHomEstimate_def]
  exact div_nonneg (Finset.sum_nonneg fun φ _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦
    Nat.cast_nonneg _) (Finset.prod_nonneg fun e _ ↦ G.pairEdgeDensity_nonneg _ e)) (by positivity)

private lemma sum_prod_card_parts_eq_pow (P : Finpartition (univ : Finset V)) :
    (∑ φ : U → P.parts, ∏ u : U, #(φ u : Finset V)) = Fintype.card V ^ Fintype.card U := by
  have h := card_hom_eq_sum_partiteCopyCount (⊥ : SimpleGraph U) (⊥ : SimpleGraph V) P
  simp only [partiteCopyCount_bot_left] at h
  rw [← h, card_bot_hom, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

/-- `PaperLib.SimpleGraph.regularityHomEstimate` is at most `1`. -/
lemma regularityHomEstimate_le_one (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finpartition (univ : Finset V)) :
    regularityHomEstimate H G P ≤ 1 := by
  rw [regularityHomEstimate_def]
  rcases eq_or_ne ((Fintype.card V : ℝ) ^ Fintype.card U) 0 with hden | hden
  · simp [hden]
  · rw [div_le_one (lt_of_le_of_ne (by positivity) hden.symm)]
    calc _ ≤ ∑ φ : U → P.parts, (∏ u : U, (#(φ u : Finset V) : ℝ)) * 1 :=
          Finset.sum_le_sum fun φ _ ↦ mul_le_mul_of_nonneg_left (Finset.prod_le_one₀
            (fun e _ ↦ G.pairEdgeDensity_nonneg _ e) (fun e _ ↦ G.pairEdgeDensity_le_one _ e))
            (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      _ = (Fintype.card V : ℝ) ^ Fintype.card U := by
          simp only [mul_one]; exact_mod_cast sum_prod_card_parts_eq_pow P

private lemma sum_prod_nonUniform_edge_le {P : Finpartition (univ : Finset V)} {G : SimpleGraph V}
    [DecidableRel G.Adj] {ε : ℝ} [Nonempty V] (hε : 0 < ε) (hP : P.IsEquipartition)
    (hG : P.IsUniform G ε) {u w : U} (huw : u ≠ w) :
    (∑ φ : U → P.parts with ((φ u : Finset V), (φ w : Finset V)) ∈ P.nonUniforms G ε,
        ∏ v : U, (#(φ v : Finset V) : ℝ)) ≤
      4 * ε * (Fintype.card V : ℝ) ^ Fintype.card U := by
  classical
  -- Step 1: Identify the weighted sum over `φ` with the count of maps `g : U → V` whose
  -- `(u, w)`-parts lie in `P.nonUniforms G ε`.
  have hpart_sum :
      (∑ φ : U → P.parts with ((φ u : Finset V), (φ w : Finset V)) ∈ P.nonUniforms G ε,
          ∏ v : U, #(φ v : Finset V)) =
        #{g ∈ Fintype.piFinset (fun _ : U ↦ (univ : Finset V)) |
          (P.part (g u), P.part (g w)) ∈ P.nonUniforms G ε} := by
    have hs := P.sum_piFinset_apply_part (ι := U)
      (fun A ↦ if (A u, A w) ∈ P.nonUniforms G ε then 1 else 0)
    rw [Finset.sum_filter, Finset.card_filter]
    simpa only [smul_eq_mul, mul_one, mul_ite, mul_zero] using hs.symm
  -- Step 2: Inject those maps into `Bnu × (R → V)`, where `Bnu` is the union of all non-uniform
  -- part pairs and `R = U \ {u, w}`.
  let Bnu : Finset (V × V) := (P.nonUniforms G ε).biUnion fun (A, B) ↦ A ×ˢ B
  let R := {v : U // v ≠ u ∧ v ≠ w}
  have hRcard : Fintype.card R + 2 = Fintype.card U := by
    have h1 := Fintype.card_congr (Equiv.sumCompl (fun v : U ↦ v = u ∨ v = w))
    have hnot : {v : U // ¬(v = u ∨ v = w)} ≃ R := Equiv.subtypeEquivRight fun _ ↦ not_or
    have h2 : Fintype.card ({v : U // v = u ∨ v = w}) = 2 := by
      rw [Fintype.card_subtype, show univ.filter (fun v : U ↦ v = u ∨ v = w) = {u, w} by
        ext v; simp, Finset.card_pair huw]
    rw [Fintype.card_sum, Fintype.card_congr hnot, h2] at h1; omega
  let Φ : (U → V) → (V × V) × (R → V) := fun g ↦ ((g u, g w), fun r ↦ g r.1)
  have hle_prod : #{g ∈ Fintype.piFinset (fun _ : U ↦ (univ : Finset V)) |
        (P.part (g u), P.part (g w)) ∈ P.nonUniforms G ε} ≤
      #Bnu * Fintype.card V ^ (Fintype.card U - 2) := by
    calc _ ≤ #(Bnu ×ˢ (univ : Finset (R → V))) := by
          refine Finset.card_le_card_of_injOn Φ (fun g hg ↦ ?_) (fun g₁ _ g₂ _ hEq ↦ ?_)
          · rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hg
            exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨(P.part (g u), P.part (g w)),
              hg.2, Finset.mem_product.mpr ⟨P.mem_part (hg.1 u), P.mem_part (hg.1 w)⟩⟩,
              Finset.mem_univ _⟩
          · ext v
            by_cases hvu : v = u
            · subst hvu; exact congrArg (fun p ↦ p.1.1) hEq
            · by_cases hvw : v = w
              · subst hvw; exact congrArg (fun p ↦ p.1.2) hEq
              · exact congrArg (fun p ↦ p.2 ⟨v, hvu, hvw⟩) hEq
      _ = #Bnu * Fintype.card V ^ (Fintype.card U - 2) := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fun,
            show Fintype.card R = Fintype.card U - 2 by omega]
  -- Step 3: Bound `#Bnu` by `4 * ε * |V| ^ 2` using equipartition uniformity.
  have hBnu_lt : (#Bnu : ℝ) < 4 * ε * (Fintype.card V : ℝ) ^ 2 := by
    simpa [Bnu, Finset.card_univ] using hP.sum_nonUniforms_lt Finset.univ_nonempty hε hG
  have hcast :
      (∑ φ : U → P.parts with ((φ u : Finset V), (φ w : Finset V)) ∈ P.nonUniforms G ε,
          ∏ v : U, (#(φ v : Finset V) : ℝ)) ≤
        (#Bnu : ℝ) * (Fintype.card V : ℝ) ^ (Fintype.card U - 2) := by
    exact_mod_cast hpart_sum.symm ▸ hle_prod
  have hpow : (Fintype.card V : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ (Fintype.card U - 2) =
      (Fintype.card V : ℝ) ^ Fintype.card U := by
    rw [← pow_add, show 2 + (Fintype.card U - 2) = Fintype.card U by omega]
  calc _ ≤ (#Bnu : ℝ) * (Fintype.card V : ℝ) ^ (Fintype.card U - 2) := hcast
    _ ≤ (4 * ε * (Fintype.card V : ℝ) ^ 2) * (Fintype.card V : ℝ) ^ (Fintype.card U - 2) := by
        gcongr
    _ = 4 * ε * (Fintype.card V : ℝ) ^ Fintype.card U := by rw [mul_assoc (4 * ε), hpow]

private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      linarith [Finset.sum_union_inter (f := f) (s₁ := t a) (s₂ := s.biUnion t),
        Finset.sum_nonneg (s := t a ∩ s.biUnion t) fun b _ ↦ hf b]
    exact hu.trans (add_le_add le_rfl ih)

private lemma abs_homDensityFin_sub_regularityHomEstimate_le_of_isEmpty (H : SimpleGraph U)
    [DecidableRel H.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset V)) {ε : ℝ} (hε : 0 < ε) (m : ℕ) [IsEmpty V] :
    |TauCeti.DenseGraphLimits.homDensityFin H G - regularityHomEstimate H G P| ≤
      5 * (#H.edgeFinset : ℝ) * ε +
        ((Fintype.card U).choose 2 : ℝ) * (m : ℝ) / (Fintype.card V : ℝ) := by
  by_cases hU0 : Fintype.card U = 0
  · have : IsEmpty U := Fintype.card_eq_zero_iff.mp hU0
    have hH0 : H.edgeFinset = ∅ :=
      Finset.eq_empty_of_forall_notMem fun e _ ↦ isEmptyElim e.out.1
    have hcard_hom : Nat.card (H →g G) = 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
      exact ⟨⟨isEmptyElim, fun {a} ↦ isEmptyElim a⟩, fun f ↦ DFunLike.ext _ _ isEmptyElim⟩
    have h1 : TauCeti.DenseGraphLimits.homDensityFin H G = 1 := by
      rw [TauCeti.DenseGraphLimits.homDensityFin_def, hcard_hom, hU0, pow_zero, Nat.cast_one,
        div_one]
    have hun : ∀ f : U → P.parts, f = isEmptyElim := fun f ↦ funext isEmptyElim
    have h2 : regularityHomEstimate H G P = 1 := by
      rw [regularityHomEstimate_def, hU0, pow_zero, div_one,
        Finset.sum_eq_single isEmptyElim (fun f _ hf ↦ (hf (hun f)).elim)
          (fun h ↦ (h (Finset.mem_univ _)).elim),
        hH0, Finset.prod_empty, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rw [h1, h2, sub_self, abs_zero]; positivity
  · have hpow0 : (Fintype.card V : ℝ) ^ Fintype.card U = 0 := by
      rw [Fintype.card_eq_zero, Nat.cast_zero, zero_pow hU0]
    rw [homDensityFin_eq_partiteCopyCount_div, regularityHomEstimate_def, hpow0, div_zero,
      div_zero, sub_self, abs_zero]; positivity

/-- **Partite-to-homomorphism density approximation**: for an `ε`-uniform equipartition `P` of
`V` whose parts have size at most `m`, `homDensityFin H G` agrees with
`PaperLib.SimpleGraph.regularityHomEstimate H G P` up to
`5 * #H.edgeFinset * ε + (|U| choose 2) * m / |V|`. -/
theorem abs_homDensityFin_sub_regularityHomEstimate_le (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finpartition (univ : Finset V))
    {ε : ℝ} (hε : 0 < ε) (hP : P.IsEquipartition) (hG : P.IsUniform G ε)
    {m : ℕ} (hm : ∀ A ∈ P.parts, #A ≤ m) :
    |TauCeti.DenseGraphLimits.homDensityFin H G - regularityHomEstimate H G P| ≤
      5 * (#H.edgeFinset : ℝ) * ε +
        ((Fintype.card U).choose 2 : ℝ) * (m : ℝ) / (Fintype.card V : ℝ) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact abs_homDensityFin_sub_regularityHomEstimate_le_of_isEmpty H G P hε m
  · have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
    have hpow_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ Fintype.card U := pow_pos hV_pos _
    let vol (φ : U → P.parts) : ℝ := ∏ u : U, (#(φ u : Finset V) : ℝ)
    let err (φ : U → P.parts) : ℝ :=
      (H.partiteCopyCount G (fun u ↦ (φ u : Finset V)) : ℝ) -
        vol φ * ∏ e ∈ H.edgeFinset, G.pairEdgeDensity (fun u ↦ (φ u : Finset V)) e
    have hvol_nonneg : ∀ φ, 0 ≤ vol φ := fun _ ↦ Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have herr_triv : ∀ φ, |err φ| ≤ vol φ := fun φ ↦ by
      have ha0 : (0 : ℝ) ≤ H.partiteCopyCount G (fun u ↦ (φ u : Finset V)) := Nat.cast_nonneg _
      have ha1 : (H.partiteCopyCount G (fun u ↦ (φ u : Finset V)) : ℝ) ≤ vol φ := by
        dsimp only [vol]
        exact_mod_cast H.partiteCopyCount_le_prod_card G (fun u ↦ (φ u : Finset V))
      have hb0 : 0 ≤ vol φ * ∏ e ∈ H.edgeFinset, G.pairEdgeDensity (fun u ↦ (φ u : Finset V)) e :=
        mul_nonneg (hvol_nonneg φ) (Finset.prod_nonneg fun e _ ↦ G.pairEdgeDensity_nonneg _ e)
      have hb1 : vol φ * ∏ e ∈ H.edgeFinset, G.pairEdgeDensity (fun u ↦ (φ u : Finset V)) e ≤
          vol φ := mul_le_of_le_one_right (hvol_nonneg φ) (Finset.prod_le_one₀
        (fun e _ ↦ G.pairEdgeDensity_nonneg _ e) (fun e _ ↦ G.pairEdgeDensity_le_one _ e))
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    -- Step 1: Partition cell assignments `φ : U → P.parts` into good maps and non-injective /
    -- non-uniform exceptions.
    let good : Finset (U → P.parts) := univ.filter fun φ ↦
      Function.Injective φ ∧ ∀ u w : U, H.Adj u w → G.IsUniform ε (φ u : Finset V) (φ w : Finset V)
    let badNonInj : Finset (U → P.parts) := univ.filter fun φ ↦ ¬Function.Injective φ
    let badEdge (e : Sym2 U) : Finset (U → P.parts) :=
      univ.filter fun φ ↦ ((φ e.out.1 : Finset V), (φ e.out.2 : Finset V)) ∈ P.nonUniforms G ε
    have hbad_sub : univ \ good ⊆ badNonInj ∪ H.edgeFinset.biUnion badEdge := fun φ hφ ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
        Finset.mem_union, Finset.mem_biUnion, good, badNonInj, badEdge, not_and, not_forall] at hφ ⊢
      by_cases hφi : Function.Injective φ
      · obtain ⟨u, w, hadj, hnot⟩ := hφ hφi
        have hsym : ((s(u, w)).out.1 = u ∧ (s(u, w)).out.2 = w) ∨
            ((s(u, w)).out.1 = w ∧ (s(u, w)).out.2 = u) := Sym2.eq_iff.mp (Quot.out_eq s(u, w))
        have hne : (s(u, w)).out.1 ≠ (s(u, w)).out.2 := by
          rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact H.ne_of_adj hadj
          · rw [h1, h2]; exact (H.ne_of_adj hadj).symm
        have hnot' : ¬G.IsUniform ε (φ (s(u, w)).out.1 : Finset V)
            (φ (s(u, w)).out.2 : Finset V) := by
          rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rwa [h1, h2]
          · rw [h1, h2]; exact fun h ↦ hnot h.symm
        exact Or.inr ⟨s(u, w), H.mem_edgeFinset.mpr hadj,
          (P.mk_mem_nonUniforms G).2 ⟨(φ _).2, (φ _).2, fun h ↦ hne (hφi (Subtype.ext h)), hnot'⟩⟩
      · exact Or.inl hφi
    -- Step 2: Bound the total error on good assignments by the multipartite counting lemma.
    have hvol : ∑ φ : U → P.parts, vol φ = (Fintype.card V : ℝ) ^ Fintype.card U := by
      dsimp only [vol]; exact_mod_cast sum_prod_card_parts_eq_pow P
    have hgood_sum : ∑ φ ∈ good, |err φ| ≤
        (#H.edgeFinset : ℝ) * ε * (Fintype.card V : ℝ) ^ Fintype.card U :=
      calc ∑ φ ∈ good, |err φ|
          ≤ ∑ φ ∈ good, (#H.edgeFinset : ℝ) * ε * vol φ := Finset.sum_le_sum fun φ hφ ↦
            H.abs_partiteCopyCount_sub_le_of_isUniform G _ (Finset.mem_filter.mp hφ).2.2
        _ ≤ ∑ φ : U → P.parts, (#H.edgeFinset : ℝ) * ε * vol φ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun φ _ _ ↦
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hε.le) (hvol_nonneg φ)
        _ = (#H.edgeFinset : ℝ) * ε * (Fintype.card V : ℝ) ^ Fintype.card U := by
            rw [← Finset.mul_sum, hvol]
    -- Step 3: Bound the volume of non-injective and non-uniform exceptional assignments.
    have hBadNonInj : ∑ φ ∈ badNonInj, vol φ ≤
        ((Fintype.card U).choose 2 : ℝ) * (m : ℝ) *
          (Fintype.card V : ℝ) ^ (Fintype.card U - 1) := by
      have h := P.sum_prod_card_of_not_injective_le_of_card_le (ι := U) hm
      rw [Finset.card_univ] at h
      simpa [badNonInj, vol] using (Nat.cast_le (α := ℝ)).2 h
    have hBadEdge : ∑ e ∈ H.edgeFinset, ∑ φ ∈ badEdge e, vol φ ≤
        4 * (#H.edgeFinset : ℝ) * ε * (Fintype.card V : ℝ) ^ Fintype.card U := by
      calc _ ≤ ∑ _e ∈ H.edgeFinset, 4 * ε * (Fintype.card V : ℝ) ^ Fintype.card U :=
            Finset.sum_le_sum fun e he ↦ sum_prod_nonUniform_edge_le hε hP hG fun hEq ↦
              H.not_isDiag_of_mem_edgeSet (H.mem_edgeFinset.mp he)
                (by rw [← Quot.out_eq e]; exact Sym2.mk_isDiag_iff.mpr hEq)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hbad_sum : ∑ φ ∈ univ \ good, |err φ| ≤
        ((Fintype.card U).choose 2 : ℝ) * (m : ℝ) * (Fintype.card V : ℝ) ^ (Fintype.card U - 1) +
          4 * (#H.edgeFinset : ℝ) * ε * (Fintype.card V : ℝ) ^ Fintype.card U :=
      calc ∑ φ ∈ univ \ good, |err φ|
          ≤ ∑ φ ∈ univ \ good, vol φ := Finset.sum_le_sum fun φ _ ↦ herr_triv φ
        _ ≤ ∑ φ ∈ badNonInj ∪ H.edgeFinset.biUnion badEdge, vol φ :=
            Finset.sum_le_sum_of_subset_of_nonneg hbad_sub fun φ _ _ ↦ hvol_nonneg φ
        _ ≤ ∑ φ ∈ badNonInj, vol φ + ∑ φ ∈ H.edgeFinset.biUnion badEdge, vol φ := by
            linarith [Finset.sum_union_inter (f := vol)
              (s₁ := badNonInj) (s₂ := H.edgeFinset.biUnion badEdge),
              Finset.sum_nonneg (s := badNonInj ∩ H.edgeFinset.biUnion badEdge)
                fun φ _ ↦ hvol_nonneg φ]
        _ ≤ _ := add_le_add hBadNonInj
            ((sum_biUnion_le_sum H.edgeFinset badEdge hvol_nonneg).trans hBadEdge)
    -- Step 4: Combine good and bad totals and divide by `|V| ^ |U|`.
    have hsum_num : |∑ φ : U → P.parts, err φ| ≤
        5 * (#H.edgeFinset : ℝ) * ε * (Fintype.card V : ℝ) ^ Fintype.card U +
          ((Fintype.card U).choose 2 : ℝ) * (m : ℝ) *
            (Fintype.card V : ℝ) ^ (Fintype.card U - 1) := by
      have hsp := Finset.sum_sdiff (f := fun φ ↦ |err φ|) (subset_univ good)
      linarith [(Finset.abs_sum_le_sum_abs _ _).trans_eq hsp.symm]
    have hdiff_eq : TauCeti.DenseGraphLimits.homDensityFin H G - regularityHomEstimate H G P =
        (∑ φ : U → P.parts, err φ) / (Fintype.card V : ℝ) ^ Fintype.card U := by
      rw [homDensityFin_eq_partiteCopyCount_div, partiteCopyCount_univ_eq_card_hom,
        card_hom_eq_sum_partiteCopyCount H G P, regularityHomEstimate_def, ← sub_div,
        Nat.cast_sum, ← Finset.sum_sub_distrib]
    rw [hdiff_eq, abs_div, abs_of_pos hpow_pos, div_le_iff₀ hpow_pos]
    have hcho_mul : ((Fintype.card U).choose 2 : ℝ) * (m : ℝ) *
        (Fintype.card V : ℝ) ^ (Fintype.card U - 1) ≤
        ((Fintype.card U).choose 2 : ℝ) * (m : ℝ) / (Fintype.card V : ℝ) *
          (Fintype.card V : ℝ) ^ Fintype.card U := by
      rcases eq_or_ne (Fintype.card U) 0 with hU0 | hU0
      · simp [hU0]
      · have hpow_split : (Fintype.card V : ℝ) ^ Fintype.card U =
            (Fintype.card V : ℝ) ^ (Fintype.card U - 1) * (Fintype.card V : ℝ) := by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hU0)]
        rw [div_mul_eq_mul_div, le_div_iff₀ hV_pos, hpow_split]; nlinarith
    linarith

/-- **Partite-to-injective-homomorphism density approximation**: combines
`PaperLib.SimpleGraph.abs_homDensityFin_sub_regularityHomEstimate_le` with
`TauCeti.DenseGraphLimits.homDensityFin_sub_injHomDensity_le`. -/
theorem abs_injHomDensity_sub_regularityHomEstimate_le (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finpartition (univ : Finset V))
    {ε : ℝ} (hε : 0 < ε) (hP : P.IsEquipartition) (hG : P.IsUniform G ε)
    {m : ℕ} (hm : ∀ A ∈ P.parts, #A ≤ m) :
    |TauCeti.DenseGraphLimits.injHomDensity H G - regularityHomEstimate H G P| ≤
      5 * (#H.edgeFinset : ℝ) * ε +
        ((Fintype.card U).choose 2 : ℝ) * ((m : ℝ) + 1) / (Fintype.card V : ℝ) := by
  have h1 := TauCeti.DenseGraphLimits.homDensityFin_sub_injHomDensity_le H G
  have h2 := abs_homDensityFin_sub_regularityHomEstimate_le H G P hε hP hG hm
  rw [abs_sub_comm] at h1
  calc _ ≤ |TauCeti.DenseGraphLimits.injHomDensity H G -
              TauCeti.DenseGraphLimits.homDensityFin H G| +
            |TauCeti.DenseGraphLimits.homDensityFin H G - regularityHomEstimate H G P| :=
          abs_sub_le _ _ _
    _ ≤ ((Fintype.card U).choose 2 : ℝ) / (Fintype.card V : ℝ) +
          (5 * (#H.edgeFinset : ℝ) * ε +
            ((Fintype.card U).choose 2 : ℝ) * (m : ℝ) / (Fintype.card V : ℝ)) := add_le_add h1 h2
    _ = _ := by ring

end HomDensityCountingBridge

/-! ### Section 2: Pair Pattern Density and Induced Multipartite Counting -/

section PairPatternDensity

variable {U V : Type*}

/-- Real-valued edge/non-edge pattern density factor of `G` between vertex classes `P u` and
`P w` lifted to unordered pairs `e = s(u, w) : Sym2 U`. -/
noncomputable def pairPatternDensity (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph U) [DecidableRel H.Adj] (P : U → Finset V) (e : Sym2 U) : ℝ :=
  Sym2.lift ⟨fun u w ↦ G.patternDensity (H.Adj u w) (P u) (P w), fun u w ↦ by
    dsimp only
    by_cases h : H.Adj u w
    · rw [patternDensity_of_pos G h, patternDensity_of_pos G h.symm, G.edgeDensity_comm]
    · rw [patternDensity_of_neg G h, patternDensity_of_neg G fun hw : H.Adj w u ↦ h hw.symm,
        G.edgeDensity_comm]⟩ e

/-- Definitional unfolding of `PaperLib.SimpleGraph.pairPatternDensity`. -/
lemma pairPatternDensity_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph U) [DecidableRel H.Adj] (P : U → Finset V) (e : Sym2 U) :
    pairPatternDensity G H P e =
      Sym2.lift ⟨fun u w ↦ G.patternDensity (H.Adj u w) (P u) (P w), fun u w ↦ by
        dsimp only
        by_cases h : H.Adj u w
        · rw [patternDensity_of_pos G h, patternDensity_of_pos G h.symm, G.edgeDensity_comm]
        · rw [patternDensity_of_neg G h, patternDensity_of_neg G fun hw : H.Adj w u ↦ h hw.symm,
            G.edgeDensity_comm]⟩ e := by rfl

/-- Evaluation of `PaperLib.SimpleGraph.pairPatternDensity` on `s(u, w)`. -/
@[simp, grind =]
lemma pairPatternDensity_mk (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph U) [DecidableRel H.Adj] (P : U → Finset V) (u w : U) :
    pairPatternDensity G H P s(u, w) = G.patternDensity (H.Adj u w) (P u) (P w) := by rfl

/-- `PaperLib.SimpleGraph.pairPatternDensity` is nonnegative. -/
lemma pairPatternDensity_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph U) [DecidableRel H.Adj] (P : U → Finset V) (e : Sym2 U) :
    0 ≤ pairPatternDensity G H P e := by
  induction e using Sym2.ind with
  | _ u w => rw [pairPatternDensity_mk]; exact G.patternDensity_nonneg _ _ _

/-- `PaperLib.SimpleGraph.pairPatternDensity` is at most `1`. -/
lemma pairPatternDensity_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph U) [DecidableRel H.Adj] (P : U → Finset V) (e : Sym2 U) :
    pairPatternDensity G H P e ≤ 1 := by
  induction e using Sym2.ind with
  | _ u w => rw [pairPatternDensity_mk]; exact G.patternDensity_le_one _ _ _

end PairPatternDensity

section InducedPartiteCounting

variable {U V : Type*} [Fintype U] [DecidableEq U]

/-- The finset of canonical induced multipartite copies of `H` in `G` respecting `P`. -/
def inducedPartiteCopies (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : U → Finset V) : Finset (U → V) :=
  (Fintype.piFinset P).filter fun x ↦ ∀ u w : U, u ≠ w → (H.Adj u w ↔ G.Adj (x u) (x w))

/-- Definitional unfolding of `PaperLib.SimpleGraph.inducedPartiteCopies`. -/
lemma inducedPartiteCopies_def (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : U → Finset V) :
    inducedPartiteCopies H G P =
      (Fintype.piFinset P).filter fun x ↦ ∀ u w : U, u ≠ w → (H.Adj u w ↔ G.Adj (x u) (x w)) := by
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.inducedPartiteCopies`. -/
@[grind =]
lemma mem_inducedPartiteCopies (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] {P : U → Finset V} {x : U → V} :
    x ∈ inducedPartiteCopies H G P ↔
      (∀ u : U, x u ∈ P u) ∧ ∀ u w : U, u ≠ w → (H.Adj u w ↔ G.Adj (x u) (x w)) := by
  simp [inducedPartiteCopies_def]

/-- Every induced multipartite copy lies in the product box `Fintype.piFinset P`. -/
lemma inducedPartiteCopies_subset_piFinset (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : U → Finset V) :
    inducedPartiteCopies H G P ⊆ Fintype.piFinset P :=
  Finset.filter_subset _ _

/-- Number of canonical induced multipartite copies of `H` in `G` respecting `P`. -/
def inducedPartiteCopyCount (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : U → Finset V) : ℕ :=
  #(inducedPartiteCopies H G P)

/-- Definitional unfolding of `PaperLib.SimpleGraph.inducedPartiteCopyCount`. -/
lemma inducedPartiteCopyCount_def (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : U → Finset V) :
    inducedPartiteCopyCount H G P = #(inducedPartiteCopies H G P) := by rfl

/-- The number of induced multipartite copies is at most the product of vertex-class sizes. -/
lemma inducedPartiteCopyCount_le_prod_card (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : U → Finset V) :
    inducedPartiteCopyCount H G P ≤ ∏ u : U, #(P u) := by
  rw [inducedPartiteCopyCount_def, ← Fintype.card_piFinset]
  exact Finset.card_le_card (inducedPartiteCopies_subset_piFinset H G P)

/-- If some vertex class `P u` is empty, there are no induced multipartite copies. -/
lemma inducedPartiteCopyCount_eq_zero_of_empty (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] {P : U → Finset V} {u : U} (hu : P u = ∅) :
    inducedPartiteCopyCount H G P = 0 :=
  Nat.eq_zero_of_le_zero <|
    (inducedPartiteCopyCount_le_prod_card H G P).trans_eq <|
      Finset.prod_eq_zero (Finset.mem_univ u) (by simp [hu])

private def auxInducedGraph {U V : Type*} (H : SimpleGraph U) (G : SimpleGraph V) :
    SimpleGraph (U × V) where
  Adj p q := p.1 ≠ q.1 ∧ (H.Adj p.1 q.1 ↔ G.Adj p.2 q.2)
  symm := ⟨fun _ _ ⟨hne, hiff⟩ ↦ ⟨hne.symm, by rw [H.adj_comm, G.adj_comm]; exact hiff⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private def sliceEmb {U V : Type*} (u : U) : V ↪ U × V :=
  ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩

private lemma mem_map_sliceEmb {U V : Type*} {u : U} {A : Finset V} {p : U × V} :
    p ∈ A.map (sliceEmb u) ↔ p.1 = u ∧ p.2 ∈ A := by
  simp only [Finset.mem_map, sliceEmb]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨rfl, ha⟩
  · rintro ⟨rfl, hp⟩
    exact ⟨p.2, hp, rfl⟩

private lemma auxInducedGraph_edgeDensity {U V : Type*} (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (auxInducedGraph H G).Adj]
    {u w : U} (huw : u ≠ w) {A B : Finset V} (hA : A.Nonempty) (hB : B.Nonempty) :
    ((auxInducedGraph H G).edgeDensity (A.map (sliceEmb u)) (B.map (sliceEmb w)) : ℝ) =
      G.patternDensity (H.Adj u w) A B := by
  classical
  have hmul := (auxInducedGraph H G).card_mul_card_mul_edgeDensity_real
    (A.map (sliceEmb u)) (B.map (sliceEmb w))
  have hGmul := G.card_mul_card_mul_edgeDensity_real A B
  have hpos : (0 : ℝ) < (#A : ℝ) * (#B : ℝ) :=
    mul_pos (Nat.cast_pos.2 hA.card_pos) (Nat.cast_pos.2 hB.card_pos)
  let target : Finset (V × V) := if H.Adj u w then G.interedges A B else (A ×ˢ B) \ G.interedges A B
  have hbij : #((auxInducedGraph H G).interedges (A.map (sliceEmb u)) (B.map (sliceEmb w))) =
      #target := by
    refine Finset.card_bij (fun p _ ↦ (p.1.2, p.2.2)) (fun ⟨p, q⟩ hp ↦ ?_)
      (fun ⟨p₁, q₁⟩ h1 ⟨p₂, q₂⟩ h2 hEq ↦ ?_) (fun ⟨a, b⟩ hab ↦ ?_)
    · rw [mem_interedges_iff, mem_map_sliceEmb, mem_map_sliceEmb] at hp
      rcases hp with ⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩, _, hadj_iff⟩
      rw [hp1, hq1] at hadj_iff
      by_cases hadj : H.Adj u w
      · simp only [target, hadj, ↓reduceIte, G.mem_interedges_iff]
        exact ⟨hp2, hq2, hadj_iff.mp hadj⟩
      · simp only [target, hadj, ↓reduceIte, Finset.mem_sdiff, Finset.mem_product,
          G.mem_interedges_iff]
        exact ⟨⟨hp2, hq2⟩, fun h ↦ hadj (hadj_iff.mpr h.2.2)⟩
    · rw [mem_interedges_iff, mem_map_sliceEmb, mem_map_sliceEmb] at h1 h2
      rcases Prod.mk.inj hEq with ⟨ha, hb⟩
      exact Prod.ext (Prod.ext (h1.1.1.trans h2.1.1.symm) ha)
        (Prod.ext (h1.2.1.1.trans h2.2.1.1.symm) hb)
    · by_cases hadj : H.Adj u w
      · simp only [target, hadj, ↓reduceIte, G.mem_interedges_iff] at hab
        exact ⟨((u, a), (w, b)), (auxInducedGraph H G).mem_interedges_iff.mpr
          ⟨mem_map_sliceEmb.mpr ⟨rfl, hab.1⟩, mem_map_sliceEmb.mpr ⟨rfl, hab.2.1⟩,
            ⟨huw, iff_of_true hadj hab.2.2⟩⟩, rfl⟩
      · simp only [target, hadj, ↓reduceIte, Finset.mem_sdiff, Finset.mem_product,
          G.mem_interedges_iff] at hab
        exact ⟨((u, a), (w, b)), (auxInducedGraph H G).mem_interedges_iff.mpr
          ⟨mem_map_sliceEmb.mpr ⟨rfl, hab.1.1⟩, mem_map_sliceEmb.mpr ⟨rfl, hab.1.2⟩,
            ⟨huw, iff_of_false hadj fun h ↦ hab.2 ⟨hab.1.1, hab.1.2, h⟩⟩⟩, rfl⟩
  rw [Finset.card_map, Finset.card_map, hbij] at hmul
  by_cases hadj : H.Adj u w
  · simp only [target, hadj, ↓reduceIte] at hmul; rw [patternDensity_of_pos _ hadj]; nlinarith
  · have hsub_G : G.interedges A B ⊆ A ×ˢ B := fun ⟨_, _⟩ h ↦
      Finset.mem_product.mpr ⟨(G.mem_interedges_iff.mp h).1, (G.mem_interedges_iff.mp h).2.1⟩
    have hcard_sdiff : (#((A ×ˢ B) \ G.interedges A B) : ℝ) + (#(G.interedges A B) : ℝ) =
        (#A : ℝ) * (#B : ℝ) := by
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card hsub_G).trans (Finset.card_product A B)
    simp only [target, hadj, ↓reduceIte] at hmul; rw [patternDensity_of_neg _ hadj]; nlinarith

private lemma map_sliceEmb_image_snd {U V : Type*} [DecidableEq V]
    {u : U} {P : Finset V} {S : Finset (U × V)} (hS : S ⊆ P.map (sliceEmb u)) :
    (S.image Prod.snd).map (sliceEmb u) = S := by
  ext ⟨x, a⟩
  rw [mem_map_sliceEmb, Finset.mem_image]
  refine ⟨?_, fun hmem ↦ ?_⟩
  · rintro ⟨hx, p, hmem, rfl⟩
    have hp : p.1 = u := (mem_map_sliceEmb.mp (hS hmem)).1
    exact (Prod.ext (hp.trans hx.symm) rfl) ▸ hmem
  · exact ⟨(mem_map_sliceEmb.mp (hS hmem)).1, (x, a), hmem, rfl⟩

/-- **Two-sided induced dense multipartite counting lemma**: if every pair of distinct vertex
classes `(P u, P w)` (`u ≠ w`) is `ε`-uniform in `G`, then `inducedPartiteCopyCount H G P` agrees
with `(∏ u, |P u|) * ∏ e ∈ E(K_U), pairPatternDensity G H P e` up to
`(|U| choose 2) * ε * ∏ u, |P u|`. -/
theorem abs_inducedPartiteCopyCount_sub_le_of_isUniform (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : U → Finset V) {ε : ℝ}
    (hreg : ∀ u w : U, u ≠ w → G.IsUniform ε (P u) (P w)) :
    |(inducedPartiteCopyCount H G P : ℝ) -
      (∏ u : U, (#(P u) : ℝ)) *
        ∏ e ∈ (⊤ : SimpleGraph U).edgeFinset, pairPatternDensity G H P e| ≤
      ((Fintype.card U).choose 2 : ℝ) * ε * ∏ u : U, (#(P u) : ℝ) := by
  classical
  by_cases hprod0 : ∏ u : U, (#(P u) : ℝ) = 0
  · obtain ⟨u₀, _, hu₀⟩ := Finset.prod_eq_zero_iff.mp hprod0
    have hPu0 : P u₀ = ∅ := Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hu₀)
    rw [inducedPartiteCopyCount_eq_zero_of_empty H G hPu0, hprod0]; simp
  · have hPne : ∀ u : U, (P u).Nonempty := fun u ↦ by
      rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]; by_contra h0
      exact hprod0 (Finset.prod_eq_zero (Finset.mem_univ u)
        (le_antisymm (not_lt.mp h0) (Nat.cast_nonneg _)))
    -- Step 1: Embed each vertex class `P u` into `{u} × P u ⊆ U × V` inside `auxInducedGraph H G`,
    -- identifying induced copies of `H` in `(G, P)` with non-induced copies of `K_U` in `(K, Q)`.
    let Q : U → Finset (U × V) := fun u ↦ (P u).map (sliceEmb u)
    let K := auxInducedGraph H G
    have hcnt_eq : inducedPartiteCopyCount H G P = (⊤ : SimpleGraph U).partiteCopyCount K Q := by
      rw [inducedPartiteCopyCount_def, partiteCopyCount_def]
      refine Finset.card_bij (fun x _ u ↦ (u, x u)) (fun x hx ↦ ?_)
        (fun _ _ _ _ h ↦ funext fun u ↦ congrArg (fun f ↦ (f u).2) h) (fun y hy ↦ ?_)
      · rw [mem_inducedPartiteCopies] at hx; rw [mem_partiteCopies]
        exact ⟨fun u ↦ mem_map_sliceEmb.mpr ⟨rfl, hx.1 u⟩, fun u w huw ↦ ⟨huw, hx.2 u w huw⟩⟩
      · rw [mem_partiteCopies] at hy
        have hy_mem : ∀ u : U, (y u).1 = u ∧ (y u).2 ∈ P u :=
          fun u ↦ mem_map_sliceEmb.mp (hy.1 u)
        refine ⟨fun u ↦ (y u).2, (mem_inducedPartiteCopies H G).mpr ⟨fun u ↦ (hy_mem u).2,
          fun u w huw ↦ ?_⟩, funext fun u ↦ Prod.ext (hy_mem u).1.symm rfl⟩
        have h := (hy.2 u w huw).2
        rwa [(hy_mem u).1, (hy_mem w).1] at h
    -- Step 2: Transfer `ε`-uniformity from `(P u, P w)` in `G` to `(Q u, Q w)` in `K`.
    have hQ_unif : ∀ u w : U, (⊤ : SimpleGraph U).Adj u w → K.IsUniform ε (Q u) (Q w) := by
      intro u w huw S hS T hT hs ht
      have hGu := hreg u w huw
      have hSsub : S.image Prod.snd ⊆ P u := fun a ha ↦ by
        rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
        exact (mem_map_sliceEmb.mp (hS hp)).2
      have hTsub : T.image Prod.snd ⊆ P w := fun b hb ↦ by
        rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
        exact (mem_map_sliceEmb.mp (hT hp)).2
      have hS_eq := map_sliceEmb_image_snd hS
      have hT_eq := map_sliceEmb_image_snd hT
      have hS_card : #(S.image Prod.snd) = #S := by rw [← Finset.card_map (sliceEmb u), hS_eq]
      have hT_card : #(T.image Prod.snd) = #T := by rw [← Finset.card_map (sliceEmb w), hT_eq]
      have hQu : (0 : ℝ) < #(Q u) := by simp [Q, (hPne u).card_pos]
      have hQw : (0 : ℝ) < #(Q w) := by simp [Q, (hPne w).card_pos]
      have hS_ne : (S.image Prod.snd).Nonempty := by
        rw [← Finset.card_pos, hS_card, ← Nat.cast_pos (α := ℝ)]
        exact (mul_pos hQu hGu.pos).trans_le hs
      have hT_ne : (T.image Prod.snd).Nonempty := by
        rw [← Finset.card_pos, hT_card, ← Nat.cast_pos (α := ℝ)]
        exact (mul_pos hQw hGu.pos).trans_le ht
      have hdens1 : (K.edgeDensity S T : ℝ) =
          G.patternDensity (H.Adj u w) (S.image Prod.snd) (T.image Prod.snd) := by
        have h := auxInducedGraph_edgeDensity H G huw hS_ne hT_ne; rwa [hS_eq, hT_eq] at h
      have hdens2 : (K.edgeDensity (Q u) (Q w) : ℝ) =
          G.patternDensity (H.Adj u w) (P u) (P w) :=
        auxInducedGraph_edgeDensity H G huw (hPne u) (hPne w)
      rw [hdens1, hdens2, G.abs_patternDensity_sub (H.Adj u w)]
      exact hGu hSsub hTsub (by rwa [hS_card, ← Finset.card_map (sliceEmb u)])
        (by rwa [hT_card, ← Finset.card_map (sliceEmb w)])
    -- Step 3: Apply the non-induced multipartite counting lemma to `⊤` in `(K, Q)`.
    have hmain := (⊤ : SimpleGraph U).abs_partiteCopyCount_sub_le_of_isUniform K Q hQ_unif
    have hprod_Q : (∏ u : U, (#(Q u) : ℝ)) = ∏ u : U, (#(P u) : ℝ) :=
      Finset.prod_congr rfl fun u _ ↦ by simp [Q]
    have hprod_dens : ∏ e ∈ (⊤ : SimpleGraph U).edgeFinset, K.pairEdgeDensity Q e =
        ∏ e ∈ (⊤ : SimpleGraph U).edgeFinset, pairPatternDensity G H P e := by
      refine Finset.prod_congr rfl fun e he ↦ ?_
      induction e using Sym2.ind with | _ u w =>
        rw [pairEdgeDensity_mk, pairPatternDensity_mk]
        exact auxInducedGraph_edgeDensity H G ((⊤ : SimpleGraph U).ne_of_adj (mem_edgeFinset.mp he))
          (hPne u) (hPne w)
    rwa [← hcnt_eq, hprod_Q, hprod_dens, card_edgeFinset_top_eq_card_choose_two] at hmain

end InducedPartiteCounting

/-- **Uniform `ε`-`δ` form of induced multipartite counting**: for every `δ > 0`, there exists
`ε ∈ (0, 1 / 2]` depending only on `U` and `δ` such that pairwise `ε`-uniformity of `P` in `G`
bounds the induced multipartite copy discrepancy by `δ * ∏ u, |P u|`. -/
theorem exists_eps_abs_inducedPartiteCopyCount_sub_le.{u, v} {U : Type u} [Fintype U]
    [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj] {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ {V : Type v} (G : SimpleGraph V) [DecidableRel G.Adj] (P : U → Finset V),
        (∀ u w : U, u ≠ w → G.IsUniform ε (P u) (P w)) →
        |(inducedPartiteCopyCount H G P : ℝ) -
          (∏ u : U, (#(P u) : ℝ)) *
            ∏ e ∈ (⊤ : SimpleGraph U).edgeFinset, pairPatternDensity G H P e| ≤
          δ * ∏ u : U, (#(P u) : ℝ) := by
  refine ⟨min (1 / 2) (δ / (((Fintype.card U).choose 2 : ℝ) + 1)),
    lt_min (by norm_num) (div_pos hδ (by positivity)), min_le_left _ _, fun G _ P hreg ↦ ?_⟩
  have h1 := abs_inducedPartiteCopyCount_sub_le_of_isUniform H G P hreg
  have hdiv : ((Fintype.card U).choose 2 : ℝ) / (((Fintype.card U).choose 2 : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith)
  have hcoeff : ((Fintype.card U).choose 2 : ℝ) *
      min (1 / 2) (δ / (((Fintype.card U).choose 2 : ℝ) + 1)) ≤ δ :=
    calc _ ≤ ((Fintype.card U).choose 2 : ℝ) * (δ / (((Fintype.card U).choose 2 : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
      _ = (((Fintype.card U).choose 2 : ℝ) / (((Fintype.card U).choose 2 : ℝ) + 1)) * δ := by ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hdiv hδ.le
      _ = δ := one_mul δ
  exact h1.trans (mul_le_mul_of_nonneg_right hcoeff
    (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _))

example :
    let P : Finpartition (univ : Finset (Fin 4)) := ⊥
    |TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 4)) -
        regularityHomEstimate (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 4)) P| ≤
      5 * (#((⊤ : SimpleGraph (Fin 2)).edgeFinset) : ℝ) * (1 / 4 : ℝ) +
        ((Fintype.card (Fin 2)).choose 2 : ℝ) * ((1 : ℕ) : ℝ) / (Fintype.card (Fin 4) : ℝ) ∧
    |(inducedPartiteCopyCount (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 4))
          (fun i : Fin 2 ↦ if i = 0 then {0} else {1}) : ℝ) -
        (∏ u : Fin 2, (#(if u = 0 then ({0} : Finset (Fin 4)) else {1}) : ℝ)) *
          ∏ e ∈ (⊤ : SimpleGraph (Fin 2)).edgeFinset,
            pairPatternDensity (⊤ : SimpleGraph (Fin 4)) (⊤ : SimpleGraph (Fin 2))
              (fun i : Fin 2 ↦ if i = 0 then {0} else {1}) e| ≤
      ((Fintype.card (Fin 2)).choose 2 : ℝ) * (1 / 4 : ℝ) *
        ∏ u : Fin 2, (#(if u = 0 then ({0} : Finset (Fin 4)) else {1}) : ℝ) := by
  intro P
  refine ⟨?_, ?_⟩
  · refine abs_homDensityFin_sub_regularityHomEstimate_le (ε := (1 / 4 : ℝ)) (m := 1)
      (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 4)) P (by norm_num) ?_
      (Finpartition.bot_isUniform _ (by norm_num)) ?_
    · rw [Finpartition.isEquipartition_iff_card_parts_eq_average]
      intro A hA
      simp only [P, Finpartition.parts_bot, Finset.mem_map, Finset.mem_univ,
        Function.Embedding.coeFn_mk, true_and] at hA
      rcases hA with ⟨_, rfl⟩
      simp [P]
    · intro A hA
      simp only [P, Finpartition.parts_bot, Finset.mem_map, Finset.mem_univ,
        Function.Embedding.coeFn_mk, true_and] at hA
      rcases hA with ⟨_, rfl⟩
      simp
  · refine abs_inducedPartiteCopyCount_sub_le_of_isUniform (⊤ : SimpleGraph (Fin 2))
      (⊤ : SimpleGraph (Fin 4)) (fun i : Fin 2 ↦ if i = 0 then {0} else {1}) fun u w huw ↦ ?_
    fin_cases u <;> fin_cases w <;> simp [isUniform_singleton] at huw ⊢

end PaperLib.SimpleGraph
