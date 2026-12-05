module

public import PaperLib.RingTheory.StanleyReisner.MultidegreeDuality

import PaperLib.RingTheory.GradedResolution.MinimalResolution

/-!
# Hochster's Formula for Graded Betti Numbers of Stanley–Reisner Face Rings and Edge Rings

Over a field `k` and a finite vertex type `V`, this module proves **Hochster's formula** under
standard Lean axioms, expressing the graded Betti numbers `TauCeti.polyBetti` of any
Stanley–Reisner face ring `K.StanleyReisnerRing k = MvPolynomial V k ⧸ K.stanleyReisnerIdeal k`,
any Stanley–Reisner ideal `K.stanleyReisnerIdeal k`, any graph edge ring `G.EdgeRing k`, and any
graph edge ideal `G.edgeIdeal k` as sums of order-free reduced simplicial Betti numbers
`AbstractSimplicialComplex.orderFreeReducedBetti` of vertex-restricted subcomplexes `K.restrict ↑W`
and induced-subgraph independence complexes `(G.induce ↑W).indepComplex`, together with extremal
vanishing bounds and concrete `Fin 3` witnesses over `ℚ`.

1. **Order-free Hochster formulas for Stanley–Reisner face rings and ideals**:
   `AbstractSimplicialComplex.polyBetti_stanleyReisnerQuotientObj_zero`,
   `AbstractSimplicialComplex.polyBetti_stanleyReisnerQuotientObj_succ`,
   `AbstractSimplicialComplex.polyBetti_stanleyReisnerQuotientObj`,
   `AbstractSimplicialComplex.polyBetti_stanleyReisnerQuotientObj_eq_zero_of_lt_or_le`,
   `AbstractSimplicialComplex.polyBetti_stanleyReisnerQuotientObj_eq_zero_of_gt_card`, and
   `AbstractSimplicialComplex.polyBetti_stanleyReisnerIdealObj`.
2. **Hochster's formula for graph edge rings and edge ideals**:
   `SimpleGraph.polyBetti_edgeRingObj_zero`, `SimpleGraph.polyBetti_edgeRingObj_succ`,
   `SimpleGraph.polyBetti_edgeRingObj`, and `SimpleGraph.polyBetti_edgeIdealObj`.
3. **Concrete `Fin 3` witnesses over `ℚ`**:
   `AbstractSimplicialComplex.witness_hochster_simplexBoundary_finThree_rat` (hollow triangle
   `standardSuccSimplexBoundary 1`) and `SimpleGraph.witness_hochster_edgeRing_top_finThree_rat`
   (complete graph `⊤ : SimpleGraph (Fin 3)`).

## Main declarations

* `AbstractSimplicialComplex.polyBetti_stanleyReisnerQuotientObj_zero`,
  `AbstractSimplicialComplex.polyBetti_stanleyReisnerQuotientObj_succ`,
  `AbstractSimplicialComplex.polyBetti_stanleyReisnerQuotientObj`,
  `AbstractSimplicialComplex.polyBetti_stanleyReisnerQuotientObj_eq_zero_of_lt_or_le`,
  `AbstractSimplicialComplex.polyBetti_stanleyReisnerQuotientObj_eq_zero_of_gt_card`,
  `AbstractSimplicialComplex.polyBetti_stanleyReisnerIdealObj`.
* `SimpleGraph.polyBetti_edgeRingObj_zero`, `SimpleGraph.polyBetti_edgeRingObj_succ`,
  `SimpleGraph.polyBetti_edgeRingObj`, `SimpleGraph.polyBetti_edgeIdealObj`.
* `AbstractSimplicialComplex.witness_hochster_simplexBoundary_finThree_rat`,
  `SimpleGraph.witness_hochster_edgeRing_top_finThree_rat`.
-/

@[expose] public section

open CategoryTheory TauCeti
open scoped BigOperators DirectSum

/-! ### 1. Order-free Hochster formulas for Stanley–Reisner face rings and ideals -/

namespace AbstractSimplicialComplex
section HochsterTheorems
universe u
variable (V k : Type u) [Field k] [Finite V]
attribute [local instance] TauCeti.mvPolynomialGradedAlgebra
/-- Degree-zero graded Betti numbers of `K.stanleyReisnerQuotientObj V k`: `1` at internal degree
`j = 0` and `0` for all `j ≠ 0`. -/
theorem polyBetti_stanleyReisnerQuotientObj_zero (K : AbstractSimplicialComplex V) (j : ℤ) :
    TauCeti.polyBetti (K.stanleyReisnerQuotientObj V k) 0 j = if j = 0 then 1 else 0 := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  rw [MvPolynomial.polyBetti_eq_finrank_koszulDegreeHomology]
  rcases lt_or_ge j 0 with hneg | hnonneg
  · rw [ite_eq_right hneg.ne]
    have : Subsingleton (MvPolynomial.koszulDegreeHomology (K.stanleyReisnerQuotientObj V k) j 0) :=
      MvPolynomial.subsingleton_koszulDegreeHomology_of_piece_eq_bot
        (polyBetti_sr_neg_piece_eq_bot (V := V) (k := k) K (by omega))
    exact Module.finrank_zero_of_subsingleton
  · lift j to ℕ using hnonneg
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [Nat.cast_zero, ↓reduceIte]
      obtain ⟨eH⟩ := nonempty_srMultidegreeHomologyEquiv (V := V) (k := k) K 0 0
      have huniq_α : ∀ α : {α : V →₀ ℕ // α.degree = 0}, α = ⟨0, rfl⟩ := fun α ↦ Subtype.ext <| by
        ext v; by_cases hv : v ∈ α.1.support
        · exact Finset.sum_eq_zero_iff.mp α.2 v hv
        · exact Finsupp.notMem_support_iff.mp hv
      have hempty_1 : IsEmpty
          (MvPolynomial.KoszulSubsetIdx (0 : V →₀ ℕ).support (srSubsetPred K 0) 1) := ⟨fun s ↦ by
        have hc := Finset.card_le_card s.2.1
        rw [Set.powersetCard.mem_iff.mp s.1.prop, Finsupp.support_zero, Finset.card_empty] at hc
        omega⟩
      have hrange0 :
          LinearMap.range
            (MvPolynomial.koszulSubsetBoundary k (0 : V →₀ ℕ).support
              (srSubsetPred_upward K 0) 0) = ⊥ := by
        rw [eq_bot_iff]; rintro _ ⟨g, rfl⟩
        rw [Subsingleton.elim g 0, map_zero]; exact Submodule.zero_mem _
      let e0 : MvPolynomial.KoszulSubsetHomology k (0 : V →₀ ℕ).support (srSubsetPred_upward K 0) 0
          ≃ₗ[k] k :=
        (MvPolynomial.kerZeroQuotientEquiv _).trans <|
          (Submodule.quotEquivOfEqBot _ hrange0).trans <|
          { toFun := fun f ↦ f ⟨⟨∅, Set.powersetCard.mem_iff.mpr Finset.card_empty⟩,
              by simp, by
                change ((0 - MvPolynomial.koszulMultidegreeIndicator (∅ : Finset V)).support :
                  Set V) ∈ K.faceIdeal
                rw [MvPolynomial.koszulMultidegreeIndicator_def, Finset.sum_empty, tsub_zero,
                  Finsupp.support_zero, Finset.coe_empty]
                exact PreAbstractSimplicialComplex.empty_mem_faceIdeal
                  K.toPreAbstractSimplicialComplex⟩
            invFun := fun r _ ↦ r
            left_inv := fun f ↦ funext fun t ↦ congrArg f (Subtype.ext (Subtype.ext
              (Finset.card_eq_zero.mp (Set.powersetCard.mem_iff.mp t.1.prop)).symm))
            right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      let ePi : (∀ α : {α : V →₀ ℕ // α.degree = 0},
          MvPolynomial.KoszulSubsetHomology k α.1.support (srSubsetPred_upward K α.1) 0) ≃ₗ[k]
          MvPolynomial.KoszulSubsetHomology k (0 : V →₀ ℕ).support (srSubsetPred_upward K 0) 0 :=
        { toFun := fun g ↦ g ⟨0, rfl⟩, invFun := fun x α ↦ huniq_α α ▸ x
          left_inv := fun g ↦ funext fun α ↦ by cases huniq_α α; rfl
          right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      exact (eH.trans (ePi.trans e0)).finrank_eq.trans (Module.finrank_self k)
    · rw [ite_eq_right (Nat.cast_ne_zero.mpr hj0)]
      rcases eq_or_ne j 1 with rfl | hj1
      · exact finrank_koszulDegreeHomology_sr_one (V := V) (k := k) K 0
      · rw [finrank_koszulDegreeHomology_sr_of_two_le (V := V) (k := k) K (by omega) 0]; simp

/-- **Hochster's formula in positive homological degrees (`i + 1`)**: for any abstract simplicial
complex `K` on a finite vertex type `V`, field `k`, `i : ℕ`, and `j : ℤ`,
`polyBetti (K.stanleyReisnerQuotientObj V k) (i + 1) j` vanishes unless `i + 2 ≤ j`, in which case
it equals `∑ W ∈ powersetCard V j.toNat, (K.restrict ↑W).orderFreeReducedBetti k (j.toNat - i - 2)`.
-/
theorem polyBetti_stanleyReisnerQuotientObj_succ (K : AbstractSimplicialComplex V)
    (i : ℕ) (j : ℤ) :
    TauCeti.polyBetti (K.stanleyReisnerQuotientObj V k) (i + 1) j =
      if (i + 2 : ℤ) ≤ j then
        let _ : Fintype V := Fintype.ofFinite V
        ∑ W : Set.powersetCard V j.toNat,
          PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
            (K.restrict (W.val : Set V)) k (j.toNat - i - 2)
      else 0 := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  rw [MvPolynomial.polyBetti_eq_finrank_koszulDegreeHomology]
  rcases lt_or_ge j 0 with hneg | hnonneg
  · rw [ite_eq_right (by omega)]
    have : Subsingleton
        (MvPolynomial.koszulDegreeHomology (K.stanleyReisnerQuotientObj V k) j (i + 1)) :=
      MvPolynomial.subsingleton_koszulDegreeHomology_of_piece_eq_bot
        (polyBetti_sr_neg_piece_eq_bot (V := V) (k := k) K (by omega))
    exact Module.finrank_zero_of_subsingleton
  · lift j to ℕ using hnonneg; rw [Int.toNat_natCast]
    rcases lt_or_ge j 2 with hj2 | hj2
    · rw [ite_eq_right (by omega)]
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · have : Subsingleton (MvPolynomial.koszulDegreeHomology
            (K.stanleyReisnerQuotientObj V k) ((0 : ℕ) : ℤ) (i + 1)) :=
          MvPolynomial.subsingleton_koszulDegreeHomology_of_piece_eq_bot
            (polyBetti_sr_neg_piece_eq_bot (V := V) (k := k) K (by omega))
        exact Module.finrank_zero_of_subsingleton
      · simpa using finrank_koszulDegreeHomology_sr_one (V := V) (k := k) K (i + 1)
    · rw [finrank_koszulDegreeHomology_sr_of_two_le (V := V) (k := k) K hj2 (i + 1)]
      by_cases hij : (i + 2 : ℤ) ≤ (j : ℤ)
      · rw [ite_eq_left hij, ite_eq_left ⟨by omega, by omega⟩]
        exact Finset.sum_congr rfl fun W _ ↦ by congr 1
      · rw [ite_eq_right hij, ite_eq_right (by omega)]

/-- **Unified Hochster's formula** for all homological degrees `i : ℕ` and internal degrees `j : ℤ`
of the Stanley–Reisner face ring `K.stanleyReisnerQuotientObj V k`. -/
theorem polyBetti_stanleyReisnerQuotientObj (K : AbstractSimplicialComplex V) (i : ℕ) (j : ℤ) :
    TauCeti.polyBetti (K.stanleyReisnerQuotientObj V k) i j =
      if i = 0 then (if j = 0 then 1 else 0)
      else if (i + 1 : ℤ) ≤ j then
        let _ : Fintype V := Fintype.ofFinite V
        ∑ W : Set.powersetCard V j.toNat,
          PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
            (K.restrict (W.val : Set V)) k (j.toNat - i - 1)
      else 0 := by
  let _ : Fintype V := Fintype.ofFinite V
  cases i with
  | zero => simp [polyBetti_stanleyReisnerQuotientObj_zero]
  | succ m =>
      rw [polyBetti_stanleyReisnerQuotientObj_succ]
      simp only [Nat.succ_ne_zero, ↓reduceIte, show ((m + 1 : ℕ) + 1 : ℤ) = (m + 2 : ℤ) by omega]
      split_ifs with hm
      · exact Finset.sum_congr rfl fun W _ ↦ by congr 1
      · rfl

/-- In every positive homological degree `i ≥ 1`, `polyBetti (K.stanleyReisnerQuotientObj V k) i j`
vanishes whenever `j ≤ i` (since `K` contains all singleton vertices `{v}`). -/
theorem polyBetti_stanleyReisnerQuotientObj_eq_zero_of_lt_or_le
    (K : AbstractSimplicialComplex V) {i : ℕ} (hi : 1 ≤ i) {j : ℤ} (hj : j ≤ i) :
    TauCeti.polyBetti (K.stanleyReisnerQuotientObj V k) i j = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  rw [polyBetti_stanleyReisnerQuotientObj_succ, ite_eq_right (by omega)]

/-- Graded Betti numbers of `K.stanleyReisnerQuotientObj V k` vanish in internal degrees
`j > Nat.card V`. -/
theorem polyBetti_stanleyReisnerQuotientObj_eq_zero_of_gt_card
    (K : AbstractSimplicialComplex V) (i : ℕ) {j : ℤ} (hj : (Nat.card V : ℤ) < j) :
    TauCeti.polyBetti (K.stanleyReisnerQuotientObj V k) i j = 0 := by
  let _ : Fintype V := Fintype.ofFinite V; rw [polyBetti_stanleyReisnerQuotientObj]
  split_ifs with hi0 hj0 hij
  · omega
  · rfl
  · have hempty : IsEmpty (Set.powersetCard V j.toNat) := ⟨fun W ↦ by
      have hc := W.val.card_le_univ
      rw [Set.powersetCard.mem_iff.mp W.prop, ← Nat.card_eq_fintype_card] at hc; omega⟩
    simp
  · rfl

/-- **Hochster's formula for a Stanley–Reisner ideal**: for any abstract simplicial complex `K` on a
finite vertex type `V`, field `k`, `i : ℕ`, and `j : ℤ`,
`polyBetti (K.stanleyReisnerIdealObj V k) i j` sums `(K.restrict ↑W).orderFreeReducedBetti k
(j.toNat - i - 2)` over `W ∈ powersetCard V j.toNat` when `i + 2 ≤ j` (and vanishes otherwise). -/
theorem polyBetti_stanleyReisnerIdealObj (K : AbstractSimplicialComplex V) (i : ℕ) (j : ℤ) :
    TauCeti.polyBetti (K.stanleyReisnerIdealObj V k) i j =
      if (i + 2 : ℤ) ≤ j then
        let _ : Fintype V := Fintype.ofFinite V
        ∑ W : Set.powersetCard V j.toNat,
          PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
            (K.restrict (W.val : Set V)) k (j.toNat - i - 2)
      else 0 := by
  rw [stanleyReisnerIdealObj_def,
    TauCeti.polyBetti_ofIdealObj_eq_succ_quotient
      (K.isHomogeneous_stanleyReisnerIdeal_mvPolynomialGrade V k)
      (K.stanleyReisnerIdeal_ne_top V k) i j,
    ← stanleyReisnerQuotientObj_def, polyBetti_stanleyReisnerQuotientObj_succ]
end HochsterTheorems
end AbstractSimplicialComplex

/-! ### 2. Hochster's formula for graph edge rings and edge ideals -/

namespace SimpleGraph
section EdgeHochster
universe u
variable (V k : Type u) [Field k] [Finite V]
attribute [local instance] TauCeti.mvPolynomialGradedAlgebra
/-- Degree-zero graded Betti numbers of the graph edge ring `G.edgeRingObj V k`. -/
theorem polyBetti_edgeRingObj_zero (G : SimpleGraph V) (j : ℤ) :
    TauCeti.polyBetti (G.edgeRingObj V k) 0 j = if j = 0 then 1 else 0 := by
  rw [TauCeti.polyBetti_of_iso (G.edgeRingObjIsoStanleyReisner V k),
    G.indepComplex.polyBetti_stanleyReisnerQuotientObj_zero V k j]

/-- **Hochster's formula for graph edge rings in positive homological degrees (`i + 1`)**: expresses
`polyBetti (G.edgeRingObj V k) (i + 1) j` via reduced Betti numbers of induced-subgraph independence
complexes `(G.induce ↑W).indepComplex`. -/
theorem polyBetti_edgeRingObj_succ (G : SimpleGraph V) (i : ℕ) (j : ℤ) :
    TauCeti.polyBetti (G.edgeRingObj V k) (i + 1) j =
      if (i + 2 : ℤ) ≤ j then
        let _ : Fintype V := Fintype.ofFinite V
        ∑ W : Set.powersetCard V j.toNat,
          PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
            (G.induce (W.val : Set V)).indepComplex k (j.toNat - i - 2)
      else 0 := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [TauCeti.polyBetti_of_iso (G.edgeRingObjIsoStanleyReisner V k),
    G.indepComplex.polyBetti_stanleyReisnerQuotientObj_succ V k i j]
  split_ifs with hij
  · exact Finset.sum_congr rfl fun W _ ↦ by rw [G.restrict_indepComplex]
  · rfl

/-- **Unified Hochster's formula for graph edge rings** across all `i : ℕ` and `j : ℤ`. -/
theorem polyBetti_edgeRingObj (G : SimpleGraph V) (i : ℕ) (j : ℤ) :
    TauCeti.polyBetti (G.edgeRingObj V k) i j =
      if i = 0 then (if j = 0 then 1 else 0)
      else if (i + 1 : ℤ) ≤ j then
        let _ : Fintype V := Fintype.ofFinite V
        ∑ W : Set.powersetCard V j.toNat,
          PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
            (G.induce (W.val : Set V)).indepComplex k (j.toNat - i - 1)
      else 0 := by
  let _ : Fintype V := Fintype.ofFinite V
  cases i with
  | zero => simp [polyBetti_edgeRingObj_zero]
  | succ m =>
      rw [polyBetti_edgeRingObj_succ]
      simp only [Nat.succ_ne_zero, ↓reduceIte, show ((m + 1 : ℕ) + 1 : ℤ) = (m + 2 : ℤ) by omega]
      split_ifs with hm
      · exact Finset.sum_congr rfl fun W _ ↦ by congr 1
      · rfl

/-- **Hochster's formula for a graph edge ideal `G.edgeIdealObj V k`** in terms of reduced Betti
numbers of induced-subgraph independence complexes `(G.induce ↑W).indepComplex`. -/
theorem polyBetti_edgeIdealObj (G : SimpleGraph V) (i : ℕ) (j : ℤ) :
    TauCeti.polyBetti (G.edgeIdealObj V k) i j =
      if (i + 2 : ℤ) ≤ j then
        let _ : Fintype V := Fintype.ofFinite V
        ∑ W : Set.powersetCard V j.toNat,
          PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
            (G.induce (W.val : Set V)).indepComplex k (j.toNat - i - 2)
      else 0 := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [TauCeti.polyBetti_of_iso (G.edgeIdealObjIsoStanleyReisner V k),
    G.indepComplex.polyBetti_stanleyReisnerIdealObj V k i j]
  split_ifs with hij
  · exact Finset.sum_congr rfl fun W _ ↦ by rw [G.restrict_indepComplex]
  · rfl
end EdgeHochster
end SimpleGraph

/-! ### 3. Concrete `Fin 3` witnesses over `ℚ` -/

namespace AbstractSimplicialComplex
section ConcreteWitnesses
/-- Concrete `Fin 3` witness over `ℚ`: for the hollow triangle `standardSuccSimplexBoundary 1` on
`Fin 3`, Hochster's formula gives `β_{1, 3} = 1`, `β_{1, 2} = 0`, and `β_{2, 3} = 0`. -/
theorem witness_hochster_simplexBoundary_finThree_rat :
    TauCeti.polyBetti ((standardSuccSimplexBoundary 1).stanleyReisnerQuotientObj (Fin 3) ℚ) 1 3 =
        1 ∧
      TauCeti.polyBetti
          ((standardSuccSimplexBoundary 1).stanleyReisnerQuotientObj (Fin 3) ℚ) 1 2 = 0 ∧
      TauCeti.polyBetti
          ((standardSuccSimplexBoundary 1).stanleyReisnerQuotientObj (Fin 3) ℚ) 2 3 = 0 := by
  classical
  let K := standardSuccSimplexBoundary 1
  have huniq3 : ∀ W : Set.powersetCard (Fin 3) 3,
      W = ⟨Finset.univ, Set.powersetCard.mem_iff.mpr (Fintype.card_fin 3)⟩ := fun W ↦ by
    apply Subtype.ext
    exact Finset.eq_univ_of_card W.val ((Set.powersetCard.mem_iff.mp W.prop).trans
      (Fintype.card_fin 3).symm)
  let W₃ : Set.powersetCard (Fin 3) 3 :=
    ⟨Finset.univ, Set.powersetCard.mem_iff.mpr (Fintype.card_fin 3)⟩
  let eUniv : (W₃.val : Set (Fin 3)) ≃ Fin 3 :=
    { toFun := Subtype.val, invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have heUniv : ∀ σ : Finset (W₃.val : Set (Fin 3)),
      σ.map eUniv.toEmbedding ∈ K ↔ σ ∈ K.restrict (W₃.val : Set (Fin 3)) := fun σ ↦ by
    rw [K.mem_restrict_iff]
    convert Iff.rfl
    ext x
    simp only [Nat.reduceAdd, Set.powersetCard.coe_coe, SetLike.coe_sort_coe, Finset.mem_image,
      Subtype.exists, exists_and_right, exists_eq_right, Finset.mem_map_equiv]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Finset.mem_univ x, h⟩⟩
  have h13 : TauCeti.polyBetti (K.stanleyReisnerQuotientObj (Fin 3) ℚ) 1 3 = 1 := by
    rw [K.polyBetti_stanleyReisnerQuotientObj_succ (Fin 3) ℚ 0 3,
      ite_eq_left (by omega : ((0 : ℕ) + 2 : ℤ) ≤ 3),
      show (3 : ℤ).toNat = 3 from rfl, show 3 - 0 - 2 = 1 from rfl]
    dsimp only
    convert
      (PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_standardSuccSimplexBoundary_one_one
        ℚ) using 1
    rw [← PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_of_equiv eUniv heUniv ℚ 1]
    have hsum1 : ∀ (inst : Fintype (Set.powersetCard (Fin 3) 3)),
        @Finset.sum (Set.powersetCard (Fin 3) 3) ℕ _ (@Finset.univ _ inst)
          (fun W ↦ PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
            (K.restrict (W.val : Set (Fin 3))) ℚ 1) =
          PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
            (K.restrict (W₃.val : Set (Fin 3))) ℚ 1 := fun inst ↦
      Finset.sum_eq_single_of_mem W₃ (@Finset.mem_univ _ inst W₃) fun W _ hne ↦
        absurd (huniq3 W) hne
    exact hsum1 _
  have h23 : TauCeti.polyBetti (K.stanleyReisnerQuotientObj (Fin 3) ℚ) 2 3 = 0 := by
    rw [K.polyBetti_stanleyReisnerQuotientObj_succ (Fin 3) ℚ 1 3,
      ite_eq_left (by omega : ((1 : ℕ) + 2 : ℤ) ≤ 3),
      show (3 : ℤ).toNat = 3 from rfl, show 3 - 1 - 2 = 0 from rfl]
    dsimp only
    convert
      (PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_standardSuccSimplexBoundary_one_zero
        ℚ) using 1
    rw [← PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_of_equiv eUniv heUniv ℚ 0]
    have hsum1 : ∀ (inst : Fintype (Set.powersetCard (Fin 3) 3)),
        @Finset.sum (Set.powersetCard (Fin 3) 3) ℕ _ (@Finset.univ _ inst)
          (fun W ↦ PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
            (K.restrict (W.val : Set (Fin 3))) ℚ 0) =
          PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
            (K.restrict (W₃.val : Set (Fin 3))) ℚ 0 := fun inst ↦
      Finset.sum_eq_single_of_mem W₃ (@Finset.mem_univ _ inst W₃) fun W _ hne ↦
        absurd (huniq3 W) hne
    exact hsum1 _
  have h12 : TauCeti.polyBetti (K.stanleyReisnerQuotientObj (Fin 3) ℚ) 1 2 = 0 := by
    rw [K.polyBetti_stanleyReisnerQuotientObj_succ (Fin 3) ℚ 0 2,
      ite_eq_left (by omega : ((0 : ℕ) + 2 : ℤ) ≤ 2),
      show (2 : ℤ).toNat = 2 from rfl, show 2 - 0 - 2 = 0 from rfl]
    refine Finset.sum_eq_zero fun W _ ↦ ?_
    have hWcard : W.val.card = 2 := Set.powersetCard.mem_iff.mp W.prop
    have hWne : W.val.Nonempty := Finset.card_pos.mp (by omega)
    let v₀ : (W.val : Set (Fin 3)) := ⟨hWne.choose, hWne.choose_spec⟩
    refine PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_zero_of_cone
      (K.restrict (W.val : Set (Fin 3))) ℚ (v₀ := v₀) (fun σ hσ ↦ ?_) 0
    rw [K.mem_restrict_iff] at hσ ⊢
    have hsub : (insert v₀ σ).image Subtype.val ⊆ W.val := by
      rintro x hx; obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hx; exact w.2
    have hlt3 : ((insert v₀ σ).image Subtype.val).card < 3 := by
      calc ((insert v₀ σ).image Subtype.val).card ≤ W.val.card := Finset.card_le_card hsub
        _ = 2 := hWcard
        _ < 3 := by omega
    exact mem_standardSuccSimplexBoundary_iff.mpr ⟨by simp,
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ by
        have hcard_eq := congrArg Finset.card h
        rw [Finset.card_univ, Fintype.card_fin] at hcard_eq
        have hlt3' : (@Finset.image _ (Fin (1 + 2)) (Classical.decEq _)
            Subtype.val (insert v₀ σ)).card < 3 := by
          convert hlt3
        omega⟩⟩
  exact ⟨h13, h12, h23⟩
end ConcreteWitnesses
end AbstractSimplicialComplex
namespace SimpleGraph
section ConcreteWitnesses
/-- Concrete `Fin 3` edge-ring witness over `ℚ`: for the complete graph `⊤` ($K_3$) on `Fin 3`
(whose edge ideal is `(X₀ X₁, X₀ X₂, X₁ X₂)`), Hochster's formula evaluates
`β_{1, 2}(ℚ[K_3]_{\mathrm{edge}}) = 3` and `β_{1, 3}(ℚ[K_3]_{\mathrm{edge}}) = 0`. -/
theorem witness_hochster_edgeRing_top_finThree_rat :
    TauCeti.polyBetti ((⊤ : SimpleGraph (Fin 3)).edgeRingObj (Fin 3) ℚ) 1 2 = 3 ∧
      TauCeti.polyBetti ((⊤ : SimpleGraph (Fin 3)).edgeRingObj (Fin 3) ℚ) 1 3 = 0 := by
  let G : SimpleGraph (Fin 3) := ⊤
  have hind_top : ∀ S : Set (Fin 3), G.induce S = ⊤ := fun S ↦ by
    ext ⟨u, _⟩ ⟨v, _⟩; simp [G]
  have h12 : TauCeti.polyBetti (G.edgeRingObj (Fin 3) ℚ) 1 2 = 3 := by
    rw [G.polyBetti_edgeRingObj_succ (Fin 3) ℚ 0 2,
      ite_eq_left (by omega : ((0 : ℕ) + 2 : ℤ) ≤ 2),
      show (2 : ℤ).toNat = 2 from rfl, show 2 - 0 - 2 = 0 from rfl]
    dsimp only
    have hval : ∀ W : Set.powersetCard (Fin 3) 2,
        PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
          (G.induce (W.val : Set (Fin 3))).indepComplex ℚ 0 = 1 := fun W ↦ by
      rw [hind_top]
      have hWcard : Fintype.card (W.val : Set (Fin 3)) = 2 :=
        (Fintype.card_coe W.val).trans (Set.powersetCard.mem_iff.mp W.prop)
      let eW : (W.val : Set (Fin 3)) ≃ Fin 2 := Fintype.equivFinOfCardEq hWcard
      have heW : ∀ σ : Finset (W.val : Set (Fin 3)),
          σ.map eW.toEmbedding ∈ (⊤ : SimpleGraph (Fin 2)).indepComplex ↔
            σ ∈ (⊤ : SimpleGraph (W.val : Set (Fin 3))).indepComplex := fun σ ↦ by
        simp only [indepComplex_top, TauCeti.AbstractSimplicialComplex.mem_bot]
        refine ⟨fun ⟨v, hv⟩ ↦ ⟨eW.symm v, Finset.map_injective eW.toEmbedding ?_⟩,
          fun ⟨w, hw⟩ ↦ ⟨eW w, by rw [hw, Finset.map_singleton]; rfl⟩⟩
        rw [hv, Finset.map_singleton]; simp
      rw [PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_of_equiv eW heW ℚ 0]
      exact PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_indepComplex_top_fin_two_zero ℚ
    have hsum1 : ∀ (inst : Fintype (Set.powersetCard (Fin 3) 2)),
        @Finset.sum (Set.powersetCard (Fin 3) 2) ℕ _ (@Finset.univ _ inst)
          (fun W ↦ PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
            (G.induce (W.val : Set (Fin 3))).indepComplex ℚ 0) =
        3 := fun inst ↦ by
      convert (show Fintype.card ((Finset.univ : Finset (Fin 3)).powersetCard 2) = 3 by
        rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]; decide) using 1
      have h1 : @Finset.sum (Set.powersetCard (Fin 3) 2) ℕ _ (@Finset.univ _ inst)
          (fun W ↦ PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
            (G.induce (W.val : Set (Fin 3))).indepComplex ℚ 0) =
          @Finset.sum (Set.powersetCard (Fin 3) 2) ℕ _ (@Finset.univ _ inst) (fun _ ↦ 1) :=
        Finset.sum_congr rfl fun W _ ↦ hval W
      rw [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      let eP : Set.powersetCard (Fin 3) 2 ≃ (Finset.univ : Finset (Fin 3)).powersetCard 2 :=
        { toFun := fun W ↦ ⟨W.val, Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, Set.powersetCard.mem_iff.mp W.prop⟩⟩
          invFun := fun W ↦ ⟨W.val, Set.powersetCard.mem_iff.mpr
            (Finset.mem_powersetCard.mp W.prop).2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      exact @Fintype.card_congr _ _ inst _ eP
    exact hsum1 _
  have h13 : TauCeti.polyBetti (G.edgeRingObj (Fin 3) ℚ) 1 3 = 0 := by
    rw [G.polyBetti_edgeRingObj_succ (Fin 3) ℚ 0 3,
      ite_eq_left (by omega : ((0 : ℕ) + 2 : ℤ) ≤ 3),
      show (3 : ℤ).toNat = 3 from rfl, show 3 - 0 - 2 = 1 from rfl]
    refine Finset.sum_eq_zero fun W _ ↦ ?_
    rw [hind_top, indepComplex_top,
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber,
      PaperLib.AbstractSimplicialComplex.reducedBettiNumber_succ]
    let _ : LinearOrder (W.val : Set (Fin 3)) := inferInstance
    have hempty : IsEmpty
        ((⊥ : AbstractSimplicialComplex (W.val : Set (Fin 3))).RealizationCell 1) :=
      ⟨fun c ↦ by
        obtain ⟨w, hw⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp c.1.2
        have hc := c.2; rw [hw, Finset.card_singleton] at hc; omega⟩
    rw [AbstractSimplicialComplex.bettiNumber_def]
    exact Module.finrank_zero_of_subsingleton
  exact ⟨h12, h13⟩
end ConcreteWitnesses
end SimpleGraph
