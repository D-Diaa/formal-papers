module

public import PaperLib.Combinatorics.OrderPolytope.Basic
public import PaperLib.Combinatorics.OrderPolytope.Ehrhart
public import PaperLib.Order.Extension.LinearExtension
public import Mathlib.Data.SetLike.Fintype

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Finset.Sort

/-!
# Chain Polynomials, Birkhoff Maximal Chains, and Stanley's Triangulation Formula

This module develops the chain polynomial and canonical triangulation theory for finite partially
ordered sets and their order polytopes under standard Lean axioms (Stanley,
*Discrete Comput. Geom.* 1 (1986), 9–23):

1. **Finite poset chains and chain polynomials**: defines `Order.posetChainFinset Q k`,
   `Order.posetChainCount Q k`, and `Order.posetChainPoly Q` for finite partial orders `Q`,
   together with order-duality, linear-order, order-isomorphism, and top/bottom factorization
   identities (`Order.posetChainPoly_eq_mul_one_add_X_subtype_ne_top` and
   `Order.posetChainPoly_eq_mul_one_add_X_subtype_ne_bot`).
2. **Birkhoff maximal-chain bijection**: constructs the explicit equivalence
   `UpperSet.maximalChainEquivLinearExtension` between maximal chains
   `Fin (|P| + 1) ↪o UpperSet P` in the distributive lattice of upper sets and linear extensions
   of `P`, proving `Order.posetChainCount_upperSet_card_succ`.
3. **Stanley's canonical triangulation formula**: establishes the stars-and-bars lattice-point
   decomposition `Order.orderPolytopeLatticeCount_eq_sum_properUpperSet_posetChainCount` and
   deduces Stanley's chain-count formulas for `Order.orderPolytopeHStarPoly P`, verified on
   `UpperSet (Fin 2)`.

## Main declarations

- `Order.posetChainFinset`, `Order.posetChainCount`, `Order.posetChainPoly`: finite poset
  chain finsets, chain counts, and chain polynomials.
- `Order.posetChainPoly_eq_mul_one_add_X_subtype_ne_top`,
  `Order.posetChainPoly_eq_mul_one_add_X_subtype_ne_bot`: top and bottom factorization of
  chain polynomials for bounded finite partial orders.
- `UpperSet.maximalChainEquivLinearExtension`, `Order.posetChainCount_upperSet_card_succ`:
  Birkhoff's bijection between maximal chains of `UpperSet P` and linear extensions of `P`.
- `Order.orderPolytopeLatticeCount_eq_sum_properUpperSet_posetChainCount`,
  `Order.orderPolytopeHStarPoly_eq_sum_properUpperSet_posetChainCount`,
  `Order.orderPolytopeHStarPoly_eq_sum_upperSet_posetChainCount`: Stanley's canonical
  triangulation chain-count formulas for the order polytope Ehrhart and $h^*$-polynomials.
-/

public section

open scoped Polynomial

/-! ### Finite poset chains and chain polynomials -/

namespace Order

section ChainPolynomial

/-- The finset of all chains of cardinality `k` in a finite partial order `Q`. -/
@[expose]
noncomputable def posetChainFinset (Q : Type*) [PartialOrder Q] [Finite Q] (k : ℕ) :
    Finset (Finset Q) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  exact (Finset.univ.powersetCard k).filter fun C : Finset Q ↦ IsChain (· ≤ ·) (C : Set Q)

@[simp, grind =]
lemma mem_posetChainFinset {Q : Type*} [PartialOrder Q] [Finite Q] {k : ℕ} {C : Finset Q} :
    C ∈ posetChainFinset Q k ↔ C.card = k ∧ IsChain (· ≤ ·) (C : Set Q) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  change C ∈ (Finset.univ.powersetCard k).filter (fun C : Finset Q ↦ IsChain (· ≤ ·) (C : Set Q)) ↔
    C.card = k ∧ IsChain (· ≤ ·) (C : Set Q)
  simp [Finset.mem_powersetCard, Finset.subset_univ]

/-- In any finite partial order `Q`, the unique chain of cardinality `0` is the empty finset. -/
@[simp]
theorem posetChainFinset_zero (Q : Type*) [PartialOrder Q] [Finite Q] :
    posetChainFinset Q 0 = {∅} := by
  ext C
  simp only [mem_posetChainFinset, Finset.mem_singleton, Finset.card_eq_zero]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ by simp⟩⟩

/-- A finite partial order `Q` has no chains of cardinality strictly exceeding `Nat.card Q`. -/
theorem posetChainFinset_eq_empty_of_gt {Q : Type*} [PartialOrder Q] [Finite Q] {k : ℕ}
    (hk : Nat.card Q < k) : posetChainFinset Q k = ∅ := by
  classical
  cases nonempty_fintype Q
  rw [Finset.eq_empty_iff_forall_notMem]
  intro C hC
  have hle : C.card ≤ Nat.card Q := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ C
  exact absurd ((mem_posetChainFinset.mp hC).1 ▸ hle) (not_le_of_gt hk)

/-- The number of chains of cardinality `k` in a finite partial order `Q`. -/
@[expose]
noncomputable def posetChainCount (Q : Type*) [PartialOrder Q] [Finite Q] (k : ℕ) : ℕ :=
  (posetChainFinset Q k).card

/-- Definitional characterization of `Order.posetChainCount`. -/
theorem posetChainCount_def (Q : Type*) [PartialOrder Q] [Finite Q] (k : ℕ) :
    posetChainCount Q k = (posetChainFinset Q k).card := rfl

/-- Every finite partial order has exactly `1` chain of cardinality `0`. -/
@[simp]
theorem posetChainCount_zero (Q : Type*) [PartialOrder Q] [Finite Q] :
    posetChainCount Q 0 = 1 := by
  rw [posetChainCount_def, posetChainFinset_zero, Finset.card_singleton]

/-- Every finite partial order has `Nat.card Q` chains of cardinality `1`. -/
@[simp]
theorem posetChainCount_one (Q : Type*) [PartialOrder Q] [Finite Q] :
    posetChainCount Q 1 = Nat.card Q := by
  classical
  cases nonempty_fintype Q
  rw [posetChainCount_def, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Nat.choose_one_right (Finset.univ : Finset Q).card, ← Finset.card_powersetCard 1]
  have hfin : posetChainFinset Q 1 = Finset.univ.powersetCard 1 := by
    ext C; rw [mem_posetChainFinset, Finset.mem_powersetCard]
    refine ⟨fun ⟨h, _⟩ ↦ ⟨Finset.subset_univ C, h⟩, fun ⟨_, h⟩ ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h; exact ⟨Finset.card_singleton a, by simp⟩
  rw [hfin]

/-- A finite partial order `Q` has zero chains of cardinality strictly exceeding `Nat.card Q`. -/
theorem posetChainCount_eq_zero_of_gt {Q : Type*} [PartialOrder Q] [Finite Q] {k : ℕ}
    (hk : Nat.card Q < k) : posetChainCount Q k = 0 := by
  rw [posetChainCount_def, posetChainFinset_eq_empty_of_gt hk, Finset.card_empty]

/-- Canonical equivalence between `k`-element chains in a finite partial order `Q` and strictly
increasing maps `Fin k ↪o Q`. -/
noncomputable def posetChainOrderEmbEquiv (Q : Type*) [PartialOrder Q] [Finite Q] (k : ℕ) :
    {C : Finset Q // C ∈ posetChainFinset Q k} ≃ (Fin k ↪o Q) where
  toFun C := by
    classical
    have hmem := mem_posetChainFinset.mp C.2
    let _ : LinearOrder (C.1 : Set Q) := hmem.2.lt_of_le.linearOrder
    have hcard : Fintype.card (C.1 : Set Q) = k := by simpa using hmem.1
    exact (Fintype.orderIsoFinOfCardEq (C.1 : Set Q) hcard).toOrderEmbedding.trans
      (OrderEmbedding.subtype _)
  invFun f := by
    classical
    refine ⟨Finset.univ.map f.toEmbedding, mem_posetChainFinset.mpr ⟨by simp, ?_⟩⟩
    rw [Finset.coe_map, Finset.coe_univ, Set.image_univ]; exact f.monotone.isChain_range
  left_inv C := by
    classical
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and]
    let _ : LinearOrder (C.1 : Set Q) := (mem_posetChainFinset.mp C.2).2.lt_of_le.linearOrder
    have hcard : Fintype.card (C.1 : Set Q) = k := by simpa using (mem_posetChainFinset.mp C.2).1
    let e := Fintype.orderIsoFinOfCardEq (C.1 : Set Q) hcard
    exact ⟨fun ⟨i, hi⟩ ↦ (show (e i).1 = x from hi) ▸ (e i).2,
      fun hx ↦ ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩⟩
  right_inv f := by
    classical
    ext i
    let C : Finset Q := Finset.univ.map f.toEmbedding
    have hC : C ∈ posetChainFinset Q k := mem_posetChainFinset.mpr ⟨by simp [C], by
      rw [Finset.coe_map, Finset.coe_univ, Set.image_univ]; exact f.monotone.isChain_range⟩
    let _ : LinearOrder (C : Set Q) := (mem_posetChainFinset.mp hC).2.lt_of_le.linearOrder
    have hcard : Fintype.card (C : Set Q) = k := by
      convert (Finset.card_map f.toEmbedding).trans (Finset.card_fin k); exact Fintype.card_coe C
    let g : Fin k ≃o (C : Set Q) :=
      { toFun := fun j ↦ ⟨f j, Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
        invFun := fun x ↦ (Finset.mem_map.mp x.2).choose
        left_inv := fun j ↦ f.injective
          (Finset.mem_map.mp (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)).choose_spec.2
        right_inv := fun x ↦ Subtype.ext (Finset.mem_map.mp x.2).choose_spec.2
        map_rel_iff' := fun {a b} ↦ f.le_iff_le }
    exact congrArg (fun φ : Fin k ≃o (C : Set Q) ↦ (φ i).1)
      (Subsingleton.elim (Fintype.orderIsoFinOfCardEq (C : Set Q) hcard) g)

/-- Order-dual symmetry for chain counts: `Qᵒᵈ` has the same number of `k`-chains as `Q`. -/
@[simp]
theorem posetChainCount_orderDual (Q : Type*) [PartialOrder Q] [Finite Q] (k : ℕ) :
    posetChainCount Qᵒᵈ k = posetChainCount Q k := by
  classical
  cases nonempty_fintype Q; rw [posetChainCount_def, posetChainCount_def]
  refine Finset.card_bij (fun C _ ↦ C.map ⟨OrderDual.ofDual, OrderDual.ofDual.injective⟩)
    (fun C hC ↦ ?_) (fun _ _ _ _ h ↦ Finset.map_injective _ h) (fun C hC ↦ ?_)
  · obtain ⟨hcard, hch⟩ := mem_posetChainFinset.mp hC
    refine mem_posetChainFinset.mpr ⟨by simp [hcard], ?_⟩
    rw [Finset.coe_map, Function.Embedding.coeFn_mk]
    exact hch.symm.image_of_map_rel _ _ _ fun _ _ hab ↦ OrderDual.ofDual_le_ofDual.mp hab
  · obtain ⟨hcard, hch⟩ := mem_posetChainFinset.mp hC
    refine ⟨C.map ⟨OrderDual.toDual, OrderDual.toDual.injective⟩,
      mem_posetChainFinset.mpr ⟨by simp [hcard], ?_⟩, by ext x; simp⟩
    rw [Finset.coe_map, Function.Embedding.coeFn_mk]
    exact hch.symm.image_of_map_rel _ _ _ fun _ _ hab ↦ OrderDual.toDual_le_toDual.mp hab

/-- In a finite linear order `Q`, every `k`-element subset is a chain, so
`Order.posetChainCount Q k = (Nat.card Q).choose k`. -/
@[simp]
theorem posetChainCount_of_linearOrder (Q : Type*) [LinearOrder Q] [Finite Q] (k : ℕ) :
    posetChainCount Q k = (Nat.card Q).choose k := by
  classical
  cases nonempty_fintype Q
  rw [posetChainCount_def, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.card_powersetCard k Finset.univ]
  have hfin : posetChainFinset Q k = Finset.univ.powersetCard k := by
    ext C; rw [mem_posetChainFinset, Finset.mem_powersetCard]
    exact ⟨fun ⟨h, _⟩ ↦ ⟨Finset.subset_univ C, h⟩, fun ⟨_, h⟩ ↦ ⟨h, isChain_of_trichotomous _⟩⟩
  rw [hfin]

/-- The chain polynomial of a finite partial order `Q`:
$\sum_{k=0}^{|Q|} c_k(Q) X^k \in \mathbb{R}[X]$, where $c_k(Q)$ is the number of chains of
cardinality `k` in `Q`. -/
@[expose]
noncomputable def posetChainPoly (Q : Type*) [PartialOrder Q] [Finite Q] : ℝ[X] :=
  ∑ k ∈ Finset.range (Nat.card Q + 1),
    Polynomial.C (posetChainCount Q k : ℝ) * Polynomial.X ^ k

/-- Definitional characterization of `Order.posetChainPoly`. -/
theorem posetChainPoly_def (Q : Type*) [PartialOrder Q] [Finite Q] :
    posetChainPoly Q =
      ∑ k ∈ Finset.range (Nat.card Q + 1),
        Polynomial.C (posetChainCount Q k : ℝ) * Polynomial.X ^ k := rfl

/-- The `k`-th coefficient of `Order.posetChainPoly Q` is `(Order.posetChainCount Q k : ℝ)`. -/
@[simp, grind =]
theorem coeff_posetChainPoly (Q : Type*) [PartialOrder Q] [Finite Q] (k : ℕ) :
    (posetChainPoly Q).coeff k = (posetChainCount Q k : ℝ) := by
  rw [posetChainPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < Nat.card Q + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro hk'; exact absurd (Finset.mem_range.mpr hk) hk'
  · rw [posetChainCount_eq_zero_of_gt (by omega), Nat.cast_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' : j < Nat.card Q + 1 := Finset.mem_range.mp hj
    simp [show k ≠ j by omega]

/-- The natural degree of `Order.posetChainPoly Q` is at most `Nat.card Q`. -/
theorem natDegree_posetChainPoly_le (Q : Type*) [PartialOrder Q] [Finite Q] :
    (posetChainPoly Q).natDegree ≤ Nat.card Q := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
  rw [coeff_posetChainPoly, posetChainCount_eq_zero_of_gt hj, Nat.cast_zero]

/-- Order-dual symmetry for chain polynomials:
`Order.posetChainPoly Qᵒᵈ = Order.posetChainPoly Q`. -/
@[simp]
theorem posetChainPoly_orderDual (Q : Type*) [PartialOrder Q] [Finite Q] :
    posetChainPoly Qᵒᵈ = posetChainPoly Q := by
  ext k; rw [coeff_posetChainPoly, coeff_posetChainPoly, posetChainCount_orderDual]

/-- For a finite linear order `Q`, the chain polynomial is `(1 + X) ^ Nat.card Q`. -/
@[simp]
theorem posetChainPoly_of_linearOrder (Q : Type*) [LinearOrder Q] [Finite Q] :
    posetChainPoly Q = (1 + Polynomial.X) ^ Nat.card Q := by
  ext k; rw [coeff_posetChainPoly, posetChainCount_of_linearOrder, Polynomial.coeff_one_add_X_pow]

/-- Adding a greatest element `⊤` multiplies the chain polynomial by `(1 + X)`:
`posetChainCount Q (k + 1)` equals the sum of `{x : Q // x ≠ ⊤}` counts at `k + 1` and `k`. -/
theorem posetChainCount_succ_eq_add_subtype_ne_top (Q : Type*) [PartialOrder Q] [OrderTop Q]
    [Finite Q] (k : ℕ) :
    posetChainCount Q (k + 1) =
      posetChainCount {x : Q // x ≠ ⊤} (k + 1) + posetChainCount {x : Q // x ≠ ⊤} k := by
  classical
  cases nonempty_fintype Q
  let P0 := {x : Q // x ≠ ⊤}; let _ : Fintype P0 := Fintype.ofFinite P0
  let emb : P0 ↪ Q := ⟨Subtype.val, Subtype.val_injective⟩
  have hsplit : posetChainFinset Q (k + 1) =
      (posetChainFinset Q (k + 1)).filter (fun C ↦ (⊤ : Q) ∉ C) ∪
        (posetChainFinset Q (k + 1)).filter (fun C ↦ (⊤ : Q) ∈ C) := by
    ext C; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint ((posetChainFinset Q (k + 1)).filter (fun C ↦ (⊤ : Q) ∉ C))
      ((posetChainFinset Q (k + 1)).filter (fun C ↦ (⊤ : Q) ∈ C)) := by
    rw [Finset.disjoint_left]; intro C h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hwithout : ((posetChainFinset Q (k + 1)).filter (fun C ↦ (⊤ : Q) ∉ C)).card =
      posetChainCount P0 (k + 1) := by
    rw [posetChainCount_def]
    refine Finset.card_bij (fun C _ ↦ Finset.subtype (fun x : Q ↦ x ≠ ⊤) C)
      (fun C hC ↦ ?_) (fun C₁ hC₁ C₂ hC₂ h ↦ ?_) (fun D hD ↦ ?_)
    · have hCmem := mem_posetChainFinset.mp (Finset.mem_filter.mp hC).1
      have hnot : (⊤ : Q) ∉ C := (Finset.mem_filter.mp hC).2
      refine mem_posetChainFinset.mpr ⟨?_, fun a ha b hb hab ↦
        hCmem.2 (Finset.mem_subtype.mp ha) (Finset.mem_subtype.mp hb) (Subtype.coe_ne_coe.mpr hab)⟩
      have hfil : C.filter (fun x : Q ↦ x ≠ ⊤) = C :=
        Finset.filter_eq_self.mpr fun x hx heq ↦ hnot (heq ▸ hx)
      rw [Finset.card_subtype, hfil, hCmem.1]
    · ext x; by_cases hx : x = ⊤
      · subst hx; simp [(Finset.mem_filter.mp hC₁).2, (Finset.mem_filter.mp hC₂).2]
      · simpa [Finset.mem_subtype] using Finset.ext_iff.mp h ⟨x, hx⟩
    · obtain ⟨hcard, hch⟩ := mem_posetChainFinset.mp hD
      refine ⟨D.map emb, Finset.mem_filter.mpr ⟨mem_posetChainFinset.mpr ⟨by simp [hcard], ?_⟩,
        ?_⟩, by ext x; simp [emb]⟩
      · rw [Finset.coe_map]; exact hch.image_of_map_rel _ _ (emb : P0 → Q) fun _ _ hxy ↦ hxy
      · simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk]
        rintro ⟨x, _, hxt⟩; exact x.2 hxt
  have hwith : ((posetChainFinset Q (k + 1)).filter (fun C ↦ (⊤ : Q) ∈ C)).card =
      posetChainCount P0 k := by
    rw [posetChainCount_def]
    refine Finset.card_bij (fun C _ ↦ Finset.subtype (fun x : Q ↦ x ≠ ⊤) (C.erase ⊤))
      (fun C hC ↦ ?_) (fun C₁ hC₁ C₂ hC₂ h ↦ ?_) (fun D hD ↦ ?_)
    · have hCmem := mem_posetChainFinset.mp (Finset.mem_filter.mp hC).1
      have htop : (⊤ : Q) ∈ C := (Finset.mem_filter.mp hC).2
      refine mem_posetChainFinset.mpr ⟨?_, fun a ha b hb hab ↦
        hCmem.2 (Finset.mem_erase.mp (Finset.mem_subtype.mp ha)).2
          (Finset.mem_erase.mp (Finset.mem_subtype.mp hb)).2 (Subtype.coe_ne_coe.mpr hab)⟩
      rw [Finset.card_subtype, Finset.filter_eq_self.mpr fun _ hx ↦ (Finset.mem_erase.mp hx).1,
        Finset.card_erase_of_mem htop, hCmem.1, Nat.add_sub_cancel]
    · rw [← Finset.insert_erase (Finset.mem_filter.mp hC₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hC₂).2]; congr 1
      ext x; by_cases hx : x = ⊤
      · subst hx; simp
      · simpa [Finset.mem_subtype, hx] using Finset.ext_iff.mp h ⟨x, hx⟩
    · obtain ⟨hcard, hch⟩ := mem_posetChainFinset.mp hD
      refine ⟨insert ⊤ (D.map emb), Finset.mem_filter.mpr ⟨mem_posetChainFinset.mpr ⟨?_, ?_⟩,
        Finset.mem_insert_self _ _⟩, ?_⟩
      · have hnot : (⊤ : Q) ∉ D.map emb := by
          simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk]
          rintro ⟨x, _, hxt⟩; exact x.2 hxt
        rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hcard]
      · rw [Finset.coe_insert, Finset.coe_map]
        exact (hch.image_of_map_rel _ _ (emb : P0 → Q) fun _ _ hxy ↦ hxy).insert fun _ _ _ ↦
          Or.inr le_top
      · ext x; simp only [Finset.mem_subtype, Finset.mem_erase, Finset.mem_insert, Finset.mem_map,
          emb, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨hne, h⟩ ↦ h.elim (fun heq ↦ absurd heq hne) (fun ⟨y, hy, hyx⟩ ↦
          (Subtype.ext hyx) ▸ hy), fun hx ↦ ⟨x.2, Or.inr ⟨x, hx, rfl⟩⟩⟩
  rw [posetChainCount_def, hsplit, Finset.card_union_of_disjoint hdisj, hwithout, hwith]

end ChainPolynomial

end Order

namespace OrderIso

/-- Order-isomorphic finite partial orders have the same chain count in every cardinality `k`. -/
theorem posetChainCount_eq {Q₁ Q₂ : Type*} [PartialOrder Q₁] [PartialOrder Q₂]
    [Finite Q₁] [Finite Q₂] (e : Q₁ ≃o Q₂) (k : ℕ) :
    Order.posetChainCount Q₁ k = Order.posetChainCount Q₂ k := by
  classical
  cases nonempty_fintype Q₁; cases nonempty_fintype Q₂
  rw [Order.posetChainCount_def, Order.posetChainCount_def]
  refine Finset.card_bij (fun C _ ↦ C.map e.toEquiv.toEmbedding)
    (fun C hC ↦ ?_) (fun _ _ _ _ h ↦ Finset.map_injective _ h) (fun D hD ↦ ?_)
  · obtain ⟨hcard, hch⟩ := Order.mem_posetChainFinset.mp hC
    refine Order.mem_posetChainFinset.mpr ⟨by simp [hcard], ?_⟩
    rw [Finset.coe_map, Equiv.coe_toEmbedding]; exact hch.image e
  · obtain ⟨hcard, hch⟩ := Order.mem_posetChainFinset.mp hD
    refine ⟨D.map e.symm.toEquiv.toEmbedding, Order.mem_posetChainFinset.mpr ⟨by simp [hcard], ?_⟩,
      by ext x; simp⟩
    rw [Finset.coe_map, Equiv.coe_toEmbedding]; exact hch.image e.symm

/-- Order-isomorphic finite partial orders have equal chain polynomials. -/
theorem posetChainPoly_eq {Q₁ Q₂ : Type*} [PartialOrder Q₁] [PartialOrder Q₂]
    [Finite Q₁] [Finite Q₂] (e : Q₁ ≃o Q₂) :
    Order.posetChainPoly Q₁ = Order.posetChainPoly Q₂ := by
  ext k; rw [Order.coeff_posetChainPoly, Order.coeff_posetChainPoly, e.posetChainCount_eq k]

end OrderIso

namespace Order

section TopBotFactorization

/-- Adding a least element `⊥` multiplies the chain polynomial by `(1 + X)`:
`posetChainCount Q (k + 1)` equals the sum of `{x : Q // x ≠ ⊥}` counts at `k + 1` and `k`. -/
theorem posetChainCount_succ_eq_add_subtype_ne_bot (Q : Type*) [PartialOrder Q] [OrderBot Q]
    [Finite Q] (k : ℕ) :
    posetChainCount Q (k + 1) =
      posetChainCount {x : Q // x ≠ ⊥} (k + 1) + posetChainCount {x : Q // x ≠ ⊥} k := by
  let _ : OrderTop Qᵒᵈ := inferInstance
  have h := posetChainCount_succ_eq_add_subtype_ne_top Qᵒᵈ k
  rw [posetChainCount_orderDual] at h
  have hiso : {x : Qᵒᵈ // x ≠ ⊤} ≃o ({x : Q // x ≠ ⊥})ᵒᵈ :=
    { toFun := fun x ↦ OrderDual.toDual ⟨OrderDual.ofDual x.1, x.2⟩
      invFun := fun x ↦ ⟨OrderDual.toDual (OrderDual.ofDual x).1, (OrderDual.ofDual x).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  rw [hiso.posetChainCount_eq (k + 1), hiso.posetChainCount_eq k,
    posetChainCount_orderDual, posetChainCount_orderDual] at h
  exact h

/-- Top-element factorization of the chain polynomial: for any finite partial order `Q` with a
greatest element `⊤`, `posetChainPoly Q = posetChainPoly {x : Q // x ≠ ⊤} * (1 + X)`. -/
theorem posetChainPoly_eq_mul_one_add_X_subtype_ne_top (Q : Type*) [PartialOrder Q] [OrderTop Q]
    [Finite Q] :
    posetChainPoly Q = posetChainPoly {x : Q // x ≠ ⊤} * (1 + Polynomial.X) := by
  ext k; rw [mul_add, mul_one, Polynomial.coeff_add, coeff_posetChainPoly, coeff_posetChainPoly]
  rcases k with _ | k
  · simp
  · rw [Polynomial.coeff_mul_X, coeff_posetChainPoly,
      posetChainCount_succ_eq_add_subtype_ne_top Q k, Nat.cast_add]

/-- Bottom-element factorization of the chain polynomial: for any finite partial order `Q` with a
least element `⊥`, `posetChainPoly Q = posetChainPoly {x : Q // x ≠ ⊥} * (1 + X)`. -/
theorem posetChainPoly_eq_mul_one_add_X_subtype_ne_bot (Q : Type*) [PartialOrder Q] [OrderBot Q]
    [Finite Q] :
    posetChainPoly Q = posetChainPoly {x : Q // x ≠ ⊥} * (1 + Polynomial.X) := by
  ext k; rw [mul_add, mul_one, Polynomial.coeff_add, coeff_posetChainPoly, coeff_posetChainPoly]
  rcases k with _ | k
  · simp
  · rw [Polynomial.coeff_mul_X, coeff_posetChainPoly,
      posetChainCount_succ_eq_add_subtype_ne_bot Q k, Nat.cast_add]

end TopBotFactorization

end Order

/-! ### Birkhoff maximal-chain bijection on `UpperSet P` -/

namespace UpperSet

section BirkhoffMaximalChain

private noncomputable def upperFinset {P : Type*} [PartialOrder P] [Fintype P]
    (U : UpperSet P) : Finset P := by
  classical
  exact Finset.univ.filter (fun x : P ↦ x ∈ U)

private lemma mem_upperFinset {P : Type*} [PartialOrder P] [Fintype P]
    (U : UpperSet P) (x : P) : x ∈ upperFinset U ↔ x ∈ U := by
  classical
  simp [upperFinset]

private lemma finset_card_upperSet_strictAnti {P : Type*} [PartialOrder P] [Fintype P]
    (c : Fin (Fintype.card P + 1) ↪o UpperSet P) (i : Fin (Fintype.card P + 1)) :
    (upperFinset (c i)).card = Fintype.card P - i := by
  have hdrop : ∀ {a b : Fin (Fintype.card P + 1)}, a ≤ b →
      (upperFinset (c b)).card + (b - a) ≤ (upperFinset (c a)).card := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hab)
    induction d generalizing a b with
    | zero => have : a = b := Fin.ext (by omega); subst this; simp
    | succ d ih =>
      have hpred : (a : ℕ) ≤ b - 1 := by omega
      let b' : Fin (Fintype.card P + 1) := ⟨(b : ℕ) - 1, by omega⟩
      have hle : a ≤ b' := Fin.mk_le_of_le_val hpred
      have hlt : b' < b := Fin.mk_lt_of_lt_val (by omega)
      have hih := ih hle (by change (b : ℕ) - 1 = (a : ℕ) + d; omega)
      have hsub : upperFinset (c b) ⊂ upperFinset (c b') := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
        · rw [mem_upperFinset] at hx ⊢
          exact (UpperSet.coe_subset_coe.mpr (c.strictMono hlt).le) hx
        · have hset : (c b : Set P) = (c b' : Set P) := Set.ext fun x ↦ by
            simpa only [mem_upperFinset, SetLike.mem_coe] using Finset.ext_iff.mp heq x
          exact hlt.ne' (c.injective (UpperSet.ext hset))
      have hltc := Finset.card_lt_card hsub
      have hbd : (b : ℕ) - (a : ℕ) = ((b' : ℕ) - (a : ℕ)) + 1 := by dsimp [b']; omega
      omega
  have h1 := hdrop (Fin.zero_le i); have h2 := hdrop (Fin.le_last i)
  have htop : (upperFinset (c 0)).card ≤ Fintype.card P := Finset.card_le_univ _
  simp only [Fin.val_zero, Nat.sub_zero, Fin.val_last] at h1 h2; omega

private lemma sdiff_maximalChain_card_one {P : Type*} [PartialOrder P] [Fintype P]
    (c : Fin (Fintype.card P + 1) ↪o UpperSet P) (i : Fin (Fintype.card P)) :
    (by
      classical
      exact (upperFinset (c i.castSucc) \ upperFinset (c i.succ)).card) = 1 := by
  classical
  have hsub : upperFinset (c i.succ) ⊆ upperFinset (c i.castSucc) := fun x hx ↦ by
    rw [mem_upperFinset] at hx ⊢
    exact (UpperSet.coe_subset_coe.mpr (c.monotone Fin.castSucc_lt_succ.le)) hx
  rw [Finset.card_sdiff_of_subset hsub, finset_card_upperSet_strictAnti,
    finset_card_upperSet_strictAnti, Fin.val_castSucc, Fin.val_succ]; omega

private noncomputable def maximalChainDiffElt {P : Type*} [PartialOrder P] [Fintype P]
    (c : Fin (Fintype.card P + 1) ↪o UpperSet P) (i : Fin (Fintype.card P)) : P :=
  (Finset.card_eq_one.mp (sdiff_maximalChain_card_one c i)).choose

private lemma maximalChainDiffElt_spec {P : Type*} [PartialOrder P] [Fintype P]
    (c : Fin (Fintype.card P + 1) ↪o UpperSet P) (i : Fin (Fintype.card P)) :
    ∀ x : P, (x ∈ c i.castSucc ∧ x ∉ c i.succ) ↔ x = maximalChainDiffElt c i := by
  have hsp := (Finset.card_eq_one.mp (sdiff_maximalChain_card_one c i)).choose_spec
  classical
  intro x
  have hmem := Finset.ext_iff.mp hsp x
  rw [Finset.mem_sdiff, mem_upperFinset, mem_upperFinset, Finset.mem_singleton] at hmem; exact hmem

private lemma maximalChainDiffElt_mem {P : Type*} [PartialOrder P] [Fintype P]
    (c : Fin (Fintype.card P + 1) ↪o UpperSet P) (i : Fin (Fintype.card P)) :
    maximalChainDiffElt c i ∈ c i.castSucc :=
  ((maximalChainDiffElt_spec c i (maximalChainDiffElt c i)).mpr rfl).1

private lemma maximalChainDiffElt_notMem {P : Type*} [PartialOrder P] [Fintype P]
    (c : Fin (Fintype.card P + 1) ↪o UpperSet P) (i : Fin (Fintype.card P)) :
    maximalChainDiffElt c i ∉ c i.succ :=
  ((maximalChainDiffElt_spec c i (maximalChainDiffElt c i)).mpr rfl).2

private lemma mem_maximalChain_iff_index_le {P : Type*} [PartialOrder P] [Fintype P]
    (c : Fin (Fintype.card P + 1) ↪o UpperSet P) (i : Fin (Fintype.card P + 1)) (x : P) :
    x ∈ c i ↔ ∀ j : Fin (Fintype.card P), (j : ℕ) < (i : ℕ) → x ≠ maximalChainDiffElt c j := by
  have h0 : c 0 = ⊥ := by
    have hc0 : (upperFinset (c 0)).card = Fintype.card P := by
      simpa using finset_card_upperSet_strictAnti c 0
    have huniv : upperFinset (c 0) = Finset.univ := Finset.eq_univ_of_card _ hc0
    ext p
    have hp : p ∈ upperFinset (c 0) := huniv ▸ Finset.mem_univ p
    simpa [mem_upperFinset] using hp
  have hstep : ∀ (j : Fin (Fintype.card P)) (y : P),
      y ∈ c j.castSucc ↔ y ∈ c j.succ ∨ y = maximalChainDiffElt c j := fun j y ↦ by
    classical
    exact ⟨fun hy ↦ if hys : y ∈ c j.succ then Or.inl hys
        else Or.inr ((maximalChainDiffElt_spec c j y).mp ⟨hy, hys⟩),
      fun h ↦ h.elim (fun hys ↦ (UpperSet.coe_subset_coe.mpr
        (c.monotone Fin.castSucc_lt_succ.le)) hys) (fun heq ↦ heq ▸ maximalChainDiffElt_mem c j)⟩
  rcases i with ⟨m, hm⟩
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    have hm' : m < Fintype.card P := Nat.lt_of_succ_lt_succ hm
    let j : Fin (Fintype.card P) := ⟨m, hm'⟩
    have hih := ih (Nat.lt_succ_of_lt hm')
    have hcast : j.castSucc = ⟨m, Nat.lt_succ_of_lt hm'⟩ := rfl
    have hsucc : j.succ = ⟨m + 1, hm⟩ := rfl
    constructor
    · intro hx r hr hrx
      rcases Nat.lt_succ_iff_lt_or_eq.mp (show (r : ℕ) < m + 1 from hr) with hlt | heq
      · exact (hih.mp (hcast ▸ (UpperSet.coe_subset_coe.mpr
          (c.monotone Fin.castSucc_lt_succ.le)) hx)) r hlt hrx
      · have : r = j := Fin.ext heq; subst this; exact maximalChainDiffElt_notMem c j (hrx ▸ hx)
    · intro hx
      have hcast_mem : x ∈ c j.castSucc :=
        hcast ▸ hih.mpr fun r hr ↦ hx r (Nat.lt_succ_of_lt hr)
      rcases (hstep j x).mp hcast_mem with hys | hyeq
      · exact hsucc ▸ hys
      · exact absurd hyeq (hx j (Nat.lt_succ_self m))

private lemma maximalChainDiffElt_injective {P : Type*} [PartialOrder P] [Fintype P]
    (c : Fin (Fintype.card P + 1) ↪o UpperSet P) :
    Function.Injective (maximalChainDiffElt c) := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd ((UpperSet.coe_subset_coe.mpr
      (c.monotone (Fin.succ_le_castSucc_iff.mpr hlt))) (hij ▸ maximalChainDiffElt_mem c j))
      (maximalChainDiffElt_notMem c i)
  · rfl
  · exact absurd ((UpperSet.coe_subset_coe.mpr
      (c.monotone (Fin.succ_le_castSucc_iff.mpr hgt))) (hij.symm ▸ maximalChainDiffElt_mem c i))
      (maximalChainDiffElt_notMem c j)

private noncomputable def maximalChainEquiv {P : Type*} [PartialOrder P] [Fintype P]
    (c : Fin (Fintype.card P + 1) ↪o UpperSet P) : Fin (Fintype.card P) ≃ P :=
  Equiv.ofBijective (maximalChainDiffElt c)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨maximalChainDiffElt_injective c, by simp⟩)

private lemma maximalChainEquiv_isLinearExtension {P : Type*} [PartialOrder P] [Fintype P]
    (c : Fin (Fintype.card P + 1) ↪o UpperSet P) :
    (maximalChainEquiv c).IsLinearExtension := by
  intro i j hij; by_contra! hlt
  have hmemj : maximalChainDiffElt c j ∈ c i.castSucc :=
    (c i.castSucc).upper hij (maximalChainDiffElt_mem c i)
  exact maximalChainDiffElt_notMem c j
    ((UpperSet.coe_subset_coe.mpr (c.monotone (Fin.succ_le_castSucc_iff.mpr hlt))) hmemj)

private def linearExtensionToMaximalChain {P : Type*} [PartialOrder P] [Fintype P]
    (e : {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension}) :
    Fin (Fintype.card P + 1) ↪o UpperSet P :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ ⟨{x : P | (i : ℕ) ≤ (e.1.symm x : ℕ)}, fun _ _ hxy hx ↦
      Nat.le_trans hx (Fin.val_le_of_le (e.2.symm_le_of_le hxy))⟩)
    (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      rw [← UpperSet.coe_ssubset_coe, Set.ssubset_iff_subset_ne]
      refine ⟨fun x hx ↦ Nat.le_trans (Nat.le_succ _) hx, fun heq ↦ ?_⟩
      have hmem : e.1 i ∈ ({x : P | (i.succ : ℕ) ≤ (e.1.symm x : ℕ)} : Set P) := by
        have hmem' : e.1 i ∈ ({x : P | (i.castSucc : ℕ) ≤ (e.1.symm x : ℕ)} : Set P) := by
          simp [Fin.val_castSucc]
        have heq' : ({x : P | (i.succ : ℕ) ≤ (e.1.symm x : ℕ)} : Set P) =
            {x : P | (i.castSucc : ℕ) ≤ (e.1.symm x : ℕ)} := heq
        exact heq' ▸ hmem'
      simp only [Set.mem_ofPred_eq, Equiv.symm_apply_apply, Fin.val_succ] at hmem; omega)

/-- Birkhoff's bijection between maximal chains of `UpperSet P` (order embeddings
`Fin (|P| + 1) ↪o UpperSet P`) and linear extensions of `P`. -/
noncomputable def maximalChainEquivLinearExtension (P : Type*) [PartialOrder P] [Fintype P] :
    (Fin (Fintype.card P + 1) ↪o UpperSet P) ≃
      {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension} where
  toFun c := ⟨maximalChainEquiv c, maximalChainEquiv_isLinearExtension c⟩
  invFun := linearExtensionToMaximalChain
  left_inv c := by
    ext i x; change (i : ℕ) ≤ ((maximalChainEquiv c).symm x : ℕ) ↔ x ∈ c i
    rw [mem_maximalChain_iff_index_le]
    let j := (maximalChainEquiv c).symm x
    have hj : maximalChainDiffElt c j = x := (maximalChainEquiv c).apply_symm_apply x
    constructor
    · intro hle r hr hrx
      have hre : r = j := (maximalChainEquiv c).injective (hrx.symm.trans hj.symm)
      subst hre; omega
    · intro hne; by_contra! hlt; exact hne j hlt hj.symm
  right_inv e := by
    refine Subtype.ext (Equiv.ext fun i ↦ ?_)
    change maximalChainDiffElt (linearExtensionToMaximalChain e) i = e.1 i
    have hmem : e.1 i ∈ linearExtensionToMaximalChain e i.castSucc ∧
        e.1 i ∉ linearExtensionToMaximalChain e i.succ := by
      change (i.castSucc : ℕ) ≤ (e.1.symm (e.1 i) : ℕ) ∧
        ¬ ((i.succ : ℕ) ≤ (e.1.symm (e.1 i) : ℕ))
      simp [Fin.val_castSucc, Fin.val_succ]
    exact ((maximalChainDiffElt_spec (linearExtensionToMaximalChain e) i (e.1 i)).mp hmem).symm

/-- Characterization of membership in the upper sets of
`(maximalChainEquivLinearExtension P).symm e`:
`x` lies in the `i`-th upper set if and only if `(i : ℕ) ≤ (e.1.symm x : ℕ)`. -/
@[simp, grind =]
lemma mem_maximalChainEquivLinearExtension_symm_iff {P : Type*} [PartialOrder P] [Fintype P]
    (e : {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension})
    (i : Fin (Fintype.card P + 1)) (x : P) :
    x ∈ (maximalChainEquivLinearExtension P).symm e i ↔ (i : ℕ) ≤ (e.1.symm x : ℕ) :=
  Iff.rfl

/-- Every maximal chain `c : Fin (|P| + 1) ↪o UpperSet P` begins at `⊥ = Set.univ`. -/
@[simp]
theorem maximalChain_zero {P : Type*} [PartialOrder P] [Fintype P]
    (c : Fin (Fintype.card P + 1) ↪o UpperSet P) : c 0 = ⊥ := by
  rw [← (maximalChainEquivLinearExtension P).left_inv c]; ext x
  change 0 ≤ ((maximalChainEquivLinearExtension P c).1.symm x : ℕ) ↔ x ∈ (⊥ : UpperSet P); simp

/-- Every maximal chain `c : Fin (|P| + 1) ↪o UpperSet P` ends at `⊤ = ∅`. -/
@[simp]
theorem maximalChain_last {P : Type*} [PartialOrder P] [Fintype P]
    (c : Fin (Fintype.card P + 1) ↪o UpperSet P) : c (Fin.last _) = ⊤ := by
  rw [← (maximalChainEquivLinearExtension P).left_inv c]; ext x
  change Fintype.card P ≤ ((maximalChainEquivLinearExtension P c).1.symm x : ℕ) ↔
    x ∈ (⊤ : UpperSet P)
  simp only [UpperSet.notMem_top, iff_false, not_le]
  exact ((maximalChainEquivLinearExtension P c).1.symm x).isLt

/-- Successive upper sets along a maximal chain differ by a single element, namely the `i`-th entry
of the corresponding linear extension. -/
theorem sdiff_maximalChain_eq_singleton {P : Type*} [PartialOrder P] [Fintype P]
    (c : Fin (Fintype.card P + 1) ↪o UpperSet P) (i : Fin (Fintype.card P)) :
    (c i.castSucc : Set P) \ (c i.succ : Set P) =
      {(maximalChainEquivLinearExtension P c).1 i} := by
  ext x; change (x ∈ c i.castSucc ∧ x ∉ c i.succ) ↔ x = maximalChainDiffElt c i
  exact maximalChainDiffElt_spec c i x

/-- Successive elements of any maximal chain `c : Fin (|P| + 1) ↪o UpperSet P` form a covering
pair `c i.castSucc ⋖ c i.succ` in `UpperSet P`. -/
theorem covBy_maximalChain_succ {P : Type*} [PartialOrder P] [Fintype P]
    (c : Fin (Fintype.card P + 1) ↪o UpperSet P) (i : Fin (Fintype.card P)) :
    c i.castSucc ⋖ c i.succ := by
  refine ⟨c.strictMono Fin.castSucc_lt_succ, fun H hlt1 hlt2 ↦ ?_⟩
  have hsub1 : (H : Set P) ⊂ (c i.castSucc : Set P) := UpperSet.coe_ssubset_coe.mpr hlt1
  have hsub2 : (c i.succ : Set P) ⊂ (H : Set P) := UpperSet.coe_ssubset_coe.mpr hlt2
  obtain ⟨x, hx1, hx2⟩ := Set.exists_of_ssubset hsub1
  obtain ⟨y, hy1, hy2⟩ := Set.exists_of_ssubset hsub2
  have hx_diff : x ∈ (c i.castSucc : Set P) \ (c i.succ : Set P) :=
    ⟨hx1, fun hxs ↦ hx2 (hsub2.subset hxs)⟩
  have hy_diff : y ∈ (c i.castSucc : Set P) \ (c i.succ : Set P) := ⟨hsub1.subset hy1, hy2⟩
  rw [sdiff_maximalChain_eq_singleton] at hx_diff hy_diff
  exact absurd ((hx_diff.trans hy_diff.symm) ▸ hy1) hx2

end BirkhoffMaximalChain

end UpperSet

namespace Order

/-- The number of chains of cardinality `|P| + 1` in `UpperSet P` equals
`Order.linearExtensionCount P`. -/
theorem posetChainCount_upperSet_card_succ (P : Type*) [PartialOrder P] [Fintype P] :
    posetChainCount (UpperSet P) (Fintype.card P + 1) = linearExtensionCount P := by
  classical
  rw [posetChainCount_def, ← Fintype.card_coe,
    Fintype.card_congr (posetChainOrderEmbEquiv (UpperSet P) (Fintype.card P + 1)),
    Fintype.card_congr (UpperSet.maximalChainEquivLinearExtension P), linearExtensionCount_eq_card]

/-! ### Stanley's canonical triangulation chain-count formula -/

section StanleyTriangulation

private lemma card_le_of_mem_posetChainFinset_properUpperSet {P : Type*} [PartialOrder P]
    [Fintype P] {k : ℕ} {C : Finset {U : UpperSet P // U ≠ ⊤}}
    (hC : C ∈ posetChainFinset {U : UpperSet P // U ≠ ⊤} k) :
    k ≤ Fintype.card P := by
  classical
  let emb := posetChainOrderEmbEquiv {U : UpperSet P // U ≠ ⊤} k ⟨C, hC⟩
  let φ : Fin k ↪o UpperSet P := emb.trans (OrderEmbedding.subtype _)
  have hdiff : ∀ i : Fin k, ∃ x : P,
      x ∈ (φ i : Set P) ∧ (∀ h : (i : ℕ) + 1 < k, x ∉ (φ ⟨i + 1, h⟩ : Set P)) := by
    intro i
    by_cases h : (i : ℕ) + 1 < k
    · have hlt : φ i < φ ⟨i + 1, h⟩ := φ.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
      obtain ⟨x, hx1, hx2⟩ := Set.exists_of_ssubset (UpperSet.coe_ssubset_coe.mpr hlt)
      exact ⟨x, hx1, fun _ ↦ hx2⟩
    · obtain ⟨x, hx⟩ := UpperSet.coe_nonempty.mpr (emb i).2
      exact ⟨x, hx, fun h' ↦ absurd h' h⟩
  let witness : Fin k → P := fun i ↦ (hdiff i).choose
  have hinj : Function.Injective witness := by
    intro i j hij
    by_contra hne
    have step : ∀ a b : Fin k, a < b → witness a = witness b → False := by
      intro a b hab heq
      have hlt_k : (a : ℕ) + 1 < k := Nat.lt_of_le_of_lt hab b.isLt
      have ha_not : witness a ∉ (φ ⟨a + 1, hlt_k⟩ : Set P) := (hdiff a).choose_spec.2 hlt_k
      have hb_mem : witness b ∈ (φ b : Set P) := (hdiff b).choose_spec.1
      have hsub : (φ b : Set P) ⊆ (φ ⟨a + 1, hlt_k⟩ : Set P) :=
        UpperSet.coe_subset_coe.mpr (φ.monotone (Fin.mk_le_mk.mpr hab))
      exact ha_not (hsub (heq ▸ hb_mem))
    rcases lt_or_gt_of_ne hne with h | h
    · exact step i j h hij
    · exact step j i h hij.symm
  simpa using Fintype.card_le_of_injective witness hinj

/-- Any chain of nonempty upper sets in a finite poset `P` has cardinality at most `|P|`, so
`posetChainCount {U : UpperSet P // U ≠ ⊤} k = 0` for `Fintype.card P < k`. -/
theorem posetChainCount_properUpperSet_eq_zero_of_gt {P : Type*} [PartialOrder P] [Fintype P]
    {k : ℕ} (hk : Fintype.card P < k) :
    posetChainCount {U : UpperSet P // U ≠ ⊤} k = 0 := by
  rw [posetChainCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro C hC
  exact absurd (card_le_of_mem_posetChainFinset_properUpperSet hC) (not_le_of_gt hk)

private noncomputable def upperSetChainFinset {P : Type*} [PartialOrder P] {t : ℕ}
    (f : P →o Fin (t + 1)) : Finset {U : UpperSet P // U ≠ ⊤} := by
  classical
  exact ((Finset.univ : Finset (Fin t)).image fun r : Fin t ↦
    ⟨{x : P | (r : ℕ) + 1 ≤ (f x : ℕ)}, fun _ _ hxy hx ↦
      le_trans hx (Fin.val_le_of_le (f.monotone hxy))⟩).subtype (· ≠ ⊤)

private lemma mem_upperSetChainFinset_iff {P : Type*} [PartialOrder P] {t : ℕ}
    (f : P →o Fin (t + 1)) (U : {U : UpperSet P // U ≠ ⊤}) :
    U ∈ upperSetChainFinset f ↔
      ∃ r : Fin t, (U.1 : Set P) = {x : P | (r : ℕ) + 1 ≤ (f x : ℕ)} := by
  classical
  rw [upperSetChainFinset, Finset.mem_subtype, Finset.mem_image]
  exact ⟨fun ⟨r, _, hr⟩ ↦ ⟨r, (congrArg (fun V : UpperSet P ↦ (V : Set P)) hr).symm⟩,
    fun ⟨r, hr⟩ ↦ ⟨r, Finset.mem_univ r, UpperSet.ext hr.symm⟩⟩

private lemma isChain_upperSetChainFinset {P : Type*} [PartialOrder P] {t : ℕ}
    (f : P →o Fin (t + 1)) :
    IsChain (· ≤ ·) ((upperSetChainFinset f : Finset {U : UpperSet P // U ≠ ⊤}) :
      Set {U : UpperSet P // U ≠ ⊤}) := by
  rintro U hU V hV _
  obtain ⟨r₁, hr₁⟩ := (mem_upperSetChainFinset_iff f U).mp hU
  obtain ⟨r₂, hr₂⟩ := (mem_upperSetChainFinset_iff f V).mp hV
  rcases le_total r₁ r₂ with h | h
  · left; change (V.1 : Set P) ⊆ (U.1 : Set P); rw [hr₁, hr₂]
    exact fun _ hx ↦ le_trans (Nat.succ_le_succ h) hx
  · right; change (U.1 : Set P) ⊆ (V.1 : Set P); rw [hr₁, hr₂]
    exact fun _ hx ↦ le_trans (Nat.succ_le_succ h) hx

private lemma card_upperSetChainFinset_le {P : Type*} [PartialOrder P] [Fintype P] {t : ℕ}
    (f : P →o Fin (t + 1)) : (upperSetChainFinset f).card ≤ Fintype.card P :=
  card_le_of_mem_posetChainFinset_properUpperSet
    (mem_posetChainFinset.mpr ⟨rfl, isChain_upperSetChainFinset f⟩)

private noncomputable def upperSetChainJumps {P : Type*} [PartialOrder P] {t : ℕ}
    (f : P →o Fin (t + 1)) : Finset (Fin t) := by
  classical
  exact Finset.univ.filter fun r : Fin t ↦
    (∃ x : P, (r : ℕ) + 1 ≤ (f x : ℕ)) ∧
      ∀ h : (r : ℕ) + 1 < t,
        ({x : P | (r : ℕ) + 1 ≤ (f x : ℕ)} : Set P) ≠
          {x : P | (r : ℕ) + 2 ≤ (f x : ℕ)}

private lemma mem_upperSetChainJumps_iff {P : Type*} [PartialOrder P] {t : ℕ}
    (f : P →o Fin (t + 1)) (r : Fin t) :
    r ∈ upperSetChainJumps f ↔ (∃ x : P, (f x : ℕ) = (r : ℕ) + 1) := by
  classical
  simp only [upperSetChainJumps, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨x, hx⟩, hstep⟩
    by_contra hnone
    push Not at hnone
    by_cases ht : (r : ℕ) + 1 < t
    · apply hstep ht
      ext y
      simp only [Set.mem_ofPred_eq]
      have hne : (f y : ℕ) ≠ (r : ℕ) + 1 := hnone y
      omega
    · have hx_le : (f x : ℕ) ≤ t := Nat.le_of_lt_succ (f x).isLt
      exact hnone x (by omega)
  · rintro ⟨x, hx⟩
    refine ⟨⟨x, by omega⟩, fun ht heq ↦ ?_⟩
    have hmem : x ∈ ({y : P | (r : ℕ) + 1 ≤ (f y : ℕ)} : Set P) := by simp [hx]
    rw [heq] at hmem
    simp only [Set.mem_ofPred_eq, hx] at hmem
    omega

private lemma exists_jump_eq_level {P : Type*} [PartialOrder P] [Finite P] {t : ℕ}
    (f : P →o Fin (t + 1)) {r₀ : Fin t}
    (hne : ({x : P | (r₀ : ℕ) + 1 ≤ (f x : ℕ)} : Set P).Nonempty) :
    ∃ r ∈ upperSetChainJumps f,
      ({x : P | (r : ℕ) + 1 ≤ (f x : ℕ)} : Set P) =
        {x : P | (r₀ : ℕ) + 1 ≤ (f x : ℕ)} := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let V : Finset ℕ := (Finset.univ.image fun x : P ↦ (f x : ℕ)).filter fun v ↦
    (r₀ : ℕ) + 1 ≤ v
  have hV : V.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨(f x₀ : ℕ), Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨x₀, Finset.mem_univ x₀, rfl⟩, hx₀⟩⟩
  let m := V.min' hV
  have hm_mem : m ∈ V := Finset.min'_mem V hV
  rw [Finset.mem_filter, Finset.mem_image] at hm_mem
  obtain ⟨⟨x₁, _, hx₁⟩, hm_ge⟩ := hm_mem
  have hx₁_lt : (f x₁ : ℕ) < t + 1 := (f x₁).isLt
  have hm_pos : 1 ≤ m := by omega
  let r : Fin t := ⟨m - 1, by omega⟩
  have hr_succ : (r : ℕ) + 1 = m := by dsimp [r]; omega
  refine ⟨r, (mem_upperSetChainJumps_iff f r).mpr ⟨x₁, by omega⟩, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, hr_succ]
  exact ⟨fun hx ↦ le_trans hm_ge hx, fun hx ↦ Finset.min'_le V (f x : ℕ)
    (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩, hx⟩)⟩

private lemma card_upperSetChainJumps_eq {P : Type*} [PartialOrder P] [Finite P] {t : ℕ}
    (f : P →o Fin (t + 1)) :
    (upperSetChainJumps f).card = (upperSetChainFinset f).card := by
  refine Finset.card_bij
    (fun r hr ↦
      ⟨⟨{x : P | (r : ℕ) + 1 ≤ (f x : ℕ)}, fun _ _ hxy hx ↦
          le_trans hx (Fin.val_le_of_le (f.monotone hxy))⟩,
        fun htop ↦ by
          obtain ⟨x, hx⟩ := (mem_upperSetChainJumps_iff f r).mp hr
          have hx' : x ∈ (⊤ : UpperSet P) := htop ▸ (show (r : ℕ) + 1 ≤ (f x : ℕ) by omega)
          exact UpperSet.notMem_top hx'⟩)
    (fun r _ ↦ (mem_upperSetChainFinset_iff f _).mpr ⟨r, rfl⟩)
    (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_)
    (fun U hU ↦ ?_)
  · obtain ⟨x₁, hx₁⟩ := (mem_upperSetChainJumps_iff f r₁).mp hr₁
    obtain ⟨x₂, hx₂⟩ := (mem_upperSetChainJumps_iff f r₂).mp hr₂
    have hset : ({x : P | (r₁ : ℕ) + 1 ≤ (f x : ℕ)} : Set P) =
        {x : P | (r₂ : ℕ) + 1 ≤ (f x : ℕ)} :=
      congrArg (fun V : {U : UpperSet P // U ≠ ⊤} ↦ (V.1 : Set P)) heq
    have h12 : (r₂ : ℕ) + 1 ≤ (f x₁ : ℕ) := by
      have hx1 : x₁ ∈ ({x : P | (r₁ : ℕ) + 1 ≤ (f x : ℕ)} : Set P) := by simp [hx₁]
      rw [hset] at hx1; exact hx1
    have h21 : (r₁ : ℕ) + 1 ≤ (f x₂ : ℕ) := by
      have hx2 : x₂ ∈ ({x : P | (r₂ : ℕ) + 1 ≤ (f x : ℕ)} : Set P) := by simp [hx₂]
      rw [← hset] at hx2; exact hx2
    exact Fin.ext (by omega)
  · obtain ⟨r₀, hr₀⟩ := (mem_upperSetChainFinset_iff f U).mp hU
    have hne : ({x : P | (r₀ : ℕ) + 1 ≤ (f x : ℕ)} : Set P).Nonempty :=
      hr₀ ▸ UpperSet.coe_nonempty.mpr U.2
    obtain ⟨r, hr, hset⟩ := exists_jump_eq_level f hne
    exact ⟨r, hr, Subtype.ext (UpperSet.ext (hset.trans hr₀.symm))⟩

private noncomputable def evalFromChainAndJumps {P : Type*} [PartialOrder P] [Fintype P]
    {k t : ℕ}
    (C : {C : Finset {U : UpperSet P // U ≠ ⊤} //
      C ∈ posetChainFinset {U : UpperSet P // U ≠ ⊤} k})
    (S : {S : Finset (Fin t) // S ∈ (Finset.univ : Finset (Fin t)).powersetCard k}) :
    P →o Fin (t + 1) := by
  classical
  let cEmb := posetChainOrderEmbEquiv {U : UpperSet P // U ≠ ⊤} k C
  let sEmb := S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2
  refine
    { toFun := fun x ↦
        Finset.univ.sup fun j : Fin k ↦
          if x ∈ (cEmb j).1 then ⟨(sEmb j : ℕ) + 1, Nat.succ_lt_succ (sEmb j).isLt⟩ else 0
      monotone' := fun x y hxy ↦ Finset.sup_mono_fun fun j _ ↦ ?_ }
  by_cases hx : x ∈ (cEmb j).1
  · have hy : y ∈ (cEmb j).1 := (cEmb j).1.upper hxy hx
    simp [hx, hy]
  · simp [hx]

private lemma evalFromChainAndJumps_eq_succ_iff {P : Type*} [PartialOrder P] [Fintype P]
    {k t : ℕ}
    (C : {C : Finset {U : UpperSet P // U ≠ ⊤} //
      C ∈ posetChainFinset {U : UpperSet P // U ≠ ⊤} k})
    (S : {S : Finset (Fin t) // S ∈ (Finset.univ : Finset (Fin t)).powersetCard k})
    (r : Fin t) (x : P) :
    (r : ℕ) + 1 ≤ (evalFromChainAndJumps C S x : ℕ) ↔
      ∃ j : Fin k, x ∈ ((posetChainOrderEmbEquiv {U : UpperSet P // U ≠ ⊤} k C j).1 : UpperSet P)
        ∧ r ≤ S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 j := by
  classical
  let cEmb := posetChainOrderEmbEquiv {U : UpperSet P // U ≠ ⊤} k C
  let sEmb := S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2
  change ((r.succ : Fin (t + 1)) : ℕ) ≤ (evalFromChainAndJumps C S x : ℕ) ↔ _
  rw [← Fin.le_iff_val_le_val]
  let g : Fin k → Fin (t + 1) := fun j ↦
    if x ∈ (cEmb j).1 then ⟨(sEmb j : ℕ) + 1, Nat.succ_lt_succ (sEmb j).isLt⟩ else 0
  have heval : evalFromChainAndJumps C S x = Finset.univ.sup g := rfl
  rw [heval]
  by_cases hk : k = 0
  · subst hk
    have hzero : Finset.univ.sup g = (0 : Fin (t + 1)) := by
      rw [Finset.univ_eq_empty, Finset.sup_empty]; rfl
    rw [hzero]
    constructor
    · intro hle
      have h0 : (r.succ : ℕ) ≤ ((0 : Fin (t + 1)) : ℕ) := Fin.val_le_of_le hle
      simp [Fin.val_succ] at h0
    · rintro ⟨j, _⟩
      exact Fin.elim0 j
  · constructor
    · intro hle
      have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup _ hne g
      rw [hj] at hle
      by_cases hx : x ∈ (cEmb j).1
      · have hle' : (r.succ : ℕ) ≤ (⟨(sEmb j : ℕ) + 1, Nat.succ_lt_succ (sEmb j).isLt⟩ :
            Fin (t + 1)) := by
          have hval := Fin.val_le_of_le hle
          dsimp [g] at hval
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h)] at hval
          exact hval
        exact ⟨j, hx, Fin.mk_le_mk.mp (by simpa [Fin.val_succ] using hle')⟩
      · have hval := Fin.val_le_of_le hle
        dsimp [g] at hval
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)] at hval
        change (r.succ : ℕ) ≤ 0 at hval
        simp [Fin.val_succ] at hval
    · rintro ⟨j, hjmem, hjr⟩
      have hjle : r.succ ≤ g j := by
        dsimp [g]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjmem h), Fin.le_iff_val_le_val]
        exact Nat.succ_le_succ (Fin.val_le_of_le hjr)
      exact le_trans hjle (Finset.le_sup (Finset.mem_univ j))

private lemma exists_evalFromChainAndJumps_eq {P : Type*} [PartialOrder P] [Fintype P]
    {k t : ℕ}
    (C : {C : Finset {U : UpperSet P // U ≠ ⊤} //
      C ∈ posetChainFinset {U : UpperSet P // U ≠ ⊤} k})
    (S : {S : Finset (Fin t) // S ∈ (Finset.univ : Finset (Fin t)).powersetCard k})
    (j₀ : Fin k) :
    ∃ x : P, (evalFromChainAndJumps C S x : ℕ) =
      (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 j₀ : ℕ) + 1 := by
  classical
  let cEmb := posetChainOrderEmbEquiv {U : UpperSet P // U ≠ ⊤} k C
  let sEmb := S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2
  have hx_exists : ∃ x : P, x ∈ (cEmb j₀).1 ∧ ∀ j : Fin k, j₀ < j → x ∉ (cEmb j).1 := by
    by_cases hk : (j₀ : ℕ) + 1 < k
    · let j₁ : Fin k := ⟨(j₀ : ℕ) + 1, hk⟩
      have hlt : cEmb j₀ < cEmb j₁ := cEmb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
      have hssub : ((cEmb j₁).1 : Set P) ⊂ ((cEmb j₀).1 : Set P) :=
        UpperSet.coe_ssubset_coe.mpr (Subtype.coe_lt_coe.mpr hlt)
      obtain ⟨x, hx0, hx1⟩ := Set.exists_of_ssubset hssub
      refine ⟨x, hx0, fun j hj hxj ↦ ?_⟩
      have hsub : ((cEmb j).1 : Set P) ⊆ ((cEmb j₁).1 : Set P) :=
        UpperSet.coe_subset_coe.mpr (Subtype.coe_le_coe.mpr (cEmb.monotone (Fin.mk_le_mk.mpr hj)))
      exact hx1 (hsub hxj)
    · obtain ⟨x, hx⟩ := UpperSet.coe_nonempty.mpr (cEmb j₀).2
      exact ⟨x, hx, fun j hj _ ↦ by have := j.isLt; omega⟩
  obtain ⟨x, hx0, hxgt⟩ := hx_exists
  refine ⟨x, ?_⟩
  have hle : (sEmb j₀ : ℕ) + 1 ≤ (evalFromChainAndJumps C S x : ℕ) :=
    (evalFromChainAndJumps_eq_succ_iff C S (sEmb j₀) x).mpr ⟨j₀, hx0, le_rfl⟩
  let topVal : Fin (t + 1) := ⟨(sEmb j₀ : ℕ) + 1, Nat.succ_lt_succ (sEmb j₀).isLt⟩
  have hge : evalFromChainAndJumps C S x ≤ topVal := by
    change Finset.univ.sup (fun j : Fin k ↦
      if x ∈ (cEmb j).1 then ⟨(sEmb j : ℕ) + 1, Nat.succ_lt_succ (sEmb j).isLt⟩ else 0) ≤ topVal
    refine Finset.sup_le fun j _ ↦ ?_
    by_cases hx : x ∈ (cEmb j).1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
      have hjle : j ≤ j₀ := by
        by_contra! hgt
        exact hxgt j hgt hx
      exact Fin.mk_le_mk.mpr (Nat.succ_le_succ (Fin.val_le_of_le (sEmb.monotone hjle)))
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
      exact Fin.zero_le _
  have hge_val : (evalFromChainAndJumps C S x : ℕ) ≤ (topVal : ℕ) := Fin.val_le_of_le hge
  have htop_val : (topVal : ℕ) = (sEmb j₀ : ℕ) + 1 := rfl
  have hs_eq : (sEmb j₀ : ℕ) = (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 j₀ : ℕ) :=
    rfl
  omega

private lemma orderHom_card_eq_sum_chainAndJumps (P : Type*) [PartialOrder P] [Fintype P]
    (t : ℕ) [Fintype (P →o Fin (t + 1))] :
    Fintype.card (P →o Fin (t + 1)) =
      ∑ k ∈ Finset.range (Fintype.card P + 1),
        posetChainCount {U : UpperSet P // U ≠ ⊤} k * t.choose k := by
  classical
  have hbij : ∀ k ∈ Finset.range (Fintype.card P + 1),
      ((Finset.univ : Finset (P →o Fin (t + 1))).filter
        fun f ↦ (upperSetChainFinset f).card = k).card =
        posetChainCount {U : UpperSet P // U ≠ ⊤} k * t.choose k := by
    intro k _
    rw [posetChainCount_def,
      show t.choose k = ((Finset.univ : Finset (Fin t)).powersetCard k).card by simp,
      ← Finset.card_product]
    refine Finset.card_bij
      (fun f _ ↦ (upperSetChainFinset f, upperSetChainJumps f))
      (fun f hf ↦ ?_) (fun f₁ hf₁ f₂ hf₂ heq ↦ ?_) (fun p hp ↦ ?_)
    · have hk : (upperSetChainFinset f).card = k := (Finset.mem_filter.mp hf).2
      exact Finset.mem_product.mpr ⟨mem_posetChainFinset.mpr ⟨hk, isChain_upperSetChainFinset f⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (card_upperSetChainJumps_eq f).trans hk⟩⟩
    · have hk₁ : (upperSetChainFinset f₁).card = k := (Finset.mem_filter.mp hf₁).2
      have hk₂ : (upperSetChainFinset f₂).card = k := (Finset.mem_filter.mp hf₂).2
      have hreconstruct : ∀ (f : P →o Fin (t + 1)) (hk : (upperSetChainFinset f).card = k),
          evalFromChainAndJumps
            ⟨upperSetChainFinset f, mem_posetChainFinset.mpr ⟨hk, isChain_upperSetChainFinset f⟩⟩
            ⟨upperSetChainJumps f, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
              (card_upperSetChainJumps_eq f).trans hk⟩⟩ = f := by
        intro f hk
        let C := upperSetChainFinset f
        let hC : C ∈ posetChainFinset {U : UpperSet P // U ≠ ⊤} k :=
          mem_posetChainFinset.mpr ⟨hk, isChain_upperSetChainFinset f⟩
        let S := upperSetChainJumps f
        let hS : S.card = k := (card_upperSetChainJumps_eq f).trans hk
        let cEmb := posetChainOrderEmbEquiv {U : UpperSet P // U ≠ ⊤} k ⟨C, hC⟩
        let sEmb : Fin k ↪o Fin t := S.orderEmbOfFin hS
        let ψ : Fin k ↪o {U : UpperSet P // U ≠ ⊤} :=
          OrderEmbedding.ofStrictMono
            (fun j ↦
              ⟨⟨{x : P | (sEmb j : ℕ) + 1 ≤ (f x : ℕ)},
                  fun _ _ hxy hx ↦ le_trans hx (Fin.val_le_of_le (f.monotone hxy))⟩,
                fun htop ↦ by
                  obtain ⟨x, hx⟩ := (mem_upperSetChainJumps_iff f (sEmb j)).mp
                    (Finset.orderEmbOfFin_mem S hS j)
                  have hx' : x ∈ (⊤ : UpperSet P) :=
                    htop ▸ (show (sEmb j : ℕ) + 1 ≤ (f x : ℕ) by omega)
                  exact UpperSet.notMem_top hx'⟩)
            (fun j₁ j₂ hj ↦ by
              have hsj : sEmb j₁ < sEmb j₂ := sEmb.strictMono hj
              obtain ⟨x, hx⟩ := (mem_upperSetChainJumps_iff f (sEmb j₁)).mp
                (Finset.orderEmbOfFin_mem S hS j₁)
              rw [Subtype.mk_lt_mk, ← UpperSet.coe_ssubset_coe, Set.ssubset_iff_subset_ne]
              refine ⟨fun y hy ↦ le_trans (Nat.succ_le_succ hsj.le) hy, fun heq' ↦ ?_⟩
              have hx1 : x ∈ ({y : P | (sEmb j₁ : ℕ) + 1 ≤ (f y : ℕ)} : Set P) := by simp [hx]
              change ({y : P | (sEmb j₂ : ℕ) + 1 ≤ (f y : ℕ)} : Set P) =
                {y : P | (sEmb j₁ : ℕ) + 1 ≤ (f y : ℕ)} at heq'
              rw [← heq'] at hx1; simp only [Set.mem_ofPred_eq, hx] at hx1
              have hsj_val : (sEmb j₁ : ℕ) < (sEmb j₂ : ℕ) := hsj; omega)
        have hmap : Finset.univ.map ψ.toEmbedding = C := by
          ext U; rw [Finset.mem_map, mem_upperSetChainFinset_iff]
          constructor
          · rintro ⟨j, _, rfl⟩; exact ⟨sEmb j, rfl⟩
          · rintro ⟨r₀, hr₀⟩
            obtain ⟨r, hr, hset⟩ := exists_jump_eq_level f (hr₀ ▸ UpperSet.coe_nonempty.mpr U.2)
            obtain ⟨j, rfl⟩ := show r ∈ Set.range sEmb by
              simpa [sEmb, Finset.range_orderEmbOfFin] using hr
            exact ⟨j, Finset.mem_univ j, Subtype.ext (UpperSet.ext (hset.trans hr₀.symm))⟩
        have hcEmb_eq : cEmb = ψ := by
          let C' : {D : Finset {U : UpperSet P // U ≠ ⊤} //
              D ∈ posetChainFinset {U : UpperSet P // U ≠ ⊤} k} :=
            ⟨Finset.univ.map ψ.toEmbedding, mem_posetChainFinset.mpr ⟨by simp, by
              rw [Finset.coe_map, Finset.coe_univ, Set.image_univ]
              exact ψ.monotone.isChain_range⟩⟩
          have hC'_eq : C' = ⟨C, hC⟩ := Subtype.ext hmap
          change posetChainOrderEmbEquiv {U : UpperSet P // U ≠ ⊤} k ⟨C, hC⟩ = ψ
          rw [← hC'_eq]; exact (posetChainOrderEmbEquiv {U : UpperSet P // U ≠ ⊤} k).right_inv ψ
        ext x
        have hc_val : ∀ j : Fin k,
            ((cEmb j).1 : Set P) = {y : P | (sEmb j : ℕ) + 1 ≤ (f y : ℕ)} :=
          fun j ↦ congrArg (fun V : {U : UpperSet P // U ≠ ⊤} ↦ (V.1 : Set P))
            (congrArg (fun φ : Fin k ↪o {U : UpperSet P // U ≠ ⊤} ↦ φ j) hcEmb_eq)
        have hset_x : ∀ j : Fin k, x ∈ (cEmb j).1 ↔ (sEmb j : ℕ) + 1 ≤ (f x : ℕ) := fun j ↦ by
          change x ∈ ((cEmb j).1 : Set P) ↔ _; rw [hc_val j, Set.mem_ofPred_eq]
        let term : Fin k → Fin (t + 1) := fun j ↦
          if x ∈ (cEmb j).1 then ⟨(sEmb j : ℕ) + 1, Nat.succ_lt_succ (sEmb j).isLt⟩ else 0
        have hlhs : (evalFromChainAndJumps ⟨C, hC⟩
            ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩⟩ x : ℕ) =
            ((Finset.univ.sup term : Fin (t + 1)) : ℕ) := rfl
        rw [hlhs]
        apply le_antisymm
        · refine Fin.val_le_of_le (Finset.sup_le fun j _ ↦ ?_)
          dsimp [term]
          by_cases hx : x ∈ (cEmb j).1
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), Fin.le_iff_val_le_val]
            exact (hset_x j).mp hx
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]; exact Fin.zero_le _
        · by_cases hfx : (f x : ℕ) = 0
          · simp [hfx]
          · have hfx_pos : 1 ≤ (f x : ℕ) := Nat.pos_of_ne_zero hfx
            have hfx_lt : (f x : ℕ) < t + 1 := (f x).isLt
            let r : Fin t := ⟨(f x : ℕ) - 1, by omega⟩
            obtain ⟨j₀, hj₀⟩ := show r ∈ Set.range sEmb by
              simpa [sEmb, Finset.range_orderEmbOfFin] using
                (mem_upperSetChainJumps_iff f r).mpr ⟨x, by dsimp [r]; omega⟩
            have hj₀_mem : x ∈ (cEmb j₀).1 :=
              (hset_x j₀).mpr (by rw [hj₀]; dsimp [r]; omega)
            have hval : (f x : ℕ) = (sEmb j₀ : ℕ) + 1 := by rw [hj₀]; dsimp [r]; omega
            have hsup := Finset.le_sup (f := term) (Finset.mem_univ j₀)
            have hterm0 : term j₀ = ⟨(sEmb j₀ : ℕ) + 1, Nat.succ_lt_succ (sEmb j₀).isLt⟩ := by
              dsimp [term]
              exact ite_eq_left_iff.mpr fun h ↦ absurd hj₀_mem h
            rw [hterm0] at hsup
            have hsup_val := Fin.val_le_of_le hsup
            change (sEmb j₀ : ℕ) + 1 ≤ ((Finset.univ.sup term : Fin (t + 1)) : ℕ) at hsup_val
            omega
      have hC_eq : upperSetChainFinset f₁ = upperSetChainFinset f₂ := congrArg Prod.fst heq
      have hS_eq : upperSetChainJumps f₁ = upperSetChainJumps f₂ := congrArg Prod.snd heq
      rw [← hreconstruct f₁ hk₁, ← hreconstruct f₂ hk₂]
      congr 1 <;> exact Subtype.ext (by assumption)
    · rcases p with ⟨C, S⟩; rw [Finset.mem_product] at hp
      let C' : {D : Finset {U : UpperSet P // U ≠ ⊤} //
          D ∈ posetChainFinset {U : UpperSet P // U ≠ ⊤} k} := ⟨C, hp.1⟩
      let S' : {T : Finset (Fin t) // T ∈ (Finset.univ : Finset (Fin t)).powersetCard k} :=
        ⟨S, hp.2⟩
      let f := evalFromChainAndJumps C' S'
      let cEmb := posetChainOrderEmbEquiv {U : UpperSet P // U ≠ ⊤} k C'
      let sEmb := S'.1.orderEmbOfFin (Finset.mem_powersetCard.mp S'.2).2
      have hS_eq : upperSetChainJumps f = S := by
        ext r; rw [mem_upperSetChainJumps_iff]
        constructor
        · rintro ⟨x, hx⟩
          obtain ⟨j, hjmem, hjr⟩ := (evalFromChainAndJumps_eq_succ_iff C' S' r x).mp hx.ge
          by_contra hnot
          have hlt : r < sEmb j := lt_of_le_of_ne hjr fun heq ↦
            hnot (heq ▸ Finset.orderEmbOfFin_mem S'.1 _ j)
          have hx_le : (sEmb j : ℕ) + 1 ≤ (f x : ℕ) :=
            (evalFromChainAndJumps_eq_succ_iff C' S' (sEmb j) x).mpr ⟨j, hjmem, le_rfl⟩
          have : (r : ℕ) < (sEmb j : ℕ) := hlt; omega
        · intro hr
          obtain ⟨j₀, rfl⟩ := show r ∈ Set.range sEmb by
            simpa [sEmb, Finset.range_orderEmbOfFin] using hr
          exact exists_evalFromChainAndJumps_eq C' S' j₀
      have hc_level : ∀ j₀ : Fin k,
          ({x : P | (sEmb j₀ : ℕ) + 1 ≤ (f x : ℕ)} : Set P) = ((cEmb j₀).1 : Set P) := by
        intro j₀; ext x
        rw [Set.mem_ofPred_eq, evalFromChainAndJumps_eq_succ_iff C' S' (sEmb j₀) x]
        exact ⟨fun ⟨j, hjmem, hjr⟩ ↦ (UpperSet.coe_subset_coe.mpr
            (Subtype.coe_le_coe.mpr (cEmb.monotone (sEmb.le_iff_le.mp hjr)))) hjmem,
          fun hx ↦ ⟨j₀, hx, le_rfl⟩⟩
      have hC_eq : upperSetChainFinset f = C := by
        ext U; rw [mem_upperSetChainFinset_iff]
        have hinv : Finset.univ.map cEmb.toEmbedding = C :=
          congrArg Subtype.val ((posetChainOrderEmbEquiv {U : UpperSet P // U ≠ ⊤} k).left_inv C')
        constructor
        · rintro ⟨r₀, hr₀⟩
          obtain ⟨r, hr, hset⟩ := exists_jump_eq_level f (hr₀ ▸ UpperSet.coe_nonempty.mpr U.2)
          rw [hS_eq] at hr
          obtain ⟨j₀, rfl⟩ := show r ∈ Set.range sEmb by
            simpa [sEmb, Finset.range_orderEmbOfFin] using hr
          have hU_eq : U = cEmb j₀ :=
            Subtype.ext (UpperSet.ext (hr₀.trans (hset.symm.trans (hc_level j₀))))
          rw [hU_eq, ← hinv, Finset.mem_map]; exact ⟨j₀, Finset.mem_univ j₀, rfl⟩
        · intro hU
          rw [← hinv, Finset.mem_map] at hU; obtain ⟨j₀, _, hj₀⟩ := hU
          have hj₀' : (cEmb j₀ : {U : UpperSet P // U ≠ ⊤}) = U := hj₀
          exact ⟨sEmb j₀, (hc_level j₀).symm ▸ congrArg (fun V : {U : UpperSet P // U ≠ ⊤} ↦
            (V.1 : Set P)) hj₀'.symm⟩
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_⟩, Prod.ext hC_eq hS_eq⟩
      rw [hC_eq]; exact (mem_posetChainFinset.mp hp.1).1
  rw [← Finset.card_univ, ← Finset.sum_congr rfl hbij, ← Finset.card_biUnion]
  · congr 1; ext f
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      true_and]
    exact ⟨fun _ ↦ ⟨(upperSetChainFinset f).card,
      Nat.lt_succ_of_le (card_upperSetChainFinset_le f), rfl⟩, fun _ ↦ trivial⟩
  · intro i _ j _ hij
    change Disjoint ((Finset.univ : Finset (P →o Fin (t + 1))).filter
        fun f ↦ (upperSetChainFinset f).card = i)
      ((Finset.univ : Finset (P →o Fin (t + 1))).filter
        fun f ↦ (upperSetChainFinset f).card = j)
    rw [Finset.disjoint_left]; intro f hfi hfj
    exact hij ((Finset.mem_filter.mp hfi).2.symm.trans (Finset.mem_filter.mp hfj).2)

/-- Stanley's canonical triangulation dilation count for the order polytope $\mathcal{O}(P)$:
$|t \mathcal{O}(P) \cap \mathbb{Z}^P| = \sum_{k=0}^{|P|} c_k(\mathcal{U}(P) \setminus \{\emptyset\})
\binom{t}{k}$. -/
theorem orderPolytopeLatticeCount_eq_sum_properUpperSet_posetChainCount (P : Type*)
    [PartialOrder P] [Fintype P] (t : ℕ) :
    orderPolytopeLatticeCount P t =
      ∑ k ∈ Finset.range (Fintype.card P + 1),
        posetChainCount {U : UpperSet P // U ≠ ⊤} k * t.choose k := by
  classical
  let _ : Finite (P →o Fin (t + 1)) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype (P →o Fin (t + 1)) := Fintype.ofFinite (P →o Fin (t + 1))
  rw [orderPolytopeLatticeCount_eq_card_orderHom, Nat.card_eq_fintype_card]
  exact orderHom_card_eq_sum_chainAndJumps P t

private lemma one_sub_X_pow_succ_mul_choose_series (k : ℕ) :
    (1 - PowerSeries.X) ^ (k + 1) * PowerSeries.mk (fun t ↦ (t.choose k : ℝ)) =
      PowerSeries.X ^ k := by
  induction k with
  | zero =>
    ext t
    rw [pow_one, pow_zero, sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rcases t with _ | t
    · simp
    · rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk]; simp
  | succ k ih =>
    have hshift : (1 - PowerSeries.X) *
        PowerSeries.mk (fun t ↦ (t.choose (k + 1) : ℝ)) =
        PowerSeries.X * PowerSeries.mk (fun t ↦ (t.choose k : ℝ)) := by
      ext t; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk]
      rcases t with _ | t
      · simp [Nat.choose_zero_succ]
      · rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_X_pow_mul,
          PowerSeries.coeff_mk, PowerSeries.coeff_mk, Nat.choose_succ_succ]
        push_cast; ring
    calc
      (1 - PowerSeries.X) ^ (k + 2) * PowerSeries.mk (fun t ↦ (t.choose (k + 1) : ℝ))
          = (1 - PowerSeries.X) ^ (k + 1) *
              ((1 - PowerSeries.X) * PowerSeries.mk (fun t ↦ (t.choose (k + 1) : ℝ))) := by
        rw [pow_succ, mul_assoc]
      _ = (1 - PowerSeries.X) ^ (k + 1) *
            (PowerSeries.X * PowerSeries.mk (fun t ↦ (t.choose k : ℝ))) := by rw [hshift]
      _ = PowerSeries.X *
            ((1 - PowerSeries.X) ^ (k + 1) * PowerSeries.mk (fun t ↦ (t.choose k : ℝ))) := by
        rw [← mul_assoc, mul_comm ((1 - PowerSeries.X) ^ (k + 1)) PowerSeries.X, mul_assoc]
      _ = PowerSeries.X * PowerSeries.X ^ k := by rw [ih]
      _ = PowerSeries.X ^ (k + 1) := by rw [pow_succ']

/-- Stanley's canonical triangulation chain-count formula for the $h^*$-polynomial of the order
polytope $\mathcal{O}(P)$:
$h^*(\mathcal{O}(P); X) = \sum_{k=0}^{|P|} c_k(\mathcal{U}(P) \setminus \{\emptyset\}) X^k
(1 - X)^{|P| - k}$. -/
theorem orderPolytopeHStarPoly_eq_sum_properUpperSet_posetChainCount (P : Type*)
    [PartialOrder P] [Fintype P] :
    orderPolytopeHStarPoly P =
      ∑ k ∈ Finset.range (Fintype.card P + 1),
        Polynomial.C (posetChainCount {U : UpperSet P // U ≠ ⊤} k : ℝ) *
          Polynomial.X ^ k * (1 - Polynomial.X) ^ (Fintype.card P - k) := by
  set rhs : ℝ[X] := ∑ k ∈ Finset.range (Fintype.card P + 1),
    Polynomial.C (posetChainCount {U : UpperSet P // U ≠ ⊤} k : ℝ) *
      Polynomial.X ^ k * (1 - Polynomial.X) ^ (Fintype.card P - k)
  have hps : (orderPolytopeHStarPoly P : PowerSeries ℝ) = (rhs : PowerSeries ℝ) := by
    rw [← one_sub_X_pow_mul_orderPolytopeEhrhartSeries]
    have hehr : orderPolytopeEhrhartSeries P =
        ∑ k ∈ Finset.range (Fintype.card P + 1),
          PowerSeries.C (posetChainCount {U : UpperSet P // U ≠ ⊤} k : ℝ) *
            PowerSeries.mk (fun t ↦ (t.choose k : ℝ)) := by
      ext t
      rw [coeff_orderPolytopeEhrhartSeries,
        orderPolytopeLatticeCount_eq_sum_properUpperSet_posetChainCount, map_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, Nat.cast_mul]
    have hrhs : (rhs : PowerSeries ℝ) =
        ∑ k ∈ Finset.range (Fintype.card P + 1),
          PowerSeries.C (posetChainCount {U : UpperSet P // U ≠ ⊤} k : ℝ) *
            PowerSeries.X ^ k * (1 - PowerSeries.X) ^ (Fintype.card P - k) := by
      change (Polynomial.coeToPowerSeries.ringHom rhs) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_mul, map_pow, map_pow, map_sub, map_one,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C, Polynomial.coe_X]
    rw [hehr, Finset.mul_sum, hrhs]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ Fintype.card P := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsplit : Fintype.card P + 1 = (Fintype.card P - k) + (k + 1) := by omega
    calc
      (1 - PowerSeries.X) ^ (Fintype.card P + 1) *
          (PowerSeries.C (posetChainCount {U : UpperSet P // U ≠ ⊤} k : ℝ) *
            PowerSeries.mk (fun t ↦ (t.choose k : ℝ)))
          = PowerSeries.C (posetChainCount {U : UpperSet P // U ≠ ⊤} k : ℝ) *
              ((1 - PowerSeries.X) ^ (Fintype.card P - k) *
                ((1 - PowerSeries.X) ^ (k + 1) *
                  PowerSeries.mk (fun t ↦ (t.choose k : ℝ)))) := by
        rw [hsplit, pow_add]; ring
      _ = PowerSeries.C (posetChainCount {U : UpperSet P // U ≠ ⊤} k : ℝ) *
            PowerSeries.X ^ k * (1 - PowerSeries.X) ^ (Fintype.card P - k) := by
        rw [one_sub_X_pow_succ_mul_choose_series]; ring
  exact Polynomial.coe_inj.mp hps

/-- Coefficient form of Stanley's canonical triangulation formula using the chain polynomial
`Order.posetChainPoly {U : UpperSet P // U ≠ ⊤}`. -/
theorem orderPolytopeHStarPoly_eq_sum_coeff_properUpperSet_posetChainPoly (P : Type*)
    [PartialOrder P] [Fintype P] :
    orderPolytopeHStarPoly P =
      ∑ k ∈ Finset.range (Fintype.card P + 1),
        Polynomial.C ((posetChainPoly {U : UpperSet P // U ≠ ⊤}).coeff k) *
          Polynomial.X ^ k * (1 - Polynomial.X) ^ (Fintype.card P - k) := by
  rw [orderPolytopeHStarPoly_eq_sum_properUpperSet_posetChainCount]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_posetChainPoly]

/-- Full `UpperSet P` chain-count formula for `Order.orderPolytopeHStarPoly P`, obtained from the
proper upper-set formula and the top-element factorization `posetChainCount (UpperSet P) (k + 1) =
posetChainCount {U : UpperSet P // U ≠ ⊤} (k + 1) + posetChainCount {U : UpperSet P // U ≠ ⊤} k`. -/
theorem orderPolytopeHStarPoly_eq_sum_upperSet_posetChainCount (P : Type*)
    [PartialOrder P] [Fintype P] :
    orderPolytopeHStarPoly P =
      ∑ m ∈ Finset.range (Fintype.card P + 2),
        Polynomial.C (posetChainCount (UpperSet P) m : ℝ) *
          Polynomial.X ^ m * (1 - Polynomial.X) ^ (Fintype.card P + 1 - m) := by
  let d := Fintype.card P
  let Q' := {U : UpperSet P // U ≠ ⊤}
  have hzero : posetChainCount Q' (d + 1) = 0 :=
    posetChainCount_properUpperSet_eq_zero_of_gt (Nat.lt_succ_self d)
  have hsum :
      ∑ m ∈ Finset.range (d + 2),
          Polynomial.C (posetChainCount (UpperSet P) m : ℝ) *
            Polynomial.X ^ m * (1 - Polynomial.X) ^ (d + 1 - m)
        = (1 - Polynomial.X) ^ (d + 1) +
            ∑ k ∈ Finset.range (d + 1),
              Polynomial.C (posetChainCount Q' (k + 1) : ℝ) *
                Polynomial.X ^ (k + 1) * (1 - Polynomial.X) ^ (d - k) +
            ∑ k ∈ Finset.range (d + 1),
              Polynomial.C (posetChainCount Q' k : ℝ) *
                Polynomial.X ^ (k + 1) * (1 - Polynomial.X) ^ (d - k) := by
    rw [Finset.sum_range_succ']
    simp only [posetChainCount_zero, Nat.cast_one, map_one, pow_zero, mul_one, one_mul,
      Nat.sub_zero, Nat.add_sub_add_right]
    have hsplit :
        ∑ k ∈ Finset.range (d + 1),
            Polynomial.C (posetChainCount (UpperSet P) (k + 1) : ℝ) *
              Polynomial.X ^ (k + 1) * (1 - Polynomial.X) ^ (d - k)
          = ∑ k ∈ Finset.range (d + 1),
              Polynomial.C (posetChainCount Q' (k + 1) : ℝ) *
                Polynomial.X ^ (k + 1) * (1 - Polynomial.X) ^ (d - k) +
            ∑ k ∈ Finset.range (d + 1),
              Polynomial.C (posetChainCount Q' k : ℝ) *
                Polynomial.X ^ (k + 1) * (1 - Polynomial.X) ^ (d - k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [posetChainCount_succ_eq_add_subtype_ne_top (UpperSet P) k, Nat.cast_add, map_add]
      ring
    rw [hsplit]; ring
  have hleft :
      (1 - Polynomial.X) ^ (d + 1) +
          ∑ k ∈ Finset.range (d + 1),
            Polynomial.C (posetChainCount Q' (k + 1) : ℝ) *
              Polynomial.X ^ (k + 1) * (1 - Polynomial.X) ^ (d - k)
        = (1 - Polynomial.X) *
            ∑ k ∈ Finset.range (d + 1),
              Polynomial.C (posetChainCount Q' k : ℝ) *
                Polynomial.X ^ k * (1 - Polynomial.X) ^ (d - k) := by
    have hdrop :
        ∑ k ∈ Finset.range (d + 1),
            Polynomial.C (posetChainCount Q' (k + 1) : ℝ) *
              Polynomial.X ^ (k + 1) * (1 - Polynomial.X) ^ (d - k)
          = ∑ k ∈ Finset.range d,
              Polynomial.C (posetChainCount Q' (k + 1) : ℝ) *
                Polynomial.X ^ (k + 1) * (1 - Polynomial.X) ^ (d + 1 - (k + 1)) := by
      rw [Finset.sum_range_succ, hzero, Nat.cast_zero, map_zero, zero_mul, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.add_sub_add_right]
    have hrhs_expand :
        (1 - Polynomial.X) *
            ∑ k ∈ Finset.range (d + 1),
              Polynomial.C (posetChainCount Q' k : ℝ) *
                Polynomial.X ^ k * (1 - Polynomial.X) ^ (d - k)
          = (1 - Polynomial.X) ^ (d + 1) +
              ∑ k ∈ Finset.range d,
                Polynomial.C (posetChainCount Q' (k + 1) : ℝ) *
                  Polynomial.X ^ (k + 1) * (1 - Polynomial.X) ^ (d + 1 - (k + 1)) := by
      rw [Finset.mul_sum, Finset.sum_range_succ']
      simp only [posetChainCount_zero, Nat.cast_one, map_one, pow_zero, mul_one, one_mul,
        Nat.sub_zero]
      have hterm0 : ((1 : ℝ[X]) - Polynomial.X) * ((1 : ℝ[X]) - Polynomial.X) ^ d =
          ((1 : ℝ[X]) - Polynomial.X) ^ (d + 1) := by rw [pow_succ']
      rw [hterm0, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < d := Finset.mem_range.mp hk
      have hsub : d + 1 - (k + 1) = (d - (k + 1)) + 1 := by omega
      rw [hsub, pow_succ']; ring
    rw [hdrop, hrhs_expand]
  have hright :
      ∑ k ∈ Finset.range (d + 1),
          Polynomial.C (posetChainCount Q' k : ℝ) *
            Polynomial.X ^ (k + 1) * (1 - Polynomial.X) ^ (d - k)
        = Polynomial.X *
            ∑ k ∈ Finset.range (d + 1),
              Polynomial.C (posetChainCount Q' k : ℝ) *
                Polynomial.X ^ k * (1 - Polynomial.X) ^ (d - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ']; ring
  rw [hsum, hleft, hright, ← add_mul, sub_add_cancel, one_mul,
    ← orderPolytopeHStarPoly_eq_sum_properUpperSet_posetChainCount]

private noncomputable def upperSetFinTwoOrderIso : UpperSet (Fin 2) ≃o Fin 3 := by
  classical
  let mid : UpperSet (Fin 2) := ⟨{1}, fun x y hxy hx ↦ by
    have hx' : x = 1 := hx
    subst hx'
    fin_cases y <;> simp_all⟩
  have hmid0 : (0 : Fin 2) ∉ mid := by change (0 : Fin 2) ∉ ({1} : Set (Fin 2)); simp
  have hmid1 : (1 : Fin 2) ∈ mid := by change (1 : Fin 2) ∈ ({1} : Set (Fin 2)); simp
  refine
    { toFun := fun U ↦ if (0 : Fin 2) ∈ U then 0 else if (1 : Fin 2) ∈ U then 1 else 2
      invFun := fun i ↦ match i with
        | 0 => ⊥
        | 1 => mid
        | 2 => ⊤
      left_inv := fun U ↦ ?_
      right_inv := fun i ↦ ?_
      map_rel_iff' := fun {U V} ↦ ?_ }
  · ext x
    by_cases h0 : (0 : Fin 2) ∈ U
    · simp only [h0, ite_true]
      exact ⟨fun _ ↦ U.upper (Fin.zero_le x) h0, fun _ ↦ trivial⟩
    · by_cases h1 : (1 : Fin 2) ∈ U
      · simp only [h0, h1, ite_false, ite_true]
        fin_cases x <;> simp [h0, h1, hmid0, hmid1]
      · simp only [h0, h1, ite_false]
        fin_cases x <;> simp [h0, h1]
  · fin_cases i <;> simp [hmid0, hmid1]
  · change (if (0 : Fin 2) ∈ U then (0 : Fin 3) else if (1 : Fin 2) ∈ U then 1 else 2) ≤
      (if (0 : Fin 2) ∈ V then (0 : Fin 3) else if (1 : Fin 2) ∈ V then 1 else 2) ↔
      (V : Set (Fin 2)) ⊆ (U : Set (Fin 2))
    constructor
    · intro hUV x hxV
      fin_cases x
      · by_cases hU0 : (0 : Fin 2) ∈ U <;> by_cases hV0 : (0 : Fin 2) ∈ V
        · exact hU0
        · exact absurd hxV hV0
        · by_cases hU1 : (1 : Fin 2) ∈ U <;> simp [hU0, hV0, hU1] at hUV
        · exact absurd hxV hV0
      · by_cases hU0 : (0 : Fin 2) ∈ U
        · exact U.upper (by decide : (0 : Fin 2) ≤ 1) hU0
        · by_cases hU1 : (1 : Fin 2) ∈ U
          · exact hU1
          · by_cases hV0 : (0 : Fin 2) ∈ V <;> by_cases hV1 : (1 : Fin 2) ∈ V <;>
              simp [hU0, hU1, hV0, hV1] at hUV
            exact absurd hxV hV1
    · intro hsub
      by_cases hU0 : (0 : Fin 2) ∈ U
      · simp only [hU0, ite_true]; exact Fin.zero_le _
      · by_cases hV0 : (0 : Fin 2) ∈ V
        · exact absurd (hsub hV0) hU0
        · by_cases hU1 : (1 : Fin 2) ∈ U <;> by_cases hV1 : (1 : Fin 2) ∈ V
          · simp only [hU0, hV0, hU1, hV1, ite_false, ite_true, le_refl]
          · simp only [hU0, hV0, hU1, hV1, ite_false, ite_true]; exact by decide
          · exact absurd (hsub hV1) hU1
          · simp only [hU0, hV0, hU1, hV1, ite_false, le_refl]

/-- Benchmark verification on the 2-element chain `Fin 2`: `UpperSet (Fin 2)` is a 3-element chain,
so its chain polynomial is `(1 + X) ^ 3 = 1 + 3 * X + 3 * X ^ 2 + X ^ 3`. -/
theorem posetChainPoly_upperSet_fin_two :
    posetChainPoly (UpperSet (Fin 2)) =
      (1 : ℝ[X]) + 3 * Polynomial.X + 3 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  rw [upperSetFinTwoOrderIso.posetChainPoly_eq, posetChainPoly_of_linearOrder,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  ring

end StanleyTriangulation

end Order
