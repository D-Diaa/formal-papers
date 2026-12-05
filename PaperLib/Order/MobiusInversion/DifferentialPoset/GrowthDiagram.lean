module

public import PaperLib.Order.MobiusInversion.DifferentialPoset.FinLowerSet
public import PaperLib.Order.MobiusInversion.DifferentialPoset.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Biweighted Dual Graded Graphs, R-Correspondences, and Fomin's Growth Diagrams

This module develops Fomin's biweighted dual graded graphs, local `R`-correspondences, and
computable growth diagrams on `PaperLib.FinLowerSet B` (Fomin 1994, 1995; Stanley 1988, 1990):

1. **Order-isomorphism transport and constructive insertion diamonds**:
   `PaperLib.FinLowerSet.mapOrderIso` and `PaperLib.FinLowerSet.isInsertionPoint_insertPoint_of_ne`.
2. **Biweighted dual graded graphs**: `PaperLib.Order.IsDifferentialBiweight`,
   `PaperLib.Order.IsDifferentialWeight`, swap/product characterizations, and equivalence with
   `PaperLib.Order.IsDifferentialPoset r (PaperLib.FinLowerSet B)`.
3. **Biweighted `R`-correspondences**: `PaperLib.Order.DownEdge`, `PaperLib.Order.UpEdge`,
   `PaperLib.Order.BiweightedRCorrespondence`, `PaperLib.Order.RCorrespondence`, and equivalence
   with `PaperLib.Order.IsDifferentialBiweight`.
4. **Cover edges and computable Fomin cell transition**: `PaperLib.FinLowerSet.CoverEdge` and
   `PaperLib.Order.biweightedCellStep` (all six cases, constructively preserving edge colors).
5. **Growth diagrams**: `PaperLib.Order.IsGenPermMatrix`, `PaperLib.Order.CoverChain`,
   `PaperLib.Order.GrowthDiagram`, and computable `PaperLib.Order.growthDiagram` with boundary
   and cell-step recurrences.

All theorems in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `PaperLib.FinLowerSet.mapOrderIso`, `PaperLib.FinLowerSet.isInsertionPoint_insertPoint_of_ne`,
  `PaperLib.FinLowerSet.insertPoint_insertPoint_comm`,
  `PaperLib.FinLowerSet.insertPoint_insertPoint_eq_sup`
- `PaperLib.Order.IsDifferentialBiweight`, `PaperLib.Order.IsDifferentialWeight`,
  `PaperLib.Order.isDifferentialWeight_iff`, `PaperLib.Order.isDifferentialBiweight_swap`,
  `PaperLib.Order.isDifferentialBiweight_mul_iff`,
  `PaperLib.Order.isDifferentialWeight_const_one_iff_isDifferentialPoset`
- `PaperLib.Order.DownEdge`, `PaperLib.Order.UpEdge`,
  `PaperLib.Order.BiweightedRCorrespondence`, `PaperLib.Order.RCorrespondence`,
  `PaperLib.Order.BiweightedRCorrespondence.finite_isInsertionPoint`,
  `PaperLib.Order.BiweightedRCorrespondence.isDifferentialBiweight`,
  `PaperLib.Order.IsDifferentialBiweight.nonempty_biweightedRCorrespondence`
- `PaperLib.FinLowerSet.CoverEdge`, `PaperLib.FinLowerSet.CoverEdge.isRefl`,
  `PaperLib.FinLowerSet.CoverEdge.le`, `PaperLib.FinLowerSet.CoverEdge.cast`,
  `PaperLib.FinLowerSet.CoverEdge.mapOrderIso`
- `PaperLib.Order.CellOutput`, `PaperLib.Order.biweightedCellStep`
- `PaperLib.Order.IsGenPermMatrix`, `PaperLib.Order.CoverChain`, `PaperLib.Order.GrowthDiagram`,
  `PaperLib.Order.growthDiagram`, `PaperLib.Order.growthDiagram_node_zero_left`,
  `PaperLib.Order.growthDiagram_node_zero_bottom`, `PaperLib.Order.growthDiagram_cell_step`
-/

public section

namespace PaperLib

/-! ### 1. Order-Isomorphism Transport and Constructive Insertion Diamonds -/

namespace FinLowerSet
section MapOrderIso
variable {P Q : Type*} [Preorder P] [Preorder Q]

/-- Computable transport of finite lower sets along an order isomorphism `e : P ≃o Q`. -/
def mapOrderIso (e : P ≃o Q) : FinLowerSet P ≃o FinLowerSet Q where
  toFun I := ⟨I.carrier.map e.toEquiv.toEmbedding, by
    intro a b hba ha
    rw [Finset.coe_map, Set.mem_image] at ha ⊢
    obtain ⟨x, hx, rfl⟩ := ha
    exact ⟨e.symm b, I.lower (e.le_iff_le.mp (by simpa using hba)) hx, e.apply_symm_apply b⟩⟩
  invFun J := ⟨J.carrier.map e.symm.toEquiv.toEmbedding, by
    intro a b hba ha
    rw [Finset.coe_map, Set.mem_image] at ha ⊢
    obtain ⟨x, hx, rfl⟩ := ha
    exact ⟨e b, J.lower (e.symm.le_iff_le.mp (by simpa using hba)) hx, e.symm_apply_apply b⟩⟩
  left_inv I := by
    ext x; change x ∈ (I.carrier.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding ↔ _; simp
  right_inv J := by
    ext y; change y ∈ (J.carrier.map e.symm.toEquiv.toEmbedding).map e.toEquiv.toEmbedding ↔ _; simp
  map_rel_iff' {I J} := by
    refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
    · obtain ⟨x', hx', hxx'⟩ := Finset.mem_map.mp (h (Finset.mem_map_of_mem _ hx))
      exact (e.injective hxx') ▸ hx'
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_map_of_mem _ (h hx)

@[simp, grind =] lemma mem_mapOrderIso_iff (e : P ≃o Q) {I : FinLowerSet P} {y : Q} :
    y ∈ mapOrderIso e I ↔ e.symm y ∈ I := by
  change y ∈ I.carrier.map e.toEquiv.toEmbedding ↔ e.symm y ∈ I.carrier
  rw [Finset.mem_map]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx, fun h ↦ ⟨e.symm y, h, e.apply_symm_apply y⟩⟩

@[grind =] lemma apply_mem_mapOrderIso_iff (e : P ≃o Q) {I : FinLowerSet P} {x : P} :
    e x ∈ mapOrderIso e I ↔ x ∈ I := by rw [mem_mapOrderIso_iff, e.symm_apply_apply]

@[simp, grind =] lemma mapOrderIso_symm (e : P ≃o Q) :
    (mapOrderIso e).symm = mapOrderIso e.symm := by rfl

@[grind =] lemma mapOrderIso_bot (e : P ≃o Q) :
    mapOrderIso e (⊥ : FinLowerSet P) = ⊥ := by ext y; simp

end MapOrderIso

section MapOrderIsoPartialOrder
variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- Order isomorphisms preserve and reflect maximal elements of finite lower sets. -/
@[grind =] theorem maximal_mapOrderIso_iff (e : P ≃o Q) {I : FinLowerSet P} {x : P} :
    Maximal (· ∈ mapOrderIso e I) (e x) ↔ Maximal (· ∈ I) x := by
  refine ⟨fun h ↦ ⟨(apply_mem_mapOrderIso_iff e).mp h.prop, fun y hy hxy ↦
      e.le_iff_le.mp (h.le_of_ge ((apply_mem_mapOrderIso_iff e).mpr hy) (e.le_iff_le.mpr hxy))⟩,
    fun h ↦ ⟨(apply_mem_mapOrderIso_iff e).mpr h.prop, fun y hy hxy ↦ ?_⟩⟩
  have h1 : x ≤ e.symm y := by simpa using e.symm.le_iff_le.mpr hxy
  simpa using e.le_iff_le.mpr (h.le_of_ge ((mem_mapOrderIso_iff e).mp hy) h1)

/-- Order isomorphisms preserve and reflect insertion points of finite lower sets. -/
@[simp, grind =] theorem isInsertionPoint_mapOrderIso_iff (e : P ≃o Q) {I : FinLowerSet P}
    {x : P} : (mapOrderIso e I).IsInsertionPoint (e x) ↔ I.IsInsertionPoint x := by
  simp only [isInsertionPoint_def, apply_mem_mapOrderIso_iff]
  refine and_congr_right' ⟨fun h y hyx ↦ (apply_mem_mapOrderIso_iff e).mp
      (h (e.lt_iff_lt.mpr hyx)), fun h y hyx ↦ (mem_mapOrderIso_iff e).mpr (h ?_)⟩
  simpa using e.symm.lt_iff_lt.mpr hyx

/-- Transporting `I.insertPoint hx` along `e : P ≃o Q` inserts `e x` into `mapOrderIso e I`. -/
@[simp, grind =] theorem mapOrderIso_insertPoint (e : P ≃o Q) (I : FinLowerSet P) {x : P}
    (hx : I.IsInsertionPoint x) :
    mapOrderIso e (I.insertPoint hx) =
      (mapOrderIso e I).insertPoint ((isInsertionPoint_mapOrderIso_iff e).mpr hx) := by
  ext y
  rw [mem_mapOrderIso_iff, mem_insertPoint_iff, mem_insertPoint_iff, mem_mapOrderIso_iff]
  exact or_congr_left ⟨fun h ↦ by simpa [h] using (e.apply_symm_apply y).symm, fun h ↦ by simp [h]⟩

end MapOrderIsoPartialOrder

section InsertDiamond
variable {B : Type*} [PartialOrder B]

/-- **Constructive insertion diamond**: if `qx ≠ qy` are distinct insertion points of `t`, then
`qy` remains an insertion point of `t.insertPoint hqx`. -/
theorem isInsertionPoint_insertPoint_of_ne {t : FinLowerSet B} {qx qy : B}
    (hqx : t.IsInsertionPoint qx) (hqy : t.IsInsertionPoint qy) (hne : qx ≠ qy) :
    (t.insertPoint hqx).IsInsertionPoint qy := by
  refine (isInsertionPoint_def _ _).mpr ⟨fun hmem ↦ ?_,
    fun z hzy ↦ t.le_insertPoint hqx (hqy.mem_of_lt hzy)⟩
  rcases (mem_insertPoint_iff hqx).mp hmem with rfl | hmem'
  · exact hne rfl
  · exact hqy.notMem hmem'

/-- Adjoining distinct insertion points `qx ≠ qy` commutes on `FinLowerSet B`. -/
theorem insertPoint_insertPoint_comm {t : FinLowerSet B} {qx qy : B}
    (hqx : t.IsInsertionPoint qx) (hqy : t.IsInsertionPoint qy) (hne : qx ≠ qy) :
    (t.insertPoint hqx).insertPoint (isInsertionPoint_insertPoint_of_ne hqx hqy hne) =
      (t.insertPoint hqy).insertPoint (isInsertionPoint_insertPoint_of_ne hqy hqx hne.symm) := by
  ext z; simp only [mem_insertPoint_iff]
  exact ⟨fun h ↦ h.elim (fun hz ↦ .inr (.inl hz)) fun h' ↦ h'.elim .inl (fun hz ↦ .inr (.inr hz)),
    fun h ↦ h.elim (fun hz ↦ .inr (.inl hz)) fun h' ↦ h'.elim .inl (fun hz ↦ .inr (.inr hz))⟩

/-- Adjoining distinct insertion points `qx ≠ qy` agrees with binary join. -/
theorem insertPoint_insertPoint_eq_sup {t : FinLowerSet B} {qx qy : B}
    (hqx : t.IsInsertionPoint qx) (hqy : t.IsInsertionPoint qy) (hne : qx ≠ qy) :
    (t.insertPoint hqx).insertPoint (isInsertionPoint_insertPoint_of_ne hqx hqy hne) =
      t.insertPoint hqx ⊔ t.insertPoint hqy := by
  ext z; simp only [mem_insertPoint_iff, mem_sup]
  exact ⟨fun h ↦ h.elim (fun hz ↦ .inr (.inl hz)) .inl,
    fun h ↦ h.elim .inr fun h' ↦ h'.elim .inl (fun hz ↦ .inr (.inr hz))⟩

end InsertDiamond
end FinLowerSet

/-! ### 2. Weighted and Biweighted Dual Graded Graphs on `FinLowerSet B` -/

namespace Order
section Biweight
variable {B : Type*} [PartialOrder B]

/-- A pair of positive weight functions `(w₁, w₂)` on `B` and parameter `r > 0` form a
**differential biweight** on `FinLowerSet B` if every `I : FinLowerSet B` has finitely many
insertion points and satisfies
`∑ p ∈ I.deletionPoints, w₁ p * w₂ p + r = ∑ q ∈ Ins(I), w₁ q * w₂ q`. -/
structure IsDifferentialBiweight (w₁ w₂ : B → ℕ) (r : ℕ) : Prop where
  /-- Left weight function is strictly positive. -/
  pos_left : ∀ b, 0 < w₁ b
  /-- Right weight function is strictly positive. -/
  pos_right : ∀ b, 0 < w₂ b
  /-- Differential parameter is strictly positive. -/
  r_pos : 0 < r
  /-- Every finite lower set has finitely many insertion points satisfying Fomin's balance. -/
  sum_insertionPoints : ∀ I : FinLowerSet B, ∃ hfin : {q : B | I.IsInsertionPoint q}.Finite,
    ∑ p ∈ I.deletionPoints, w₁ p * w₂ p + r = ∑ q ∈ hfin.toFinset, w₁ q * w₂ q

/-- Definitional unfolding of `Order.IsDifferentialBiweight`. -/
theorem isDifferentialBiweight_def (w₁ w₂ : B → ℕ) (r : ℕ) :
    IsDifferentialBiweight w₁ w₂ r ↔
      (∀ b, 0 < w₁ b) ∧ (∀ b, 0 < w₂ b) ∧ 0 < r ∧
      ∀ I : FinLowerSet B, ∃ hfin : {q : B | I.IsInsertionPoint q}.Finite,
        ∑ p ∈ I.deletionPoints, w₁ p * w₂ p + r = ∑ q ∈ hfin.toFinset, w₁ q * w₂ q :=
  ⟨fun ⟨hw₁, hw₂, hr, hsum⟩ ↦ ⟨hw₁, hw₂, hr, hsum⟩,
    fun ⟨hw₁, hw₂, hr, hsum⟩ ↦ ⟨hw₁, hw₂, hr, hsum⟩⟩
attribute [grind =] isDifferentialBiweight_def

/-- A positive weight function `w : B → ℕ` is a **differential weight** of parameter `r` on
`FinLowerSet B` if `(1, w)` is a differential biweight. -/
structure IsDifferentialWeight (w : B → ℕ) (r : ℕ) : Prop where
  /-- Weight function is strictly positive. -/
  pos : ∀ b, 0 < w b
  /-- Differential parameter is strictly positive. -/
  r_pos : 0 < r
  /-- Every finite lower set has finitely many insertion points satisfying Stanley–Fomin balance. -/
  sum_insertionPoints : ∀ I : FinLowerSet B, ∃ hfin : {q : B | I.IsInsertionPoint q}.Finite,
    ∑ p ∈ I.deletionPoints, w p + r = ∑ q ∈ hfin.toFinset, w q

/-- Equivalence between `Order.IsDifferentialWeight w r` and
`Order.IsDifferentialBiweight (fun _ ↦ 1) w r`. -/
theorem isDifferentialWeight_def (w : B → ℕ) (r : ℕ) :
    IsDifferentialWeight w r ↔ IsDifferentialBiweight (fun _ ↦ 1) w r := by
  rw [isDifferentialBiweight_def]
  exact ⟨fun ⟨hw, hr, hsum⟩ ↦ ⟨fun _ ↦ Nat.one_pos, hw, hr, fun I ↦ by simpa using hsum I⟩,
    fun ⟨_, hw, hr, hsum⟩ ↦ ⟨hw, hr, fun I ↦ by simpa using hsum I⟩⟩

/-- Explicit characterization of `Order.IsDifferentialWeight w r`. -/
theorem isDifferentialWeight_iff {w : B → ℕ} {r : ℕ} :
    IsDifferentialWeight w r ↔
      (∀ b, 0 < w b) ∧ 0 < r ∧
      ∀ I : FinLowerSet B, ∃ hfin : {q : B | I.IsInsertionPoint q}.Finite,
        ∑ p ∈ I.deletionPoints, w p + r = ∑ q ∈ hfin.toFinset, w q := by
  simp only [isDifferentialWeight_def, isDifferentialBiweight_def, one_mul, Nat.zero_lt_one,
    implies_true, true_and]

/-- Swapping the two weight functions preserves `Order.IsDifferentialBiweight`. -/
theorem isDifferentialBiweight_swap {w₁ w₂ : B → ℕ} {r : ℕ} :
    IsDifferentialBiweight w₁ w₂ r ↔ IsDifferentialBiweight w₂ w₁ r := by
  simp only [isDifferentialBiweight_def]
  constructor <;>
    · rintro ⟨ha, hb, hr, hsum⟩
      refine ⟨hb, ha, hr, fun I ↦ ?_⟩
      obtain ⟨hfin, heq⟩ := hsum I
      exact ⟨hfin, by simpa only [mul_comm] using heq⟩

/-- `(w₁, w₂)` is a differential biweight iff `w₁`, `w₂` are positive and `w₁ * w₂` is a
differential weight. -/
theorem isDifferentialBiweight_mul_iff {w₁ w₂ : B → ℕ} {r : ℕ} :
    IsDifferentialBiweight w₁ w₂ r ↔
      (∀ b, 0 < w₁ b) ∧ (∀ b, 0 < w₂ b) ∧ IsDifferentialWeight (fun b ↦ w₁ b * w₂ b) r := by
  simp only [isDifferentialBiweight_def, isDifferentialWeight_iff]
  exact ⟨fun ⟨hw₁, hw₂, hr, hsum⟩ ↦ ⟨hw₁, hw₂, fun b ↦ Nat.mul_pos (hw₁ b) (hw₂ b), hr, hsum⟩,
    fun ⟨hw₁, hw₂, _, hr, hsum⟩ ↦ ⟨hw₁, hw₂, hr, hsum⟩⟩

/-- Constant weight `1` is a differential weight of parameter `r` on `FinLowerSet B` if and only if
`0 < r` and `FinLowerSet B` is an `r`-differential poset. -/
theorem isDifferentialWeight_const_one_iff_isDifferentialPoset {r : ℕ} :
    IsDifferentialWeight (fun _ : B ↦ 1) r ↔ 0 < r ∧ IsDifferentialPoset r (FinLowerSet B) := by
  rw [isDifferentialWeight_iff, FinLowerSet.isDifferentialPoset_iff]
  simp only [Nat.zero_lt_one, implies_true, true_and, Finset.sum_const, smul_eq_mul, mul_one]
  refine and_congr_right fun _ ↦ ⟨fun h I ↦ ?_, fun h I ↦ ?_⟩
  · obtain ⟨hfin, heq⟩ := h I
    have hc : Nat.card {q : B | I.IsInsertionPoint q} = hfin.toFinset.card := by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ (Set.Finite.mem_toFinset hfin).symm)
    exact ⟨hfin, hc.trans heq.symm⟩
  · obtain ⟨hfin, heq⟩ := h I
    have hc : Nat.card {q : B | I.IsInsertionPoint q} = hfin.toFinset.card := by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ (Set.Finite.mem_toFinset hfin).symm)
    exact ⟨hfin, (hc ▸ heq).symm⟩

end Biweight

/-! ### 3. Biweighted R-Correspondences -/

section RCorrespondence

/-- Fiber bundle of biweighted downward cover edges `(p, (c₁, c₂))` leaving `I` at a maximal
element `p` of `I`. -/
abbrev DownEdge (B : Type*) [PartialOrder B] (w₁ w₂ : B → ℕ) (I : FinLowerSet B) : Type _ :=
  Σ p : {p : B // Maximal (· ∈ I) p}, Fin (w₁ p.1) × Fin (w₂ p.1)

/-- Fiber bundle of biweighted upward cover edges `(q, (c₁, c₂))` entering `I` at an insertion
point `q` of `I`. -/
abbrev UpEdge (B : Type*) [PartialOrder B] (w₁ w₂ : B → ℕ) (I : FinLowerSet B) : Type _ :=
  Σ q : {q : B // I.IsInsertionPoint q}, Fin (w₁ q.1) × Fin (w₂ q.1)

/-- A **biweighted `R`-correspondence** on `FinLowerSet B` assigns to each `I : FinLowerSet B` a
bijection `(DownEdge B w₁ w₂ I ⊕ Fin r) ≃ UpEdge B w₁ w₂ I`. -/
abbrev BiweightedRCorrespondence (B : Type*) [PartialOrder B] (w₁ w₂ : B → ℕ) (r : ℕ) : Type _ :=
  ∀ I : FinLowerSet B, (DownEdge B w₁ w₂ I ⊕ Fin r) ≃ UpEdge B w₁ w₂ I

/-- A singly **weighted `R`-correspondence** on `FinLowerSet B`, taking `w₁ = 1` and `w₂ = w`. -/
abbrev RCorrespondence (B : Type*) [PartialOrder B] (w : B → ℕ) (r : ℕ) : Type _ :=
  BiweightedRCorrespondence B (fun _ ↦ 1) w r

private lemma card_downEdge_sum {B : Type*} [PartialOrder B] (w₁ w₂ : B → ℕ) (r : ℕ)
    (I : FinLowerSet B) [Fintype {p : B // Maximal (· ∈ I) p}] :
    Fintype.card (DownEdge B w₁ w₂ I ⊕ Fin r) = ∑ p ∈ I.deletionPoints, w₁ p * w₂ p + r := by
  let eDown : {p : B // Maximal (· ∈ I) p} ≃ I.deletionPoints :=
    Equiv.subtypeEquivRight fun _ ↦ FinLowerSet.mem_deletionPoints.symm
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  rw [← Finset.sum_attach I.deletionPoints (fun p ↦ w₁ p * w₂ p)]
  exact congrArg (· + r) (Fintype.sum_equiv eDown _ _ fun _ ↦ rfl)

private lemma card_upEdge {B : Type*} [PartialOrder B] (w₁ w₂ : B → ℕ) (I : FinLowerSet B)
    (hfin : {q : B | I.IsInsertionPoint q}.Finite) [Fintype {q : B // I.IsInsertionPoint q}] :
    Fintype.card (UpEdge B w₁ w₂ I) = ∑ q ∈ hfin.toFinset, w₁ q * w₂ q := by
  let eUp : {q : B // I.IsInsertionPoint q} ≃ hfin.toFinset :=
    Equiv.subtypeEquivRight fun _ ↦ (Set.Finite.mem_toFinset hfin).symm
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  rw [← Finset.sum_attach hfin.toFinset (fun q ↦ w₁ q * w₂ q)]
  exact Fintype.sum_equiv eUp _ _ fun _ ↦ rfl

/-- Existence of a biweighted `R`-correspondence with positive weights forces `{q |
I.IsInsertionPoint q}` to be finite for every `I : FinLowerSet B`. -/
theorem BiweightedRCorrespondence.finite_isInsertionPoint {B : Type*} [PartialOrder B]
    {w₁ w₂ : B → ℕ} {r : ℕ} (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    (hw₁ : ∀ b, 0 < w₁ b) (hw₂ : ∀ b, 0 < w₂ b) (I : FinLowerSet B) :
    {q : B | I.IsInsertionPoint q}.Finite := by
  let _ : Fintype {p : B // Maximal (· ∈ I) p} :=
    Fintype.ofEquiv I.deletionPoints
      (Equiv.subtypeEquivRight fun _ ↦ FinLowerSet.mem_deletionPoints)
  let _ : Finite (UpEdge B w₁ w₂ I) := Finite.of_equiv _ (ψ I)
  have hinj : Function.Injective fun q : {q : B // I.IsInsertionPoint q} ↦
      (⟨q, (⟨0, hw₁ q.1⟩, ⟨0, hw₂ q.1⟩)⟩ : UpEdge B w₁ w₂ I) := fun _ _ h ↦
    congrArg Sigma.fst h
  exact Set.finite_coe_iff.mp (Finite.of_injective _ hinj)

/-- Every biweighted `R`-correspondence with positive weights `(w₁, w₂)` and `0 < r` witnesses
`Order.IsDifferentialBiweight w₁ w₂ r`. -/
theorem BiweightedRCorrespondence.isDifferentialBiweight {B : Type*} [PartialOrder B]
    {w₁ w₂ : B → ℕ} {r : ℕ} (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    (hw₁ : ∀ b, 0 < w₁ b) (hw₂ : ∀ b, 0 < w₂ b) (hr : 0 < r) :
    IsDifferentialBiweight w₁ w₂ r := by
  classical
  refine ⟨hw₁, hw₂, hr, fun I ↦ ?_⟩
  have hfin := ψ.finite_isInsertionPoint hw₁ hw₂ I
  refine ⟨hfin, ?_⟩
  let _ : Fintype {p : B // Maximal (· ∈ I) p} :=
    Fintype.ofEquiv I.deletionPoints
      (Equiv.subtypeEquivRight fun _ ↦ FinLowerSet.mem_deletionPoints)
  let _ : Fintype {q : B // I.IsInsertionPoint q} :=
    Fintype.ofEquiv hfin.toFinset (Equiv.subtypeEquivRight fun _ ↦ Set.Finite.mem_toFinset hfin)
  rw [← card_downEdge_sum w₁ w₂ r I, ← card_upEdge w₁ w₂ I hfin]
  exact Fintype.card_congr (ψ I)

/-- Conversely, every differential biweight on `FinLowerSet B` admits a biweighted
`R`-correspondence. -/
theorem IsDifferentialBiweight.nonempty_biweightedRCorrespondence {B : Type*} [PartialOrder B]
    {w₁ w₂ : B → ℕ} {r : ℕ} (h : IsDifferentialBiweight w₁ w₂ r) :
    Nonempty (BiweightedRCorrespondence B w₁ w₂ r) := by
  classical
  refine ⟨fun I ↦ ?_⟩
  have hI := h.sum_insertionPoints I
  let hfin : {q : B | I.IsInsertionPoint q}.Finite := hI.choose
  let _ : Fintype {p : B // Maximal (· ∈ I) p} :=
    Fintype.ofEquiv I.deletionPoints
      (Equiv.subtypeEquivRight fun _ ↦ FinLowerSet.mem_deletionPoints)
  let _ : Fintype {q : B // I.IsInsertionPoint q} :=
    Fintype.ofEquiv hfin.toFinset (Equiv.subtypeEquivRight fun _ ↦ Set.Finite.mem_toFinset hfin)
  refine Fintype.equivOfCardEq ?_
  rw [card_downEdge_sum w₁ w₂ r I, card_upEdge w₁ w₂ I hfin]
  exact hI.choose_spec

end RCorrespondence
end Order

/-! ### 4. Cover Edges and Computable Fomin Cell Transition -/

namespace FinLowerSet
section CoverEdge
variable {B : Type*} [PartialOrder B]

/-- A weighted edge from `u` to `v` in `FinLowerSet B`: either a reflexive edge `u = v`, or a
covering step adjoining an insertion point `q` of `u` decorated by a color `c : Fin (w q)`. -/
inductive CoverEdge (w : B → ℕ) (u v : FinLowerSet B) : Type _
  | refl (h : u = v) : CoverEdge w u v
  | cov {q : B} (hq : u.IsInsertionPoint q) (heq : v = u.insertPoint hq) (c : Fin (w q)) :
      CoverEdge w u v

namespace CoverEdge
variable {w : B → ℕ} {u u' u'' v v' v'' : FinLowerSet B}

/-- Predicate holding precisely on reflexive edges `.refl h`. -/
@[expose] def isRefl : CoverEdge w u v → Prop
  | .refl _ => True
  | .cov _ _ _ => False

@[simp] lemma isRefl_refl (h : u = v) : (CoverEdge.refl (w := w) h).isRefl := trivial

@[simp] lemma not_isRefl_cov {q : B} (hq : u.IsInsertionPoint q) (heq : v = u.insertPoint hq)
    (c : Fin (w q)) : ¬ (CoverEdge.cov (w := w) hq heq c).isRefl := id

/-- A cover edge is reflexive if and only if its endpoints coincide. -/
theorem isRefl_iff_eq (e : CoverEdge w u v) : e.isRefl ↔ u = v := by
  rcases e with h | ⟨hq, rfl, _⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ trivial⟩
  · exact ⟨False.elim, fun h ↦ (u.lt_insertPoint hq).ne h⟩

/-- Every cover edge `e : CoverEdge w u v` satisfies `u ≤ v`. -/
theorem le (e : CoverEdge w u v) : u ≤ v := by
  rcases e with h | ⟨hq, rfl, _⟩; exacts [h.le, u.le_insertPoint hq]

/-- Every non-reflexive cover edge `e : CoverEdge w u v` satisfies `u ⋖ v`. -/
theorem covBy_of_not_isRefl {e : CoverEdge w u v} (h : ¬ e.isRefl) : u ⋖ v := by
  rcases e with _ | ⟨hq, rfl, _⟩; exacts [absurd trivial h, u.covBy_insertPoint hq]

/-- Two covering edges with identical endpoints and equal color indices are equal. -/
theorem cov_eq_cov_of_val_eq {q₁ q₂ : B} (hq₁ : u.IsInsertionPoint q₁)
    (hq₂ : u.IsInsertionPoint q₂) (heq₁ : v = u.insertPoint hq₁) (heq₂ : v = u.insertPoint hq₂)
    (c₁ : Fin (w q₁)) (c₂ : Fin (w q₂)) (hc : c₁.1 = c₂.1) :
    CoverEdge.cov hq₁ heq₁ c₁ = CoverEdge.cov hq₂ heq₂ c₂ := by
  have hq : q₁ = q₂ := (u.insertPoint_inj hq₁ hq₂).mp (heq₁.symm.trans heq₂)
  subst hq; congr 1; exact Fin.ext hc

/-- Transport a cover edge along endpoint equalities. -/
def cast (hu : u = u') (hv : v = v') (e : CoverEdge w u v) : CoverEdge w u' v' := hu ▸ hv ▸ e

@[simp, grind =] lemma cast_rfl (e : CoverEdge w u v) : e.cast rfl rfl = e := by rfl

@[simp, grind =] lemma cast_refl (hu : u = u') (hv : v = v') (h : u = v) :
    (CoverEdge.refl (w := w) h).cast hu hv = .refl (hu.symm.trans (h.trans hv)) := by
  subst hu; subst hv; rfl

@[simp, grind =] lemma cast_cov (hu : u = u') (hv : v = v') {q : B} (hq : u.IsInsertionPoint q)
    (heq : v = u.insertPoint hq) (c : Fin (w q)) :
    (CoverEdge.cov (w := w) hq heq c).cast hu hv =
      .cov (hu ▸ hq) (by subst hu; subst hv; exact heq) c := by subst hu; subst hv; rfl

@[simp, grind =] lemma cast_cast (hu : u = u') (hv : v = v') (hu' : u' = u'') (hv' : v' = v'')
    (e : CoverEdge w u v) : (e.cast hu hv).cast hu' hv' = e.cast (hu.trans hu') (hv.trans hv') := by
  subst hu; subst hv; subst hu'; subst hv'; rfl

@[simp, grind =] lemma isRefl_cast (hu : u = u') (hv : v = v') (e : CoverEdge w u v) :
    (e.cast hu hv).isRefl ↔ e.isRefl := by subst hu; subst hv; rfl

/-- Computable transport of a cover edge along `e : B ≃o B'` and `g`. -/
def mapOrderIso {B' : Type*} [PartialOrder B'] {w' : B' → ℕ}
    (e : B ≃o B') (g : ∀ b, Fin (w b) ≃ Fin (w' (e b))) :
    CoverEdge w u v →
      CoverEdge w' (FinLowerSet.mapOrderIso e u) (FinLowerSet.mapOrderIso e v)
  | .refl h => .refl (congrArg (FinLowerSet.mapOrderIso e) h)
  | .cov (q := q) hq heq c =>
    .cov ((FinLowerSet.isInsertionPoint_mapOrderIso_iff e).mpr hq)
      (heq ▸ FinLowerSet.mapOrderIso_insertPoint e u hq) (g q c)

@[simp, grind =] lemma mapOrderIso_refl {B' : Type*} [PartialOrder B'] {w' : B' → ℕ}
    (e : B ≃o B') (g : ∀ b, Fin (w b) ≃ Fin (w' (e b))) (h : u = v) :
    (CoverEdge.refl (w := w) h).mapOrderIso e g =
      .refl (congrArg (FinLowerSet.mapOrderIso e) h) := by rfl

@[simp, grind =] lemma mapOrderIso_cov {B' : Type*} [PartialOrder B'] {w' : B' → ℕ}
    (e : B ≃o B') (g : ∀ b, Fin (w b) ≃ Fin (w' (e b))) {q : B} (hq : u.IsInsertionPoint q)
    (heq : v = u.insertPoint hq) (c : Fin (w q)) :
    (CoverEdge.cov (w := w) hq heq c).mapOrderIso e g =
      .cov ((FinLowerSet.isInsertionPoint_mapOrderIso_iff e).mpr hq)
        (heq ▸ FinLowerSet.mapOrderIso_insertPoint e u hq) (g q c) := by rfl

@[simp, grind =] lemma isRefl_mapOrderIso {B' : Type*} [PartialOrder B'] {w' : B' → ℕ}
    (e : B ≃o B') (g : ∀ b, Fin (w b) ≃ Fin (w' (e b))) (ed : CoverEdge w u v) :
    (ed.mapOrderIso e g).isRefl ↔ ed.isRefl := by cases ed <;> simp

@[simp, grind =] lemma mapOrderIso_cast {B' : Type*} [PartialOrder B'] {w' : B' → ℕ}
    (e : B ≃o B') (g : ∀ b, Fin (w b) ≃ Fin (w' (e b))) (hu : u = u') (hv : v = v')
    (ed : CoverEdge w u v) :
    (ed.cast hu hv).mapOrderIso e g =
      (ed.mapOrderIso e g).cast (congrArg (FinLowerSet.mapOrderIso e) hu)
        (congrArg (FinLowerSet.mapOrderIso e) hv) := by subst hu; subst hv; rfl

end CoverEdge
end CoverEdge
end FinLowerSet

namespace Order
section CellStep
variable {B : Type*} [PartialOrder B] {w₁ w₂ : B → ℕ} {r : ℕ}

/-- Output of a single local growth-diagram cell with south-east corner `x` and north-west corner
`y`: north-east node `neNode`, north edge (`G₁`, weight `w₁`), and east edge (`G₂`, weight `w₂`). -/
structure CellOutput (w₁ w₂ : B → ℕ) (x y : FinLowerSet B) where
  /-- The north-east node of the cell. -/
  neNode : FinLowerSet B
  /-- The north (`G₁`) edge from `y` to `neNode`. -/
  north : FinLowerSet.CoverEdge w₁ y neNode
  /-- The east (`G₂`) edge from `x` to `neNode`. -/
  east : FinLowerSet.CoverEdge w₂ x neNode

/-- **Computable biweighted Fomin cell transition $\Psi$**: given south edge `a₁ : t → x`, west
edge `a₂ : t → y`, cell entry `α : Option (Fin r)`, and validity `hα : α.isSome → a₁.isRefl ∧
a₂.isRefl`, computes the north-east node `z` and outgoing edges `(b₁, b₂)` across all six cases. -/
def biweightedCellStep [DecidableEq B] (ψ : BiweightedRCorrespondence B w₁ w₂ r) :
    {t x y : FinLowerSet B} → (a₁ : FinLowerSet.CoverEdge w₁ t x) →
    (a₂ : FinLowerSet.CoverEdge w₂ t y) → (α : Option (Fin r)) →
    (α.isSome → a₁.isRefl ∧ a₂.isRefl) → CellOutput w₁ w₂ x y
  | t, _, _, .refl rfl, .refl rfl, none, _ => ⟨t, .refl rfl, .refl rfl⟩
  | t, _, _, .refl rfl, .refl rfl, some k, _ =>
    let u := ψ t (Sum.inr k)
    ⟨t.insertPoint u.1.2, .cov u.1.2 rfl u.2.1, .cov u.1.2 rfl u.2.2⟩
  | t, _, _, .cov hqx rfl c₁, .refl rfl, none, _ =>
    ⟨t.insertPoint hqx, .cov hqx rfl c₁, .refl rfl⟩
  | _, _, _, .cov _ rfl _, .refl rfl, some _, hα => False.elim (hα rfl).1
  | t, _, _, .refl rfl, .cov hqy rfl c₂, none, _ =>
    ⟨t.insertPoint hqy, .refl rfl, .cov hqy rfl c₂⟩
  | _, _, _, .refl rfl, .cov _ rfl _, some _, hα => False.elim (hα rfl).2
  | _, _, _, .cov _ rfl _, .cov _ rfl _, some _, hα => False.elim (hα rfl).1
  | t, _, _, .cov (q := qx) hqx rfl c₁, .cov (q := qy) hqy rfl c₂, none, _ =>
    if hq : qx = qy then
      let u := ψ (t.insertPoint hqx) (Sum.inl ⟨⟨qx, t.maximal_insertPoint hqx⟩, (c₁, hq ▸ c₂)⟩)
      ⟨(t.insertPoint hqx).insertPoint u.1.2, .cov (hq ▸ u.1.2) (by subst hq; rfl) u.2.1,
        .cov u.1.2 rfl u.2.2⟩
    else
      let hqx' := FinLowerSet.isInsertionPoint_insertPoint_of_ne hqy hqx (Ne.symm hq)
      let hqy' := FinLowerSet.isInsertionPoint_insertPoint_of_ne hqx hqy hq
      ⟨(t.insertPoint hqx).insertPoint hqy',
        .cov hqx' (FinLowerSet.insertPoint_insertPoint_comm hqx hqy hq) c₁, .cov hqy' rfl c₂⟩

variable [DecidableEq B]

@[simp] theorem biweightedCellStep_refl_refl_none (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    (t : FinLowerSet B) :
    biweightedCellStep ψ (.refl (w := w₁) (u := t) rfl) (.refl (w := w₂) (u := t) rfl)
      none (fun h ↦ absurd h (by simp)) = ⟨t, .refl rfl, .refl rfl⟩ := by rfl

@[simp] theorem biweightedCellStep_refl_refl_some (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    (t : FinLowerSet B) (k : Fin r) :
    biweightedCellStep ψ (.refl (w := w₁) (u := t) rfl) (.refl (w := w₂) (u := t) rfl)
      (some k) (fun _ ↦ ⟨trivial, trivial⟩) =
      ⟨t.insertPoint (ψ t (Sum.inr k)).1.2, .cov (ψ t (Sum.inr k)).1.2 rfl (ψ t (Sum.inr k)).2.1,
        .cov (ψ t (Sum.inr k)).1.2 rfl (ψ t (Sum.inr k)).2.2⟩ := by rfl

@[simp] theorem biweightedCellStep_cov_refl (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    {t : FinLowerSet B} {qx : B} (hqx : t.IsInsertionPoint qx) (c₁ : Fin (w₁ qx)) :
    biweightedCellStep ψ (.cov hqx rfl c₁) (.refl (w := w₂) (u := t) rfl)
      none (fun h ↦ absurd h (by simp)) = ⟨t.insertPoint hqx, .cov hqx rfl c₁, .refl rfl⟩ := by rfl

@[simp] theorem biweightedCellStep_refl_cov (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    {t : FinLowerSet B} {qy : B} (hqy : t.IsInsertionPoint qy) (c₂ : Fin (w₂ qy)) :
    biweightedCellStep ψ (.refl (w := w₁) (u := t) rfl) (.cov hqy rfl c₂)
      none (fun h ↦ absurd h (by simp)) = ⟨t.insertPoint hqy, .refl rfl, .cov hqy rfl c₂⟩ := by rfl

theorem biweightedCellStep_cov_cov_eq (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    {t : FinLowerSet B} {q : B} (hq : t.IsInsertionPoint q) (c₁ : Fin (w₁ q)) (c₂ : Fin (w₂ q)) :
    biweightedCellStep ψ (.cov hq rfl c₁) (.cov hq rfl c₂) none (fun h ↦ absurd h (by simp)) =
      let u := ψ (t.insertPoint hq) (Sum.inl ⟨⟨q, t.maximal_insertPoint hq⟩, (c₁, c₂)⟩)
      ⟨(t.insertPoint hq).insertPoint u.1.2, .cov u.1.2 rfl u.2.1, .cov u.1.2 rfl u.2.2⟩ := by
  simp [biweightedCellStep]

theorem biweightedCellStep_cov_cov_ne (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    {t : FinLowerSet B} {qx qy : B} (hqx : t.IsInsertionPoint qx) (hqy : t.IsInsertionPoint qy)
    (hne : qx ≠ qy) (c₁ : Fin (w₁ qx)) (c₂ : Fin (w₂ qy)) :
    biweightedCellStep ψ (.cov hqx rfl c₁) (.cov hqy rfl c₂) none (fun h ↦ absurd h (by simp)) =
      let hqx' := FinLowerSet.isInsertionPoint_insertPoint_of_ne hqy hqx hne.symm
      let hqy' := FinLowerSet.isInsertionPoint_insertPoint_of_ne hqx hqy hne
      ⟨(t.insertPoint hqx).insertPoint hqy',
        .cov hqx' (FinLowerSet.insertPoint_insertPoint_comm hqx hqy hne) c₁,
        .cov hqy' rfl c₂⟩ := by
  simp [biweightedCellStep, hne]

/-- In an empty cell (`α = none`), a reflexive south edge produces a reflexive north edge. -/
theorem biweightedCellStep_north_isRefl (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    {t x y : FinLowerSet B} (a₁ : FinLowerSet.CoverEdge w₁ t x) (a₂ : FinLowerSet.CoverEdge w₂ t y)
    (α : Option (Fin r)) (hnone : α = none) (hα : α.isSome → a₁.isRefl ∧ a₂.isRefl)
    (h₁ : a₁.isRefl) : (biweightedCellStep ψ a₁ a₂ α hα).north.isRefl := by
  subst hnone
  rcases a₁ with rfl | ⟨hqx, rfl, c₁⟩
  · rcases a₂ with rfl | ⟨hqy, rfl, c₂⟩ <;> exact trivial
  · exact False.elim h₁

/-- In an empty cell (`α = none`), a reflexive west edge produces a reflexive east edge. -/
theorem biweightedCellStep_east_isRefl (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    {t x y : FinLowerSet B} (a₁ : FinLowerSet.CoverEdge w₁ t x) (a₂ : FinLowerSet.CoverEdge w₂ t y)
    (α : Option (Fin r)) (hnone : α = none) (hα : α.isSome → a₁.isRefl ∧ a₂.isRefl)
    (h₂ : a₂.isRefl) : (biweightedCellStep ψ a₁ a₂ α hα).east.isRefl := by
  subst hnone
  rcases a₂ with rfl | ⟨hqy, rfl, c₂⟩
  · rcases a₁ with rfl | ⟨hqx, rfl, c₁⟩ <;> exact trivial
  · exact False.elim h₂

end CellStep

/-! ### 5. Generalized Permutations and Computable Growth Diagrams -/

section GrowthDiagram
variable {m n r k : ℕ}

/-- An `m × n` partial matrix `α : Fin m → Fin n → Option (Fin r)` is a **generalized
permutation matrix** if every column and every row contains at most one `some` entry. -/
def IsGenPermMatrix (α : Fin m → Fin n → Option (Fin r)) : Prop :=
  (∀ (i : Fin m) (j₁ j₂ : Fin n), (α i j₁).isSome → (α i j₂).isSome → j₁ = j₂) ∧
  (∀ (i₁ i₂ : Fin m) (j : Fin n), (α i₁ j).isSome → (α i₂ j).isSome → i₁ = i₂)

/-- Definitional unfolding of `Order.IsGenPermMatrix`. -/
theorem isGenPermMatrix_def (α : Fin m → Fin n → Option (Fin r)) :
    IsGenPermMatrix α ↔
      (∀ (i : Fin m) (j₁ j₂ : Fin n), (α i j₁).isSome → (α i j₂).isSome → j₁ = j₂) ∧
      (∀ (i₁ i₂ : Fin m) (j : Fin n), (α i₁ j).isSome → (α i₂ j).isSome → i₁ = i₂) := Iff.rfl
attribute [grind =] isGenPermMatrix_def

/-- Transposing a generalized permutation matrix preserves `Order.IsGenPermMatrix`. -/
theorem IsGenPermMatrix.transpose {α : Fin m → Fin n → Option (Fin r)} (hα : IsGenPermMatrix α) :
    IsGenPermMatrix (fun j i ↦ α i j) :=
  ⟨fun j i₁ i₂ h₁ h₂ ↦ hα.2 i₁ i₂ j h₁ h₂, fun j₁ j₂ i h₁ h₂ ↦ hα.1 i j₁ j₂ h₁ h₂⟩

/-- Applying a bijection `f : Fin r ≃ Fin r` to the entries preserves `Order.IsGenPermMatrix`. -/
theorem IsGenPermMatrix.mapOption {α : Fin m → Fin n → Option (Fin r)} (hα : IsGenPermMatrix α)
    (f : Fin r ≃ Fin r) : IsGenPermMatrix (fun i j ↦ (α i j).map f) :=
  ⟨fun i j₁ j₂ h₁ h₂ ↦ hα.1 i j₁ j₂ (by simpa using h₁) (by simpa using h₂),
    fun i₁ i₂ j h₁ h₂ ↦ hα.2 i₁ i₂ j (by simpa using h₁) (by simpa using h₂)⟩

section CoverChain
variable {B : Type*} [PartialOrder B] {w : B → ℕ}

/-- A chain of `k` weighted cover edges in `FinLowerSet B`. -/
structure CoverChain (w : B → ℕ) (k : ℕ) where
  /-- The `k + 1` vertices along the chain. -/
  vertex : Fin (k + 1) → FinLowerSet B
  /-- The `k` consecutive weighted cover edges. -/
  edge : ∀ i : Fin k, FinLowerSet.CoverEdge w (vertex i.castSucc) (vertex i.succ)

namespace CoverChain

/-- Extensionality for `Order.CoverChain`. -/
theorem ext {C₁ C₂ : CoverChain w k} (hv : ∀ i : Fin (k + 1), C₁.vertex i = C₂.vertex i)
    (he : ∀ i : Fin k, (C₁.edge i).cast (hv i.castSucc) (hv i.succ) = C₂.edge i) : C₁ = C₂ := by
  cases C₁; cases C₂; have hv' := funext hv; subst hv'; congr 1; exact funext he

/-- Computable transport of a `CoverChain` along `e : B ≃o B'` and `g`. -/
@[expose] def mapOrderIso {B' : Type*} [PartialOrder B'] {w' : B' → ℕ}
    (e : B ≃o B') (g : ∀ b, Fin (w b) ≃ Fin (w' (e b))) (C : CoverChain w k) :
    CoverChain w' k where
  vertex i := FinLowerSet.mapOrderIso e (C.vertex i)
  edge i := (C.edge i).mapOrderIso e g

@[simp, grind =] lemma mapOrderIso_vertex {B' : Type*} [PartialOrder B'] {w' : B' → ℕ}
    (e : B ≃o B') (g : ∀ b, Fin (w b) ≃ Fin (w' (e b))) (C : CoverChain w k) (i : Fin (k + 1)) :
    (C.mapOrderIso e g).vertex i = FinLowerSet.mapOrderIso e (C.vertex i) := rfl

@[simp, grind =] lemma mapOrderIso_edge {B' : Type*} [PartialOrder B'] {w' : B' → ℕ}
    (e : B ≃o B') (g : ∀ b, Fin (w b) ≃ Fin (w' (e b))) (C : CoverChain w k) (i : Fin k) :
    (C.mapOrderIso e g).edge i = (C.edge i).mapOrderIso e g := rfl

end CoverChain
end CoverChain

/-- An `(m + 1) × (n + 1)` **biweighted growth diagram** on `FinLowerSet B`, carrying vertex labels
and all horizontal (`G₁`, weight `w₁`) and vertical (`G₂`, weight `w₂`) cover edges. -/
structure GrowthDiagram (B : Type*) [PartialOrder B] (w₁ w₂ : B → ℕ) (m n : ℕ) where
  /-- Vertex label at grid coordinate `(i, j)`. -/
  node : Fin (m + 1) → Fin (n + 1) → FinLowerSet B
  /-- Horizontal `G₁`-edge from `(i, j)` to `(i + 1, j)`. -/
  horizEdge : ∀ (i : Fin m) (j : Fin (n + 1)),
    FinLowerSet.CoverEdge w₁ (node i.castSucc j) (node i.succ j)
  /-- Vertical `G₂`-edge from `(i, j)` to `(i, j + 1)`. -/
  vertEdge : ∀ (i : Fin (m + 1)) (j : Fin n),
    FinLowerSet.CoverEdge w₂ (node i j.castSucc) (node i j.succ)

section GrowthDiagramOps
variable {B : Type*} [PartialOrder B] {w₁ w₂ : B → ℕ}

/-- The north boundary chain (`G₁` edges along the top row `j = n`) of a growth diagram. -/
@[expose] def GrowthDiagram.northBoundary (D : GrowthDiagram B w₁ w₂ m n) : CoverChain w₁ m where
  vertex i := D.node i (Fin.last n)
  edge i := D.horizEdge i (Fin.last n)

/-- The east boundary chain (`G₂` edges along the right column `i = m`) of a growth diagram. -/
@[expose] def GrowthDiagram.eastBoundary (D : GrowthDiagram B w₁ w₂ m n) : CoverChain w₂ n where
  vertex j := D.node (Fin.last m) j
  edge j := D.vertEdge (Fin.last m) j

@[simp, grind =] lemma GrowthDiagram.northBoundary_vertex (D : GrowthDiagram B w₁ w₂ m n)
    (i : Fin (m + 1)) : D.northBoundary.vertex i = D.node i (Fin.last n) := rfl

@[simp, grind =] lemma GrowthDiagram.northBoundary_edge (D : GrowthDiagram B w₁ w₂ m n)
    (i : Fin m) : D.northBoundary.edge i = D.horizEdge i (Fin.last n) := rfl

@[simp, grind =] lemma GrowthDiagram.eastBoundary_vertex (D : GrowthDiagram B w₁ w₂ m n)
    (j : Fin (n + 1)) : D.eastBoundary.vertex j = D.node (Fin.last m) j := rfl

@[simp, grind =] lemma GrowthDiagram.eastBoundary_edge (D : GrowthDiagram B w₁ w₂ m n)
    (j : Fin n) : D.eastBoundary.edge j = D.vertEdge (Fin.last m) j := rfl

private structure ColState {w₁ : B → ℕ} (w₂ : B → ℕ) {m r : ℕ}
    (row : CoverChain w₁ m) (rowα : Fin m → Option (Fin r)) (k : Fin (m + 1)) where
  topNode : FinLowerSet B
  vert : FinLowerSet.CoverEdge w₂ (row.vertex k) topNode
  vert_refl : (∀ i : Fin m, i.1 < k.1 → rowα i = none) → vert.isRefl

private structure RowState (w₁ : B → ℕ) {m n r : ℕ}
    (α : Fin m → Fin n → Option (Fin r)) (j : Fin (n + 1)) where
  row : CoverChain w₁ m
  left_bot : row.vertex 0 = ⊥
  edge_refl : ∀ i : Fin m, (∀ j' : Fin n, j'.1 < j.1 → α i j' = none) → (row.edge i).isRefl

private lemma option_eq_none_of_unique_isSome {ι r : ℕ} {f : Fin ι → Option (Fin r)}
    (huniq : ∀ a b : Fin ι, (f a).isSome → (f b).isSome → a = b)
    {a b : Fin ι} (hne : a ≠ b) (hb : (f b).isSome) : f a = none := by
  cases hfa : f a with
  | none => rfl
  | some _ => exact absurd (huniq a b (by simp [hfa]) hb) hne

private def colState [DecidableEq B] (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    (row : CoverChain w₁ m) (hbot : row.vertex 0 = ⊥) (rowα : Fin m → Option (Fin r))
    (hrow_perm : ∀ i₁ i₂ : Fin m, (rowα i₁).isSome → (rowα i₂).isSome → i₁ = i₂)
    (hrow_refl : ∀ i : Fin m, (rowα i).isSome → (row.edge i).isRefl) :
    (k : ℕ) → (hk : k ≤ m) → ColState w₂ row rowα ⟨k, Nat.lt_succ_of_le hk⟩
  | 0, _ => ⟨⊥, .refl hbot, fun _ ↦ trivial⟩
  | k + 1, hk =>
    let i : Fin m := ⟨k, hk⟩
    let prev := colState ψ row hbot rowα hrow_perm hrow_refl k (Nat.le_of_succ_le hk)
    have hcell : (rowα i).isSome → (row.edge i).isRefl ∧ prev.vert.isRefl := fun hs ↦
      ⟨hrow_refl i hs, prev.vert_refl fun _ hi' ↦
        option_eq_none_of_unique_isSome hrow_perm
          (fun h ↦ Nat.ne_of_lt hi' (congrArg Fin.val h)) hs⟩
    let out := biweightedCellStep ψ (row.edge i) prev.vert (rowα i) hcell
    ⟨out.neNode, out.east, fun hnone ↦ biweightedCellStep_east_isRefl ψ (row.edge i) prev.vert
      (rowα i) (hnone i (Nat.lt_succ_self k)) hcell
      (prev.vert_refl fun i' hi' ↦ hnone i' (Nat.lt_trans hi' (Nat.lt_succ_self k)))⟩

private lemma rowState_edge_refl_of_isSome {α : Fin m → Fin n → Option (Fin r)}
    (hα : IsGenPermMatrix α) (j : Fin n) (prev : RowState w₁ α j.castSucc) (i : Fin m)
    (hs : (α i j).isSome) : (prev.row.edge i).isRefl :=
  prev.edge_refl i fun _ hj' ↦
    option_eq_none_of_unique_isSome (hα.1 i) (fun h ↦ Nat.ne_of_lt hj' (congrArg Fin.val h)) hs

private def rowState [DecidableEq B] (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    (α : Fin m → Fin n → Option (Fin r)) (hα : IsGenPermMatrix α) :
    (j : ℕ) → (hj : j ≤ n) → RowState w₁ α ⟨j, Nat.lt_succ_of_le hj⟩
  | 0, _ => ⟨⟨fun _ ↦ ⊥, fun _ ↦ .refl rfl⟩, rfl, fun _ _ ↦ trivial⟩
  | j + 1, hj =>
    let jFin : Fin n := ⟨j, hj⟩
    let prev := rowState ψ α hα j (Nat.le_of_succ_le hj)
    let rowα : Fin m → Option (Fin r) := fun i ↦ α i jFin
    let hrow_perm : ∀ i₁ i₂ : Fin m, (rowα i₁).isSome → (rowα i₂).isSome → i₁ = i₂ :=
      fun i₁ i₂ h₁ h₂ ↦ hα.2 i₁ i₂ jFin h₁ h₂
    let hrow_refl : ∀ i : Fin m, (rowα i).isSome → (prev.row.edge i).isRefl :=
      rowState_edge_refl_of_isSome hα jFin prev
    let cs (k : ℕ) (hk : k ≤ m) := colState ψ prev.row prev.left_bot rowα hrow_perm hrow_refl k hk
    { row :=
        { vertex := fun k ↦ (cs k.1 (Nat.le_of_lt_succ k.2)).topNode
          edge := fun i ↦
            let prevC := cs i.1 (Nat.le_of_lt i.2)
            have hcell : (rowα i).isSome → (prev.row.edge i).isRefl ∧ prevC.vert.isRefl :=
              fun hs ↦ ⟨hrow_refl i hs, prevC.vert_refl fun _ hi' ↦
                option_eq_none_of_unique_isSome hrow_perm
                  (fun h ↦ Nat.ne_of_lt hi' (congrArg Fin.val h)) hs⟩
            (biweightedCellStep ψ (prev.row.edge i) prevC.vert (rowα i) hcell).north }
      left_bot := rfl
      edge_refl := fun i hnone ↦
        let prevC := cs i.1 (Nat.le_of_lt i.2)
        biweightedCellStep_north_isRefl ψ (prev.row.edge i) prevC.vert (rowα i)
          (hnone jFin (Nat.lt_succ_self j)) _
          (prev.edge_refl i fun j' hj' ↦ hnone j' (Nat.lt_trans hj' (Nat.lt_succ_self j))) }

variable [DecidableEq B]

/-- **Computable growth diagram** generated from a biweighted `R`-correspondence `ψ` and a
generalized permutation matrix `α`, built row-by-row with `⊥` along the south and west edges. -/
def growthDiagram (ψ : BiweightedRCorrespondence B w₁ w₂ r) (α : Fin m → Fin n → Option (Fin r))
    (hα : IsGenPermMatrix α) : GrowthDiagram B w₁ w₂ m n where
  node i j := (rowState ψ α hα j.1 (Nat.le_of_lt_succ j.2)).row.vertex i
  horizEdge i j := (rowState ψ α hα j.1 (Nat.le_of_lt_succ j.2)).row.edge i
  vertEdge i j :=
    let prev := rowState ψ α hα j.1 (Nat.le_of_lt j.2)
    (colState ψ prev.row prev.left_bot (fun i' ↦ α i' j)
      (fun i₁ i₂ h₁ h₂ ↦ hα.2 i₁ i₂ j h₁ h₂)
      (rowState_edge_refl_of_isSome hα j prev) i.1 (Nat.le_of_lt_succ i.2)).vert

/-- Every node on the west boundary (`i = 0`) of `Order.growthDiagram` is `⊥`. -/
@[simp, grind =] theorem growthDiagram_node_zero_left (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    (α : Fin m → Fin n → Option (Fin r)) (hα : IsGenPermMatrix α) (j : Fin (n + 1)) :
    (growthDiagram ψ α hα).node 0 j = ⊥ :=
  (rowState ψ α hα j.1 (Nat.le_of_lt_succ j.2)).left_bot

/-- Every node on the south boundary (`j = 0`) of `Order.growthDiagram` is `⊥`. -/
@[simp, grind =] theorem growthDiagram_node_zero_bottom (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    (α : Fin m → Fin n → Option (Fin r)) (hα : IsGenPermMatrix α) (i : Fin (m + 1)) :
    (growthDiagram ψ α hα).node i 0 = ⊥ := by rfl

/-- Every horizontal edge along the south boundary (`j = 0`) is reflexive. -/
@[simp] theorem growthDiagram_horizEdge_zero_bottom (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    (α : Fin m → Fin n → Option (Fin r)) (hα : IsGenPermMatrix α) (i : Fin m) :
    (growthDiagram ψ α hα).horizEdge i 0 =
      .refl (by rw [growthDiagram_node_zero_bottom, growthDiagram_node_zero_bottom]) := by rfl

/-- Every vertical edge along the west boundary (`i = 0`) is reflexive. -/
@[simp] theorem growthDiagram_vertEdge_zero_left (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    (α : Fin m → Fin n → Option (Fin r)) (hα : IsGenPermMatrix α) (j : Fin n) :
    (growthDiagram ψ α hα).vertEdge 0 j =
      .refl (by rw [growthDiagram_node_zero_left, growthDiagram_node_zero_left]) := by rfl

/-- At every cell `(i, j)` of `Order.growthDiagram`, a nonempty entry `α i j` implies that both the
south edge and west edge of the cell are reflexive. -/
theorem growthDiagram_cell_valid (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    (α : Fin m → Fin n → Option (Fin r)) (hα : IsGenPermMatrix α) (i : Fin m) (j : Fin n)
    (hs : (α i j).isSome) :
    ((growthDiagram ψ α hα).horizEdge i j.castSucc).isRefl ∧
      ((growthDiagram ψ α hα).vertEdge i.castSucc j).isRefl := by
  let prev := rowState ψ α hα j.1 (Nat.le_of_lt j.2)
  let hrow_perm : ∀ i₁ i₂ : Fin m, (α i₁ j).isSome → (α i₂ j).isSome → i₁ = i₂ :=
    fun i₁ i₂ h₁ h₂ ↦ hα.2 i₁ i₂ j h₁ h₂
  let hrow_refl : ∀ i' : Fin m, (α i' j).isSome → (prev.row.edge i').isRefl :=
    rowState_edge_refl_of_isSome hα j prev
  let cs := colState ψ prev.row prev.left_bot (fun i' ↦ α i' j) hrow_perm hrow_refl
    i.1 (Nat.le_of_lt i.2)
  exact ⟨hrow_refl i hs, cs.vert_refl fun _ hi' ↦
    option_eq_none_of_unique_isSome hrow_perm (fun h ↦ Nat.ne_of_lt hi' (congrArg Fin.val h)) hs⟩

/-- **Exact cell recurrence for `Order.growthDiagram`**: in every cell `(i, j)`, the north-east
node, north edge, and east edge equal `Order.biweightedCellStep`. -/
theorem growthDiagram_cell_step (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    (α : Fin m → Fin n → Option (Fin r)) (hα : IsGenPermMatrix α) (i : Fin m) (j : Fin n) :
    (⟨(growthDiagram ψ α hα).node i.succ j.succ,
      (growthDiagram ψ α hα).horizEdge i j.succ,
      (growthDiagram ψ α hα).vertEdge i.succ j⟩ :
      CellOutput w₁ w₂ ((growthDiagram ψ α hα).node i.succ j.castSucc)
        ((growthDiagram ψ α hα).node i.castSucc j.succ)) =
      biweightedCellStep ψ ((growthDiagram ψ α hα).horizEdge i j.castSucc)
        ((growthDiagram ψ α hα).vertEdge i.castSucc j) (α i j)
        (growthDiagram_cell_valid ψ α hα i j) := by rfl

/-- North-east vertex recurrence extracted from `Order.growthDiagram_cell_step`. -/
theorem growthDiagram_node_succ_succ (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    (α : Fin m → Fin n → Option (Fin r)) (hα : IsGenPermMatrix α) (i : Fin m) (j : Fin n) :
    (growthDiagram ψ α hα).node i.succ j.succ =
      (biweightedCellStep ψ ((growthDiagram ψ α hα).horizEdge i j.castSucc)
        ((growthDiagram ψ α hα).vertEdge i.castSucc j) (α i j)
        (growthDiagram_cell_valid ψ α hα i j)).neNode := by rfl

/-- North horizontal-edge recurrence extracted from `Order.growthDiagram_cell_step`. -/
theorem growthDiagram_horizEdge_succ (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    (α : Fin m → Fin n → Option (Fin r)) (hα : IsGenPermMatrix α) (i : Fin m) (j : Fin n) :
    (growthDiagram ψ α hα).horizEdge i j.succ =
      (biweightedCellStep ψ ((growthDiagram ψ α hα).horizEdge i j.castSucc)
        ((growthDiagram ψ α hα).vertEdge i.castSucc j) (α i j)
        (growthDiagram_cell_valid ψ α hα i j)).north.cast rfl
        (growthDiagram_node_succ_succ ψ α hα i j).symm := by rfl

/-- East vertical-edge recurrence extracted from `Order.growthDiagram_cell_step`. -/
theorem growthDiagram_vertEdge_succ (ψ : BiweightedRCorrespondence B w₁ w₂ r)
    (α : Fin m → Fin n → Option (Fin r)) (hα : IsGenPermMatrix α) (i : Fin m) (j : Fin n) :
    (growthDiagram ψ α hα).vertEdge i.succ j =
      (biweightedCellStep ψ ((growthDiagram ψ α hα).horizEdge i j.castSucc)
        ((growthDiagram ψ α hα).vertEdge i.castSucc j) (α i j)
        (growthDiagram_cell_valid ψ α hα i j)).east.cast rfl
        (growthDiagram_node_succ_succ ψ α hα i j).symm := by rfl

end GrowthDiagramOps
end GrowthDiagram
end Order

end PaperLib
