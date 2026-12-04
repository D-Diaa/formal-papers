module

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Color Neighborhoods, Minimum Color Density, Color Books, Base Cases, and Yang–Mao Hypothesis

This module develops foundational primitives for multicolor Ramsey density-increment arguments on
`SimpleGraph.TopEdgeLabeling`:

1. **Color neighborhoods on a reservoir**: `SimpleGraph.TopEdgeLabeling.colorNeighborsOn`,
   subset and non-self-membership lemmas, exact degree sum `∑ i, #N_i(x, Y) = #(Y.erase x)`, and
   color-pigeonhole lower bounds.
2. **Minimum color density**: `SimpleGraph.TopEdgeLabeling.minColorDensity`, bounds in `[0, 1]`,
   multiplication by `#Y`, characterization of `p ≤ minColorDensity`, left antitonicity, density-`1`
   characterization, and invariance under vertex and palette equivalences.
3. **Color books and the Yang–Mao increment parameter**: `SimpleGraph.TopEdgeLabeling.IsColorBook`
   with book-extension (`insert_of_mem`) and `SimpleGraph.yangMaoBeta`, with positivity (`1 ≤ r`)
   and `< 1` (`1 ≤ r`, and in particular `2 ≤ r`).
4. **Base cases and sharpness witnesses**: singleton and density-one base cases, sharpness of
   `0 < p_i` on `Fin 3` with `Fin 2` colors, sharpness of reservoir shrinking on `Fin 4` with
   `Fin 2` colors, and a nontrivial `(2, 2)` color-`0` book witness on `Fin 4`.
5. **Yang–Mao colour-dependent density-increment hypothesis and finite-type transfer**: the
   canonical named `Prop` hypothesis `SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis`
   (after G. Yang and Y. Mao (2026, Theorem 3.4 and Lemma 4.1)) with unfolding lemmas and its
   universe-polymorphic transfer `exists_fintype` to arbitrary finite vertex types `V : Type u`.

## Main declarations

- `SimpleGraph.TopEdgeLabeling.colorNeighborsOn`,
  `SimpleGraph.TopEdgeLabeling.card_sum_colorNeighborsOn`,
  `SimpleGraph.TopEdgeLabeling.exists_color_card_colorNeighborsOn_ge`.
- `SimpleGraph.TopEdgeLabeling.minColorDensity`,
  `SimpleGraph.TopEdgeLabeling.minColorDensity_nonneg`,
  `SimpleGraph.TopEdgeLabeling.minColorDensity_le_one`,
  `SimpleGraph.TopEdgeLabeling.minColorDensity_mul_card`,
  `SimpleGraph.TopEdgeLabeling.minColorDensity_le_card_div`,
  `SimpleGraph.TopEdgeLabeling.le_minColorDensity_iff`,
  `SimpleGraph.TopEdgeLabeling.minColorDensity_mono_left`,
  `SimpleGraph.TopEdgeLabeling.minColorDensity_map_equiv`.
- `SimpleGraph.TopEdgeLabeling.IsColorBook`,
  `SimpleGraph.TopEdgeLabeling.isColorBook_empty_left`,
  `SimpleGraph.TopEdgeLabeling.IsColorBook.mono_right`,
  `SimpleGraph.TopEdgeLabeling.IsColorBook.insert_of_mem`.
- `SimpleGraph.yangMaoBeta`, `SimpleGraph.yangMaoBeta_pos`, `SimpleGraph.yangMaoBeta_lt_one`.
- `SimpleGraph.TopEdgeLabeling.exists_densityIncrement_singleton`,
  `SimpleGraph.TopEdgeLabeling.exists_densityIncrement_density_one`,
  `SimpleGraph.TopEdgeLabeling.not_densityIncrement_without_pos_density`,
  `SimpleGraph.TopEdgeLabeling.not_densityIncrement_full_reservoir`,
  `SimpleGraph.TopEdgeLabeling.exists_nontrivial_isColorBook`.
- `SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis`,
  `SimpleGraph.TopEdgeLabeling.yangMaoDensityIncrementHypothesis_def`,
  `SimpleGraph.TopEdgeLabeling.yangMaoDensityIncrementHypothesis_iff`,
  `SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis.exists_fintype`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Color Neighborhoods on a Reservoir -/

section ColorNeighbors

/-- The finset of vertices `y ∈ Y` adjacent to `x` in color `i` under `C`. -/
def TopEdgeLabeling.colorNeighborsOn {V κ : Type*} [DecidableEq V] [DecidableEq κ]
    (C : TopEdgeLabeling V κ) (i : κ) (x : V) (Y : Finset V) : Finset V :=
  Y.filter fun y ↦ ∃ h : x ≠ y, C.get x y h = i

/-- Definitional unfolding of `SimpleGraph.TopEdgeLabeling.colorNeighborsOn`. -/
lemma TopEdgeLabeling.colorNeighborsOn_def {V κ : Type*} [DecidableEq V] [DecidableEq κ]
    (C : TopEdgeLabeling V κ) (i : κ) (x : V) (Y : Finset V) :
    C.colorNeighborsOn i x Y = Y.filter fun y ↦ ∃ h : x ≠ y, C.get x y h = i := by rfl

/-- Membership characterization for `SimpleGraph.TopEdgeLabeling.colorNeighborsOn`. -/
@[simp, grind =]
lemma TopEdgeLabeling.mem_colorNeighborsOn {V κ : Type*} [DecidableEq V] [DecidableEq κ]
    {C : TopEdgeLabeling V κ} {i : κ} {x y : V} {Y : Finset V} :
    y ∈ C.colorNeighborsOn i x Y ↔ y ∈ Y ∧ ∃ h : x ≠ y, C.get x y h = i := by
  simp [TopEdgeLabeling.colorNeighborsOn_def]

/-- Adjacency characterization for membership in `colorNeighborsOn`. -/
lemma TopEdgeLabeling.mem_colorNeighborsOn_iff_adj {V κ : Type*} [DecidableEq V] [DecidableEq κ]
    {C : TopEdgeLabeling V κ} {i : κ} {x y : V} {Y : Finset V} :
    y ∈ C.colorNeighborsOn i x Y ↔ y ∈ Y ∧ (C.labelGraph i).Adj x y := by
  simp [TopEdgeLabeling.labelGraph_adj]

/-- Every color neighborhood inside `Y` is a subset of `Y`. -/
lemma TopEdgeLabeling.colorNeighborsOn_subset {V κ : Type*} [DecidableEq V] [DecidableEq κ]
    (C : TopEdgeLabeling V κ) (i : κ) (x : V) (Y : Finset V) :
    C.colorNeighborsOn i x Y ⊆ Y :=
  Finset.filter_subset _ Y

/-- A vertex `x` never belongs to its own color neighborhood `C.colorNeighborsOn i x Y`. -/
lemma TopEdgeLabeling.not_mem_colorNeighborsOn_self {V κ : Type*} [DecidableEq V] [DecidableEq κ]
    (C : TopEdgeLabeling V κ) (i : κ) (x : V) (Y : Finset V) :
    x ∉ C.colorNeighborsOn i x Y := by
  intro hx
  obtain ⟨-, hne, -⟩ := TopEdgeLabeling.mem_colorNeighborsOn.mp hx
  exact hne rfl

/-- Any color neighborhood `C.colorNeighborsOn i x Y` lies inside `Y.erase x`. -/
lemma TopEdgeLabeling.colorNeighborsOn_subset_erase {V κ : Type*} [DecidableEq V] [DecidableEq κ]
    (C : TopEdgeLabeling V κ) (i : κ) (x : V) (Y : Finset V) :
    C.colorNeighborsOn i x Y ⊆ Y.erase x := by
  intro y hy
  obtain ⟨hyY, hne, -⟩ := TopEdgeLabeling.mem_colorNeighborsOn.mp hy
  exact Finset.mem_erase.mpr ⟨hne.symm, hyY⟩

/-- Cardinality of `C.colorNeighborsOn i x Y` is at most `Y.card`. -/
lemma TopEdgeLabeling.card_colorNeighborsOn_le {V κ : Type*} [DecidableEq V] [DecidableEq κ]
    (C : TopEdgeLabeling V κ) (i : κ) (x : V) (Y : Finset V) :
    (C.colorNeighborsOn i x Y).card ≤ Y.card :=
  Finset.card_le_card (C.colorNeighborsOn_subset i x Y)

/-- Distinct colors yield pairwise disjoint color neighborhoods on `Y`. -/
lemma TopEdgeLabeling.pairwiseDisjoint_colorNeighborsOn {V κ : Type*}
    [DecidableEq V] [DecidableEq κ] (C : TopEdgeLabeling V κ) (x : V) (Y : Finset V) :
    Set.PairwiseDisjoint (Set.univ : Set κ) (fun i ↦ C.colorNeighborsOn i x Y) := by
  intro i _ j _ hij
  change Disjoint (C.colorNeighborsOn i x Y) (C.colorNeighborsOn j x Y)
  rw [Finset.disjoint_left]
  intro y hyi hyj
  obtain ⟨-, hnei, hci⟩ := TopEdgeLabeling.mem_colorNeighborsOn.mp hyi
  obtain ⟨-, hnej, hcj⟩ := TopEdgeLabeling.mem_colorNeighborsOn.mp hyj
  have hcj' : C.get x y hnei = j := hcj
  exact hij (hci.symm.trans hcj')

/-- The union of `C.colorNeighborsOn i x Y` over all `i : κ` equals `Y.erase x`. -/
lemma TopEdgeLabeling.biUnion_colorNeighborsOn {V κ : Type*}
    [DecidableEq V] [DecidableEq κ] [Fintype κ]
    (C : TopEdgeLabeling V κ) (x : V) (Y : Finset V) :
    Finset.univ.biUnion (fun i ↦ C.colorNeighborsOn i x Y) = Y.erase x := by
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, TopEdgeLabeling.mem_colorNeighborsOn,
    Finset.mem_erase]
  constructor
  · rintro ⟨i, hyY, hne, -⟩
    exact ⟨hne.symm, hyY⟩
  · rintro ⟨hne, hyY⟩
    exact ⟨C.get x y hne.symm, hyY, hne.symm, rfl⟩

/-- Exact degree partition identity: the sum of `(C.colorNeighborsOn i x Y).card` over all
`i : κ` equals `(Y.erase x).card`. -/
theorem TopEdgeLabeling.card_sum_colorNeighborsOn {V κ : Type*}
    [DecidableEq V] [DecidableEq κ] [Fintype κ]
    (C : TopEdgeLabeling V κ) (x : V) (Y : Finset V) :
    ∑ i : κ, (C.colorNeighborsOn i x Y).card = (Y.erase x).card := by
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦
    C.pairwiseDisjoint_colorNeighborsOn x Y (Set.mem_univ i) (Set.mem_univ j) hij),
    C.biUnion_colorNeighborsOn]

/-- Natural-number color pigeonhole on `Y.erase x`: some color `j : κ` satisfies
`(Y.erase x).card ≤ Fintype.card κ * (C.colorNeighborsOn j x Y).card`. -/
theorem TopEdgeLabeling.exists_color_card_erase_le_mul_colorNeighborsOn {V κ : Type*}
    [DecidableEq V] [DecidableEq κ] [Fintype κ] [Nonempty κ]
    (C : TopEdgeLabeling V κ) (x : V) (Y : Finset V) :
    ∃ j : κ, (Y.erase x).card ≤ Fintype.card κ * (C.colorNeighborsOn j x Y).card := by
  by_contra! h
  have hsum : ∑ i : κ, (C.colorNeighborsOn i x Y).card * Fintype.card κ <
      ∑ _i : κ, (Y.erase x).card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ by
      rw [mul_comm]; exact h i
  rw [← Finset.sum_mul, C.card_sum_colorNeighborsOn, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm] at hsum
  exact hsum.false

/-- Real-valued color pigeonhole on `Y.erase x`: some color `j : κ` satisfies
`((Y.erase x).card : ℝ) / (Fintype.card κ : ℝ) ≤ ((C.colorNeighborsOn j x Y).card : ℝ)`. -/
theorem TopEdgeLabeling.exists_color_card_colorNeighborsOn_ge {V κ : Type*}
    [DecidableEq V] [DecidableEq κ] [Fintype κ] [Nonempty κ]
    (C : TopEdgeLabeling V κ) (x : V) (Y : Finset V) :
    ∃ j : κ, ((Y.erase x).card : ℝ) / (Fintype.card κ : ℝ) ≤
      ((C.colorNeighborsOn j x Y).card : ℝ) := by
  obtain ⟨j, hj⟩ := C.exists_color_card_erase_le_mul_colorNeighborsOn x Y
  refine ⟨j, ?_⟩
  have hκ : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hκ, mul_comm]
  exact_mod_cast hj

/-- Transport of `colorNeighborsOn` along vertex and color equivalences `e : V ≃ V'` and
`f : κ ≃ κ'`. -/
lemma TopEdgeLabeling.colorNeighborsOn_map_equiv {V V' κ κ' : Type*}
    [DecidableEq V] [DecidableEq V'] [DecidableEq κ] [DecidableEq κ']
    (e : V ≃ V') (f : κ ≃ κ') (C : TopEdgeLabeling V κ) (i : κ) (x : V) (Y : Finset V) :
    TopEdgeLabeling.colorNeighborsOn
        ((C.pullback e.symm.toEmbedding).compRight f : TopEdgeLabeling V' κ')
        (f i) (e x) (Y.map e.toEmbedding) =
      (C.colorNeighborsOn i x Y).map e.toEmbedding := by
  ext y'
  simp only [TopEdgeLabeling.mem_colorNeighborsOn, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨⟨y, hyY, rfl⟩, hne, hget⟩
    have hxy : x ≠ y := fun hxy ↦ hne (congrArg e hxy)
    refine ⟨y, ⟨hyY, hxy, ?_⟩, rfl⟩
    have hget' :
        (((C.pullback e.symm.toEmbedding).compRight f : TopEdgeLabeling V' κ').get
          (e x) (e y) hne) =
          f (C.get x y hxy) := by
      refine congrArg f ?_
      change C (SimpleGraph.Hom.mapEdgeSet
          (⟨e.symm, by simp⟩ : (⊤ : SimpleGraph V') →g (⊤ : SimpleGraph V))
          ⟨s(e x, e y), hne⟩) = C ⟨s(x, y), hxy⟩
      congr 1; apply Subtype.ext
      change s(e.symm (e x), e.symm (e y)) = s(x, y)
      rw [e.symm_apply_apply, e.symm_apply_apply]
    exact f.injective (hget'.symm.trans hget)
  · rintro ⟨y, ⟨hyY, hne, hget⟩, rfl⟩
    refine ⟨⟨y, hyY, rfl⟩, e.injective.ne hne, ?_⟩
    have heq :
        (((C.pullback e.symm.toEmbedding).compRight f : TopEdgeLabeling V' κ').get
          (e x) (e y) (e.injective.ne hne)) =
          f (C.get x y hne) := by
      refine congrArg f ?_
      change C (SimpleGraph.Hom.mapEdgeSet
          (⟨e.symm, by simp⟩ : (⊤ : SimpleGraph V') →g (⊤ : SimpleGraph V))
          ⟨s(e x, e y), e.injective.ne hne⟩) = C ⟨s(x, y), hne⟩
      congr 1; apply Subtype.ext
      change s(e.symm (e x), e.symm (e y)) = s(x, y)
      rw [e.symm_apply_apply, e.symm_apply_apply]
    exact heq.trans (congrArg f hget)

end ColorNeighbors

/-! ### 2. Minimum Color Density -/

section MinColorDensity

/-- The minimum color-`i` degree density from `X` into `Y`, defined as
`(X.inf' _ fun x ↦ (C.colorNeighborsOn i x Y).card) / Y.card` when `X` and `Y` are nonempty, and
`0` otherwise. -/
noncomputable def TopEdgeLabeling.minColorDensity {V κ : Type*} [DecidableEq V] [DecidableEq κ]
    (C : TopEdgeLabeling V κ) (i : κ) (X Y : Finset V) : ℝ :=
  if h : X.Nonempty ∧ Y.Nonempty then
    ((X.inf' h.1 fun x ↦ (C.colorNeighborsOn i x Y).card : ℕ) : ℝ) / (Y.card : ℝ)
  else 0

/-- Definitional unfolding of `SimpleGraph.TopEdgeLabeling.minColorDensity`. -/
lemma TopEdgeLabeling.minColorDensity_def {V κ : Type*} [DecidableEq V] [DecidableEq κ]
    (C : TopEdgeLabeling V κ) (i : κ) (X Y : Finset V) :
    C.minColorDensity i X Y =
      if h : X.Nonempty ∧ Y.Nonempty then
        ((X.inf' h.1 fun x ↦ (C.colorNeighborsOn i x Y).card : ℕ) : ℝ) / (Y.card : ℝ)
      else 0 := by rfl

/-- Nonnegativity of `SimpleGraph.TopEdgeLabeling.minColorDensity`. -/
lemma TopEdgeLabeling.minColorDensity_nonneg {V κ : Type*} [DecidableEq V] [DecidableEq κ]
    (C : TopEdgeLabeling V κ) (i : κ) (X Y : Finset V) :
    0 ≤ C.minColorDensity i X Y := by
  rw [TopEdgeLabeling.minColorDensity_def]
  split_ifs
  · positivity
  · rfl

/-- Upper bound `C.minColorDensity i X Y ≤ 1`. -/
lemma TopEdgeLabeling.minColorDensity_le_one {V κ : Type*} [DecidableEq V] [DecidableEq κ]
    (C : TopEdgeLabeling V κ) (i : κ) (X Y : Finset V) :
    C.minColorDensity i X Y ≤ 1 := by
  rw [TopEdgeLabeling.minColorDensity_def]
  split_ifs with h
  · obtain ⟨x, hx⟩ := h.1
    have hY : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr h.2.card_pos
    rw [div_le_one hY]
    have hle : X.inf' h.1 (fun z ↦ (C.colorNeighborsOn i z Y).card) ≤ Y.card :=
      (Finset.inf'_le (fun z ↦ (C.colorNeighborsOn i z Y).card) hx).trans
        (C.card_colorNeighborsOn_le i x Y)
    exact_mod_cast hle
  · norm_num

/-- Exact product identity: when `X` and `Y` are nonempty, multiplying `C.minColorDensity i X Y`
by `(Y.card : ℝ)` recovers the natural-number infimum of `(C.colorNeighborsOn i x Y).card`. -/
theorem TopEdgeLabeling.minColorDensity_mul_card {V κ : Type*} [DecidableEq V] [DecidableEq κ]
    (C : TopEdgeLabeling V κ) (i : κ) {X Y : Finset V} (hX : X.Nonempty) (hY : Y.Nonempty) :
    C.minColorDensity i X Y * (Y.card : ℝ) =
      ((X.inf' hX fun x ↦ (C.colorNeighborsOn i x Y).card : ℕ) : ℝ) := by
  rw [TopEdgeLabeling.minColorDensity_def, dite_eq_left ⟨hX, hY⟩]
  have hYne : (Y.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hY.card_pos.ne'
  exact div_mul_cancel₀ _ hYne

/-- For every `x ∈ X` and nonempty `Y`, `C.minColorDensity i X Y` is at most the normalized
color-`i` degree of `x` in `Y`. -/
lemma TopEdgeLabeling.minColorDensity_le_card_div {V κ : Type*} [DecidableEq V] [DecidableEq κ]
    (C : TopEdgeLabeling V κ) (i : κ) {X Y : Finset V} {x : V} (hx : x ∈ X) (hY : Y.Nonempty) :
    C.minColorDensity i X Y ≤ ((C.colorNeighborsOn i x Y).card : ℝ) / (Y.card : ℝ) := by
  have hX : X.Nonempty := ⟨x, hx⟩
  rw [TopEdgeLabeling.minColorDensity_def, dite_eq_left ⟨hX, hY⟩]
  have hYpos : (0 : ℝ) ≤ (Y.card : ℝ) := Nat.cast_nonneg _
  refine div_le_div_of_nonneg_right ?_ hYpos
  exact_mod_cast Finset.inf'_le (fun z ↦ (C.colorNeighborsOn i z Y).card) hx

/-- Lower-bound threshold characterization for `minColorDensity` when `X` and `Y` are nonempty. -/
theorem TopEdgeLabeling.le_minColorDensity_iff {V κ : Type*} [DecidableEq V] [DecidableEq κ]
    (C : TopEdgeLabeling V κ) (i : κ) {X Y : Finset V} (hX : X.Nonempty) (hY : Y.Nonempty)
    {p : ℝ} :
    p ≤ C.minColorDensity i X Y ↔
      ∀ x ∈ X, p * (Y.card : ℝ) ≤ ((C.colorNeighborsOn i x Y).card : ℝ) := by
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hY.card_pos
  rw [TopEdgeLabeling.minColorDensity_def, dite_eq_left ⟨hX, hY⟩, le_div_iff₀ hYpos]
  constructor
  · intro hp x hx
    have hinf : ((X.inf' hX fun z ↦ (C.colorNeighborsOn i z Y).card : ℕ) : ℝ) ≤
        ((C.colorNeighborsOn i x Y).card : ℝ) := by
      exact_mod_cast Finset.inf'_le (fun z ↦ (C.colorNeighborsOn i z Y).card) hx
    exact hp.trans hinf
  · intro h
    obtain ⟨x, hx, hmin⟩ := Finset.exists_mem_eq_inf' hX (fun z ↦ (C.colorNeighborsOn i z Y).card)
    rw [hmin]
    exact h x hx

/-- Passing to a nonempty subset `X' ⊆ X` cannot decrease `minColorDensity`. -/
lemma TopEdgeLabeling.minColorDensity_mono_left {V κ : Type*} [DecidableEq V] [DecidableEq κ]
    (C : TopEdgeLabeling V κ) (i : κ) {X X' Y : Finset V}
    (hsub : X' ⊆ X) (hX' : X'.Nonempty) :
    C.minColorDensity i X Y ≤ C.minColorDensity i X' Y := by
  by_cases hY : Y.Nonempty
  · have hX : X.Nonempty := hX'.mono hsub
    rw [TopEdgeLabeling.minColorDensity_def, dite_eq_left ⟨hX, hY⟩,
      TopEdgeLabeling.minColorDensity_def, dite_eq_left ⟨hX', hY⟩]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast Finset.inf'_mono (fun z ↦ (C.colorNeighborsOn i z Y).card) hsub hX'
  · have hYe : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hY
    subst hYe
    simp [TopEdgeLabeling.minColorDensity_def]

/-- Exact formula for `minColorDensity` on a singleton `{x}` when `Y` is nonempty. -/
lemma TopEdgeLabeling.minColorDensity_singleton {V κ : Type*} [DecidableEq V] [DecidableEq κ]
    (C : TopEdgeLabeling V κ) (i : κ) (x : V) {Y : Finset V} (hY : Y.Nonempty) :
    C.minColorDensity i {x} Y = ((C.colorNeighborsOn i x Y).card : ℝ) / (Y.card : ℝ) := by
  rw [TopEdgeLabeling.minColorDensity_def,
    dite_eq_left ⟨Finset.singleton_nonempty x, hY⟩, Finset.inf'_singleton]

/-- Characterization of `C.minColorDensity i X Y = 1` for nonempty `X` and `Y`: every pair
`(x, y) ∈ X × Y` has `x ≠ y` and edge color `i`. -/
theorem TopEdgeLabeling.minColorDensity_eq_one_iff {V κ : Type*} [DecidableEq V] [DecidableEq κ]
    (C : TopEdgeLabeling V κ) (i : κ) {X Y : Finset V} (hX : X.Nonempty) (hY : Y.Nonempty) :
    C.minColorDensity i X Y = 1 ↔ ∀ x ∈ X, ∀ y ∈ Y, ∃ h : x ≠ y, C.get x y h = i := by
  constructor
  · intro h x hx y hy
    have hge : 1 ≤ C.minColorDensity i X Y := h.symm.le
    have hcard := (C.le_minColorDensity_iff i hX hY).mp hge x hx
    rw [one_mul] at hcard
    have hcard_nat : Y.card ≤ (C.colorNeighborsOn i x Y).card := by exact_mod_cast hcard
    have heq : C.colorNeighborsOn i x Y = Y :=
      Finset.eq_of_subset_of_card_le (C.colorNeighborsOn_subset i x Y) hcard_nat
    have hymem : y ∈ C.colorNeighborsOn i x Y := by rw [heq]; exact hy
    exact (TopEdgeLabeling.mem_colorNeighborsOn.mp hymem).2
  · intro h
    refine le_antisymm (C.minColorDensity_le_one i X Y) ?_
    refine (C.le_minColorDensity_iff i hX hY).mpr fun x hx ↦ ?_
    rw [one_mul]
    have heq : C.colorNeighborsOn i x Y = Y := by
      ext y
      simp only [TopEdgeLabeling.mem_colorNeighborsOn]
      exact ⟨fun hy ↦ hy.1, fun hyY ↦ ⟨hyY, h x hx y hyY⟩⟩
    rw [heq]

/-- Invariance of `minColorDensity` under vertex and palette equivalences `e : V ≃ V'` and
`f : κ ≃ κ'`. -/
theorem TopEdgeLabeling.minColorDensity_map_equiv {V V' κ κ' : Type*}
    [DecidableEq V] [DecidableEq V'] [DecidableEq κ] [DecidableEq κ']
    (e : V ≃ V') (f : κ ≃ κ') (C : TopEdgeLabeling V κ) (i : κ) (X Y : Finset V) :
    TopEdgeLabeling.minColorDensity
        ((C.pullback e.symm.toEmbedding).compRight f : TopEdgeLabeling V' κ')
        (f i) (X.map e.toEmbedding) (Y.map e.toEmbedding) =
      C.minColorDensity i X Y := by
  rw [TopEdgeLabeling.minColorDensity_def, TopEdgeLabeling.minColorDensity_def]
  have hXiff : (X.map e.toEmbedding).Nonempty ↔ X.Nonempty := Finset.map_nonempty
  have hYiff : (Y.map e.toEmbedding).Nonempty ↔ Y.Nonempty := Finset.map_nonempty
  by_cases h : X.Nonempty ∧ Y.Nonempty
  · have h' : (X.map e.toEmbedding).Nonempty ∧ (Y.map e.toEmbedding).Nonempty :=
      ⟨hXiff.mpr h.1, hYiff.mpr h.2⟩
    rw [dite_eq_left h', dite_eq_left h, Finset.card_map]
    congr 2
    have hinf :
        (X.map e.toEmbedding).inf' h'.1
            (fun x' ↦ (TopEdgeLabeling.colorNeighborsOn
              ((C.pullback e.symm.toEmbedding).compRight f : TopEdgeLabeling V' κ')
              (f i) x' (Y.map e.toEmbedding)).card) =
          X.inf' h.1 (fun x ↦ (C.colorNeighborsOn i x Y).card) := by
      rw [Finset.inf'_map]
      refine Finset.inf'_congr h.1 rfl fun x _ ↦ ?_
      dsimp
      rw [C.colorNeighborsOn_map_equiv e f i x Y, Finset.card_map]
    exact_mod_cast hinf
  · have h' : ¬ ((X.map e.toEmbedding).Nonempty ∧ (Y.map e.toEmbedding).Nonempty) := by
      rwa [hXiff, hYiff]
    rw [dite_eq_right h', dite_eq_right h]

end MinColorDensity

/-! ### 3. Monochromatic Color Books and the Yang–Mao Parameter -/

section BooksAndBeta

/-- A color-`i` book `(T, P)` under `C : TopEdgeLabeling V κ`: `T` and `P` are disjoint finsets,
`T` induces a clique in `C.labelGraph i`, and every edge between `T` and `P` has color `i`. -/
def TopEdgeLabeling.IsColorBook {V κ : Type*} (C : TopEdgeLabeling V κ)
    (i : κ) (T P : Finset V) : Prop :=
  Disjoint T P ∧ (C.labelGraph i).IsClique (T : Set V) ∧
    ∀ x ∈ T, ∀ y ∈ P, ∃ h : x ≠ y, C.get x y h = i

/-- Definitional unfolding of `SimpleGraph.TopEdgeLabeling.IsColorBook`. -/
lemma TopEdgeLabeling.isColorBook_def {V κ : Type*} (C : TopEdgeLabeling V κ)
    (i : κ) (T P : Finset V) :
    C.IsColorBook i T P =
      (Disjoint T P ∧ (C.labelGraph i).IsClique (T : Set V) ∧
        ∀ x ∈ T, ∀ y ∈ P, ∃ h : x ≠ y, C.get x y h = i) := by rfl

/-- Characterization of `SimpleGraph.TopEdgeLabeling.IsColorBook`. -/
@[simp, grind =]
lemma TopEdgeLabeling.isColorBook_iff {V κ : Type*} {C : TopEdgeLabeling V κ}
    {i : κ} {T P : Finset V} :
    C.IsColorBook i T P ↔
      Disjoint T P ∧ (C.labelGraph i).IsClique (T : Set V) ∧
        ∀ x ∈ T, ∀ y ∈ P, ∃ h : x ≠ y, C.get x y h = i := by rfl

/-- An empty spine `∅` forms a color-`i` book with any page reservoir `P`. -/
lemma TopEdgeLabeling.isColorBook_empty_left {V κ : Type*} (C : TopEdgeLabeling V κ)
    (i : κ) (P : Finset V) : C.IsColorBook i ∅ P := by
  refine ⟨Finset.disjoint_empty_left P, ?_, fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩
  simp

/-- Shrinking the page reservoir `P` preserves `IsColorBook`. -/
lemma TopEdgeLabeling.IsColorBook.mono_right {V κ : Type*} {C : TopEdgeLabeling V κ}
    {i : κ} {T P P' : Finset V} (h : C.IsColorBook i T P) (hP' : P' ⊆ P) :
    C.IsColorBook i T P' :=
  ⟨h.1.mono_right hP', h.2.1, fun x hx y hy ↦ h.2.2 x hx y (hP' hy)⟩

/-- Extending the spine `T` of a color-`i` book `(T, P)` by a page vertex `v ∈ P` while restricting
the pages to `C.colorNeighborsOn i v P` yields a color-`i` book. -/
theorem TopEdgeLabeling.IsColorBook.insert_of_mem {V κ : Type*} [DecidableEq V] [DecidableEq κ]
    {C : TopEdgeLabeling V κ} {i : κ} {T P : Finset V}
    (h : C.IsColorBook i T P) {v : V} (hv : v ∈ P) :
    C.IsColorBook i (insert v T) (C.colorNeighborsOn i v P) := by
  have hsub : C.colorNeighborsOn i v P ⊆ P := C.colorNeighborsOn_subset i v P
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.disjoint_insert_left.mpr
      ⟨C.not_mem_colorNeighborsOn_self i v P, h.1.mono_right hsub⟩
  · rw [Finset.coe_insert]
    refine h.2.1.insert fun x hx _ ↦ ?_
    obtain ⟨hne, hget⟩ := h.2.2 x hx v hv
    exact (TopEdgeLabeling.labelGraph_adj v x).mpr
      ⟨hne.symm, (EdgeLabeling.get_comm x v hne.symm).trans hget⟩
  · intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hxT
    · exact (TopEdgeLabeling.mem_colorNeighborsOn.mp hy).2
    · exact h.2.2 x hxT y (hsub hy)

/-- The Yang–Mao multicolor density-increment parameter
`β(r) = 1 / (4 * r * 2 ^ (r - 1) * (r + 1))`. -/
noncomputable def yangMaoBeta (r : ℕ) : ℝ :=
  1 / (4 * (r : ℝ) * (2 : ℝ) ^ (r - 1) * ((r : ℝ) + 1))

/-- Definitional unfolding of `SimpleGraph.yangMaoBeta`. -/
lemma yangMaoBeta_def (r : ℕ) :
    yangMaoBeta r = 1 / (4 * (r : ℝ) * (2 : ℝ) ^ (r - 1) * ((r : ℝ) + 1)) := by rfl

/-- Positivity of `SimpleGraph.yangMaoBeta r` for every `1 ≤ r`. -/
lemma yangMaoBeta_pos {r : ℕ} (hr : 1 ≤ r) : 0 < yangMaoBeta r := by
  rw [yangMaoBeta_def]
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  positivity

/-- Upper bound `SimpleGraph.yangMaoBeta r < 1` for every `1 ≤ r` (and in particular `2 ≤ r`). -/
lemma yangMaoBeta_lt_one {r : ℕ} (hr : 1 ≤ r) : yangMaoBeta r < 1 := by
  rw [yangMaoBeta_def, div_lt_one]
  · have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (r - 1) := one_le_pow₀ (by norm_num)
    have hmul : (1 : ℝ) ≤ (r : ℝ) * (2 : ℝ) ^ (r - 1) :=
      one_le_mul_of_one_le_of_one_le hr1 hpow
    nlinarith
  · have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    positivity

end BooksAndBeta

/-! ### 4. Base Cases and Sharpness Witnesses -/

section BaseCasesAndSharpness

/-- **Singleton base case (`X = {x₀}`).** For every `d ≥ 1`, `c ≥ 0`, nonempty reservoirs `Y i`,
positive minimum densities `0 < C.minColorDensity i {x₀} (Y i)`, and positive loss parameters
`α i > 0`, taking `x = x₀ ∈ {x₀}`, `X' = {x₀}`, `Y'_i = C.colorNeighborsOn i x₀ (Y i)`,
`lam = 0 ≥ -1`, and any color `ℓ : κ` satisfies every density-increment conclusion
unconditionally (including `((Y' i).card : ℝ) = p i * ((Y i).card : ℝ)` with
`p i := C.minColorDensity i {x₀} (Y i)` and `C.IsColorBook ℓ X' (Y' ℓ)`). -/
theorem TopEdgeLabeling.exists_densityIncrement_singleton {V κ : Type*}
    [DecidableEq V] [DecidableEq κ] [Fintype κ] [Nonempty κ]
    (C : TopEdgeLabeling V κ) (x₀ : V) (Y : κ → Finset V) (α : κ → ℝ)
    {d c : ℝ} (hd : 1 ≤ d) (hc : 0 ≤ c)
    (hY : ∀ i, (Y i).Nonempty)
    (hp_pos : ∀ i, 0 < C.minColorDensity i {x₀} (Y i))
    (hα : ∀ i, 0 < α i) :
    ∃ (x : V) (ℓ : κ) (lam : ℝ) (X' : Finset V) (Y' : κ → Finset V),
      x ∈ ({x₀} : Finset V) ∧
      -1 ≤ lam ∧
      X' ⊆ ({x₀} : Finset V) ∧ X'.Nonempty ∧
      (∀ i, Y' i ⊆ C.colorNeighborsOn i x (Y i)) ∧
      (∀ i, (Y' i).Nonempty) ∧
      yangMaoBeta (Fintype.card κ) * Real.exp (-c * (lam + 1) ^ (1 / d)) *
        (({x₀} : Finset V).card : ℝ) ≤ (X'.card : ℝ) ∧
      C.minColorDensity ℓ {x₀} (Y ℓ) + lam * α ℓ ≤ C.minColorDensity ℓ X' (Y' ℓ) ∧
      (∀ i, ((Y' i).card : ℝ) = C.minColorDensity i {x₀} (Y i) * ((Y i).card : ℝ)) ∧
      (∀ i, C.minColorDensity i {x₀} (Y i) - α i ≤ C.minColorDensity i X' (Y' i)) ∧
      C.IsColorBook ℓ X' (Y' ℓ) := by
  obtain ⟨ℓ⟩ := ‹Nonempty κ›
  let X' : Finset V := {x₀}
  let Y' : κ → Finset V := fun i ↦ C.colorNeighborsOn i x₀ (Y i)
  have hcard_eq : ∀ i, ((Y' i).card : ℝ) = C.minColorDensity i {x₀} (Y i) * ((Y i).card : ℝ) :=
    fun i ↦ by rw [C.minColorDensity_singleton i x₀ (hY i), div_mul_cancel₀ _
      (Nat.cast_ne_zero.mpr (hY i).card_pos.ne')]
  have hY'_ne : ∀ i, (Y' i).Nonempty := fun i ↦ by
    have hYi_pos : (0 : ℝ) < ((Y i).card : ℝ) := Nat.cast_pos.mpr (hY i).card_pos
    have hpos : (0 : ℝ) < ((Y' i).card : ℝ) := by
      rw [hcard_eq i]; exact mul_pos (hp_pos i) hYi_pos
    exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  have hdens1 : ∀ i, C.minColorDensity i X' (Y' i) = 1 := fun i ↦ by
    refine (C.minColorDensity_eq_one_iff i (Finset.singleton_nonempty x₀) (hY'_ne i)).mpr ?_
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx]
    exact (TopEdgeLabeling.mem_colorNeighborsOn.mp hy).2
  have hβ_lt : yangMaoBeta (Fintype.card κ) ≤ 1 := (yangMaoBeta_lt_one Fintype.card_pos).le
  have hexp : Real.exp (-c * ((0 : ℝ) + 1) ^ (1 / d)) ≤ 1 := by
    have hd_pos : 0 < 1 / d := div_pos one_pos (lt_of_lt_of_le zero_lt_one hd)
    rw [zero_add, Real.one_rpow, mul_one, Real.exp_le_one_iff]
    exact neg_nonpos.mpr hc
  have hret : yangMaoBeta (Fintype.card κ) * Real.exp (-c * ((0 : ℝ) + 1) ^ (1 / d)) *
      (({x₀} : Finset V).card : ℝ) ≤ (X'.card : ℝ) := by
    calc yangMaoBeta (Fintype.card κ) * Real.exp (-c * ((0 : ℝ) + 1) ^ (1 / d)) *
          (({x₀} : Finset V).card : ℝ)
        ≤ 1 * 1 * 1 := by
          rw [Finset.card_singleton, Nat.cast_one]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hβ_lt hexp (Real.exp_pos _).le zero_le_one) zero_le_one
      _ = (X'.card : ℝ) := by simp [X']
  have hbook : C.IsColorBook ℓ X' (Y' ℓ) := by
    refine ⟨Finset.disjoint_singleton_left.mpr (C.not_mem_colorNeighborsOn_self ℓ x₀ (Y ℓ)), ?_, ?_⟩
    · simp [X']
    · intro x hx y hy
      rw [Finset.mem_singleton.mp hx]
      exact (TopEdgeLabeling.mem_colorNeighborsOn.mp hy).2
  refine ⟨x₀, ℓ, 0, X', Y', Finset.mem_singleton_self x₀, by norm_num, Finset.Subset.rfl,
    Finset.singleton_nonempty x₀, fun _ ↦ Finset.Subset.rfl, hY'_ne, hret, ?_, hcard_eq, ?_,
    hbook⟩
  · rw [hdens1 ℓ, zero_mul, add_zero]
    exact C.minColorDensity_le_one ℓ {x₀} (Y ℓ)
  · intro i
    rw [hdens1 i]
    have hle1 : C.minColorDensity i {x₀} (Y i) ≤ 1 := C.minColorDensity_le_one i {x₀} (Y i)
    linarith [hα i]

/-- **Density-one base case (`∀ i, C.minColorDensity i X (Y i) = 1`).** For every `d ≥ 1`, `c ≥ 0`,
nonempty `X` and `Y i` satisfying `C.minColorDensity i X (Y i) = 1` for all `i : κ`, and positive
loss parameters `α i > 0`, taking any `x ∈ X`, any `ℓ : κ`, `lam = 0 ≥ -1`, `X' = X`, and
`Y' i = Y i` satisfies every density-increment conclusion unconditionally, and moreover yields a
monochromatic spine clique `T ⊆ X` of cardinality `min 2 X.card` forming a color-`i` book
`(T, Y i)`. -/
theorem TopEdgeLabeling.exists_densityIncrement_density_one {V κ : Type*}
    [DecidableEq V] [DecidableEq κ] [Fintype κ] [Nonempty κ]
    (C : TopEdgeLabeling V κ) (X : Finset V) (Y : κ → Finset V) (α : κ → ℝ)
    {d c : ℝ} (hd : 1 ≤ d) (hc : 0 ≤ c)
    (hX : X.Nonempty) (hY : ∀ i, (Y i).Nonempty)
    (h1 : ∀ i, C.minColorDensity i X (Y i) = 1)
    (hα : ∀ i, 0 < α i) :
    (∃ (x : V) (ℓ : κ) (lam : ℝ) (X' : Finset V) (Y' : κ → Finset V),
      x ∈ X ∧ -1 ≤ lam ∧ X' ⊆ X ∧ X'.Nonempty ∧
      (∀ i, Y' i ⊆ C.colorNeighborsOn i x (Y i)) ∧ (∀ i, (Y' i).Nonempty) ∧
      yangMaoBeta (Fintype.card κ) * Real.exp (-c * (lam + 1) ^ (1 / d)) *
        (X.card : ℝ) ≤ (X'.card : ℝ) ∧
      C.minColorDensity ℓ X (Y ℓ) + lam * α ℓ ≤ C.minColorDensity ℓ X' (Y' ℓ) ∧
      (∀ i, ((Y' i).card : ℝ) = C.minColorDensity i X (Y i) * ((Y i).card : ℝ)) ∧
      (∀ i, C.minColorDensity i X (Y i) - α i ≤ C.minColorDensity i X' (Y' i))) ∧
    (∃ (i : κ) (T : Finset V),
      T ⊆ X ∧ T.card = min 2 X.card ∧ C.IsColorBook i T (Y i)) := by
  have hcomplete : ∀ i : κ, ∀ x ∈ X, ∀ y ∈ Y i, ∃ h : x ≠ y, C.get x y h = i := fun i ↦
    (C.minColorDensity_eq_one_iff i hX (hY i)).mp (h1 i)
  have hdisj : ∀ i : κ, Disjoint X (Y i) := fun i ↦ by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨hne, -⟩ := hcomplete i x hx x hy
    exact hne rfl
  constructor
  · obtain ⟨x₀, hx₀⟩ := hX
    obtain ⟨ℓ⟩ := ‹Nonempty κ›
    have hYi_sub : ∀ i, Y i ⊆ C.colorNeighborsOn i x₀ (Y i) := fun i y hy ↦
      TopEdgeLabeling.mem_colorNeighborsOn.mpr ⟨hy, hcomplete i x₀ hx₀ y hy⟩
    have hβ_lt : yangMaoBeta (Fintype.card κ) ≤ 1 := (yangMaoBeta_lt_one Fintype.card_pos).le
    have hexp : Real.exp (-c * ((0 : ℝ) + 1) ^ (1 / d)) ≤ 1 := by
      have hd_pos : 0 < 1 / d := div_pos one_pos (lt_of_lt_of_le zero_lt_one hd)
      rw [zero_add, Real.one_rpow, mul_one, Real.exp_le_one_iff]
      exact neg_nonpos.mpr hc
    have hret : yangMaoBeta (Fintype.card κ) * Real.exp (-c * ((0 : ℝ) + 1) ^ (1 / d)) *
        (X.card : ℝ) ≤ (X.card : ℝ) := by
      have hmul1 : yangMaoBeta (Fintype.card κ) * Real.exp (-c * ((0 : ℝ) + 1) ^ (1 / d)) ≤ 1 := by
        calc yangMaoBeta (Fintype.card κ) * Real.exp (-c * ((0 : ℝ) + 1) ^ (1 / d))
            ≤ 1 * 1 := mul_le_mul hβ_lt hexp (Real.exp_pos _).le zero_le_one
          _ = 1 := one_mul 1
      calc yangMaoBeta (Fintype.card κ) * Real.exp (-c * ((0 : ℝ) + 1) ^ (1 / d)) * (X.card : ℝ)
          ≤ 1 * (X.card : ℝ) := mul_le_mul_of_nonneg_right hmul1 (Nat.cast_nonneg _)
        _ = (X.card : ℝ) := one_mul _
    refine ⟨x₀, ℓ, 0, X, Y, hx₀, by norm_num, Finset.Subset.rfl, ⟨x₀, hx₀⟩, hYi_sub, hY, hret,
      ?_, ?_, ?_⟩
    · rw [h1 ℓ, zero_mul, add_zero]
    · intro i; rw [h1 i, one_mul]
    · intro i; rw [h1 i]; linarith [hα i]
  · by_cases hcard2 : 2 ≤ X.card
    · obtain ⟨x₀, hx₀, x₁, hx₁, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
      let i : κ := C.get x₀ x₁ hne
      let T : Finset V := {x₀, x₁}
      have hTsub : T ⊆ X := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hx₀
        · rw [Finset.mem_singleton.mp hz']; exact hx₁
      have hTcard : T.card = min 2 X.card := by
        rw [Finset.card_pair hne, min_eq_left hcard2]
      have hclique : (C.labelGraph i).IsClique (T : Set V) := by
        intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, T] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact (TopEdgeLabeling.labelGraph_adj a b).mpr ⟨hab, rfl⟩
        · exact (TopEdgeLabeling.labelGraph_adj a b).mpr
            ⟨hab, (C.get_comm a b hab.symm).symm.trans rfl⟩
        · exact (hab rfl).elim
      exact ⟨i, T, hTsub, hTcard,
        ⟨(hdisj i).mono_left hTsub, hclique, fun x hx y hy ↦ hcomplete i x (hTsub hx) y hy⟩⟩
    · obtain ⟨x₀, hx₀⟩ := hX
      obtain ⟨i⟩ := ‹Nonempty κ›
      have hX1 : X.card = 1 := by
        have hpos : 1 ≤ X.card := Finset.Nonempty.card_pos ⟨x₀, hx₀⟩
        omega
      have hTcard : ({x₀} : Finset V).card = min 2 X.card := by
        rw [Finset.card_singleton, hX1]
        exact (min_eq_right (by omega)).symm
      exact ⟨i, {x₀}, Finset.singleton_subset_iff.mpr hx₀, hTcard,
        ⟨(hdisj i).mono_left (Finset.singleton_subset_iff.mpr hx₀), by simp,
          fun x hx y hy ↦ hcomplete i x (Finset.mem_singleton.mp hx ▸ hx₀) y hy⟩⟩

/-- **Sharpness of `0 < p_i` on `Fin 3` with `Fin 2` colors.** When `p 0 = 0` is permitted, there
exist `C : TopEdgeLabeling (Fin 3) (Fin 2)` (all edges colored `1`), nonempty disjoint sets
`X = {0}` and `Y 0 = Y 1 = {1, 2}` satisfying `p 0 = C.minColorDensity 0 X (Y 0) = 0` and
`p 1 = C.minColorDensity 1 X (Y 1) = 1`, yet every subset `Y₀' ⊆ Fin 3` with
`Y₀'.card = p 0 * (Y 0).card` (or `Y₀' ⊆ C.colorNeighborsOn 0 0 (Y 0)`) is empty, refuting the
nonempty-`Y'` conclusion. -/
theorem TopEdgeLabeling.not_densityIncrement_without_pos_density :
    ∃ (C : TopEdgeLabeling (Fin 3) (Fin 2)) (X : Finset (Fin 3))
      (Y : Fin 2 → Finset (Fin 3)),
      X.Nonempty ∧ (∀ i, (Y i).Nonempty) ∧ (∀ i, Disjoint X (Y i)) ∧
      C.minColorDensity 0 X (Y 0) = 0 ∧
      C.minColorDensity 1 X (Y 1) = 1 ∧
      ∀ Y₀' : Finset (Fin 3),
        ((Y₀'.card : ℝ) = C.minColorDensity 0 X (Y 0) * ((Y 0).card : ℝ) ∨
          Y₀' ⊆ C.colorNeighborsOn 0 0 (Y 0)) →
        ¬ Y₀'.Nonempty := by
  let C : TopEdgeLabeling (Fin 3) (Fin 2) := fun _ ↦ 1
  let X : Finset (Fin 3) := {0}
  let Y : Fin 2 → Finset (Fin 3) := fun _ ↦ {1, 2}
  have hXne : X.Nonempty := Finset.singleton_nonempty 0
  have hYne : ∀ i, (Y i).Nonempty := fun _ ↦ ⟨1, by simp [Y]⟩
  have hdisj : ∀ i, Disjoint X (Y i) := fun _ ↦ by decide
  have hcn0 : C.colorNeighborsOn 0 0 (Y 0) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨-, h0y, hget⟩ := TopEdgeLabeling.mem_colorNeighborsOn.mp hy
    change (1 : Fin 2) = 0 at hget
    exact absurd hget (by decide)
  have hd0 : C.minColorDensity 0 X (Y 0) = 0 := by
    rw [C.minColorDensity_singleton 0 0 (hYne 0), hcn0, Finset.card_empty, Nat.cast_zero,
      zero_div]
  have hd1 : C.minColorDensity 1 X (Y 1) = 1 := by
    refine (C.minColorDensity_eq_one_iff 1 hXne (hYne 1)).mpr fun x hx y hy ↦ ?_
    have hx0 : x = 0 := Finset.mem_singleton.mp hx
    subst hx0
    have hyne : (0 : Fin 3) ≠ y := by
      have hy' : y = 1 ∨ y = 2 := by simpa [Y] using hy
      rcases hy' with rfl | rfl <;> decide
    exact ⟨hyne, rfl⟩
  refine ⟨C, X, Y, hXne, hYne, hdisj, hd0, hd1, ?_⟩
  intro Y₀' hcond hne
  rcases hcond with hcard | hsub
  · rw [hd0, zero_mul] at hcard
    have h0 : Y₀'.card = 0 := Nat.cast_eq_zero.mp hcard
    exact hne.card_pos.ne' h0
  · rw [hcn0, Finset.subset_empty] at hsub
    exact hne.ne_empty hsub

/-- **Sharpness of reservoir shrinking on `Fin 4` with `Fin 2` colors.** When the reservoir `Y i`
is kept unshrunk (`X'.card ≥ X.card`), there exist `C : TopEdgeLabeling (Fin 4) (Fin 2)`,
nonempty disjoint `X = {0, 1}` and `Y 0 = Y 1 = {2, 3}`, and `α 0 = α 1 = 1 / 4 > 0` with
`p i := C.minColorDensity i X (Y i) = 1 / 2 > 0`, such that for every `X' ⊆ X` with
`X.card ≤ X'.card`, every `x ∈ X`, and all subsets `Y' i ⊆ C.colorNeighborsOn i x (Y i)` with
`(Y' i).card = p i * (Y i).card`, both `C.minColorDensity 0 X' (Y' 0) = 0 < p 0 - α 0` and
`C.minColorDensity 1 X' (Y' 1) = 0 < p 1 - α 1`. -/
theorem TopEdgeLabeling.not_densityIncrement_full_reservoir :
    ∃ (C : TopEdgeLabeling (Fin 4) (Fin 2)) (X : Finset (Fin 4))
      (Y : Fin 2 → Finset (Fin 4)) (α : Fin 2 → ℝ),
      X.Nonempty ∧ (∀ i, (Y i).Nonempty) ∧ (∀ i, Disjoint X (Y i)) ∧
      (∀ i, 0 < α i) ∧
      (∀ i, C.minColorDensity i X (Y i) = 1 / 2) ∧
      ∀ (X' : Finset (Fin 4)) (x : Fin 4) (Y' : Fin 2 → Finset (Fin 4)),
        X' ⊆ X → X.card ≤ X'.card → x ∈ X →
        (∀ i, Y' i ⊆ C.colorNeighborsOn i x (Y i)) →
        (∀ i, ((Y' i).card : ℝ) = C.minColorDensity i X (Y i) * ((Y i).card : ℝ)) →
        C.minColorDensity 0 X' (Y' 0) = 0 ∧
        C.minColorDensity 0 X' (Y' 0) < C.minColorDensity 0 X (Y 0) - α 0 ∧
        C.minColorDensity 1 X' (Y' 1) = 0 ∧
        C.minColorDensity 1 X' (Y' 1) < C.minColorDensity 1 X (Y 1) - α 1 := by
  let C : TopEdgeLabeling (Fin 4) (Fin 2) :=
    EdgeLabeling.mk
      (fun x y _ ↦
        if (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) then 1 else 0)
      (fun x y _ ↦ by
        simp only [or_comm, and_comm]
        grind)
  let X : Finset (Fin 4) := {0, 1}
  let Y : Fin 2 → Finset (Fin 4) := fun _ ↦ {2, 3}
  let α : Fin 2 → ℝ := fun _ ↦ 1 / 4
  have hXne : X.Nonempty := ⟨0, by simp [X]⟩
  have hYne : ∀ i, (Y i).Nonempty := fun _ ↦ ⟨2, by simp [Y]⟩
  have hdisj : ∀ i, Disjoint X (Y i) := fun _ ↦ by decide
  have hC02 : ∀ h : (0 : Fin 4) ≠ 2, C.get 0 2 h = 0 := by decide
  have hC03 : ∀ h : (0 : Fin 4) ≠ 3, C.get 0 3 h = 1 := by decide
  have hC12 : ∀ h : (1 : Fin 4) ≠ 2, C.get 1 2 h = 1 := by decide
  have hC13 : ∀ h : (1 : Fin 4) ≠ 3, C.get 1 3 h = 0 := by decide
  have hcn00 : C.colorNeighborsOn 0 0 (Y 0) = {2} := by
    ext y
    simp only [TopEdgeLabeling.mem_colorNeighborsOn, Finset.mem_insert, Finset.mem_singleton, Y]
    constructor
    · rintro ⟨rfl | rfl, hne, hget⟩
      · rfl
      · exact absurd ((hC03 hne).symm.trans hget) (by decide)
    · rintro rfl
      exact ⟨Or.inl rfl, by decide, hC02 _⟩
  have hcn01 : C.colorNeighborsOn 0 1 (Y 0) = {3} := by
    ext y
    simp only [TopEdgeLabeling.mem_colorNeighborsOn, Finset.mem_insert, Finset.mem_singleton, Y]
    constructor
    · rintro ⟨rfl | rfl, hne, hget⟩
      · exact absurd ((hC12 hne).symm.trans hget) (by decide)
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, by decide, hC13 _⟩
  have hcn10 : C.colorNeighborsOn 1 0 (Y 1) = {3} := by
    ext y
    simp only [TopEdgeLabeling.mem_colorNeighborsOn, Finset.mem_insert, Finset.mem_singleton, Y]
    constructor
    · rintro ⟨rfl | rfl, hne, hget⟩
      · exact absurd ((hC02 hne).symm.trans hget) (by decide)
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, by decide, hC03 _⟩
  have hcn11 : C.colorNeighborsOn 1 1 (Y 1) = {2} := by
    ext y
    simp only [TopEdgeLabeling.mem_colorNeighborsOn, Finset.mem_insert, Finset.mem_singleton, Y]
    constructor
    · rintro ⟨rfl | rfl, hne, hget⟩
      · rfl
      · exact absurd ((hC13 hne).symm.trans hget) (by decide)
    · rintro rfl
      exact ⟨Or.inl rfl, by decide, hC12 _⟩
  have hdens : ∀ i, C.minColorDensity i X (Y i) = 1 / 2 := by
    intro i
    have hYcard : ((Y i).card : ℝ) = 2 := by simp [Y]
    have hinf : X.inf' hXne (fun x ↦ (C.colorNeighborsOn i x (Y i)).card) = 1 := by
      obtain ⟨x, hx, hmin⟩ :=
        Finset.exists_mem_eq_inf' hXne (fun z ↦ (C.colorNeighborsOn i z (Y i)).card)
      rw [hmin]
      have hx' : x = 0 ∨ x = 1 := by simpa [X] using hx
      fin_cases i
      · rcases hx' with rfl | rfl
        · change (C.colorNeighborsOn 0 0 (Y 0)).card = 1
          rw [hcn00, Finset.card_singleton]
        · change (C.colorNeighborsOn 0 1 (Y 0)).card = 1
          rw [hcn01, Finset.card_singleton]
      · rcases hx' with rfl | rfl
        · change (C.colorNeighborsOn 1 0 (Y 1)).card = 1
          rw [hcn10, Finset.card_singleton]
        · change (C.colorNeighborsOn 1 1 (Y 1)).card = 1
          rw [hcn11, Finset.card_singleton]
    rw [TopEdgeLabeling.minColorDensity_def, dite_eq_left ⟨hXne, hYne i⟩, hinf, hYcard]
    norm_num
  refine ⟨C, X, Y, α, hXne, hYne, hdisj, fun _ ↦ by norm_num [α], hdens, ?_⟩
  intro X' x Y' hX'sub hX'card hxX hY'sub hY'card
  have hX'eq : X' = X := Finset.eq_of_subset_of_card_le hX'sub hX'card
  subst hX'eq
  have hY'1 : ∀ i, (Y' i).card = 1 := fun i ↦ by
    have hc := hY'card i
    rw [hdens i] at hc
    have hY2 : ((Y i).card : ℝ) = 2 := by simp [Y]
    rw [hY2] at hc
    norm_num at hc
    exact Nat.cast_eq_one.mp hc
  have hzero : ∀ (i : Fin 2) (z : Fin 4), z ∈ X →
      (C.colorNeighborsOn i z (Y' i)).card = 0 → C.minColorDensity i X (Y' i) = 0 := by
    intro i z hz hcz
    have hY'ne : (Y' i).Nonempty := Finset.card_pos.mp (by rw [hY'1 i]; decide)
    refine le_antisymm ?_ (C.minColorDensity_nonneg i X (Y' i))
    calc C.minColorDensity i X (Y' i)
        ≤ ((C.colorNeighborsOn i z (Y' i)).card : ℝ) / ((Y' i).card : ℝ) :=
          C.minColorDensity_le_card_div i hz hY'ne
      _ = 0 := by rw [hcz, Nat.cast_zero, zero_div]
  have hx' : x = 0 ∨ x = 1 := by simpa [X] using hxX
  rcases hx' with rfl | rfl
  · have hY0eq : Y' 0 = {2} :=
      Finset.eq_of_subset_of_card_le (hcn00 ▸ hY'sub 0) (by rw [hY'1 0, Finset.card_singleton])
    have hY1eq : Y' 1 = {3} :=
      Finset.eq_of_subset_of_card_le (hcn10 ▸ hY'sub 1) (by rw [hY'1 1, Finset.card_singleton])
    have hc0 : (C.colorNeighborsOn 0 1 (Y' 0)).card = 0 := by
      rw [hY0eq]; decide
    have hc1 : (C.colorNeighborsOn 1 1 (Y' 1)).card = 0 := by
      rw [hY1eq]; decide
    have hd0' := hzero 0 1 (by simp [X]) hc0
    have hd1' := hzero 1 1 (by simp [X]) hc1
    refine ⟨hd0', ?_, hd1', ?_⟩ <;> [rw [hd0', hdens 0]; rw [hd1', hdens 1]] <;> norm_num [α]
  · have hY0eq : Y' 0 = {3} :=
      Finset.eq_of_subset_of_card_le (hcn01 ▸ hY'sub 0) (by rw [hY'1 0, Finset.card_singleton])
    have hY1eq : Y' 1 = {2} :=
      Finset.eq_of_subset_of_card_le (hcn11 ▸ hY'sub 1) (by rw [hY'1 1, Finset.card_singleton])
    have hc0 : (C.colorNeighborsOn 0 0 (Y' 0)).card = 0 := by
      rw [hY0eq]; decide
    have hc1 : (C.colorNeighborsOn 1 0 (Y' 1)).card = 0 := by
      rw [hY1eq]; decide
    have hd0' := hzero 0 0 (by simp [X]) hc0
    have hd1' := hzero 1 0 (by simp [X]) hc1
    refine ⟨hd0', ?_, hd1', ?_⟩ <;> [rw [hd0', hdens 0]; rw [hd1', hdens 1]] <;> norm_num [α]

/-- **Concrete nontrivial book witness.** On `Fin 4` with `Fin 2` colors, under the monochromatic
color-`0` edge labeling `C`, the disjoint sets `T = {0, 1}` and `P = {2, 3}` of cardinality `2`
each form a color-`0` book `C.IsColorBook 0 T P`. -/
theorem TopEdgeLabeling.exists_nontrivial_isColorBook :
    ∃ (C : TopEdgeLabeling (Fin 4) (Fin 2)) (T P : Finset (Fin 4)),
      T.card = 2 ∧ P.card = 2 ∧ C.IsColorBook 0 T P := by
  let C : TopEdgeLabeling (Fin 4) (Fin 2) := fun _ ↦ 0
  refine ⟨C, {0, 1}, {2, 3}, by decide, by decide, ?_⟩
  refine ⟨by decide, ?_, ?_⟩
  · intro a _ b _ hab
    exact (TopEdgeLabeling.labelGraph_adj a b).mpr ⟨hab, rfl⟩
  · intro x hx y hy
    have hne : x ≠ y := by
      intro hxy; subst hxy
      exact Finset.disjoint_left.mp (by decide : Disjoint ({0, 1} : Finset (Fin 4)) {2, 3})
        hx hy
    exact ⟨hne, rfl⟩

end BaseCasesAndSharpness

/-! ### 5. Yang–Mao Colour-Dependent Density-Increment Hypothesis and Finite-Type Transfer -/

section YangMaoHypothesis

/-- The **Yang–Mao colour-dependent density-increment hypothesis** (G. Yang and Y. Mao,
*New upper bound for multicolor Ramsey numbers*, arXiv:2608.01962 (2026), Theorem 3.4 and
Lemma 4.1): there exists an absolute constant `C₀ > 0` such that for all `r ≥ 2`, `d ≥ 3`,
`n : ℕ`, every edge coloring `C : TopEdgeLabeling (Fin n) (Fin r)`, nonempty subsets
`X, Y 0, ..., Y (r - 1) ⊆ Fin n` with positive minimum densities `0 < C.minColorDensity i X (Y i)`,
and positive loss parameters `0 < α i`, there exist `x ∈ X`, `ℓ : Fin r`, `lam ≥ -1`, a nonempty
`X' ⊆ X`, and nonempty `Y' i ⊆ C.colorNeighborsOn i x (Y i)` retaining at least
`yangMaoBeta r * exp (-(C₀ * r * d^2 * log (2 * r * d) * (lam + 1)^(1/d))) * X.card` vertices,
gaining `lam * α ℓ` in color `ℓ`, keeping `(Y' i).card = C.minColorDensity i X (Y i) * (Y i).card`,
and losing at most `α i` in every color `i`. -/
def TopEdgeLabeling.YangMaoDensityIncrementHypothesis : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ ⦃r d n : ℕ⦄, 2 ≤ r → 3 ≤ d →
      ∀ (C : TopEdgeLabeling (Fin n) (Fin r))
        (X : Finset (Fin n)) (Y : Fin r → Finset (Fin n)) (α : Fin r → ℝ),
        X.Nonempty → (∀ i, (Y i).Nonempty) →
        (∀ i, 0 < C.minColorDensity i X (Y i)) →
        (∀ i, 0 < α i) →
        ∃ (x : Fin n) (ℓ : Fin r) (lam : ℝ)
          (X' : Finset (Fin n)) (Y' : Fin r → Finset (Fin n)),
          x ∈ X ∧ -1 ≤ lam ∧ X' ⊆ X ∧ X'.Nonempty ∧
          (∀ i, Y' i ⊆ C.colorNeighborsOn i x (Y i)) ∧
          (∀ i, (Y' i).Nonempty) ∧
          yangMaoBeta r * Real.exp (-(C₀ * (r : ℝ) * (d : ℝ) ^ 2 *
            Real.log (2 * (r : ℝ) * (d : ℝ)) * (lam + 1) ^ ((1 : ℝ) / (d : ℝ)))) *
            (X.card : ℝ) ≤ (X'.card : ℝ) ∧
          C.minColorDensity ℓ X (Y ℓ) + lam * α ℓ ≤ C.minColorDensity ℓ X' (Y' ℓ) ∧
          (∀ i, ((Y' i).card : ℝ) = C.minColorDensity i X (Y i) * ((Y i).card : ℝ)) ∧
          (∀ i, C.minColorDensity i X (Y i) - α i ≤ C.minColorDensity i X' (Y' i))

/-- Definitional unfolding of
`SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis`. -/
theorem TopEdgeLabeling.yangMaoDensityIncrementHypothesis_def :
    TopEdgeLabeling.YangMaoDensityIncrementHypothesis =
      (∃ C₀ : ℝ, 0 < C₀ ∧
        ∀ ⦃r d n : ℕ⦄, 2 ≤ r → 3 ≤ d →
          ∀ (C : TopEdgeLabeling (Fin n) (Fin r))
            (X : Finset (Fin n)) (Y : Fin r → Finset (Fin n)) (α : Fin r → ℝ),
            X.Nonempty → (∀ i, (Y i).Nonempty) →
            (∀ i, 0 < C.minColorDensity i X (Y i)) →
            (∀ i, 0 < α i) →
            ∃ (x : Fin n) (ℓ : Fin r) (lam : ℝ)
              (X' : Finset (Fin n)) (Y' : Fin r → Finset (Fin n)),
              x ∈ X ∧ -1 ≤ lam ∧ X' ⊆ X ∧ X'.Nonempty ∧
              (∀ i, Y' i ⊆ C.colorNeighborsOn i x (Y i)) ∧
              (∀ i, (Y' i).Nonempty) ∧
              yangMaoBeta r * Real.exp (-(C₀ * (r : ℝ) * (d : ℝ) ^ 2 *
                Real.log (2 * (r : ℝ) * (d : ℝ)) * (lam + 1) ^ ((1 : ℝ) / (d : ℝ)))) *
                (X.card : ℝ) ≤ (X'.card : ℝ) ∧
              C.minColorDensity ℓ X (Y ℓ) + lam * α ℓ ≤ C.minColorDensity ℓ X' (Y' ℓ) ∧
              (∀ i, ((Y' i).card : ℝ) = C.minColorDensity i X (Y i) * ((Y i).card : ℝ)) ∧
              (∀ i, C.minColorDensity i X (Y i) - α i ≤ C.minColorDensity i X' (Y' i))) := rfl

/-- Propositional unfolding of
`SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis`. -/
theorem TopEdgeLabeling.yangMaoDensityIncrementHypothesis_iff :
    TopEdgeLabeling.YangMaoDensityIncrementHypothesis ↔
      (∃ C₀ : ℝ, 0 < C₀ ∧
        ∀ ⦃r d n : ℕ⦄, 2 ≤ r → 3 ≤ d →
          ∀ (C : TopEdgeLabeling (Fin n) (Fin r))
            (X : Finset (Fin n)) (Y : Fin r → Finset (Fin n)) (α : Fin r → ℝ),
            X.Nonempty → (∀ i, (Y i).Nonempty) →
            (∀ i, 0 < C.minColorDensity i X (Y i)) →
            (∀ i, 0 < α i) →
            ∃ (x : Fin n) (ℓ : Fin r) (lam : ℝ)
              (X' : Finset (Fin n)) (Y' : Fin r → Finset (Fin n)),
              x ∈ X ∧ -1 ≤ lam ∧ X' ⊆ X ∧ X'.Nonempty ∧
              (∀ i, Y' i ⊆ C.colorNeighborsOn i x (Y i)) ∧
              (∀ i, (Y' i).Nonempty) ∧
              yangMaoBeta r * Real.exp (-(C₀ * (r : ℝ) * (d : ℝ) ^ 2 *
                Real.log (2 * (r : ℝ) * (d : ℝ)) * (lam + 1) ^ ((1 : ℝ) / (d : ℝ)))) *
                (X.card : ℝ) ≤ (X'.card : ℝ) ∧
              C.minColorDensity ℓ X (Y ℓ) + lam * α ℓ ≤ C.minColorDensity ℓ X' (Y' ℓ) ∧
              (∀ i, ((Y' i).card : ℝ) = C.minColorDensity i X (Y i) * ((Y i).card : ℝ)) ∧
              (∀ i, C.minColorDensity i X (Y i) - α i ≤ C.minColorDensity i X' (Y' i))) := Iff.rfl

/-- Conclusion predicate for the Yang–Mao colour-dependent density-increment condition on vertex
type `V` with colour palette `Fin r`, exponent parameter `C₀`, and filter order `d`. -/
private def YangMaoIncrementOn (V : Type*) [DecidableEq V]
    (C₀ : ℝ) (r d : ℕ) (C : TopEdgeLabeling V (Fin r))
    (X : Finset V) (Y : Fin r → Finset V) (α : Fin r → ℝ) : Prop :=
  ∃ (x : V) (ℓ : Fin r) (lam : ℝ) (X' : Finset V) (Y' : Fin r → Finset V),
    x ∈ X ∧ -1 ≤ lam ∧ X' ⊆ X ∧ X'.Nonempty ∧
    (∀ i, Y' i ⊆ C.colorNeighborsOn i x (Y i)) ∧
    (∀ i, (Y' i).Nonempty) ∧
    yangMaoBeta r * Real.exp (-(C₀ * (r : ℝ) * (d : ℝ) ^ 2 *
      Real.log (2 * (r : ℝ) * (d : ℝ)) * (lam + 1) ^ ((1 : ℝ) / (d : ℝ)))) *
      (X.card : ℝ) ≤ (X'.card : ℝ) ∧
    C.minColorDensity ℓ X (Y ℓ) + lam * α ℓ ≤ C.minColorDensity ℓ X' (Y' ℓ) ∧
    (∀ i, ((Y' i).card : ℝ) = C.minColorDensity i X (Y i) * ((Y i).card : ℝ)) ∧
    (∀ i, C.minColorDensity i X (Y i) - α i ≤ C.minColorDensity i X' (Y' i))

/-- Transports `YangMaoIncrementOn` backward along a vertex equivalence `e : V ≃ V'`. -/
private lemma yangMaoIncrementOn_of_equiv {V V' : Type*}
    [DecidableEq V] [DecidableEq V']
    (e : V ≃ V') {C₀ : ℝ} {r d : ℕ}
    {C : TopEdgeLabeling V (Fin r)} {X : Finset V} {Y : Fin r → Finset V} {α : Fin r → ℝ}
    (h : YangMaoIncrementOn V' C₀ r d
      ((C.pullback e.symm.toEmbedding).compRight (Equiv.refl (Fin r)))
      (X.map e.toEmbedding) (fun i ↦ (Y i).map e.toEmbedding) α) :
    YangMaoIncrementOn V C₀ r d C X Y α := by
  let C' : TopEdgeLabeling V' (Fin r) :=
    (C.pullback e.symm.toEmbedding).compRight (Equiv.refl (Fin r))
  obtain ⟨x', ℓ, lam, X'', Y'', hx', hlam, hX''sub, hX''ne, hY''sub, hY''ne,
    hret, hgain, hcardY'', hloss⟩ := h
  let X' : Finset V := X''.map e.symm.toEmbedding
  let Y' : Fin r → Finset V := fun i ↦ (Y'' i).map e.symm.toEmbedding
  have hXmap : X'.map e.toEmbedding = X'' := by
    ext z
    simp [X']
  have hYmap : ∀ i, (Y' i).map e.toEmbedding = Y'' i := by
    intro i
    ext z
    simp [Y']
  have hdens_orig : ∀ i,
      C'.minColorDensity i (X.map e.toEmbedding) ((Y i).map e.toEmbedding) =
        C.minColorDensity i X (Y i) := fun i ↦
    C.minColorDensity_map_equiv e (Equiv.refl (Fin r)) i X (Y i)
  have hdens_new : ∀ i,
      C'.minColorDensity i X'' (Y'' i) = C.minColorDensity i X' (Y' i) := by
    intro i
    rw [← hXmap, ← hYmap i]
    exact C.minColorDensity_map_equiv e (Equiv.refl (Fin r)) i X' (Y' i)
  refine ⟨e.symm x', ℓ, lam, X', Y', ?_, hlam, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hxX, rfl⟩ := Finset.mem_map.mp hx'
    simpa using hxX
  · intro z hz
    obtain ⟨z', hz', rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨w, hwX, hw⟩ := Finset.mem_map.mp (hX''sub hz')
    simpa [← hw] using hwX
  · exact Finset.map_nonempty.mpr hX''ne
  · intro i y hy
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
    have hy'cn : y' ∈ C'.colorNeighborsOn i (e (e.symm x')) ((Y i).map e.toEmbedding) := by
      rw [e.apply_symm_apply]
      exact hY''sub i hy'
    have hcn := C.colorNeighborsOn_map_equiv e (Equiv.refl (Fin r)) i (e.symm x') (Y i)
    rw [Equiv.refl_apply] at hcn
    change y' ∈ C'.colorNeighborsOn i (e (e.symm x')) ((Y i).map e.toEmbedding) at hy'cn
    rw [hcn] at hy'cn
    obtain ⟨w, hw, hw'⟩ := Finset.mem_map.mp hy'cn
    simpa [← hw'] using hw
  · exact fun i ↦ Finset.map_nonempty.mpr (hY''ne i)
  · simpa only [X', Finset.card_map] using hret
  · rw [← hdens_orig ℓ, ← hdens_new ℓ]
    exact hgain
  · intro i
    rw [Finset.card_map, ← hdens_orig i, ← Finset.card_map (f := e.toEmbedding) (s := Y i)]
    exact hcardY'' i
  · intro i
    rw [← hdens_orig i, ← hdens_new i]
    exact hloss i

/-- **Arbitrary-finite-type transfer of the Yang–Mao density-increment hypothesis**: transfers
`SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis` from `Fin (Fintype.card V)` to any
finite vertex type `V : Type u` via `Fintype.equivFin V`. -/
theorem TopEdgeLabeling.YangMaoDensityIncrementHypothesis.exists_fintype.{u}
    (hYM : TopEdgeLabeling.YangMaoDensityIncrementHypothesis) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {r d : ℕ}, 2 ≤ r → 3 ≤ d →
        ∀ (C : TopEdgeLabeling V (Fin r))
          (X : Finset V) (Y : Fin r → Finset V) (α : Fin r → ℝ),
          X.Nonempty → (∀ i, (Y i).Nonempty) →
          (∀ i, 0 < C.minColorDensity i X (Y i)) →
          (∀ i, 0 < α i) →
          ∃ (x : V) (ℓ : Fin r) (lam : ℝ)
            (X' : Finset V) (Y' : Fin r → Finset V),
            x ∈ X ∧ -1 ≤ lam ∧ X' ⊆ X ∧ X'.Nonempty ∧
            (∀ i, Y' i ⊆ C.colorNeighborsOn i x (Y i)) ∧
            (∀ i, (Y' i).Nonempty) ∧
            yangMaoBeta r * Real.exp (-(C₀ * (r : ℝ) * (d : ℝ) ^ 2 *
              Real.log (2 * (r : ℝ) * (d : ℝ)) * (lam + 1) ^ ((1 : ℝ) / (d : ℝ)))) *
              (X.card : ℝ) ≤ (X'.card : ℝ) ∧
            C.minColorDensity ℓ X (Y ℓ) + lam * α ℓ ≤ C.minColorDensity ℓ X' (Y' ℓ) ∧
            (∀ i, ((Y' i).card : ℝ) = C.minColorDensity i X (Y i) * ((Y i).card : ℝ)) ∧
            (∀ i, C.minColorDensity i X (Y i) - α i ≤ C.minColorDensity i X' (Y' i)) := by
  obtain ⟨C₀, hC₀, hspec⟩ := hYM
  refine ⟨C₀, hC₀, fun {V} _ _ {r d} hr hd C X Y α hX hY hp hα ↦ ?_⟩
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let C' : TopEdgeLabeling (Fin (Fintype.card V)) (Fin r) :=
    (C.pullback e.symm.toEmbedding).compRight (Equiv.refl (Fin r))
  have hp' : ∀ i, 0 < C'.minColorDensity i (X.map e.toEmbedding) ((Y i).map e.toEmbedding) := by
    intro i
    have h := C.minColorDensity_map_equiv e (Equiv.refl (Fin r)) i X (Y i)
    rw [Equiv.refl_apply] at h
    exact h.symm ▸ hp i
  exact yangMaoIncrementOn_of_equiv e
    (hspec hr hd C' (X.map e.toEmbedding) (fun i ↦ (Y i).map e.toEmbedding) α
      (Finset.map_nonempty.mpr hX) (fun i ↦ Finset.map_nonempty.mpr (hY i)) hp' hα)

end YangMaoHypothesis

end SimpleGraph
