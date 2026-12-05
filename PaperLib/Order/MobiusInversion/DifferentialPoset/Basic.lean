module

public import PaperLib.Order.MobiusInversion.DifferentialPoset.FinLowerSet
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Order.RelSeries

import PaperLib.RepresentationTheory.Symmetric.Branching
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Finite.Lattice

/-!
# Stanley's Differential Posets, Distributive Lattices, Products, and Young's Lattice

This module develops **Stanley's $r$-differential posets** (`PaperLib.Order.IsDifferentialPoset`),
proving automatic grading and modular diamond balance on finitary distributive lattices, closure
under binary and finite Cartesian products, the row-shifting bijection on Young diagrams
establishing that Young's lattice and its powers are differential posets, and the finiteness
obstruction for $r \ge 1$:

1. **Axioms, rank uniqueness, Weyl commutation, and invariance
   (`PaperLib.Order.IsDifferentialPoset`)**: Stanley's five axioms, cover-set finiteness,
   saturated chains, uniqueness and strict monotonicity of rank, finite rank levels, Weyl
   commutation $D \circ U - U \circ D = r \cdot \mathrm{id}$ on $L \to_0 R$, and `OrderIso`
   invariance (`PaperLib.OrderIso.isDifferentialPoset_iff`).
2. **Finitary distributive lattices**: unconditional grading by
   `(PaperLib.OrderIso.finLowerSetSupIrred ·).card` and diamond balance
   (`PaperLib.Order.diamond_balance_of_distribLattice`), reducing differentiality to finite upper
   covers and degree excess (`PaperLib.Order.isDifferentialPoset_iff_of_distribLattice`,
   `PaperLib.FinLowerSet.isDifferentialPoset_iff`).
3. **Products**: binary (`PaperLib.Order.IsDifferentialPoset.prod`) and finite `Pi`
   (`PaperLib.Order.IsDifferentialPoset.pi`) product closure.
4. **Young's lattice and sharpness**: `PaperLib.YoungDiagram.rowShiftCornersEquiv` and
   differentiality of `YoungDiagram`, its powers, and `PaperLib.FinLowerSet (ℕ × ℕ)`, and
   `PaperLib.Order.not_isDifferentialPoset_of_finite_of_pos`.

## Main declarations

- `PaperLib.Order.IsDifferentialPoset`, `PaperLib.Order.isDifferentialPoset_def`,
  `PaperLib.Order.IsDifferentialPoset.mk`, `PaperLib.Order.IsDifferentialPoset.finite_Iic`,
  `PaperLib.Order.IsDifferentialPoset.exists_rank`,
  `PaperLib.Order.IsDifferentialPoset.finite_upperCovers`,
  `PaperLib.Order.IsDifferentialPoset.diamond_balance`,
  `PaperLib.Order.IsDifferentialPoset.card_upperCovers`,
  `PaperLib.Order.IsDifferentialPoset.finite_lowerCovers`,
  `PaperLib.Order.IsDifferentialPoset.finite_commonUpperCovers`,
  `PaperLib.Order.IsDifferentialPoset.finite_commonLowerCovers`,
  `PaperLib.Order.IsDifferentialPoset.card_atoms`
- `PaperLib.Order.wellFoundedLT_of_forall_finite_Iic`,
  `PaperLib.Order.exists_relSeries_covBy_of_lt`,
  `PaperLib.Order.rank_unique_of_forall_finite_Iic`,
  `PaperLib.Order.finite_rankLevel_of_forall_finite_Iic`,
  `PaperLib.Order.IsDifferentialPoset.rank`, `PaperLib.Order.IsDifferentialPoset.eq_rank`,
  `PaperLib.Order.IsDifferentialPoset.finite_rankLevel`, `PaperLib.Order.upOperator`,
  `PaperLib.Order.downOperator`, `PaperLib.Order.downOperator_comp_upOperator_sub_eq_smul_id_iff`,
  `PaperLib.OrderIso.isDifferentialPoset_iff`, `PaperLib.OrderIso.differentialPoset_rank_apply`
- `PaperLib.Order.covBy_sup_and_covBy_sup_iff_inf_covBy_and_inf_covBy`,
  `PaperLib.Order.diamond_balance_of_distribLattice`,
  `PaperLib.Order.isDifferentialPoset_iff_of_distribLattice`,
  `PaperLib.FinLowerSet.isDifferentialPoset_iff`, `PaperLib.Order.isDifferentialPoset_zero_unique`,
  `PaperLib.Order.IsDifferentialPoset.prod`, `PaperLib.Order.IsDifferentialPoset.pi`
- `PaperLib.YoungDiagram.isCorner_iff_rowLen_drop`, `PaperLib.YoungDiagram.rowShiftCornersEquiv`,
  `PaperLib.YoungDiagram.isDifferentialPoset_one`,
  `PaperLib.YoungDiagram.isDifferentialPoset_prod`,
  `PaperLib.YoungDiagram.isDifferentialPoset_pi`,
  `PaperLib.FinLowerSet.isDifferentialPoset_natProd`,
  `PaperLib.FinLowerSet.isDifferentialPoset_sigma_natProd`,
  `PaperLib.Order.not_isDifferentialPoset_of_finite_of_pos`,
  `PaperLib.Order.isDifferentialPoset_zero_iff_natCard_eq_one`,
  `PaperLib.Order.not_isDifferentialPoset_bool`
-/

public section

namespace PaperLib

/-! ### 1. Definition, Rank Uniqueness, Weyl Operators, and Order-Isomorphism Invariance -/

namespace Order
section Definition

/-- A partially ordered set `L` with least element `⊥` is an **`r`-differential poset** (Stanley,
1988) if every principal downset `Set.Iic x` is finite, `L` admits an `ℕ`-grading `rk : L → ℕ`
with `rk ⊥ = 0` and `x ⋖ y → rk y = rk x + 1`, every upper cover set `{y : L | x ⋖ y}` is finite,
distinct elements `x ≠ y` satisfy modular/diamond cover balance, and every `x : L` has `r` more
upper covers than lower covers. -/
def IsDifferentialPoset (r : ℕ) (L : Type*) [PartialOrder L] [OrderBot L] : Prop :=
  (∀ x : L, (Set.Iic x).Finite) ∧
  (∃ rk : L → ℕ, rk ⊥ = 0 ∧ ∀ ⦃x y : L⦄, x ⋖ y → rk y = rk x + 1) ∧
  (∀ x : L, {y : L | x ⋖ y}.Finite) ∧
  (∀ ⦃x y : L⦄, x ≠ y →
    Nat.card {z : L | x ⋖ z ∧ y ⋖ z} = Nat.card {w : L | w ⋖ x ∧ w ⋖ y}) ∧
  (∀ x : L, Nat.card {y : L | x ⋖ y} = Nat.card {w : L | w ⋖ x} + r)

/-- Definitional unfolding of `Order.IsDifferentialPoset`. -/
theorem isDifferentialPoset_def (r : ℕ) (L : Type*) [PartialOrder L] [OrderBot L] :
    IsDifferentialPoset r L ↔
      (∀ x : L, (Set.Iic x).Finite) ∧
      (∃ rk : L → ℕ, rk ⊥ = 0 ∧ ∀ ⦃x y : L⦄, x ⋖ y → rk y = rk x + 1) ∧
      (∀ x : L, {y : L | x ⋖ y}.Finite) ∧
      (∀ ⦃x y : L⦄, x ≠ y →
        Nat.card {z : L | x ⋖ z ∧ y ⋖ z} = Nat.card {w : L | w ⋖ x ∧ w ⋖ y}) ∧
      (∀ x : L, Nat.card {y : L | x ⋖ y} = Nat.card {w : L | w ⋖ x} + r) := Iff.rfl
attribute [grind =] isDifferentialPoset_def

/-- In any poset with finite principal downsets, `{w : L | w ⋖ x}` is finite. -/
theorem finite_lowerCovers_of_forall_finite_Iic {L : Type*} [PartialOrder L]
    (hIic : ∀ x : L, (Set.Iic x).Finite) (x : L) : {w : L | w ⋖ x}.Finite :=
  (hIic x).subset fun _ hw ↦ CovBy.le hw

namespace IsDifferentialPoset
variable {r : ℕ} {L : Type*} [PartialOrder L] [OrderBot L]

/-- Constructor assembling `Order.IsDifferentialPoset r L` from Stanley's five axioms. -/
theorem mk (hIic : ∀ x : L, (Set.Iic x).Finite)
    (hrk : ∃ rk : L → ℕ, rk ⊥ = 0 ∧ ∀ ⦃x y : L⦄, x ⋖ y → rk y = rk x + 1)
    (hupper : ∀ x : L, {y : L | x ⋖ y}.Finite)
    (hdiamond : ∀ ⦃x y : L⦄, x ≠ y →
      Nat.card {z : L | x ⋖ z ∧ y ⋖ z} = Nat.card {w : L | w ⋖ x ∧ w ⋖ y})
    (hdeg : ∀ x : L, Nat.card {y : L | x ⋖ y} = Nat.card {w : L | w ⋖ x} + r) :
    IsDifferentialPoset r L := ⟨hIic, hrk, hupper, hdiamond, hdeg⟩

/-- Every principal downset `Set.Iic x` in an `r`-differential poset is finite. -/
theorem finite_Iic (h : IsDifferentialPoset r L) (x : L) : (Set.Iic x).Finite := h.1 x

/-- Every `r`-differential poset admits a grading rank function `rk : L → ℕ`. -/
theorem exists_rank (h : IsDifferentialPoset r L) :
    ∃ rk : L → ℕ, rk ⊥ = 0 ∧ ∀ ⦃x y : L⦄, x ⋖ y → rk y = rk x + 1 := h.2.1

/-- Every upper cover set `{y : L | x ⋖ y}` in an `r`-differential poset is finite. -/
theorem finite_upperCovers (h : IsDifferentialPoset r L) (x : L) : {y : L | x ⋖ y}.Finite :=
  h.2.2.1 x

/-- Stanley's diamond-balance identity for distinct elements `x ≠ y` in `L`. -/
theorem diamond_balance (h : IsDifferentialPoset r L) {x y : L} (hne : x ≠ y) :
    Nat.card {z : L | x ⋖ z ∧ y ⋖ z} = Nat.card {w : L | w ⋖ x ∧ w ⋖ y} := h.2.2.2.1 hne

/-- Constant cover-degree excess `r` at every element `x` of an `r`-differential poset. -/
theorem card_upperCovers (h : IsDifferentialPoset r L) (x : L) :
    Nat.card {y : L | x ⋖ y} = Nat.card {w : L | w ⋖ x} + r := h.2.2.2.2 x

/-- Every lower cover set `{w : L | w ⋖ x}` is finite since it lies in `Set.Iic x`. -/
theorem finite_lowerCovers (h : IsDifferentialPoset r L) (x : L) : {w : L | w ⋖ x}.Finite :=
  finite_lowerCovers_of_forall_finite_Iic h.finite_Iic x

/-- Every common upper cover set `{z : L | x ⋖ z ∧ y ⋖ z}` is finite. -/
theorem finite_commonUpperCovers (h : IsDifferentialPoset r L) (x y : L) :
    {z : L | x ⋖ z ∧ y ⋖ z}.Finite := (h.finite_upperCovers x).subset fun _ hz ↦ hz.1

/-- Every common lower cover set `{w : L | w ⋖ x ∧ w ⋖ y}` is finite. -/
theorem finite_commonLowerCovers (h : IsDifferentialPoset r L) (x y : L) :
    {w : L | w ⋖ x ∧ w ⋖ y}.Finite := (h.finite_lowerCovers x).subset fun _ hw ↦ hw.1

/-- In an `r`-differential poset, `⊥` has exactly `r` atoms (`⊥ ⋖ y`) above it. -/
theorem card_atoms (h : IsDifferentialPoset r L) : Nat.card {y : L | ⊥ ⋖ y} = r := by
  have : IsEmpty {w : L // w ⋖ (⊥ : L)} := ⟨fun ⟨_, hw⟩ ↦ not_lt_bot hw.lt⟩
  have hc := h.card_upperCovers ⊥
  rwa [show Nat.card {w : L | w ⋖ (⊥ : L)} = 0 from Nat.card_of_isEmpty, zero_add] at hc

/-- Canonical `LocallyFiniteOrderBot` structure extracted from `h : IsDifferentialPoset r L`. -/
@[instance_reducible]
noncomputable def locallyFiniteOrderBot (h : IsDifferentialPoset r L) : LocallyFiniteOrderBot L :=
  let _ := Classical.decEq L
  LocallyFiniteOrderBot.ofIic L (fun x ↦ (h.finite_Iic x).toFinset) fun x y ↦ by
    rw [Set.Finite.mem_toFinset, Set.mem_Iic]

end IsDifferentialPoset
end Definition

section RankTheory

/-- Any partial order with finite principal downsets `Set.Iic x` satisfies `WellFoundedLT`. -/
theorem wellFoundedLT_of_forall_finite_Iic {L : Type*} [PartialOrder L]
    (hIic : ∀ x : L, (Set.Iic x).Finite) : WellFoundedLT L := by
  refine StrictMono.wellFoundedLT (f := fun x : L ↦ (hIic x).toFinset.card) fun x y hxy ↦ ?_
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩)
  · rw [Set.Finite.mem_toFinset, Set.mem_Iic] at hz ⊢; exact hz.trans hxy.le
  · exact hxy.not_ge ((hIic x).mem_toFinset.mp (heq ▸ (hIic y).mem_toFinset.mpr le_rfl))

/-- In a poset with finite principal downsets, every closed interval `Set.Icc u v` is finite. -/
theorem finite_Icc_of_forall_finite_Iic {L : Type*} [PartialOrder L]
    (hIic : ∀ x : L, (Set.Iic x).Finite) (u v : L) : (Set.Icc u v).Finite :=
  (hIic v).subset Set.Icc_subset_Iic_self

/-- Whenever `u < v` and `Set.Iic v` is finite, there exists `w` with `u ≤ w` and `w ⋖ v`. -/
theorem exists_le_covBy_of_lt_of_finite_Iic {L : Type*} [PartialOrder L] {u v : L}
    (hv : (Set.Iic v).Finite) (huv : u < v) : ∃ w : L, u ≤ w ∧ w ⋖ v := by
  have hfin : {z : L | u ≤ z ∧ z < v}.Finite := hv.subset fun _ hz ↦ hz.2.le
  obtain ⟨w, hw⟩ := hfin.exists_maximal ⟨u, le_rfl, huv⟩
  exact ⟨w, hw.prop.1, hw.prop.2, fun z hwz hzv ↦
    hwz.not_ge (hw.le_of_ge ⟨hw.prop.1.trans hwz.le, hzv⟩ hwz.le)⟩

/-- In a partial order with finite principal downsets, any `u < v` is witnessed by a finite
saturated chain `u = x₀ ⋖ x₁ ⋖ ⋯ ⋖ xₖ = v` of positive length. -/
theorem exists_relSeries_covBy_of_lt {L : Type*} [PartialOrder L]
    (hIic : ∀ x : L, (Set.Iic x).Finite) {u v : L} (huv : u < v) :
    ∃ s : RelSeries {(x, y) : L × L | x ⋖ y}, s.head = u ∧ s.last = v ∧ 0 < s.length := by
  let _ := wellFoundedLT_of_forall_finite_Iic hIic
  refine @WellFounded.induction L (· < ·) wellFounded_lt
    (fun v ↦ ∀ ⦃u : L⦄, u < v →
      ∃ s : RelSeries {(x, y) : L × L | x ⋖ y}, s.head = u ∧ s.last = v ∧ 0 < s.length)
    v (fun v ih u huv ↦ ?_) u huv
  obtain ⟨w, huw, hwv⟩ := exists_le_covBy_of_lt_of_finite_Iic (hIic v) huv
  rcases eq_or_lt_of_le huw with rfl | hlt
  · exact ⟨⟨1, fun i ↦ if i.1 = 0 then u else v, fun ⟨i, hi⟩ ↦ by
      obtain rfl : i = 0 := by omega
      exact hwv⟩, rfl, rfl, Nat.one_pos⟩
  · obtain ⟨p, hphead, hplast, _⟩ := ih w hwv.lt hlt
    exact ⟨p.append (RelSeries.singleton _ v) (hplast.symm ▸ hwv),
      by simp [hphead], by simp, by simp⟩

/-- **Uniqueness of the grading rank function**: on any partial order `L` with `⊥` and finite
principal downsets, any two functions sending `⊥ ↦ 0` and incrementing by `1` along covers agree. -/
theorem rank_unique_of_forall_finite_Iic {L : Type*} [PartialOrder L] [OrderBot L]
    (hIic : ∀ x : L, (Set.Iic x).Finite) {rk₁ rk₂ : L → ℕ}
    (hb₁ : rk₁ ⊥ = 0) (hc₁ : ∀ ⦃x y : L⦄, x ⋖ y → rk₁ y = rk₁ x + 1)
    (hb₂ : rk₂ ⊥ = 0) (hc₂ : ∀ ⦃x y : L⦄, x ⋖ y → rk₂ y = rk₂ x + 1) : rk₁ = rk₂ := by
  let _ := wellFoundedLT_of_forall_finite_Iic hIic; funext x
  refine @WellFounded.induction L (· < ·) wellFounded_lt (fun x ↦ rk₁ x = rk₂ x) x fun x ih ↦ ?_
  rcases eq_bot_or_bot_lt x with rfl | hpos
  · rw [hb₁, hb₂]
  · obtain ⟨w, -, hwx⟩ := exists_le_covBy_of_lt_of_finite_Iic (hIic x) hpos
    rw [hc₁ hwx, hc₂ hwx, ih w hwx.lt]

/-- On a poset with finite principal downsets, `rk` with `x ⋖ y → rk y = rk x + 1` is strictly
monotone. -/
theorem strictMono_of_covBy_add_one {L : Type*} [PartialOrder L]
    (hIic : ∀ x : L, (Set.Iic x).Finite) {rk : L → ℕ}
    (hc : ∀ ⦃x y : L⦄, x ⋖ y → rk y = rk x + 1) : StrictMono rk := by
  let _ := wellFoundedLT_of_forall_finite_Iic hIic; intro u v huv
  refine @WellFounded.induction L (· < ·) wellFounded_lt
    (fun v ↦ ∀ ⦃u : L⦄, u < v → rk u < rk v) v (fun v ih u huv ↦ ?_) u huv
  obtain ⟨w, huw, hwv⟩ := exists_le_covBy_of_lt_of_finite_Iic (hIic v) huv
  rcases eq_or_lt_of_le huw with rfl | hlt
  · rw [hc hwv]; omega
  · have := ih w hwv.lt hlt; rw [hc hwv]; omega

/-- On a poset with finite principal downsets, `rk` incrementing by `1` along covers satisfies
`x ⋖ y ↔ x < y ∧ rk y = rk x + 1`. -/
theorem covBy_iff_lt_and_rank_eq {L : Type*} [PartialOrder L]
    (hIic : ∀ x : L, (Set.Iic x).Finite) {rk : L → ℕ}
    (hc : ∀ ⦃x y : L⦄, x ⋖ y → rk y = rk x + 1) {x y : L} :
    x ⋖ y ↔ x < y ∧ rk y = rk x + 1 := by
  have hsm := strictMono_of_covBy_add_one hIic hc
  refine ⟨fun h ↦ ⟨h.lt, hc h⟩, fun ⟨hxy, heq⟩ ↦ ⟨hxy, fun z hxz hzy ↦ ?_⟩⟩
  have := hsm hxz; have := hsm hzy; omega

/-- On any partial order `L` with `⊥`, finite principal downsets, finite upper-cover sets, and a
grading rank `rk : L → ℕ` sending `⊥ ↦ 0` and incrementing by `1` along covers, every rank level
`{x : L | rk x = n}` is finite. -/
theorem finite_rankLevel_of_forall_finite_Iic {L : Type*} [PartialOrder L] [OrderBot L]
    (hIic : ∀ x : L, (Set.Iic x).Finite) (hupper : ∀ x : L, {y : L | x ⋖ y}.Finite) {rk : L → ℕ}
    (hb : rk ⊥ = 0) (hc : ∀ ⦃x y : L⦄, x ⋖ y → rk y = rk x + 1) (n : ℕ) :
    {x : L | rk x = n}.Finite := by
  have hsm := strictMono_of_covBy_add_one hIic hc
  induction n with
  | zero =>
    refine (Set.finite_singleton (⊥ : L)).subset fun x hx ↦ Set.mem_singleton_iff.mpr ?_
    rcases eq_bot_or_bot_lt x with rfl | hpos
    · rfl
    · have := hsm hpos; change rk x = 0 at hx; omega
  | succ n ih =>
    refine (ih.biUnion fun x _ ↦ hupper x).subset fun y hy ↦ ?_
    have hypos : (⊥ : L) < y := bot_lt_iff_ne_bot.mpr fun hy0 ↦ by
      have : rk y = 0 := hy0 ▸ hb; change rk y = n + 1 at hy; omega
    obtain ⟨x, -, hxy⟩ := exists_le_covBy_of_lt_of_finite_Iic (hIic y) hypos
    have hxn : rk x = n := by have := hc hxy; change rk y = n + 1 at hy; omega
    exact Set.mem_biUnion hxn hxy

namespace IsDifferentialPoset
variable {r : ℕ} {L : Type*} [PartialOrder L] [OrderBot L]

/-- Every `r`-differential poset is downward well-founded (`WellFoundedLT L`). -/
theorem wellFoundedLT (h : IsDifferentialPoset r L) : WellFoundedLT L :=
  wellFoundedLT_of_forall_finite_Iic h.finite_Iic

/-- The unique canonical grading rank function `L → ℕ` of an `r`-differential poset. -/
noncomputable def rank (h : IsDifferentialPoset r L) : L → ℕ := h.exists_rank.choose

/-- Definitional unfolding of `Order.IsDifferentialPoset.rank`. -/
theorem rank_def (h : IsDifferentialPoset r L) : h.rank = h.exists_rank.choose := by rfl

@[simp, grind =]
theorem rank_bot (h : IsDifferentialPoset r L) : h.rank ⊥ = 0 := h.exists_rank.choose_spec.1

/-- Covering relations increase `h.rank` by `1`. -/
theorem rank_covBy (h : IsDifferentialPoset r L) {x y : L} (hxy : x ⋖ y) :
    h.rank y = h.rank x + 1 := h.exists_rank.choose_spec.2 hxy

/-- The grading rank `h.rank` of an `r`-differential poset is strictly monotone. -/
theorem rank_strictMono (h : IsDifferentialPoset r L) : StrictMono h.rank :=
  strictMono_of_covBy_add_one h.finite_Iic fun _ _ ↦ h.rank_covBy

/-- The grading rank `h.rank` of an `r`-differential poset is monotone. -/
theorem rank_mono (h : IsDifferentialPoset r L) : Monotone h.rank := h.rank_strictMono.monotone

/-- Covering characterization in an `r`-differential poset via `h.rank`. -/
theorem covBy_iff_lt_and_rank_eq (h : IsDifferentialPoset r L) {x y : L} :
    x ⋖ y ↔ x < y ∧ h.rank y = h.rank x + 1 :=
  Order.covBy_iff_lt_and_rank_eq h.finite_Iic fun _ _ ↦ h.rank_covBy

/-- Any rank function sending `⊥` to `0` and incrementing by `1` along covers equals `h.rank`. -/
theorem eq_rank (h : IsDifferentialPoset r L) {rk : L → ℕ} (hb : rk ⊥ = 0)
    (hc : ∀ ⦃x y : L⦄, x ⋖ y → rk y = rk x + 1) : rk = h.rank :=
  rank_unique_of_forall_finite_Iic h.finite_Iic hb hc h.rank_bot fun _ _ ↦ h.rank_covBy

@[simp, grind =]
theorem rank_eq_zero_iff (h : IsDifferentialPoset r L) {x : L} : h.rank x = 0 ↔ x = ⊥ := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ h.rank_bot⟩
  rcases eq_bot_or_bot_lt x with rfl | hpos
  · rfl
  · have := h.rank_strictMono hpos; rw [h.rank_bot] at this; omega

/-- Every rank level `{x : L | h.rank x = n}` in an `r`-differential poset is finite. -/
theorem finite_rankLevel (h : IsDifferentialPoset r L) (n : ℕ) :
    {x : L | h.rank x = n}.Finite :=
  finite_rankLevel_of_forall_finite_Iic h.finite_Iic h.finite_upperCovers h.rank_bot
    (fun _ _ ↦ h.rank_covBy) n

end IsDifferentialPoset
end RankTheory

section WeylOperators

/-- Stanley's linear **up operator** $U : (L \to_0 R) \to_R (L \to_0 R)$ sending
`Finsupp.single x 1` to $\sum_{x \lessdot y} \mathrm{single}(y, 1)$. -/
noncomputable def upOperator (R : Type*) [Semiring R] {L : Type*} [PartialOrder L]
    (hupper : ∀ x : L, {y : L | x ⋖ y}.Finite) : (L →₀ R) →ₗ[R] (L →₀ R) :=
  Finsupp.lsum ℕ fun x : L ↦
    (LinearMap.id (R := R) (M := R)).smulRight (∑ y ∈ (hupper x).toFinset, Finsupp.single y (1 : R))

/-- Definitional unfolding of `Order.upOperator`. -/
theorem upOperator_def (R : Type*) [Semiring R] {L : Type*} [PartialOrder L]
    (hupper : ∀ x : L, {y : L | x ⋖ y}.Finite) :
    upOperator R hupper = Finsupp.lsum ℕ fun x : L ↦ (LinearMap.id (R := R) (M := R)).smulRight
      (∑ y ∈ (hupper x).toFinset, Finsupp.single y (1 : R)) := by rfl

@[simp] theorem upOperator_single_one (R : Type*) [Semiring R] {L : Type*} [PartialOrder L]
    (hupper : ∀ x : L, {y : L | x ⋖ y}.Finite) (x : L) :
    upOperator R hupper (Finsupp.single x 1) =
      ∑ y ∈ (hupper x).toFinset, Finsupp.single y (1 : R) := by
  rw [upOperator_def, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]

/-- Stanley's linear **down operator** $D : (L \to_0 R) \to_R (L \to_0 R)$ sending
`Finsupp.single x 1` to $\sum_{w \lessdot x} \mathrm{single}(w, 1)$. -/
noncomputable def downOperator (R : Type*) [Semiring R] {L : Type*} [PartialOrder L]
    (hIic : ∀ x : L, (Set.Iic x).Finite) : (L →₀ R) →ₗ[R] (L →₀ R) :=
  Finsupp.lsum ℕ fun x : L ↦ (LinearMap.id (R := R) (M := R)).smulRight
    (∑ w ∈ (finite_lowerCovers_of_forall_finite_Iic hIic x).toFinset, Finsupp.single w (1 : R))

/-- Definitional unfolding of `Order.downOperator`. -/
theorem downOperator_def (R : Type*) [Semiring R] {L : Type*} [PartialOrder L]
    (hIic : ∀ x : L, (Set.Iic x).Finite) :
    downOperator R hIic = Finsupp.lsum ℕ fun x : L ↦ (LinearMap.id (R := R) (M := R)).smulRight
      (∑ w ∈ (finite_lowerCovers_of_forall_finite_Iic hIic x).toFinset,
        Finsupp.single w (1 : R)) := by rfl

@[simp] theorem downOperator_single_one (R : Type*) [Semiring R] {L : Type*} [PartialOrder L]
    (hIic : ∀ x : L, (Set.Iic x).Finite) (x : L) :
    downOperator R hIic (Finsupp.single x 1) =
      ∑ w ∈ (finite_lowerCovers_of_forall_finite_Iic hIic x).toFinset,
        Finsupp.single w (1 : R) := by
  rw [downOperator_def, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
    one_smul]

private lemma finsupp_sum_apply {R L ι : Type*} [Semiring R] (s : Finset ι) (f : ι → L →₀ R)
    (y : L) : (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y :=
  map_sum (Finsupp.lapply y : (L →₀ R) →ₗ[R] R) f s

private lemma stepSum_comp_apply {R L : Type*} [Semiring R]
    {P₁ P₂ : L → L → Prop} (h₁ : ∀ x, {z | P₁ x z}.Finite) (h₂ : ∀ z, {y | P₂ z y}.Finite)
    (x y : L) :
    ((Finsupp.lsum ℕ fun z : L ↦ (LinearMap.id (R := R) (M := R)).smulRight
        (∑ u ∈ (h₂ z).toFinset, Finsupp.single u (1 : R)))
      (∑ z ∈ (h₁ x).toFinset, Finsupp.single z (1 : R))) y =
      (Nat.card {z : L | P₁ x z ∧ P₂ z y} : R) := by
  classical
  rw [map_sum, finsupp_sum_apply]
  have hterm : ∀ z ∈ (h₁ x).toFinset,
      ((Finsupp.lsum ℕ fun z' : L ↦ (LinearMap.id (R := R) (M := R)).smulRight
          (∑ u ∈ (h₂ z').toFinset, Finsupp.single u (1 : R))) (Finsupp.single z 1)) y =
        if P₂ z y then (1 : R) else 0 := fun z _ ↦ by
    rw [Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul,
      finsupp_sum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole,
    Nat.subtype_card ((h₁ x).toFinset.filter fun z ↦ P₂ z y) fun z ↦ by
      simp [Set.Finite.mem_toFinset]]

private lemma weylComm_single_apply (R : Type*) [Ring R] {L : Type*} [PartialOrder L]
    (hIic : ∀ x : L, (Set.Iic x).Finite) (hupper : ∀ x : L, {y : L | x ⋖ y}.Finite) (x y : L) :
    ((downOperator R hIic ∘ₗ upOperator R hupper -
        upOperator R hupper ∘ₗ downOperator R hIic) (Finsupp.single x 1)) y =
      (Nat.card {z : L | x ⋖ z ∧ y ⋖ z} : R) - (Nat.card {w : L | w ⋖ x ∧ w ⋖ y} : R) := by
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.coe_sub,
    Pi.sub_apply, upOperator_single_one, downOperator_single_one, downOperator_def, upOperator_def,
    stepSum_comp_apply (P₁ := (· ⋖ ·)) (P₂ := fun z y' ↦ y' ⋖ z),
    stepSum_comp_apply (P₁ := fun x' w ↦ w ⋖ x') (P₂ := (· ⋖ ·))]

private lemma smul_id_single_apply (R : Type*) [Ring R] {L : Type*} (r : ℕ) (x y : L)
    [Decidable (x = y)] :
    ((r • LinearMap.id : (L →₀ R) →ₗ[R] (L →₀ R)) (Finsupp.single x 1)) y =
      if x = y then (r : R) else 0 := by
  classical
  rw [LinearMap.smul_apply, LinearMap.id_apply, Finsupp.coe_nsmul, Pi.smul_apply,
    Finsupp.single_apply, nsmul_eq_mul]; split_ifs <;> simp

private lemma weylComm_eq_smul_id_of_balance {R L : Type*} [Ring R] [PartialOrder L] {r : ℕ}
    (hIic : ∀ x : L, (Set.Iic x).Finite) (hupper : ∀ x : L, {y : L | x ⋖ y}.Finite)
    (hdiamond : ∀ ⦃x y : L⦄, x ≠ y →
      Nat.card {z : L | x ⋖ z ∧ y ⋖ z} = Nat.card {w : L | w ⋖ x ∧ w ⋖ y})
    (hdeg : ∀ x : L, Nat.card {y : L | x ⋖ y} = Nat.card {w : L | w ⋖ x} + r) :
    downOperator R hIic ∘ₗ upOperator R hupper - upOperator R hupper ∘ₗ downOperator R hIic =
      r • LinearMap.id := by
  classical
  refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext fun c ↦ Finsupp.ext fun y ↦ ?_
  have hsingle : Finsupp.single x c = c • Finsupp.single x (1 : R) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, hsingle, map_smul, Finsupp.coe_smul,
    Pi.smul_apply]; congr 1
  rw [weylComm_single_apply, smul_id_single_apply]
  by_cases hxy : x = y
  · subst hxy; simp [hdeg x]
  · simp only [hxy, ↓reduceIte, hdiamond hxy, sub_self]

/-- Over a characteristic-zero ring `R`, Stanley's Weyl commutation relation
$D \circ U - U \circ D = r \cdot \mathrm{id}$ on $L \to_0 R$ is equivalent to diamond balance
(DP4) together with constant cover-degree excess $r$ (DP5). -/
theorem downOperator_comp_upOperator_sub_eq_smul_id_iff (R : Type*) [Ring R] [CharZero R]
    {r : ℕ} {L : Type*} [PartialOrder L]
    (hIic : ∀ x : L, (Set.Iic x).Finite) (hupper : ∀ x : L, {y : L | x ⋖ y}.Finite) :
    downOperator R hIic ∘ₗ upOperator R hupper - upOperator R hupper ∘ₗ downOperator R hIic =
        r • LinearMap.id ↔
      (∀ ⦃x y : L⦄, x ≠ y →
        Nat.card {z : L | x ⋖ z ∧ y ⋖ z} = Nat.card {w : L | w ⋖ x ∧ w ⋖ y}) ∧
      (∀ x : L, Nat.card {y : L | x ⋖ y} = Nat.card {w : L | w ⋖ x} + r) := by
  classical
  refine ⟨fun hcomm ↦ ?_, fun ⟨hd, hg⟩ ↦ weylComm_eq_smul_id_of_balance hIic hupper hd hg⟩
  have eval_eq : ∀ x y : L,
      (Nat.card {z : L | x ⋖ z ∧ y ⋖ z} : R) - (Nat.card {w : L | w ⋖ x ∧ w ⋖ y} : R) =
        if x = y then (r : R) else 0 := fun x y ↦ by
    have hxy := congrArg (fun f : L →₀ R ↦ f y) (LinearMap.congr_fun hcomm (Finsupp.single x 1))
    rwa [weylComm_single_apply, smul_id_single_apply] at hxy
  refine ⟨fun x y hne ↦ ?_, fun x ↦ ?_⟩
  · have h0 := eval_eq x y; simp only [hne, ↓reduceIte, sub_eq_zero, Nat.cast_inj] at h0; exact h0
  · have hx := eval_eq x x; simp only [↓reduceIte, and_self, sub_eq_iff_eq_add] at hx
    rwa [add_comm, ← Nat.cast_add, Nat.cast_inj] at hx

/-- Over any ring `R`, every `r`-differential poset satisfies Stanley's Weyl commutation relation
$D \circ U - U \circ D = r \cdot \mathrm{id}$ on $L \to_0 R$. -/
theorem IsDifferentialPoset.downOperator_comp_upOperator_sub {r : ℕ} {L : Type*}
    [PartialOrder L] [OrderBot L] (h : IsDifferentialPoset r L) (R : Type*) [Ring R] :
    downOperator R h.finite_Iic ∘ₗ upOperator R h.finite_upperCovers -
      upOperator R h.finite_upperCovers ∘ₗ downOperator R h.finite_Iic = r • LinearMap.id :=
  weylComm_eq_smul_id_of_balance h.finite_Iic h.finite_upperCovers
    (fun _ _ ↦ h.diamond_balance) h.card_upperCovers

end WeylOperators
end Order

section OrderIsoTransfer

/-- Transfer of `Order.IsDifferentialPoset r` forward along an order isomorphism `e : L₁ ≃o L₂`. -/
theorem OrderIso.isDifferentialPoset {r : ℕ} {L₁ L₂ : Type*}
    [PartialOrder L₁] [OrderBot L₁] [PartialOrder L₂] [OrderBot L₂]
    (e : L₁ ≃o L₂) (h : Order.IsDifferentialPoset r L₁) :
    Order.IsDifferentialPoset r L₂ := by
  have hup : ∀ x : L₂, {y : L₁ // e.symm x ⋖ y} ≃ {y : L₂ // x ⋖ y} := fun x ↦
    e.toEquiv.subtypeEquiv fun _ ↦ by simp [← apply_covBy_apply_iff e]
  have hlow : ∀ x : L₂, {w : L₁ // w ⋖ e.symm x} ≃ {w : L₂ // w ⋖ x} := fun x ↦
    e.toEquiv.subtypeEquiv fun _ ↦ by simp [← apply_covBy_apply_iff e]
  have hcup : ∀ x y : L₂,
      {z : L₁ // e.symm x ⋖ z ∧ e.symm y ⋖ z} ≃ {z : L₂ // x ⋖ z ∧ y ⋖ z} := fun x y ↦
    e.toEquiv.subtypeEquiv fun _ ↦ by simp [← apply_covBy_apply_iff e]
  have hclow : ∀ x y : L₂,
      {w : L₁ // w ⋖ e.symm x ∧ w ⋖ e.symm y} ≃ {w : L₂ // w ⋖ x ∧ w ⋖ y} := fun x y ↦
    e.toEquiv.subtypeEquiv fun _ ↦ by simp [← apply_covBy_apply_iff e]
  refine Order.IsDifferentialPoset.mk
    (fun x ↦ ((h.finite_Iic (e.symm x)).image e).subset fun y hy ↦
      ⟨e.symm y, e.symm.monotone hy, e.apply_symm_apply y⟩)
    ⟨fun x ↦ h.rank (e.symm x), by simp,
      fun _ _ hxy ↦ h.rank_covBy ((apply_covBy_apply_iff e.symm).mpr hxy)⟩
    (fun x ↦ by
      have : Finite {y : L₁ // e.symm x ⋖ y} := (h.finite_upperCovers (e.symm x)).to_subtype
      exact Set.finite_coe_iff.mp (Finite.of_equiv _ (hup x)))
    (fun x y hne ↦ (Nat.card_congr (hcup x y)).symm.trans <|
      (h.diamond_balance fun heq ↦ hne (e.symm.injective heq)).trans (Nat.card_congr (hclow x y)))
    fun x ↦ ((Nat.card_congr (hup x)).symm.trans (h.card_upperCovers (e.symm x))).trans
      (congrArg (· + r) (Nat.card_congr (hlow x)))

/-- Order isomorphisms preserve and reflect being an `r`-differential poset. -/
theorem OrderIso.isDifferentialPoset_iff {r : ℕ} {L₁ L₂ : Type*}
    [PartialOrder L₁] [OrderBot L₁] [PartialOrder L₂] [OrderBot L₂]
    (e : L₁ ≃o L₂) : Order.IsDifferentialPoset r L₁ ↔ Order.IsDifferentialPoset r L₂ :=
  ⟨OrderIso.isDifferentialPoset e, OrderIso.isDifferentialPoset e.symm⟩

/-- Any order isomorphism between differential posets preserves the unique grading rank. -/
theorem OrderIso.differentialPoset_rank_apply {r₁ r₂ : ℕ} {L₁ L₂ : Type*}
    [PartialOrder L₁] [OrderBot L₁] [PartialOrder L₂] [OrderBot L₂]
    (e : L₁ ≃o L₂) (h₁ : Order.IsDifferentialPoset r₁ L₁)
    (h₂ : Order.IsDifferentialPoset r₂ L₂) (x : L₁) :
    h₂.rank (e x) = h₁.rank x :=
  congrFun (h₁.eq_rank (rk := fun y ↦ h₂.rank (e y)) (by simp) fun _ _ huv ↦
    h₂.rank_covBy ((apply_covBy_apply_iff e).mpr huv)) x

end OrderIsoTransfer

/-! ### 2. Automatic Grading and Diamond Balance on Finitary Distributive Lattices -/

namespace Order
section LatticeCovers
variable {L : Type*} [Lattice L]

/-- In any lattice `L`, common upper covers of `x ≠ y` can only equal `x ⊔ y`. -/
theorem mem_commonUpperCovers_iff_of_ne {x y z : L} (hne : x ≠ y) :
    (x ⋖ z ∧ y ⋖ z) ↔ z = x ⊔ y ∧ x ⋖ x ⊔ y ∧ y ⋖ x ⊔ y :=
  ⟨fun ⟨hx, hy⟩ ↦ let hz := (hx.wcovBy.sup_eq hy.wcovBy hne).symm; ⟨hz, hz ▸ hx, hz ▸ hy⟩,
    fun ⟨hz, hx, hy⟩ ↦ ⟨hz.symm ▸ hx, hz.symm ▸ hy⟩⟩

/-- In any lattice `L`, common lower covers of `x ≠ y` can only equal `x ⊓ y`. -/
theorem mem_commonLowerCovers_iff_of_ne {x y w : L} (hne : x ≠ y) :
    (w ⋖ x ∧ w ⋖ y) ↔ w = x ⊓ y ∧ x ⊓ y ⋖ x ∧ x ⊓ y ⋖ y :=
  ⟨fun ⟨hx, hy⟩ ↦ let hw := (hx.wcovBy.inf_eq hy.wcovBy hne).symm; ⟨hw, hw ▸ hx, hw ▸ hy⟩,
    fun ⟨hw, hx, hy⟩ ↦ ⟨hw.symm ▸ hx, hw.symm ▸ hy⟩⟩

/-- Common upper covers of distinct elements `x ≠ y` in a lattice form a subsingleton. -/
theorem subsingleton_commonUpperCovers_of_ne {x y : L} (hne : x ≠ y) :
    {z : L | x ⋖ z ∧ y ⋖ z}.Subsingleton :=
  fun _ hz₁ _ hz₂ ↦ ((mem_commonUpperCovers_iff_of_ne hne).mp hz₁).1.trans
    ((mem_commonUpperCovers_iff_of_ne hne).mp hz₂).1.symm

/-- Common lower covers of distinct elements `x ≠ y` in a lattice form a subsingleton. -/
theorem subsingleton_commonLowerCovers_of_ne {x y : L} (hne : x ≠ y) :
    {w : L | w ⋖ x ∧ w ⋖ y}.Subsingleton :=
  fun _ hw₁ _ hw₂ ↦ ((mem_commonLowerCovers_iff_of_ne hne).mp hw₁).1.trans
    ((mem_commonLowerCovers_iff_of_ne hne).mp hw₂).1.symm

end LatticeCovers

section FinitaryDistribLattice
variable {L : Type*} [DistribLattice L] [OrderBot L] [LocallyFiniteOrderBot L]

/-- On a finitary distributive lattice `L`, `⊥` has join-irreducible rank `0`. -/
theorem card_finLowerSetSupIrred_bot : (OrderIso.finLowerSetSupIrred (⊥ : L)).card = 0 := by simp

/-- Modular rank identity on a finitary distributive lattice `L`. -/
theorem card_finLowerSetSupIrred_sup_add_inf (x y : L) :
    (OrderIso.finLowerSetSupIrred (x ⊔ y)).card + (OrderIso.finLowerSetSupIrred (x ⊓ y)).card =
      (OrderIso.finLowerSetSupIrred x).card + (OrderIso.finLowerSetSupIrred y).card := by
  rw [OrderIso.map_sup, OrderIso.map_inf]; exact FinLowerSet.card_sup_add_card_inf _ _

/-- Covering characterization on a finitary distributive lattice `L` via join-irreducible rank. -/
theorem covBy_iff_le_and_card_finLowerSetSupIrred_eq {x y : L} :
    x ⋖ y ↔ x ≤ y ∧
      (OrderIso.finLowerSetSupIrred y).card = (OrderIso.finLowerSetSupIrred x).card + 1 := by
  rw [← apply_covBy_apply_iff OrderIso.finLowerSetSupIrred, FinLowerSet.covBy_iff_le_and_card_eq,
    OrderIso.le_iff_le]

/-- Every cover `x ⋖ y` increases `(OrderIso.finLowerSetSupIrred ·).card` by `1`. -/
theorem card_finLowerSetSupIrred_eq_add_one_of_covBy {x y : L} (h : x ⋖ y) :
    (OrderIso.finLowerSetSupIrred y).card = (OrderIso.finLowerSetSupIrred x).card + 1 :=
  (covBy_iff_le_and_card_finLowerSetSupIrred_eq.mp h).2

/-- **Modular diamond law on finitary distributive lattices**: `x` and `y` both cover `x ⊓ y` if
and only if `x ⊔ y` covers both `x` and `y`. -/
theorem covBy_sup_and_covBy_sup_iff_inf_covBy_and_inf_covBy {x y : L} :
    (x ⋖ x ⊔ y ∧ y ⋖ x ⊔ y) ↔ (x ⊓ y ⋖ x ∧ x ⊓ y ⋖ y) := by
  simp only [covBy_iff_le_and_card_finLowerSetSupIrred_eq, le_sup_left, le_sup_right,
    inf_le_left, inf_le_right, true_and]
  have := card_finLowerSetSupIrred_sup_add_inf x y; omega

/-- **Unconditional diamond balance on finitary distributive lattices**: for `x ≠ y` in `L`,
`{z : L | x ⋖ z ∧ y ⋖ z}` and `{w : L | w ⋖ x ∧ w ⋖ y}` have equal cardinality (`0` or `1`). -/
theorem diamond_balance_of_distribLattice {x y : L} (hne : x ≠ y) :
    Nat.card {z : L | x ⋖ z ∧ y ⋖ z} = Nat.card {w : L | w ⋖ x ∧ w ⋖ y} := by
  by_cases hcov : x ⊓ y ⋖ x ∧ x ⊓ y ⋖ y
  · have hsup := covBy_sup_and_covBy_sup_iff_inf_covBy_and_inf_covBy.mpr hcov
    have : Subsingleton {z : L // x ⋖ z ∧ y ⋖ z} :=
      (subsingleton_commonUpperCovers_of_ne hne).coe_sort
    have : Nonempty {z : L // x ⋖ z ∧ y ⋖ z} := ⟨⟨x ⊔ y, hsup⟩⟩
    have : Subsingleton {w : L // w ⋖ x ∧ w ⋖ y} :=
      (subsingleton_commonLowerCovers_of_ne hne).coe_sort
    have : Nonempty {w : L // w ⋖ x ∧ w ⋖ y} := ⟨⟨x ⊓ y, hcov⟩⟩
    rw [Nat.card_unique, Nat.card_unique]
  · have hnsup := mt covBy_sup_and_covBy_sup_iff_inf_covBy_and_inf_covBy.mp hcov
    have : IsEmpty {z : L // x ⋖ z ∧ y ⋖ z} :=
      ⟨fun ⟨_, hz⟩ ↦ hnsup ((mem_commonUpperCovers_iff_of_ne hne).mp hz).2⟩
    have : IsEmpty {w : L // w ⋖ x ∧ w ⋖ y} :=
      ⟨fun ⟨_, hw⟩ ↦ hcov ((mem_commonLowerCovers_iff_of_ne hne).mp hw).2⟩
    rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]

/-- **Differential poset criterion for finitary distributive lattices**: `L` is `r`-differential
iff every element has finitely many upper covers and `|C⁺(x)| = |C⁻(x)| + r`. -/
theorem isDifferentialPoset_iff_of_distribLattice {r : ℕ} :
    IsDifferentialPoset r L ↔
      ∀ x : L, {y : L | x ⋖ y}.Finite ∧
        Nat.card {y : L | x ⋖ y} = Nat.card {w : L | w ⋖ x} + r :=
  ⟨fun h x ↦ ⟨h.finite_upperCovers x, h.card_upperCovers x⟩, fun h ↦
    IsDifferentialPoset.mk Set.finite_Iic
      ⟨fun x ↦ (OrderIso.finLowerSetSupIrred x).card, card_finLowerSetSupIrred_bot,
        fun _ _ ↦ card_finLowerSetSupIrred_eq_add_one_of_covBy⟩
      (fun x ↦ (h x).1) (fun _ _ ↦ diamond_balance_of_distribLattice) (fun x ↦ (h x).2)⟩

/-- On any differential finitary distributive lattice `L`, `h.rank` equals
`(OrderIso.finLowerSetSupIrred ·).card`. -/
theorem IsDifferentialPoset.rank_eq_card_finLowerSetSupIrred {r : ℕ}
    (h : IsDifferentialPoset r L) (x : L) :
    h.rank x = (OrderIso.finLowerSetSupIrred x).card :=
  (congrFun (h.eq_rank card_finLowerSetSupIrred_bot
    fun _ _ ↦ card_finLowerSetSupIrred_eq_add_one_of_covBy) x).symm

end FinitaryDistribLattice
end Order

namespace FinLowerSet
section DifferentialCriterion
variable {P : Type*} [PartialOrder P]

/-- Every lattice `FinLowerSet P` unconditionally satisfies Stanley's diamond balance. -/
theorem diamond_balance {I J : FinLowerSet P} (hne : I ≠ J) :
    Nat.card {K : FinLowerSet P | I ⋖ K ∧ J ⋖ K} =
      Nat.card {H : FinLowerSet P | H ⋖ I ∧ H ⋖ J} :=
  Order.diamond_balance_of_distribLattice hne

/-- **Differential poset criterion for `FinLowerSet P`**: `FinLowerSet P` is `r`-differential iff
every `I` has finitely many insertion points and
`Nat.card {x : P | I.IsInsertionPoint x} = I.deletionPoints.card + r`. -/
theorem isDifferentialPoset_iff {r : ℕ} :
    Order.IsDifferentialPoset r (FinLowerSet P) ↔
      ∀ I : FinLowerSet P, {x : P | I.IsInsertionPoint x}.Finite ∧
        Nat.card {x : P | I.IsInsertionPoint x} = I.deletionPoints.card + r := by
  rw [Order.isDifferentialPoset_iff_of_distribLattice]; refine forall_congr' fun I ↦ ?_
  have hfin : {K : FinLowerSet P | I ⋖ K}.Finite ↔ {x : P | I.IsInsertionPoint x}.Finite := by
    rw [← Set.finite_coe_iff, ← Set.finite_coe_iff]
    exact Equiv.finite_iff I.upperCoverEquivInsertionPoints
  have hup : Nat.card {K : FinLowerSet P | I ⋖ K} = Nat.card {x : P | I.IsInsertionPoint x} :=
    Nat.card_congr I.upperCoverEquivInsertionPoints
  have hlow : Nat.card {J : FinLowerSet P | J ⋖ I} = I.deletionPoints.card :=
    (Nat.card_congr I.lowerCoverEquivDeletionPoints).trans (Nat.card_eq_finsetCard _)
  rw [hfin, hup, hlow]

/-- Whenever `FinLowerSet P` is `r`-differential, its grading rank is `FinLowerSet.card`. -/
theorem rank_eq_card {r : ℕ} (h : Order.IsDifferentialPoset r (FinLowerSet P))
    (I : FinLowerSet P) : h.rank I = I.card :=
  (congrFun (h.eq_rank card_bot fun _ _ hcov ↦ (covBy_iff_le_and_card_eq.mp hcov).2) I).symm

end DifferentialCriterion
end FinLowerSet

/-! ### 3. Singleton Base Case, Binary Products, and Finite `Pi` Products -/

namespace Order

/-- Every unique (one-element) partial order with `⊥` is a `0`-differential poset. -/
theorem isDifferentialPoset_zero_unique {L : Type*} [PartialOrder L] [OrderBot L] [Unique L] :
    IsDifferentialPoset 0 L := by
  refine IsDifferentialPoset.mk (fun _ ↦ Set.toFinite _) ⟨fun _ ↦ 0, rfl,
      fun x y hxy ↦ False.elim (hxy.ne (Subsingleton.elim x y))⟩
    (fun _ ↦ Set.toFinite _) (fun _ _ hne ↦ False.elim (hne (Subsingleton.elim _ _))) fun x ↦ ?_
  have : IsEmpty {y : L // x ⋖ y} := ⟨fun ⟨y, hy⟩ ↦ hy.ne (Subsingleton.elim x y)⟩
  have : IsEmpty {w : L // w ⋖ x} := ⟨fun ⟨w, hw⟩ ↦ hw.ne (Subsingleton.elim w x)⟩
  simp

section Prod
variable {L₁ L₂ : Type*} [PartialOrder L₁] [PartialOrder L₂]

/-- Upper covers of `(x₁, x₂)` in `L₁ × L₂` decompose as the disjoint union of upper covers of
`x₁` in `L₁` and upper covers of `x₂` in `L₂`. -/
noncomputable def prodUpperCoverEquiv (x₁ : L₁) (x₂ : L₂) :
    {y : L₁ × L₂ // (x₁, x₂) ⋖ y} ≃ {y₁ : L₁ // x₁ ⋖ y₁} ⊕ {y₂ : L₂ // x₂ ⋖ y₂} where
  toFun := fun ⟨⟨y₁, y₂⟩, hy⟩ ↦ by classical
    exact if hx : x₁ = y₁ then
      Sum.inr ⟨y₂, ((Prod.mk_covBy_mk_iff.mp hy).resolve_left fun h ↦ h.1.ne hx).1⟩
    else Sum.inl ⟨y₁, ((Prod.mk_covBy_mk_iff.mp hy).resolve_right fun h ↦ hx h.2).1⟩
  invFun
    | .inl y₁ => ⟨(y₁.1, x₂), Prod.mk_covBy_mk_iff.mpr (.inl ⟨y₁.2, rfl⟩)⟩
    | .inr y₂ => ⟨(x₁, y₂.1), Prod.mk_covBy_mk_iff.mpr (.inr ⟨y₂.2, rfl⟩)⟩
  left_inv := fun ⟨⟨_, _⟩, hy⟩ ↦ by classical
    rcases Prod.mk_covBy_mk_iff.mp hy with ⟨h1, rfl⟩ | ⟨_, rfl⟩ <;> [simp [h1.ne]; simp]
  right_inv s := by classical rcases s with ⟨_, hy₁⟩ | ⟨_, _⟩ <;> [simp [hy₁.ne]; simp]

/-- Lower covers of `(x₁, x₂)` in `L₁ × L₂` decompose as the disjoint union of lower covers of
`x₁` in `L₁` and lower covers of `x₂` in `L₂`. -/
noncomputable def prodLowerCoverEquiv (x₁ : L₁) (x₂ : L₂) :
    {w : L₁ × L₂ // w ⋖ (x₁, x₂)} ≃ {w₁ : L₁ // w₁ ⋖ x₁} ⊕ {w₂ : L₂ // w₂ ⋖ x₂} where
  toFun := fun ⟨⟨w₁, w₂⟩, hw⟩ ↦ by classical
    exact if hx : w₁ = x₁ then
      Sum.inr ⟨w₂, ((Prod.mk_covBy_mk_iff.mp hw).resolve_left fun h ↦ h.1.ne hx).1⟩
    else Sum.inl ⟨w₁, ((Prod.mk_covBy_mk_iff.mp hw).resolve_right fun h ↦ hx h.2).1⟩
  invFun
    | .inl w₁ => ⟨(w₁.1, x₂), Prod.mk_covBy_mk_iff.mpr (.inl ⟨w₁.2, rfl⟩)⟩
    | .inr w₂ => ⟨(x₁, w₂.1), Prod.mk_covBy_mk_iff.mpr (.inr ⟨w₂.2, rfl⟩)⟩
  left_inv := fun ⟨⟨_, _⟩, hw⟩ ↦ by classical
    rcases Prod.mk_covBy_mk_iff.mp hw with ⟨h1, rfl⟩ | ⟨_, rfl⟩ <;> [simp [h1.ne]; simp]
  right_inv s := by classical rcases s with ⟨_, hw₁⟩ | ⟨_, _⟩ <;> [simp [hw₁.ne]; simp]

private lemma prod_commonUpperCovers_iff_of_ne_of_ne {x₁ y₁ : L₁} {x₂ y₂ : L₂}
    (hx₁ : x₁ ≠ y₁) (hx₂ : x₂ ≠ y₂) {z : L₁ × L₂} :
    ((x₁, x₂) ⋖ z ∧ (y₁, y₂) ⋖ z) ↔
      (z = (y₁, x₂) ∧ x₁ ⋖ y₁ ∧ y₂ ⋖ x₂) ∨ (z = (x₁, y₂) ∧ y₁ ⋖ x₁ ∧ x₂ ⋖ y₂) := by
  rcases z with ⟨z₁, z₂⟩; rw [Prod.mk_covBy_mk_iff, Prod.mk_covBy_mk_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨⟨h1, rfl⟩ | ⟨h1, rfl⟩, ⟨h2, hy2⟩ | ⟨h2, hy1⟩⟩
    · exact False.elim (hx₂ hy2.symm)
    · subst hy1; exact .inl ⟨rfl, h1, h2⟩
    · subst hy2; exact .inr ⟨rfl, h2, h1⟩
    · exact False.elim (hx₁ hy1.symm)
  · rcases h with ⟨h, hx, hy⟩ | ⟨h, hy, hx⟩ <;> cases h
    · exact ⟨.inl ⟨hx, rfl⟩, .inr ⟨hy, rfl⟩⟩
    · exact ⟨.inr ⟨hx, rfl⟩, .inl ⟨hy, rfl⟩⟩

private lemma prod_commonLowerCovers_iff_of_ne_of_ne {x₁ y₁ : L₁} {x₂ y₂ : L₂}
    (hx₁ : x₁ ≠ y₁) (hx₂ : x₂ ≠ y₂) {w : L₁ × L₂} :
    (w ⋖ (x₁, x₂) ∧ w ⋖ (y₁, y₂)) ↔
      (w = (x₁, y₂) ∧ x₁ ⋖ y₁ ∧ y₂ ⋖ x₂) ∨ (w = (y₁, x₂) ∧ y₁ ⋖ x₁ ∧ x₂ ⋖ y₂) := by
  rcases w with ⟨w₁, w₂⟩; rw [Prod.mk_covBy_mk_iff, Prod.mk_covBy_mk_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨⟨h1, rfl⟩ | ⟨h1, rfl⟩, ⟨h2, hy2⟩ | ⟨h2, hy1⟩⟩
    · exact False.elim (hx₂ hy2)
    · subst hy1; exact .inr ⟨rfl, h1, h2⟩
    · subst hy2; exact .inl ⟨rfl, h2, h1⟩
    · exact False.elim (hx₁ hy1)
  · rcases h with ⟨h, hx, hy⟩ | ⟨h, hy, hx⟩ <;> cases h
    · exact ⟨.inr ⟨hy, rfl⟩, .inl ⟨hx, rfl⟩⟩
    · exact ⟨.inl ⟨hy, rfl⟩, .inr ⟨hx, rfl⟩⟩

private lemma prod_diamond_same_fst {A B : Type*} [PartialOrder A] [PartialOrder B] [OrderBot B]
    {r : ℕ} (hB : IsDifferentialPoset r B) (a : A) {b₁ b₂ : B} (hb : b₁ ≠ b₂) :
    Nat.card {z : A × B | (a, b₁) ⋖ z ∧ (a, b₂) ⋖ z} =
      Nat.card {w : A × B | w ⋖ (a, b₁) ∧ w ⋖ (a, b₂)} := by
  have hSU : {z : A × B | (a, b₁) ⋖ z ∧ (a, b₂) ⋖ z} =
      Prod.mk a '' {z₂ : B | b₁ ⋖ z₂ ∧ b₂ ⋖ z₂} := by
    ext ⟨z₁, z₂⟩; simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq, Prod.mk_covBy_mk_iff]
    refine ⟨?_, fun ⟨z', hz', h1, h2⟩ ↦ ?_⟩
    · rintro ⟨⟨h1, rfl⟩ | ⟨h1, ha⟩, ⟨h2, hy⟩ | ⟨h2, ha'⟩⟩
      · exact False.elim (hb hy.symm)
      · exact False.elim (h1.ne ha')
      · exact False.elim (h2.ne ha)
      · exact ⟨z₂, ⟨h1, h2⟩, ha, rfl⟩
    · cases h1; cases h2; exact ⟨.inr ⟨hz'.1, rfl⟩, .inr ⟨hz'.2, rfl⟩⟩
  have hSL : {w : A × B | w ⋖ (a, b₁) ∧ w ⋖ (a, b₂)} =
      Prod.mk a '' {w₂ : B | w₂ ⋖ b₁ ∧ w₂ ⋖ b₂} := by
    ext ⟨w₁, w₂⟩; simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq, Prod.mk_covBy_mk_iff]
    refine ⟨?_, fun ⟨w', hw', h1, h2⟩ ↦ ?_⟩
    · rintro ⟨⟨h1, rfl⟩ | ⟨h1, ha⟩, ⟨h2, hy⟩ | ⟨h2, ha'⟩⟩
      · exact False.elim (hb hy)
      · exact False.elim (h1.ne ha')
      · exact False.elim (h2.ne ha)
      · exact ⟨w₂, ⟨h1, h2⟩, ha.symm, rfl⟩
    · cases h1; cases h2; exact ⟨.inr ⟨hw'.1, rfl⟩, .inr ⟨hw'.2, rfl⟩⟩
  have hinj : Function.Injective (Prod.mk a : B → A × B) := fun _ _ h ↦ (Prod.mk.inj h).2
  rw [hSU, hSL, Nat.card_image_of_injective hinj, Nat.card_image_of_injective hinj,
    hB.diamond_balance hb]

/-- **Binary product closure for differential posets**: if `L₁` is `r₁`-differential and `L₂` is
`r₂`-differential, then `L₁ × L₂` is `(r₁ + r₂)`-differential. -/
theorem IsDifferentialPoset.prod {r₁ r₂ : ℕ} [OrderBot L₁] [OrderBot L₂]
    (h₁ : IsDifferentialPoset r₁ L₁) (h₂ : IsDifferentialPoset r₂ L₂) :
    IsDifferentialPoset (r₁ + r₂) (L₁ × L₂) := by
  refine IsDifferentialPoset.mk ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x₁, x₂⟩; rw [← Set.Iic_prod_Iic]; exact (h₁.finite_Iic x₁).prod (h₂.finite_Iic x₂)
  · refine ⟨fun p ↦ h₁.rank p.1 + h₂.rank p.2, by simp, ?_⟩
    rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ hcov
    rcases Prod.mk_covBy_mk_iff.mp hcov with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> dsimp only
    · rw [h₁.rank_covBy h]; omega
    · rw [h₂.rank_covBy h]; omega
  · rintro ⟨x₁, x₂⟩
    refine (((h₁.finite_upperCovers x₁).image (·, x₂)).union
      ((h₂.finite_upperCovers x₂).image (x₁, ·))).subset fun ⟨y₁, y₂⟩ hy ↦ ?_
    rcases Prod.mk_covBy_mk_iff.mp hy with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact .inl ⟨y₁, h, rfl⟩
    · exact .inr ⟨y₂, h, rfl⟩
  · rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ hne
    by_cases hx₁ : x₁ = y₁
    · subst hx₁; exact prod_diamond_same_fst h₂ x₁ fun h ↦ hne (congrArg (Prod.mk x₁) h)
    · by_cases hx₂ : x₂ = y₂
      · subst hx₂
        have eU : {z : L₁ × L₂ // (x₁, x₂) ⋖ z ∧ (y₁, x₂) ⋖ z} ≃
            {z' : L₂ × L₁ // (x₂, x₁) ⋖ z' ∧ (x₂, y₁) ⋖ z'} :=
          (Equiv.prodComm L₁ L₂).subtypeEquiv fun z ↦
            and_congr (Prod.swap_covBy_swap (x := (x₁, x₂)) (y := z)).symm
              (Prod.swap_covBy_swap (x := (y₁, x₂)) (y := z)).symm
        have eL : {w : L₁ × L₂ // w ⋖ (x₁, x₂) ∧ w ⋖ (y₁, x₂)} ≃
            {w' : L₂ × L₁ // w' ⋖ (x₂, x₁) ∧ w' ⋖ (x₂, y₁)} :=
          (Equiv.prodComm L₁ L₂).subtypeEquiv fun w ↦
            and_congr (Prod.swap_covBy_swap (x := w) (y := (x₁, x₂))).symm
              (Prod.swap_covBy_swap (x := w) (y := (y₁, x₂))).symm
        exact (Nat.card_congr eU).trans
          ((prod_diamond_same_fst h₁ x₂ hx₁).trans (Nat.card_congr eL).symm)
      · have hU : {z : L₁ × L₂ | (x₁, x₂) ⋖ z ∧ (y₁, y₂) ⋖ z} =
            {z | (z = (y₁, x₂) ∧ (x₁ ⋖ y₁ ∧ y₂ ⋖ x₂)) ∨
              (z = (x₁, y₂) ∧ (y₁ ⋖ x₁ ∧ x₂ ⋖ y₂))} :=
          Set.ext fun _ ↦ prod_commonUpperCovers_iff_of_ne_of_ne hx₁ hx₂
        have hL : {w : L₁ × L₂ | w ⋖ (x₁, x₂) ∧ w ⋖ (y₁, y₂)} =
            {w | (w = (x₁, y₂) ∧ (x₁ ⋖ y₁ ∧ y₂ ⋖ x₂)) ∨
              (w = (y₁, x₂) ∧ (y₁ ⋖ x₁ ∧ x₂ ⋖ y₂))} :=
          Set.ext fun _ ↦ prod_commonLowerCovers_iff_of_ne_of_ne hx₁ hx₂
        rw [hU, hL]
        by_cases hA : x₁ ⋖ y₁ ∧ y₂ ⋖ x₂
        · have hnB : ¬ (y₁ ⋖ x₁ ∧ x₂ ⋖ y₂) := fun hB ↦ asymm hA.1 hB.1
          simp [hA, hnB]
        · by_cases hB : y₁ ⋖ x₁ ∧ x₂ ⋖ y₂ <;> simp [hA, hB]
  · rintro ⟨x₁, x₂⟩
    let _ := (h₁.finite_upperCovers x₁).fintype; let _ := (h₂.finite_upperCovers x₂).fintype
    let _ := (h₁.finite_lowerCovers x₁).fintype; let _ := (h₂.finite_lowerCovers x₂).fintype
    have hup : Nat.card {y : L₁ × L₂ | (x₁, x₂) ⋖ y} =
        Nat.card {y₁ : L₁ | x₁ ⋖ y₁} + Nat.card {y₂ : L₂ | x₂ ⋖ y₂} :=
      (Nat.card_congr (prodUpperCoverEquiv x₁ x₂)).trans Nat.card_sum
    have hlow : Nat.card {w : L₁ × L₂ | w ⋖ (x₁, x₂)} =
        Nat.card {w₁ : L₁ | w₁ ⋖ x₁} + Nat.card {w₂ : L₂ | w₂ ⋖ x₂} :=
      (Nat.card_congr (prodLowerCoverEquiv x₁ x₂)).trans Nat.card_sum
    rw [hup, hlow, h₁.card_upperCovers x₁, h₂.card_upperCovers x₂]; omega

/-- The grading rank on `L₁ × L₂` is the sum of the component grading ranks. -/
@[simp] theorem IsDifferentialPoset.rank_prod {r₁ r₂ : ℕ} [OrderBot L₁] [OrderBot L₂]
    (h₁ : IsDifferentialPoset r₁ L₁) (h₂ : IsDifferentialPoset r₂ L₂) (p : L₁ × L₂) :
    (h₁.prod h₂).rank p = h₁.rank p.1 + h₂.rank p.2 := by
  refine (congrFun ((h₁.prod h₂).eq_rank (rk := fun q ↦ h₁.rank q.1 + h₂.rank q.2)
    (by simp) ?_) p).symm
  rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ hcov
  rcases Prod.mk_covBy_mk_iff.mp hcov with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> dsimp only
  · rw [h₁.rank_covBy h]; omega
  · rw [h₂.rank_covBy h]; omega

end Prod

section Pi

private def finSuccPiOrderIso {n : ℕ} (L : Fin (n + 1) → Type*) [∀ i, Preorder (L i)] :
    (∀ i : Fin (n + 1), L i) ≃o L 0 × (∀ i : Fin n, L i.succ) where
  toFun f := (f 0, fun i ↦ f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := Fin.cons_self_tail f
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h i ↦ Fin.cases h.1 h.2 i, fun h ↦ ⟨h 0, fun i ↦ h i.succ⟩⟩

private def piPullbackOrderIso {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (L : ι₁ → Type*)
    [∀ i, Preorder (L i)] : (∀ i : ι₁, L i) ≃o (∀ j : ι₂, L (e.symm j)) where
  toEquiv := Equiv.piCongrLeft' L e
  map_rel_iff' :=
    ⟨fun h i ↦ by obtain ⟨j, rfl⟩ := e.symm.surjective i; exact h j, fun h j ↦ h (e.symm j)⟩

private theorem isDifferentialPoset_pi_fin : ∀ (n : ℕ) {r : Fin n → ℕ} {L : Fin n → Type*}
    [∀ i, PartialOrder (L i)] [∀ i, OrderBot (L i)],
    (∀ i : Fin n, IsDifferentialPoset (r i) (L i)) →
    IsDifferentialPoset (∑ i : Fin n, r i) (∀ i : Fin n, L i)
  | 0, _, L, _, _, _ => by simpa using (isDifferentialPoset_zero_unique (L := ∀ i : Fin 0, L i))
  | n + 1, r, L, _, _, h => by
    rw [Fin.sum_univ_succ]
    exact OrderIso.isDifferentialPoset (finSuccPiOrderIso L).symm
      ((h 0).prod (isDifferentialPoset_pi_fin n fun i ↦ h i.succ))

/-- **Finite `Pi` product closure for differential posets**: if `L i` is `(r i)`-differential for
every `i` in a finite index type `ι`, then `∀ i : ι, L i` is `(∑ i, r i)`-differential. -/
theorem IsDifferentialPoset.pi {ι : Type*} [Fintype ι] {r : ι → ℕ} {L : ι → Type*}
    [∀ i, PartialOrder (L i)] [∀ i, OrderBot (L i)]
    (h : ∀ i : ι, IsDifferentialPoset (r i) (L i)) :
    IsDifferentialPoset (∑ i, r i) (∀ i : ι, L i) := by
  let e := Fintype.equivFin ι; rw [(Equiv.sum_comp e.symm r).symm]
  exact OrderIso.isDifferentialPoset (piPullbackOrderIso e L).symm
    (isDifferentialPoset_pi_fin (Fintype.card ι) fun k ↦ h (e.symm k))

/-- The grading rank on a finite product `∀ i : ι, L i` is the sum of the coordinate ranks. -/
@[simp] theorem IsDifferentialPoset.rank_pi {ι : Type*} [Fintype ι] {r : ι → ℕ} {L : ι → Type*}
    [∀ i, PartialOrder (L i)] [∀ i, OrderBot (L i)]
    (h : ∀ i : ι, IsDifferentialPoset (r i) (L i)) (f : ∀ i : ι, L i) :
    (IsDifferentialPoset.pi h).rank f = ∑ i, (h i).rank (f i) := by
  classical
  refine (congrFun ((IsDifferentialPoset.pi h).eq_rank
    (rk := fun g ↦ ∑ i, (h i).rank (g i)) (by simp) ?_) f).symm
  intro u v huv; obtain ⟨i₀, hi₀, heq⟩ := Pi.covBy_iff.mp huv
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), (h i₀).rank_covBy hi₀]
  have hrest : ∑ j ∈ Finset.univ.erase i₀, (h j).rank (v j) =
      ∑ j ∈ Finset.univ.erase i₀, (h j).rank (u j) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [heq j (Finset.ne_of_mem_erase hj)]
  rw [hrest]; omega

end Pi
end Order

/-! ### 4. Young's Lattice, Row-Shifting Bijection, Powers, and Finiteness Sharpness -/

namespace YoungDiagram

section
open _root_.YoungDiagram (isCorner_def mem_iff_lt_rowLen isAddable_iff_rowLen mem_addables
  mem_corners)

/-- **Row-length characterization of corners**: `(i, j)` is a corner of `μ` iff
`μ.rowLen (i + 1) < μ.rowLen i` and `j = μ.rowLen i - 1`. -/
theorem isCorner_iff_rowLen_drop {μ : YoungDiagram} {i j : ℕ} :
    μ.IsCorner (i, j) ↔ μ.rowLen (i + 1) < μ.rowLen i ∧ j = μ.rowLen i - 1 := by
  rw [isCorner_def]; dsimp only
  rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen, mem_iff_lt_rowLen]; omega

/-- In row `0`, `(0, j)` is addable to `μ` if and only if `j = μ.rowLen 0`. -/
theorem isAddable_zero_iff {μ : YoungDiagram} {j : ℕ} :
    μ.IsAddable (0, j) ↔ j = μ.rowLen 0 := by simp [isAddable_iff_rowLen]

/-- In row `i + 1`, `(i + 1, j)` is addable to `μ` iff `μ.rowLen (i + 1) < μ.rowLen i` and
`j = μ.rowLen (i + 1)`. -/
theorem isAddable_succ_iff {μ : YoungDiagram} {i j : ℕ} :
    μ.IsAddable (i + 1, j) ↔ μ.rowLen (i + 1) < μ.rowLen i ∧ j = μ.rowLen (i + 1) := by
  rw [isAddable_iff_rowLen]; simp only [Nat.add_right_cancel_iff, forall_eq']; omega

/-- **Row-shifting bijection on Young diagrams**: sending a corner `(i, μ.rowLen i - 1)` to
`(i + 1, μ.rowLen (i + 1))` gives a bijection between `μ.corners` and addable cells in positive
rows (`a.1 ≠ 0`). -/
def rowShiftCornersEquiv (μ : YoungDiagram) :
    μ.corners ≃ {a : ℕ × ℕ // a ∈ μ.addables ∧ a.1 ≠ 0} where
  toFun c :=
    ⟨(c.1.1 + 1, μ.rowLen (c.1.1 + 1)),
      mem_addables.mpr (isAddable_succ_iff.mpr
        ⟨(isCorner_iff_rowLen_drop.mp (mem_corners.mp c.2)).1, rfl⟩),
      Nat.succ_ne_zero _⟩
  invFun a :=
    ⟨(a.1.1 - 1, μ.rowLen (a.1.1 - 1) - 1), by
      obtain ⟨ha, hr⟩ := a.2
      obtain ⟨i, hi⟩ : ∃ i, a.1.1 = i + 1 := ⟨a.1.1 - 1, by omega⟩
      have hadd : μ.IsAddable (i + 1, a.1.2) := hi ▸ mem_addables.mp ha
      have hsub : a.1.1 - 1 = i := by omega
      rw [mem_corners, hsub, isCorner_iff_rowLen_drop]
      exact ⟨(isAddable_succ_iff.mp hadd).1, rfl⟩⟩
  left_inv := fun ⟨⟨_, _⟩, hc⟩ ↦
    Subtype.ext (Prod.ext rfl (isCorner_iff_rowLen_drop.mp (mem_corners.mp hc)).2.symm)
  right_inv := fun ⟨⟨r, _⟩, ha, _⟩ ↦ by
    obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
    exact Subtype.ext (Prod.ext rfl (isAddable_succ_iff.mp (mem_addables.mp ha)).2.symm)

@[simp] theorem coe_rowShiftCornersEquiv_apply (μ : YoungDiagram) (c : μ.corners) :
    (rowShiftCornersEquiv μ c : ℕ × ℕ) = (c.1.1 + 1, μ.rowLen (c.1.1 + 1)) := by rfl

@[simp] theorem coe_rowShiftCornersEquiv_symm_apply (μ : YoungDiagram)
    (a : {a : ℕ × ℕ // a ∈ μ.addables ∧ a.1 ≠ 0}) :
    ((rowShiftCornersEquiv μ).symm a : ℕ × ℕ) = (a.1.1 - 1, μ.rowLen (a.1.1 - 1) - 1) := by rfl

end
end YoungDiagram

namespace FinLowerSet

/-- **Differentiality of `FinLowerSet (ℕ × ℕ)`**: the lattice of finite lower sets of `ℕ × ℕ` is a
`1`-differential poset. -/
theorem isDifferentialPoset_natProd : Order.IsDifferentialPoset 1 (FinLowerSet (ℕ × ℕ)) := by
  rw [FinLowerSet.isDifferentialPoset_iff]; intro I
  let μ : YoungDiagram := YoungDiagram.orderIsoFinLowerSet.symm I
  rw [(YoungDiagram.orderIsoFinLowerSet.apply_symm_apply I).symm]
  have hset : {c : ℕ × ℕ | (YoungDiagram.orderIsoFinLowerSet μ).IsInsertionPoint c} =
      (μ.addables : Set (ℕ × ℕ)) := by
    ext c; simp [YoungDiagram.isInsertionPoint_orderIsoFinLowerSet]
  rw [hset, YoungDiagram.deletionPoints_orderIsoFinLowerSet]
  exact ⟨μ.addables.finite_toSet,
    (Nat.card_eq_finsetCard _).trans (YoungDiagram.card_addables_eq_card_corners_add_one μ)⟩

/-- For every `d : ℕ`, `FinLowerSet (Σ _ : Fin d, ℕ × ℕ)` is a `d`-differential poset. -/
theorem isDifferentialPoset_sigma_natProd (d : ℕ) :
    Order.IsDifferentialPoset d (FinLowerSet (Σ _ : Fin d, ℕ × ℕ)) := by
  refine OrderIso.isDifferentialPoset
    (sigmaOrderIso (ι := Fin d) (P := fun _ ↦ ℕ × ℕ)).symm ?_
  simpa using Order.IsDifferentialPoset.pi fun _ : Fin d ↦ isDifferentialPoset_natProd

end FinLowerSet

namespace YoungDiagram

/-- **Young's lattice is `1`-differential**: `YoungDiagram` ordered by cell inclusion is a
`1`-differential poset. -/
theorem isDifferentialPoset_one : Order.IsDifferentialPoset 1 YoungDiagram :=
  OrderIso.isDifferentialPoset orderIsoFinLowerSet.symm FinLowerSet.isDifferentialPoset_natProd

/-- The unique grading rank on Young's lattice is the diagram size `YoungDiagram.card`. -/
@[simp] theorem rank_isDifferentialPoset_one (μ : YoungDiagram) :
    isDifferentialPoset_one.rank μ = μ.card := by
  rw [← OrderIso.differentialPoset_rank_apply orderIsoFinLowerSet isDifferentialPoset_one
    FinLowerSet.isDifferentialPoset_natProd μ, FinLowerSet.rank_eq_card, card_orderIsoFinLowerSet]

/-- The binary Cartesian square `YoungDiagram × YoungDiagram` is a `2`-differential poset. -/
theorem isDifferentialPoset_prod :
    Order.IsDifferentialPoset 2 (YoungDiagram × YoungDiagram) :=
  isDifferentialPoset_one.prod isDifferentialPoset_one

/-- For every `d : ℕ`, `Fin d → YoungDiagram` is a `d`-differential poset. -/
theorem isDifferentialPoset_pi (d : ℕ) :
    Order.IsDifferentialPoset d (Fin d → YoungDiagram) := by
  simpa using Order.IsDifferentialPoset.pi fun _ : Fin d ↦ isDifferentialPoset_one

end YoungDiagram

/-! #### Sharpness: Non-Existence of Finite `r`-Differential Posets for `r > 0` -/

namespace Order
section FiniteObstruction

/-- **Finiteness obstruction (`r > 0`)**: no finite poset `L` with `⊥` is `r`-differential for
`r > 0`, since any maximal element of `L` has `0` upper covers. -/
theorem not_isDifferentialPoset_of_finite_of_pos {L : Type*} [PartialOrder L] [OrderBot L]
    [Finite L] {r : ℕ} (hr : 0 < r) : ¬ IsDifferentialPoset r L := by
  intro h; obtain ⟨m, hm⟩ := Set.finite_univ.exists_maximal ⟨(⊥ : L), Set.mem_univ _⟩
  have : IsEmpty {y : L // m ⋖ y} :=
    ⟨fun ⟨y, hy⟩ ↦ hy.lt.not_ge (hm.le_of_ge (Set.mem_univ y) hy.le)⟩
  have hdeg := h.card_upperCovers m
  rw [show Nat.card {y : L | m ⋖ y} = 0 from Nat.card_of_isEmpty] at hdeg; omega

/-- A finite poset `L` with `⊥` is `0`-differential if and only if `L` is a subsingleton (`{⊥}`). -/
theorem isDifferentialPoset_zero_iff_subsingleton {L : Type*} [PartialOrder L] [OrderBot L]
    [Finite L] : IsDifferentialPoset 0 L ↔ Subsingleton L := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun hsub ↦ ?_⟩
  · suffices ∀ a : L, a = ⊥ by rw [this x, this y]
    intro a; by_contra ha
    obtain ⟨m, hm⟩ := (Set.toFinite {z : L | ⊥ < z}).exists_maximal ⟨a, bot_lt_iff_ne_bot.mpr ha⟩
    have : IsEmpty {y : L // m ⋖ y} :=
      ⟨fun ⟨y, hy⟩ ↦ hy.lt.not_ge (hm.le_of_ge (hm.prop.trans hy.lt) hy.le)⟩
    obtain ⟨w, -, hwm⟩ := exists_le_covBy_of_lt_of_finite_Iic (h.finite_Iic m) hm.prop
    have : Nonempty {z : L // z ⋖ m} := ⟨⟨w, hwm⟩⟩
    have : Finite {z : L // z ⋖ m} := (h.finite_lowerCovers m).to_subtype
    have hpos : 0 < Nat.card {z : L | z ⋖ m} := Nat.card_pos
    have hdeg := h.card_upperCovers m
    rw [show Nat.card {y : L | m ⋖ y} = 0 from Nat.card_of_isEmpty, add_zero] at hdeg; omega
  · let _ : Unique L := ⟨⟨⊥⟩, fun x ↦ hsub.elim x ⊥⟩
    exact isDifferentialPoset_zero_unique

/-- A finite poset `L` with `⊥` is `0`-differential if and only if `Nat.card L = 1`. -/
theorem isDifferentialPoset_zero_iff_natCard_eq_one {L : Type*} [PartialOrder L] [OrderBot L]
    [Finite L] : IsDifferentialPoset 0 L ↔ Nat.card L = 1 := by
  rw [isDifferentialPoset_zero_iff_subsingleton, Nat.card_eq_one_iff_unique]
  exact ⟨fun h ↦ ⟨h, ⟨⊥⟩⟩, And.left⟩

/-- Concrete sharpness witness: `Bool` is not `1`-differential. -/
theorem not_isDifferentialPoset_one_bool : ¬ IsDifferentialPoset 1 Bool :=
  not_isDifferentialPoset_of_finite_of_pos Nat.one_pos

/-- Concrete sharpness witness: `Bool` is not `r`-differential for any `r : ℕ`. -/
theorem not_isDifferentialPoset_bool (r : ℕ) : ¬ IsDifferentialPoset r Bool := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [isDifferentialPoset_zero_iff_subsingleton]; exact not_subsingleton Bool
  · exact not_isDifferentialPoset_of_finite_of_pos hr

end FiniteObstruction
end Order

end PaperLib
