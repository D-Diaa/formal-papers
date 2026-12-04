module

public import PaperLib.SetTheory.Cardinal.PartitionCalculus
public import Mathlib.SetTheory.Cardinal.Regular

import PaperLib.SetTheory.Cardinal.WeakPower
import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Cardinal.Cofinality.Club

/-!
# Asymmetric Pair–Triangle Partition Relations and the Hajnal–Máté Free Transversal Lemma

This module develops the asymmetric pair–triangle partition relation
$\lambda \to (\kappa, (3)_\theta)^2$ (`Cardinal.PairTriangleArrow`), the Hajnal–Máté Free
Transversal Lemma (`Set.exists_isFreeFor_transversal_subset_iUnion`,
`Set.exists_isFreeFor_transversal_of_isRegular`), negative pair–triangle relations from a
stick-type guessing family (`Cardinal.not_pairTriangleArrow_succ_of_exists_guessing`), and the
Erdős–Hajnal–Rado negative partition theorem at successors of singular cardinals under local
$\mathrm{GCH}$ (`Cardinal.not_pairTriangleArrow_succ_of_isSingular_of_two_power_eq`):

1. **Asymmetric pair–triangle partition relation (`Cardinal.PairTriangleArrow`)**:
   For cardinals $\lambda, \kappa, \theta$, `Cardinal.PairTriangleArrow lam κ θ` asserts that for
   every carrier `X : Type u` with `#X = lam` and every coloring
   `c : {s : Finset X // s.card = 2} → Option θ.ord.ToType`, either there is a `none`-monochromatic
   subset `A : Set X` with `#A = κ`, or there exist a color `γ : θ.ord.ToType` and a
   `some γ`-monochromatic triangle `B : Set X` with `#B = 3`. For infinite $\theta \ge \aleph_0$,
   this is equivalent to colorings into `θ.ord.ToType` where `0` is the $\kappa$-color and `0 < γ`
   are the triangle colors (`Cardinal.pairTriangleArrow_iff_ord_zero`). We also establish
   monotonicity laws, an upper-triangular refutation criterion
   (`Cardinal.not_pairTriangleArrow_of_coloring_lt`), and concrete witnesses including
   `Cardinal.pairTriangleArrow_aleph0_nat` via Infinite Ramsey.
2. **Hajnal–Máté Free Transversal Lemma**:
   For a regular cardinal $\kappa$, a family `E : κ.ord.ToType → Set X` with `κ < #(E α)` for all
   $\alpha$, and an irreflexive set mapping `f : X → Set X` satisfying `#(f x ∩ E α) < κ` for all
   `x` and `α`, there exists an `f`-free transversal `H ⊆ ⋃ α, E α` with `#H ≤ κ` meeting every
   `E α` (`Set.exists_isFreeFor_transversal_subset_iUnion`,
   `Set.exists_isFreeFor_transversal_of_isRegular`).
3. **Negative pair–triangle relations at successors of singular cardinals**:
   From a guessing family `T : (Order.succ lam).ord.ToType → Set (Order.succ lam).ord.ToType` of
   size-`lam` subsets covering every size-`Order.succ lam` subset of `(Order.succ lam).ord.ToType`,
   we construct a set-mapping coloring witnessing
   `¬ Cardinal.PairTriangleArrow (Order.succ lam) (Order.succ lam) lam.ord.cof`
   (`Cardinal.not_pairTriangleArrow_succ_of_exists_guessing`). Instantiating the guessing family
   with all bounded size-`lam` subsets yields the Erdős–Hajnal–Rado theorem under
   $2^\lambda = \lambda^+$ (`Cardinal.not_pairTriangleArrow_succ_of_isSingular_of_two_power_eq`).

## Main declarations

- `Cardinal.PairTriangleArrow`, `Cardinal.pairTriangleArrow_def`,
  `Cardinal.pairTriangleArrow_iff`, `Cardinal.pairTriangleArrow_iff_ord_zero`,
  `Cardinal.not_pairTriangleArrow_of_coloring_lt`, `Cardinal.PairTriangleArrow.mono_left`,
  `Cardinal.PairTriangleArrow.mono_right`, `Cardinal.PairTriangleArrow.mono_colors`,
  `Cardinal.pairTriangleArrow_zero_left`, `Cardinal.not_pairTriangleArrow_zero_one`,
  `Cardinal.pairTriangleArrow_aleph0_nat`
- `Set.exists_isFreeFor_transversal_subset_iUnion`,
  `Set.exists_isFreeFor_transversal_of_isRegular`
- `Cardinal.not_pairTriangleArrow_succ_of_exists_guessing`,
  `Cardinal.not_pairTriangleArrow_succ_of_isSingular_of_two_power_eq`
-/

@[expose] public section

open Function Order Ordinal Set
open scoped Cardinal

universe u

namespace Cardinal

/-! ### Asymmetric pair–triangle partition relation -/

section PairTriangleArrow

/-- The asymmetric pair–triangle partition relation `PairTriangleArrow lam κ θ`, written
$\lambda \to (\kappa, (3)_\theta)^2$: for every carrier `X : Type u` with `#X = lam` and every
coloring `c : {s : Finset X // s.card = 2} → Option θ.ord.ToType`, either there is a
`none`-monochromatic subset `A : Set X` of cardinality `κ`, or there exist a color
`γ : θ.ord.ToType` and a `some γ`-monochromatic subset `B : Set X` of cardinality `3`. -/
def PairTriangleArrow (lam κ θ : Cardinal.{u}) : Prop :=
  ∀ (X : Type u), #X = lam →
    ∀ c : {s : Finset X // s.card = 2} → Option θ.ord.ToType,
      (∃ A : Set X, #A = κ ∧
        ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ A → c s = none) ∨
      (∃ γ : θ.ord.ToType, ∃ B : Set X, #B = 3 ∧
        ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ B → c s = some γ)

/-- Unfolding equation for `Cardinal.PairTriangleArrow`. -/
theorem pairTriangleArrow_def (lam κ θ : Cardinal.{u}) :
    PairTriangleArrow lam κ θ =
      ∀ (X : Type u), #X = lam →
        ∀ c : {s : Finset X // s.card = 2} → Option θ.ord.ToType,
          (∃ A : Set X, #A = κ ∧
            ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ A → c s = none) ∨
          (∃ γ : θ.ord.ToType, ∃ B : Set X, #B = 3 ∧
            ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ B → c s = some γ) :=
  rfl

/-- Characterization of `Cardinal.PairTriangleArrow`. -/
@[simp, grind =]
theorem pairTriangleArrow_iff {lam κ θ : Cardinal.{u}} :
    PairTriangleArrow lam κ θ ↔
      ∀ (X : Type u), #X = lam →
        ∀ c : {s : Finset X // s.card = 2} → Option θ.ord.ToType,
          (∃ A : Set X, #A = κ ∧
            ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ A → c s = none) ∨
          (∃ γ : θ.ord.ToType, ∃ B : Set X, #B = 3 ∧
            ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ B → c s = some γ) :=
  Iff.rfl

private lemma option_toType_equiv_of_aleph0_le {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) :
    ∃ e : Option θ.ord.ToType ≃ θ.ord.ToType,
      e none = Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr (aleph0_pos.trans_le hθ)⟩ ∧
      ∀ γ : θ.ord.ToType,
        Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr (aleph0_pos.trans_le hθ)⟩ < e (some γ) := by
  have hθpos : 0 < θ.ord := Cardinal.ord_pos.mpr (aleph0_pos.trans_le hθ)
  let z₀ : θ.ord.ToType := Ordinal.ToType.mk ⟨0, hθpos⟩
  have hcard : #(Set.Ioi z₀) = θ := by
    have hunion : ({z₀} : Set θ.ord.ToType) ∪ Set.Ioi z₀ = Set.univ := by
      ext x
      simp only [mem_union, mem_singleton_iff, mem_Ioi, mem_univ, iff_true]
      rcases eq_or_ne x z₀ with rfl | hne
      · exact Or.inl rfl
      · right
        have hle : z₀ ≤ x := by
          rw [← Ordinal.ToType.mk.apply_symm_apply x]
          exact Ordinal.ToType.mk.monotone (Subtype.mk_le_mk.mpr _root_.zero_le)
        exact hle.lt_of_ne hne.symm
    have hdisj : Disjoint ({z₀} : Set θ.ord.ToType) (Set.Ioi z₀) := by
      rw [Set.disjoint_singleton_left, mem_Ioi]
      exact lt_irrefl z₀
    have hadd : #({z₀} : Set θ.ord.ToType) + #(Set.Ioi z₀) = θ := by
      rw [← mk_union_of_disjoint hdisj, hunion, mk_univ, mk_ord_toType]
    have hinf : ℵ₀ ≤ #(Set.Ioi z₀) := by
      by_contra! hfin
      have hlt : #({z₀} : Set θ.ord.ToType) + #(Set.Ioi z₀) < ℵ₀ := by
        rw [mk_singleton]
        exact Cardinal.add_lt_aleph0 one_lt_aleph0 hfin
      rw [hadd] at hlt
      exact hlt.not_ge hθ
    rw [mk_singleton] at hadd
    have h1 : (1 : Cardinal.{u}) + #(Set.Ioi z₀) = #(Set.Ioi z₀) :=
      Cardinal.add_eq_right hinf (one_lt_aleph0.le.trans hinf)
    exact h1.symm.trans hadd
  have heq : #θ.ord.ToType = #(Set.Ioi z₀) := by rw [mk_ord_toType, hcard]
  let f : θ.ord.ToType ≃ Set.Ioi z₀ := (Cardinal.eq.mp heq).some
  classical
  let e : Option θ.ord.ToType ≃ θ.ord.ToType :=
    { toFun := fun o ↦ match o with
        | none => z₀
        | some γ => (f γ).1
      invFun := fun x ↦ if hx : z₀ < x then some (f.symm ⟨x, hx⟩) else none
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some γ =>
          have hmem : z₀ < (f γ).1 := (f γ).2
          simp only [hmem, ↓reduceDIte]
          exact congrArg some (f.symm_apply_apply γ)
      right_inv := fun x ↦ by
        by_cases hx : z₀ < x
        · simp [hx]
        · have hle : z₀ ≤ x := by
            rw [← Ordinal.ToType.mk.apply_symm_apply x]
            exact Ordinal.ToType.mk.monotone (Subtype.mk_le_mk.mpr _root_.zero_le)
          have hzx : x = z₀ := le_antisymm (not_lt.mp hx) hle
          simp [hzx] }
  exact ⟨e, rfl, fun γ ↦ (f γ).2⟩

/-- For every infinite color cardinal `θ` (`ℵ₀ ≤ θ`), `Cardinal.PairTriangleArrow lam κ θ` is
equivalent to the ordinal-coloring formulation in which color
`0 = Ordinal.ToType.mk ⟨0, _⟩` is the `κ`-color and all strictly positive colors `0 < γ` are the
triangle colors. -/
theorem pairTriangleArrow_iff_ord_zero {lam κ θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) :
    PairTriangleArrow lam κ θ ↔
      ∀ (X : Type u), #X = lam →
        ∀ c : {s : Finset X // s.card = 2} → θ.ord.ToType,
          (∃ A : Set X, #A = κ ∧
            ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ A →
              c s = Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr (aleph0_pos.trans_le hθ)⟩) ∨
          (∃ γ : θ.ord.ToType,
            Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr (aleph0_pos.trans_le hθ)⟩ < γ ∧
            ∃ B : Set X, #B = 3 ∧
              ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ B → c s = γ) := by
  obtain ⟨e, he0, hegt⟩ := option_toType_equiv_of_aleph0_le hθ
  let z₀ : θ.ord.ToType := Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr (aleph0_pos.trans_le hθ)⟩
  constructor
  · intro h X hX c
    rcases h X hX (e.symm ∘ c) with ⟨A, hA, hAc⟩ | ⟨γ, B, hB, hBc⟩
    · left
      refine ⟨A, hA, fun s hs ↦ ?_⟩
      have h1 : e.symm (c s) = none := hAc s hs
      have h2 := congrArg e h1
      simpa only [Equiv.apply_symm_apply, he0] using h2
    · right
      refine ⟨e (some γ), hegt γ, B, hB, fun s hs ↦ ?_⟩
      have h1 : e.symm (c s) = some γ := hBc s hs
      have h2 := congrArg e h1
      simpa only [Equiv.apply_symm_apply] using h2
  · intro h X hX c
    rcases h X hX (e ∘ c) with ⟨A, hA, hAc⟩ | ⟨γ, hγ, B, hB, hBc⟩
    · left
      refine ⟨A, hA, fun s hs ↦ ?_⟩
      have h1 : e (c s) = e none := (hAc s hs).trans he0.symm
      exact e.injective h1
    · right
      have hne : e.symm γ ≠ none := fun hnone ↦ by
        have hγ0 : γ = z₀ := by
          have := congrArg e hnone
          simpa only [Equiv.apply_symm_apply, he0] using this
        exact hγ.ne' hγ0
      cases hval : e.symm γ with
      | none => exact False.elim (hne hval)
      | some γ' =>
        refine ⟨γ', B, hB, fun s hs ↦ ?_⟩
        have h1 : e (c s) = γ := hBc s hs
        have h2 := congrArg e.symm h1
        simpa only [Equiv.symm_apply_apply, hval] using h2

private lemma image_pair_monochromatic {X Y C : Type*} (e : Y ↪ X)
    {c : {s : Finset X // s.card = 2} → C} {H : Set Y} {col : C}
    (hH : ∀ s : {s : Finset Y // s.card = 2}, (s.1 : Set Y) ⊆ H →
      c ⟨s.1.map e, by rw [Finset.card_map, s.2]⟩ = col) :
    ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ e '' H → c s = col := by
  intro s hs
  choose g hgH hge using fun x : s.1 ↦ hs x.2
  have hg_inj : Injective g := fun x₁ x₂ h ↦ Subtype.ext (by rw [← hge x₁, ← hge x₂, h])
  let t : Finset Y := s.1.attach.map ⟨g, hg_inj⟩
  have hmap : t.map e = s.1 := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ Finset.mem_map.mpr
      ⟨g ⟨x, hx⟩, Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, hge ⟨x, hx⟩⟩⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hy
    change e (g a) ∈ s.1
    rw [hge a]
    exact a.2
  have ht_card : t.card = 2 := by rw [← Finset.card_map e, hmap, s.2]
  have ht_sub : (t : Set Y) ⊆ H := fun y hy ↦ by
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
    exact hgH a
  have heq : (⟨t.map e, by rw [Finset.card_map, ht_card]⟩ : {r : Finset X // r.card = 2}) = s :=
    Subtype.ext hmap
  exact heq ▸ hH ⟨t, ht_card⟩ ht_sub

/-- **Source monotonicity**: if `lam ≤ lam'` and `PairTriangleArrow lam κ θ`, then
`PairTriangleArrow lam' κ θ`. -/
theorem PairTriangleArrow.mono_left {lam lam' κ θ : Cardinal.{u}}
    (h : PairTriangleArrow lam κ θ) (hlam : lam ≤ lam') :
    PairTriangleArrow lam' κ θ := by
  intro X hX c
  obtain ⟨Y, hY⟩ := Cardinal.le_mk_iff_exists_set.mp (hlam.trans_eq hX.symm)
  let e : Y ↪ X := Embedding.subtype (· ∈ Y)
  rcases h Y hY (fun s ↦ c ⟨s.1.map e, by rw [Finset.card_map, s.2]⟩) with
    ⟨A, hA, hAc⟩ | ⟨γ, B, hB, hBc⟩
  · left
    refine ⟨e '' A, ?_, image_pair_monochromatic e hAc⟩
    rw [Cardinal.mk_image_eq_of_injOn _ _ e.injective.injOn, hA]
  · right
    refine ⟨γ, e '' B, ?_, image_pair_monochromatic e hBc⟩
    rw [Cardinal.mk_image_eq_of_injOn _ _ e.injective.injOn, hB]

/-- **Target monotonicity**: if `κ' ≤ κ` and `PairTriangleArrow lam κ θ`, then
`PairTriangleArrow lam κ' θ`. -/
theorem PairTriangleArrow.mono_right {lam κ κ' θ : Cardinal.{u}}
    (h : PairTriangleArrow lam κ θ) (hκ : κ' ≤ κ) :
    PairTriangleArrow lam κ' θ := by
  intro X hX c
  rcases h X hX c with ⟨A, hA, hAc⟩ | ⟨γ, B, hB, hBc⟩
  · left
    obtain ⟨A', hA'A, hA'card⟩ := Cardinal.le_mk_iff_exists_subset.mp (hκ.trans_eq hA.symm)
    exact ⟨A', hA'card, fun s hs ↦ hAc s (hs.trans hA'A)⟩
  · exact Or.inr ⟨γ, B, hB, hBc⟩

/-- **Color monotonicity**: if `θ' ≤ θ` and `PairTriangleArrow lam κ θ`, then
`PairTriangleArrow lam κ θ'`. -/
theorem PairTriangleArrow.mono_colors {lam κ θ θ' : Cardinal.{u}}
    (h : PairTriangleArrow lam κ θ) (hθ : θ' ≤ θ) :
    PairTriangleArrow lam κ θ' := by
  intro X hX c
  have hle : #θ'.ord.ToType ≤ #θ.ord.ToType := by simpa only [mk_ord_toType] using hθ
  obtain ⟨emb⟩ := (Cardinal.le_def θ'.ord.ToType θ.ord.ToType).mp hle
  let c' : {s : Finset X // s.card = 2} → Option θ.ord.ToType := fun s ↦ (c s).map emb
  rcases h X hX c' with ⟨A, hA, hAc⟩ | ⟨γ, B, hB, hBc⟩
  · left
    refine ⟨A, hA, fun s hs ↦ ?_⟩
    have h1 : (c s).map emb = none := hAc s hs
    simpa only [Option.map_eq_none_iff] using h1
  · right
    have h2le3 : (2 : Cardinal.{u}) ≤ #B := by
      rw [hB]
      exact_mod_cast (by decide : 2 ≤ 3)
    obtain ⟨s₀, hs₀sub, hs₀card⟩ := Cardinal.le_mk_iff_exists_subset.mp h2le3
    have hs₀fin : s₀.Finite := by
      rw [← Cardinal.lt_aleph0_iff_set_finite, hs₀card]
      exact Cardinal.natCast_lt_aleph0
    let fs₀ : Finset X := hs₀fin.toFinset
    have hfs₀_card : fs₀.card = 2 := by
      have h1 : (fs₀.card : Cardinal.{u}) = 2 := by
        have h2 : #((fs₀ : Set X)) = (fs₀.card : Cardinal.{u}) := Cardinal.mk_coe_finset
        have hcoe : (fs₀ : Set X) = s₀ := Set.Finite.coe_toFinset hs₀fin
        rw [← h2, hcoe, hs₀card]
      exact Nat.cast_injective h1
    have hfs₀_sub : (fs₀ : Set X) ⊆ B := by
      simpa only [fs₀, Set.Finite.coe_toFinset] using hs₀sub
    have hcs₀ : (c ⟨fs₀, hfs₀_card⟩).map emb = some γ := hBc ⟨fs₀, hfs₀_card⟩ hfs₀_sub
    cases hval : c ⟨fs₀, hfs₀_card⟩ with
    | none => simp [hval] at hcs₀
    | some γ' =>
      have hγeq : emb γ' = γ := by simpa [hval] using hcs₀
      refine ⟨γ', B, hB, fun s hs ↦ ?_⟩
      have hcs : (c s).map emb = some (emb γ') := hγeq ▸ hBc s hs
      cases hsv : c s with
      | none => simp [hsv] at hcs
      | some δ =>
        have hδ : emb δ = emb γ' := by simpa [hsv] using hcs
        exact congrArg some (emb.injective hδ)

private lemma exists_three_lt_of_card_eq_three {α : Type u} [LinearOrder α] {B : Set α}
    (hB : #B = 3) : ∃ a b d : α, a ∈ B ∧ b ∈ B ∧ d ∈ B ∧ a < b ∧ b < d := by
  have hfin : B.Finite := by
    rw [← Cardinal.lt_aleph0_iff_set_finite, hB]
    exact Cardinal.natCast_lt_aleph0
  let fB : Finset α := hfin.toFinset
  have hfB_card : fB.card = 3 := by
    have h1 : (fB.card : Cardinal.{u}) = 3 := by
      have h2 : #((fB : Set α)) = (fB.card : Cardinal.{u}) := Cardinal.mk_coe_finset
      have hcoe : (fB : Set α) = B := Set.Finite.coe_toFinset hfin
      rw [← h2, hcoe, hB]
    exact Nat.cast_injective h1
  let e : Fin 3 ↪o α := fB.orderEmbOfFin hfB_card
  have hmem : ∀ i : Fin 3, e i ∈ B := fun i ↦ by
    have hi : e i ∈ fB := Finset.orderEmbOfFin_mem fB hfB_card i
    exact (Set.Finite.mem_toFinset hfin).mp hi
  exact ⟨e 0, e 1, e 2, hmem 0, hmem 1, hmem 2, e.strictMono (by decide), e.strictMono (by decide)⟩

/-- **Upper-triangular refutation criterion** for `Cardinal.PairTriangleArrow`: given a color type
`C : Type u` with `#C ≤ θ` and an upper-triangular coloring
`c : ∀ {α β : lam.ord.ToType}, α < β → Option C` such that every size-`κ` subset of
`lam.ord.ToType` contains a pair colored `some _`, and no strictly increasing triple `α < β < γ`
receives the same `some k` on all three pairs, we have `¬ PairTriangleArrow lam κ θ`. -/
theorem not_pairTriangleArrow_of_coloring_lt {lam κ θ : Cardinal.{u}} {C : Type u}
    (hC : #C ≤ θ)
    (c : ∀ {α β : lam.ord.ToType}, α < β → Option C)
    (h_no_indep : ∀ A : Set lam.ord.ToType, #A = κ →
      ∃ α ∈ A, ∃ β ∈ A, ∃ h : α < β, c h ≠ none)
    (h_no_tri : ∀ (α β γ : lam.ord.ToType) (h1 : α < β) (h2 : β < γ) (k : C),
      ¬ (c h1 = some k ∧ c (h1.trans h2) = some k ∧ c h2 = some k)) :
    ¬ PairTriangleArrow lam κ θ := by
  classical
  have hle : #C ≤ #θ.ord.ToType := by simpa only [mk_ord_toType] using hC
  obtain ⟨emb⟩ := (Cardinal.le_def C θ.ord.ToType).mp hle
  let cPair : {s : Finset lam.ord.ToType // s.card = 2} → Option θ.ord.ToType := fun s ↦
    let e : Fin 2 ↪o lam.ord.ToType := s.1.orderEmbOfFin s.2
    (c (e.strictMono (show (0 : Fin 2) < 1 by decide))).map emb
  have hcPair_pair : ∀ {α β : lam.ord.ToType} (h : α < β),
      cPair ⟨{α, β}, Finset.card_pair h.ne⟩ = (c h).map emb := by
    intro α β h
    let s : Finset lam.ord.ToType := {α, β}
    have hs : s.card = 2 := Finset.card_pair h.ne
    let e : Fin 2 ↪o lam.ord.ToType := s.orderEmbOfFin hs
    have h01 : e 0 < e 1 := e.strictMono (by decide)
    have he0_mem : e 0 ∈ s := Finset.orderEmbOfFin_mem s hs 0
    have he1_mem : e 1 ∈ s := Finset.orderEmbOfFin_mem s hs 1
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at he0_mem he1_mem
    have he0 : e 0 = α := by
      rcases he0_mem with h0 | h0
      · exact h0
      · rcases he1_mem with h1 | h1
        · exact False.elim ((h0 ▸ h1 ▸ h01).not_gt h)
        · exact False.elim (h01.ne (h0.trans h1.symm))
    have he1 : e 1 = β := by
      rcases he1_mem with h1 | h1
      · exact False.elim (h01.ne (he0.trans h1.symm))
      · exact h1
    have hc_eq : ∀ {x y x' y' : lam.ord.ToType} (hx : x = x') (hy : y = y')
        (hlt1 : x < y) (hlt2 : x' < y'), c hlt1 = c hlt2 := by
      rintro x y _ _ rfl rfl hlt1 hlt2
      rfl
    exact congrArg (Option.map emb) (hc_eq he0 he1 h01 h)
  intro harrow
  rcases harrow lam.ord.ToType (mk_ord_toType lam) cPair with
    ⟨A, hA, hAc⟩ | ⟨γ, B, hB, hBc⟩
  · obtain ⟨α, hαA, β, hβA, hlt, hne⟩ := h_no_indep A hA
    have hsub : (({α, β} : Finset lam.ord.ToType) : Set lam.ord.ToType) ⊆ A := by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hαA
      · exact hβA
    have h0 : cPair ⟨{α, β}, Finset.card_pair hlt.ne⟩ = none :=
      hAc ⟨{α, β}, Finset.card_pair hlt.ne⟩ hsub
    rw [hcPair_pair hlt, Option.map_eq_none_iff] at h0
    exact hne h0
  · obtain ⟨α, β, δ, hαB, hβB, hδB, h1, h2⟩ := exists_three_lt_of_card_eq_three hB
    have hpair_sub : ∀ {x y : lam.ord.ToType}, x ∈ B → y ∈ B →
        (({x, y} : Finset lam.ord.ToType) : Set lam.ord.ToType) ⊆ B := by
      intro x y hxB hyB z hz
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> assumption
    have hc1 := (hcPair_pair h1).symm.trans
      (hBc ⟨{α, β}, Finset.card_pair h1.ne⟩ (hpair_sub hαB hβB))
    have hc2 := (hcPair_pair (h1.trans h2)).symm.trans
      (hBc ⟨{α, δ}, Finset.card_pair (h1.trans h2).ne⟩ (hpair_sub hαB hδB))
    have hc3 := (hcPair_pair h2).symm.trans
      (hBc ⟨{β, δ}, Finset.card_pair h2.ne⟩ (hpair_sub hβB hδB))
    cases hv1 : c h1 with
    | none => simp [hv1] at hc1
    | some k1 =>
      have hk1 : emb k1 = γ := by simpa [hv1] using hc1
      cases hv2 : c (h1.trans h2) with
      | none => simp [hv2] at hc2
      | some k2 =>
        have hk2 : emb k2 = γ := by simpa [hv2] using hc2
        cases hv3 : c h2 with
        | none => simp [hv3] at hc3
        | some k3 =>
          have hk3 : emb k3 = γ := by simpa [hv3] using hc3
          exact h_no_tri α β δ h1 h2 k1
            ⟨hv1, emb.injective (hk2.trans hk1.symm) ▸ hv2,
              emb.injective (hk3.trans hk1.symm) ▸ hv3⟩

/-- Concrete positive witness: `lam → (0, (3)_θ)^2` holds unconditionally because `∅` has
cardinality `0` and contains no 2-element subset. -/
theorem pairTriangleArrow_zero_left (lam θ : Cardinal.{u}) :
    PairTriangleArrow lam 0 θ := by
  intro X _ _
  left
  refine ⟨∅, by simp, fun s hs ↦ ?_⟩
  have hempty : s.1 = ∅ := Finset.coe_eq_empty.mp (subset_empty_iff.mp hs)
  have hcard := s.2
  rw [hempty, Finset.card_empty] at hcard
  exact absurd hcard (by decide)

/-- Concrete negative witness: `0 → (1, (3)_θ)^2` fails on an empty type. -/
theorem not_pairTriangleArrow_zero_one (θ : Cardinal.{u}) :
    ¬ PairTriangleArrow.{u} 0 1 θ := by
  intro h
  have h0 : #(ULift.{u} Empty) = 0 := by simp
  rcases h (ULift.{u} Empty) h0 (fun _ ↦ none) with ⟨A, hA, -⟩ | ⟨_, B, hB, -⟩
  · have hle : (#A : Cardinal.{u}) ≤ #(ULift.{u} Empty) := Cardinal.mk_set_le A
    rw [hA, h0] at hle
    exact not_lt_of_ge hle zero_lt_one
  · have hle : (#B : Cardinal.{u}) ≤ #(ULift.{u} Empty) := Cardinal.mk_set_le B
    rw [hB, h0] at hle
    exact not_lt_of_ge hle (by exact_mod_cast (by decide : 0 < 3))

/-- Concrete positive witness via Infinite Ramsey: for every finite number `n : ℕ` of triangle
colors, `ℵ₀ → (ℵ₀, (3)_n)^2` holds in every universe `u`. -/
theorem pairTriangleArrow_aleph0_nat (n : ℕ) :
    PairTriangleArrow.{u} ℵ₀ ℵ₀ (n : Cardinal.{u}) := by
  intro X hX c
  have hcard_opt : #(Option ((n : Cardinal.{u}).ord.ToType)) = #(ULift.{u} (Fin (n + 1))) := by
    rw [mk_option, mk_ord_toType, mk_uLift, mk_fin, Cardinal.lift_natCast, Nat.cast_add,
      Nat.cast_one]
  let e : Option ((n : Cardinal.{u}).ord.ToType) ≃ Fin (n + 1) :=
    (Cardinal.eq.mp hcard_opt).some.trans Equiv.ulift
  obtain ⟨H, hHcard, hHmono⟩ :=
    Cardinal.partitionArrow_iff.mp (Cardinal.partitionArrow_aleph0.{u} 2 (n + 1)) X hX
      (fun s ↦ e (c s))
  obtain ⟨i, hi⟩ := Set.isMonochromatic_iff.mp hHmono
  cases hv : e.symm i with
  | none =>
    left
    refine ⟨H, hHcard, fun s hs ↦ ?_⟩
    have h1 : e (c s) = i := hi s hs
    have h2 := congrArg e.symm h1
    simpa only [Equiv.symm_apply_apply, hv] using h2
  | some γ =>
    right
    have h3le : (3 : Cardinal.{u}) ≤ #H := by
      rw [hHcard]
      exact (Cardinal.natCast_lt_aleph0 (n := 3)).le
    obtain ⟨B, hBH, hBcard⟩ := Cardinal.le_mk_iff_exists_subset.mp h3le
    refine ⟨γ, B, hBcard, fun s hs ↦ ?_⟩
    have h1 : e (c s) = i := hi s (hs.trans hBH)
    have h2 := congrArg e.symm h1
    simpa only [Equiv.symm_apply_apply, hv] using h2

end PairTriangleArrow

end Cardinal

/-! ### Hajnal–Máté Free Transversal Lemma -/

namespace Set

section HajnalMate

private lemma isRegularCardinalOrder_ord_toType {μ : Cardinal.{u}} (hμ : μ.IsRegular) :
    IsRegularCardinalOrder μ.ord.ToType :=
  ⟨by rw [Ordinal.type_toType, ← Ordinal.cof_type μ.ord.ToType, Ordinal.type_toType, hμ.cof_ord]⟩

private lemma isStationary_cof_Iio_eq_of_isRegular {α : Type u} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] {θ : Cardinal.{u}} (hθ : θ.IsRegular) (hθlt : θ < #α) :
    IsStationary {x : α | Order.cof (Iio x) = θ} := fun C hC ↦ by
  obtain ⟨x₀, hx₀⟩ :=
    Ordinal.typein_surj (α := α) (· < ·) (Cardinal.ord_cardinalMk (α := α) ▸
      Cardinal.ord_lt_ord.mpr hθlt)
  let f : α → α := Subtype.val ∘ Order.enum C hC.isCofinal
  have hf : IsNormal f := hC.isNormal_enum
  have hcof₀ : Order.cof (Iio x₀) = θ := by rw [Order.cof_Iio, hx₀, hθ.cof_ord]
  have hne : Nonempty (Iio x₀) := Order.cof_ne_zero_iff.mp (hcof₀.symm ▸ hθ.pos.ne')
  have h1lt : 1 < Order.cof (Iio x₀) := hcof₀.symm ▸ Cardinal.one_lt_aleph0.trans_le hθ.aleph0_le
  have : NoMaxOrder (Iio x₀) :=
    (noTopOrder_iff_noMaxOrder (Iio x₀)).mp ((Order.one_lt_cof_iff (α := Iio x₀)).mp h1lt)
  have hlub : IsLUB (Iio x₀) x₀ :=
    ⟨fun y hy ↦ hy.le, fun u hu ↦ le_of_not_gt fun hux ↦
      let ⟨⟨y, hy⟩, hvy⟩ := exists_gt (⟨u, hux⟩ : Iio x₀)
      not_lt_of_ge (hu hy) hvy⟩
  have hflub : IsLUB (f '' Iio x₀) (f x₀) := hf.leftOrdContinuous ⟨hne.some.1, hne.some.2⟩ hlub
  have hmap : StrictMono (fun y : Iio x₀ ↦ (⟨f y.1, hf.strictMono y.2⟩ : Iio (f x₀))) :=
    fun _ _ hab ↦ hf.strictMono hab
  have hcof :
      IsCofinal (range fun y : Iio x₀ ↦ (⟨f y.1, hf.strictMono y.2⟩ : Iio (f x₀))) :=
    fun ⟨z, hz⟩ ↦
      let ⟨_, ⟨y, hy, rfl⟩, hzy, _⟩ := hflub.exists_between hz
      ⟨⟨f y, hf.strictMono hy⟩, ⟨⟨y, hy⟩, rfl⟩, hzy.le⟩
  exact ⟨f x₀, (Order.cof_congr_of_strictMono hmap hcof).symm.trans hcof₀,
    (Order.enum C hC.isCofinal x₀).2⟩

private lemma exists_mem_stationary_gt {α : Type u} [LinearOrder α]
    [NoMaxOrder α] {T : Set α} (hT : IsStationary T) (a : α) :
    ∃ x ∈ T, a < x := by
  obtain ⟨b, hab⟩ := exists_gt a
  have hclub : IsClub (Ici b) := ⟨DirSupClosed.Ici b, IsCofinal.Ici b⟩
  obtain ⟨x, hxT, hbx⟩ := hT hclub
  exact ⟨x, hxT, hab.trans_le hbx⟩

private lemma exists_upper_bound_of_lt_cof {α : Type u} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] {ι : Type u} (hι : #ι < #α) (g : ι → α) :
    ∃ b : α, ∀ i : ι, g i < b := by
  by_contra! hcof
  have h1 : IsCofinal (range g) := fun x ↦
    let ⟨i, hi⟩ := hcof x
    ⟨g i, mem_range_self i, hi⟩
  have h2 : #α ≤ #(range g) := by
    rw [← Order.cof_eq_cardinalMk (α := α)]
    exact Order.cof_le h1
  exact (h2.trans Cardinal.mk_range_le).not_gt hι

private noncomputable def fClosure {X : Type u} (f : X → Set X) (S A : Set X) : Set X :=
  ⋃ n : ℕ, (fun B : Set X ↦ B ∪ ⋃ x ∈ B, f x ∩ S)^[n] A

private lemma subset_fClosure {X : Type u} (f : X → Set X) (S A : Set X) :
    A ⊆ fClosure f S A :=
  subset_iUnion_of_subset 0 (by simp)

private lemma fClosure_subset {X : Type u} (f : X → Set X) {S A : Set X} (hA : A ⊆ S) :
    fClosure f S A ⊆ S := by
  refine iUnion_subset fun n ↦ ?_
  induction n with
  | zero => exact hA
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact union_subset ih (iUnion₂_subset fun _ _ ↦ inter_subset_right)

private lemma fClosure_closed {X : Type u} (f : X → Set X) (S A : Set X)
    {x : X} (hx : x ∈ fClosure f S A) :
    f x ∩ S ⊆ fClosure f S A := by
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  intro y hy
  refine mem_iUnion.mpr ⟨n + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  exact Or.inr (mem_biUnion hn hy)

private lemma card_fClosure_le {X : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {f : X → Set X} {S A : Set X} (hA : #A ≤ κ)
    (hfS : ∀ x ∈ S, #((f x ∩ S : Set X)) ≤ κ) (hAS : A ⊆ S) :
    #(fClosure f S A) ≤ κ := by
  let step : Set X → Set X := fun B ↦ B ∪ ⋃ x ∈ B, f x ∩ S
  have hstep_sub : ∀ n : ℕ, step^[n] A ⊆ S := fun n ↦ by
    induction n with
    | zero => exact hAS
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact union_subset ih (iUnion₂_subset fun _ _ ↦ inter_subset_right)
  have hstep_card : ∀ n : ℕ, #(step^[n] A) ≤ κ := fun n ↦ by
    induction n with
    | zero => exact hA
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine (Cardinal.mk_union_le _ _).trans ?_
      have hbi : #(⋃ x ∈ step^[n] A, f x ∩ S) ≤ κ := by
        rw [biUnion_eq_iUnion]
        refine (Cardinal.mk_iUnion_le_sum_mk).trans ?_
        refine (Cardinal.sum_le_mk_mul_iSup _).trans ?_
        have hsup : (⨆ x : step^[n] A, #((f x.1 ∩ S : Set X))) ≤ κ :=
          ciSup_le' fun x ↦ hfS x.1 (hstep_sub n x.2)
        exact (mul_le_mul' ih hsup).trans_eq (Cardinal.mul_eq_self hκ)
      exact (add_le_add ih hbi).trans_eq (Cardinal.add_eq_self hκ)
  have heq_u : fClosure f S A = ⋃ n : ULift.{u} ℕ, step^[n.down] A := by
    ext y
    simp [fClosure, step, ULift.exists]
  rw [heq_u]
  refine (Cardinal.mk_iUnion_le _).trans ?_
  rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
  have hsup : (⨆ n : ULift.{u} ℕ, #(step^[n.down] A)) ≤ κ := ciSup_le' fun n ↦ hstep_card n.down
  exact (mul_le_mul' hκ hsup).trans_eq (Cardinal.mul_eq_self hκ)

private lemma hmChain_pred_lt {κ : Cardinal.{u}}
    (hnoMax : NoMaxOrder (Order.succ κ).ord.ToType)
    {ξ : (Order.succ κ).ord.ToType} (h : ∃ ζ, Order.succ ζ = ξ) :
    h.choose < ξ := by
  have hlt : h.choose < Order.succ h.choose := Order.lt_succ_of_not_isMax (not_isMax _)
  exact lt_of_lt_of_eq hlt h.choose_spec

private noncomputable def hmChainStep {X : Type u} {κ : Cardinal.{u}}
    (f : X → Set X) (S : Set X) (enumS : (Order.succ κ).ord.ToType → X)
    (hnoMax : NoMaxOrder (Order.succ κ).ord.ToType)
    (ξ : (Order.succ κ).ord.ToType)
    (recVal : ∀ y : (Order.succ κ).ord.ToType, y < ξ → Set X) : Set X :=
  @dite _ (∃ ζ, Order.succ ζ = ξ) (Classical.propDecidable _)
    (fun h ↦ fClosure f S (recVal h.choose (hmChain_pred_lt hnoMax h) ∪ {enumS h.choose}))
    (fun _ ↦ ⋃ ζ : Iio ξ, recVal ζ.1 ζ.2)

private noncomputable def hmChain {X : Type u} {κ : Cardinal.{u}}
    (f : X → Set X) (S : Set X) (enumS : (Order.succ κ).ord.ToType → X)
    (hnoMax : NoMaxOrder (Order.succ κ).ord.ToType) :
    (Order.succ κ).ord.ToType → Set X :=
  WellFoundedLT.fix (hmChainStep f S enumS hnoMax)

private lemma hmChain_eq_succ {X : Type u} {κ : Cardinal.{u}}
    (f : X → Set X) (S : Set X) (enumS : (Order.succ κ).ord.ToType → X)
    (hnoMax : NoMaxOrder (Order.succ κ).ord.ToType) (ζ : (Order.succ κ).ord.ToType) :
    hmChain f S enumS hnoMax (Order.succ ζ) =
      fClosure f S (hmChain f S enumS hnoMax ζ ∪ {enumS ζ}) := by
  have hfix : hmChain f S enumS hnoMax (Order.succ ζ) =
      hmChainStep f S enumS hnoMax (Order.succ ζ) (fun y _ ↦ hmChain f S enumS hnoMax y) :=
    WellFoundedLT.fix_eq _ (Order.succ ζ)
  rw [hfix]
  unfold hmChainStep
  have hex : ∃ ζ', Order.succ ζ' = Order.succ ζ := ⟨ζ, rfl⟩
  rw [dite_eq_left hex]
  have huniq : hex.choose = ζ := by
    have hspec := hex.choose_spec
    rcases lt_trichotomy hex.choose ζ with hlt | heq | hgt
    · have h1 : Order.succ hex.choose ≤ ζ := Order.succ_le_of_lt hlt
      exact False.elim ((Order.lt_succ_of_not_isMax (not_isMax ζ)).not_ge (hspec ▸ h1))
    · exact heq
    · have h1 : Order.succ ζ ≤ hex.choose := Order.succ_le_of_lt hgt
      exact False.elim
        ((Order.lt_succ_of_not_isMax (not_isMax hex.choose)).not_ge (hspec.symm ▸ h1))
  dsimp only
  rw [huniq]

private lemma hmChain_eq_limit {X : Type u} {κ : Cardinal.{u}}
    (f : X → Set X) (S : Set X) (enumS : (Order.succ κ).ord.ToType → X)
    (hnoMax : NoMaxOrder (Order.succ κ).ord.ToType)
    {ξ : (Order.succ κ).ord.ToType} (hlim : ¬ ∃ ζ, Order.succ ζ = ξ) :
    hmChain f S enumS hnoMax ξ = ⋃ ζ : Iio ξ, hmChain f S enumS hnoMax ζ.1 := by
  have hfix : hmChain f S enumS hnoMax ξ =
      hmChainStep f S enumS hnoMax ξ (fun y _ ↦ hmChain f S enumS hnoMax y) :=
    WellFoundedLT.fix_eq _ ξ
  rw [hfix]
  unfold hmChainStep
  rw [dite_eq_right hlim]

private lemma hmChain_mono {X : Type u} {κ : Cardinal.{u}}
    (f : X → Set X) (S : Set X) (enumS : (Order.succ κ).ord.ToType → X)
    (hnoMax : NoMaxOrder (Order.succ κ).ord.ToType) :
    Monotone (hmChain f S enumS hnoMax) := by
  intro α β hαβ
  induction β using WellFoundedLT.induction generalizing α with | ind β IH =>
  rcases eq_or_lt_of_le hαβ with rfl | hlt
  · exact Subset.rfl
  · by_cases hex : ∃ ζ, Order.succ ζ = β
    · obtain ⟨ζ, rfl⟩ := hex
      have hαζ : α ≤ ζ := Order.le_of_lt_succ hlt
      have hζlt : ζ < Order.succ ζ := Order.lt_succ_of_not_isMax (not_isMax ζ)
      rw [hmChain_eq_succ f S enumS hnoMax ζ]
      exact (IH ζ hζlt hαζ).trans (subset_union_left.trans (subset_fClosure f S _))
    · rw [hmChain_eq_limit f S enumS hnoMax hex]
      exact subset_iUnion_of_subset ⟨α, hlt⟩ Subset.rfl

private lemma hmChain_subset {X : Type u} {κ : Cardinal.{u}}
    (f : X → Set X) (S : Set X) (enumS : (Order.succ κ).ord.ToType → X)
    (henum : ∀ ξ, enumS ξ ∈ S) (hnoMax : NoMaxOrder (Order.succ κ).ord.ToType)
    (ξ : (Order.succ κ).ord.ToType) :
    hmChain f S enumS hnoMax ξ ⊆ S := by
  induction ξ using WellFoundedLT.induction with | ind ξ IH =>
  by_cases hex : ∃ ζ, Order.succ ζ = ξ
  · obtain ⟨ζ, rfl⟩ := hex
    rw [hmChain_eq_succ f S enumS hnoMax ζ]
    refine fClosure_subset f (union_subset ?_ (singleton_subset_iff.mpr (henum ζ)))
    exact IH ζ (Order.lt_succ_of_not_isMax (not_isMax ζ))
  · rw [hmChain_eq_limit f S enumS hnoMax hex]
    exact iUnion_subset fun ζ ↦ IH ζ.1 ζ.2

private lemma hmChain_card_le {X : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (f : X → Set X) (S : Set X) (enumS : (Order.succ κ).ord.ToType → X)
    (henum : ∀ ξ, enumS ξ ∈ S) (hfS : ∀ x ∈ S, #((f x ∩ S : Set X)) ≤ κ)
    (hnoMax : NoMaxOrder (Order.succ κ).ord.ToType)
    (ξ : (Order.succ κ).ord.ToType) :
    #(hmChain f S enumS hnoMax ξ) ≤ κ := by
  induction ξ using WellFoundedLT.induction with | ind ξ IH =>
  by_cases hex : ∃ ζ, Order.succ ζ = ξ
  · obtain ⟨ζ, rfl⟩ := hex
    rw [hmChain_eq_succ f S enumS hnoMax ζ]
    have hζlt : ζ < Order.succ ζ := Order.lt_succ_of_not_isMax (not_isMax ζ)
    have hUsub : hmChain f S enumS hnoMax ζ ∪ {enumS ζ} ⊆ S :=
      union_subset (hmChain_subset f S enumS henum hnoMax ζ) (singleton_subset_iff.mpr (henum ζ))
    have hUcard : #((hmChain f S enumS hnoMax ζ ∪ {enumS ζ} : Set X)) ≤ κ := by
      refine (Cardinal.mk_union_le _ _).trans ?_
      rw [Cardinal.mk_singleton]
      exact (add_le_add (IH ζ hζlt) (Cardinal.one_lt_aleph0.le.trans hκ)).trans_eq
        (Cardinal.add_eq_self hκ)
    exact card_fClosure_le hκ hUcard hfS hUsub
  · rw [hmChain_eq_limit f S enumS hnoMax hex]
    have hIio : #(Iio ξ) ≤ κ := by
      have hlt : #(Iio ξ) < Order.succ κ := by
        have h1 := Cardinal.mk_Iio_lt ξ
          (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
        rwa [Cardinal.mk_ord_toType] at h1
      exact Order.le_of_lt_succ hlt
    refine (Cardinal.mk_iUnion_le_sum_mk).trans ?_
    refine (Cardinal.sum_le_mk_mul_iSup _).trans ?_
    have hsup : (⨆ ζ : Iio ξ, #(hmChain f S enumS hnoMax ζ.1)) ≤ κ :=
      ciSup_le' fun ζ ↦ IH ζ.1 ζ.2
    exact (mul_le_mul' hIio hsup).trans_eq (Cardinal.mul_eq_self hκ)

private lemma hmChain_limit_of_cof_eq {X : Type u} {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (f : X → Set X) (S : Set X) (enumS : (Order.succ κ).ord.ToType → X)
    (hnoMax : NoMaxOrder (Order.succ κ).ord.ToType)
    {δ : (Order.succ κ).ord.ToType} (hδ : Order.cof (Iio δ) = κ) :
    hmChain f S enumS hnoMax δ = ⋃ ζ : Iio δ, hmChain f S enumS hnoMax ζ.1 := by
  refine hmChain_eq_limit f S enumS hnoMax ?_
  rintro ⟨ζ, rfl⟩
  have htop : IsTop (⟨ζ, Order.lt_succ_of_not_isMax (not_isMax ζ)⟩ : Iio (Order.succ ζ)) :=
    fun ⟨x, hx⟩ ↦ Subtype.mk_le_mk.mpr (Order.le_of_lt_succ hx)
  have h1 : Order.cof (Iio (Order.succ ζ)) = 1 :=
    Order.cof_eq_one_iff.mpr ⟨⟨ζ, Order.lt_succ_of_not_isMax (not_isMax ζ)⟩, htop⟩
  rw [hδ] at h1
  exact (Cardinal.one_lt_aleph0.trans_le hκ.aleph0_le).ne' h1

private lemma mk_Iio_toType_lt {μ : Cardinal.{u}} (x : μ.ord.ToType) : #(Iio x) < μ := by
  have h1 := Cardinal.mk_Iio_lt x (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
  rwa [Cardinal.mk_ord_toType] at h1

private lemma hm_pressing_down {X : Type u} {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {f : X → Set X} {E S : κ.ord.ToType → Set X} (hSE : ∀ α, S α ⊆ E α)
    (hf_card : ∀ x α, #(f x ∩ E α : Set X) < κ)
    {U : Set X} {enumS : (Order.succ κ).ord.ToType → X}
    (hnoMax : NoMaxOrder (Order.succ κ).ord.ToType)
    (hRegOrd : IsRegularCardinalOrder (Order.succ κ).ord.ToType)
    (hStat : IsStationary {δ : (Order.succ κ).ord.ToType | Order.cof (Iio δ) = κ})
    (z : (Order.succ κ).ord.ToType → κ.ord.ToType → X) :
    ∃ γ₀ : κ.ord.ToType → (Order.succ κ).ord.ToType,
      ∃ T : κ.ord.ToType → Set (Order.succ κ).ord.ToType,
        (∀ α, IsStationary (T α)) ∧
        (∀ α, ∀ δ ∈ T α,
          f (z δ α) ∩ hmChain f U enumS hnoMax δ ∩ (⋃ β : Iio α, S β.1) ⊆
            hmChain f U enumS hnoMax (γ₀ α)) := by
  classical
  let μ : Cardinal.{u} := Order.succ κ
  let M : μ.ord.ToType → Set X := hmChain f U enumS hnoMax
  have hM_mono : Monotone M := hmChain_mono f U enumS hnoMax
  let Stat : Set μ.ord.ToType := {δ : μ.ord.ToType | Order.cof (Iio δ) = κ}
  have hμ_cof_ne : Order.cof μ.ord.ToType ≠ ℵ₀ := by
    rw [Order.cof_eq_cardinalMk, Cardinal.mk_ord_toType]
    exact (hκ.aleph0_le.trans_lt (Order.lt_succ κ)).ne'
  have hγ_ex : ∀ (α : κ.ord.ToType) (δ : μ.ord.ToType),
      ∃ γ : μ.ord.ToType, δ ∈ Stat →
        γ < δ ∧ f (z δ α) ∩ M δ ∩ (⋃ β : Iio α, S β.1) ⊆ M γ := by
    intro α δ
    by_cases hδ : δ ∈ Stat
    · have hMδ : M δ = ⋃ ζ : Iio δ, M ζ.1 :=
        hmChain_limit_of_cof_eq hκ f U enumS hnoMax hδ
      let B : Set X := f (z δ α) ∩ M δ ∩ (⋃ β : Iio α, S β.1)
      have hB_card : #B < κ := by
        have hBsub : B ⊆ ⋃ β : Iio α, f (z δ α) ∩ E β.1 := by
          rintro y ⟨⟨hyf, _⟩, hyU⟩
          obtain ⟨β, hβ⟩ := mem_iUnion.mp hyU
          exact mem_iUnion.mpr ⟨β, hyf, hSE β.1 hβ⟩
        refine (Cardinal.mk_le_mk_of_subset hBsub).trans_lt ?_
        rw [Cardinal.card_iUnion_lt_iff_forall_of_isRegular hκ (mk_Iio_toType_lt α)]
        exact fun β ↦ hf_card (z δ α) β.1
      have hidx_ex : ∀ y : B, ∃ ζ : Iio δ, y.1 ∈ M ζ.1 := fun y ↦ by
        have hyM : y.1 ∈ M δ := y.2.1.2
        rw [hMδ] at hyM
        exact mem_iUnion.mp hyM
      choose idx hidx using hidx_ex
      have hncof : ¬ IsCofinal (range idx) := fun hcof ↦ by
        have hle : Order.cof (Iio δ) ≤ #(range idx) := Order.cof_le hcof
        rw [show Order.cof (Iio δ) = κ from hδ] at hle
        exact (hle.trans Cardinal.mk_range_le).not_gt hB_card
      obtain ⟨γ, hγ⟩ := not_isCofinal_iff.mp hncof
      refine ⟨γ.1, fun _ ↦ ⟨γ.2, fun y hyB ↦ ?_⟩⟩
      exact hM_mono (hγ (idx ⟨y, hyB⟩) (mem_range_self _)).le (hidx ⟨y, hyB⟩)
    · exact ⟨δ, fun hcontra ↦ False.elim (hδ hcontra)⟩
  choose γf hγf using hγ_ex
  have hfodor : ∀ α : κ.ord.ToType,
      ∃ γ₀ : μ.ord.ToType, IsStationary (Stat ∩ (γf α) ⁻¹' {γ₀}) := fun α ↦
    exists_isStationary_preimage_singleton hμ_cof_ne hStat (fun δ hδ ↦ (hγf α δ hδ).1)
  choose γ₀ hTstat using hfodor
  refine ⟨γ₀, fun α ↦ Stat ∩ (γf α) ⁻¹' {γ₀ α}, hTstat, fun α δ hδ ↦ ?_⟩
  rw [← (hδ.2 : γf α δ = γ₀ α)]
  exact (hγf α δ hδ.1).2

/-- **Hajnal–Máté Free Transversal Lemma** (subset-of-union form): if `κ` is a regular cardinal,
`E : κ.ord.ToType → Set X` satisfies `κ < #(E α)` for every `α`, and `f : X → Set X` is an
irreflexive set mapping (`∀ x, x ∉ f x`) with `#(f x ∩ E α) < κ` for all `x` and `α`, then there
exists an `f`-free subset `H ⊆ ⋃ α, E α` with `#H ≤ κ` such that `(H ∩ E α).Nonempty` for every
`α : κ.ord.ToType`. -/
theorem exists_isFreeFor_transversal_subset_iUnion {X : Type u} {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (E : κ.ord.ToType → Set X) (hE : ∀ α, κ < #(E α))
    {f : X → Set X} (hf_irr : ∀ x, x ∉ f x)
    (hf_card : ∀ x α, #(f x ∩ E α : Set X) < κ) :
    ∃ H : Set X, H ⊆ ⋃ α, E α ∧ #H ≤ κ ∧ IsFreeFor f H ∧ ∀ α, (H ∩ E α).Nonempty := by
  classical
  let μ : Cardinal.{u} := Order.succ κ
  have hμ_reg : μ.IsRegular := Cardinal.isRegular_succ hκ.aleph0_le
  have hκ_lt_μ : κ < μ := Order.lt_succ κ
  have hμ_inf : ℵ₀ ≤ μ := hκ.aleph0_le.trans hκ_lt_μ.le
  have hRegOrd : IsRegularCardinalOrder μ.ord.ToType := isRegularCardinalOrder_ord_toType hμ_reg
  have hnoMax : NoMaxOrder μ.ord.ToType := Cardinal.noMaxOrder hμ_inf
  have : Nonempty μ.ord.ToType :=
    Cardinal.mk_ne_zero_iff.mp ((Cardinal.mk_ord_toType μ).symm ▸ hμ_reg.pos.ne')
  choose S hSE hScard using fun α : κ.ord.ToType ↦
    Cardinal.le_mk_iff_exists_subset.mp (Order.succ_le_of_lt (hE α))
  let U : Set X := ⋃ α : κ.ord.ToType, S α
  have hU_card : #U = μ := by
    apply le_antisymm
    · refine (Cardinal.mk_iUnion_le _).trans ?_
      rw [Cardinal.mk_ord_toType]
      exact (mul_le_mul' hκ_lt_μ.le (ciSup_le' fun α ↦ (hScard α).le)).trans_eq
        (Cardinal.mul_eq_self hμ_inf)
    · have hκ_ne : Nonempty κ.ord.ToType :=
        Cardinal.mk_ne_zero_iff.mp ((Cardinal.mk_ord_toType κ).symm ▸ hκ.pos.ne')
      exact (hScard hκ_ne.some).symm.le.trans (Cardinal.mk_le_mk_of_subset (subset_iUnion S _))
  let eU : μ.ord.ToType ≃ U :=
    (Cardinal.eq.mp (by rw [Cardinal.mk_ord_toType, hU_card] : #μ.ord.ToType = #U)).some
  let enumS : μ.ord.ToType → X := fun ξ ↦ (eU ξ).1
  have henumS_mem : ∀ ξ, enumS ξ ∈ U := fun ξ ↦ (eU ξ).2
  have hfU_card : ∀ z : X, #((f z ∩ U : Set X)) ≤ κ := fun z ↦ by
    have hsub : f z ∩ U ⊆ ⋃ α : κ.ord.ToType, f z ∩ E α :=
      fun _ ⟨hyf, hyU⟩ ↦ let ⟨α, hα⟩ := mem_iUnion.mp hyU; mem_iUnion.mpr ⟨α, hyf, hSE α hα⟩
    refine (Cardinal.mk_le_mk_of_subset hsub).trans ((Cardinal.mk_iUnion_le _).trans ?_)
    rw [Cardinal.mk_ord_toType]
    exact (mul_le_mul' le_rfl (ciSup_le' fun α ↦ (hf_card z α).le)).trans_eq
      (Cardinal.mul_eq_self hκ.aleph0_le)
  let M : μ.ord.ToType → Set X := hmChain f U enumS hnoMax
  have hM_mono : Monotone M := hmChain_mono f U enumS hnoMax
  have hM_card : ∀ ξ, #(M ξ) ≤ κ :=
    hmChain_card_le hκ.aleph0_le f U enumS henumS_mem (fun x _ ↦ hfU_card x) hnoMax
  have hM_cover : ∀ x ∈ U, ∃ ξ, x ∈ M ξ := fun x hx ↦
    ⟨Order.succ (eU.symm ⟨x, hx⟩), by
      rw [show M (Order.succ _) = _ from hmChain_eq_succ f U enumS hnoMax _]
      exact subset_fClosure f U _
        (Or.inr (congrArg Subtype.val (eU.apply_symm_apply ⟨x, hx⟩)).symm)⟩
  have hM_succ_closed : ∀ ξ x, x ∈ M ξ → f x ∩ U ⊆ M (Order.succ ξ) := fun ξ x hx ↦ by
    rw [show M (Order.succ ξ) = _ from hmChain_eq_succ f U enumS hnoMax ξ]
    exact fClosure_closed f U _ (subset_fClosure f U _ (Or.inl hx))
  have hStat : IsStationary {δ : μ.ord.ToType | Order.cof (Iio δ) = κ} :=
    isStationary_cof_Iio_eq_of_isRegular hκ (by rw [Cardinal.mk_ord_toType]; exact hκ_lt_μ)
  have hz_ex : ∀ (δ : μ.ord.ToType) (α : κ.ord.ToType), ∃ x ∈ S α, x ∉ M δ := fun δ α ↦ by
    by_contra! hsub
    exact ((hScard α).symm.le.trans ((Cardinal.mk_le_mk_of_subset hsub).trans (hM_card δ))).not_gt
      hκ_lt_μ
  choose z hzS hzM using hz_ex
  obtain ⟨γ₀, T, hTstat, hTpress⟩ :=
    hm_pressing_down hκ hSE hf_card hnoMax hRegOrd hStat z
  obtain ⟨γStar, hγStar⟩ := exists_upper_bound_of_lt_cof
    (by rw [Cardinal.mk_ord_toType, Cardinal.mk_ord_toType]; exact hκ_lt_μ) γ₀
  choose η hη using (fun x : X ↦ if hx : x ∈ U then
      let ⟨ξ, hξ⟩ := hM_cover x hx; ⟨ξ, fun _ ↦ hξ⟩
    else ⟨γStar, fun h ↦ False.elim (hx h)⟩ : ∀ x : X, ∃ ξ : μ.ord.ToType, x ∈ U → x ∈ M ξ)
  have hstep_ex : ∀ (α : κ.ord.ToType) (prev : Iio α → μ.ord.ToType),
      ∃ δ ∈ T α, γStar < δ ∧ ∀ β : Iio α, Order.succ (η (z (prev β) β.1)) < δ := fun α prev ↦ by
    have hIioα : #(Iio α) < #μ.ord.ToType := by
      rw [Cardinal.mk_ord_toType]; exact (mk_Iio_toType_lt α).trans hκ_lt_μ
    obtain ⟨b, hb⟩ := exists_upper_bound_of_lt_cof hIioα
      (fun β : Iio α ↦ Order.succ (η (z (prev β) β.1)))
    obtain ⟨δ, hδT, hδgt⟩ := exists_mem_stationary_gt (hTstat α) (max γStar b)
    exact ⟨δ, hδT, (le_max_left γStar b).trans_lt hδgt,
      fun β ↦ (hb β).trans ((le_max_right γStar b).trans_lt hδgt)⟩
  let δseq : κ.ord.ToType → μ.ord.ToType :=
    WellFoundedLT.fix fun α recVal ↦ (hstep_ex α fun β ↦ recVal β.1 β.2).choose
  have hδseq_spec : ∀ α : κ.ord.ToType,
      δseq α ∈ T α ∧ γStar < δseq α ∧
      ∀ β : κ.ord.ToType, β < α → Order.succ (η (z (δseq β) β)) < δseq α := fun α ↦ by
    have hspec := (hstep_ex α fun β ↦ δseq β.1).choose_spec
    have heq : δseq α = (hstep_ex α fun β ↦ δseq β.1).choose := by
      conv_lhs => unfold δseq
      rw [WellFoundedLT.fix_eq]
    rw [← heq] at hspec
    exact ⟨hspec.1, hspec.2.1, fun β hβα ↦ hspec.2.2 ⟨β, hβα⟩⟩
  let xseq : κ.ord.ToType → X := fun α ↦ z (δseq α) α
  have hxseq_U : ∀ α, xseq α ∈ U := fun α ↦ mem_iUnion.mpr ⟨α, hzS (δseq α) α⟩
  have hxseq_M : ∀ α, xseq α ∈ M (η (xseq α)) := fun α ↦ hη (xseq α) (hxseq_U α)
  refine ⟨range xseq, ?_, Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType κ),
    isFreeFor_iff.mpr ?_, fun α ↦ ⟨xseq α, mem_range_self α, hSE α (hzS (δseq α) α)⟩⟩
  · rintro _ ⟨α, rfl⟩; exact mem_iUnion.mpr ⟨α, hSE α (hzS (δseq α) α)⟩
  · rintro _ ⟨β, rfl⟩ _ ⟨α, rfl⟩ hmem
    rcases lt_trichotomy β α with hlt | rfl | hgt
    · exact hzM (δseq α) α (hM_mono ((hδseq_spec α).2.2 β hlt).le
        (hM_succ_closed (η (xseq β)) (xseq β) (hxseq_M β) ⟨hmem, hxseq_U α⟩))
    · exact hf_irr (xseq β) hmem
    · have hα_in_Mβ : xseq α ∈ M (δseq β) :=
        hM_mono ((Order.lt_succ_of_not_isMax (not_isMax _)).le.trans
          ((hδseq_spec β).2.2 α hgt).le) (hxseq_M α)
      have hα_in_Mγ : xseq α ∈ M (γ₀ β) :=
        hTpress β (δseq β) (hδseq_spec β).1 ⟨⟨hmem, hα_in_Mβ⟩, mem_iUnion.mpr ⟨⟨α, hgt⟩, hzS _ α⟩⟩
      exact hzM (δseq α) α (hM_mono ((hγStar β).trans (hδseq_spec α).2.1).le hα_in_Mγ)

/-- **Hajnal–Máté Free Transversal Lemma**: if `κ` is a regular cardinal,
`E : κ.ord.ToType → Set X` satisfies `κ < #(E α)` for every `α`, and `f : X → Set X` satisfies
`∀ x, x ∉ f x` and `#(f x ∩ E α) < κ` for all `x` and `α`, then there exists an `f`-free
transversal `H : Set X` meeting every `E α`. -/
theorem exists_isFreeFor_transversal_of_isRegular {X : Type u} {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (E : κ.ord.ToType → Set X) (hE : ∀ α, κ < #(E α))
    {f : X → Set X} (hf_irr : ∀ x, x ∉ f x)
    (hf_card : ∀ x α, #(f x ∩ E α : Set X) < κ) :
    ∃ H : Set X, IsFreeFor f H ∧ ∀ α, (H ∩ E α).Nonempty := by
  obtain ⟨H, -, -, hfree, hmeet⟩ :=
    exists_isFreeFor_transversal_subset_iUnion hκ E hE hf_irr hf_card
  exact ⟨H, hfree, hmeet⟩

end HajnalMate

end Set

/-! ### Negative pair–triangle relations from guessing families and local GCH -/

namespace Cardinal

section NegativePairTriangle

private lemma exists_cofinal_cardinal_seq_of_isSingular {lam : Cardinal.{u}}
    (hlam : lam.IsSingular) :
    ∃ κseq : lam.ord.cof.ord.ToType → Cardinal.{u},
      (∀ i, ℵ₀ ≤ κseq i ∧ κseq i < lam) ∧
      ∀ μ < lam, ∃ i, μ ≤ κseq i := by
  have hlam_inf : ℵ₀ ≤ lam := hlam.aleph0_le
  have : NoMaxOrder lam.ord.ToType := Cardinal.noMaxOrder hlam_inf
  obtain ⟨C, hC_cof, hC_type⟩ := Ordinal.exists_ord_cof_eq lam.ord.ToType
  have hC_card : #C = lam.ord.cof := by
    rw [← Ordinal.card_type (· < · : C → C → Prop), hC_type, Ordinal.cof_toType, Cardinal.card_ord]
  have heq : #lam.ord.cof.ord.ToType = #C := by rw [mk_ord_toType, hC_card]
  let e : lam.ord.cof.ord.ToType ≃ C := (Cardinal.eq.mp heq).some
  let κseq : lam.ord.cof.ord.ToType → Cardinal.{u} :=
    fun i ↦ max ℵ₀ #(Iio (e i).1)
  refine ⟨κseq, fun i ↦ ⟨le_max_left _ _, max_lt ?_ ?_⟩, fun μ hμ ↦ ?_⟩
  · exact hlam.aleph0_le.lt_of_ne (fun h ↦ not_isSingular_aleph0 (h ▸ hlam))
  · have h1 := Cardinal.mk_Iio_lt (e i).1
      (by rw [mk_ord_toType, Ordinal.type_toType])
    rwa [mk_ord_toType] at h1
  · have hord : μ.ord < Ordinal.type (· < · : lam.ord.ToType → lam.ord.ToType → Prop) := by
      rw [Ordinal.type_toType]
      exact ord_lt_ord.mpr hμ
    obtain ⟨a, ha⟩ := Ordinal.typein_surj (· < · : lam.ord.ToType → lam.ord.ToType → Prop) hord
    obtain ⟨c, hcC, hac⟩ := hC_cof a
    refine ⟨e.symm ⟨c, hcC⟩, ?_⟩
    have hμeq : μ = #(Iio a) := by
      rw [← card_ord μ, ← ha, Ordinal.card_typein]
      rfl
    have heval : (e (e.symm ⟨c, hcC⟩)).1 = c := congrArg Subtype.val (e.apply_symm_apply ⟨c, hcC⟩)
    refine le_trans ?_ (le_max_right ℵ₀ _)
    rw [heval, hμeq]
    exact mk_le_mk_of_subset fun x hx ↦ lt_of_lt_of_le hx hac

private lemma exists_free_transversal_family_le {X : Type u} {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) {ι : Type u} (hι : #ι ≤ κ) (E : ι → Set X) (hE : ∀ i, Order.succ κ < #(E i))
    {f : X → Set X} (hf_irr : ∀ x, x ∉ f x) (hf_card : ∀ x, #(f x) ≤ κ) :
    ∃ H : Set X, H ⊆ ⋃ i, E i ∧ #H ≤ κ ∧ Set.IsFreeFor f H ∧ ∀ i, (H ∩ E i).Nonempty := by
  classical
  by_cases hι_ne : Nonempty ι
  · let κ' : Cardinal.{u} := Order.succ κ
    have hκ'_reg : κ'.IsRegular := isRegular_succ hκ
    have hle : #ι ≤ #κ'.ord.ToType := by
      rw [mk_ord_toType]
      exact hι.trans (Order.le_succ κ)
    obtain ⟨emb⟩ := (Cardinal.le_def ι κ'.ord.ToType).mp hle
    have hκ'_ne : Nonempty κ'.ord.ToType :=
      mk_ne_zero_iff.mp ((mk_ord_toType κ').symm ▸ hκ'_reg.pos.ne')
    let i₀ : ι := hι_ne.some
    let E' : κ'.ord.ToType → Set X := fun α ↦
      if h : ∃ i : ι, emb i = α then E h.choose else E i₀
    have hE' : ∀ α, κ' < #(E' α) := fun α ↦ by
      dsimp only [E']
      split_ifs with h
      · exact hE h.choose
      · exact hE i₀
    have hf_card' : ∀ x α, #((f x ∩ E' α : Set X)) < κ' := fun x α ↦
      (mk_le_mk_of_subset inter_subset_left).trans_lt (Order.lt_succ_iff.mpr (hf_card x))
    obtain ⟨H₀, -, -, hH₀_free, hH₀_meet⟩ :=
      Set.exists_isFreeFor_transversal_subset_iUnion hκ'_reg E' hE' hf_irr hf_card'
    have hpick : ∀ i : ι, ∃ x ∈ H₀, x ∈ E i := fun i ↦ by
      obtain ⟨x, hxH₀, hxE'⟩ := hH₀_meet (emb i)
      have hex : ∃ j : ι, emb j = emb i := ⟨i, rfl⟩
      simp only [E', hex, ↓reduceDIte] at hxE'
      rw [emb.injective hex.choose_spec] at hxE'
      exact ⟨x, hxH₀, hxE'⟩
    choose g hgH₀ hgE using hpick
    refine ⟨range g, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact mem_iUnion.mpr ⟨i, hgE i⟩
    · exact mk_range_le.trans hι
    · exact hH₀_free.mono (by rintro _ ⟨i, rfl⟩; exact hgH₀ i)
    · intro i
      exact ⟨g i, mem_range_self i, hgE i⟩
  · refine ⟨∅, empty_subset _, by simp, Set.isFreeFor_iff.mpr (fun _ hx ↦ False.elim hx),
      fun i ↦ False.elim (hι_ne ⟨i⟩)⟩

private lemma exists_step_set_mapping {lam : Cardinal.{u}}
    (hlam : lam.IsSingular)
    (T : (Order.succ lam).ord.ToType → Set (Order.succ lam).ord.ToType)
    (hT_card : ∀ η, #(T η) = lam)
    (κseq : lam.ord.cof.ord.ToType → Cardinal.{u})
    (hκseq : ∀ i, ℵ₀ ≤ κseq i ∧ κseq i < lam)
    (hκcof : ∀ μ < lam, ∃ i, μ ≤ κseq i)
    (α : (Order.succ lam).ord.ToType)
    (prev : Iio α → lam.ord.cof.ord.ToType → Set (Order.succ lam).ord.ToType)
    (hprev_sub : ∀ (γ : Iio α) i, prev γ i ⊆ Iio γ.1)
    (hprev_card : ∀ (γ : Iio α) i, #(prev γ i) ≤ κseq i) :
    ∃ F : lam.ord.cof.ord.ToType → Set (Order.succ lam).ord.ToType,
      (∀ i, F i ⊆ Iio α) ∧
      (∀ i, #(F i) ≤ κseq i) ∧
      (∀ i, ∀ β ∈ F i, ∀ γ ∈ F i, ∀ hβα : β < α, γ ∉ prev ⟨β, hβα⟩ i) ∧
      (∀ η : (Order.succ lam).ord.ToType, η < α → T η ⊆ Iio α →
        ∃ i : lam.ord.cof.ord.ToType, (F i ∩ T η).Nonempty) := by
  classical
  -- Partition S_α = {η < α | T η ⊆ Iio α} into pieces of size ≤ κseq i
  let Sα : Set (Order.succ lam).ord.ToType :=
    {η : (Order.succ lam).ord.ToType | η < α ∧ T η ⊆ Iio α}
  have hSα_card : #Sα ≤ lam := by
    have hsub : Sα ⊆ Iio α := fun _ h ↦ h.1
    have hlt : #(Iio α) < Order.succ lam := by
      have h1 := Cardinal.mk_Iio_lt α (by rw [mk_ord_toType, Ordinal.type_toType])
      rwa [mk_ord_toType] at h1
    exact (mk_le_mk_of_subset hsub).trans (Order.le_of_lt_succ hlt)
  -- Assign each η ∈ Sα an index i : lam.ord.cof.ord.ToType so that each fiber has size ≤ κseq i
  have hpart : ∃ p : Sα → lam.ord.cof.ord.ToType, ∀ i, #(p ⁻¹' {i}) ≤ κseq i := by
    have hle : #Sα ≤ #lam.ord.ToType := by rw [mk_ord_toType]; exact hSα_card
    obtain ⟨emb⟩ := (Cardinal.le_def Sα lam.ord.ToType).mp hle
    have ha_ex : ∀ i : lam.ord.cof.ord.ToType, ∃ a : lam.ord.ToType, #(Iio a) = κseq i := fun i ↦ by
      have hord : (κseq i).ord < Ordinal.type (· < · : lam.ord.ToType → lam.ord.ToType → Prop) := by
        rw [Ordinal.type_toType]
        exact ord_lt_ord.mpr (hκseq i).2
      obtain ⟨a, ha⟩ := Ordinal.typein_surj (· < · : lam.ord.ToType → lam.ord.ToType → Prop) hord
      refine ⟨a, ?_⟩
      rw [← card_ord (κseq i), ← ha, Ordinal.card_typein]
      rfl
    choose a ha using ha_ex
    have hcov : ∀ y : lam.ord.ToType, ∃ i : lam.ord.cof.ord.ToType, y < a i := fun y ↦ by
      have hlt : #(Iio y) < lam := by
        have h1 := Cardinal.mk_Iio_lt y (by rw [mk_ord_toType, Ordinal.type_toType])
        rwa [mk_ord_toType] at h1
      obtain ⟨i, hi⟩ := hκcof (Order.succ #(Iio y)) (hlam.isSuccLimit.succ_lt hlt)
      refine ⟨i, ?_⟩
      by_contra! hle'
      have hsub2 : Iio (a i) ⊆ Iio y := fun z hz ↦ lt_of_lt_of_le hz hle'
      have hle2 : #(Iio (a i)) ≤ #(Iio y) := mk_le_mk_of_subset hsub2
      rw [ha i] at hle2
      exact (Order.lt_succ #(Iio y)).not_ge (hi.trans hle2)
    choose idx hidx using hcov
    let p : Sα → lam.ord.cof.ord.ToType := fun x ↦ idx (emb x)
    refine ⟨p, fun i ↦ ?_⟩
    have hinj : Injective (fun x : p ⁻¹' {i} ↦
        (⟨emb x.1, by
          have hpx : idx (emb x.1) = i := x.2
          have hlt := hidx (emb x.1)
          rw [hpx] at hlt
          exact hlt⟩ : Iio (a i))) := fun x₁ x₂ h ↦
      Subtype.ext (emb.injective (Subtype.mk.inj h))
    exact (mk_le_of_injective hinj).trans (ha i).le
  obtain ⟨p, hp⟩ := hpart
  -- For each i, apply exists_free_transversal_family_le to the fiber p ⁻¹' {i}
  have hFi_ex : ∀ i : lam.ord.cof.ord.ToType,
      ∃ H : Set (Order.succ lam).ord.ToType,
        H ⊆ Iio α ∧ #H ≤ κseq i ∧
        (∀ β ∈ H, ∀ γ ∈ H, ∀ hβα : β < α, γ ∉ prev ⟨β, hβα⟩ i) ∧
        ∀ x : p ⁻¹' {i}, (H ∩ T x.1.1).Nonempty := by
    intro i
    let f : (Order.succ lam).ord.ToType → Set (Order.succ lam).ord.ToType := fun β ↦
      if hβα : β < α then prev ⟨β, hβα⟩ i else ∅
    have hf_irr : ∀ β, β ∉ f β := fun β hmem ↦ by
      dsimp only [f] at hmem
      split_ifs at hmem with hβα
      · exact lt_irrefl β (hprev_sub ⟨β, hβα⟩ i hmem)
      · exact hmem
    have hf_card : ∀ β, #(f β) ≤ κseq i := fun β ↦ by
      dsimp only [f]
      split_ifs with hβα
      · exact hprev_card ⟨β, hβα⟩ i
      · simp
    have hE : ∀ x : p ⁻¹' {i}, Order.succ (κseq i) < #(T x.1.1) := fun x ↦ by
      rw [hT_card x.1.1]
      exact hlam.isSuccLimit.succ_lt (hκseq i).2
    obtain ⟨H, hHsub, hHcard, hHfree, hHmeet⟩ :=
      exists_free_transversal_family_le (hκseq i).1 (hp i) (fun x : p ⁻¹' {i} ↦ T x.1.1)
        hE hf_irr hf_card
    refine ⟨H, hHsub.trans (iUnion_subset fun x ↦ x.1.2.2), hHcard, ?_, hHmeet⟩
    intro β hβ γ hγ hβα hmem
    have hmem' : γ ∈ f β := by simp only [f, hβα, ↓reduceDIte]; exact hmem
    exact Set.isFreeFor_iff.mp hHfree hβ hγ hmem'
  choose F hFsub hFcard hFfree hFmeet using hFi_ex
  refine ⟨F, hFsub, hFcard, hFfree, fun η hηα hTsub ↦ ?_⟩
  let x : Sα := ⟨η, hηα, hTsub⟩
  exact ⟨p x, hFmeet (p x) ⟨x, rfl⟩⟩

private noncomputable def stickStep {lam : Cardinal.{u}}
    (hlam : lam.IsSingular)
    (T : (Order.succ lam).ord.ToType → Set (Order.succ lam).ord.ToType)
    (hT_card : ∀ η, #(T η) = lam)
    (κseq : lam.ord.cof.ord.ToType → Cardinal.{u})
    (hκseq : ∀ i, ℵ₀ ≤ κseq i ∧ κseq i < lam)
    (hκcof : ∀ μ < lam, ∃ i, μ ≤ κseq i)
    (α : (Order.succ lam).ord.ToType)
    (recVal : ∀ γ : (Order.succ lam).ord.ToType, γ < α →
      {F : lam.ord.cof.ord.ToType → Set (Order.succ lam).ord.ToType //
        (∀ i, F i ⊆ Iio γ) ∧ (∀ i, #(F i) ≤ κseq i)}) :
    {F : lam.ord.cof.ord.ToType → Set (Order.succ lam).ord.ToType //
      (∀ i, F i ⊆ Iio α) ∧ (∀ i, #(F i) ≤ κseq i)} :=
  let hex := exists_step_set_mapping hlam T hT_card κseq hκseq hκcof α
    (fun γ ↦ (recVal γ.1 γ.2).1)
    (fun γ i ↦ (recVal γ.1 γ.2).2.1 i)
    (fun γ i ↦ (recVal γ.1 γ.2).2.2 i)
  ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.1⟩

private noncomputable def stickSetMappings {lam : Cardinal.{u}}
    (hlam : lam.IsSingular)
    (T : (Order.succ lam).ord.ToType → Set (Order.succ lam).ord.ToType)
    (hT_card : ∀ η, #(T η) = lam)
    (κseq : lam.ord.cof.ord.ToType → Cardinal.{u})
    (hκseq : ∀ i, ℵ₀ ≤ κseq i ∧ κseq i < lam)
    (hκcof : ∀ μ < lam, ∃ i, μ ≤ κseq i) :
    (α : (Order.succ lam).ord.ToType) →
      {F : lam.ord.cof.ord.ToType → Set (Order.succ lam).ord.ToType //
        (∀ i, F i ⊆ Iio α) ∧ (∀ i, #(F i) ≤ κseq i)} :=
  WellFoundedLT.fix (stickStep hlam T hT_card κseq hκseq hκcof)

private lemma stickSetMappings_spec {lam : Cardinal.{u}}
    (hlam : lam.IsSingular)
    (T : (Order.succ lam).ord.ToType → Set (Order.succ lam).ord.ToType)
    (hT_card : ∀ η, #(T η) = lam)
    (κseq : lam.ord.cof.ord.ToType → Cardinal.{u})
    (hκseq : ∀ i, ℵ₀ ≤ κseq i ∧ κseq i < lam)
    (hκcof : ∀ μ < lam, ∃ i, μ ≤ κseq i)
    (α : (Order.succ lam).ord.ToType) :
    let F := fun β ↦ (stickSetMappings hlam T hT_card κseq hκseq hκcof β).1
    (∀ i, F α i ⊆ Iio α) ∧
    (∀ i, #(F α i) ≤ κseq i) ∧
    (∀ i, ∀ β ∈ F α i, ∀ γ ∈ F α i, β < α → γ ∉ F β i) ∧
    (∀ η : (Order.succ lam).ord.ToType, η < α → T η ⊆ Iio α →
      ∃ i : lam.ord.cof.ord.ToType, (F α i ∩ T η).Nonempty) := by
  intro F
  let hex := exists_step_set_mapping hlam T hT_card κseq hκseq hκcof α
    (fun γ ↦ (stickSetMappings hlam T hT_card κseq hκseq hκcof γ.1).1)
    (fun γ i ↦ (stickSetMappings hlam T hT_card κseq hκseq hκcof γ.1).2.1 i)
    (fun γ i ↦ (stickSetMappings hlam T hT_card κseq hκseq hκcof γ.1).2.2 i)
  have hfix : stickSetMappings hlam T hT_card κseq hκseq hκcof α =
      stickStep hlam T hT_card κseq hκseq hκcof α
        (fun γ _ ↦ stickSetMappings hlam T hT_card κseq hκseq hκcof γ) :=
    WellFoundedLT.fix_eq _ α
  have heq : F α = hex.choose := congrArg Subtype.val hfix
  rw [heq]
  exact ⟨hex.choose_spec.1, hex.choose_spec.2.1,
    fun i β hβ γ hγ hβα ↦ hex.choose_spec.2.2.1 i β hβ γ hγ hβα,
    hex.choose_spec.2.2.2⟩

private lemma exists_bound_of_card_lt_of_isRegular {μ : Cardinal.{u}} (hμ : μ.IsRegular)
    {S : Set μ.ord.ToType} (hS : #S < μ) : ∃ b : μ.ord.ToType, S ⊆ Iio b := by
  have : IsRegularCardinalOrder μ.ord.ToType := ⟨by
    rw [Ordinal.type_toType, ← Ordinal.cof_type μ.ord.ToType, Ordinal.type_toType, hμ.cof_ord]⟩
  by_contra! hncof
  have hcof : IsCofinal S := fun x ↦ by
    have hnot := hncof x
    rw [Set.not_subset] at hnot
    obtain ⟨y, hyS, hynot⟩ := hnot
    exact ⟨y, hyS, le_of_not_gt hynot⟩
  have hle : μ ≤ #S :=
    (mk_ord_toType μ).symm.le.trans
      ((Order.cof_eq_cardinalMk (α := μ.ord.ToType)).symm.le.trans (Order.cof_le hcof))
  exact hS.not_ge hle

/-- **Negative pair–triangle relation from a stick-type guessing family**: if `lam` is a singular
cardinal and `T : (Order.succ lam).ord.ToType → Set (Order.succ lam).ord.ToType` is a family of
size-`lam` subsets such that every size-`Order.succ lam` subset `A` contains some `T η`, then
`¬ PairTriangleArrow (Order.succ lam) (Order.succ lam) lam.ord.cof`. -/
theorem not_pairTriangleArrow_succ_of_exists_guessing {lam : Cardinal.{u}}
    (hlam : lam.IsSingular)
    (T : (Order.succ lam).ord.ToType → Set (Order.succ lam).ord.ToType)
    (hT_card : ∀ η, #(T η) = lam)
    (hT_guess : ∀ A : Set (Order.succ lam).ord.ToType, #A = Order.succ lam → ∃ η, T η ⊆ A) :
    ¬ PairTriangleArrow (Order.succ lam) (Order.succ lam) lam.ord.cof := by
  classical
  let μ : Cardinal.{u} := Order.succ lam
  have hμ_reg : μ.IsRegular := isRegular_succ hlam.aleph0_le
  have : NoMaxOrder μ.ord.ToType := Cardinal.noMaxOrder (hlam.aleph0_le.trans (Order.le_succ lam))
  obtain ⟨κseq, hκseq, hκcof⟩ := exists_cofinal_cardinal_seq_of_isSingular hlam
  let F : μ.ord.ToType → lam.ord.cof.ord.ToType → Set μ.ord.ToType :=
    fun α ↦ (stickSetMappings hlam T hT_card κseq hκseq hκcof α).1
  have hF_spec := stickSetMappings_spec hlam T hT_card κseq hκseq hκcof
  let c : ∀ {α β : μ.ord.ToType}, α < β → Option lam.ord.cof.ord.ToType := fun {α β} _ ↦
    if h : ∃ i : lam.ord.cof.ord.ToType, α ∈ F β i then some h.choose else none
  have hc_mem : ∀ {α β : μ.ord.ToType} (hlt : α < β) {k : lam.ord.cof.ord.ToType},
      c hlt = some k → α ∈ F β k := by
    intro α β hlt k hc
    dsimp only [c] at hc
    split_ifs at hc with h
    have hk : h.choose = k := Option.some.inj hc
    exact hk ▸ h.choose_spec
  refine not_pairTriangleArrow_of_coloring_lt (C := lam.ord.cof.ord.ToType)
    (by rw [mk_ord_toType]) c ?_ ?_
  · intro A hA
    obtain ⟨η, hTηA⟩ := hT_guess A hA
    obtain ⟨b, hb⟩ := exists_bound_of_card_lt_of_isRegular hμ_reg
      ((hT_card η).trans_lt (Order.lt_succ lam))
    have hAcof : IsCofinal A := by
      by_contra hncof
      obtain ⟨u, hu⟩ := not_isCofinal_iff.mp hncof
      have hle : #A ≤ #(Iio u) := mk_le_mk_of_subset fun x hx ↦ hu x hx
      have hlt : #(Iio u) < μ := by
        have h1 := Cardinal.mk_Iio_lt u (by rw [mk_ord_toType, Ordinal.type_toType])
        rwa [mk_ord_toType] at h1
      exact hlt.not_ge (hA.symm.le.trans hle)
    obtain ⟨u, hu⟩ := exists_gt (max η b)
    obtain ⟨ξ, hξA, huξ⟩ := hAcof u
    have hηξ : η < ξ := (le_max_left η b).trans_lt (hu.trans_le huξ)
    have hbξ : b < ξ := (le_max_right η b).trans_lt (hu.trans_le huξ)
    have hTη_Iio : T η ⊆ Iio ξ := hb.trans fun _ h ↦ h.trans hbξ
    obtain ⟨i, α, hαF, hαT⟩ := (hF_spec ξ).2.2.2 η hηξ hTη_Iio
    refine ⟨α, hTηA hαT, ξ, hξA, hTη_Iio hαT, ?_⟩
    have hex : ∃ j : lam.ord.cof.ord.ToType, α ∈ F ξ j := ⟨i, hαF⟩
    simp only [c, hex, ↓reduceDIte, ne_eq, reduceCtorEq, not_false_eq_true]
  · rintro α β δ h1 h2 k ⟨hc1, hc2, hc3⟩
    exact (hF_spec δ).2.2.1 k β (hc_mem h2 hc3) α (hc_mem (h1.trans h2) hc2) h2 (hc_mem h1 hc1)

/-- **Erdős–Hajnal–Rado Negative Partition Theorem**: for every singular cardinal `lam` satisfying
the local continuum equality `(2 : Cardinal.{u}) ^ lam = Order.succ lam`, we have
`¬ PairTriangleArrow (Order.succ lam) (Order.succ lam) lam.ord.cof`. -/
theorem not_pairTriangleArrow_succ_of_isSingular_of_two_power_eq {lam : Cardinal.{u}}
    (hlam : lam.IsSingular)
    (hgch : (2 : Cardinal.{u}) ^ lam = Order.succ lam) :
    ¬ PairTriangleArrow (Order.succ lam) (Order.succ lam) lam.ord.cof := by
  let μ : Cardinal.{u} := Order.succ lam
  have hμ_reg : μ.IsRegular := isRegular_succ hlam.aleph0_le
  have hμ_inf : ℵ₀ ≤ μ := hlam.aleph0_le.trans (Order.le_succ lam)
  have : IsRegularCardinalOrder μ.ord.ToType := ⟨by
    rw [Ordinal.type_toType, ← Ordinal.cof_type μ.ord.ToType, Ordinal.type_toType, hμ_reg.cof_ord]⟩
  let ℱ : Set (Set μ.ord.ToType) :=
    {S : Set μ.ord.ToType | #S = lam ∧ ∃ a : μ.ord.ToType, S ⊆ Iio a}
  have hℱ_card : #ℱ ≤ μ := by
    have hsub : ℱ ⊆ {S : Set μ.ord.ToType | ∃ a : μ.ord.ToType, S ⊆ Iio a} := fun _ h ↦ h.2
    refine (mk_le_mk_of_subset hsub).trans ?_
    rw [Cardinal.mk_bounded_subset_eq_two_powerlt (by rw [mk_ord_toType]; exact hμ_inf),
      mk_ord_toType, two_powerlt_succ, hgch]
  have hℱ_ne : Nonempty ℱ := by
    have hord : lam.ord < Ordinal.type (· < · : μ.ord.ToType → μ.ord.ToType → Prop) := by
      rw [Ordinal.type_toType]
      exact ord_lt_ord.mpr (Order.lt_succ lam)
    obtain ⟨a, ha⟩ := Ordinal.typein_surj (· < · : μ.ord.ToType → μ.ord.ToType → Prop) hord
    refine ⟨⟨Iio a, ?_, a, Subset.rfl⟩⟩
    rw [← card_ord lam, ← ha, Ordinal.card_typein]
    rfl
  have hle : #ℱ ≤ #μ.ord.ToType := by rw [mk_ord_toType]; exact hℱ_card
  have hsurj_ex : ∃ T : μ.ord.ToType → ℱ, Surjective T := by
    obtain ⟨emb⟩ := (Cardinal.le_def ℱ μ.ord.ToType).mp hle
    classical
    let g : μ.ord.ToType → ℱ := fun η ↦
      if h : ∃ x : ℱ, emb x = η then h.choose else hℱ_ne.some
    refine ⟨g, fun x ↦ ⟨emb x, ?_⟩⟩
    have hex : ∃ y : ℱ, emb y = emb x := ⟨x, rfl⟩
    simp only [g, hex, ↓reduceDIte]
    exact emb.injective hex.choose_spec
  obtain ⟨T₀, hT₀_surj⟩ := hsurj_ex
  refine not_pairTriangleArrow_succ_of_exists_guessing hlam (fun η ↦ (T₀ η).1)
    (fun η ↦ (T₀ η).2.1) ?_
  intro A hA
  obtain ⟨S, hSA, hScard⟩ := le_mk_iff_exists_subset.mp ((Order.le_succ lam).trans_eq hA.symm)
  obtain ⟨η, hη⟩ := hT₀_surj
    ⟨S, hScard, exists_bound_of_card_lt_of_isRegular hμ_reg (hScard.trans_lt (Order.lt_succ lam))⟩
  exact ⟨η, (congrArg Subtype.val hη).symm ▸ hSA⟩

end NegativePairTriangle

end Cardinal

end
