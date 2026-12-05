module

public import PaperLib.Order.Chain.SymmetricChain
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.UpperLower.CompleteLattice

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Minimal
import Mathlib.Tactic.Ring

/-!
# Dedekind Numbers and Hansel's Theorem

This module formalizes the Dedekind numbers `Order.dedekindNumber m`, their equivalent
characterizations via monotone Boolean functions, upper sets, and antichains of the Boolean lattice
`Finset (Fin m)`, exact small values and elementary lower bounds, Hansel's two-step chain-covering
lemma for the nested-hook symmetric chain decomposition of the Boolean cube, Hansel's upper bound
$M(m) \le 3^{\binom{m}{\lfloor m / 2 \rfloor}}$, and the resulting exponential product inequality
for $m \ge 4$:

1. **Monotone Boolean functions, upper sets, and finite antichains**:
   `Order.upperSetEquivOrderHomBool` and `Order.finsetAntichainEquivOrderHomBool` identify
   `UpperSet P`, `P →o Bool`, and `{A : Finset P // IsAntichain (· ≤ ·) (A : Set P)}` on any finite
   poset `P`.
2. **Dedekind numbers, recursive splitting, and exact small values**: `Order.dedekindNumber m`
   counts `Finset (Fin m) →o Bool` (equivalently `UpperSet (Finset (Fin m))`, antichains of
   `Finset (Fin m)`, and `(Fin m → Fin 2) →o Bool`). Splitting on `Fin.last m` yields the order
   isomorphism `Order.finsetSuccOrderHomIso` to monotone pairs `(f₀, f₁)` with `f₀ ≤ f₁`, giving
   `M(m + 1) ≤ M(m)^2` and the exact evaluations `M(0) = 2`, `M(1) = 3`, `M(2) = 6`, `M(3) = 20`.
3. **Elementary lower bounds**: middle-layer antichains together with `{∅}` yield the strict lower
   bound `2 ^ (m.choose (m / 2)) < dedekindNumber m` for `1 ≤ m`
   (`Order.two_pow_choose_half_lt_dedekindNumber`), while cardinality-threshold functions yield
   `m + 2 ≤ dedekindNumber m` (`Order.add_two_le_dedekindNumber`) and
   `2 ≤ dedekindNumber m - m` (`Order.two_le_dedekindNumber_sub`).
4. **Hansel's covering lemma, Hansel's theorem, and exponential bounds**: `Order.IsHanselDecomp`
   captures two-step rank covering by strictly shorter chains, preserved by the nested-hook Boolean
   step `Order.IsHanselDecomp.prod_fin_one` on `Order.booleanChainDecomp m`. Any finite poset
   admitting a Hansel symmetric chain decomposition `𝒞` satisfies
   `Fintype.card (α →o Bool) ≤ 3 ^ #𝒞`
   (`Order.IsSymmetricChainDecomp.card_orderHom_bool_le_three_pow`), yielding Hansel's theorem
   `dedekindNumber m ≤ 3 ^ (m.choose (m / 2))` (`Order.dedekindNumber_le_three_pow_choose_half`)
   and the strict inequality
   `N.choose m * dedekindNumber m ^ (N - m) < 2 ^ (2 * m.choose (m / 2) * (N - m))` for `4 ≤ m < N`
   (`Order.choose_mul_dedekindNumber_pow_lt_two_pow`), sharp at `m = 3`
   (`Order.not_choose_mul_dedekindNumber_pow_lt_two_pow_three`).

## Main declarations

- `Order.upperSetEquivOrderHomBool`, `Order.card_upperSet_eq_card_orderHom_bool`,
  `Order.finsetAntichainEquivOrderHomBool`, `Order.card_finsetAntichain_eq_card_orderHom_bool`.
- `Order.dedekindNumber`, `Order.dedekindNumber_eq_card_upperSet`,
  `Order.dedekindAntichainEquiv`, `Order.dedekindNumber_eq_card_antichain`,
  `Order.finsetOrderIsoChainProdTwo`, `Order.dedekindNumber_eq_card_chainProd_orderHom`,
  `Order.boolOrderHomOrderIso`, `Order.finsetSuccSplitOrderIso`, `Order.finsetSuccOrderHomIso`,
  `Order.dedekindNumber_succ_le_sq`, `Order.dedekindNumber_zero`, `Order.dedekindNumber_one`,
  `Order.dedekindNumber_two`, `Order.dedekindNumber_three`.
- `Order.two_pow_choose_half_lt_dedekindNumber`, `Order.add_two_le_dedekindNumber`,
  `Order.two_le_dedekindNumber_sub`.
- `Order.IsHanselDecomp`, `Order.IsHanselDecomp.prod_fin_one`,
  `Order.OrderIso.isHanselDecomp_map`, `Order.snocBoolCubeOrderIso`, `Order.booleanChainDecomp`,
  `Order.isSymmetricChainDecomp_booleanChainDecomp`, `Order.card_booleanChainDecomp`,
  `Order.isHanselDecomp_booleanChainDecomp`, `Order.exists_lt_card_mem_booleanChainDecomp`,
  `Order.IsSymmetricChainDecomp.card_orderHom_bool_le_three_pow`,
  `Order.dedekindNumber_le_three_pow_choose_half`,
  `Order.choose_mul_dedekindNumber_pow_lt_two_pow`,
  `Order.not_choose_mul_dedekindNumber_pow_lt_two_pow_three`.
-/

@[expose] public section

open scoped Finset

namespace Order

/-- Monotone maps between finite preorders with decidable source equality and decidable order
relations form a computable `Fintype` via `OrderHom.equivRelHom`. -/
local instance instFintypeOrderHomDedekind {α β : Type*} [Preorder α] [Preorder β] [Fintype α]
    [Fintype β] [DecidableEq α] [DecidableRel (α := α) (· ≤ ·)]
    [DecidableRel (α := β) (· ≤ ·)] : Fintype (α →o β) :=
  Fintype.ofEquiv _ (OrderHom.equivRelHom α β).symm

/-- Pointwise order `f ≤ g` between monotone maps on a finite domain with decidable target order is
computably decidable. -/
local instance instDecidableLEOrderHomDedekind {α β : Type*} [Preorder α] [Preorder β] [Fintype α]
    [DecidableRel (α := β) (· ≤ ·)] : DecidableRel (α := α →o β) (· ≤ ·) :=
  fun f g ↦ decidable_of_iff (∀ x : α, f x ≤ g x) Iff.rfl

/-- Computable decidability of `IsAntichain r (A : Set α)` on a finite set `A : Finset α` when
equality and `r` are decidable. -/
local instance instDecidableIsAntichainFinsetDedekind {α : Type*} [DecidableEq α]
    {r : α → α → Prop} [DecidableRel r] (A : Finset α) : Decidable (IsAntichain r (A : Set α)) :=
  decidable_of_iff (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ r a b) Iff.rfl

/-! ### Monotone Boolean functions, upper sets, and finite antichains -/

section UpperSetAndAntichain

/-- Canonical bijection between upper sets of a preorder `P` and monotone Boolean functions
`P →o Bool`, sending `U` to its `{false, true}`-valued indicator and `f` to `{x | f x = true}`. -/
noncomputable def upperSetEquivOrderHomBool {P : Type*} [Preorder P] :
    UpperSet P ≃ (P →o Bool) where
  toFun U :=
    { toFun := fun x ↦ @decide (x ∈ U) (Classical.propDecidable _)
      monotone' := fun x y hxy ↦ by
        dsimp only
        by_cases hx : x ∈ U
        · have hy : y ∈ U := U.upper hxy hx
          simp [hx, hy]
        · simp [hx] }
  invFun f :=
    ⟨{x : P | f x = true}, fun x y hxy hx ↦ by
      have hle : f x ≤ f y := f.monotone hxy
      rw [Set.mem_ofPred_eq] at hx ⊢
      rw [hx] at hle
      exact Bool.eq_true_of_true_le hle⟩
  left_inv U := by
    ext x
    change @decide (x ∈ U) (Classical.propDecidable _) = true ↔ x ∈ U
    exact @decide_eq_true_iff (x ∈ U) (Classical.propDecidable _)
  right_inv f := by
    ext x
    change @decide (f x = true) (Classical.propDecidable _) = f x
    cases h : f x <;> simp

/-- Definitional unfolding of `Order.upperSetEquivOrderHomBool`. -/
theorem upperSetEquivOrderHomBool_def {P : Type*} [Preorder P] (U : UpperSet P) (x : P)
    [Decidable (x ∈ U)] :
    upperSetEquivOrderHomBool U x = decide (x ∈ U) := by
  change @decide (x ∈ U) (Classical.propDecidable _) = decide (x ∈ U)
  congr

@[simp, grind =]
theorem upperSetEquivOrderHomBool_apply_eq_true {P : Type*} [Preorder P] (U : UpperSet P)
    (x : P) : upperSetEquivOrderHomBool U x = true ↔ x ∈ U :=
  @decide_eq_true_iff (x ∈ U) (Classical.propDecidable _)

@[simp, grind =]
theorem upperSetEquivOrderHomBool_apply_eq_false {P : Type*} [Preorder P] (U : UpperSet P)
    (x : P) : upperSetEquivOrderHomBool U x = false ↔ x ∉ U :=
  @decide_eq_false_iff_not (x ∈ U) (Classical.propDecidable _)

@[simp, norm_cast, grind =]
theorem coe_upperSetEquivOrderHomBool_symm_apply {P : Type*} [Preorder P] (f : P →o Bool) :
    (upperSetEquivOrderHomBool.symm f : Set P) = {x : P | f x = true} := rfl

@[simp, grind =]
theorem mem_upperSetEquivOrderHomBool_symm_apply {P : Type*} [Preorder P] (f : P →o Bool)
    (x : P) : x ∈ upperSetEquivOrderHomBool.symm f ↔ f x = true := Iff.rfl

end UpperSetAndAntichain

/-- Upper sets of a finite preorder form a `Fintype` via `Order.upperSetEquivOrderHomBool`. -/
noncomputable local instance instFintypeUpperSetDedekind {P : Type*} [Preorder P] [Fintype P] :
    Fintype (UpperSet P) := by
  classical
  exact Fintype.ofEquiv (P →o Bool) Order.upperSetEquivOrderHomBool.symm

section CardUpperSetAndAntichain

/-- On any finite preorder `P`, the number of upper sets equals the number of monotone Boolean
functions `P →o Bool`. -/
theorem card_upperSet_eq_card_orderHom_bool (P : Type*) [Preorder P] [Fintype P]
    [DecidableEq P] [DecidableRel (α := P) (· ≤ ·)] :
    Fintype.card (UpperSet P) = Fintype.card (P →o Bool) :=
  Fintype.card_congr upperSetEquivOrderHomBool

/-- The monotone Boolean indicator of the upper closure of a finite set `A : Finset P`. -/
def finsetUpperIndicatorOrderHom {P : Type*} [Preorder P]
    [DecidableRel (α := P) (· ≤ ·)] (A : Finset P) : P →o Bool where
  toFun x := decide (∃ a ∈ A, a ≤ x)
  monotone' x y hxy := by
    dsimp only
    by_cases h : ∃ a ∈ A, a ≤ x
    · have hy : ∃ b ∈ A, b ≤ y :=
        let ⟨a, ha, hax⟩ := h
        ⟨a, ha, hax.trans hxy⟩
      simp [h, hy]
    · simp [h]

@[simp, grind =]
theorem finsetUpperIndicatorOrderHom_apply {P : Type*} [Preorder P]
    [DecidableRel (α := P) (· ≤ ·)] (A : Finset P) (x : P) :
    finsetUpperIndicatorOrderHom A x = decide (∃ a ∈ A, a ≤ x) := rfl

/-- Computable bijection between finite antichains of a finite poset `P` and monotone Boolean
functions `P →o Bool`, sending an antichain `A` to the indicator of its upper closure and a
monotone function `f` to the minimal elements of `{x | f x = true}`. -/
def finsetAntichainEquivOrderHomBool {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (α := P) (· ≤ ·)] :
    {A : Finset P // IsAntichain (· ≤ ·) (A : Set P)} ≃ (P →o Bool) where
  toFun A := finsetUpperIndicatorOrderHom A.val
  invFun f :=
    ⟨Finset.univ.filter fun x ↦ f x = true ∧ ∀ y, y ≤ x → y ≠ x → f y = false, by
      intro x hx y hy hne hle
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      exact Bool.false_ne_true ((hy.2.2 x hle hne).symm.trans hx.2.1)⟩
  left_inv A := by
    ext x
    change (x ∈ Finset.univ.filter fun z ↦
      decide (∃ a ∈ A.val, a ≤ z) = true ∧
        ∀ y, y ≤ z → y ≠ z → decide (∃ a ∈ A.val, a ≤ y) = false) ↔ x ∈ A.val
    rw [Finset.mem_filter]
    refine ⟨fun ⟨_, h1, hmin⟩ ↦ ?_, fun hx ↦ ⟨Finset.mem_univ x, ?_, fun y hyx hne ↦ ?_⟩⟩
    · obtain ⟨a, ha, hax⟩ := of_decide_eq_true h1
      by_cases hax_eq : a = x
      · exact hax_eq ▸ ha
      · exact False.elim (of_decide_eq_false (hmin a hax hax_eq) ⟨a, ha, le_rfl⟩)
    · exact decide_eq_true ⟨x, hx, le_rfl⟩
    · refine decide_eq_false fun ⟨b, hb, hby⟩ ↦ ?_
      exact A.property hb hx (fun hbx ↦ hne (le_antisymm hyx (hbx ▸ hby))) (hby.trans hyx)
  right_inv f := by
    ext x
    dsimp only
    rw [finsetUpperIndicatorOrderHom_apply]
    cases hfx : f x
    · rw [decide_eq_false_iff_not]
      rintro ⟨a, ha, hax⟩
      have hfa := (Finset.mem_filter.mp ha).2.1
      have hle : f a ≤ f x := f.monotone hax
      rw [hfa, hfx] at hle
      exact absurd hle (by decide)
    · rw [decide_eq_true_eq]
      obtain ⟨a, hax, hmin⟩ := exists_minimal_le_of_wellFoundedLT (fun y ↦ f y = true) x hfx
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hmin.prop, ?_⟩, hax⟩
      intro y hya hne
      by_contra hfy
      rw [Bool.not_eq_false] at hfy
      exact hne (le_antisymm hya (hmin.le_of_le hfy hya))

@[simp, grind =]
theorem finsetAntichainEquivOrderHomBool_apply {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableRel (α := P) (· ≤ ·)]
    (A : {A : Finset P // IsAntichain (· ≤ ·) (A : Set P)}) (x : P) :
    finsetAntichainEquivOrderHomBool A x = decide (∃ a ∈ A.val, a ≤ x) := rfl

@[simp, grind =]
theorem mem_finsetAntichainEquivOrderHomBool_symm_apply {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableRel (α := P) (· ≤ ·)] (f : P →o Bool) (x : P) :
    x ∈ (finsetAntichainEquivOrderHomBool.symm f).val ↔
      f x = true ∧ ∀ y, y < x → f y = false := by
  change (x ∈ Finset.univ.filter fun z ↦ f z = true ∧ ∀ y, y ≤ z → y ≠ z → f y = false) ↔ _
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, lt_iff_le_and_ne, and_imp]

/-- On any finite poset `P`, the number of antichains equals the number of monotone Boolean
functions `P →o Bool`. -/
theorem card_finsetAntichain_eq_card_orderHom_bool (P : Type*) [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableRel (α := P) (· ≤ ·)] :
    Fintype.card {A : Finset P // IsAntichain (· ≤ ·) (A : Set P)} =
      Fintype.card (P →o Bool) :=
  Fintype.card_congr finsetAntichainEquivOrderHomBool

end CardUpperSetAndAntichain

/-! ### Dedekind numbers, Boolean-cube representations, recursive splitting, and small values -/

section DedekindNumber

/-- The `m`-th Dedekind number $M(m)$: the number of monotone Boolean functions on the subset
lattice `Finset (Fin m)`. -/
def dedekindNumber (m : ℕ) : ℕ :=
  Fintype.card (Finset (Fin m) →o Bool)

/-- Definitional unfolding of `Order.dedekindNumber`. -/
theorem dedekindNumber_def (m : ℕ) :
    dedekindNumber m = Fintype.card (Finset (Fin m) →o Bool) := rfl

/-- `Order.dedekindNumber m` equals the number of upper sets of `Finset (Fin m)`. -/
theorem dedekindNumber_eq_card_upperSet (m : ℕ) :
    dedekindNumber m = Fintype.card (UpperSet (Finset (Fin m))) :=
  (card_upperSet_eq_card_orderHom_bool (Finset (Fin m))).symm

/-- Canonical bijection between antichains of `Finset (Fin m)` under `⊆` and monotone Boolean
functions `Finset (Fin m) →o Bool`. -/
def dedekindAntichainEquiv (m : ℕ) :
    {A : Finset (Finset (Fin m)) // IsAntichain (· ⊆ ·) (A : Set (Finset (Fin m)))} ≃
      (Finset (Fin m) →o Bool) :=
  finsetAntichainEquivOrderHomBool

/-- `Order.dedekindNumber m` equals the number of antichains in the Boolean lattice
`Finset (Fin m)`. -/
theorem dedekindNumber_eq_card_antichain (m : ℕ) :
    dedekindNumber m =
      Fintype.card
        {A : Finset (Finset (Fin m)) // IsAntichain (· ⊆ ·) (A : Set (Finset (Fin m)))} :=
  (Fintype.card_congr (dedekindAntichainEquiv m)).symm

/-- Order isomorphism between the subset lattice `Finset ι` and the coordinatewise Boolean cube
`ι → Fin 2`, sending `S` to `fun i ↦ if i ∈ S then 1 else 0`. -/
def finsetOrderIsoChainProdTwo {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Finset ι ≃o (ι → Fin 2) where
  toFun S i := if i ∈ S then 1 else 0
  invFun x := Finset.univ.filter fun i ↦ x i = 1
  left_inv S := by ext i; simp
  right_inv x := funext fun i ↦ by
    have hi := (x i).isLt
    rcases show (x i).val = 0 ∨ (x i).val = 1 by omega with h0 | h1
    · have hxi : x i = 0 := Fin.ext h0
      simp [hxi]
    · have hxi : x i = 1 := Fin.ext h1
      simp [hxi]
  map_rel_iff' {S T} := by
    refine ⟨fun h i hiS ↦ ?_, fun h i ↦ ?_⟩
    · have hi : (if i ∈ S then (1 : Fin 2) else 0) ≤ if i ∈ T then 1 else 0 := h i
      by_contra hiT
      simp only [hiS, hiT, ↓reduceIte] at hi
      exact absurd hi (by decide)
    · change (if i ∈ S then (1 : Fin 2) else 0) ≤ if i ∈ T then 1 else 0
      by_cases hiS : i ∈ S
      · simp only [hiS, h hiS, ↓reduceIte, le_rfl]
      · by_cases hiT : i ∈ T <;> simp only [hiS, hiT, ↓reduceIte] <;> decide

@[simp, grind =]
theorem finsetOrderIsoChainProdTwo_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (i : ι) :
    finsetOrderIsoChainProdTwo S i = if i ∈ S then 1 else 0 := rfl

@[simp, grind =]
theorem mem_finsetOrderIsoChainProdTwo_symm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → Fin 2) (i : ι) :
    i ∈ finsetOrderIsoChainProdTwo.symm x ↔ x i = 1 := by
  simp [finsetOrderIsoChainProdTwo]

/-- Under `Order.finsetOrderIsoChainProdTwo`, the coordinate-sum rank
`chainProdRank (fun _ ↦ 1)` equals set cardinality. -/
@[simp]
theorem chainProdRank_finsetOrderIsoChainProdTwo {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) :
    chainProdRank (fun _ : ι ↦ 1) (finsetOrderIsoChainProdTwo S) = #S := by
  rw [chainProdRank_def]
  simp only [finsetOrderIsoChainProdTwo_apply]
  have hsum : (∑ i : ι, ((if i ∈ S then (1 : Fin 2) else 0) : Fin 2).val) =
      ∑ i : ι, if i ∈ S then (1 : ℕ) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl
  rw [hsum, ← Finset.card_filter]
  congr 1; ext i; simp

/-- `Order.dedekindNumber m` equals the number of monotone Boolean functions on the chain product
`Fin m → Fin 2`. -/
theorem dedekindNumber_eq_card_chainProd_orderHom (m : ℕ) :
    dedekindNumber m = Fintype.card ((Fin m → Fin 2) →o Bool) :=
  Fintype.card_congr
    (OrderIso.arrowCongr (finsetOrderIsoChainProdTwo (ι := Fin m)) (OrderIso.refl Bool)).toEquiv

/-- Order isomorphism between monotone maps `Bool →o Q` and ordered pairs `(q₀, q₁) : Q × Q`
satisfying `q₀ ≤ q₁`. -/
def boolOrderHomOrderIso {Q : Type*} [Preorder Q] :
    (Bool →o Q) ≃o {p : Q × Q // p.1 ≤ p.2} where
  toFun g := ⟨(g false, g true), g.monotone (Bool.false_le true)⟩
  invFun p :=
    { toFun := fun b ↦ cond b p.val.2 p.val.1
      monotone' := fun a b hab ↦ by
        cases a <;> cases b
        · exact le_rfl
        · exact p.property
        · exact absurd hab (by decide)
        · exact le_rfl }
  left_inv g := by ext b; cases b <;> rfl
  right_inv _ := rfl
  map_rel_iff' {g₁ g₂} :=
    ⟨fun h b ↦ by cases b; exacts [h.1, h.2], fun h ↦ ⟨h false, h true⟩⟩

/-- Order isomorphism splitting `Finset (Fin (m + 1))` into `Bool × Finset (Fin m)` according to
membership of `Fin.last m`. -/
def finsetSuccSplitOrderIso (m : ℕ) :
    Finset (Fin (m + 1)) ≃o Bool × Finset (Fin m) where
  toFun S := (decide (Fin.last m ∈ S), Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ S)
  invFun p := (if p.1 then {Fin.last m} else ∅) ∪ p.2.map Fin.castSuccEmb
  left_inv S := by
    ext j
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.castSuccEmb_apply]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · constructor
      · rintro (hl | ⟨i, _, hlast⟩)
        · by_cases hm : Fin.last m ∈ S
          · exact hm
          · simp [hm] at hl
        · exact absurd hlast (Fin.castSucc_ne_last i)
      · intro hm
        exact Or.inl (by simp [hm])
    · constructor
      · rintro (hl | ⟨k, hk, heq⟩)
        · by_cases hm : Fin.last m ∈ S
          · simp only [hm, decide_true, ↓reduceIte, Finset.mem_singleton] at hl
            exact absurd hl (Fin.castSucc_ne_last i)
          · simp [hm] at hl
        · exact Fin.castSucc_inj.mp heq ▸ hk
      · intro hi
        exact Or.inr ⟨i, hi, rfl⟩
  right_inv := fun ⟨b, T⟩ ↦
    Prod.ext
      (by
        cases b <;> simp [Fin.castSucc_ne_last])
      (by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_map, Fin.castSuccEmb_apply]
        refine ⟨fun h ↦ ?_, fun hi ↦ Or.inr ⟨i, hi, rfl⟩⟩
        rcases h with hl | ⟨k, hk, heq⟩
        · cases b
          · simp at hl
          · simp only [↓reduceIte, Finset.mem_singleton] at hl
            exact absurd hl (Fin.castSucc_ne_last i)
        · exact Fin.castSucc_inj.mp heq ▸ hk)
  map_rel_iff' {S₁ S₂} := by
    refine ⟨fun h j hj ↦ ?_, fun h ↦ ⟨?_, fun i hi ↦ ?_⟩⟩
    · revert hj
      refine Fin.lastCases (fun hj ↦ ?_) (fun i hj ↦ ?_) j
      · have h1 : decide (Fin.last m ∈ S₁) ≤ decide (Fin.last m ∈ S₂) := h.1
        simp only [hj, decide_true] at h1
        exact of_decide_eq_true (Bool.eq_true_of_true_le h1)
      · have h2 := h.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj⟩)
        exact (Finset.mem_filter.mp h2).2
    · change decide (Fin.last m ∈ S₁) ≤ decide (Fin.last m ∈ S₂)
      by_cases hm : Fin.last m ∈ S₁
      · simp [hm, h hm]
      · simp [hm]
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, h (Finset.mem_filter.mp hi).2⟩

/-- Splitting on `Fin.last m` identifies monotone Boolean functions on `Finset (Fin (m + 1))`
order-isomorphically with pairs `(f₀, f₁)` of monotone Boolean functions on `Finset (Fin m)`
satisfying `f₀ ≤ f₁`. -/
def finsetSuccOrderHomIso (m : ℕ) :
    (Finset (Fin (m + 1)) →o Bool) ≃o
      {p : (Finset (Fin m) →o Bool) × (Finset (Fin m) →o Bool) // p.1 ≤ p.2} :=
  (OrderIso.arrowCongr (finsetSuccSplitOrderIso m) (OrderIso.refl Bool)).trans
    (OrderHom.curry.trans boolOrderHomOrderIso)

/-- Recursive quadratic upper bound $M(m + 1) \le M(m)^2$ from splitting on the last coordinate. -/
theorem dedekindNumber_succ_le_sq (m : ℕ) :
    dedekindNumber (m + 1) ≤ dedekindNumber m ^ 2 := by
  rw [dedekindNumber_def, Fintype.card_congr (finsetSuccOrderHomIso m).toEquiv]
  calc Fintype.card {p : (Finset (Fin m) →o Bool) × (Finset (Fin m) →o Bool) // p.1 ≤ p.2}
      ≤ Fintype.card ((Finset (Fin m) →o Bool) × (Finset (Fin m) →o Bool)) :=
        Fintype.card_subtype_le _
    _ = dedekindNumber m ^ 2 := by rw [Fintype.card_prod, sq, dedekindNumber_def]

private def finsetZeroOrderHomIsoBool : (Finset (Fin 0) →o Bool) ≃o Bool where
  toFun f := f ∅
  invFun b := OrderHom.const _ b
  left_inv f := by
    ext S
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS; rfl
  right_inv _ := rfl
  map_rel_iff' {f₁ f₂} :=
    ⟨fun h S ↦ by rw [Finset.eq_empty_of_isEmpty S]; exact h, fun h ↦ h ∅⟩

private def liftMonotonePairIso {A B : Type*} [Preorder A] [Preorder B] (e : A ≃o B) :
    {p : A × A // p.1 ≤ p.2} ≃o {q : B × B // q.1 ≤ q.2} where
  toFun p := ⟨(e p.val.1, e p.val.2), e.monotone p.property⟩
  invFun q := ⟨(e.symm q.val.1, e.symm q.val.2), e.symm.monotone q.property⟩
  left_inv p := Subtype.ext (Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _))
  right_inv q := Subtype.ext (Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _))
  map_rel_iff' {p₁ p₂} := by
    change e p₁.val.1 ≤ e p₂.val.1 ∧ e p₁.val.2 ≤ e p₂.val.2 ↔
      p₁.val.1 ≤ p₂.val.1 ∧ p₁.val.2 ≤ p₂.val.2
    rw [e.le_iff_le, e.le_iff_le]

private abbrev DedekindCarrier1 := {p : Bool × Bool // p.1 ≤ p.2}

private abbrev DedekindCarrier2 := {p : DedekindCarrier1 × DedekindCarrier1 // p.1 ≤ p.2}

private abbrev DedekindCarrier3 := {p : DedekindCarrier2 × DedekindCarrier2 // p.1 ≤ p.2}

private def finsetOneOrderHomIso : (Finset (Fin 1) →o Bool) ≃o DedekindCarrier1 :=
  (finsetSuccOrderHomIso 0).trans (liftMonotonePairIso finsetZeroOrderHomIsoBool)

private def finsetTwoOrderHomIso : (Finset (Fin 2) →o Bool) ≃o DedekindCarrier2 :=
  (finsetSuccOrderHomIso 1).trans (liftMonotonePairIso finsetOneOrderHomIso)

private def finsetThreeOrderHomIso : (Finset (Fin 3) →o Bool) ≃o DedekindCarrier3 :=
  (finsetSuccOrderHomIso 2).trans (liftMonotonePairIso finsetTwoOrderHomIso)

/-- Exact evaluation $M(0) = 2$. -/
@[simp]
theorem dedekindNumber_zero : dedekindNumber 0 = 2 := by
  rw [dedekindNumber_def, Fintype.card_congr finsetZeroOrderHomIsoBool.toEquiv, Fintype.card_bool]

/-- Exact evaluation $M(1) = 3$. -/
@[simp]
theorem dedekindNumber_one : dedekindNumber 1 = 3 := by
  rw [dedekindNumber_def, Fintype.card_congr finsetOneOrderHomIso.toEquiv]
  decide

/-- Exact evaluation $M(2) = 6$. -/
@[simp]
theorem dedekindNumber_two : dedekindNumber 2 = 6 := by
  rw [dedekindNumber_def, Fintype.card_congr finsetTwoOrderHomIso.toEquiv]
  decide

/-- Exact evaluation $M(3) = 20$ (computed on the $6 \times 6 = 36$-element carrier of monotone
pairs). -/
@[simp]
theorem dedekindNumber_three : dedekindNumber 3 = 20 := by
  rw [dedekindNumber_def, Fintype.card_congr finsetThreeOrderHomIso.toEquiv]
  decide

end DedekindNumber

/-! ### Elementary lower bounds on Dedekind numbers -/

section LowerBounds

/-- Strict middle-layer lower bound: for `1 ≤ m`, $2^{\binom{m}{\lfloor m / 2 \rfloor}} < M(m)$,
since every subset of the middle rank layer `{S : Finset (Fin m) | #S = m / 2}` is an antichain, and
for `2 ≤ m` the singleton antichain `{∅}` lies outside that family. -/
theorem two_pow_choose_half_lt_dedekindNumber {m : ℕ} (hm : 1 ≤ m) :
    2 ^ (m.choose (m / 2)) < dedekindNumber m := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  · rw [dedekindNumber_eq_card_antichain]
    let mid : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard (m / 2)
    have hmid_card : #mid = m.choose (m / 2) := by
      simp [mid, Finset.card_powersetCard]
    have hanti : ∀ S ∈ mid.powerset,
        IsAntichain (· ⊆ ·) ((S : Finset (Finset (Fin m))) : Set (Finset (Fin m))) := by
      intro S hS A hA B hB hne hsub
      have hAmid : A ∈ mid := Finset.mem_powerset.mp hS hA
      have hBmid : B ∈ mid := Finset.mem_powerset.mp hS hB
      rw [Finset.mem_powersetCard] at hAmid hBmid
      exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
    let emb : {S : Finset (Finset (Fin m)) // S ∈ mid.powerset} ↪
        {A : Finset (Finset (Fin m)) // IsAntichain (· ⊆ ·) (A : Set (Finset (Fin m)))} :=
      ⟨fun S ↦ ⟨S.val, hanti S.val S.property⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    let botAnti :
        {A : Finset (Finset (Fin m)) // IsAntichain (· ⊆ ·) (A : Set (Finset (Fin m)))} :=
      ⟨{∅}, by
        intro A hA B hB hne _
        rw [Finset.mem_coe, Finset.mem_singleton] at hA hB
        exact hne (hA.trans hB.symm)⟩
    have hnotMem : botAnti ∉ Finset.univ.map emb := by
      rw [Finset.mem_map]
      rintro ⟨⟨S, hS⟩, _, heq⟩
      have hS_eq : S = {∅} := Subtype.mk.inj heq
      subst hS_eq
      have hemp : (∅ : Finset (Fin m)) ∈ mid :=
        Finset.mem_powerset.mp hS (Finset.mem_singleton_self _)
      rw [Finset.mem_powersetCard] at hemp
      have hcard0 : #(∅ : Finset (Fin m)) = 0 := Finset.card_empty
      omega
    have hcard_ins : #(insert botAnti (Finset.univ.map emb)) = 2 ^ (m.choose (m / 2)) + 1 := by
      rw [Finset.card_insert_of_notMem hnotMem, Finset.card_map, Finset.card_univ,
        Fintype.card_coe, Finset.card_powerset, hmid_card]
    have hle : #(insert botAnti (Finset.univ.map emb)) ≤
        Fintype.card
          {A : Finset (Finset (Fin m)) // IsAntichain (· ⊆ ·) (A : Set (Finset (Fin m)))} := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ _)
    omega

/-- Cardinality-threshold lower bound: $m + 2 \le M(m)$ for all $m \in \mathbb{N}$, witnessed by
the $m + 2$ distinct monotone threshold functions `B ↦ decide (k ≤ #B)` for `0 ≤ k ≤ m + 1`. -/
theorem add_two_le_dedekindNumber (m : ℕ) : m + 2 ≤ dedekindNumber m := by
  let thresh : Fin (m + 2) → (Finset (Fin m) →o Bool) := fun k ↦
    { toFun := fun B ↦ decide (k.val ≤ #B)
      monotone' := fun A B hAB ↦ by
        dsimp only
        by_cases h : k.val ≤ #A
        · simp [h, h.trans (Finset.card_le_card hAB)]
        · simp [h] }
  have hinj : Function.Injective thresh := by
    intro j k hjk
    suffices ∀ a b : Fin (m + 2), thresh a = thresh b → a.val ≤ b.val from
      Fin.ext (le_antisymm (this j k hjk) (this k j hjk.symm))
    intro a b hab
    by_contra hgt
    have hb_le : b.val ≤ m := by omega
    let B : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.val < b.val
    have hB_card : #B = b.val := by
      have hbij : B = (Finset.range b.val).attach.map
          ⟨fun x ↦ ⟨x.val, lt_of_lt_of_le (Finset.mem_range.mp x.property) hb_le⟩,
            fun x₁ x₂ h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
        ext i
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hi ↦ ⟨i.val, hi, rfl⟩, fun ⟨v, hv, heq⟩ ↦ heq ▸ hv⟩
      rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
    have hval := DFunLike.congr_fun hab B
    change decide (a.val ≤ #B) = decide (b.val ≤ #B) at hval
    rw [hB_card] at hval
    have hb_true : decide (b.val ≤ b.val) = true := decide_eq_true le_rfl
    have ha_false : decide (a.val ≤ b.val) = false := decide_eq_false hgt
    exact Bool.false_ne_true (ha_false.symm.trans (hval.trans hb_true))
  rw [dedekindNumber_def, ← Fintype.card_fin (m + 2)]
  exact Fintype.card_le_of_injective thresh hinj

/-- For every $m \in \mathbb{N}$, $2 \le M(m) - m$. -/
theorem two_le_dedekindNumber_sub (m : ℕ) : 2 ≤ dedekindNumber m - m := by
  have h := add_two_le_dedekindNumber m
  omega

end LowerBounds

/-! ### Hansel's two-step covering property and nested-hook induction -/

section HanselCovering

/-- A family `𝒞` of chains in a partial order `α` with rank function `ρ : α → ℕ` satisfies Hansel's
two-step covering property if for every chain `C ∈ 𝒞` and any elements `x, z ∈ C` with
`ρ z = ρ x + 2`, there exists a strictly shorter chain `D ∈ 𝒞` (`#D < #C`) containing an element
`w ∈ D` with `x < w` and `w < z`. -/
def IsHanselDecomp {α : Type*} [PartialOrder α] (ρ : α → ℕ) (𝒞 : Finset (Finset α)) : Prop :=
  ∀ C ∈ 𝒞, ∀ x ∈ C, ∀ z ∈ C, ρ z = ρ x + 2 →
    ∃ D ∈ 𝒞, #D < #C ∧ ∃ w ∈ D, x < w ∧ w < z

/-- Definitional unfolding of `Order.IsHanselDecomp`. -/
theorem isHanselDecomp_def {α : Type*} [PartialOrder α] (ρ : α → ℕ) (𝒞 : Finset (Finset α)) :
    IsHanselDecomp ρ 𝒞 =
      (∀ C ∈ 𝒞, ∀ x ∈ C, ∀ z ∈ C, ρ z = ρ x + 2 →
        ∃ D ∈ 𝒞, #D < #C ∧ ∃ w ∈ D, x < w ∧ w < z) := rfl

@[simp, grind =]
theorem isHanselDecomp_iff {α : Type*} [PartialOrder α] {ρ : α → ℕ} {𝒞 : Finset (Finset α)} :
    IsHanselDecomp ρ 𝒞 ↔
      ∀ C ∈ 𝒞, ∀ x ∈ C, ∀ z ∈ C, ρ z = ρ x + 2 →
        ∃ D ∈ 𝒞, #D < #C ∧ ∃ w ∈ D, x < w ∧ w < z := Iff.rfl

/-- Transporting `Order.IsHanselDecomp` along a rank-preserving order isomorphism `e : α ≃o β`. -/
theorem OrderIso.isHanselDecomp_map {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) {ρα : α → ℕ} {ρβ : β → ℕ} (hρ : ∀ x, ρβ (e x) = ρα x)
    {𝒞 : Finset (Finset α)} (hH : IsHanselDecomp ρα 𝒞) :
    IsHanselDecomp ρβ (𝒞.map (Finset.mapEmbedding e.toEquiv.toEmbedding).toEmbedding) := by
  intro C' hC' x' hx' z' hz' hrank
  rw [Finset.mem_map] at hC'
  rcases hC' with ⟨C, hC, rfl⟩
  simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.mem_map,
    Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv] at hx' hz'
  rcases hx' with ⟨x, hx, rfl⟩
  rcases hz' with ⟨z, hz, rfl⟩
  rw [hρ x, hρ z] at hrank
  obtain ⟨D, hD, hcard, w, hw, hxw, hwz⟩ := hH C hC x hx z hz hrank
  refine ⟨D.map e.toEquiv.toEmbedding, Finset.mem_map.mpr ⟨D, hD, rfl⟩, ?_,
    e w, Finset.mem_map.mpr ⟨w, hw, rfl⟩, e.lt_iff_lt.mpr hxw, e.lt_iff_lt.mpr hwz⟩
  simpa only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.card_map] using hcard

/-- Inductive step of Hansel's covering lemma: if `𝒞` is a symmetric chain decomposition of
`(α, ρ, N)` satisfying `Order.IsHanselDecomp ρ 𝒞` and `ρ` is strictly monotone on `α`, then the
Boolean nested-hook lift `nestedHookProd ρ N 𝒞 1` on `α × Fin 2` also satisfies
`Order.IsHanselDecomp`. -/
theorem IsHanselDecomp.prod_fin_one {α : Type*} [Fintype α] [PartialOrder α] {ρ : α → ℕ} {N : ℕ}
    {𝒞 : Finset (Finset α)} (hρ : ∀ a b : α, a < b → ρ a < ρ b)
    (h𝒞 : IsSymmetricChainDecomp ρ N 𝒞) (hH : IsHanselDecomp ρ 𝒞) :
    IsHanselDecomp (fun p : α × Fin 2 ↦ ρ p.1 + p.2.val) (nestedHookProd ρ N 𝒞 1) := by
  classical
  intro H hH_mem p₁ hp₁ p₃ hp₃ hrank
  dsimp only at hrank
  rw [nestedHookProd_def, Finset.mem_biUnion] at hH_mem
  rcases hH_mem with ⟨C, hC_mem, hHC⟩
  rw [nestedHookStep_def, Finset.mem_image] at hHC
  rcases hHC with ⟨j, hj_range, rfl⟩
  have hj : j < min #C 2 := Finset.mem_range.mp hj_range
  have hC : IsSymmetricChain ρ N C := h𝒞.isSymmetricChain hC_mem
  have hH_sym := isSymmetricChain_nestedHookChain hC hj
  have hcard_H : #(nestedHookChain ρ N C 1 j) = #C + 1 - 2 * j := card_nestedHookChain hC hj
  let lo := chainMinRank ρ C
  have h2lo : 2 * lo ≤ N := hC.two_mul_chainMinRank_le
  have hcard_C : #C = N - 2 * lo + 1 := hC.card_eq
  rw [mem_nestedHookChain_iff] at hp₁ hp₃
  have hr₁ : lo ≤ ρ p₁.1 ∧ ρ p₁.1 ≤ N - lo :=
    hC.mem_image_rank_iff.mp (Finset.mem_image_of_mem ρ hp₁.1)
  have hr₃ : lo ≤ ρ p₃.1 ∧ ρ p₃.1 ≤ N - lo :=
    hC.mem_image_rank_iff.mp (Finset.mem_image_of_mem ρ hp₃.1)
  have hp₁_min : min p₁.2.val (N - lo - ρ p₁.1) = j := hp₁.2
  have hp₃_min : min p₃.2.val (N - lo - ρ p₃.1) = j := hp₃.2
  have hy₁_lt : p₁.2.val < 2 := p₁.2.isLt
  have hy₃_lt : p₃.2.val < 2 := p₃.2.isLt
  have hj_lt2 : j < 2 := lt_of_lt_of_le hj (min_le_right _ _)
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · -- Hook j = 0 of length #C + 1
    have hy₁_zero : p₁.2.val = 0 := by
      by_contra hy₁_ne
      have hy₁_one : p₁.2.val = 1 := by omega
      have hmin₁ : min 1 (N - lo - ρ p₁.1) = 0 := hy₁_one ▸ hp₁_min
      have : N - lo - ρ p₁.1 = 0 := by omega
      omega
    rcases show p₃.2.val = 0 ∨ p₃.2.val = 1 by omega with hy₃_zero | hy₃_one
    · -- Both p₁ and p₃ lie in the horizontal leg y = 0
      have hx_rank : ρ p₃.1 = ρ p₁.1 + 2 := by omega
      obtain ⟨D, hD_mem, hD_lt, w, hwD, hxw, hwz⟩ :=
        hH C hC_mem p₁.1 hp₁.1 p₃.1 hp₃.1 hx_rank
      have hD : IsSymmetricChain ρ N D := h𝒞.isSymmetricChain hD_mem
      have h0_lt : 0 < min #D 2 := lt_min (Finset.card_pos.mpr hD.nonempty) (by omega)
      have hD0_mem : nestedHookChain ρ N D 1 0 ∈ nestedHookProd ρ N 𝒞 1 := by
        rw [nestedHookProd_def, Finset.mem_biUnion]
        exact ⟨D, hD_mem, by
          rw [nestedHookStep_def]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr h0_lt)⟩
      refine ⟨nestedHookChain ρ N D 1 0, hD0_mem, ?_, (w, 0), ?_, ?_, ?_⟩
      · rw [card_nestedHookChain hD h0_lt, hcard_H]
        simp only [Nat.mul_zero, Nat.sub_zero]
        exact Nat.add_lt_add_right hD_lt 1
      · exact mem_nestedHookChain_iff.mpr ⟨hwD, by simp⟩
      · exact Prod.lt_of_lt_of_le hxw (Fin.ext hy₁_zero).le
      · exact Prod.lt_of_lt_of_le hwz (Fin.ext hy₃_zero).symm.le
    · -- p₁ = (x₁, 0) and p₃ = (x₃, 1) turn the corner; witness is (x₁, 1) in hook j = 1 of C
      have hmin₃ : min 1 (N - lo - ρ p₃.1) = 0 := hy₃_one ▸ hp₃_min
      have hsub₃ : N - lo - ρ p₃.1 = 0 := by omega
      have hrx₃ : ρ p₃.1 = N - lo := by omega
      have hrx₁ : ρ p₁.1 = N - lo - 1 := by omega
      have hx_ne : p₁.1 ≠ p₃.1 := fun h ↦ by
        have := congrArg ρ h; omega
      have hx₁₃ : p₁.1 < p₃.1 := by
        rcases hC.isChain hp₁.1 hp₃.1 hx_ne with hle | hge
        · exact lt_of_le_of_ne hle hx_ne
        · have := hC.isSaturatedChain.lt_of_lt hp₃.1 hp₁.1 (lt_of_le_of_ne hge hx_ne.symm)
          omega
      have h1_lt : 1 < min #C 2 := by omega
      have hC1_mem : nestedHookChain ρ N C 1 1 ∈ nestedHookProd ρ N 𝒞 1 := by
        rw [nestedHookProd_def, Finset.mem_biUnion]
        exact ⟨C, hC_mem, by
          rw [nestedHookStep_def]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr h1_lt)⟩
      refine ⟨nestedHookChain ρ N C 1 1, hC1_mem, ?_, (p₁.1, 1), ?_, ?_, ?_⟩
      · rw [card_nestedHookChain hC h1_lt, hcard_H]
        have hC_ge2 : 2 ≤ #C := lt_of_lt_of_le h1_lt (min_le_left _ _)
        omega
      · refine mem_nestedHookChain_iff.mpr ⟨hp₁.1, ?_⟩
        change min 1 (N - lo - ρ p₁.1) = 1
        omega
      · have hy₁_eq : p₁.2 = 0 := Fin.ext hy₁_zero
        exact Prod.lt_of_le_of_lt le_rfl (show p₁.2 < (1 : Fin 2) by rw [hy₁_eq]; decide)
      · have hy₃_eq : p₃.2 = 1 := Fin.ext hy₃_one
        exact Prod.lt_of_lt_of_le hx₁₃ hy₃_eq.symm.le
  · -- Hook j = 1 of length #C - 1: both p₁ and p₃ have second coordinate 1
    have hy₁_one : p₁.2.val = 1 := by
      have := hp₁_min ▸ min_le_left p₁.2.val (N - lo - ρ p₁.1); omega
    have hy₃_one : p₃.2.val = 1 := by
      have := hp₃_min ▸ min_le_left p₃.2.val (N - lo - ρ p₃.1); omega
    have hrx₃_lt : 1 ≤ N - lo - ρ p₃.1 := hp₃_min ▸ min_le_right p₃.2.val (N - lo - ρ p₃.1)
    have hx_rank : ρ p₃.1 = ρ p₁.1 + 2 := by omega
    obtain ⟨D, hD_mem, hD_lt, w, hwD, hxw, hwz⟩ :=
      hH C hC_mem p₁.1 hp₁.1 p₃.1 hp₃.1 hx_rank
    have hD : IsSymmetricChain ρ N D := h𝒞.isSymmetricChain hD_mem
    let loD := chainMinRank ρ D
    have h2loD : 2 * loD ≤ N := hD.two_mul_chainMinRank_le
    have hcard_D : #D = N - 2 * loD + 1 := hD.card_eq
    have hrw : loD ≤ ρ w ∧ ρ w ≤ N - loD :=
      hD.mem_image_rank_iff.mp (Finset.mem_image_of_mem ρ hwD)
    have hrw_lt_x₃ : ρ w < ρ p₃.1 := hρ w p₃.1 hwz
    let jD := min 1 (N - loD - ρ w)
    have hjD_lt : jD < min #D 2 := by
      rcases show jD = 0 ∨ jD = 1 by dsimp [jD]; omega with hj0 | hj1
      · rw [hj0]; exact lt_min (Finset.card_pos.mpr hD.nonempty) (by omega)
      · rw [hj1]
        have : 1 ≤ N - loD - ρ w := hj1 ▸ min_le_right 1 (N - loD - ρ w)
        omega
    have hDj_mem : nestedHookChain ρ N D 1 jD ∈ nestedHookProd ρ N 𝒞 1 := by
      rw [nestedHookProd_def, Finset.mem_biUnion]
      exact ⟨D, hD_mem, by
        rw [nestedHookStep_def]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hjD_lt)⟩
    refine ⟨nestedHookChain ρ N D 1 jD, hDj_mem, ?_, (w, 1), ?_, ?_, ?_⟩
    · rw [card_nestedHookChain hD hjD_lt, hcard_H]
      rcases show jD = 0 ∨ jD = 1 by dsimp [jD]; omega with hj0 | hj1
      · have htop : N - loD - ρ w = 0 := by dsimp [jD] at hj0; omega
        rw [hj0, hcard_D, hcard_C]
        omega
      · rw [hj1]
        have hD_ge2 : 2 ≤ #D := lt_of_lt_of_le (hj1 ▸ hjD_lt) (min_le_left _ _)
        omega
    · exact mem_nestedHookChain_iff.mpr ⟨hwD, rfl⟩
    · exact Prod.lt_of_lt_of_le hxw (Fin.ext hy₁_one).le
    · exact Prod.lt_of_lt_of_le hwz (Fin.ext hy₃_one).symm.le

/-- Order isomorphism appending the last coordinate on the Boolean cube
`(Fin m → Fin 2) × Fin 2 ≃o (Fin (m + 1) → Fin 2)` via `Fin.snoc`. -/
def snocBoolCubeOrderIso (m : ℕ) :
    ((Fin m → Fin 2) × Fin 2) ≃o (Fin (m + 1) → Fin 2) where
  toFun p := Fin.snoc p.1 p.2
  invFun z := (Fin.init z, z (Fin.last m))
  left_inv p := by ext i <;> simp
  right_inv z := by ext i; exact Fin.lastCases (by simp) (fun j ↦ by simp [Fin.init]) i
  map_rel_iff' {p q} :=
    ⟨fun h ↦ ⟨fun i ↦ by simpa using h i.castSucc, by simpa using h (Fin.last m)⟩,
      fun h i ↦ Fin.lastCases (by simpa using h.2) (fun j ↦ by simpa using h.1 j) i⟩

private lemma chainProdRank_snocBoolCube (m : ℕ) (p : (Fin m → Fin 2) × Fin 2) :
    chainProdRank (fun _ : Fin (m + 1) ↦ 1) (snocBoolCubeOrderIso m p) =
      chainProdRank (fun _ : Fin m ↦ 1) p.1 + p.2.val := by
  rw [chainProdRank_def, chainProdRank_def, Fin.sum_univ_castSucc]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [snocBoolCubeOrderIso]
  · simp [snocBoolCubeOrderIso]

/-- Canonical nested-hook symmetric chain decomposition of the Boolean cube `Fin m → Fin 2`,
constructed recursively via `Order.nestedHookProd` along `Order.snocBoolCubeOrderIso`. -/
noncomputable def booleanChainDecomp : (m : ℕ) → Finset (Finset (Fin m → Fin 2))
  | 0 => {Finset.univ}
  | m + 1 =>
    (nestedHookProd (chainProdRank (fun _ : Fin m ↦ 1)) m (booleanChainDecomp m) 1).map
      (Finset.mapEmbedding (snocBoolCubeOrderIso m).toEquiv.toEmbedding).toEmbedding

/-- `Order.booleanChainDecomp m` is a symmetric chain decomposition of `Fin m → Fin 2` with respect
to `chainProdRank (fun _ ↦ 1)` and top rank `m`. -/
theorem isSymmetricChainDecomp_booleanChainDecomp (m : ℕ) :
    IsSymmetricChainDecomp (chainProdRank (fun _ : Fin m ↦ 1)) m (booleanChainDecomp m) := by
  induction m with
  | zero =>
    change IsSymmetricChainDecomp (chainProdRank (fun _ : Fin 0 ↦ 1)) 0 {Finset.univ}
    rw [isSymmetricChainDecomp_iff]
    refine ⟨?_, by simp, by simp⟩
    intro C hC; rw [Finset.mem_singleton] at hC; subst hC
    have himg : (Finset.univ : Finset (Fin 0 → Fin 2)).image
        (chainProdRank (fun _ : Fin 0 ↦ 1)) = Finset.Icc 0 0 := by
      ext k
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.Icc_self,
        Finset.mem_singleton, chainProdRank_def, Finset.univ_eq_empty, Finset.sum_empty]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨fun i ↦ Fin.elim0 i, h.symm⟩⟩
    exact ⟨Finset.univ_nonempty, ⟨fun x _ y _ _ ↦ Or.inl (Subsingleton.elim x y).le,
      fun x _ y _ hxy ↦ absurd (Subsingleton.elim x y) hxy.ne, 0, 0, himg⟩, 0, by simp, himg⟩
  | succ m ih =>
    rw [booleanChainDecomp]
    exact OrderIso.isSymmetricChainDecomp_map (snocBoolCubeOrderIso m)
      (chainProdRank_snocBoolCube m) (ih.prod_fin 1)

/-- The number of chains in `Order.booleanChainDecomp m` equals the central binomial coefficient
`m.choose (m / 2)`. -/
@[simp]
theorem card_booleanChainDecomp (m : ℕ) : #(booleanChainDecomp m) = m.choose (m / 2) := by
  rw [(isSymmetricChainDecomp_booleanChainDecomp m).card_eq_card_rankLayer_half]
  have hbij : #(rankLayer (chainProdRank (fun _ : Fin m ↦ 1)) (m / 2)) =
      #((Finset.univ : Finset (Fin m)).powersetCard (m / 2)) := by
    refine Finset.card_bij (fun x _ ↦ finsetOrderIsoChainProdTwo.symm x) ?_ ?_ ?_
    · intro x hx
      rw [mem_rankLayer_iff] at hx
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hcard := chainProdRank_finsetOrderIsoChainProdTwo (finsetOrderIsoChainProdTwo.symm x)
      rw [finsetOrderIsoChainProdTwo.apply_symm_apply] at hcard
      exact hcard.symm.trans hx
    · intro x _ y _ hxy
      exact finsetOrderIsoChainProdTwo.symm.injective hxy
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      exact ⟨finsetOrderIsoChainProdTwo S,
        mem_rankLayer_iff.mpr ((chainProdRank_finsetOrderIsoChainProdTwo S).trans hS.2),
        finsetOrderIsoChainProdTwo.symm_apply_apply S⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- `Order.booleanChainDecomp m` satisfies Hansel's two-step covering property. -/
theorem isHanselDecomp_booleanChainDecomp (m : ℕ) :
    IsHanselDecomp (chainProdRank (fun _ : Fin m ↦ 1)) (booleanChainDecomp m) := by
  induction m with
  | zero =>
    intro C _ x _ z _ hrank
    have hxz : x = z := Subsingleton.elim x z
    subst hxz; omega
  | succ m ih =>
    rw [booleanChainDecomp]
    exact OrderIso.isHanselDecomp_map (snocBoolCubeOrderIso m) (chainProdRank_snocBoolCube m)
      (ih.prod_fin_one (fun _ _ hlt ↦ chainProdRank_strictMono _ hlt)
        (isSymmetricChainDecomp_booleanChainDecomp m))

/-- Hansel's two-step covering lemma on `Order.booleanChainDecomp m`: for any chain `C` in
`booleanChainDecomp m` and elements `x, z ∈ C` of ranks differing by `2`, some strictly shorter
chain `D ∈ booleanChainDecomp m` contains an element `w` strictly between `x` and `z`. -/
theorem exists_lt_card_mem_booleanChainDecomp {m : ℕ} {C : Finset (Fin m → Fin 2)}
    (hC : C ∈ booleanChainDecomp m) {x z : Fin m → Fin 2} (hx : x ∈ C) (hz : z ∈ C)
    (hrank :
      chainProdRank (fun _ : Fin m ↦ 1) z = chainProdRank (fun _ : Fin m ↦ 1) x + 2) :
    ∃ D ∈ booleanChainDecomp m, #D < #C ∧ ∃ w ∈ D, x < w ∧ w < z :=
  isHanselDecomp_booleanChainDecomp m C hC x hx z hz hrank

end HanselCovering

/-! ### Hansel's theorem and quantitative exponential bounds -/

section HanselTheorem

private lemma image_rank_filter_false_eq_Ico {α : Type*} [PartialOrder α] {ρ : α → ℕ} {N : ℕ}
    {C : Finset α} (hC : IsSymmetricChain ρ N C) (f : α →o Bool) :
    (C.filter fun x ↦ f x = false).image ρ =
      Finset.Ico (chainMinRank ρ C) (chainMinRank ρ C + #(C.filter fun x ↦ f x = false)) := by
  let lo := chainMinRank ρ C
  let A := C.filter fun x ↦ f x = false
  have hA_sub : A ⊆ C := Finset.filter_subset _ C
  have hinjA : (A : Set α).InjOn ρ := hC.injOn.mono hA_sub
  have hcard_img : #(A.image ρ) = #A := Finset.card_image_of_injOn hinjA
  have hsub : A.image ρ ⊆ Finset.Ico lo (lo + #A) := by
    intro k hk
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hk
    have hxC : x ∈ C := (Finset.mem_filter.mp hxA).1
    have hfx : f x = false := (Finset.mem_filter.mp hxA).2
    have hxr : lo ≤ ρ x ∧ ρ x ≤ N - lo :=
      hC.mem_image_rank_iff.mp (Finset.mem_image_of_mem ρ hxC)
    have hIcc_sub : Finset.Icc lo (ρ x) ⊆ A.image ρ := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      obtain ⟨y, ⟨hyC, hyr⟩, _⟩ := hC.existsUnique_mem_rank hr.1 (hr.2.trans hxr.2)
      have hyx : y ≤ x := by
        rcases eq_or_ne y x with rfl | hne
        · exact le_rfl
        · rcases hC.isChain hyC hxC hne with hle | hge
          · exact hle
          · have := hC.isSaturatedChain.lt_of_lt hxC hyC (lt_of_le_of_ne hge hne.symm)
            omega
      have hfy : f y = false := by
        have hle := f.monotone hyx
        rw [hfx] at hle
        exact Bool.eq_false_of_le_false hle
      exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyC, hfy⟩, hyr⟩
    have hcard_Icc := Finset.card_le_card hIcc_sub
    rw [Nat.card_Icc, hcard_img] at hcard_Icc
    exact Finset.mem_Ico.mpr ⟨hxr.1, by omega⟩
  exact Finset.eq_of_subset_of_card_le hsub
    (by rw [Nat.card_Ico, Nat.add_sub_cancel_left, hcard_img])

private lemma false_iff_rank_mem_Ico {α : Type*} [PartialOrder α] {ρ : α → ℕ} {N : ℕ}
    {C : Finset α} (hC : IsSymmetricChain ρ N C) (f : α →o Bool) {x : α} (hx : x ∈ C) :
    f x = false ↔
      ρ x ∈ Finset.Ico (chainMinRank ρ C) (chainMinRank ρ C + #(C.filter fun y ↦ f y = false)) := by
  rw [← image_rank_filter_false_eq_Ico hC f]
  refine ⟨fun hfx ↦ Finset.mem_image_of_mem ρ (Finset.mem_filter.mpr ⟨hx, hfx⟩), fun hmem ↦ ?_⟩
  obtain ⟨y, hyA, hyx⟩ := Finset.mem_image.mp hmem
  have hyC : y ∈ C := (Finset.mem_filter.mp hyA).1
  have hxy_eq : y = x := hC.injOn hyC hx hyx
  exact hxy_eq ▸ (Finset.mem_filter.mp hyA).2

/-- General Hansel bound: if a finite partial order `α` admits a symmetric chain decomposition `𝒞`
satisfying `Order.IsHanselDecomp ρ 𝒞`, then `α` has at most `3 ^ #𝒞` monotone Boolean functions. -/
theorem IsSymmetricChainDecomp.card_orderHom_bool_le_three_pow {α : Type*} [Fintype α]
    [PartialOrder α] [DecidableEq α] [DecidableRel (α := α) (· ≤ ·)] {ρ : α → ℕ} {N : ℕ}
    {𝒞 : Finset (Finset α)} (h𝒞 : IsSymmetricChainDecomp ρ N 𝒞) (hH : IsHanselDecomp ρ 𝒞) :
    Fintype.card (α →o Bool) ≤ 3 ^ #𝒞 := by
  let C_le (k : ℕ) : Finset (Finset α) := 𝒞.filter fun C ↦ #C ≤ k
  let C_eq (k : ℕ) : Finset (Finset α) := 𝒞.filter fun C ↦ #C = k
  let U (k : ℕ) : Finset α := (C_le k).biUnion id
  have hU_mono : ∀ k : ℕ, U k ⊆ U (k + 1) := fun k x hx ↦ by
    rw [Finset.mem_biUnion] at hx ⊢
    rcases hx with ⟨C, hC, hxC⟩
    rw [Finset.mem_filter] at hC
    exact ⟨C, Finset.mem_filter.mpr ⟨hC.1, by omega⟩, hxC⟩
  have hC_sub_U : ∀ k : ℕ, ∀ C ∈ C_eq (k + 1), C ⊆ U (k + 1) := fun k C hC x hx ↦ by
    rw [Finset.mem_filter] at hC
    exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hC.1, hC.2.le⟩, hx⟩
  let res (k : ℕ) (f : α →o Bool) : U k → Bool := fun x ↦ f x.val
  let R (k : ℕ) : Finset (U k → Bool) := Finset.univ.image (res k)
  have hU0 : U 0 = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    obtain ⟨C, hC, _⟩ := Finset.mem_biUnion.mp hx
    rw [Finset.mem_filter] at hC
    have := Finset.card_pos.mpr (h𝒞.isSymmetricChain hC.1).nonempty
    omega
  have hR0 : #(R 0) ≤ 1 := by
    have hcard : Fintype.card (U 0 → Bool) = 1 := by
      rw [Fintype.card_fun, Fintype.card_coe, hU0, Finset.card_empty, pow_zero]
    calc #(R 0) ≤ Fintype.card (U 0 → Bool) := Finset.card_le_univ _
      _ = 1 := hcard
  have hstep : ∀ k : ℕ, #(R (k + 1)) ≤ #(R k) * 3 ^ #(C_eq (k + 1)) := by
    intro k
    let proj : (U (k + 1) → Bool) → (U k → Bool) := fun g x ↦ g ⟨x.val, hU_mono k x.property⟩
    have hcov : R (k + 1) ⊆ (R k).biUnion (fun h ↦ (R (k + 1)).filter fun g ↦ proj g = h) := by
      intro g hg
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hg
      exact Finset.mem_biUnion.mpr
        ⟨res k f, Finset.mem_image_of_mem _ (Finset.mem_univ f),
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ f), rfl⟩⟩
    have hfiber : ∀ h ∈ R k, #((R (k + 1)).filter fun g ↦ proj g = h) ≤ 3 ^ #(C_eq (k + 1)) := by
      intro h _
      let Fh := (R (k + 1)).filter fun g ↦ proj g = h
      let cnt (g : U (k + 1) → Bool) (C : C_eq (k + 1)) : ℕ :=
        #(C.val.attach.filter fun x : {y : α // y ∈ C.val} ↦
          g ⟨x.val, hC_sub_U k C.val C.property x.property⟩ = false)
      have hcnt_eq : ∀ f : α →o Bool, ∀ C : C_eq (k + 1),
          cnt (res (k + 1) f) C = #(C.val.filter fun x ↦ f x = false) := by
        intro f C
        refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨x.property, hx.2⟩
        · intro x₁ _ x₂ _ heq; exact Subtype.ext heq
        · intro y hy
          rw [Finset.mem_filter] at hy
          exact ⟨⟨y, hy.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hy.2⟩, rfl⟩
      have hcnt_inj : (Fh : Set (U (k + 1) → Bool)).InjOn cnt := by
        intro g₁ hg₁ g₂ hg₂ hcnt
        rw [Finset.mem_coe, Finset.mem_filter] at hg₁ hg₂
        obtain ⟨f₁, _, rfl⟩ := Finset.mem_image.mp hg₁.1
        obtain ⟨f₂, _, rfl⟩ := Finset.mem_image.mp hg₂.1
        funext u
        obtain ⟨C, hC_le, huC⟩ := Finset.mem_biUnion.mp u.property
        rw [Finset.mem_filter] at hC_le
        rcases lt_or_eq_of_le hC_le.2 with hlt | heq
        · have hu_k : u.val ∈ U k :=
            Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hC_le.1, by omega⟩, huC⟩
          exact congrFun (hg₁.2.trans hg₂.2.symm) ⟨u.val, hu_k⟩
        · let C' : C_eq (k + 1) := ⟨C, Finset.mem_filter.mpr ⟨hC_le.1, heq⟩⟩
          have heq_cnt : #(C.filter fun x ↦ f₁ x = false) = #(C.filter fun x ↦ f₂ x = false) := by
            rw [← hcnt_eq f₁ C', ← hcnt_eq f₂ C']
            exact congrFun hcnt C'
          have hsym := h𝒞.isSymmetricChain hC_le.1
          have hiff : (f₁ u.val = false) ↔ (f₂ u.val = false) := by
            rw [false_iff_rank_mem_Ico hsym f₁ huC, false_iff_rank_mem_Ico hsym f₂ huC, heq_cnt]
          change f₁ u.val = f₂ u.val
          cases hf₁ : f₁ u.val <;> cases hf₂ : f₂ u.val <;> simp_all
      let IC (C : C_eq (k + 1)) : Finset ℕ := Fh.image fun g ↦ cnt g C
      have hIC_le3 : ∀ C : C_eq (k + 1), #(IC C) ≤ 3 := by
        intro C
        rcases (IC C).eq_empty_or_nonempty with hemp | hne
        · rw [hemp, Finset.card_empty]; omega
        · let m₀ := (IC C).min' hne
          obtain ⟨g₀, hg₀, hm₀⟩ := Finset.mem_image.mp ((IC C).min'_mem hne)
          have hsub_Icc : IC C ⊆ Finset.Icc m₀ (m₀ + 2) := by
            intro a ha
            have hmin_le : m₀ ≤ a := (IC C).min'_le a ha
            obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp ha
            rw [Finset.mem_Icc]
            refine ⟨hmin_le, ?_⟩
            by_contra hgt
            rw [Finset.mem_filter] at hg₀ hg₁
            obtain ⟨f₀, _, rfl⟩ := Finset.mem_image.mp hg₀.1
            obtain ⟨f₁, _, rfl⟩ := Finset.mem_image.mp hg₁.1
            have hc₀ : m₀ = #(C.val.filter fun x ↦ f₀ x = false) := hm₀.symm.trans (hcnt_eq f₀ C)
            have hc₁ : cnt (res (k + 1) f₁) C = #(C.val.filter fun x ↦ f₁ x = false) :=
              hcnt_eq f₁ C
            have hC_mem : C.val ∈ 𝒞 := (Finset.mem_filter.mp C.property).1
            have hC_card : #C.val = k + 1 := (Finset.mem_filter.mp C.property).2
            have hsym := h𝒞.isSymmetricChain hC_mem
            let lo := chainMinRank ρ C.val
            have h2lo : 2 * lo ≤ N := hsym.two_mul_chainMinRank_le
            have hcard_eq : #C.val = N - 2 * lo + 1 := hsym.card_eq
            have hc₁_le : #(C.val.filter fun x ↦ f₁ x = false) ≤ #C.val :=
              Finset.card_le_card (Finset.filter_subset _ _)
            obtain ⟨x, ⟨hxC, hrx⟩, _⟩ := hsym.existsUnique_mem_rank (k := lo + m₀)
              (by omega) (by omega)
            obtain ⟨z, ⟨hzC, hrz⟩, _⟩ := hsym.existsUnique_mem_rank (k := lo + m₀ + 2)
              (by omega) (by omega)
            have hf₀x_ne : f₀ x ≠ false := fun hfx ↦ by
              have hmem := (false_iff_rank_mem_Ico hsym f₀ hxC).mp hfx
              rw [← hc₀, hrx, Finset.mem_Ico] at hmem; omega
            have hf₀x : f₀ x = true := Bool.eq_true_of_not_eq_false hf₀x_ne
            have hf₁z : f₁ z = false := by
              refine (false_iff_rank_mem_Ico hsym f₁ hzC).mpr ?_
              rw [← hc₁, hrz, Finset.mem_Ico]; omega
            obtain ⟨D, hD_mem, hD_lt, w, hwD, hxw, hwz⟩ :=
              hH C.val hC_mem x hxC z hzC (by omega)
            have hw_Uk : w ∈ U k :=
              Finset.mem_biUnion.mpr ⟨D, Finset.mem_filter.mpr ⟨hD_mem, by omega⟩, hwD⟩
            have hfw_eq : f₁ w = f₀ w :=
              congrFun (hg₁.2.trans hg₀.2.symm) ⟨w, hw_Uk⟩
            have hf₀w : f₀ w = true :=
              Bool.eq_true_of_true_le (hf₀x ▸ f₀.monotone hxw.le)
            have hf₁w : f₁ w = false :=
              Bool.eq_false_of_le_false (hf₁z ▸ f₁.monotone hwz.le)
            exact Bool.false_ne_true (hf₁w.symm.trans (hfw_eq.trans hf₀w))
          exact (Finset.card_le_card hsub_Icc).trans (by rw [Nat.card_Icc]; omega)
      have hmap_sub : Fh.image cnt ⊆ Fintype.piFinset IC := by
        intro t ht
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ht
        exact Fintype.mem_piFinset.mpr fun C ↦ Finset.mem_image_of_mem _ hg
      calc #Fh = #(Fh.image cnt) := (Finset.card_image_of_injOn hcnt_inj).symm
        _ ≤ #(Fintype.piFinset IC) := Finset.card_le_card hmap_sub
        _ = ∏ C : C_eq (k + 1), #(IC C) := Fintype.card_piFinset IC
        _ ≤ ∏ _C : C_eq (k + 1), 3 := Finset.prod_le_prod fun C _ ↦ hIC_le3 C
        _ = 3 ^ #(C_eq (k + 1)) := by simp
    calc #(R (k + 1))
        ≤ #((R k).biUnion fun h ↦ (R (k + 1)).filter fun g ↦ proj g = h) :=
          Finset.card_le_card hcov
      _ ≤ ∑ h ∈ R k, #((R (k + 1)).filter fun g ↦ proj g = h) := Finset.card_biUnion_le
      _ ≤ ∑ _h ∈ R k, 3 ^ #(C_eq (k + 1)) := Finset.sum_le_sum hfiber
      _ = #(R k) * 3 ^ #(C_eq (k + 1)) := by simp
  have hprod : ∀ n : ℕ, #(R n) ≤ ∏ k ∈ Finset.range n, 3 ^ #(C_eq (k + 1)) := by
    intro n
    induction n with
    | zero => simpa using hR0
    | succ n ih =>
      rw [Finset.prod_range_succ]
      exact (hstep n).trans (Nat.mul_le_mul_right _ ih)
  have hsum_eq : (∑ k ∈ Finset.range (N + 1), #(C_eq (k + 1))) = #𝒞 := by
    have hpart : 𝒞 = (Finset.range (N + 1)).biUnion fun k ↦ C_eq (k + 1) := by
      ext C
      simp only [C_eq, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      refine ⟨fun hC ↦ ?_, fun ⟨_, _, hC, _⟩ ↦ hC⟩
      have hsym := h𝒞.isSymmetricChain hC
      have hpos := Finset.card_pos.mpr hsym.nonempty
      have hcard := hsym.card_eq
      exact ⟨#C - 1, by omega, hC, by omega⟩
    have hdisj : (Finset.range (N + 1) : Set ℕ).PairwiseDisjoint fun k ↦ C_eq (k + 1) := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro C hCi hCj
      rw [Finset.mem_filter] at hCi hCj
      omega
    rw [← Finset.card_biUnion hdisj, ← hpart]
  have hU_top : U (N + 1) = Finset.univ := by
    have hcle_top : C_le (N + 1) = 𝒞 := by
      ext C
      simp only [C_le, Finset.mem_filter, and_iff_left_iff_imp]
      intro hC
      have hcard := (h𝒞.isSymmetricChain hC).card_eq
      omega
    dsimp only [U]
    rw [hcle_top, h𝒞.biUnion_eq_univ]
  have hres_inj : Function.Injective (res (N + 1)) := by
    intro f₁ f₂ heq
    ext x
    exact congrFun heq ⟨x, hU_top.symm ▸ Finset.mem_univ x⟩
  calc Fintype.card (α →o Bool)
      = #(R (N + 1)) := by
        dsimp only [R]
        rw [Finset.card_image_of_injective _ hres_inj, Finset.card_univ]
    _ ≤ ∏ k ∈ Finset.range (N + 1), 3 ^ #(C_eq (k + 1)) := hprod (N + 1)
    _ = 3 ^ (∑ k ∈ Finset.range (N + 1), #(C_eq (k + 1))) := Finset.prod_pow_eq_pow_sum _ _ _
    _ = 3 ^ #𝒞 := by rw [hsum_eq]

/-- Hansel's theorem (1966): for every $m \in \mathbb{N}$, the $m$-th Dedekind number satisfies
$M(m) \le 3^{\binom{m}{\lfloor m / 2 \rfloor}}$. -/
theorem dedekindNumber_le_three_pow_choose_half (m : ℕ) :
    dedekindNumber m ≤ 3 ^ (m.choose (m / 2)) := by
  rw [dedekindNumber_eq_card_chainProd_orderHom, ← card_booleanChainDecomp m]
  exact (isSymmetricChainDecomp_booleanChainDecomp m).card_orderHom_bool_le_three_pow
    (isHanselDecomp_booleanChainDecomp m)

private lemma choose_le_succ_pow_sub {m N : ℕ} (hm : m ≤ N) :
    N.choose m ≤ (m + 1) ^ (N - m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have habs : (m + d + 1).choose m * (d + 1) = (m + d + 1) * (m + d).choose m := by
      have h1 := (Nat.choose_mul_succ_eq (m + d) m).symm
      rw [show m + d + 1 - m = d + 1 by omega, mul_comm ((m + d).choose m)] at h1
      exact h1
    have hmul_le : m + d + 1 ≤ (m + 1) * (d + 1) := by
      calc m + d + 1 ≤ m * d + (m + d + 1) := Nat.le_add_left _ _
        _ = (m + 1) * (d + 1) := by ring
    have hstep : (m + d + 1).choose m ≤ (m + 1) * (m + d).choose m := by
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos d)
      rw [habs]
      calc (m + d + 1) * (m + d).choose m
          ≤ ((m + 1) * (d + 1)) * (m + d).choose m := Nat.mul_le_mul_right _ hmul_le
        _ = ((m + 1) * (m + d).choose m) * (d + 1) := by ring
    calc (m + (d + 1)).choose m
        = (m + d + 1).choose m := by ring_nf
      _ ≤ (m + 1) * (m + d).choose m := hstep
      _ ≤ (m + 1) * (m + 1) ^ d := Nat.mul_le_mul_left _ ih
      _ = (m + 1) ^ (d + 1) := by rw [pow_succ']

private lemma choose_half_strictMono {m : ℕ} (hm : 1 ≤ m) :
    m.choose (m / 2) < (m + 1).choose ((m + 1) / 2) := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hk : 1 ≤ k := by omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h1 : (2 * (j + 1)) / 2 = j + 1 := by omega
    have h2 : (2 * (j + 1) + 1) / 2 = j + 1 := by omega
    rw [h1, h2]
    change (2 * (j + 1)).choose (j + 1) < ((2 * (j + 1)).succ).choose j.succ
    rw [Nat.choose_succ_succ]
    exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [h1, h2]
    change (2 * k + 1).choose k < ((2 * k + 1).succ).choose k.succ
    rw [Nat.choose_succ_succ]
    exact Nat.lt_add_of_pos_right (Nat.choose_pos (by omega))

private lemma succ_mul_three_pow_choose_half_lt_four_pow {m : ℕ} (hm : 4 ≤ m) :
    (m + 1) * 3 ^ (m.choose (m / 2)) < 4 ^ (m.choose (m / 2)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => decide
  | succ d ih =>
    let a := (4 + d).choose ((4 + d) / 2)
    let b := (4 + (d + 1)).choose ((4 + (d + 1)) / 2)
    have hab : a + 1 ≤ b := by
      have hlt := choose_half_strictMono (m := 4 + d) (by omega)
      rw [show 4 + d + 1 = 4 + (d + 1) by omega] at hlt
      exact hlt
    obtain ⟨c, hbc⟩ := Nat.exists_eq_add_of_le hab
    have hcoef : (4 + (d + 1) + 1) * 3 < 4 * (4 + d + 1) := by omega
    have ha1 : (4 + (d + 1) + 1) * 3 ^ (a + 1) < 4 ^ (a + 1) := by
      calc (4 + (d + 1) + 1) * 3 ^ (a + 1)
          = ((4 + (d + 1) + 1) * 3) * 3 ^ a := by rw [pow_succ]; ring
        _ < (4 * (4 + d + 1)) * 3 ^ a :=
            Nat.mul_lt_mul_of_pos_right hcoef (Nat.pos_of_ne_zero (pow_ne_zero a (by decide)))
        _ = 4 * ((4 + d + 1) * 3 ^ a) := by ring
        _ < 4 * 4 ^ a := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 4 ^ (a + 1) := by rw [pow_succ']
    calc (4 + (d + 1) + 1) * 3 ^ b
        = ((4 + (d + 1) + 1) * 3 ^ (a + 1)) * 3 ^ c := by rw [hbc, pow_add]; ring
      _ < 4 ^ (a + 1) * 3 ^ c :=
          Nat.mul_lt_mul_of_pos_right ha1 (Nat.pos_of_ne_zero (pow_ne_zero c (by decide)))
      _ ≤ 4 ^ (a + 1) * 4 ^ c :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) c)
      _ = 4 ^ b := by rw [← pow_add, ← hbc]

/-- Quantitative exponential bound from Hansel's theorem: for $4 \le m < N$,
$\binom{N}{m} M(m)^{N - m} < 2^{2 \binom{m}{\lfloor m / 2 \rfloor} (N - m)}$. -/
theorem choose_mul_dedekindNumber_pow_lt_two_pow {m N : ℕ} (hm : 4 ≤ m) (hN : m < N) :
    N.choose m * dedekindNumber m ^ (N - m) <
      2 ^ (2 * m.choose (m / 2) * (N - m)) := by
  let d := N - m
  let B := m.choose (m / 2)
  have hd : d ≠ 0 := by omega
  have h1 : N.choose m ≤ (m + 1) ^ d := choose_le_succ_pow_sub hN.le
  have h2 : dedekindNumber m ≤ 3 ^ B := dedekindNumber_le_three_pow_choose_half m
  have h3 : (m + 1) * 3 ^ B < 4 ^ B := succ_mul_three_pow_choose_half_lt_four_pow hm
  calc N.choose m * dedekindNumber m ^ d
      ≤ (m + 1) ^ d * (3 ^ B) ^ d :=
        Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 d)
    _ = ((m + 1) * 3 ^ B) ^ d := (mul_pow (m + 1) (3 ^ B) d).symm
    _ < (4 ^ B) ^ d := Nat.pow_lt_pow_left h3 hd
    _ = ((2 ^ 2) ^ B) ^ d := rfl
    _ = 2 ^ (2 * B * d) := by rw [← pow_mul, ← pow_mul, ← mul_assoc]

/-- Sharpness of the threshold $4 \le m$ in `Order.choose_mul_dedekindNumber_pow_lt_two_pow`:
at $m = 3$ and $N = 4$, $\binom{4}{3} M(3)^1 = 80 \not< 64 = 2^{2 \binom{3}{1} \cdot 1}$. -/
theorem not_choose_mul_dedekindNumber_pow_lt_two_pow_three :
    ¬ ((4 : ℕ).choose 3 * dedekindNumber 3 ^ (4 - 3) <
      2 ^ (2 * (3 : ℕ).choose (3 / 2) * (4 - 3))) := by
  rw [dedekindNumber_three]
  decide

end HanselTheorem

end Order
