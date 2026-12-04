module

public import PaperLib.Combinatorics.OrderPolytope.Basic
public import PaperLib.Order.Dimension.Basic
public import PaperLib.Order.Dimension.LexSum
public import PaperLib.Order.Dimension.Product
public import PaperLib.Order.UpperLower.Dilworth
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic.FinCases

/-!
# Width Bounds, Single-Element Removal, Hiraguchi's Inequality, and Product-Realizer Rigidity

This module develops foundational upper bounds on Dushnik–Miller order dimension and the
Manaster–Remmel product-realizer permutation theorem:

1. **Dilworth–dimension width bound** (`Order.posetDim_le_antichainWidth`,
   `Order.posetDim_le_posetWidth`): for every finite partial order $P$, $\dim(P)$ is at most the
   antichain width of $P$ (equivalently, `Order.posetWidth P`), proved from Dilworth's chain
   partition theorem by linearly extending each chain-relative downset partial order.
2. **Single-element removal lemma** (`Order.posetDim_le_max_one_add_one_sub`,
   `Order.posetDim_le_sub_add_one`): removing any single element $x \in P$ reduces the order
   dimension by at most $1$ whenever $\lvert P \rvert \ge 3$ (and yields
   $\dim(P) \le \max(1, \dim(P \setminus \{x\})) + 1$ unconditionally), proved by splitting one
   coordinate of a realizer of $P \setminus \{x\}$ around $x$ and inserting $x$ into the remaining
   coordinates.
3. **Antichain-complement bound and Hiraguchi's inequality**
   (`Order.posetDim_le_two_of_isAntichain_compl_card_le_two`,
   `Order.posetDim_le_card_compl_of_isAntichain`, `Order.posetDim_le_half_card`): any finite
   partial order with an antichain $A$ satisfies $\dim(P) \le 2$ when
   $\lvert P \setminus A \rvert \le 2$ and $\dim(P) \le \lvert P \setminus A \rvert$ when
   $\lvert P \setminus A \rvert \ge 2$, yielding Hiraguchi's (1951) inequality
   $\dim(P) \le \lfloor \lvert P \rvert / 2 \rfloor$ whenever $\lvert P \rvert \ge 4$.
4. **Manaster–Remmel product-realizer permutation lemma**
   (`Order.exists_perm_forall_lt_of_isRealizer_pi_finite`,
   `Order.exists_perm_forall_lt_of_isRealizer_pi`): every $n$-realizer of a product
   $\prod_{i < n} F_i$ of $n$ nontrivial linear orders (finite or infinite) admits a permutation
   $\sigma \in \mathrm{Sym}(\mathrm{Fin}\,n)$ such that coordinate $L_{\sigma(i)}$ strictly
   respects coordinate $i$.
5. **Tightness, gap, and sharpness witnesses**: equality in Hiraguchi's inequality on
   `Order.StandardExample n` ($n \ge 2$), sharpness of $\lvert P \rvert \ge 4$ on the $3$-element
   antichain, strict gap $\dim < \mathrm{width}$ on the $3$-element antichain, sharpness of
   $\lvert P \rvert \ge 3$ in single-element removal on `Order.StandardExample 1`, positive
   infinite product witness on $\mathbb{Z}^2$, and sharpness of the nontriviality hypothesis in
   the Manaster–Remmel lemma when one factor is a singleton.

All results in this module are proved under standard Lean axioms.

## Main declarations

- `Order.posetDim_le_antichainWidth`, `Order.posetDim_le_posetWidth`: Dilworth width upper bounds
  on finite poset dimension.
- `Order.posetDim_le_max_one_add_one_sub`, `Order.posetDim_le_sub_add_one`: single-element removal
  lemmas for order dimension.
- `Order.posetDim_le_two_of_isAntichain_compl_card_le_two`,
  `Order.posetDim_le_card_compl_of_isAntichain`, `Order.posetDim_le_half_card`:
  antichain-complement bounds and Hiraguchi's inequality.
- `Order.exists_perm_forall_lt_of_isRealizer_pi_finite`,
  `Order.exists_perm_forall_lt_of_isRealizer_pi`: Manaster–Remmel product-realizer permutation
  lemmas for finite and arbitrary nontrivial linear orders.
- `Order.posetDim_standardExample_eq_half_card`,
  `Order.posetDim_standardExample_two_eq_half_card`,
  `Order.not_posetDim_le_half_card_sigma_punit_three`,
  `Order.posetDim_sigma_punit_three_lt_antichainWidth`,
  `Order.not_posetDim_le_sub_add_one_standardExample_one`,
  `Order.exists_perm_forall_lt_fin_two_int`,
  `Order.not_exists_perm_forall_lt_of_fin_three_fin_two_fin_one`: tightness, separation, and
  sharpness witnesses.
-/

@[expose] public section

namespace Order

universe u

/-! ### Dilworth–dimension width bound -/

section WidthBound

private def chainDownSet {P : Type*} [LE P] (C : Finset P) (x : P) : Set P :=
  {c : P | c ∈ C ∧ c ≤ x}

private lemma chainDownSet_mono {P : Type*} [Preorder P] {C : Finset P} {a b : P} (hab : a ≤ b) :
    chainDownSet C a ⊆ chainDownSet C b :=
  fun _ ⟨hcC, hca⟩ ↦ ⟨hcC, hca.trans hab⟩

private def chainRel {P : Type*} [LE P] (C : Finset P) (a b : P) : Prop :=
  chainDownSet C a ⊂ chainDownSet C b ∨ (chainDownSet C a = chainDownSet C b ∧ a ≤ b)

private lemma isPartialOrder_chainRel {P : Type*} [PartialOrder P] (C : Finset P) :
    IsPartialOrder P (chainRel C) where
  refl _ := Or.inr ⟨rfl, le_rfl⟩
  trans a b c hab hbc := by
    rcases hab with hlt₁ | ⟨heq₁, hle₁⟩ <;> rcases hbc with hlt₂ | ⟨heq₂, hle₂⟩
    · exact Or.inl (lt_trans hlt₁ hlt₂)
    · exact Or.inl (heq₂ ▸ hlt₁)
    · exact Or.inl (heq₁.symm ▸ hlt₂)
    · exact Or.inr ⟨heq₁.trans heq₂, hle₁.trans hle₂⟩
  antisymm a b hab hba := by
    rcases hab with hlt₁ | ⟨heq₁, hle₁⟩ <;> rcases hba with hlt₂ | ⟨heq₂, hle₂⟩
    · exact absurd hlt₁ (lt_asymm hlt₂)
    · exact absurd hlt₁ (by rw [heq₂]; exact lt_irrefl _)
    · exact absurd hlt₂ (by rw [heq₁]; exact lt_irrefl _)
    · exact le_antisymm hle₁ hle₂

private lemma le_chainRel {P : Type*} [PartialOrder P] (C : Finset P) :
    ((· ≤ ·) : P → P → Prop) ≤ chainRel C := fun _ _ hab ↦
  (lt_or_eq_of_le (chainDownSet_mono (C := C) hab)).imp_right fun heq ↦ ⟨heq, hab⟩

private lemma chainDownSet_ssubset_of_mem_of_not_le {P : Type*} [PartialOrder P] {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) {a b : P} (haC : a ∈ C) (hab : ¬ a ≤ b) :
    chainDownSet C b ⊂ chainDownSet C a := by
  refine ⟨fun c ⟨hcC, hcb⟩ ↦ ⟨hcC, ?_⟩, fun hsub ↦ hab (hsub ⟨haC, le_rfl⟩).2⟩
  rcases eq_or_ne c a with rfl | hca
  · exact le_rfl
  · rcases hC hcC haC hca with hle | hle
    · exact hle
    · exact absurd (hle.trans hcb) hab

private lemma exists_linearExtension_chainRel {P : Type*} [PartialOrder P] {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) :
    ∃ L : P → P → Prop, IsLinearOrder P L ∧ (· ≤ ·) ≤ L ∧
      ∀ {a b : P}, a ∈ C → ¬ a ≤ b → L b a ∧ ¬ L a b := by
  have : IsPartialOrder P (chainRel C) := isPartialOrder_chainRel C
  obtain ⟨L, hlin, hle⟩ := extend_partialOrder (chainRel C)
  refine ⟨L, hlin, (le_chainRel C).trans hle, fun {a b} haC hab ↦ ?_⟩
  have hba : L b a := hle b a (Or.inl (chainDownSet_ssubset_of_mem_of_not_le hC haC hab))
  exact ⟨hba, fun hL ↦ hab (le_of_eq (hlin.antisymm a b hL hba))⟩

/-- **Dilworth–dimension width bound**: the order dimension of any finite partial order $P$ is at
most its antichain width `Order.antichainWidth P`. -/
theorem posetDim_le_antichainWidth (P : Type*) [PartialOrder P] [Fintype P] :
    posetDim P ≤ antichainWidth P := by
  classical
  obtain ⟨𝒞, hcard, hpart⟩ := exists_chain_partition_card_eq_antichainWidth P
  let e : Fin (antichainWidth P) ≃ {C : Finset P // C ∈ 𝒞} :=
    (Fin.castOrderIso hcard.symm).toEquiv.trans
      ((Fin.castOrderIso (Fintype.card_coe 𝒞).symm).toEquiv.trans
        (Fintype.equivFin {C : Finset P // C ∈ 𝒞}).symm)
  have hex : ∀ i : Fin (antichainWidth P), ∃ L : P → P → Prop, IsLinearOrder P L ∧ (· ≤ ·) ≤ L ∧
      ∀ {a b : P}, a ∈ (e i).1 → ¬ a ≤ b → L b a ∧ ¬ L a b :=
    fun i ↦ exists_linearExtension_chainRel (hpart.1 (e i).1 (e i).2).2
  choose L hLlin hLext hLrev using hex
  refine posetDim_le_iff_exists_isRealizer.mpr ⟨L, ⟨fun i ↦ ⟨hLlin i, hLext i⟩, fun a b ↦ ?_⟩⟩
  refine ⟨fun hab i ↦ hLext i a b hab, fun hall ↦ ?_⟩
  by_contra hab
  obtain ⟨C, hC, haC⟩ := hpart.2.2 a
  have hnot := (hLrev (e.symm ⟨C, hC⟩) (by simpa using haC) hab).2
  exact hnot (hall (e.symm ⟨C, hC⟩))

/-- **Dilworth–dimension width bound (`Order.posetWidth` form)**: the order dimension of any
finite partial order $P$ is at most `Order.posetWidth P`. -/
theorem posetDim_le_posetWidth (P : Type*) [PartialOrder P] [Fintype P] :
    posetDim P ≤ posetWidth P := by
  refine (posetDim_le_antichainWidth P).trans ?_
  exact (antichainWidth_le_iff (P := P) (posetWidth P)).mpr
    (posetWidth_le_iff_hasBoundedAntichainWidth.mp le_rfl)

end WidthBound

/-! ### Single-element removal lemma -/

section PointRemoval

private def rankInsert {P : Type*} [DecidableEq P] (x : P) (A : {y : P // y ≠ x} → Prop)
    [DecidablePred A] (p : P) : ℕ :=
  if h : p = x then 1 else if A ⟨p, h⟩ then 0 else 2

private lemma rankInsert_self {P : Type*} [DecidableEq P] (x : P)
    (A : {y : P // y ≠ x} → Prop) [DecidablePred A] :
    rankInsert x A x = 1 := by
  simp [rankInsert]

private lemma rankInsert_of_ne {P : Type*} [DecidableEq P] {x p : P}
    (A : {y : P // y ≠ x} → Prop) [DecidablePred A] (hp : p ≠ x) :
    rankInsert x A p = if A ⟨p, hp⟩ then 0 else 2 := by
  simp [rankInsert, hp]

private lemma rankInsert_eq_one_iff {P : Type*} [DecidableEq P] {x p : P}
    (A : {y : P // y ≠ x} → Prop) [DecidablePred A] :
    rankInsert x A p = 1 ↔ p = x := by
  by_cases hp : p = x
  · subst hp; simp [rankInsert_self]
  · rw [rankInsert_of_ne A hp]
    split_ifs <;> simp [hp]

private def extInsert {P : Type*} [DecidableEq P] (x : P)
    (L₀ : {y : P // y ≠ x} → {y : P // y ≠ x} → Prop)
    (A : {y : P // y ≠ x} → Prop) [DecidablePred A] (p q : P) : Prop :=
  rankInsert x A p < rankInsert x A q ∨
    (rankInsert x A p = rankInsert x A q ∧ ∀ (hp : p ≠ x) (hq : q ≠ x), L₀ ⟨p, hp⟩ ⟨q, hq⟩)

private lemma isLinearOrder_extInsert {P : Type*} [DecidableEq P] {x : P}
    {L₀ : {y : P // y ≠ x} → {y : P // y ≠ x} → Prop} (hL₀ : IsLinearOrder {y : P // y ≠ x} L₀)
    (A : {y : P // y ≠ x} → Prop) [DecidablePred A] :
    IsLinearOrder P (extInsert x L₀ A) where
  refl p := Or.inr ⟨rfl, fun hp _ ↦ hL₀.refl ⟨p, hp⟩⟩
  trans p q r hpq hqr := by
    rcases hpq with hpq | ⟨hrk₁, hpq⟩ <;> rcases hqr with hqr | ⟨hrk₂, hqr⟩
    · exact Or.inl (lt_trans hpq hqr)
    · exact Or.inl (hrk₂ ▸ hpq)
    · exact Or.inl (hrk₁.symm ▸ hqr)
    · refine Or.inr ⟨hrk₁.trans hrk₂, fun hp hr ↦ ?_⟩
      have hq : q ≠ x := fun hqx ↦ by
        have h1 : rankInsert x A q = 1 := hqx ▸ rankInsert_self x A
        exact hp ((rankInsert_eq_one_iff A).mp (hrk₁.trans h1))
      exact hL₀.trans ⟨p, hp⟩ ⟨q, hq⟩ ⟨r, hr⟩ (hpq hp hq) (hqr hq hr)
  antisymm p q hpq hqp := by
    rcases hpq with hpq | ⟨hrk₁, hpq⟩ <;> rcases hqp with hqp | ⟨hrk₂, hqp⟩
    · exact absurd hpq (lt_asymm hqp)
    · exact absurd hpq (by rw [hrk₂]; exact lt_irrefl _)
    · exact absurd hqp (by rw [hrk₁]; exact lt_irrefl _)
    · by_cases hp : p = x
      · have hq : q = x :=
          (rankInsert_eq_one_iff A).mp (hrk₁.symm.trans (hp ▸ rankInsert_self x A))
        exact hp.trans hq.symm
      · have hq : q ≠ x := fun hqx ↦
          hp ((rankInsert_eq_one_iff A).mp (hrk₁.trans (hqx ▸ rankInsert_self x A)))
        exact congrArg Subtype.val (hL₀.antisymm ⟨p, hp⟩ ⟨q, hq⟩ (hpq hp hq) (hqp hq hp))
  total p q := by
    rcases lt_trichotomy (rankInsert x A p) (rankInsert x A q) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · by_cases hp : p = x
      · exact Or.inl (Or.inr ⟨heq, fun hp' _ ↦ absurd hp hp'⟩)
      · have hq : q ≠ x := fun hqx ↦
          hp ((rankInsert_eq_one_iff A).mp (heq.trans (hqx ▸ rankInsert_self x A)))
        exact (hL₀.total ⟨p, hp⟩ ⟨q, hq⟩).imp (fun h ↦ Or.inr ⟨heq, fun _ _ ↦ h⟩)
          (fun h ↦ Or.inr ⟨heq.symm, fun _ _ ↦ h⟩)
    · exact Or.inr (Or.inl hgt)

private lemma le_extInsert {P : Type*} [PartialOrder P] [DecidableEq P] {x : P}
    {L₀ : {y : P // y ≠ x} → {y : P // y ≠ x} → Prop} (hle₀ : (· ≤ ·) ≤ L₀)
    {A : {y : P // y ≠ x} → Prop} [DecidablePred A]
    (hdown : ∀ y : {y : P // y ≠ x}, y.1 < x → A y)
    (hup : ∀ y : {y : P // y ≠ x}, x < y.1 → ¬ A y)
    (hlower : ∀ y z : {y : P // y ≠ x}, y ≤ z → A z → A y) :
    ((· ≤ ·) : P → P → Prop) ≤ extInsert x L₀ A := by
  intro p q hpq
  by_cases hp : p = x <;> by_cases hq : q = x
  · subst hp; subst hq; exact Or.inr ⟨rfl, fun h _ ↦ absurd rfl h⟩
  · subst hp
    have hnq : ¬ A ⟨q, hq⟩ := hup ⟨q, hq⟩ (lt_of_le_of_ne hpq (Ne.symm hq))
    refine Or.inl ?_
    simp [rankInsert_self, rankInsert_of_ne A hq, hnq]
  · subst hq
    have hdp : A ⟨p, hp⟩ := hdown ⟨p, hp⟩ (lt_of_le_of_ne hpq hp)
    refine Or.inl ?_
    simp [rankInsert_self, rankInsert_of_ne A hp, hdp]
  · by_cases hAp : A ⟨p, hp⟩ <;> by_cases hAq : A ⟨q, hq⟩
    · refine Or.inr ⟨?_, fun _ _ ↦ hle₀ ⟨p, hp⟩ ⟨q, hq⟩ hpq⟩
      simp [rankInsert_of_ne A hp, rankInsert_of_ne A hq, hAp, hAq]
    · refine Or.inl ?_
      simp [rankInsert_of_ne A hp, rankInsert_of_ne A hq, hAp, hAq]
    · exact absurd (hlower ⟨p, hp⟩ ⟨q, hq⟩ hpq hAq) hAp
    · refine Or.inr ⟨?_, fun _ _ ↦ hle₀ ⟨p, hp⟩ ⟨q, hq⟩ hpq⟩
      simp [rankInsert_of_ne A hp, rankInsert_of_ne A hq, hAp, hAq]

private lemma extInsert_coe_iff_of_lower {P : Type*} [DecidableEq P] {x : P}
    {L₀ : {y : P // y ≠ x} → {y : P // y ≠ x} → Prop}
    (hL₀ : IsLinearOrder {y : P // y ≠ x} L₀) {A : {y : P // y ≠ x} → Prop} [DecidablePred A]
    (hlower : ∀ y z : {y : P // y ≠ x}, L₀ y z → A z → A y)
    (y z : {y : P // y ≠ x}) :
    extInsert x L₀ A y.1 z.1 ↔ L₀ y z := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with hlt | ⟨_, hle⟩
    · rw [rankInsert_of_ne A y.2, rankInsert_of_ne A z.2] at hlt
      by_cases hAy : A y <;> by_cases hAz : A z
      · simp [hAy, hAz] at hlt
      · exact (hL₀.total y z).resolve_right fun hzy ↦ hAz (hlower z y hzy hAy)
      · simp [hAy, hAz] at hlt
      · simp [hAy, hAz] at hlt
    · exact hle y.2 z.2
  · rw [extInsert, rankInsert_of_ne A y.2, rankInsert_of_ne A z.2]
    by_cases hAy : A y <;> by_cases hAz : A z
    · exact Or.inr ⟨by simp [hAy, hAz], fun _ _ ↦ h⟩
    · exact Or.inl (by simp [hAy, hAz])
    · exact absurd (hlower y z h hAz) hAy
    · exact Or.inr ⟨by simp [hAy, hAz], fun _ _ ↦ h⟩

private lemma card_subtype_ne_add_one {P : Type*} [Fintype P] (x : P)
    [Fintype {y : P // y ≠ x}] :
    Fintype.card {y : P // y ≠ x} + 1 = Fintype.card P := by
  classical
  let e : P ≃ Option {y : P // y ≠ x} :=
    { toFun := fun y ↦ if hy : y = x then none else some ⟨y, hy⟩
      invFun := fun o ↦ match o with | none => x | some y => y.1
      left_inv := fun y ↦ by by_cases hy : y = x <;> simp [hy]
      right_inv := fun o ↦ by
        rcases o with _ | ⟨y, hy⟩
        · simp
        · simp [hy] }
  rw [Fintype.card_congr e, Fintype.card_option]

/-- **Single-element removal lemma (unconditional form)**: for any finite partial order $P$ and
any element $x \in P$, removing $x$ reduces the order dimension by at most $1$ above $1$:
$\dim(P) \le \max\bigl(1, \dim(P \setminus \{x\})\bigr) + 1$. -/
theorem posetDim_le_max_one_add_one_sub {P : Type*} [PartialOrder P] [Finite P] (x : P) :
    posetDim P ≤ max 1 (posetDim {y : P // y ≠ x}) + 1 := by
  classical
  have := Fintype.ofFinite P
  rcases Nat.eq_zero_or_pos (posetDim {y : P // y ≠ x}) with hd0 | hdpos
  · have hsub : Subsingleton {y : P // y ≠ x} := posetDim_eq_zero_iff.mp hd0
    have hcardQ : Fintype.card {y : P // y ≠ x} ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr hsub
    have hcardP : Fintype.card P ≤ 2 := by
      have h := card_subtype_ne_add_one x
      omega
    calc
      posetDim P ≤ Nat.card P := posetDim_le_natCard P
      _ = Fintype.card P := Nat.card_eq_fintype_card
      _ ≤ 2 := hcardP
      _ = max 1 (posetDim {y : P // y ≠ x}) + 1 := by simp [hd0]
  · obtain ⟨L, hL⟩ := exists_isRealizer_posetDim {y : P // y ≠ x}
    let Q := {y : P // y ≠ x}
    let A₀ : Q → Prop := fun y ↦ y.1 < x
    let A₁ : Q → Prop := fun y ↦ ¬ x ≤ y.1
    let A_rem : ∀ i : Fin (posetDim Q), Q → Prop := fun i y ↦ ∃ z : Q, z.1 < x ∧ L i y z
    let M : Fin (posetDim Q + 1) → P → P → Prop := fun r ↦
      if r.1 = 0 then extInsert x (L ⟨0, hdpos⟩) A₀
      else if r.1 = 1 then extInsert x (L ⟨0, hdpos⟩) A₁
      else if hr : r.1 - 1 < posetDim Q then
        extInsert x (L ⟨r.1 - 1, hr⟩) (A_rem ⟨r.1 - 1, hr⟩)
      else extInsert x (L ⟨0, hdpos⟩) A₀
    have hM₀ : M ⟨0, Nat.zero_lt_succ (posetDim Q)⟩ = extInsert x (L ⟨0, hdpos⟩) A₀ := by
      simp [M]
    have hM₁ : M ⟨1, Nat.succ_lt_succ hdpos⟩ = extInsert x (L ⟨0, hdpos⟩) A₁ := by
      simp [M]
    have hMi : ∀ (i : Fin (posetDim Q)) (_ : 1 ≤ i.1),
        M ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ = extInsert x (L i) (A_rem i) := fun i hi ↦ by
      have hne0 : i.1 + 1 ≠ 0 := by omega
      have hne1 : i.1 + 1 ≠ 1 := by omega
      have hlt : i.1 + 1 - 1 < posetDim Q := by dsimp; omega
      have hidx : (⟨i.1 + 1 - 1, hlt⟩ : Fin (posetDim Q)) = i := Fin.ext rfl
      have hcongr : ∀ j₁ j₂ : Fin (posetDim Q), j₁ = j₂ →
          extInsert x (L j₁) (A_rem j₁) = extInsert x (L j₂) (A_rem j₂) := by
        rintro j₁ _ rfl; rfl
      simp only [M, hne0, ↓reduceIte, hne1, hlt, ↓reduceDIte]
      exact hcongr _ i hidx
    have hlin₀ : IsLinearOrder P (extInsert x (L ⟨0, hdpos⟩) A₀) :=
      isLinearOrder_extInsert (hL.isLinearOrder ⟨0, hdpos⟩) A₀
    have hle₀ : ((· ≤ ·) : P → P → Prop) ≤ extInsert x (L ⟨0, hdpos⟩) A₀ :=
      le_extInsert (fun _ _ h ↦ hL.le_of_le ⟨0, hdpos⟩ h) (fun _ h ↦ h)
        (fun _ h hx ↦ lt_asymm h hx) (fun _ _ hyz hzx ↦ lt_of_le_of_lt hyz hzx)
    have hlin₁ : IsLinearOrder P (extInsert x (L ⟨0, hdpos⟩) A₁) :=
      isLinearOrder_extInsert (hL.isLinearOrder ⟨0, hdpos⟩) A₁
    have hle₁ : ((· ≤ ·) : P → P → Prop) ≤ extInsert x (L ⟨0, hdpos⟩) A₁ :=
      le_extInsert (fun _ _ h ↦ hL.le_of_le ⟨0, hdpos⟩ h) (fun _ h ↦ not_le_of_gt h)
        (fun _ h hle ↦ hle h.le) (fun _ _ hyz hzx hxy ↦ hzx (hxy.trans hyz))
    have hlin_rem : ∀ i : Fin (posetDim Q), IsLinearOrder P (extInsert x (L i) (A_rem i)) :=
      fun i ↦ isLinearOrder_extInsert (hL.isLinearOrder i) (A_rem i)
    have hle_rem :
        ∀ i : Fin (posetDim Q), ((· ≤ ·) : P → P → Prop) ≤ extInsert x (L i) (A_rem i) := by
      intro i
      refine le_extInsert (fun _ _ h ↦ hL.le_of_le i h)
        (fun y hy ↦ ⟨y, hy, (hL.isLinearOrder i).refl y⟩)
        (fun y hy ⟨z, hz, hyz⟩ ↦ ?_)
        (fun y z hyz ⟨w, hw, hzw⟩ ↦
          ⟨w, hw, (hL.isLinearOrder i).trans y z w (hL.le_of_le i hyz) hzw⟩)
      have hzy : z ≤ y := Subtype.mk_le_mk.mpr (le_of_lt (hz.trans hy))
      have heq : y = z := (hL.isLinearOrder i).antisymm y z hyz (hL.le_of_le i hzy)
      exact lt_irrefl z.1 (heq ▸ hz.trans hy)
    have hreal : IsRealizer M := by
      refine ⟨fun r ↦ ?_, fun p q ↦ ⟨fun hpq r ↦ ?_, fun hall ↦ ?_⟩⟩
      · dsimp only [M]
        split_ifs with h0 h1 hr
        · exact ⟨hlin₀, hle₀⟩
        · exact ⟨hlin₁, hle₁⟩
        · exact ⟨hlin_rem ⟨r.1 - 1, hr⟩, hle_rem ⟨r.1 - 1, hr⟩⟩
        · exact ⟨hlin₀, hle₀⟩
      · dsimp only [M]
        split_ifs with h0 h1 hr
        · exact hle₀ p q hpq
        · exact hle₁ p q hpq
        · exact hle_rem ⟨r.1 - 1, hr⟩ p q hpq
        · exact hle₀ p q hpq
      · by_cases hp : p = x <;> by_cases hq : q = x
        · subst hp; subst hq; exact le_rfl
        · subst hp
          have h1 := hall ⟨1, Nat.succ_lt_succ hdpos⟩
          rw [hM₁, extInsert, rankInsert_self, rankInsert_of_ne A₁ hq] at h1
          by_cases hAq : A₁ ⟨q, hq⟩
          · rcases h1 with hlt | ⟨heq, _⟩
            · simp [hAq] at hlt
            · simp [hAq] at heq
          · exact not_not.mp hAq
        · subst hq
          have h0 := hall ⟨0, Nat.zero_lt_succ (posetDim Q)⟩
          rw [hM₀, extInsert, rankInsert_self, rankInsert_of_ne A₀ hp] at h0
          by_cases hAp : A₀ ⟨p, hp⟩
          · exact le_of_lt hAp
          · rcases h0 with hlt | ⟨heq, _⟩
            · simp [hAp] at hlt
            · simp [hAp] at heq
        · have hLall : ∀ i : Fin (posetDim Q), L i ⟨p, hp⟩ ⟨q, hq⟩ := by
            intro i
            rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
            · have hi : i = ⟨0, hdpos⟩ := Fin.ext hi0
              subst hi
              have h0 := hall ⟨0, Nat.zero_lt_succ (posetDim Q)⟩
              have h1 := hall ⟨1, Nat.succ_lt_succ hdpos⟩
              rw [hM₀] at h0; rw [hM₁] at h1
              rcases h0 with hlt0 | ⟨_, hle0⟩
              · rw [rankInsert_of_ne A₀ hp, rankInsert_of_ne A₀ hq] at hlt0
                have hAp : A₀ ⟨p, hp⟩ := by
                  by_contra hnp
                  have : (if A₀ ⟨p, hp⟩ then 0 else 2) = 2 := by simp [hnp]
                  rw [this] at hlt0
                  split_ifs at hlt0 <;> omega
                have hnAq : ¬ A₀ ⟨q, hq⟩ := by
                  by_contra hnq
                  simp [hAp, hnq] at hlt0
                have hAp₁ : A₁ ⟨p, hp⟩ := not_le_of_gt hAp
                rcases h1 with hlt1 | ⟨_, hle1⟩
                · rw [rankInsert_of_ne A₁ hp, rankInsert_of_ne A₁ hq] at hlt1
                  have hnAq₁ : ¬ A₁ ⟨q, hq⟩ := by
                    by_contra hnq₁
                    simp [hAp₁, hnq₁] at hlt1
                  have hxq : x ≤ q := not_not.mp hnAq₁
                  exact hL.le_of_le ⟨0, hdpos⟩
                    (Subtype.mk_le_mk.mpr ((le_of_lt hAp).trans hxq))
                · exact hle1 hp hq
              · exact hle0 hp hq
            · have hi := hall ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
              rw [hMi i hipos] at hi
              exact (extInsert_coe_iff_of_lower (hL.isLinearOrder i)
                (fun y z hyz ⟨w, hw, hzw⟩ ↦
                  ⟨w, hw, (hL.isLinearOrder i).trans y z w hyz hzw⟩)
                ⟨p, hp⟩ ⟨q, hq⟩).mp hi
          exact hL.le_iff.mpr hLall
    have hle_succ : posetDim P ≤ posetDim Q + 1 :=
      posetDim_le_iff_exists_isRealizer.mpr ⟨M, hreal⟩
    simpa [Q, Nat.max_eq_right hdpos] using hle_succ

/-- **Single-element removal lemma**: if $\lvert P \rvert \ge 3$, removing any element $x \in P$
reduces the order dimension by at most $1$: $\dim(P) \le \dim(P \setminus \{x\}) + 1$. -/
theorem posetDim_le_sub_add_one {P : Type*} [PartialOrder P] [Fintype P] (x : P)
    (hcard : 3 ≤ Fintype.card P) : posetDim P ≤ posetDim {y : P // y ≠ x} + 1 := by
  classical
  have hsub : 2 ≤ Fintype.card {y : P // y ≠ x} := by
    have h := card_subtype_ne_add_one x
    omega
  have hnt : Nontrivial {y : P // y ≠ x} := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos : 1 ≤ posetDim {y : P // y ≠ x} := posetDim_pos_iff.mpr hnt
  simpa [Nat.max_eq_right hpos] using posetDim_le_max_one_add_one_sub x

end PointRemoval

/-! ### Antichain-complement bound and Hiraguchi's inequality -/

section HiraguchiInequality

private lemma isLinearOrder_lexRank {P : Type*} (r : P → ℕ) {cmp : P → P → Prop}
    (hcmp : IsLinearOrder P cmp) :
    IsLinearOrder P (fun p q ↦ r p < r q ∨ (r p = r q ∧ cmp p q)) where
  refl p := Or.inr ⟨rfl, hcmp.refl p⟩
  trans p q s hpq hqs := by
    rcases hpq with hpq | ⟨hr₁, hpq⟩ <;> rcases hqs with hqs | ⟨hr₂, hqs⟩
    · exact Or.inl (lt_trans hpq hqs)
    · exact Or.inl (hr₂ ▸ hpq)
    · exact Or.inl (hr₁.symm ▸ hqs)
    · exact Or.inr ⟨hr₁.trans hr₂, hcmp.trans p q s hpq hqs⟩
  antisymm p q hpq hqp := by
    rcases hpq with hpq | ⟨hr₁, hpq⟩ <;> rcases hqp with hqp | ⟨hr₂, hqp⟩
    · exact absurd hpq (lt_asymm hqp)
    · exact absurd hpq (by rw [hr₂]; exact lt_irrefl _)
    · exact absurd hqp (by rw [hr₁]; exact lt_irrefl _)
    · exact hcmp.antisymm p q hpq hqp
  total p q := by
    rcases lt_trichotomy (r p) (r q) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact (hcmp.total p q).imp (fun h ↦ Or.inr ⟨heq, h⟩) (fun h ↦ Or.inr ⟨heq.symm, h⟩)
    · exact Or.inr (Or.inl hgt)

private lemma posetDim_le_two_of_blockRank {P : Type*} [PartialOrder P] [Finite P] {k : ℕ}
    (blk : P → Fin k) (f₀ f₁ : Fin k → ℕ)
    (hf₀ : Function.Injective f₀) (hf₁ : Function.Injective f₁)
    (hlt : ∀ p q : P, p < q → f₀ (blk p) < f₀ (blk q) ∧ f₁ (blk p) < f₁ (blk q))
    (himp : ∀ p q : P, f₀ (blk p) < f₀ (blk q) → f₁ (blk p) < f₁ (blk q) → p ≤ q) :
    posetDim P ≤ 2 := by
  have := Fintype.ofFinite P
  let e : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let cmp₀ : P → P → Prop := fun p q ↦ e p ≤ e q
  let cmp₁ : P → P → Prop := fun p q ↦ e q ≤ e p
  have hcmp₀ : IsLinearOrder P cmp₀ :=
    { refl := fun _ ↦ le_rfl
      trans := fun _ _ _ ↦ le_trans
      antisymm := fun _ _ h₁ h₂ ↦ e.injective (le_antisymm h₁ h₂)
      total := fun p q ↦ le_total (e p) (e q) }
  have hcmp₁ : IsLinearOrder P cmp₁ :=
    { refl := fun _ ↦ le_rfl
      trans := fun _ _ _ h₁ h₂ ↦ le_trans h₂ h₁
      antisymm := fun _ _ h₁ h₂ ↦ e.injective (le_antisymm h₂ h₁)
      total := fun p q ↦ le_total (e q) (e p) }
  let L : Fin 2 → P → P → Prop
    | 0 => fun p q ↦ f₀ (blk p) < f₀ (blk q) ∨ (f₀ (blk p) = f₀ (blk q) ∧ cmp₀ p q)
    | 1 => fun p q ↦ f₁ (blk p) < f₁ (blk q) ∨ (f₁ (blk p) = f₁ (blk q) ∧ cmp₁ p q)
  have hlin : ∀ i : Fin 2, IsLinearOrder P (L i) := fun i ↦ by
    fin_cases i
    · exact isLinearOrder_lexRank (fun p ↦ f₀ (blk p)) hcmp₀
    · exact isLinearOrder_lexRank (fun p ↦ f₁ (blk p)) hcmp₁
  refine posetDim_le_iff_exists_isRealizer.mpr ⟨L, IsRealizer.of_forall_isLinearOrder hlin ?_⟩
  intro p q
  refine ⟨fun hpq i ↦ ?_, fun hall ↦ ?_⟩
  · rcases eq_or_lt_of_le hpq with rfl | hpq_lt
    · exact (hlin i).refl p
    · have h := hlt p q hpq_lt
      fin_cases i
      · exact Or.inl h.1
      · exact Or.inl h.2
  · have h0 := hall 0
    have h1 := hall 1
    dsimp only [L] at h0 h1
    rcases h0 with hlt0 | ⟨heq0, hcmp0⟩
    · rcases h1 with hlt1 | ⟨heq1, _⟩
      · exact himp p q hlt0 hlt1
      · exact absurd (congrArg f₀ (hf₁ heq1)) (ne_of_lt hlt0)
    · have hblk : blk p = blk q := hf₀ heq0
      have heq1 : f₁ (blk p) = f₁ (blk q) := congrArg f₁ hblk
      rcases h1 with hlt1 | ⟨_, hcmp1⟩
      · exact absurd heq1 (ne_of_lt hlt1)
      · exact le_of_eq (e.injective (le_antisymm hcmp0 hcmp1))

private def singRank₀ : Fin 4 → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3

private def singRank₁ : Fin 4 → ℕ
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0

private lemma singRank_lt (u v : Fin 4) (h0 : singRank₀ u < singRank₀ v)
    (h1 : singRank₁ u < singRank₁ v) :
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) := by
  revert u v h0 h1; decide

private lemma posetDim_le_two_of_compl_eq_singleton {P : Type*} [PartialOrder P] [Finite P]
    {A : Finset P} (hA : IsAntichain (· ≤ ·) (A : Set P)) {x : P}
    (hcov : ∀ p : P, p ≠ x → p ∈ A) :
    posetDim P ≤ 2 := by
  classical
  let blk : P → Fin 4 := fun p ↦
    if p < x then 0 else if p = x then 1 else if x < p then 2 else 3
  have hf₀ : Function.Injective singRank₀ := by decide
  have hf₁ : Function.Injective singRank₁ := by decide
  refine posetDim_le_two_of_blockRank blk singRank₀ singRank₁ hf₀ hf₁
    (fun p q hpq ↦ ?_) (fun p q h0 h1 ↦ ?_)
  · by_cases hpx : p = x
    · subst hpx
      have hbp : blk p = 1 := by simp [blk]
      have hbq : blk q = 2 := by simp [blk, lt_asymm hpq, ne_of_gt hpq, hpq]
      simp [hbp, hbq, singRank₀, singRank₁]
    · by_cases hqx : q = x
      · subst hqx
        have hbp : blk p = 0 := by simp [blk, hpq]
        have hbq : blk q = 1 := by simp [blk]
        simp [hbp, hbq, singRank₀, singRank₁]
      · exact absurd hpq.le (hA (hcov p hpx) (hcov q hqx) (ne_of_lt hpq))
  · have hpx : blk p = 0 → p < x := fun h ↦ by
      by_contra hnot; dsimp only [blk] at h; split_ifs at h <;> simp_all
    have hpeqx : blk p = 1 → p = x := fun h ↦ by
      by_contra hnot; dsimp only [blk] at h; split_ifs at h <;> simp_all
    have hqx : blk q = 2 → x < q := fun h ↦ by
      by_contra hnot; dsimp only [blk] at h; split_ifs at h <;> simp_all
    have hqeqx : blk q = 1 → q = x := fun h ↦ by
      by_contra hnot; dsimp only [blk] at h; split_ifs at h <;> simp_all
    rcases singRank_lt (blk p) (blk q) h0 h1 with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact le_of_lt (lt_of_lt_of_eq (hpx hp) (hqeqx hq).symm)
    · exact le_of_lt ((hpx hp).trans (hqx hq))
    · exact le_of_lt (lt_of_eq_of_lt (hpeqx hp) (hqx hq))

private def pairLtRank₀ : Fin 8 → ℕ
  | 0 => 2 | 1 => 4 | 2 => 1 | 3 => 3 | 4 => 5 | 5 => 0 | 6 => 6 | 7 => 7

private def pairLtRank₁ : Fin 8 → ℕ
  | 0 => 2 | 1 => 6 | 2 => 1 | 3 => 4 | 4 => 7 | 5 => 5 | 6 => 3 | 7 => 0

private lemma pairLtRank_lt (u v : Fin 8) (h0 : pairLtRank₀ u < pairLtRank₀ v)
    (h1 : pairLtRank₁ u < pairLtRank₁ v) :
    (u = 0 ∧ (v = 1 ∨ v = 3 ∨ v = 4 ∨ v = 6)) ∨
    (u = 1 ∧ v = 4) ∨
    (u = 2 ∧ (v = 0 ∨ v = 1)) ∨
    (u = 3 ∧ v = 1) ∨
    (u = 5 ∧ v = 1) ∨
    (u = 2 ∧ (v = 3 ∨ v = 4 ∨ v = 6)) ∨
    (u = 3 ∧ v = 4) ∨
    (u = 5 ∧ v = 4) := by
  revert u v h0 h1; decide

private lemma posetDim_le_two_of_compl_eq_pair_lt {P : Type*} [PartialOrder P] [Finite P]
    {A : Finset P} (hA : IsAntichain (· ≤ ·) (A : Set P)) {x y : P}
    (hxy : x < y) (hcov : ∀ p : P, p ≠ x → p ≠ y → p ∈ A) :
    posetDim P ≤ 2 := by
  classical
  let blk : P → Fin 8 := fun p ↦
    if p = x then 0
    else if p = y then 1
    else if p < x then 2
    else if x < p ∧ p < y then 3
    else if y < p then 4
    else if ¬ p ≤ x ∧ ¬ x ≤ p ∧ p < y then 5
    else if x < p ∧ ¬ p ≤ y ∧ ¬ y ≤ p then 6
    else 7
  have hf₀ : Function.Injective pairLtRank₀ := by decide
  have hf₁ : Function.Injective pairLtRank₁ := by decide
  have hblk_spec : ∀ p : P,
      (blk p = 0 ∧ p = x) ∨
      (blk p = 1 ∧ p = y) ∨
      (blk p = 2 ∧ p < x) ∨
      (blk p = 3 ∧ x < p ∧ p < y) ∨
      (blk p = 4 ∧ y < p) ∨
      (blk p = 5 ∧ ¬ p ≤ x ∧ ¬ x ≤ p ∧ p < y) ∨
      (blk p = 6 ∧ x < p ∧ ¬ p ≤ y ∧ ¬ y ≤ p) ∨
      blk p = 7 := fun p ↦ by
    dsimp only [blk]
    split_ifs with h0 h1 h2 h3 h4 h5 h6
    · exact Or.inl ⟨rfl, h0⟩
    · exact Or.inr (Or.inl ⟨rfl, h1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h3⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h4⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h5⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h6⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  have hblk_zero : ∀ {p : P}, blk p = 0 → p = x := fun {p} h ↦ by
    rcases hblk_spec p with ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
        ⟨h', _⟩ | h'
    · rfl
    all_goals exact absurd (h'.symm.trans h) (by decide)
  have hblk_one : ∀ {p : P}, blk p = 1 → p = y := fun {p} h ↦ by
    rcases hblk_spec p with ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
        ⟨h', _⟩ | h'
    · exact absurd (h'.symm.trans h) (by decide)
    · rfl
    all_goals exact absurd (h'.symm.trans h) (by decide)
  have hblk_two : ∀ {p : P}, blk p = 2 → p < x := fun {p} h ↦ by
    rcases hblk_spec p with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hp⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
        ⟨h', _⟩ | h'
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact hp
    all_goals exact absurd (h'.symm.trans h) (by decide)
  have hblk_three : ∀ {p : P}, blk p = 3 → x < p ∧ p < y := fun {p} h ↦ by
    rcases hblk_spec p with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hp⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
        ⟨h', _⟩ | h'
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact hp
    all_goals exact absurd (h'.symm.trans h) (by decide)
  have hblk_four : ∀ {p : P}, blk p = 4 → y < p := fun {p} h ↦ by
    rcases hblk_spec p with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hp⟩ | ⟨h', _⟩ |
        ⟨h', _⟩ | h'
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact hp
    all_goals exact absurd (h'.symm.trans h) (by decide)
  have hblk_five : ∀ {p : P}, blk p = 5 → ¬ p ≤ x ∧ ¬ x ≤ p ∧ p < y := fun {p} h ↦ by
    rcases hblk_spec p with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hp⟩ |
        ⟨h', _⟩ | h'
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact hp
    all_goals exact absurd (h'.symm.trans h) (by decide)
  have hblk_six : ∀ {p : P}, blk p = 6 → x < p ∧ ¬ p ≤ y ∧ ¬ y ≤ p := fun {p} h ↦ by
    rcases hblk_spec p with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
        ⟨_, hp⟩ | h'
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact hp
    · exact absurd (h'.symm.trans h) (by decide)
  have hmem_of_two_le : ∀ {p : P}, 2 ≤ (blk p).1 → p ∈ A := fun {p} hp ↦
    hcov p (fun hpx ↦ by subst hpx; simp [blk] at hp)
      (fun hpy ↦ by subst hpy; simp [blk, hxy.ne'] at hp)
  refine posetDim_le_two_of_blockRank blk pairLtRank₀ pairLtRank₁ hf₀ hf₁
    (fun p q hpq ↦ ?_) (fun p q h0 h1 ↦ ?_)
  · have hx_lt : ∀ {q : P}, x < q → q ≠ y → blk q = 3 ∨ blk q = 4 ∨ blk q = 6 := by
      intro q hxq hqy
      have hqx : q ≠ x := ne_of_gt hxq
      have hn1 : ¬ q < x := lt_asymm hxq
      by_cases hqy_lt : q < y
      · left; simp [blk, hqx, hqy, hn1, hxq, hqy_lt]
      · by_cases hyq_lt : y < q
        · right; left; simp [blk, hqx, hqy, hn1, hxq, hqy_lt, hyq_lt]
        · right; right
          have h1 : ¬ q ≤ y := fun h ↦ hqy_lt (lt_of_le_of_ne h hqy)
          have h2 : ¬ y ≤ q := fun h ↦ hyq_lt (lt_of_le_of_ne h hqy.symm)
          simp [blk, hqx, hqy, hn1, hxq, hqy_lt, hyq_lt, h1, h2]
    have hlt_y : ∀ {p : P}, p < y → p ≠ x → blk p = 2 ∨ blk p = 3 ∨ blk p = 5 := by
      intro p hpy hpx
      have hpy_ne : p ≠ y := ne_of_lt hpy
      by_cases hpx_lt : p < x
      · left; simp [blk, hpx, hpy_ne, hpx_lt]
      · by_cases hxp_lt : x < p
        · right; left; simp [blk, hpx, hpy_ne, hpx_lt, hxp_lt, hpy]
        · right; right
          have h1 : ¬ p ≤ x := fun h ↦ hpx_lt (lt_of_le_of_ne h hpx)
          have h2 : ¬ x ≤ p := fun h ↦ hxp_lt (lt_of_le_of_ne h hpx.symm)
          simp [blk, hpx, hpy_ne, hpx_lt, hxp_lt, hpy, lt_asymm hpy, h1, h2]
    by_cases hpx : p = x
    · subst hpx
      have hbp : blk p = 0 := by simp [blk]
      by_cases hqy : q = y
      · subst hqy; have hbq : blk q = 1 := by simp [blk, hxy.ne']
        simp [hbp, hbq, pairLtRank₀, pairLtRank₁]
      · rcases hx_lt hpq hqy with hq3 | hq4 | hq6
        · simp [hbp, hq3, pairLtRank₀, pairLtRank₁]
        · simp [hbp, hq4, pairLtRank₀, pairLtRank₁]
        · simp [hbp, hq6, pairLtRank₀, pairLtRank₁]
    · by_cases hpy : p = y
      · subst hpy
        have hbp : blk p = 1 := by simp [blk, hxy.ne']
        have hqx : q ≠ x := fun heq ↦ lt_asymm hxy (heq ▸ hpq)
        have hnqx : ¬ q < x := fun h ↦ lt_asymm (hxy.trans hpq) h
        have hnxq : ¬ (x < q ∧ q < p) := fun h ↦ lt_asymm hpq h.2
        have hbq : blk q = 4 := by simp [blk, hqx, ne_of_gt hpq, hnqx, hnxq, hpq]
        simp [hbp, hbq, pairLtRank₀, pairLtRank₁]
      · by_cases hqx : q = x
        · subst hqx
          have hbq : blk q = 0 := by simp [blk]
          have hbp : blk p = 2 := by simp [blk, hpx, hpy, hpq]
          simp [hbp, hbq, pairLtRank₀, pairLtRank₁]
        · by_cases hqy : q = y
          · subst hqy
            have hbq : blk q = 1 := by simp [blk, hxy.ne']
            rcases hlt_y hpq hpx with hp2 | hp3 | hp5
            · simp [hp2, hbq, pairLtRank₀, pairLtRank₁]
            · simp [hp3, hbq, pairLtRank₀, pairLtRank₁]
            · simp [hp5, hbq, pairLtRank₀, pairLtRank₁]
          · exact absurd hpq.le (hA (hcov p hpx hpy) (hcov q hqx hqy) (ne_of_lt hpq))
  · have anti_elim : ∀ {a b : P}, 2 ≤ (blk a).1 → 2 ≤ (blk b).1 → a < b → False :=
      fun ha hb hab ↦ absurd hab.le (hA (hmem_of_two_le ha) (hmem_of_two_le hb) (ne_of_lt hab))
    rcases pairLtRank_lt (blk p) (blk q) h0 h1 with
      ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rcases hq with hq | hq | hq | hq
      · exact le_of_lt (lt_of_eq_of_lt (hblk_zero hp) (lt_of_lt_of_eq hxy (hblk_one hq).symm))
      · exact le_of_lt (hblk_zero hp ▸ (hblk_three hq).1)
      · exact le_of_lt (hblk_zero hp ▸ (hxy.trans (hblk_four hq)))
      · exact le_of_lt (hblk_zero hp ▸ (hblk_six hq).1)
    · exact le_of_lt (hblk_one hp ▸ (hblk_four hq))
    · rcases hq with hq | hq
      · exact le_of_lt (lt_of_lt_of_eq (hblk_two hp) (hblk_zero hq).symm)
      · exact le_of_lt ((hblk_two hp).trans (lt_of_lt_of_eq hxy (hblk_one hq).symm))
    · exact le_of_lt (lt_of_lt_of_eq (hblk_three hp).2 (hblk_one hq).symm)
    · exact le_of_lt (lt_of_lt_of_eq (hblk_five hp).2.2 (hblk_one hq).symm)
    · rcases hq with hq | hq | hq
      · exact False.elim (anti_elim (by simp [hp]) (by simp [hq])
          ((hblk_two hp).trans (hblk_three hq).1))
      · exact False.elim (anti_elim (by simp [hp]) (by simp [hq])
          ((hblk_two hp).trans (hxy.trans (hblk_four hq))))
      · exact False.elim (anti_elim (by simp [hp]) (by simp [hq])
          ((hblk_two hp).trans (hblk_six hq).1))
    · exact False.elim (anti_elim (by simp [hp]) (by simp [hq])
        ((hblk_three hp).2.trans (hblk_four hq)))
    · exact False.elim (anti_elim (by simp [hp]) (by simp [hq])
        ((hblk_five hp).2.2.trans (hblk_four hq)))

private def pairIncRank₀ : Fin 9 → ℕ
  | 0 => 2 | 1 => 5 | 2 => 1 | 3 => 0 | 4 => 4 | 5 => 3 | 6 => 7 | 7 => 6 | 8 => 8

private def pairIncRank₁ : Fin 9 → ℕ
  | 0 => 6 | 1 => 3 | 2 => 2 | 3 => 5 | 4 => 1 | 5 => 8 | 6 => 4 | 7 => 7 | 8 => 0

private lemma pairIncRank_lt (u v : Fin 9) (h0 : pairIncRank₀ u < pairIncRank₀ v)
    (h1 : pairIncRank₁ u < pairIncRank₁ v) :
    (u = 0 ∧ (v = 5 ∨ v = 7)) ∨
    (u = 1 ∧ (v = 6 ∨ v = 7)) ∨
    (u = 2 ∧ (v = 0 ∨ v = 1)) ∨
    (u = 3 ∧ v = 0) ∨
    (u = 4 ∧ v = 1) ∨
    (u = 2 ∧ (v = 5 ∨ v = 6 ∨ v = 7)) ∨
    (u = 3 ∧ (v = 5 ∨ v = 7)) ∨
    (u = 4 ∧ (v = 6 ∨ v = 7)) := by
  revert u v h0 h1; decide

private lemma posetDim_le_two_of_compl_eq_pair_incomp {P : Type*} [PartialOrder P] [Finite P]
    {A : Finset P} (hA : IsAntichain (· ≤ ·) (A : Set P)) {x y : P}
    (hne_xy : x ≠ y) (hnxy : ¬ x ≤ y) (hnyx : ¬ y ≤ x)
    (hcov : ∀ p : P, p ≠ x → p ≠ y → p ∈ A) :
    posetDim P ≤ 2 := by
  classical
  let blk : P → Fin 9 := fun p ↦
    if p = x then 0
    else if p = y then 1
    else if p < x ∧ p < y then 2
    else if p < x ∧ ¬ p ≤ y ∧ ¬ y ≤ p then 3
    else if ¬ p ≤ x ∧ ¬ x ≤ p ∧ p < y then 4
    else if x < p ∧ ¬ p ≤ y ∧ ¬ y ≤ p then 5
    else if ¬ p ≤ x ∧ ¬ x ≤ p ∧ y < p then 6
    else if x < p ∧ y < p then 7
    else 8
  have hf₀ : Function.Injective pairIncRank₀ := by decide
  have hf₁ : Function.Injective pairIncRank₁ := by decide
  have hblk_spec : ∀ p : P,
      (blk p = 0 ∧ p = x) ∨
      (blk p = 1 ∧ p = y) ∨
      (blk p = 2 ∧ p < x ∧ p < y) ∨
      (blk p = 3 ∧ p < x ∧ ¬ p ≤ y ∧ ¬ y ≤ p) ∨
      (blk p = 4 ∧ ¬ p ≤ x ∧ ¬ x ≤ p ∧ p < y) ∨
      (blk p = 5 ∧ x < p ∧ ¬ p ≤ y ∧ ¬ y ≤ p) ∨
      (blk p = 6 ∧ ¬ p ≤ x ∧ ¬ x ≤ p ∧ y < p) ∨
      (blk p = 7 ∧ x < p ∧ y < p) ∨
      blk p = 8 := fun p ↦ by
    dsimp only [blk]
    split_ifs with h0 h1 h2 h3 h4 h5 h6 h7
    · exact Or.inl ⟨rfl, h0⟩
    · exact Or.inr (Or.inl ⟨rfl, h1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h3⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h4⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h5⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h6⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h7⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
  have hblk_zero : ∀ {p : P}, blk p = 0 → p = x := fun {p} h ↦ by
    rcases hblk_spec p with ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
        ⟨h', _⟩ | ⟨h', _⟩ | h'
    · rfl
    all_goals exact absurd (h'.symm.trans h) (by decide)
  have hblk_one : ∀ {p : P}, blk p = 1 → p = y := fun {p} h ↦ by
    rcases hblk_spec p with ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
        ⟨h', _⟩ | ⟨h', _⟩ | h'
    · exact absurd (h'.symm.trans h) (by decide)
    · rfl
    all_goals exact absurd (h'.symm.trans h) (by decide)
  have hblk_two : ∀ {p : P}, blk p = 2 → p < x ∧ p < y := fun {p} h ↦ by
    rcases hblk_spec p with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hp⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
        ⟨h', _⟩ | ⟨h', _⟩ | h'
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact hp
    all_goals exact absurd (h'.symm.trans h) (by decide)
  have hblk_three : ∀ {p : P}, blk p = 3 → p < x ∧ ¬ p ≤ y ∧ ¬ y ≤ p := fun {p} h ↦ by
    rcases hblk_spec p with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hp⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
        ⟨h', _⟩ | ⟨h', _⟩ | h'
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact hp
    all_goals exact absurd (h'.symm.trans h) (by decide)
  have hblk_four : ∀ {p : P}, blk p = 4 → ¬ p ≤ x ∧ ¬ x ≤ p ∧ p < y := fun {p} h ↦ by
    rcases hblk_spec p with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hp⟩ | ⟨h', _⟩ |
        ⟨h', _⟩ | ⟨h', _⟩ | h'
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact hp
    all_goals exact absurd (h'.symm.trans h) (by decide)
  have hblk_five : ∀ {p : P}, blk p = 5 → x < p ∧ ¬ p ≤ y ∧ ¬ y ≤ p := fun {p} h ↦ by
    rcases hblk_spec p with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hp⟩ |
        ⟨h', _⟩ | ⟨h', _⟩ | h'
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact hp
    all_goals exact absurd (h'.symm.trans h) (by decide)
  have hblk_six : ∀ {p : P}, blk p = 6 → ¬ p ≤ x ∧ ¬ x ≤ p ∧ y < p := fun {p} h ↦ by
    rcases hblk_spec p with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
        ⟨_, hp⟩ | ⟨h', _⟩ | h'
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact hp
    all_goals exact absurd (h'.symm.trans h) (by decide)
  have hblk_seven : ∀ {p : P}, blk p = 7 → x < p ∧ y < p := fun {p} h ↦ by
    rcases hblk_spec p with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ |
        ⟨h', _⟩ | ⟨_, hp⟩ | h'
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact absurd (h'.symm.trans h) (by decide)
    · exact hp
    · exact absurd (h'.symm.trans h) (by decide)
  have hmem_of_two_le : ∀ {p : P}, 2 ≤ (blk p).1 → p ∈ A := fun {p} hp ↦
    hcov p (fun hpx ↦ by subst hpx; simp [blk] at hp)
      (fun hpy ↦ by subst hpy; simp [blk, hne_xy.symm] at hp)
  refine posetDim_le_two_of_blockRank blk pairIncRank₀ pairIncRank₁ hf₀ hf₁
    (fun p q hpq ↦ ?_) (fun p q h0 h1 ↦ ?_)
  · have hx_lt : ∀ {q : P}, x < q → blk q = 5 ∨ blk q = 7 := by
      intro q hxq
      have hqx : q ≠ x := ne_of_gt hxq
      have hqy : q ≠ y := fun heq ↦ hnxy (heq ▸ hxq.le)
      have hn1 : ¬ q < x := lt_asymm hxq
      have hn2 : ¬ q < y := fun h ↦ hnxy (hxq.trans h).le
      by_cases hyq : y < q
      · right
        have hnyq : ¬ (¬ q ≤ y ∧ ¬ y ≤ q) := fun h ↦ h.2 hyq.le
        have hnxq : ¬ (¬ q ≤ x ∧ ¬ x ≤ q) := fun h ↦ h.2 hxq.le
        simp [blk, hqx, hqy, hn1, hxq, hn2, hnyq, hnxq, hyq]
      · left
        have h1 : ¬ q ≤ y := fun h ↦ hnxy (hxq.le.trans h)
        have h2 : ¬ y ≤ q := fun h ↦ hyq (lt_of_le_of_ne h hqy.symm)
        simp [blk, hqx, hqy, hn1, hxq, hn2, h1, h2]
    have hy_lt : ∀ {q : P}, y < q → blk q = 6 ∨ blk q = 7 := by
      intro q hyq
      have hqx : q ≠ x := fun heq ↦ hnyx (heq ▸ hyq.le)
      have hqy : q ≠ y := ne_of_gt hyq
      have hn1 : ¬ q < x := fun h ↦ hnyx (hyq.trans h).le
      have hn2 : ¬ q < y := lt_asymm hyq
      by_cases hxq : x < q
      · right
        have hnyq : ¬ (¬ q ≤ y ∧ ¬ y ≤ q) := fun h ↦ h.2 hyq.le
        have hnxq : ¬ (¬ q ≤ x ∧ ¬ x ≤ q) := fun h ↦ h.2 hxq.le
        simp [blk, hqx, hqy, hn1, hxq, hn2, hnyq, hnxq, hyq]
      · left
        have h1 : ¬ q ≤ x := fun h ↦ hnyx (hyq.le.trans h)
        have h2 : ¬ x ≤ q := fun h ↦ hxq (lt_of_le_of_ne h hqx.symm)
        simp [blk, hqx, hqy, hn1, hxq, hn2, hyq, h1, h2]
    have hlt_x : ∀ {p : P}, p < x → blk p = 2 ∨ blk p = 3 := by
      intro p hpx
      have hpx_ne : p ≠ x := ne_of_lt hpx
      have hpy_ne : p ≠ y := fun heq ↦ hnyx (heq ▸ hpx.le)
      by_cases hpy : p < y
      · left; simp [blk, hpx_ne, hpy_ne, hpx, hpy]
      · right
        have h1 : ¬ p ≤ y := fun h ↦ hpy (lt_of_le_of_ne h hpy_ne)
        have h2 : ¬ y ≤ p := fun h ↦ hnyx (h.trans hpx.le)
        simp [blk, hpx_ne, hpy_ne, hpx, hpy, h1, h2]
    have hlt_y : ∀ {p : P}, p < y → blk p = 2 ∨ blk p = 4 := by
      intro p hpy
      have hpx_ne : p ≠ x := fun heq ↦ hnxy (heq ▸ hpy.le)
      have hpy_ne : p ≠ y := ne_of_lt hpy
      by_cases hpx : p < x
      · left; simp [blk, hpx_ne, hpy_ne, hpx, hpy]
      · right
        have h1 : ¬ p ≤ x := fun h ↦ hpx (lt_of_le_of_ne h hpx_ne)
        have h2 : ¬ x ≤ p := fun h ↦ hnxy (h.trans hpy.le)
        simp [blk, hpx_ne, hpy_ne, hpx, hpy, h1, h2]
    by_cases hpx : p = x
    · subst hpx
      have hbp : blk p = 0 := by simp [blk]
      rcases hx_lt hpq with hq5 | hq7
      · simp [hbp, hq5, pairIncRank₀, pairIncRank₁]
      · simp [hbp, hq7, pairIncRank₀, pairIncRank₁]
    · by_cases hpy : p = y
      · subst hpy
        have hbp : blk p = 1 := by simp [blk, hne_xy.symm]
        rcases hy_lt hpq with hq6 | hq7
        · simp [hbp, hq6, pairIncRank₀, pairIncRank₁]
        · simp [hbp, hq7, pairIncRank₀, pairIncRank₁]
      · by_cases hqx : q = x
        · subst hqx
          have hbq : blk q = 0 := by simp [blk]
          rcases hlt_x hpq with hp2 | hp3
          · simp [hp2, hbq, pairIncRank₀, pairIncRank₁]
          · simp [hp3, hbq, pairIncRank₀, pairIncRank₁]
        · by_cases hqy : q = y
          · subst hqy
            have hbq : blk q = 1 := by simp [blk, hne_xy.symm]
            rcases hlt_y hpq with hp2 | hp4
            · simp [hp2, hbq, pairIncRank₀, pairIncRank₁]
            · simp [hp4, hbq, pairIncRank₀, pairIncRank₁]
          · exact absurd hpq.le (hA (hcov p hpx hpy) (hcov q hqx hqy) (ne_of_lt hpq))
  · have anti_elim : ∀ {a b : P}, 2 ≤ (blk a).1 → 2 ≤ (blk b).1 → a < b → False :=
      fun ha hb hab ↦ absurd hab.le (hA (hmem_of_two_le ha) (hmem_of_two_le hb) (ne_of_lt hab))
    rcases pairIncRank_lt (blk p) (blk q) h0 h1 with
      ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rcases hq with hq | hq
      · exact le_of_lt (hblk_zero hp ▸ (hblk_five hq).1)
      · exact le_of_lt (hblk_zero hp ▸ (hblk_seven hq).1)
    · rcases hq with hq | hq
      · exact le_of_lt (hblk_one hp ▸ (hblk_six hq).2.2)
      · exact le_of_lt (hblk_one hp ▸ (hblk_seven hq).2)
    · rcases hq with hq | hq
      · exact le_of_lt (lt_of_lt_of_eq (hblk_two hp).1 (hblk_zero hq).symm)
      · exact le_of_lt (lt_of_lt_of_eq (hblk_two hp).2 (hblk_one hq).symm)
    · exact le_of_lt (lt_of_lt_of_eq (hblk_three hp).1 (hblk_zero hq).symm)
    · exact le_of_lt (lt_of_lt_of_eq (hblk_four hp).2.2 (hblk_one hq).symm)
    · rcases hq with hq | hq | hq
      · exact False.elim (anti_elim (by simp [hp]) (by simp [hq])
          ((hblk_two hp).1.trans (hblk_five hq).1))
      · exact False.elim (anti_elim (by simp [hp]) (by simp [hq])
          ((hblk_two hp).2.trans (hblk_six hq).2.2))
      · exact False.elim (anti_elim (by simp [hp]) (by simp [hq])
          ((hblk_two hp).1.trans (hblk_seven hq).1))
    · rcases hq with hq | hq
      · exact False.elim (anti_elim (by simp [hp]) (by simp [hq])
          ((hblk_three hp).1.trans (hblk_five hq).1))
      · exact False.elim (anti_elim (by simp [hp]) (by simp [hq])
          ((hblk_three hp).1.trans (hblk_seven hq).1))
    · rcases hq with hq | hq
      · exact False.elim (anti_elim (by simp [hp]) (by simp [hq])
          ((hblk_four hp).2.2.trans (hblk_six hq).2.2))
      · exact False.elim (anti_elim (by simp [hp]) (by simp [hq])
          ((hblk_four hp).2.2.trans (hblk_seven hq).2))

/-- **Antichain-complement bound ($k \le 2$ case)**: if $A \subseteq P$ is an antichain of a
finite partial order $P$ whose complement $P \setminus A$ has at most $2$ elements, then
$\dim(P) \le 2$. -/
theorem posetDim_le_two_of_isAntichain_compl_card_le_two {P : Type*} [PartialOrder P]
    [Fintype P] [DecidableEq P] {A : Finset P} (hA : IsAntichain (· ≤ ·) (A : Set P))
    (hcompl : (Finset.univ \ A).card ≤ 2) : posetDim P ≤ 2 := by
  have hcases : (Finset.univ \ A).card = 0 ∨ (Finset.univ \ A).card = 1 ∨
      (Finset.univ \ A).card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hmem : ∀ p : P, p ∈ A := fun p ↦ by
      by_contra hp
      have hne := Finset.card_pos.mpr ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp⟩⟩
      omega
    refine posetDim_le_two_of_blockRank (fun _ ↦ (0 : Fin 1)) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ _ _ ↦ Subsingleton.elim _ _) (fun _ _ _ ↦ Subsingleton.elim _ _)
      (fun p q hpq ↦ absurd hpq.le (hA (hmem p) (hmem q) (ne_of_lt hpq)))
      (fun _ _ h ↦ absurd h (lt_irrefl 0))
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    have hcov : ∀ p : P, p ≠ x → p ∈ A := fun p hpx ↦ by
      by_contra hp
      have hmem : p ∈ ({x} : Finset P) := hx ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp⟩
      exact hpx (Finset.mem_singleton.mp hmem)
    exact posetDim_le_two_of_compl_eq_singleton hA hcov
  · obtain ⟨x, y, hne, hxy⟩ := Finset.card_eq_two.mp h2
    have hcov : ∀ p : P, p ≠ x → p ≠ y → p ∈ A := fun p hpx hpy ↦ by
      by_contra hp
      have hmem : p ∈ ({x, y} : Finset P) := hxy ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp⟩
      rcases Finset.mem_insert.mp hmem with rfl | hp'
      · exact hpx rfl
      · exact hpy (Finset.mem_singleton.mp hp')
    by_cases hle₁ : x ≤ y
    · exact posetDim_le_two_of_compl_eq_pair_lt hA (lt_of_le_of_ne hle₁ hne) hcov
    · by_cases hle₂ : y ≤ x
      · exact posetDim_le_two_of_compl_eq_pair_lt hA (lt_of_le_of_ne hle₂ hne.symm)
          fun p hpy hpx ↦ hcov p hpx hpy
      · exact posetDim_le_two_of_compl_eq_pair_incomp hA hne hle₁ hle₂ hcov

/-- **Antichain-complement bound**: if $A \subseteq P$ is an antichain of a finite partial order
$P$ with $\lvert P \setminus A \rvert \ge 2$, then $\dim(P) \le \lvert P \setminus A \rvert$. -/
theorem posetDim_le_card_compl_of_isAntichain {P : Type u} [PartialOrder P] [Fintype P]
    [DecidableEq P] {A : Finset P} (hA : IsAntichain (· ≤ ·) (A : Set P))
    (hcompl : 2 ≤ (Finset.univ \ A).card) : posetDim P ≤ (Finset.univ \ A).card := by
  suffices h : ∀ (n : ℕ) {Q : Type u} [PartialOrder Q] [Fintype Q] [DecidableEq Q]
      {B : Finset Q}, IsAntichain (· ≤ ·) (B : Set Q) →
      2 ≤ n → (Finset.univ \ B).card = n → posetDim Q ≤ n from
    h (Finset.univ \ A).card hA hcompl rfl
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ h2 _; omega
  | succ k ih =>
    intro Q _ _ _ B hB hk hcard
    rcases eq_or_lt_of_le hk with heq | hgt
    · exact (posetDim_le_two_of_isAntichain_compl_card_le_two hB (by omega)).trans (by omega)
    · have hk2 : 2 ≤ k := by omega
      have hne : (Finset.univ \ B).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne
      let Q' := {y : Q // y ≠ x}
      let B' : Finset Q' := Finset.univ.filter (fun y : Q' ↦ y.1 ∈ B)
      have hB' : IsAntichain (· ≤ ·) (B' : Set Q') := by
        intro y hy z hz hne' hle
        rw [Finset.mem_coe, Finset.mem_filter] at hy hz
        exact hB hy.2 hz.2 (fun heq ↦ hne' (Subtype.ext heq)) hle
      let e : ↥(Finset.univ \ B') ≃ {z : Q // z ∈ (Finset.univ \ B).erase x} :=
        { toFun := fun z ↦ ⟨z.1.1, Finset.mem_erase.mpr ⟨z.1.2, Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ z.1.1, fun hzB ↦ by
              have hnot := (Finset.mem_sdiff.mp z.2).2
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzB⟩)⟩⟩⟩
          invFun := fun z ↦ ⟨⟨z.1, (Finset.mem_erase.mp z.2).1⟩, Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, fun hzB' ↦
              (Finset.mem_sdiff.mp (Finset.mem_erase.mp z.2).2).2
                (Finset.mem_filter.mp hzB').2⟩⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      have hcard' : (Finset.univ \ B').card = k := by
        rw [← Fintype.card_coe (Finset.univ \ B'), Fintype.card_congr e,
          Fintype.card_coe ((Finset.univ \ B).erase x), Finset.card_erase_of_mem hx, hcard]
        omega
      have hdimQ' : posetDim Q' ≤ k := ih hB' hk2 hcard'
      have hcardQ : 3 ≤ Fintype.card Q :=
        le_trans (by omega : 3 ≤ k + 1) (hcard ▸ Finset.card_le_univ _)
      exact (posetDim_le_sub_add_one x hcardQ).trans (Nat.add_le_add_right hdimQ' 1)

/-- **Hiraguchi's inequality (1951)**: every finite partial order $P$ with $\lvert P \rvert \ge 4$
satisfies $\dim(P) \le \lfloor \lvert P \rvert / 2 \rfloor$. -/
theorem posetDim_le_half_card {P : Type*} [PartialOrder P] [Fintype P]
    (hcard : 4 ≤ Fintype.card P) : posetDim P ≤ Fintype.card P / 2 := by
  classical
  set n := Fintype.card P
  set w := antichainWidth P
  by_cases hw : w ≤ n / 2
  · exact (posetDim_le_antichainWidth P).trans hw
  · obtain ⟨A, hA, hAcard⟩ := exists_isAntichain_card_eq_antichainWidth P
    have hcompl_eq : (Finset.univ \ A).card = n - w := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hAcard]
    have hsub_le : n - w ≤ n / 2 := by omega
    by_cases hc : (Finset.univ \ A).card ≤ 2
    · exact (posetDim_le_two_of_isAntichain_compl_card_le_two hA hc).trans (by omega)
    · exact (posetDim_le_card_compl_of_isAntichain hA (by omega)).trans (hcompl_eq ▸ hsub_le)

end HiraguchiInequality

/-! ### Manaster–Remmel product-realizer permutation lemma -/

section ProductRealizerRigidity

/-- **Manaster–Remmel product-realizer permutation lemma (finite case)**: if $L$ is a realizer of
size $n$ of the direct product $\prod_{i < n} F_i$ of finite linear orders each of cardinality at
least $2$, then there exists a permutation $\sigma \in \mathrm{Sym}(\mathrm{Fin}\,n)$ such that
every $L_{\sigma(i)}$ strictly respects the $i$-th coordinate
($a_i < b_i \implies L_{\sigma(i)}(a, b)$). -/
theorem exists_perm_forall_lt_of_isRealizer_pi_finite {n : ℕ} {F : Fin n → Type*}
    [∀ i, LinearOrder (F i)] [∀ i, Fintype (F i)] (hcard : ∀ i, 2 ≤ Fintype.card (F i))
    {L : Fin n → (∀ i, F i) → (∀ i, F i) → Prop} (hL : IsRealizer L) :
    ∃ σ : Equiv.Perm (Fin n), ∀ (i : Fin n) (a b : ∀ j, F j), a i < b i → L (σ i) a b := by
  classical
  have hne : ∀ i, (Finset.univ : Finset (F i)).Nonempty := fun i ↦ by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have hc : Fintype.card (F i) = 0 := by rw [← Finset.card_univ, h0, Finset.card_empty]
    have := hcard i
    omega
  let botF : ∀ i, F i := fun i ↦ (Finset.univ : Finset (F i)).min' (hne i)
  let topF : ∀ i, F i := fun i ↦ (Finset.univ : Finset (F i)).max' (hne i)
  have hbot_le : ∀ (i : Fin n) (x : F i), botF i ≤ x := fun i x ↦
    Finset.min'_le _ x (Finset.mem_univ x)
  have hle_top : ∀ (i : Fin n) (x : F i), x ≤ topF i := fun i x ↦
    Finset.le_max' _ x (Finset.mem_univ x)
  have hbot_lt_top : ∀ i : Fin n, botF i < topF i := fun i ↦ by
    refine lt_of_le_of_ne (hbot_le i (topF i)) fun heq ↦ ?_
    have hsub : Subsingleton (F i) := ⟨fun x y ↦
      le_antisymm ((hle_top i x).trans (heq ▸ hbot_le i y))
        ((hle_top i y).trans (heq ▸ hbot_le i x))⟩
    have h1 : Fintype.card (F i) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    have := hcard i
    omega
  let eF : Fin n → ∀ j, F j := fun i j ↦ if j = i then topF j else botF j
  let fF : Fin n → ∀ j, F j := fun i j ↦ if j = i then botF j else topF j
  have heF_not_le_fF : ∀ i : Fin n, ¬ eF i ≤ fF i := fun i hle ↦ by
    have hi := hle i
    simp only [eF, fF, ↓reduceIte] at hi
    exact not_lt_of_ge hi (hbot_lt_top i)
  have heF_le_fF_of_ne : ∀ {i j : Fin n}, i ≠ j → eF i ≤ fF j := by
    intro i j hij k
    dsimp only [eF, fF]
    split_ifs with hki hkj
    · exact absurd (hki.symm.trans hkj) hij
    · exact le_rfl
    · exact le_rfl
    · exact hbot_le k (topF k)
  have hex : ∀ i : Fin n, ∃ r : Fin n, L r (fF i) (eF i) ∧ ¬ L r (eF i) (fF i) :=
    fun i ↦ hL.exists_swap_of_not_le (heF_not_le_fF i)
  choose r hr_spec using hex
  have hr_inj : Function.Injective r := by
    intro i j hij
    by_contra hne_ij
    have h1 : L (r i) (eF i) (fF j) := hL.le_of_le (r i) (heF_le_fF_of_ne hne_ij)
    have h2 : L (r i) (fF j) (eF j) := hij ▸ (hr_spec j).1
    have h3 : L (r i) (eF j) (fF i) := hL.le_of_le (r i) (heF_le_fF_of_ne (Ne.symm hne_ij))
    have h12 : L (r i) (eF i) (eF j) := (hL.isLinearOrder (r i)).trans _ _ _ h1 h2
    exact (hr_spec i).2 ((hL.isLinearOrder (r i)).trans _ _ _ h12 h3)
  have hr_bij : Function.Bijective r :=
    (Fintype.bijective_iff_injective_and_card r).mpr ⟨hr_inj, rfl⟩
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective r hr_bij
  refine ⟨σ, fun i a b hab ↦ ?_⟩
  let e' : ∀ j, F j := fun j ↦ if j = i then b j else botF j
  let f' : ∀ j, F j := fun j ↦ if j = i then a j else topF j
  have he'_le_b : e' ≤ b := fun j ↦ by
    by_cases hji : j = i
    · simp [e', hji]
    · simp [e', hji, hbot_le j (b j)]
  have ha_le_f' : a ≤ f' := fun j ↦ by
    by_cases hji : j = i
    · simp [f', hji]
    · simp [f', hji, hle_top j (a j)]
  have he'_not_le_f' : ¬ e' ≤ f' := fun hle ↦ by
    have hi := hle i
    simp only [e', f', ↓reduceIte] at hi
    exact not_lt_of_ge hi hab
  obtain ⟨s, -, hs_not⟩ := hL.exists_swap_of_not_le he'_not_le_f'
  obtain ⟨j, rfl⟩ := σ.surjective s
  have hj_eq : j = i := by
    by_contra hji
    have h1 : e' ≤ fF j := fun k ↦ by
      dsimp only [e', fF]
      split_ifs with hki hkj
      · exact absurd (hki.symm.trans hkj) (Ne.symm hji)
      · exact hle_top k (b k)
      · exact le_rfl
      · exact hbot_le k (topF k)
    have h2 : eF j ≤ f' := fun k ↦ by
      dsimp only [eF, f']
      split_ifs with hkj hki
      · exact absurd (hki.symm.trans hkj) (Ne.symm hji)
      · exact le_rfl
      · exact hbot_le k (a k)
      · exact hbot_le k (topF k)
    have hσj : σ j = r j := rfl
    have hL1 : L (σ j) e' (fF j) := hL.le_of_le (σ j) h1
    have hL2 : L (σ j) (fF j) (eF j) := hσj ▸ (hr_spec j).1
    have hL3 : L (σ j) (eF j) f' := hL.le_of_le (σ j) h2
    have hL12 : L (σ j) e' (eF j) := (hL.isLinearOrder (σ j)).trans _ _ _ hL1 hL2
    exact hs_not ((hL.isLinearOrder (σ j)).trans _ _ _ hL12 hL3)
  subst hj_eq
  by_contra hnot
  have hba : L (σ j) b a := ((hL.isLinearOrder (σ j)).total a b).resolve_left hnot
  have hL1 : L (σ j) e' b := hL.le_of_le (σ j) he'_le_b
  have hL3 : L (σ j) a f' := hL.le_of_le (σ j) ha_le_f'
  have hL12 : L (σ j) e' a := (hL.isLinearOrder (σ j)).trans _ _ _ hL1 hba
  exact hs_not ((hL.isLinearOrder (σ j)).trans _ _ _ hL12 hL3)

/-- **Manaster–Remmel product-realizer permutation lemma**: for arbitrary (possibly infinite)
nontrivial linear orders $(F_i)_{i < n}$, every $n$-realizer $L$ of $\prod_{i < n} F_i$ admits a
permutation $\sigma \in \mathrm{Sym}(\mathrm{Fin}\,n)$ such that every $L_{\sigma(i)}$ strictly
respects the $i$-th coordinate ($a_i < b_i \implies L_{\sigma(i)}(a, b)$). -/
theorem exists_perm_forall_lt_of_isRealizer_pi {n : ℕ} {F : Fin n → Type*}
    [∀ i, LinearOrder (F i)] [∀ i, Nontrivial (F i)]
    {L : Fin n → (∀ i, F i) → (∀ i, F i) → Prop} (hL : IsRealizer L) :
    ∃ σ : Equiv.Perm (Fin n), ∀ (i : Fin n) (a b : ∀ j, F j), a i < b i → L (σ i) a b := by
  classical
  by_contra hnot
  push Not at hnot
  choose idx aWit bWit hWit using hnot
  choose u v huv using fun j : Fin n ↦ exists_pair_ne (F j)
  let S : ∀ j : Fin n, Finset (F j) := fun j ↦
    insert (u j) (insert (v j)
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).image (fun σ ↦ aWit σ j) ∪
        (Finset.univ : Finset (Equiv.Perm (Fin n))).image (fun σ ↦ bWit σ j)))
  let G : Fin n → Type _ := fun j ↦ S j
  have hcardG : ∀ j : Fin n, 2 ≤ Fintype.card (G j) := fun j ↦ by
    rw [Fintype.card_coe]
    refine Finset.one_lt_card.mpr ⟨u j, Finset.mem_insert_self _ _, v j,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), huv j⟩
  let ι : (∀ j, G j) ↪o (∀ j, F j) :=
    OrderEmbedding.ofMapLEIff (fun x j ↦ (x j).1) fun _ _ ↦ Iff.rfl
  let L' : Fin n → (∀ j, G j) → (∀ j, G j) → Prop := fun r x y ↦ L r (ι x) (ι y)
  have hL' : IsRealizer L' := hL.comap ι
  obtain ⟨σ₀, hσ₀⟩ := exists_perm_forall_lt_of_isRealizer_pi_finite hcardG hL'
  let a' : ∀ j, G j := fun j ↦ ⟨aWit σ₀ j, Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ₀))⟩
  let b' : ∀ j, G j := fun j ↦ ⟨bWit σ₀ j, Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ₀))⟩
  have hlt' : a' (idx σ₀) < b' (idx σ₀) := (hWit σ₀).1
  exact (hWit σ₀).2 (hσ₀ (idx σ₀) a' b' hlt')

end ProductRealizerRigidity

/-! ### Tightness, separation, and sharpness witnesses -/

section Witnesses

/-- Tightness witness for Hiraguchi's inequality: for every $n \ge 2$, `Order.StandardExample n`
has cardinality $2n \ge 4$ and achieves exact equality
$\dim(S_n) = \lfloor \lvert S_n \rvert / 2 \rfloor = n$. -/
theorem posetDim_standardExample_eq_half_card {n : ℕ} (hn : 2 ≤ n) :
    posetDim (StandardExample n) = Fintype.card (StandardExample n) / 2 := by
  rw [posetDim_standardExample hn, StandardExample.card]
  omega

/-- Concrete $4$-element tightness witness for Hiraguchi's inequality:
$\dim(S_2) = 2 = \lvert S_2 \rvert / 2$. -/
theorem posetDim_standardExample_two_eq_half_card :
    posetDim (StandardExample 2) = Fintype.card (StandardExample 2) / 2 :=
  posetDim_standardExample_eq_half_card le_rfl

/-- Sharpness counterexample for $4 \le \lvert P \rvert$ in Hiraguchi's inequality: the
$3$-element antichain $\Sigma_{i : \mathrm{Fin}\,3} \mathrm{PUnit}$ has dimension $2 > 3 / 2 = 1$.
-/
theorem not_posetDim_le_half_card_sigma_punit_three :
    ¬ posetDim (Σ _ : Fin 3, PUnit) ≤ Fintype.card (Σ _ : Fin 3, PUnit) / 2 := by
  rw [posetDim_sigma_punit (by decide : 2 ≤ 3), Fintype.card_sigma]
  simp

/-- Separation witness showing that the Dilworth–dimension width bound can be strict: on the
$3$-element antichain, $\dim(A_3) = 2 < 3 = \mathrm{antichainWidth}(A_3)$. -/
theorem posetDim_sigma_punit_three_lt_antichainWidth :
    posetDim (Σ _ : Fin 3, PUnit) < antichainWidth (Σ _ : Fin 3, PUnit) := by
  rw [posetDim_sigma_punit (by decide : 2 ≤ 3)]
  have h3 : (Finset.univ : Finset (Σ _ : Fin 3, PUnit)).card ≤
      antichainWidth (Σ _ : Fin 3, PUnit) := by
    refine card_le_antichainWidth ?_
    intro x _ y _ hne hle
    rcases x with ⟨i, ⟨⟩⟩
    rcases y with ⟨j, ⟨⟩⟩
    exact hne (Sigma.ext (Sigma.le_def.mp hle).1 (heq_of_eq rfl))
  rw [Finset.card_univ, Fintype.card_sigma] at h3
  simp only [Fintype.card_punit, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at h3
  omega

/-- Sharpness counterexample for $3 \le \lvert P \rvert$ in `Order.posetDim_le_sub_add_one`: on
the $2$-element antichain `Order.StandardExample 1`, removing `StandardExample.atom 0` leaves a
singleton of dimension $0$, while $\dim(S_1) = 2 > 0 + 1$. -/
theorem not_posetDim_le_sub_add_one_standardExample_one :
    ¬ posetDim (StandardExample 1) ≤
      posetDim {y : StandardExample 1 // y ≠ StandardExample.atom 0} + 1 := by
  have hsub : Subsingleton {y : StandardExample 1 // y ≠ StandardExample.atom 0} := by
    refine ⟨fun a b ↦ Subtype.ext ?_⟩
    rcases StandardExample.eq_atom_or_coatom a.1 with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
      rcases StandardExample.eq_atom_or_coatom b.1 with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hi0 : i = 0 := Subsingleton.elim i 0
      exact absurd (hi.trans (hi0 ▸ rfl)) a.2
    · have hi0 : i = 0 := Subsingleton.elim i 0
      exact absurd (hi.trans (hi0 ▸ rfl)) a.2
    · have hj0 : j = 0 := Subsingleton.elim j 0
      exact absurd (hj.trans (hj0 ▸ rfl)) b.2
    · have hij : i = j := Subsingleton.elim i j
      exact hi.trans (hij ▸ hj.symm)
  rw [posetDim_standardExample_one, posetDim_of_subsingleton]
  omega

/-- Positive witness of the Manaster–Remmel product-realizer lemma on the infinite product
$\mathbb{Z}^2$: any $2$-realizer of `Fin 2 → ℤ` admits a coordinate-respecting permutation
$\sigma \in \mathrm{Sym}(\mathrm{Fin}\,2)$. -/
theorem exists_perm_forall_lt_fin_two_int
    {L : Fin 2 → (Fin 2 → ℤ) → (Fin 2 → ℤ) → Prop} (hL : IsRealizer L) :
    ∃ σ : Equiv.Perm (Fin 2), ∀ (i : Fin 2) (a b : Fin 2 → ℤ), a i < b i → L (σ i) a b :=
  exists_perm_forall_lt_of_isRealizer_pi hL

private def counterRk : Fin 3 → Fin 3 → Fin 2 → ℕ
  | 0, 0, 0 => 0 | 0, 0, 1 => 1 | 0, 1, 0 => 2 | 0, 2, 0 => 3 | 0, 1, 1 => 4 | 0, _, _ => 5
  | 1, 0, 0 => 0 | 1, 1, 0 => 1 | 1, 0, 1 => 2 | 1, 1, 1 => 3 | 1, 2, 0 => 4 | 1, _, _ => 5
  | 2, 0, 0 => 0 | 2, 1, 0 => 1 | 2, 2, 0 => 2 | 2, 0, 1 => 3 | 2, 1, 1 => 4 | 2, _, _ => 5

private lemma counterRk_inj :
    ∀ r : Fin 3, ∀ a₁ a₂ : Fin 3, ∀ b₁ b₂ : Fin 2,
      counterRk r a₁ b₁ = counterRk r a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
  decide

private lemma counterRk_mono :
    ∀ r : Fin 3, ∀ a₁ a₂ : Fin 3, ∀ b₁ b₂ : Fin 2,
      a₁ ≤ a₂ → b₁ ≤ b₂ → counterRk r a₁ b₁ ≤ counterRk r a₂ b₂ := by
  decide

private lemma counterRk_conv :
    ∀ a₁ a₂ : Fin 3, ∀ b₁ b₂ : Fin 2,
      (∀ r : Fin 3, counterRk r a₁ b₁ ≤ counterRk r a₂ b₂) → a₁ ≤ a₂ ∧ b₁ ≤ b₂ := by
  decide

/-- Negative sharpness witness for the nontriviality hypothesis in
`Order.exists_perm_forall_lt_of_isRealizer_pi` (and `2 ≤ Fintype.card (F i)` in
`Order.exists_perm_forall_lt_of_isRealizer_pi_finite`): on
$\mathrm{Fin}\,3 \times \mathrm{Fin}\,2 \times \mathrm{Fin}\,1$, there exists a $3$-realizer in
which no coordinate respects the first factor. -/
theorem not_exists_perm_forall_lt_of_fin_three_fin_two_fin_one :
    ∃ L : Fin 3 → (∀ i : Fin 3, Fin (match i with | 0 => 3 | 1 => 2 | 2 => 1)) →
        (∀ i : Fin 3, Fin (match i with | 0 => 3 | 1 => 2 | 2 => 1)) → Prop,
      IsRealizer L ∧
        ¬ ∃ σ : Equiv.Perm (Fin 3),
          ∀ (i : Fin 3) (a b : ∀ j : Fin 3, Fin (match j with | 0 => 3 | 1 => 2 | 2 => 1)),
            a i < b i → L (σ i) a b := by
  let F : Fin 3 → Type := fun i ↦ Fin (match i with | 0 => 3 | 1 => 2 | 2 => 1)
  let L : Fin 3 → (∀ i, F i) → (∀ i, F i) → Prop :=
    fun r x y ↦ counterRk r (x 0) (x 1) ≤ counterRk r (y 0) (y 1)
  have hlin : ∀ r : Fin 3, IsLinearOrder (∀ i, F i) (L r) := fun r ↦
    { refl := fun _ ↦ le_rfl
      trans := fun _ _ _ ↦ le_trans
      antisymm := fun x y h₁ h₂ ↦ by
        obtain ⟨h0, h1⟩ := counterRk_inj r (x 0) (y 0) (x 1) (y 1) (le_antisymm h₁ h₂)
        funext i
        fin_cases i
        · exact h0
        · exact h1
        · exact Subsingleton.elim (x 2) (y 2)
      total := fun _ _ ↦ le_total _ _ }
  have hreal : IsRealizer L := by
    refine IsRealizer.of_forall_isLinearOrder hlin fun x y ↦ ⟨fun hxy r ↦ ?_, fun hall ↦ ?_⟩
    · exact counterRk_mono r (x 0) (y 0) (x 1) (y 1) (hxy 0) (hxy 1)
    · obtain ⟨h0, h1⟩ := counterRk_conv (x 0) (y 0) (x 1) (y 1) hall
      intro i
      fin_cases i
      · exact h0
      · exact h1
      · exact le_of_eq (Subsingleton.elim (x 2) (y 2))
  refine ⟨L, hreal, ?_⟩
  rintro ⟨σ, hσ⟩
  let x₁₀ : ∀ i, F i := fun | 0 => 1 | 1 => 0 | 2 => 0
  let x₀₁ : ∀ i, F i := fun | 0 => 0 | 1 => 1 | 2 => 0
  let x₂₀ : ∀ i, F i := fun | 0 => 2 | 1 => 0 | 2 => 0
  let x₁₁ : ∀ i, F i := fun | 0 => 1 | 1 => 1 | 2 => 0
  have h12 : L (σ 0) x₁₁ x₂₀ := hσ 0 x₁₁ x₂₀ (by decide)
  have h01 : L (σ 0) x₀₁ x₁₀ := hσ 0 x₀₁ x₁₀ (by decide)
  generalize hσ0 : σ 0 = i₀
  fin_cases i₀
  · rw [hσ0] at h12; exact absurd h12 (by decide)
  · rw [hσ0] at h01; exact absurd h01 (by decide)
  · rw [hσ0] at h01; exact absurd h01 (by decide)

end Witnesses

end Order
