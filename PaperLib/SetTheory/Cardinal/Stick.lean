/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.SetTheory.Cardinal.Ordinal

import Mathlib.SetTheory.Cardinal.Regular

/-!
# The Stick Cardinal Invariant, the Stick Principle, and the Galvin Property

This module formalizes (under standard Lean axioms) the stick cardinal invariant
$\mathrm{stick}(\kappa, \lambda)$, the stick number
$\mathrm{stick}(\lambda) = \mathrm{stick}(\lambda, \lambda^+)$, the stick principle
`Cardinal.HasStick`, and the Galvin property for ultrafilters `Ultrafilter.HasGalvinProperty`:

1. **Stick families (`Set.IsStickFamily`)**: A family $\mathcal{F} \subseteq \mathcal{P}(X)$ is a
   $(\kappa, \lambda)$-stick family if every $x \in \mathcal{F}$ has cardinality $\kappa$ and every
   $y \subseteq X$ of cardinality $\lambda$ contains some $x \in \mathcal{F}$. We establish
   unfolding equations (`Set.isStickFamily_def`, `Set.isStickFamily_iff`), upward monotonicity
   within sets of cardinality $\kappa$ (`Set.IsStickFamily.mono`), bijection invariance
   (`Equiv.isStickFamily_image_iff`), and positive and negative witnesses.
2. **The stick cardinal invariant (`Cardinal.stickNumber`) and stick principle (`Cardinal.stick`,
   `Cardinal.HasStick`)**: We define `Cardinal.stickNumber κ lam` as the least cardinality of a
   $(\kappa, \lambda)$-stick family on `lam.ord.ToType`, show that the infimum is attained whenever
   $\kappa \le \lambda$ (`Cardinal.exists_isStickFamily_card_eq_stickNumber`), prove carrier
   invariance (`Cardinal.stickNumber_le_of_isStickFamily`), upper and lower bounds
   (`Cardinal.stickNumber_le_two_power`, `Cardinal.stickNumber_pos`, `Cardinal.stickNumber_zero`,
   `Cardinal.stickNumber_mono_left`, and the diagonalization lower bound
   `Cardinal.le_stickNumber_of_aleph0_le` together with its finite sharpness witness
   `Cardinal.stickNumber_one_two`), characterize `Cardinal.HasStick lam` via sequences of length
   $\lambda^+$ (`Cardinal.hasStick_iff_exists_seq`), and deduce `Cardinal.HasStick lam` from
   $2^\lambda = \lambda^+$ (`Cardinal.hasStick_of_two_power_eq_succ`).
3. **The Galvin property (`Ultrafilter.HasGalvinProperty`)**: An ultrafilter $U$ on $\alpha$
   satisfies `Ultrafilter.HasGalvinProperty U κ μ` if every $\mu$-indexed family of members of $U$
   admits a $\kappa$-sized subfamily whose intersection belongs to $U$. We establish unfolding
   equations, downward monotonicity in $\kappa$ (`Ultrafilter.HasGalvinProperty.mono_left`),
   positive witnesses for principal ultrafilters (`Ultrafilter.hasGalvinProperty_pure`), and
   negative witnesses both for $\mu < \kappa$ (`Ultrafilter.not_hasGalvinProperty_of_lt`) and for
   nonprincipal ultrafilters on $\mathbb{N}$ at $\kappa = \mu = \aleph_0$
   (`Ultrafilter.not_hasGalvinProperty_aleph0_of_le_cofinite`,
   `Ultrafilter.exists_not_hasGalvinProperty_aleph0`).

## Main definitions

- `Set.IsStickFamily`: $(\kappa, \lambda)$-stick families on a type $X$.
- `Cardinal.stickNumber`: the generalized stick cardinal invariant
  $\mathrm{stick}(\kappa, \lambda)$.
- `Cardinal.stick`, `Cardinal.HasStick`: the stick number $\mathrm{stick}(\lambda)$ and the stick
  principle $\mathrm{stick}(\lambda) = \lambda^+$.
- `Ultrafilter.HasGalvinProperty`: Galvin's property $\mathrm{Gal}(U, \kappa, \mu)$ for an
  ultrafilter $U$.

## Main results

- `Set.IsStickFamily.mono`, `Equiv.isStickFamily_image_iff`, `Set.isStickFamily_setOf_card_eq`.
- `Cardinal.exists_isStickFamily_card_eq_stickNumber`, `Cardinal.stickNumber_le_of_isStickFamily`,
  `Cardinal.stickNumber_le_two_power`, `Cardinal.stickNumber_pos`, `Cardinal.stickNumber_zero`,
  `Cardinal.stickNumber_mono_left`, `Cardinal.le_stickNumber_of_aleph0_le`,
  `Cardinal.stickNumber_one_two`.
- `Cardinal.succ_le_stick`, `Cardinal.hasStick_iff_stick_le_succ`,
  `Cardinal.hasStick_iff_exists_seq`, `Cardinal.hasStick_of_two_power_eq_succ`.
- `Ultrafilter.HasGalvinProperty.mono_left`, `Ultrafilter.hasGalvinProperty_pure`,
  `Ultrafilter.not_hasGalvinProperty_of_lt`,
  `Ultrafilter.not_hasGalvinProperty_aleph0_of_le_cofinite`,
  `Ultrafilter.exists_not_hasGalvinProperty_aleph0`.

## References

- Samuel Alexander Broverman, John Norman Ginsburg, Kenneth Kunen, and Franklin D. Tall,
  *Topologies Determined by $\sigma$-Ideals on $\omega_1$*, Canadian Journal of Mathematics **30**
  (1978), 1306–1312, `doi:10.4153/cjm-1978-107-7`.
- Sakaé Fuchino, Saharon Shelah, and Lajos Soukup, *Sticks and clubs*, Annals of Pure and Applied
  Logic **90** (1997), 57–77, `doi:10.1016/s0168-0072(97)00030-4`.
- James E. Baumgartner and Alan D. Taylor, *Partition Theorems and Ultrafilters*, Transactions of
  the American Mathematical Society **241** (1978), 283–309,
  `doi:10.1090/s0002-9947-1978-0491193-1`.
- Shimon Garti, *Weak diamond and Galvin's property*, Periodica Mathematica Hungarica **74**
  (2016), 128–136, `doi:10.1007/s10998-016-0153-0`.
- Thomas Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003,
  `doi:10.1007/3-540-44761-x`, ISBN `978-3-540-44085-7`.
- W. Wistar Comfort and Stelios Negrepontis, *The Theory of Ultrafilters*, Grundlehren der
  mathematischen Wissenschaften **211**, Springer-Verlag, Berlin, 1974,
  `doi:10.1007/978-3-642-65780-1`, ISBN `3-540-06604-7`.
-/

public section

open Function Set
open scoped Cardinal

universe u

namespace Set

section StickFamily

/-- A family $\mathcal{F} \subseteq \mathcal{P}(X)$ is a $(\kappa, \lambda)$-stick family if every
member $x \in \mathcal{F}$ has cardinality $\kappa$ and every subset $y \subseteq X$ of cardinality
$\lambda$ contains some $x \in \mathcal{F}$. -/
@[expose]
def IsStickFamily (κ lam : Cardinal.{u}) {X : Type u} (ℱ : Set (Set X)) : Prop :=
  (∀ x ∈ ℱ, #x = κ) ∧ (∀ y : Set X, #y = lam → ∃ x ∈ ℱ, x ⊆ y)

/-- Definitional unfolding of `Set.IsStickFamily`. -/
theorem isStickFamily_def (κ lam : Cardinal.{u}) {X : Type u} (ℱ : Set (Set X)) :
    IsStickFamily κ lam ℱ =
      ((∀ x ∈ ℱ, #x = κ) ∧ (∀ y : Set X, #y = lam → ∃ x ∈ ℱ, x ⊆ y)) :=
  rfl

/-- Logical equivalence unfolding `Set.IsStickFamily`. -/
@[simp, grind =]
theorem isStickFamily_iff {κ lam : Cardinal.{u}} {X : Type u} {ℱ : Set (Set X)} :
    IsStickFamily κ lam ℱ ↔
      (∀ x ∈ ℱ, #x = κ) ∧ (∀ y : Set X, #y = lam → ∃ x ∈ ℱ, x ⊆ y) :=
  Iff.rfl

/-- Enlarging a $(\kappa, \lambda)$-stick family by additional subsets of cardinality $\kappa$
preserves the stick-family property. -/
theorem IsStickFamily.mono {κ lam : Cardinal.{u}} {X : Type u} {ℱ 𝒢 : Set (Set X)}
    (hℱ : IsStickFamily κ lam ℱ) (hsub : ℱ ⊆ 𝒢) (hcard : ∀ x ∈ 𝒢, #x = κ) :
    IsStickFamily κ lam 𝒢 :=
  ⟨hcard, fun y hy ↦ let ⟨x, hx, hxy⟩ := hℱ.2 y hy; ⟨x, hsub hx, hxy⟩⟩

private lemma isStickFamily_image_equiv {X Y : Type u} (e : X ≃ Y) {κ lam : Cardinal.{u}}
    {ℱ : Set (Set X)} (hℱ : IsStickFamily κ lam ℱ) :
    IsStickFamily κ lam ((fun x ↦ e '' x) '' ℱ) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [Cardinal.mk_image_eq e.injective]
    exact hℱ.1 x hx
  · intro y hy
    have hpre : #(e.symm '' y) = lam := by
      rw [Cardinal.mk_image_eq e.symm.injective, hy]
    obtain ⟨x, hx, hxy⟩ := hℱ.2 (e.symm '' y) hpre
    refine ⟨e '' x, ⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hba⟩ := hxy ha
    simpa [← hba] using hb

end StickFamily

end Set

namespace Equiv

section StickFamily

/-- Transporting a family of subsets along a bijection preserves `Set.IsStickFamily`. -/
theorem isStickFamily_image_iff {X Y : Type u} (e : X ≃ Y) {κ lam : Cardinal.{u}}
    {ℱ : Set (Set X)} :
    Set.IsStickFamily κ lam ((fun x ↦ e '' x) '' ℱ) ↔ Set.IsStickFamily κ lam ℱ := by
  refine ⟨fun h ↦ ?_, Set.isStickFamily_image_equiv e⟩
  have hback : (fun y ↦ e.symm '' y) '' ((fun x ↦ e '' x) '' ℱ) = ℱ := by
    ext x
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨x₀, hx₀, rfl⟩, rfl⟩
      simpa [← image_comp] using hx₀
    · intro hx
      exact ⟨e '' x, ⟨x, hx, rfl⟩, by simp [← image_comp]⟩
  rw [← hback]
  exact Set.isStickFamily_image_equiv e.symm h

end StickFamily

end Equiv

namespace Set

section StickFamily

/-- Whenever $\kappa \le \lambda$, the family of all $\kappa$-sized subsets of $X$ is a
$(\kappa, \lambda)$-stick family. -/
theorem isStickFamily_setOf_card_eq {κ lam : Cardinal.{u}} {X : Type u} (h : κ ≤ lam) :
    IsStickFamily κ lam {x : Set X | #x = κ} := by
  refine ⟨fun _ hx ↦ hx, fun y hy ↦ ?_⟩
  obtain ⟨x, hxy, hx⟩ := Cardinal.le_mk_iff_exists_subset.mp (h.trans_eq hy.symm)
  exact ⟨x, hx, hxy⟩

/-- The singleton family $\{\varnothing\}$ is a $(0, \lambda)$-stick family on any type $X$. -/
theorem isStickFamily_singleton_empty (lam : Cardinal.{u}) (X : Type u) :
    IsStickFamily 0 lam {(∅ : Set X)} :=
  ⟨by rintro _ rfl; simp, fun _ _ ↦ ⟨∅, mem_singleton ∅, empty_subset _⟩⟩

private lemma isStickFamily_singleton_of_card_two {X : Type u} (hX : #X = 2) (a : X) :
    IsStickFamily (1 : Cardinal.{u}) 2 {({a} : Set X)} := by
  refine ⟨by rintro _ rfl; simp, fun y hy ↦ ?_⟩
  refine ⟨{a}, mem_singleton _, singleton_subset_iff.mpr ?_⟩
  by_contra ha
  have hle : #(insert a y : Set X) ≤ #X := Cardinal.mk_subtype_le _
  rw [Cardinal.mk_insert ha, hy, hX] at hle
  have hlt : (2 : Cardinal.{u}) < 2 + 1 := by
    rw [← Nat.cast_ofNat, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_lt]
    omega
  exact hlt.not_ge hle

/-- Concrete positive witness: `{{0}}` is a $(1, 2)$-stick family on `Fin 2`. -/
theorem isStickFamily_singleton_zero_fin_two :
    IsStickFamily 1 2 {({(0 : Fin 2)} : Set (Fin 2))} :=
  isStickFamily_singleton_of_card_two (by simp) (0 : Fin 2)

/-- On any type of cardinality at least $\lambda$, the empty family is not a
$(\kappa, \lambda)$-stick family. -/
theorem not_isStickFamily_empty {κ lam : Cardinal.{u}} {X : Type u} (hX : lam ≤ #X) :
    ¬ IsStickFamily κ lam (∅ : Set (Set X)) := by
  intro hℱ
  obtain ⟨y, -, hy⟩ :=
    Cardinal.le_mk_iff_exists_subset.mp (show lam ≤ #(Set.univ : Set X) by simpa using hX)
  obtain ⟨x, hx, -⟩ := hℱ.2 y hy
  exact hx

/-- If $\lambda < \kappa$ and $\lambda \le \#X$, no family of subsets of $X$ is a
$(\kappa, \lambda)$-stick family. -/
theorem not_isStickFamily_of_lt {κ lam : Cardinal.{u}} {X : Type u} (hlt : lam < κ)
    (hX : lam ≤ #X) (ℱ : Set (Set X)) : ¬ IsStickFamily κ lam ℱ := by
  intro hℱ
  obtain ⟨y, -, hy⟩ :=
    Cardinal.le_mk_iff_exists_subset.mp (show lam ≤ #(Set.univ : Set X) by simpa using hX)
  obtain ⟨x, hx, hxy⟩ := hℱ.2 y hy
  have hle : κ ≤ lam := by
    rw [← hℱ.1 x hx, ← hy]
    exact Cardinal.mk_le_mk_of_subset hxy
  exact hlt.not_ge hle

/-- Concrete negative witness on `ℕ`: the singleton family consisting of the even natural numbers
is not an $(\aleph_0, \aleph_0)$-stick family. -/
theorem not_isStickFamily_singleton_even_nat :
    ¬ IsStickFamily ℵ₀ ℵ₀ {Set.range (fun n : ℕ ↦ 2 * n)} := by
  intro hℱ
  have hodd_inj : Injective (fun n : ℕ ↦ 2 * n + 1) := fun a b h ↦ by
    dsimp only at h
    omega
  have hodd_card : #(Set.range (fun n : ℕ ↦ 2 * n + 1)) = ℵ₀ := by
    rw [Cardinal.mk_range_eq _ hodd_inj, Cardinal.mk_nat]
  obtain ⟨x, hx, hsub⟩ := hℱ.2 (Set.range (fun n : ℕ ↦ 2 * n + 1)) hodd_card
  rw [mem_singleton_iff] at hx
  subst hx
  have h0 : (0 : ℕ) ∈ Set.range (fun n : ℕ ↦ 2 * n + 1) := hsub ⟨0, rfl⟩
  rcases h0 with ⟨k, hk⟩
  dsimp only at hk
  omega

end StickFamily

end Set

namespace Cardinal

section StickNumber

/-- The stick cardinal invariant $\mathrm{stick}(\kappa, \lambda)$: the least cardinality of a
$(\kappa, \lambda)$-stick family of subsets of `lam.ord.ToType`. -/
@[expose]
noncomputable def stickNumber (κ lam : Cardinal.{u}) : Cardinal.{u} :=
  sInf {c : Cardinal.{u} |
    ∃ ℱ : Set (Set lam.ord.ToType), Set.IsStickFamily κ lam ℱ ∧ #ℱ = c}

/-- Definitional unfolding of `Cardinal.stickNumber`. -/
theorem stickNumber_def (κ lam : Cardinal.{u}) :
    stickNumber κ lam =
      sInf {c : Cardinal.{u} |
        ∃ ℱ : Set (Set lam.ord.ToType), Set.IsStickFamily κ lam ℱ ∧ #ℱ = c} :=
  rfl

/-- Whenever $\kappa \le \lambda$, the infimum defining `Cardinal.stickNumber κ lam` is attained by
some $(\kappa, \lambda)$-stick family on `lam.ord.ToType`. -/
theorem exists_isStickFamily_card_eq_stickNumber {κ lam : Cardinal.{u}} (h : κ ≤ lam) :
    ∃ ℱ : Set (Set lam.ord.ToType), Set.IsStickFamily κ lam ℱ ∧ #ℱ = stickNumber κ lam := by
  have hne : {c : Cardinal.{u} |
      ∃ ℱ : Set (Set lam.ord.ToType), Set.IsStickFamily κ lam ℱ ∧ #ℱ = c}.Nonempty :=
    ⟨#{x : Set lam.ord.ToType | #x = κ}, {x : Set lam.ord.ToType | #x = κ},
      Set.isStickFamily_setOf_card_eq h, rfl⟩
  exact csInf_mem hne

/-- Carrier-independent upper bound: any $(\kappa, \lambda)$-stick family $\mathcal{F}$ on a type
$X$ of cardinality $\lambda$ satisfies $\mathrm{stick}(\kappa, \lambda) \le \#\mathcal{F}$. -/
theorem stickNumber_le_of_isStickFamily {κ lam : Cardinal.{u}} {X : Type u} (hX : #X = lam)
    {ℱ : Set (Set X)} (hℱ : Set.IsStickFamily κ lam ℱ) :
    stickNumber κ lam ≤ #ℱ := by
  have heq : #X = #lam.ord.ToType := by
    rw [hX, mk_ord_toType]
  obtain ⟨e⟩ := Cardinal.eq.mp heq
  have hℱ' : Set.IsStickFamily κ lam ((fun x ↦ e '' x) '' ℱ) :=
    e.isStickFamily_image_iff.mpr hℱ
  have hcard : #((fun x ↦ e '' x) '' ℱ) = #ℱ :=
    Cardinal.mk_image_eq (Set.image_injective.mpr e.injective)
  exact csInf_le (OrderBot.bddBelow _) ⟨(fun x ↦ e '' x) '' ℱ, hℱ', hcard⟩

/-- Whenever $\kappa \le \lambda$, $\mathrm{stick}(\kappa, \lambda) \le 2^\lambda$. -/
theorem stickNumber_le_two_power {κ lam : Cardinal.{u}} (h : κ ≤ lam) :
    stickNumber κ lam ≤ (2 : Cardinal.{u}) ^ lam := by
  have hℱ : Set.IsStickFamily κ lam {x : Set lam.ord.ToType | #x = κ} :=
    Set.isStickFamily_setOf_card_eq h
  calc stickNumber κ lam
    _ ≤ #{x : Set lam.ord.ToType | #x = κ} :=
        stickNumber_le_of_isStickFamily (mk_ord_toType lam) hℱ
    _ ≤ #(Set lam.ord.ToType) := mk_subtype_le _
    _ = (2 : Cardinal.{u}) ^ lam := by rw [mk_set, mk_ord_toType]

/-- Whenever $\kappa \le \lambda$, $\mathrm{stick}(\kappa, \lambda)$ is strictly positive. -/
theorem stickNumber_pos {κ lam : Cardinal.{u}} (h : κ ≤ lam) :
    0 < stickNumber κ lam := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isStickFamily_card_eq_stickNumber h
  have huniv : #(Set.univ : Set lam.ord.ToType) = lam := by
    rw [mk_univ, mk_ord_toType]
  obtain ⟨x, hx, -⟩ := hℱ.2 Set.univ huniv
  have hne : #ℱ ≠ 0 := Cardinal.mk_ne_zero_iff.mpr ⟨⟨x, hx⟩⟩
  rw [← hcard]
  exact pos_iff_ne_zero.mpr hne

/-- For every cardinal $\lambda$, $\mathrm{stick}(0, \lambda) = 1$. -/
theorem stickNumber_zero (lam : Cardinal.{u}) :
    stickNumber 0 lam = 1 := by
  apply le_antisymm
  · have hle := stickNumber_le_of_isStickFamily (mk_ord_toType lam)
      (Set.isStickFamily_singleton_empty lam lam.ord.ToType)
    simpa only [Cardinal.mk_singleton] using hle
  · exact Cardinal.one_le_iff_pos.mpr (stickNumber_pos zero_le)

/-- Monotonicity of `Cardinal.stickNumber` in its first argument: if
$\kappa_1 \le \kappa_2 \le \lambda$, then
$\mathrm{stick}(\kappa_1, \lambda) \le \mathrm{stick}(\kappa_2, \lambda)$. -/
theorem stickNumber_mono_left {κ₁ κ₂ lam : Cardinal.{u}} (h₁₂ : κ₁ ≤ κ₂) (h₂ : κ₂ ≤ lam) :
    stickNumber κ₁ lam ≤ stickNumber κ₂ lam := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isStickFamily_card_eq_stickNumber h₂
  have hsub_exists : ∀ x : ℱ, ∃ s : Set lam.ord.ToType, s ⊆ x.1 ∧ #s = κ₁ := fun x ↦
    Cardinal.le_mk_iff_exists_subset.mp (h₁₂.trans_eq (hℱ.1 x.1 x.2).symm)
  choose g hg_sub hg_card using hsub_exists
  have h𝒢 : Set.IsStickFamily κ₁ lam (Set.range g) := by
    refine ⟨?_, fun y hy ↦ ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact hg_card x
    · obtain ⟨x, hx, hxy⟩ := hℱ.2 y hy
      exact ⟨g ⟨x, hx⟩, mem_range_self _, (hg_sub ⟨x, hx⟩).trans hxy⟩
  calc stickNumber κ₁ lam
    _ ≤ #(Set.range g) := stickNumber_le_of_isStickFamily (mk_ord_toType lam) h𝒢
    _ ≤ #ℱ := Cardinal.mk_range_le
    _ = stickNumber κ₂ lam := hcard

/-- Diagonalization lower bound: for any infinite cardinal $\lambda$ and any cardinal $\kappa$ with
$1 \le \kappa \le \lambda$, $\lambda \le \mathrm{stick}(\kappa, \lambda)$. -/
theorem le_stickNumber_of_aleph0_le {κ lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) (hκ1 : 1 ≤ κ)
    (hκ : κ ≤ lam) : lam ≤ stickNumber κ lam := by
  by_contra hlt
  push Not at hlt
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isStickFamily_card_eq_stickNumber hκ
  -- Step 1: pick one element from each member of `ℱ` to form a diagonal set `D` of size `< lam`.
  have hne : ∀ x : ℱ, x.1.Nonempty := fun x ↦ by
    have hpos : 0 < #x.1 := by
      rw [hℱ.1 x.1 x.2]
      exact zero_lt_one.trans_le hκ1
    exact Set.nonempty_coe_sort.mp (Cardinal.mk_ne_zero_iff.mp hpos.ne')
  choose f hf using hne
  let D : Set lam.ord.ToType := Set.range f
  have hD_lt : #D < lam := by
    calc #D ≤ #ℱ := Cardinal.mk_range_le
      _ = stickNumber κ lam := hcard
      _ < lam := hlt
  -- Step 2: since `lam` is infinite and `#D < lam`, the complement `Dᶜ` has cardinality `lam`.
  have hcompl_card : #((Dᶜ : Set lam.ord.ToType)) = lam := by
    apply le_antisymm
    · calc #((Dᶜ : Set lam.ord.ToType))
        _ ≤ #lam.ord.ToType := mk_subtype_le _
        _ = lam := mk_ord_toType lam
    · by_contra hc_lt
      push Not at hc_lt
      have hunion : lam ≤ #D + #((Dᶜ : Set lam.ord.ToType)) := by
        calc lam = #(Set.univ : Set lam.ord.ToType) := by rw [mk_univ, mk_ord_toType]
          _ = #(D ∪ Dᶜ : Set lam.ord.ToType) := by rw [union_compl_self]
          _ ≤ #D + #((Dᶜ : Set lam.ord.ToType)) := mk_union_le D Dᶜ
      exact (Cardinal.add_lt_of_lt hlam hD_lt hc_lt).not_ge hunion
  -- Step 3: any `x ∈ ℱ` contained in `Dᶜ` contradicts `f ⟨x, hx⟩ ∈ x ∩ D`.
  obtain ⟨x, hx, hsub⟩ := hℱ.2 Dᶜ hcompl_card
  exact hsub (hf ⟨x, hx⟩) (mem_range_self (⟨x, hx⟩ : ℱ))

/-- Finite sharpness witness for `Cardinal.le_stickNumber_of_aleph0_le`:
$\mathrm{stick}(1, 2) = 1 < 2$, showing that the infinitude hypothesis $\aleph_0 \le \lambda$
cannot be dropped. -/
theorem stickNumber_one_two : stickNumber (1 : Cardinal.{u}) 2 = 1 := by
  apply le_antisymm
  · have hX : #(ULift.{u} (Fin 2)) = (2 : Cardinal.{u}) := by simp
    have hle := stickNumber_le_of_isStickFamily hX
      (Set.isStickFamily_singleton_of_card_two hX (ULift.up (0 : Fin 2)))
    simpa only [Cardinal.mk_singleton] using hle
  · exact Cardinal.one_le_iff_pos.mpr (stickNumber_pos one_le_two)

/-- The stick number $\mathrm{stick}(\lambda) = \mathrm{stick}(\lambda, \lambda^+)$. -/
@[expose]
noncomputable def stick (lam : Cardinal.{u}) : Cardinal.{u} :=
  stickNumber lam (Order.succ lam)

/-- Definitional unfolding of `Cardinal.stick`. -/
theorem stick_def (lam : Cardinal.{u}) :
    stick lam = stickNumber lam (Order.succ lam) :=
  rfl

/-- The stick principle at $\lambda$: $\mathrm{stick}(\lambda) = \lambda^+$. -/
@[expose]
def HasStick (lam : Cardinal.{u}) : Prop :=
  stick lam = Order.succ lam

/-- Definitional unfolding of `Cardinal.HasStick`. -/
theorem hasStick_def (lam : Cardinal.{u}) :
    HasStick lam = (stick lam = Order.succ lam) :=
  rfl

/-- Logical equivalence unfolding `Cardinal.HasStick`. -/
@[simp, grind =]
theorem hasStick_iff {lam : Cardinal.{u}} :
    HasStick lam ↔ stick lam = Order.succ lam :=
  Iff.rfl

/-- For every infinite cardinal $\lambda$, $\lambda^+ \le \mathrm{stick}(\lambda)$. -/
theorem succ_le_stick {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) :
    Order.succ lam ≤ stick lam :=
  le_stickNumber_of_aleph0_le (hlam.trans (Order.le_succ lam))
    (one_le_aleph0.trans hlam) (Order.le_succ lam)

/-- For every infinite cardinal $\lambda$, `Cardinal.HasStick lam` holds if and only if
$\mathrm{stick}(\lambda) \le \lambda^+$. -/
theorem hasStick_iff_stick_le_succ {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) :
    HasStick lam ↔ stick lam ≤ Order.succ lam :=
  ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (succ_le_stick hlam)⟩

/-- Sequence characterization of `Cardinal.HasStick lam` for infinite $\lambda$: `HasStick lam`
holds if and only if there is a $\lambda^+$-sequence of $\lambda$-sized subsets of $\lambda^+$
such that every $\lambda^+$-sized subset of $\lambda^+$ contains some term of the sequence. -/
theorem hasStick_iff_exists_seq {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) :
    HasStick lam ↔
      ∃ T : (Order.succ lam).ord.ToType → Set (Order.succ lam).ord.ToType,
        (∀ η, #(T η) = lam) ∧
          ∀ A : Set (Order.succ lam).ord.ToType, #A = Order.succ lam → ∃ η, T η ⊆ A := by
  constructor
  · intro hstick
    obtain ⟨ℱ, hℱ, hcard⟩ :=
      exists_isStickFamily_card_eq_stickNumber (Order.le_succ lam)
    have hℱ_card : #(Order.succ lam).ord.ToType = #ℱ := by
      rw [mk_ord_toType, hcard]
      exact hstick.symm
    obtain ⟨e⟩ := Cardinal.eq.mp hℱ_card
    refine ⟨fun η ↦ (e η).1, fun η ↦ hℱ.1 (e η).1 (e η).2, fun A hA ↦ ?_⟩
    obtain ⟨x, hx, hsub⟩ := hℱ.2 A hA
    refine ⟨e.symm ⟨x, hx⟩, ?_⟩
    simpa only [Equiv.apply_symm_apply] using hsub
  · rintro ⟨T, hT_card, hT_guess⟩
    have hℱ : Set.IsStickFamily lam (Order.succ lam) (Set.range T) := by
      refine ⟨?_, fun A hA ↦ ?_⟩
      · rintro _ ⟨η, rfl⟩
        exact hT_card η
      · obtain ⟨η, hη⟩ := hT_guess A hA
        exact ⟨T η, mem_range_self η, hη⟩
    rw [hasStick_iff_stick_le_succ hlam]
    calc stick lam
      _ ≤ #(Set.range T) := stickNumber_le_of_isStickFamily (mk_ord_toType _) hℱ
      _ ≤ #(Order.succ lam).ord.ToType := Cardinal.mk_range_le
      _ = Order.succ lam := mk_ord_toType _

/-- For every infinite cardinal $\lambda$, the cardinal arithmetic equality $2^\lambda = \lambda^+$
implies the stick principle `Cardinal.HasStick lam`. -/
theorem hasStick_of_two_power_eq_succ {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam)
    (hGCH : (2 : Cardinal.{u}) ^ lam = Order.succ lam) : HasStick lam := by
  rw [hasStick_iff_stick_le_succ hlam]
  let μ := Order.succ lam
  have hμ_reg : μ.IsRegular := Cardinal.isRegular_succ hlam
  have hμ_inf : ℵ₀ ≤ μ := hlam.trans (Order.le_succ lam)
  let ℱ : Set (Set μ.ord.ToType) := {x : Set μ.ord.ToType | #x = lam}
  have hℱ_stick : Set.IsStickFamily lam μ ℱ :=
    Set.isStickFamily_setOf_card_eq (Order.le_succ lam)
  -- Step 1: by regularity of `μ = lam⁺`, every `lam`-sized subset of `μ` is bounded in `μ`.
  have hbdd : ∀ x ∈ ℱ, ∃ a : μ.ord.ToType, x ⊆ Set.Iio a := by
    intro x hx
    by_contra h_unbdd
    push Not at h_unbdd
    have h_iscof : IsCofinal x := fun a ↦ by
      obtain ⟨b, hb_mem, hb_notlt⟩ := not_subset.mp (h_unbdd a)
      exact ⟨b, hb_mem, not_lt.mp hb_notlt⟩
    have hle := Order.cof_le h_iscof
    rw [Ordinal.cof_toType, hμ_reg.cof_ord, hx] at hle
    exact (Order.lt_succ lam).not_ge hle
  -- Step 2: cover `ℱ` by subsets of initial segments `Set.Iio a`, each of cardinality `≤ μ`.
  let φ : (Σ a : μ.ord.ToType, Set (Set.Iio a)) → Set μ.ord.ToType :=
    fun p ↦ Subtype.val '' p.2
  have hℱ_sub : ℱ ⊆ Set.range φ := by
    intro x hx
    obtain ⟨a, ha⟩ := hbdd x hx
    refine ⟨⟨a, Subtype.val ⁻¹' x⟩, ?_⟩
    ext z
    simp only [φ, mem_image, mem_preimage, Subtype.exists, mem_Iio, exists_and_left,
      exists_prop, exists_eq_right_right, and_iff_left_iff_imp]
    exact fun hz ↦ ha hz
  have hpiece : ∀ a : μ.ord.ToType, #(Set (Set.Iio a)) ≤ μ := fun a ↦ by
    have hIio_lt : #(Set.Iio a) < μ := by
      have htype : (#μ.ord.ToType).ord =
          Ordinal.type (· < · : μ.ord.ToType → μ.ord.ToType → Prop) := by
        rw [Ordinal.type_toType, mk_ord_toType]
      simpa only [mk_ord_toType] using Cardinal.mk_Iio_lt a htype
    have hIio_le : #(Set.Iio a) ≤ lam := Order.le_of_lt_succ hIio_lt
    rw [mk_set]
    change (2 : Cardinal.{u}) ^ #(Set.Iio a) ≤ Order.succ lam
    rw [← hGCH]
    exact power_le_power_left two_ne_zero hIio_le
  -- Step 3: sum the fiber bounds over `μ` to obtain `stick lam ≤ #ℱ ≤ μ * μ = μ`.
  calc stick lam
    _ ≤ #ℱ := stickNumber_le_of_isStickFamily (mk_ord_toType μ) hℱ_stick
    _ ≤ #(Set.range φ) := Cardinal.mk_le_mk_of_subset hℱ_sub
    _ ≤ #(Σ a : μ.ord.ToType, Set (Set.Iio a)) := Cardinal.mk_range_le
    _ = sum (fun a : μ.ord.ToType ↦ #(Set (Set.Iio a))) := mk_sigma _
    _ ≤ #μ.ord.ToType * ⨆ a : μ.ord.ToType, #(Set (Set.Iio a)) := sum_le_mk_mul_iSup _
    _ ≤ μ * μ := mul_le_mul' (mk_ord_toType μ).le (ciSup_le' hpiece)
    _ = μ := mul_eq_self hμ_inf

end StickNumber

end Cardinal

namespace Ultrafilter

section GalvinProperty

/-- An ultrafilter `U` on `α` satisfies the Galvin property `HasGalvinProperty U κ μ` if every
$\mu$-indexed family of members of `U` contains a $\kappa$-sized subfamily whose intersection
belongs to `U`. -/
@[expose]
def HasGalvinProperty {α : Type u} (U : Ultrafilter α) (κ μ : Cardinal.{u}) : Prop :=
  ∀ A : μ.ord.ToType → Set α, (∀ i, A i ∈ U) →
    ∃ I : Set μ.ord.ToType, #I = κ ∧ (⋂ i ∈ I, A i) ∈ U

/-- Definitional unfolding of `Ultrafilter.HasGalvinProperty`. -/
theorem hasGalvinProperty_def {α : Type u} (U : Ultrafilter α) (κ μ : Cardinal.{u}) :
    HasGalvinProperty U κ μ =
      (∀ A : μ.ord.ToType → Set α, (∀ i, A i ∈ U) →
        ∃ I : Set μ.ord.ToType, #I = κ ∧ (⋂ i ∈ I, A i) ∈ U) :=
  rfl

/-- Logical equivalence unfolding `Ultrafilter.HasGalvinProperty`. -/
@[simp, grind =]
theorem hasGalvinProperty_iff {α : Type u} {U : Ultrafilter α} {κ μ : Cardinal.{u}} :
    HasGalvinProperty U κ μ ↔
      ∀ A : μ.ord.ToType → Set α, (∀ i, A i ∈ U) →
        ∃ I : Set μ.ord.ToType, #I = κ ∧ (⋂ i ∈ I, A i) ∈ U :=
  Iff.rfl

/-- Downward monotonicity of `Ultrafilter.HasGalvinProperty` in its first cardinal parameter:
if `U` satisfies the Galvin property for `(κ₂, μ)` and `κ₁ ≤ κ₂`, then `U` satisfies it for
`(κ₁, μ)`. -/
theorem HasGalvinProperty.mono_left {α : Type u} {U : Ultrafilter α} {κ₁ κ₂ μ : Cardinal.{u}}
    (hU : U.HasGalvinProperty κ₂ μ) (hκ : κ₁ ≤ κ₂) : U.HasGalvinProperty κ₁ μ := by
  intro A hA
  obtain ⟨I₂, hI₂_card, hI₂_mem⟩ := hU A hA
  obtain ⟨I₁, hI₁_sub, hI₁_card⟩ :=
    Cardinal.le_mk_iff_exists_subset.mp (hκ.trans_eq hI₂_card.symm)
  exact ⟨I₁, hI₁_card, U.sets_of_superset hI₂_mem (biInter_subset_biInter_left hI₁_sub)⟩

/-- Positive witness: whenever $\kappa \le \mu$, every principal ultrafilter `pure x` satisfies
`Ultrafilter.HasGalvinProperty (pure x) κ μ`. -/
theorem hasGalvinProperty_pure {α : Type u} (x : α) {κ μ : Cardinal.{u}} (h : κ ≤ μ) :
    (pure x : Ultrafilter α).HasGalvinProperty κ μ := by
  intro A hA
  obtain ⟨I, -, hI⟩ := Cardinal.le_mk_iff_exists_subset.mp
    (show κ ≤ #(Set.univ : Set μ.ord.ToType) by simpa [Cardinal.mk_ord_toType] using h)
  refine ⟨I, hI, ?_⟩
  rw [Ultrafilter.mem_pure]
  exact mem_iInter₂.mpr fun i _ ↦ (Ultrafilter.mem_pure.mp (hA i))

/-- Negative witness: if $\mu < \kappa$, no ultrafilter satisfies
`Ultrafilter.HasGalvinProperty U κ μ`. -/
theorem not_hasGalvinProperty_of_lt {α : Type u} (U : Ultrafilter α) {κ μ : Cardinal.{u}}
    (h : μ < κ) : ¬ U.HasGalvinProperty κ μ := by
  intro hU
  obtain ⟨I, hI, -⟩ := hU (fun _ ↦ univ) (fun _ ↦ U.univ_mem)
  have hle : κ ≤ μ := by
    calc κ = #I := hI.symm
      _ ≤ #μ.ord.ToType := Cardinal.mk_subtype_le _
      _ = μ := Cardinal.mk_ord_toType μ
  exact h.not_ge hle

/-- Nontrivial negative witness at $\kappa = \mu = \aleph_0$: no ultrafilter on $\mathbb{N}$
extending the cofinite filter satisfies `Ultrafilter.HasGalvinProperty U ℵ₀ ℵ₀`. -/
theorem not_hasGalvinProperty_aleph0_of_le_cofinite (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ Filter.cofinite) :
    ¬ U.HasGalvinProperty (ℵ₀ : Cardinal.{0}) ℵ₀ := by
  intro hGal
  have heq : #(ℵ₀ : Cardinal.{0}).ord.ToType = #ℕ := by
    rw [Cardinal.mk_ord_toType, Cardinal.mk_nat]
  obtain ⟨e⟩ := Cardinal.eq.mp heq
  let A : (ℵ₀ : Cardinal.{0}).ord.ToType → Set ℕ := fun i ↦ Set.Ici (e i)
  have hA : ∀ i, A i ∈ U := fun i ↦ by
    apply hU
    rw [Filter.mem_cofinite]
    have hcompl : (A i)ᶜ = Set.Iio (e i) := Set.compl_Ici
    rw [hcompl]
    exact Set.finite_lt_nat (e i)
  obtain ⟨I, hI_card, hI_mem⟩ := hGal A hA
  have hI_inf : I.Infinite := by
    rw [← Set.infinite_coe_iff, Cardinal.infinite_iff, hI_card]
  have hempty : (⋂ i ∈ I, A i) = ∅ := by
    ext m
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    have hfin : (e ⁻¹' Set.Iic m).Finite := (Set.finite_le_nat m).preimage e.injective.injOn
    obtain ⟨i, hiI, hi_not⟩ := (hI_inf.sdiff hfin).nonempty
    exact ⟨i, hiI, fun hm ↦ hi_not hm⟩
  rw [hempty] at hI_mem
  exact U.empty_notMem hI_mem

/-- Existence of an ultrafilter on $\mathbb{N}$ failing `Ultrafilter.HasGalvinProperty U ℵ₀ ℵ₀`. -/
theorem exists_not_hasGalvinProperty_aleph0 :
    ∃ U : Ultrafilter ℕ, ¬ U.HasGalvinProperty (ℵ₀ : Cardinal.{0}) ℵ₀ :=
  ⟨Ultrafilter.of Filter.cofinite,
    not_hasGalvinProperty_aleph0_of_le_cofinite _ (Ultrafilter.of_le Filter.cofinite)⟩

end GalvinProperty

end Ultrafilter
