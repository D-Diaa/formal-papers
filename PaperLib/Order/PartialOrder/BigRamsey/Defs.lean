module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.PowersetCard

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Big Ramsey Homogeneity and Big Ramsey Degrees on Preorders

This module introduces the foundational theory of $t$-homogeneity, big Ramsey homogeneity,
big Ramsey bounds, and big Ramsey degrees for $n$-element subsets of a preordered set `α`:

1. **`PaperLib.Order.IsTHomogeneous`**: a subset `S : Set α` is $t$-homogeneous for a coloring
   `c : Set.powersetCard α n → κ` when the colors appearing on $n$-element subsets of `S` are
   covered by a `Finset κ` of cardinality at most `t` (equivalently, the `Set.encard` of the image
   of `c` on $\{e \in \binom{\alpha}{n} : e \subseteq S\}$ is at most `t`).
2. **`PaperLib.Order.IsBigRamseyHomogeneous`**: `S` is `α`-$t$-homogeneous for `c` when
   `Nonempty (S ≃o α)` and `PaperLib.Order.IsTHomogeneous c t S`.
3. **`PaperLib.Order.HasBigRamseyBound`**: `t` is a uniform big Ramsey bound for `n`-subsets of `α`
   when every finite coloring `Set.powersetCard α n → Fin (r + 1)` admits an `α`-$t$-homogeneous
   subset (extended in `PaperLib.Order.hasBigRamseyBound_forall_finite` to arbitrary finite color
   types in any universe).
4. **`PaperLib.Order.bigRamseyDegree`**: the infimum in `ℕ∞` of all `t : ℕ` satisfying
   `PaperLib.Order.HasBigRamseyBound α n t`, yielding `⊤` when no finite bound exists.

We establish complete `_iff` characterization APIs, order-isomorphism invariance across arbitrary
universe levels (`PaperLib.Order.bigRamseyDegree_congr`), general upper- and lower-bound criteria,
exact evaluations for $n = 0$ (`PaperLib.Order.bigRamseyDegree_zero_left`) and finite preorders
(`PaperLib.Order.bigRamseyDegree_of_finite`), and separation examples on `Fin 2`.

## Main declarations

- `PaperLib.Order.IsTHomogeneous`, `PaperLib.Order.isTHomogeneous_iff`,
  `PaperLib.Order.IsTHomogeneous.mono_t`, `PaperLib.Order.IsTHomogeneous.mono_set`,
  `PaperLib.Order.IsTHomogeneous.comp`, `PaperLib.Order.IsTHomogeneous.image_embedding`,
  `PaperLib.Order.isTHomogeneous_zero_iff`, `PaperLib.Order.isTHomogeneous_zero_left`,
  `PaperLib.Order.isTHomogeneous_one_of_forall_eq`, `PaperLib.Order.isTHomogeneous_one_iff`,
  `PaperLib.Order.isTHomogeneous_iff_encard_le`
- `PaperLib.Order.IsBigRamseyHomogeneous`, `PaperLib.Order.isBigRamseyHomogeneous_iff`,
  `PaperLib.Order.IsBigRamseyHomogeneous.orderIso`,
  `PaperLib.Order.IsBigRamseyHomogeneous.isTHomogeneous`,
  `PaperLib.Order.IsBigRamseyHomogeneous.mono_t`, `PaperLib.Order.IsBigRamseyHomogeneous.comp`,
  `PaperLib.Order.IsBigRamseyHomogeneous.image_orderIso`
- `PaperLib.Order.HasBigRamseyBound`, `PaperLib.Order.hasBigRamseyBound_iff`,
  `PaperLib.Order.HasBigRamseyBound.mono`, `PaperLib.Order.hasBigRamseyBound_forall_finite`,
  `PaperLib.Order.hasBigRamseyBound_iff_forall_pos`,
  `PaperLib.Order.hasBigRamseyBound_iff_forall_finite`, `PaperLib.Order.hasBigRamseyBound_congr`,
  `PaperLib.Order.hasBigRamseyBound_of_orderEmbedding`,
  `PaperLib.Order.hasBigRamseyBound_zero_left`,
  `PaperLib.Order.not_hasBigRamseyBound_zero_of_nonempty`,
  `PaperLib.Order.one_le_bigRamseyDegree_of_nonempty`
- `PaperLib.Order.bigRamseyDegree`, `PaperLib.Order.bigRamseyDegree_def`,
  `PaperLib.Order.bigRamseyDegree_le_natCast_iff`, `PaperLib.Order.bigRamseyDegree_le_zero_iff`,
  `PaperLib.Order.bigRamseyDegree_eq_zero_iff`, `PaperLib.Order.natCast_lt_bigRamseyDegree_iff`,
  `PaperLib.Order.natCast_le_bigRamseyDegree_iff`,
  `PaperLib.Order.natCast_add_one_le_bigRamseyDegree_iff`,
  `PaperLib.Order.bigRamseyDegree_eq_natCast_iff`, `PaperLib.Order.bigRamseyDegree_eq_top_iff`,
  `PaperLib.Order.bigRamseyDegree_lt_top_iff`, `PaperLib.Order.bigRamseyDegree_congr`,
  `PaperLib.Order.bigRamseyDegree_le_card_of_forall`,
  `PaperLib.Order.card_le_bigRamseyDegree_of_surjOn`,
  `PaperLib.Order.card_le_bigRamseyDegree_of_forall_mem_range`,
  `PaperLib.Order.bigRamseyDegree_zero_left`, `PaperLib.Order.bigRamseyDegree_of_finite`
-/

public section

namespace PaperLib.Order

section Homogeneity

variable {α β κ μ : Type*} {n t : ℕ}

/-- A subset `S : Set α` is `t`-homogeneous for a coloring `c : Set.powersetCard α n → κ` if there
exists a finite palette `C : Finset κ` of cardinality at most `t` containing the colors of all
`n`-element subsets of `S`. -/
@[expose]
def IsTHomogeneous (c : Set.powersetCard α n → κ) (t : ℕ) (S : Set α) : Prop :=
  ∃ C : Finset κ, C.card ≤ t ∧ ∀ e : Set.powersetCard α n, (e : Set α) ⊆ S → c e ∈ C

/-- Equivalence characterization of `PaperLib.Order.IsTHomogeneous`. -/
@[grind =]
theorem isTHomogeneous_iff {c : Set.powersetCard α n → κ} {t : ℕ} {S : Set α} :
    IsTHomogeneous c t S ↔
      ∃ C : Finset κ, C.card ≤ t ∧ ∀ e : Set.powersetCard α n, (e : Set α) ⊆ S → c e ∈ C :=
  Iff.rfl

/-- Increasing the allowed color bound preserves `PaperLib.Order.IsTHomogeneous`. -/
@[gcongr]
theorem IsTHomogeneous.mono_t {c : Set.powersetCard α n → κ} {t₁ t₂ : ℕ} {S : Set α}
    (ht : t₁ ≤ t₂) (h : IsTHomogeneous c t₁ S) : IsTHomogeneous c t₂ S := by
  obtain ⟨C, hC, hmem⟩ := h
  exact ⟨C, hC.trans ht, hmem⟩

/-- Shrinking the subset preserves `PaperLib.Order.IsTHomogeneous`. -/
@[gcongr]
theorem IsTHomogeneous.mono_set {c : Set.powersetCard α n → κ} {t : ℕ} {S₁ S₂ : Set α}
    (hS : S₁ ⊆ S₂) (h : IsTHomogeneous c t S₂) : IsTHomogeneous c t S₁ := by
  obtain ⟨C, hC, hmem⟩ := h
  exact ⟨C, hC, fun e he ↦ hmem e (he.trans hS)⟩

/-- Post-composing a coloring with `f : κ → μ` preserves `PaperLib.Order.IsTHomogeneous`. -/
theorem IsTHomogeneous.comp {c : Set.powersetCard α n → κ} {t : ℕ} {S : Set α}
    (h : IsTHomogeneous c t S) (f : κ → μ) : IsTHomogeneous (f ∘ c) t S := by
  classical
  obtain ⟨C, hC, hmem⟩ := h
  exact ⟨C.image f, Finset.card_image_le.trans hC,
    fun e he ↦ Finset.mem_image_of_mem f (hmem e he)⟩

/-- Transporting `PaperLib.Order.IsTHomogeneous` forward along an embedding `f : β ↪ α`. -/
theorem IsTHomogeneous.image_embedding (f : β ↪ α) {c : Set.powersetCard α n → κ} {t : ℕ}
    {S : Set β} (h : IsTHomogeneous (fun e ↦ c (Set.powersetCard.map n f e)) t S) :
    IsTHomogeneous c t (f '' S) := by
  classical
  obtain ⟨C, hC, hmem⟩ := h
  refine ⟨C, hC, fun e he ↦ ?_⟩
  choose g hgS hgf using fun x : (e : Finset α) ↦ he x.2
  have hg_inj : Function.Injective g :=
    fun x y hxy ↦ Subtype.ext ((hgf x).symm.trans ((congrArg f hxy).trans (hgf y)))
  let e' : Set.powersetCard β n :=
    ⟨(e : Finset α).attach.map ⟨g, hg_inj⟩, by rw [Set.powersetCard.mem_iff, Finset.card_map,
      Finset.card_attach, e.prop]⟩
  have hmap : Set.powersetCard.map n f e' = e := by
    ext a
    simp only [Set.powersetCard.val_map, Finset.mem_map, e', Finset.mem_attach, true_and,
      Subtype.exists, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rwa [hgf ⟨x, hx⟩]
    · intro ha
      exact ⟨g ⟨a, ha⟩, ⟨a, ha, rfl⟩, hgf ⟨a, ha⟩⟩
  have he'S : (e' : Set β) ⊆ S := by
    intro b hb
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨x, _, rfl⟩
    exact hgS x
  simpa [hmap] using hmem e' he'S

/-- A subset `S` is `0`-homogeneous if and only if no `n`-element subset of `S` exists. -/
theorem isTHomogeneous_zero_iff (c : Set.powersetCard α n → κ) (S : Set α) :
    IsTHomogeneous c 0 S ↔ ∀ e : Set.powersetCard α n, ¬ (e : Set α) ⊆ S := by
  constructor
  · rintro ⟨C, hC, hmem⟩ e he
    rw [Nat.le_zero, Finset.card_eq_zero] at hC
    subst hC
    exact Finset.notMem_empty _ (hmem e he)
  · intro hempty
    exact ⟨∅, le_rfl, fun e he ↦ (hempty e he).elim⟩

/-- Every subset is `1`-homogeneous (and hence `t`-homogeneous for `1 ≤ t`) when `n = 0`. -/
theorem isTHomogeneous_zero_left (c : Set.powersetCard α 0 → κ) (S : Set α) :
    IsTHomogeneous c 1 S := by
  refine ⟨{c ⟨∅, Finset.card_empty⟩}, by simp, fun e _ ↦ ?_⟩
  have he : e = ⟨∅, Finset.card_empty⟩ := Subtype.ext (Finset.card_eq_zero.mp e.prop)
  simp [he]

/-- If `c` is constant on `n`-element subsets of `S`, then `S` is `1`-homogeneous. -/
theorem isTHomogeneous_one_of_forall_eq {c : Set.powersetCard α n → κ} {S : Set α} (a : κ)
    (ha : ∀ e : Set.powersetCard α n, (e : Set α) ⊆ S → c e = a) :
    IsTHomogeneous c 1 S :=
  ⟨{a}, by simp, fun e he ↦ by simp [ha e he]⟩

/-- When `S` contains at least one `n`-element subset, `1`-homogeneity reduces to constancy on
`n`-element subsets of `S`. -/
theorem isTHomogeneous_one_iff {c : Set.powersetCard α n → κ} {S : Set α}
    (hne : ∃ e : Set.powersetCard α n, (e : Set α) ⊆ S) :
    IsTHomogeneous c 1 S ↔ ∃ a : κ, ∀ e : Set.powersetCard α n, (e : Set α) ⊆ S → c e = a := by
  constructor
  · rintro ⟨C, hC, hmem⟩
    obtain ⟨e₀, he₀⟩ := hne
    have hcard : C.card = 1 :=
      le_antisymm hC (Finset.card_pos.mpr ⟨c e₀, hmem e₀ he₀⟩)
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    exact ⟨a, fun e he ↦ by simpa using hmem e he⟩
  · rintro ⟨a, ha⟩
    exact isTHomogeneous_one_of_forall_eq a ha

/-- A subset `S` is `t`-homogeneous for `c` if and only if the `Set.encard` of colors realized by
`n`-element subsets of `S` is at most `t`. -/
theorem isTHomogeneous_iff_encard_le {c : Set.powersetCard α n → κ} {t : ℕ} {S : Set α} :
    IsTHomogeneous c t S ↔ (c '' {e : Set.powersetCard α n | (e : Set α) ⊆ S}).encard ≤ t := by
  constructor
  · rintro ⟨C, hC, hmem⟩
    have hsub : (c '' {e : Set.powersetCard α n | (e : Set α) ⊆ S}) ⊆ (C : Set κ) := by
      rintro _ ⟨e, he, rfl⟩
      exact hmem e he
    refine (Set.encard_le_encard hsub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.mpr hC
  · intro hencard
    have hfin : (c '' {e : Set.powersetCard α n | (e : Set α) ⊆ S}).Finite :=
      Set.finite_of_encard_le_coe hencard
    refine ⟨hfin.toFinset, ?_, fun e he ↦ hfin.mem_toFinset.mpr ⟨e, he, rfl⟩⟩
    rw [← Nat.cast_le (α := ℕ∞), ← hfin.encard_eq_coe_toFinset_card]
    exact hencard

end Homogeneity

section BigRamseyHomogeneity

variable {α β κ μ : Type*} [Preorder α] [Preorder β] {n : ℕ}

/-- A subset `S : Set α` is `α`-`t`-homogeneous (big-Ramsey `t`-homogeneous) for `c` if `S` is
order-isomorphic to `α` and `t`-homogeneous for `c`. -/
@[expose]
def IsBigRamseyHomogeneous (c : Set.powersetCard α n → κ) (t : ℕ) (S : Set α) : Prop :=
  Nonempty (S ≃o α) ∧ IsTHomogeneous c t S

/-- Equivalence characterization of `PaperLib.Order.IsBigRamseyHomogeneous`. -/
@[grind =]
theorem isBigRamseyHomogeneous_iff {c : Set.powersetCard α n → κ} {t : ℕ} {S : Set α} :
    IsBigRamseyHomogeneous c t S ↔ Nonempty (S ≃o α) ∧ IsTHomogeneous c t S :=
  Iff.rfl

/-- An `α`-`t`-homogeneous subset is order-isomorphic to `α`. -/
theorem IsBigRamseyHomogeneous.orderIso {c : Set.powersetCard α n → κ} {t : ℕ} {S : Set α}
    (h : IsBigRamseyHomogeneous c t S) : Nonempty (S ≃o α) :=
  h.1

/-- An `α`-`t`-homogeneous subset is `t`-homogeneous. -/
theorem IsBigRamseyHomogeneous.isTHomogeneous {c : Set.powersetCard α n → κ} {t : ℕ} {S : Set α}
    (h : IsBigRamseyHomogeneous c t S) : IsTHomogeneous c t S :=
  h.2

/-- Increasing the color bound preserves `PaperLib.Order.IsBigRamseyHomogeneous`. -/
@[gcongr]
theorem IsBigRamseyHomogeneous.mono_t {c : Set.powersetCard α n → κ} {t₁ t₂ : ℕ} {S : Set α}
    (ht : t₁ ≤ t₂) (h : IsBigRamseyHomogeneous c t₁ S) : IsBigRamseyHomogeneous c t₂ S :=
  ⟨h.1, h.2.mono_t ht⟩

/-- Post-composing a coloring with `f : κ → μ` preserves
`PaperLib.Order.IsBigRamseyHomogeneous`. -/
theorem IsBigRamseyHomogeneous.comp {c : Set.powersetCard α n → κ} {t : ℕ} {S : Set α}
    (h : IsBigRamseyHomogeneous c t S) (f : κ → μ) : IsBigRamseyHomogeneous (f ∘ c) t S :=
  ⟨h.1, h.2.comp f⟩

private def orderIsoSetImage (e : α ≃o β) (S : Set α) : S ≃o (e '' S : Set β) where
  toFun x := ⟨e x.1, x.1, x.2, rfl⟩
  invFun y := ⟨e.symm y.1, by
    rcases y.2 with ⟨x, hx, hxy⟩
    simpa [← hxy] using hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := by
    intro x y
    exact e.map_rel_iff

/-- Transporting `PaperLib.Order.IsBigRamseyHomogeneous` forward along an order isomorphism
`e : α ≃o β`. -/
theorem IsBigRamseyHomogeneous.image_orderIso (e : α ≃o β)
    {c : Set.powersetCard β n → κ} {t : ℕ} {S : Set α}
    (h : IsBigRamseyHomogeneous (fun s ↦ c (Set.powersetCard.map n e.toEquiv.toEmbedding s)) t S) :
    IsBigRamseyHomogeneous c t (e '' S) := by
  refine ⟨⟨(orderIsoSetImage e S).symm.trans (h.orderIso.some.trans e)⟩, ?_⟩
  exact h.isTHomogeneous.image_embedding e.toEquiv.toEmbedding

end BigRamseyHomogeneity

section BigRamseyBound

universe u v

/-- A preordered set `α` satisfies `PaperLib.Order.HasBigRamseyBound α n t` when every nonempty
finite coloring `Set.powersetCard α n → Fin (r + 1)` admits an `α`-`t`-homogeneous subset. -/
@[expose]
def HasBigRamseyBound (α : Type u) [Preorder α] (n t : ℕ) : Prop :=
  ∀ (r : ℕ) (c : Set.powersetCard α n → Fin (r + 1)),
    ∃ S : Set α, IsBigRamseyHomogeneous c t S

/-- Equivalence characterization of `PaperLib.Order.HasBigRamseyBound`. -/
@[grind =]
theorem hasBigRamseyBound_iff {α : Type u} [Preorder α] {n t : ℕ} :
    HasBigRamseyBound α n t ↔
      ∀ (r : ℕ) (c : Set.powersetCard α n → Fin (r + 1)),
        ∃ S : Set α, IsBigRamseyHomogeneous c t S :=
  Iff.rfl

/-- Increasing the color bound preserves `PaperLib.Order.HasBigRamseyBound`. -/
@[gcongr]
theorem HasBigRamseyBound.mono {α : Type u} [Preorder α] {n t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (h : HasBigRamseyBound α n t₁) : HasBigRamseyBound α n t₂ := fun r c ↦ by
  obtain ⟨S, hS⟩ := h r c
  exact ⟨S, hS.mono_t ht⟩

/-- A big Ramsey bound extends to colorings into an arbitrary `[Finite κ]` type in any universe,
including empty codomains when `Set.powersetCard α n` is empty. -/
theorem hasBigRamseyBound_forall_finite {α : Type u} [Preorder α] {n t : ℕ}
    (h : HasBigRamseyBound α n t) {κ : Type v} [Finite κ] (c : Set.powersetCard α n → κ) :
    ∃ S : Set α, IsBigRamseyHomogeneous c t S := by
  cases isEmpty_or_nonempty κ with
  | inl hempty =>
    refine ⟨Set.univ, ⟨OrderIso.Set.univ⟩, ⟨∅, Nat.zero_le t, fun e _ ↦ ?_⟩⟩
    exact False.elim (hempty.false (c e))
  | inr hne =>
    obtain ⟨r', ⟨eκ⟩⟩ := Finite.exists_equiv_fin κ
    cases r' with
    | zero => exact False.elim (Fin.elim0 (eκ hne.some))
    | succ r =>
      obtain ⟨S, hS⟩ := h r (eκ ∘ c)
      refine ⟨S, hS.orderIso, ?_⟩
      simpa [Function.comp_def] using hS.isTHomogeneous.comp eκ.symm

/-- `PaperLib.Order.HasBigRamseyBound α n t` is equivalent to bounding all colorings into `Fin r`
with `1 ≤ r`. -/
theorem hasBigRamseyBound_iff_forall_pos {α : Type u} [Preorder α] {n t : ℕ} :
    HasBigRamseyBound α n t ↔
      ∀ (r : ℕ), 1 ≤ r → ∀ (c : Set.powersetCard α n → Fin r),
        ∃ S : Set α, IsBigRamseyHomogeneous c t S := by
  constructor
  · intro h r _ c
    exact hasBigRamseyBound_forall_finite h c
  · intro h r c
    exact h (r + 1) (Nat.succ_pos r) c

/-- `PaperLib.Order.HasBigRamseyBound α n t` is equivalent to bounding all colorings into finite
types `κ : Type v`. -/
theorem hasBigRamseyBound_iff_forall_finite {α : Type u} [Preorder α] {n t : ℕ} :
    HasBigRamseyBound α n t ↔
      ∀ {κ : Type v} [Finite κ] (c : Set.powersetCard α n → κ),
        ∃ S : Set α, IsBigRamseyHomogeneous c t S := by
  refine ⟨fun h _ _ c ↦ hasBigRamseyBound_forall_finite h c, fun h r c ↦ ?_⟩
  let e : Fin (r + 1) ≃ ULift.{v} (Fin (r + 1)) := Equiv.ulift.symm
  obtain ⟨S, hS⟩ := h (fun s ↦ e (c s))
  refine ⟨S, hS.orderIso, ?_⟩
  simpa [Function.comp_def] using hS.isTHomogeneous.comp e.symm

/-- Order-isomorphic preorders have identical big Ramsey bounds across arbitrary universes. -/
theorem hasBigRamseyBound_congr {α : Type u} {β : Type v} [Preorder α] [Preorder β]
    (e : α ≃o β) (n t : ℕ) :
    HasBigRamseyBound α n t ↔ HasBigRamseyBound β n t := by
  have forward : ∀ {γ : Type u} {δ : Type v} [Preorder γ] [Preorder δ],
      (γ ≃o δ) → HasBigRamseyBound γ n t → HasBigRamseyBound δ n t := by
    intro γ δ _ _ e' hγ r c
    obtain ⟨S, hS⟩ := hγ r (fun s ↦ c (Set.powersetCard.map n e'.toEquiv.toEmbedding s))
    exact ⟨e' '' S, hS.image_orderIso e'⟩
  have backward : ∀ {γ : Type u} {δ : Type v} [Preorder γ] [Preorder δ],
      (γ ≃o δ) → HasBigRamseyBound δ n t → HasBigRamseyBound γ n t := by
    intro γ δ _ _ e' hδ r c
    obtain ⟨S, hS⟩ := hδ r (fun s ↦ c (Set.powersetCard.map n e'.symm.toEquiv.toEmbedding s))
    exact ⟨e'.symm '' S, hS.image_orderIso e'.symm⟩
  exact ⟨forward e, backward e⟩

/-- Every preorder admits big Ramsey bound `1` at `n = 0`. -/
theorem hasBigRamseyBound_zero_left (α : Type u) [Preorder α] :
    HasBigRamseyBound α 0 1 := fun _ c ↦
  ⟨Set.univ, ⟨OrderIso.Set.univ⟩, isTHomogeneous_zero_left c Set.univ⟩

/-- No nonempty collection of `n`-subsets admits big Ramsey bound `0`. -/
theorem not_hasBigRamseyBound_zero_of_nonempty (α : Type u) [Preorder α] (n : ℕ)
    [hne : Nonempty (Set.powersetCard α n)] : ¬ HasBigRamseyBound α n 0 := by
  intro h
  obtain ⟨S, ⟨φ⟩, h0⟩ := h 0 (fun _ ↦ 0)
  obtain ⟨e⟩ := hne
  let e' : Set.powersetCard α n := Set.powersetCard.map n
    ⟨fun x ↦ (φ.symm x).1, fun _ _ hx ↦ φ.symm.injective (Subtype.ext hx)⟩ e
  refine (isTHomogeneous_zero_iff (fun _ : Set.powersetCard α n ↦ (0 : Fin 1)) S).mp h0 e' ?_
  intro x hx
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨y, _, rfl⟩
  exact (φ.symm y).2

/-- Criterion to establish `PaperLib.Order.HasBigRamseyBound α n t` from self-order-embeddings: if
every finite coloring admits an order embedding `f : α ↪o α` whose range is `t`-homogeneous, then
`PaperLib.Order.HasBigRamseyBound α n t`. -/
theorem hasBigRamseyBound_of_orderEmbedding {α : Type u} [Preorder α] {n t : ℕ}
    (h : ∀ (r : ℕ) (c : Set.powersetCard α n → Fin (r + 1)),
      ∃ f : α ↪o α, IsTHomogeneous c t (Set.range f)) :
    HasBigRamseyBound α n t := fun r c ↦ by
  obtain ⟨f, hf⟩ := h r c
  exact ⟨Set.range f, ⟨OrderEmbedding.orderIso.symm⟩, hf⟩

end BigRamseyBound

section BigRamseyDegree

universe u v

/-- The big Ramsey degree $T(n, \alpha) \in \mathbb{N} \cup \{\infty\}$ of `n`-element subsets of
a preordered set `α`, defined as the least `t : ℕ` satisfying
`PaperLib.Order.HasBigRamseyBound α n t` (or `⊤` when no finite bound exists). -/
@[expose]
noncomputable def bigRamseyDegree (n : ℕ) (α : Type u) [Preorder α] : ℕ∞ :=
  ⨅ t ∈ {t : ℕ | HasBigRamseyBound α n t}, (t : ℕ∞)

/-- Definitional expansion of `PaperLib.Order.bigRamseyDegree`. -/
theorem bigRamseyDegree_def (n : ℕ) (α : Type u) [Preorder α] :
    bigRamseyDegree n α = ⨅ t ∈ {t : ℕ | HasBigRamseyBound α n t}, (t : ℕ∞) :=
  rfl

/-- Characterization of upper bounds `bigRamseyDegree n α ≤ t` for `t : ℕ`. -/
@[simp, grind =]
theorem bigRamseyDegree_le_natCast_iff {α : Type u} [Preorder α] {n t : ℕ} :
    bigRamseyDegree n α ≤ (t : ℕ∞) ↔ HasBigRamseyBound α n t := by
  constructor
  · intro hle
    by_cases hne : {u : ℕ | HasBigRamseyBound α n u}.Nonempty
    · have hsInf : bigRamseyDegree n α = ((sInf {u : ℕ | HasBigRamseyBound α n u} : ℕ) : ℕ∞) := by
        rw [bigRamseyDegree_def, ENat.natCast_sInf hne]
      rw [hsInf, Nat.cast_le] at hle
      exact (Nat.sInf_mem hne).mono hle
    · have htop : bigRamseyDegree n α = ⊤ := by
        simp only [bigRamseyDegree_def, iInf_eq_top]
        intro u hu
        exact False.elim (hne ⟨u, hu⟩)
      rw [htop] at hle
      exact False.elim (not_lt_of_ge hle (ENat.natCast_lt_top t))
  · intro h
    rw [bigRamseyDegree_def]
    exact iInf₂_le t h

/-- Characterization of `bigRamseyDegree n α ≤ 0`. -/
theorem bigRamseyDegree_le_zero_iff {α : Type u} [Preorder α] {n : ℕ} :
    bigRamseyDegree n α ≤ 0 ↔ HasBigRamseyBound α n 0 := by
  simpa using bigRamseyDegree_le_natCast_iff (α := α) (n := n) (t := 0)

/-- Characterization of `bigRamseyDegree n α = 0`. -/
@[simp, grind =]
theorem bigRamseyDegree_eq_zero_iff {α : Type u} [Preorder α] {n : ℕ} :
    bigRamseyDegree n α = 0 ↔ HasBigRamseyBound α n 0 := by
  simpa using bigRamseyDegree_le_zero_iff (α := α) (n := n)

/-- Characterization of strict lower bounds `(t : ℕ∞) < bigRamseyDegree n α` for `t : ℕ`. -/
theorem natCast_lt_bigRamseyDegree_iff {α : Type u} [Preorder α] {n t : ℕ} :
    (t : ℕ∞) < bigRamseyDegree n α ↔ ¬ HasBigRamseyBound α n t := by
  rw [← not_le, bigRamseyDegree_le_natCast_iff]

/-- Characterization of lower bounds `(t : ℕ∞) ≤ bigRamseyDegree n α` for `t : ℕ`. -/
theorem natCast_le_bigRamseyDegree_iff {α : Type u} [Preorder α] {n t : ℕ} :
    (t : ℕ∞) ≤ bigRamseyDegree n α ↔ ∀ u < t, ¬ HasBigRamseyBound α n u := by
  constructor
  · intro h u hu hb
    have h1 : (t : ℕ∞) ≤ (u : ℕ∞) := h.trans (bigRamseyDegree_le_natCast_iff.mpr hb)
    exact Nat.not_lt_of_ge (Nat.cast_le.mp h1) hu
  · intro h
    by_contra! hlt
    have htop : bigRamseyDegree n α < ⊤ := hlt.trans_le le_top
    exact h (ENat.lift (bigRamseyDegree n α) htop) (ENat.lift_lt_iff.mpr hlt)
      (bigRamseyDegree_le_natCast_iff.mp (ENat.natCast_lift (bigRamseyDegree n α) htop).symm.le)

/-- Characterization of `(t + 1 : ℕ∞) ≤ bigRamseyDegree n α` for `t : ℕ`. -/
theorem natCast_add_one_le_bigRamseyDegree_iff {α : Type u} [Preorder α] {n t : ℕ} :
    ((t + 1 : ℕ) : ℕ∞) ≤ bigRamseyDegree n α ↔ ¬ HasBigRamseyBound α n t := by
  rw [natCast_le_bigRamseyDegree_iff]
  exact ⟨fun h hb ↦ h t (Nat.lt_succ_self t) hb,
    fun h u hu hb ↦ h (hb.mono (Nat.le_of_lt_succ hu))⟩

/-- Exact characterization of `bigRamseyDegree n α = t` for `t : ℕ`. -/
theorem bigRamseyDegree_eq_natCast_iff {α : Type u} [Preorder α] {n t : ℕ} :
    bigRamseyDegree n α = (t : ℕ∞) ↔
      HasBigRamseyBound α n t ∧ ∀ u < t, ¬ HasBigRamseyBound α n u := by
  rw [le_antisymm_iff, bigRamseyDegree_le_natCast_iff, natCast_le_bigRamseyDegree_iff]

/-- Characterization of `bigRamseyDegree n α = ⊤`. -/
theorem bigRamseyDegree_eq_top_iff {α : Type u} [Preorder α] {n : ℕ} :
    bigRamseyDegree n α = ⊤ ↔ ∀ t : ℕ, ¬ HasBigRamseyBound α n t := by
  constructor
  · intro h t ht
    have hle := bigRamseyDegree_le_natCast_iff.mpr ht
    rw [h] at hle
    exact not_lt_of_ge hle (ENat.natCast_lt_top t)
  · intro h
    simp only [bigRamseyDegree_def, iInf_eq_top]
    exact fun t ht ↦ False.elim (h t ht)

/-- Characterization of finiteness `bigRamseyDegree n α < ⊤`. -/
theorem bigRamseyDegree_lt_top_iff {α : Type u} [Preorder α] {n : ℕ} :
    bigRamseyDegree n α < ⊤ ↔ ∃ t : ℕ, HasBigRamseyBound α n t := by
  rw [lt_top_iff_ne_top, ne_eq, bigRamseyDegree_eq_top_iff]
  push Not
  rfl

/-- Order-isomorphic preorders have identical big Ramsey degrees across arbitrary universes. -/
theorem bigRamseyDegree_congr {α : Type u} {β : Type v} [Preorder α] [Preorder β]
    (e : α ≃o β) (n : ℕ) :
    bigRamseyDegree n α = bigRamseyDegree n β := by
  simp only [bigRamseyDegree_def]
  refine iInf_congr fun t ↦ ?_
  by_cases h : HasBigRamseyBound α n t
  · have h' : HasBigRamseyBound β n t := (hasBigRamseyBound_congr e n t).mp h
    simp only [Set.mem_ofPred_eq, h, h', iInf_pos]
  · have h' : ¬ HasBigRamseyBound β n t := mt (hasBigRamseyBound_congr e n t).mpr h
    simp only [Set.mem_ofPred_eq, h, h', not_false_eq_true, iInf_neg]

/-- Upper-bound criterion: if every finite coloring admits an `α`-isomorphic subset `S` whose
colors on `n`-subsets of `S` factor through a finite type `ι`, then
`bigRamseyDegree n α ≤ Fintype.card ι`. -/
theorem bigRamseyDegree_le_card_of_forall {α : Type u} {ι : Type v} [Preorder α] [Fintype ι]
    {n : ℕ}
    (h : ∀ (r : ℕ) (c : Set.powersetCard α n → Fin (r + 1)),
      ∃ S : Set α, Nonempty (S ≃o α) ∧
        ∃ g : ι → Fin (r + 1), ∀ e : Set.powersetCard α n, (e : Set α) ⊆ S → c e ∈ Set.range g) :
    bigRamseyDegree n α ≤ Fintype.card ι := by
  rw [bigRamseyDegree_le_natCast_iff]
  intro r c
  obtain ⟨S, hS, g, hg⟩ := h r c
  classical
  refine ⟨S, hS, Finset.univ.image g, Finset.card_image_le.trans (by simp), fun e he ↦ ?_⟩
  obtain ⟨i, hi⟩ := hg e he
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩

/-- Lower-bound criterion: if a single coloring `c : Set.powersetCard α n → κ` realizes every color
in a finite palette `K : Finset κ` inside every `α`-isomorphic subset `S`, then
`K.card ≤ bigRamseyDegree n α`. -/
theorem card_le_bigRamseyDegree_of_surjOn {α : Type u} {κ : Type v} [Preorder α]
    {n : ℕ} (c : Set.powersetCard α n → κ) (K : Finset κ)
    (h : ∀ S : Set α, Nonempty (S ≃o α) →
      ∀ k ∈ K, ∃ e : Set.powersetCard α n, (e : Set α) ⊆ S ∧ c e = k) :
    (K.card : ℕ∞) ≤ bigRamseyDegree n α := by
  by_cases hK : K.Nonempty
  · obtain ⟨k₀, hk₀⟩ := hK
    classical
    let c' : Set.powersetCard α n → K := fun e ↦
      if he : c e ∈ K then ⟨c e, he⟩ else ⟨k₀, hk₀⟩
    rw [natCast_le_bigRamseyDegree_iff]
    intro u hu hb
    obtain ⟨S, hS, C, hC, hmem⟩ := hasBigRamseyBound_forall_finite hb c'
    have hsub : (Finset.univ : Finset K) ⊆ C := fun x _ ↦ by
      obtain ⟨e, heS, hec⟩ := h S hS x.1 x.2
      have hce' : c' e = x := Subtype.ext (by simp [c', hec, x.2])
      exact hce' ▸ hmem e heS
    have hcard : K.card ≤ C.card := by
      simpa using Finset.card_le_card hsub
    exact Nat.not_lt_of_ge (hcard.trans hC) hu
  · rw [Finset.not_nonempty_iff_eq_empty] at hK
    simp [hK]

/-- Lower-bound criterion on a finite color type `κ`: if a single coloring realizes every color in
`κ` inside every `α`-isomorphic subset, then `Fintype.card κ ≤ bigRamseyDegree n α`. -/
theorem card_le_bigRamseyDegree_of_forall_mem_range {α : Type u} {κ : Type v} [Preorder α]
    [Fintype κ] {n : ℕ} (c : Set.powersetCard α n → κ)
    (h : ∀ S : Set α, Nonempty (S ≃o α) →
      ∀ k : κ, ∃ e : Set.powersetCard α n, (e : Set α) ⊆ S ∧ c e = k) :
    (Fintype.card κ : ℕ∞) ≤ bigRamseyDegree n α := by
  simpa using card_le_bigRamseyDegree_of_surjOn c Finset.univ (fun S hS k _ ↦ h S hS k)

/-- Any preorder with at least one `n`-element subset has big Ramsey degree at least `1`. -/
theorem one_le_bigRamseyDegree_of_nonempty (α : Type u) [Preorder α] (n : ℕ)
    [Nonempty (Set.powersetCard α n)] : 1 ≤ bigRamseyDegree n α :=
  (show ((0 + 1 : ℕ) : ℕ∞) ≤ bigRamseyDegree n α from
    natCast_add_one_le_bigRamseyDegree_iff.mpr (not_hasBigRamseyBound_zero_of_nonempty α n))

/-- The big Ramsey degree of `0`-element subsets of any preorder is `1`. -/
@[simp]
theorem bigRamseyDegree_zero_left (α : Type u) [Preorder α] :
    bigRamseyDegree 0 α = 1 := by
  rw [← ENat.natCast_one, bigRamseyDegree_eq_natCast_iff]
  refine ⟨hasBigRamseyBound_zero_left α, fun u hu ↦ ?_⟩
  obtain rfl : u = 0 := Nat.lt_one_iff.mp hu
  exact @not_hasBigRamseyBound_zero_of_nonempty α _ 0 ⟨⟨∅, Finset.card_empty⟩⟩

private theorem eq_univ_of_orderIso_of_finite {α : Type u} [Preorder α] [Finite α]
    {S : Set α} (e : S ≃o α) : S = Set.univ := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hsurj : Function.Surjective (Subtype.val : S → α) :=
    (Fintype.bijective_iff_injective_and_card (Subtype.val : S → α)).mpr
      ⟨Subtype.val_injective, Fintype.card_congr e.toEquiv⟩ |>.2
  exact Set.eq_univ_iff_forall.mpr fun a ↦ let ⟨⟨_, hx⟩, hxa⟩ := hsurj a; hxa ▸ hx

/-- The big Ramsey degree of `n`-element subsets of a finite preorder is `(Nat.card α).choose n`. -/
theorem bigRamseyDegree_of_finite (α : Type u) [Preorder α] [Finite α] (n : ℕ) :
    bigRamseyDegree n α = ((Nat.card α).choose n : ℕ∞) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hcard : Nat.card (Set.powersetCard α n) = (Nat.card α).choose n := by
    rw [Set.powersetCard.card]
  have hcardFin : Fintype.card (Set.powersetCard α n) = (Nat.card α).choose n := by
    rw [← Nat.card_eq_fintype_card, hcard]
  refine le_antisymm ?_ ?_
  · rw [← hcardFin]
    refine bigRamseyDegree_le_card_of_forall (ι := Set.powersetCard α n) fun r c ↦
      ⟨Set.univ, ⟨OrderIso.Set.univ⟩, c, fun e _ ↦ ⟨e, rfl⟩⟩
  · rw [← hcardFin]
    refine card_le_bigRamseyDegree_of_forall_mem_range id fun S ⟨e⟩ k ↦ ?_
    obtain rfl := eq_univ_of_orderIso_of_finite e
    exact ⟨k, Set.subset_univ _, rfl⟩

end BigRamseyDegree

section Witnesses

private def fin2PairColor (e : Set.powersetCard (Fin 2) 1) : Fin 2 :=
  if (0 : Fin 2) ∈ (e : Finset (Fin 2)) then 0 else 1

example : IsTHomogeneous (fun _ : Set.powersetCard (Fin 2) 1 ↦ (0 : Fin 2)) 1 Set.univ :=
  isTHomogeneous_one_of_forall_eq 0 fun _ _ ↦ rfl

example : IsBigRamseyHomogeneous (fun _ : Set.powersetCard (Fin 2) 1 ↦ (0 : Fin 2)) 1 Set.univ :=
  ⟨⟨OrderIso.Set.univ⟩, isTHomogeneous_one_of_forall_eq 0 fun _ _ ↦ rfl⟩

private theorem not_isTHomogeneous_fin2PairColor :
    ¬ IsTHomogeneous fin2PairColor 1 Set.univ := by
  have he0 : ((⟨{0}, Finset.card_singleton 0⟩ : Set.powersetCard (Fin 2) 1) : Set (Fin 2)) ⊆
      Set.univ := Set.subset_univ _
  rw [isTHomogeneous_one_iff ⟨⟨{0}, Finset.card_singleton 0⟩, he0⟩]
  rintro ⟨a, ha⟩
  have h0 : fin2PairColor ⟨{0}, Finset.card_singleton 0⟩ = a :=
    ha ⟨{0}, Finset.card_singleton 0⟩ (Set.subset_univ _)
  have h1 : fin2PairColor ⟨{1}, Finset.card_singleton 1⟩ = a :=
    ha ⟨{1}, Finset.card_singleton 1⟩ (Set.subset_univ _)
  have hne : fin2PairColor ⟨{0}, Finset.card_singleton 0⟩ ≠
      fin2PairColor ⟨{1}, Finset.card_singleton 1⟩ := by
    simp [fin2PairColor]
  exact hne (h0.trans h1.symm)

example : ¬ IsTHomogeneous fin2PairColor 1 Set.univ :=
  not_isTHomogeneous_fin2PairColor

example : ¬ IsBigRamseyHomogeneous fin2PairColor 1 Set.univ :=
  fun h ↦ not_isTHomogeneous_fin2PairColor h.isTHomogeneous

example : HasBigRamseyBound (Fin 2) 1 2 :=
  bigRamseyDegree_le_natCast_iff.mp (by simp [bigRamseyDegree_of_finite])

example : ¬ HasBigRamseyBound (Fin 2) 1 1 := by
  rw [← natCast_lt_bigRamseyDegree_iff, bigRamseyDegree_of_finite]
  simp

example : bigRamseyDegree 1 (Fin 2) = 2 := by
  simp [bigRamseyDegree_of_finite]

end Witnesses

end PaperLib.Order
