module

public import Mathlib.Order.Atoms
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

import Mathlib.Data.Nat.Choose.Sum

/-!
# Interval Weisner Identities, Rota's Cross-Cut Theorem, and Atom Cross-Cuts

Building on Mathlib's `IncidenceAlgebra` and `TauCeti.Combinatorics.Enumerative.IncidenceAlgebra`
(`OrderIso.mu_map`, `IncidenceAlgebra.sum_filter_sup_eq_top_mu_bot_eq_zero`), this module develops
interval and dual Weisner identities on locally finite lattices, lower and upper spanning
cross-cuts, Rota's cross-cut theorem and its order dual over arbitrary rings, computable atom and
coatom finsets, and radical vanishing criteria for the Möbius invariant `IncidenceAlgebra.mu 𝕜 ⊥ ⊤`.

## Main declarations

- `IncidenceAlgebra.sum_Icc_filter_sup_eq_mu_eq_zero`,
  `IncidenceAlgebra.sum_Icc_filter_inf_eq_mu_eq_zero`,
  `IncidenceAlgebra.sum_filter_inf_eq_bot_mu_top_eq_zero`: interval Weisner identity, dual interval
  Weisner identity, and bounded dual Weisner identity over any `Ring 𝕜`.
- `IsLowerCrossCut`, `IsUpperCrossCut`, `isUpperCrossCut_preimage_ofDual_iff`,
  `isLowerCrossCut_preimage_ofDual_iff`, `OrderIso.isLowerCrossCut_image`,
  `OrderIso.isUpperCrossCut_image`: lower and upper spanning cross-cuts and their `OrderDual` and
  `OrderIso` invariance.
- `IncidenceAlgebra.mu_bot_top_eq_sum_powerset_of_isLowerCrossCut`,
  `IncidenceAlgebra.mu_bot_top_eq_sum_powerset_of_isUpperCrossCut`: Rota's cross-cut theorem and
  its dual upper cross-cut formula on bounded locally finite lattices over any `Ring 𝕜`.
- `atomFinset`, `coatomFinset`, `mem_atomFinset`, `mem_coatomFinset`,
  `isLowerCrossCut_atomFinset`, `isUpperCrossCut_coatomFinset`: computable finite sets of atoms
  and coatoms and their spanning cross-cut property.
- `IncidenceAlgebra.mu_bot_top_eq_sum_powerset_atomFinset`,
  `IncidenceAlgebra.mu_bot_top_eq_sum_powerset_coatomFinset`,
  `IncidenceAlgebra.mu_bot_top_eq_zero_of_sup_atomFinset_lt_top`,
  `IncidenceAlgebra.mu_bot_top_eq_zero_of_bot_lt_inf_coatomFinset`: atom and coatom cross-cut
  expansions and radical Möbius vanishing criteria.
-/

@[expose] public section

open Finset OrderDual

/-! ### Part (a): Interval and Dual Weisner Identities -/

namespace IncidenceAlgebra

section IntervalWeisner

variable {𝕜 α : Type*} [Ring 𝕜] [Lattice α] [LocallyFiniteOrder α] [DecidableEq α]

/-- **Interval Weisner identity**: in a locally finite lattice over a ring `𝕜`, for any `u < a`
and any `v`, the Möbius function `mu 𝕜 u x` sums to zero over all `x ∈ Finset.Icc u v` satisfying
`x ⊔ a = v` (in particular whenever `u < a ≤ v`, and vacuously when `¬ a ≤ v`). -/
theorem sum_Icc_filter_sup_eq_mu_eq_zero {u a v : α} (hua : u < a) :
    ∑ x ∈ (Finset.Icc u v).filter (fun x ↦ x ⊔ a = v), mu 𝕜 u x = 0 := by
  classical
  have hdetect (x : α) :
      (if x ⊔ a = v then mu 𝕜 u x else 0) =
        ∑ y ∈ Finset.Icc a v, if x ≤ y then mu 𝕜 u x * mu 𝕜 y v else 0 := by
    rw [← sum_filter, ← mul_sum]
    have hset : {y ∈ Finset.Icc a v | x ≤ y} = Finset.Icc (x ⊔ a) v := by
      ext y
      simp only [mem_filter, mem_Icc, sup_le_iff]
      exact ⟨fun ⟨⟨hay, hyv⟩, hxy⟩ ↦ ⟨⟨hxy, hay⟩, hyv⟩,
        fun ⟨⟨hxy, hay⟩, hyv⟩ ↦ ⟨⟨hay, hyv⟩, hxy⟩⟩
    rw [hset, sum_Icc_mu_left]
    split_ifs <;> simp
  rw [sum_filter, sum_congr rfl fun x _ ↦ hdetect x, sum_comm]
  refine sum_eq_zero fun y hy ↦ ?_
  rw [← sum_filter]
  have hset2 : {x ∈ Finset.Icc u v | x ≤ y} = Finset.Icc u y := by
    ext x
    simp only [mem_filter, mem_Icc]
    have hyv : y ≤ v := (mem_Icc.1 hy).2
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hyv⟩, h.2⟩⟩
  rw [hset2, ← sum_mul, sum_Icc_mu_right,
    ite_eq_right fun huy : u = y ↦ hua.not_ge (huy ▸ (mem_Icc.1 hy).1), zero_mul]

/-- **Dual interval Weisner identity**: in a locally finite lattice over a ring `𝕜`, for any `u`
and `a < v`, the Möbius function `mu 𝕜 x v` sums to zero over all `x ∈ Finset.Icc u v` satisfying
`x ⊓ a = u` (in particular whenever `u ≤ a < v`, and vacuously when `¬ u ≤ a`). -/
theorem sum_Icc_filter_inf_eq_mu_eq_zero {u a v : α} (hav : a < v) :
    ∑ x ∈ (Finset.Icc u v).filter (fun x ↦ x ⊓ a = u), mu 𝕜 x v = 0 := by
  have hdual :
      ∑ x ∈ (Finset.Icc (toDual v) (toDual u)).filter (fun x ↦ x ⊔ toDual a = toDual u),
        mu 𝕜 (toDual v) x = 0 :=
    sum_Icc_filter_sup_eq_mu_eq_zero (toDual_lt_toDual.mpr hav)
  rw [Icc_toDual, filter_map, sum_map] at hdual
  simp only [Function.comp_def, Function.Embedding.coeFn_mk, ← _root_.toDual_inf,
    toDual.injective.eq_iff, mu_toDual] at hdual
  exact hdual

end IntervalWeisner

section BoundedDualWeisner

variable {𝕜 α : Type*} [Ring 𝕜] [Lattice α] [BoundedOrder α] [LocallyFiniteOrder α]
  [DecidableEq α]

/-- **Dual Weisner's theorem**: in a bounded locally finite lattice over a ring `𝕜`, for every
`a ≠ ⊤`, the Möbius function `mu 𝕜 x ⊤` sums to zero over all `x ∈ Finset.Icc ⊥ ⊤` satisfying
`x ⊓ a = ⊥`. -/
theorem sum_filter_inf_eq_bot_mu_top_eq_zero {a : α} (ha : a ≠ ⊤) :
    ∑ x ∈ (Finset.Icc (⊥ : α) ⊤).filter (fun x ↦ x ⊓ a = ⊥), mu 𝕜 x ⊤ = 0 :=
  sum_Icc_filter_inf_eq_mu_eq_zero (lt_top_iff_ne_top.mpr ha)

end BoundedDualWeisner

end IncidenceAlgebra

/-! ### Part (b): Lower and Upper Spanning Cross-Cuts and Rota's Cross-Cut Theorem -/

section CrossCutDefs

/-- A subset `X` of a type with `≤` and bottom `⊥` is a *lower spanning cross-cut* if `⊥ ∉ X`
and every element `y ≠ ⊥` lies above at least one element of `X`. -/
def IsLowerCrossCut {α : Type*} [LE α] [OrderBot α] (X : Set α) : Prop :=
  ⊥ ∉ X ∧ ∀ y : α, y ≠ ⊥ → ∃ x ∈ X, x ≤ y

/-- Definitional unfolding of `IsLowerCrossCut`. -/
theorem isLowerCrossCut_def {α : Type*} [LE α] [OrderBot α] (X : Set α) :
    IsLowerCrossCut X = (⊥ ∉ X ∧ ∀ y : α, y ≠ ⊥ → ∃ x ∈ X, x ≤ y) :=
  rfl

/-- Characterization of `IsLowerCrossCut`. -/
@[simp, grind =]
theorem isLowerCrossCut_iff {α : Type*} [LE α] [OrderBot α] {X : Set α} :
    IsLowerCrossCut X ↔ ⊥ ∉ X ∧ ∀ y : α, y ≠ ⊥ → ∃ x ∈ X, x ≤ y :=
  Iff.rfl

/-- A lower spanning cross-cut excludes `⊥`. -/
theorem IsLowerCrossCut.bot_notMem {α : Type*} [LE α] [OrderBot α] {X : Set α}
    (hX : IsLowerCrossCut X) : ⊥ ∉ X :=
  hX.1

/-- Every non-bottom element lies above an element of a lower spanning cross-cut. -/
theorem IsLowerCrossCut.exists_le {α : Type*} [LE α] [OrderBot α] {X : Set α}
    (hX : IsLowerCrossCut X) {y : α} (hy : y ≠ ⊥) : ∃ x ∈ X, x ≤ y :=
  hX.2 y hy

/-- A subset `Y` of a type with `≤` and top `⊤` is an *upper spanning cross-cut* if `⊤ ∉ Y`
and every element `y ≠ ⊤` lies below at least one element of `Y`. -/
def IsUpperCrossCut {α : Type*} [LE α] [OrderTop α] (Y : Set α) : Prop :=
  ⊤ ∉ Y ∧ ∀ y : α, y ≠ ⊤ → ∃ x ∈ Y, y ≤ x

/-- Definitional unfolding of `IsUpperCrossCut`. -/
theorem isUpperCrossCut_def {α : Type*} [LE α] [OrderTop α] (Y : Set α) :
    IsUpperCrossCut Y = (⊤ ∉ Y ∧ ∀ y : α, y ≠ ⊤ → ∃ x ∈ Y, y ≤ x) :=
  rfl

/-- Characterization of `IsUpperCrossCut`. -/
@[simp, grind =]
theorem isUpperCrossCut_iff {α : Type*} [LE α] [OrderTop α] {Y : Set α} :
    IsUpperCrossCut Y ↔ ⊤ ∉ Y ∧ ∀ y : α, y ≠ ⊤ → ∃ x ∈ Y, y ≤ x :=
  Iff.rfl

/-- An upper spanning cross-cut excludes `⊤`. -/
theorem IsUpperCrossCut.top_notMem {α : Type*} [LE α] [OrderTop α] {Y : Set α}
    (hY : IsUpperCrossCut Y) : ⊤ ∉ Y :=
  hY.1

/-- Every non-top element lies below an element of an upper spanning cross-cut. -/
theorem IsUpperCrossCut.exists_ge {α : Type*} [LE α] [OrderTop α] {Y : Set α}
    (hY : IsUpperCrossCut Y) {y : α} (hy : y ≠ ⊤) : ∃ x ∈ Y, y ≤ x :=
  hY.2 y hy

/-- Under `OrderDual`, `ofDual ⁻¹' X` is an upper spanning cross-cut of `αᵒᵈ` if and only if `X`
is a lower spanning cross-cut of `α`. -/
theorem isUpperCrossCut_preimage_ofDual_iff {α : Type*} [LE α] [OrderBot α] {X : Set α} :
    IsUpperCrossCut (ofDual ⁻¹' X) ↔ IsLowerCrossCut X := by
  simp only [isUpperCrossCut_iff, isLowerCrossCut_iff, Set.mem_preimage, ofDual_top]
  exact and_congr_right' ⟨fun h y hy ↦ h (toDual y) (by simpa using hy),
    fun h y hy ↦ h (ofDual y) (by simpa using hy)⟩

/-- Under `OrderDual`, `ofDual ⁻¹' Y` is a lower spanning cross-cut of `αᵒᵈ` if and only if `Y`
is an upper spanning cross-cut of `α`. -/
theorem isLowerCrossCut_preimage_ofDual_iff {α : Type*} [LE α] [OrderTop α] {Y : Set α} :
    IsLowerCrossCut (ofDual ⁻¹' Y) ↔ IsUpperCrossCut Y := by
  simp only [isLowerCrossCut_iff, isUpperCrossCut_iff, Set.mem_preimage, ofDual_bot]
  exact and_congr_right' ⟨fun h y hy ↦ h (toDual y) (by simpa using hy),
    fun h y hy ↦ h (ofDual y) (by simpa using hy)⟩

end CrossCutDefs

namespace OrderIso

/-- Order isomorphisms preserve lower spanning cross-cuts. -/
theorem isLowerCrossCut_image {α β : Type*} [PartialOrder α] [OrderBot α] [PartialOrder β]
    [OrderBot β] (e : α ≃o β) {X : Set α} :
    IsLowerCrossCut (e '' X) ↔ IsLowerCrossCut X := by
  simp only [isLowerCrossCut_iff, Set.mem_image]
  refine ⟨fun ⟨hbot, hspan⟩ ↦ ⟨fun hx ↦ hbot ⟨⊥, hx, e.map_bot⟩, fun y hy ↦ ?_⟩,
    fun ⟨hbot, hspan⟩ ↦ ⟨?_, fun y hy ↦ ?_⟩⟩
  · have hey : e y ≠ ⊥ := fun h ↦ hy (e.injective (h.trans e.map_bot.symm))
    obtain ⟨_, ⟨x, hx, rfl⟩, hle⟩ := hspan (e y) hey
    exact ⟨x, hx, e.le_iff_le.mp hle⟩
  · rintro ⟨x, hx, hxe⟩
    exact hbot (e.injective (hxe.trans e.map_bot.symm) ▸ hx)
  · have hsy : e.symm y ≠ ⊥ := fun h ↦ hy (e.symm.injective (h.trans e.symm.map_bot.symm))
    obtain ⟨x, hx, hle⟩ := hspan (e.symm y) hsy
    exact ⟨e x, ⟨x, hx, rfl⟩, (e.le_symm_apply).mp hle⟩

/-- Order isomorphisms preserve upper spanning cross-cuts. -/
theorem isUpperCrossCut_image {α β : Type*} [PartialOrder α] [OrderTop α] [PartialOrder β]
    [OrderTop β] (e : α ≃o β) {Y : Set α} :
    IsUpperCrossCut (e '' Y) ↔ IsUpperCrossCut Y := by
  rw [← isLowerCrossCut_preimage_ofDual_iff, ← isLowerCrossCut_preimage_ofDual_iff (Y := Y)]
  have himg : ofDual ⁻¹' (e '' Y) = e.dual '' (ofDual ⁻¹' Y) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, OrderIso.dual_apply]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨toDual a, ha, by simpa using congrArg toDual h⟩,
      fun ⟨a, ha, h⟩ ↦ ⟨ofDual a, ha, by simpa using congrArg ofDual h⟩⟩
  rw [himg]
  exact e.dual.isLowerCrossCut_image

end OrderIso

namespace IncidenceAlgebra

section RotaCrossCut

variable {𝕜 α : Type*} [Ring 𝕜] [Lattice α] [BoundedOrder α] [LocallyFiniteOrder α]
  [DecidableEq α]

/-- **Rota's cross-cut theorem**: in a bounded locally finite lattice over any ring `𝕜`, if a
finite subset `X : Finset α` is a lower spanning cross-cut, then `mu 𝕜 ⊥ ⊤` equals the alternating
subset sum `∑ (-1) ^ #s` over all subsets `s ⊆ X` with join `s.sup id = ⊤`. -/
theorem mu_bot_top_eq_sum_powerset_of_isLowerCrossCut {X : Finset α}
    (hX : IsLowerCrossCut (X : Set α)) :
    mu 𝕜 (⊥ : α) ⊤ = ∑ s ∈ X.powerset.filter (fun s ↦ s.sup id = ⊤), (-1 : 𝕜) ^ #s := by
  classical
  let f : α → 𝕜 := fun z ↦ ∑ s ∈ X.powerset.filter (fun s ↦ s.sup id = z), (-1 : 𝕜) ^ #s
  let g : α → 𝕜 := fun y ↦ if y = ⊥ then 1 else 0
  have hfg (y : α) : g y = ∑ z ∈ Finset.Iic y, f z := by
    have hpow :
        X.powerset.filter (fun s ↦ s.sup id ∈ Finset.Iic y) =
          (X.filter (fun x ↦ x ≤ y)).powerset := by
      ext s
      simp only [mem_filter, mem_powerset, mem_Iic, Finset.sup_le_iff, subset_iff, id_eq]
      exact ⟨fun ⟨hsX, hsy⟩ x hxs ↦ ⟨hsX hxs, hsy x hxs⟩,
        fun h ↦ ⟨fun x hxs ↦ (h hxs).1, fun x hxs ↦ (h hxs).2⟩⟩
    have hsum :
        ∑ z ∈ Finset.Iic y, f z =
          ∑ s ∈ (X.filter (fun x ↦ x ≤ y)).powerset, (-1 : 𝕜) ^ #s := by
      simp only [f]
      have hfib := sum_fiberwise_of_maps_to
        (s := X.powerset.filter (fun s ↦ s.sup id ∈ Finset.Iic y))
        (t := Finset.Iic y) (g := fun s ↦ s.sup id)
        (fun s hs ↦ (mem_filter.mp hs).2)
        (fun s ↦ (-1 : 𝕜) ^ #s)
      rw [← hpow, ← hfib]
      refine sum_congr rfl fun z hz ↦ sum_congr ?_ fun _ _ ↦ rfl
      ext s
      simp only [mem_filter]
      exact ⟨fun ⟨hs, hsz⟩ ↦ ⟨⟨hs, hsz ▸ hz⟩, hsz⟩, fun ⟨⟨hs, _⟩, hsz⟩ ↦ ⟨hs, hsz⟩⟩
    have hcast :
        ∑ s ∈ (X.filter (fun x ↦ x ≤ y)).powerset, (-1 : 𝕜) ^ #s =
          Int.castRingHom 𝕜 (∑ s ∈ (X.filter (fun x ↦ x ≤ y)).powerset, (-1 : ℤ) ^ #s) := by
      simp [map_sum]
    rw [hsum, hcast]
    by_cases hy : y = ⊥
    · subst hy
      have hemp : X.filter (fun x ↦ x ≤ (⊥ : α)) = ∅ := by
        rw [filter_eq_empty_iff]
        intro x hx hxle
        exact hX.bot_notMem (le_bot_iff.mp hxle ▸ mem_coe.mpr hx)
      rw [hemp, sum_powerset_neg_one_pow_card]
      simp [g]
    · obtain ⟨x, hxX, hxy⟩ := hX.exists_le hy
      have hne : (X.filter (fun x ↦ x ≤ y)).Nonempty := ⟨x, mem_filter.mpr ⟨hxX, hxy⟩⟩
      rw [sum_powerset_neg_one_pow_card_of_nonempty hne]
      simp [g, hy]
  have hinv := moebius_inversion_bot f g hfg ⊤
  have htop : ∑ y ∈ Finset.Iic (⊤ : α), mu 𝕜 y ⊤ * g y = mu 𝕜 (⊥ : α) ⊤ := by
    simp [g, mul_ite, mul_one, mul_zero]
  exact (hinv.trans htop).symm

/-- **Dual upper cross-cut theorem**: in a bounded locally finite lattice over any ring `𝕜`, if a
finite subset `Y : Finset α` is an upper spanning cross-cut, then `mu 𝕜 ⊥ ⊤` equals the
alternating subset sum `∑ (-1) ^ #s` over all subsets `s ⊆ Y` with meet `s.inf id = ⊥`. -/
theorem mu_bot_top_eq_sum_powerset_of_isUpperCrossCut {Y : Finset α}
    (hY : IsUpperCrossCut (Y : Set α)) :
    mu 𝕜 (⊥ : α) ⊤ = ∑ s ∈ Y.powerset.filter (fun s ↦ s.inf id = ⊥), (-1 : 𝕜) ^ #s := by
  let Y' : Finset αᵒᵈ := Y.map toDual.toEmbedding
  have hY' : IsLowerCrossCut (Y' : Set αᵒᵈ) := by
    have hcoe : (Y' : Set αᵒᵈ) = ofDual ⁻¹' (Y : Set α) := by
      ext x
      simp [Y']
    rw [hcoe]
    exact isLowerCrossCut_preimage_ofDual_iff.mpr hY
  have hdual := mu_bot_top_eq_sum_powerset_of_isLowerCrossCut (𝕜 := 𝕜) hY'
  have hmu : mu 𝕜 (⊥ : αᵒᵈ) (⊤ : αᵒᵈ) = mu 𝕜 (⊥ : α) ⊤ :=
    mu_toDual 𝕜 (⊤ : α) (⊥ : α)
  rw [← hmu, hdual]
  refine sum_bij (fun s _ ↦ (s.map ofDual.toEmbedding : Finset α)) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hsub, hsup⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨mem_powerset.mpr fun a ha ↦ ?_, ?_⟩
    · obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
      have hbY' : b ∈ Y' := mem_powerset.mp hsub hb
      simpa [Y'] using hbY'
    · rw [inf_map]
      have h1 : s.inf (id ∘ ⇑ofDual.toEmbedding) = ofDual (s.sup id) := by
        rw [Finset.ofDual_sup]
        rfl
      rw [h1, hsup, ofDual_top]
  · intro s₁ _ s₂ _ h
    exact map_injective ofDual.toEmbedding h
  · intro t ht
    obtain ⟨hsub, hinf⟩ := mem_filter.mp ht
    refine ⟨t.map toDual.toEmbedding, mem_filter.mpr ⟨mem_powerset.mpr fun b hb ↦ ?_, ?_⟩, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := mem_map.mp hb
      exact mem_map.mpr ⟨a, mem_powerset.mp hsub ha, rfl⟩
    · rw [sup_map]
      have h1 : t.sup (id ∘ ⇑toDual.toEmbedding) = toDual (t.inf id) := by
        rw [Finset.toDual_inf]
        rfl
      rw [h1, hinf, toDual_bot]
    · ext a
      simp
  · intro s _
    rw [card_map]

end RotaCrossCut

end IncidenceAlgebra

/-! ### Part (c): Atom and Coatom Cross-Cut Formulas and Radical Vanishing -/

section AtomFinset

/-- The computable finite set of atoms of a bounded locally finite partial order `α`, defined as
those elements `x ∈ Finset.Ioc ⊥ ⊤` whose open interval `Finset.Ioo ⊥ x` is empty. -/
def atomFinset (α : Type*) [PartialOrder α] [BoundedOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] : Finset α :=
  (Finset.Ioc (⊥ : α) ⊤).filter (fun x ↦ Finset.Ioo ⊥ x = ∅)

/-- Definitional unfolding of `atomFinset`. -/
theorem atomFinset_def (α : Type*) [PartialOrder α] [BoundedOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] :
    atomFinset α = (Finset.Ioc (⊥ : α) ⊤).filter (fun x ↦ Finset.Ioo ⊥ x = ∅) :=
  rfl

/-- Membership in `atomFinset α` is equivalent to `IsAtom`. -/
@[simp, grind =]
theorem mem_atomFinset {α : Type*} [PartialOrder α] [BoundedOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] {x : α} :
    x ∈ atomFinset α ↔ IsAtom x := by
  simp only [atomFinset_def, mem_filter, mem_Ioc, le_top, and_true, bot_lt_iff_ne_bot,
    eq_empty_iff_forall_notMem, mem_Ioo, IsAtom]
  refine and_congr_right' (forall_congr' fun b ↦ ?_)
  exact ⟨fun hb hbx ↦ by_contra fun hne ↦ hb ⟨hne, hbx⟩,
    fun hb ⟨hne, hbx⟩ ↦ hne (hb hbx)⟩

/-- The computable finite set of coatoms of a bounded locally finite partial order `α`, defined as
those elements `x ∈ Finset.Ico ⊥ ⊤` whose open interval `Finset.Ioo x ⊤` is empty. -/
def coatomFinset (α : Type*) [PartialOrder α] [BoundedOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] : Finset α :=
  (Finset.Ico (⊥ : α) ⊤).filter (fun x ↦ Finset.Ioo x ⊤ = ∅)

/-- Definitional unfolding of `coatomFinset`. -/
theorem coatomFinset_def (α : Type*) [PartialOrder α] [BoundedOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] :
    coatomFinset α = (Finset.Ico (⊥ : α) ⊤).filter (fun x ↦ Finset.Ioo x ⊤ = ∅) :=
  rfl

/-- Membership in `coatomFinset α` is equivalent to `IsCoatom`. -/
@[simp, grind =]
theorem mem_coatomFinset {α : Type*} [PartialOrder α] [BoundedOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] {x : α} :
    x ∈ coatomFinset α ↔ IsCoatom x := by
  simp only [coatomFinset_def, mem_filter, mem_Ico, bot_le, true_and, lt_top_iff_ne_top,
    eq_empty_iff_forall_notMem, mem_Ioo, IsCoatom]
  refine and_congr_right' (forall_congr' fun b ↦ ?_)
  exact ⟨fun hb hxb ↦ by_contra fun hne ↦ hb ⟨hxb, hne⟩,
    fun hb ⟨hxb, hne⟩ ↦ hne (hb hxb)⟩

/-- In any bounded locally finite partial order, the finite set of atoms `atomFinset α` forms a
lower spanning cross-cut. -/
theorem isLowerCrossCut_atomFinset {α : Type*} [PartialOrder α] [BoundedOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] :
    IsLowerCrossCut (atomFinset α : Set α) := by
  rw [isLowerCrossCut_iff]
  refine ⟨fun h ↦ (mem_atomFinset.mp h).ne_bot rfl, fun y hy ↦ ?_⟩
  have hne : (Finset.Ioc (⊥ : α) y).Nonempty := ⟨y, mem_Ioc.mpr ⟨bot_lt_iff_ne_bot.mpr hy, le_rfl⟩⟩
  obtain ⟨x, hx, hmin⟩ := (Finset.Ioc (⊥ : α) y).exists_min_image (fun z ↦ #(Finset.Icc ⊥ z)) hne
  obtain ⟨hxbot, hxy⟩ := mem_Ioc.mp hx
  refine ⟨x, ?_, hxy⟩
  rw [mem_coe, mem_atomFinset]
  refine ⟨hxbot.ne', fun w hwx ↦ ?_⟩
  by_contra hwne
  have hwmem : w ∈ Finset.Ioc (⊥ : α) y :=
    mem_Ioc.mpr ⟨bot_lt_iff_ne_bot.mpr hwne, hwx.le.trans hxy⟩
  have hssub : Finset.Icc (⊥ : α) w ⊂ Finset.Icc ⊥ x :=
    Icc_ssubset_Icc_right bot_le le_rfl hwx
  exact (card_lt_card hssub).not_ge (hmin w hwmem)

/-- In any bounded locally finite partial order, the finite set of coatoms `coatomFinset α` forms
an upper spanning cross-cut. -/
theorem isUpperCrossCut_coatomFinset {α : Type*} [PartialOrder α] [BoundedOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] :
    IsUpperCrossCut (coatomFinset α : Set α) := by
  rw [← isLowerCrossCut_preimage_ofDual_iff]
  have hset : ofDual ⁻¹' (coatomFinset α : Set α) = (atomFinset αᵒᵈ : Set αᵒᵈ) := by
    ext x
    simp only [Set.mem_preimage, mem_coe, mem_coatomFinset, mem_atomFinset]
    exact (isAtom_dual_iff_isCoatom (a := ofDual x)).symm
  rw [hset]
  exact isLowerCrossCut_atomFinset

end AtomFinset

namespace OrderIso

/-- Order isomorphisms map `atomFinset α` onto `atomFinset β`. -/
@[simp]
theorem map_atomFinset {α β : Type*} [PartialOrder α] [BoundedOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [PartialOrder β] [BoundedOrder β] [LocallyFiniteOrder β] [DecidableEq β]
    (e : α ≃o β) :
    (atomFinset α).map e.toEmbedding = atomFinset β := by
  ext y
  simp only [mem_map, RelIso.coe_toEmbedding, mem_atomFinset]
  refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun h ↦ hx.ne_bot (e.injective (h.trans e.map_bot.symm)), fun b hb ↦ ?_⟩
    have hlt : e.symm b < x := e.symm_apply_lt.mpr hb
    have hbot := congrArg e (hx.2 (e.symm b) hlt)
    simpa using hbot
  · refine ⟨fun h ↦ hy.ne_bot (e.symm.injective (h.trans e.symm.map_bot.symm)), fun a ha ↦ ?_⟩
    have hlt : e a < y := e.lt_symm_apply.mp ha
    exact e.injective ((hy.2 (e a) hlt).trans e.map_bot.symm)

/-- Order isomorphisms map `coatomFinset α` onto `coatomFinset β`. -/
@[simp]
theorem map_coatomFinset {α β : Type*} [PartialOrder α] [BoundedOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [PartialOrder β] [BoundedOrder β] [LocallyFiniteOrder β] [DecidableEq β]
    (e : α ≃o β) :
    (coatomFinset α).map e.toEmbedding = coatomFinset β := by
  ext y
  have hy := Finset.ext_iff.mp e.dual.map_atomFinset (toDual y)
  simp only [mem_map, mem_atomFinset, mem_coatomFinset] at hy ⊢
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    have hmem : ∃ z : αᵒᵈ, IsAtom z ∧ e.dual.toEmbedding z = toDual (e x) :=
      ⟨toDual x, isAtom_dual_iff_isCoatom.mpr hx, rfl⟩
    exact isAtom_dual_iff_isCoatom.mp (hy.mp hmem)
  · intro hyc
    obtain ⟨z, hz, hze⟩ := hy.mpr (isAtom_dual_iff_isCoatom.mpr hyc)
    exact ⟨ofDual z, isAtom_dual_iff_isCoatom.mp hz, congrArg ofDual hze⟩

end OrderIso

namespace IncidenceAlgebra

section AtomCrossCut

variable {𝕜 α : Type*} [Ring 𝕜] [Lattice α] [BoundedOrder α] [LocallyFiniteOrder α]
  [DecidableEq α]

/-- **Atom cross-cut formula**: in any bounded locally finite lattice over a ring `𝕜`, `mu 𝕜 ⊥ ⊤`
equals the alternating subset sum `∑ (-1) ^ #s` over all sets of atoms `s ⊆ atomFinset α` whose
join is `⊤`. -/
theorem mu_bot_top_eq_sum_powerset_atomFinset :
    mu 𝕜 (⊥ : α) ⊤ =
      ∑ s ∈ (atomFinset α).powerset.filter (fun s ↦ s.sup id = ⊤), (-1 : 𝕜) ^ #s :=
  mu_bot_top_eq_sum_powerset_of_isLowerCrossCut isLowerCrossCut_atomFinset

/-- **Coatom cross-cut formula**: in any bounded locally finite lattice over a ring `𝕜`,
`mu 𝕜 ⊥ ⊤` equals the alternating subset sum `∑ (-1) ^ #s` over all sets of coatoms
`s ⊆ coatomFinset α` whose meet is `⊥`. -/
theorem mu_bot_top_eq_sum_powerset_coatomFinset :
    mu 𝕜 (⊥ : α) ⊤ =
      ∑ s ∈ (coatomFinset α).powerset.filter (fun s ↦ s.inf id = ⊥), (-1 : 𝕜) ^ #s :=
  mu_bot_top_eq_sum_powerset_of_isUpperCrossCut isUpperCrossCut_coatomFinset

/-- **Radical Möbius vanishing (atom form)**: in any bounded locally finite lattice over a ring
`𝕜`, if the join of all atoms is strictly below `⊤`, then `mu 𝕜 ⊥ ⊤ = 0`. -/
theorem mu_bot_top_eq_zero_of_sup_atomFinset_lt_top (h : (atomFinset α).sup id < ⊤) :
    mu 𝕜 (⊥ : α) ⊤ = 0 := by
  rw [mu_bot_top_eq_sum_powerset_atomFinset]
  refine sum_eq_zero fun s hs ↦ ?_
  obtain ⟨hsub, hsup⟩ := mem_filter.mp hs
  have hle : (⊤ : α) ≤ (atomFinset α).sup id :=
    hsup ▸ sup_mono (mem_powerset.mp hsub)
  exact (h.not_ge hle).elim

/-- **Radical Möbius vanishing (coatom form)**: in any bounded locally finite lattice over a ring
`𝕜`, if the meet of all coatoms is strictly above `⊥`, then `mu 𝕜 ⊥ ⊤ = 0`. -/
theorem mu_bot_top_eq_zero_of_bot_lt_inf_coatomFinset (h : ⊥ < (coatomFinset α).inf id) :
    mu 𝕜 (⊥ : α) ⊤ = 0 := by
  rw [mu_bot_top_eq_sum_powerset_coatomFinset]
  refine sum_eq_zero fun s hs ↦ ?_
  obtain ⟨hsub, hinf⟩ := mem_filter.mp hs
  have hle : (coatomFinset α).inf id ≤ (⊥ : α) :=
    hinf ▸ inf_mono (mem_powerset.mp hsub)
  exact (h.not_ge hle).elim

end AtomCrossCut

end IncidenceAlgebra

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Non-vacuity and non-tautology witnesses on the nontrivial 3-element chain `Fin 3`:
`({1} : Set (Fin 3))` is both a lower and an upper spanning cross-cut, whereas
`({2} : Set (Fin 3))` is neither a lower nor an upper spanning cross-cut. -/
theorem exists_crossCut_witness_fin3 :
    Nontrivial (Fin 3) ∧
      IsLowerCrossCut ({1} : Set (Fin 3)) ∧
      ¬ IsLowerCrossCut ({2} : Set (Fin 3)) ∧
      IsUpperCrossCut ({1} : Set (Fin 3)) ∧
      ¬ IsUpperCrossCut ({2} : Set (Fin 3)) := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [isLowerCrossCut_iff]
    decide
  · rw [isLowerCrossCut_iff]
    decide
  · rw [isUpperCrossCut_iff]
    decide
  · rw [isUpperCrossCut_iff]
    decide

/-- Radical vanishing vs. non-vanishing dichotomy on `[Nontrivial]` finite bounded lattices over
`ℤ`: on `Fin 3`, `(atomFinset (Fin 3)).sup id = 1 < 2` forces `IncidenceAlgebra.mu ℤ 0 2 = 0`,
whereas on the Boolean square `Fin 2 × Fin 2`, `(atomFinset (Fin 2 × Fin 2)).sup id = (1, 1)` and
`IncidenceAlgebra.mu ℤ (0, 0) (1, 1) = 1 ≠ 0`. -/
theorem exists_mu_bot_top_radical_dichotomy :
    Nontrivial (Fin 3) ∧
      Nontrivial (Fin 2 × Fin 2) ∧
      (atomFinset (Fin 3)).sup id = 1 ∧
      IncidenceAlgebra.mu ℤ (0 : Fin 3) 2 = 0 ∧
      (atomFinset (Fin 2 × Fin 2)).sup id = (1, 1) ∧
      IncidenceAlgebra.mu ℤ ((0, 0) : Fin 2 × Fin 2) (1, 1) = 1 ∧
      IncidenceAlgebra.mu ℤ ((0, 0) : Fin 2 × Fin 2) (1, 1) ≠ 0 := by
  refine ⟨inferInstance, inferInstance, by decide, ?_, by decide, ?_, ?_⟩
  · have hlt : (atomFinset (Fin 3)).sup id < (⊤ : Fin 3) := by decide
    exact IncidenceAlgebra.mu_bot_top_eq_zero_of_sup_atomFinset_lt_top hlt
  · rw [show ((0, 0) : Fin 2 × Fin 2) = ⊥ from rfl,
      show ((1, 1) : Fin 2 × Fin 2) = ⊤ from rfl,
      IncidenceAlgebra.mu_bot_top_eq_sum_powerset_atomFinset]
    decide
  · rw [show ((0, 0) : Fin 2 × Fin 2) = ⊥ from rfl,
      show ((1, 1) : Fin 2 × Fin 2) = ⊤ from rfl,
      IncidenceAlgebra.mu_bot_top_eq_sum_powerset_atomFinset]
    decide

end Witnesses
