/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Saturation.UltrafilterMonad
public import PaperLib.Order.Filter.PuritzSky

import Mathlib.Data.PNat.Interval
import PaperLib.ModelTheory.Saturation.Basic

/-!
# Tensor Pairs, Puritz's Theorem, Puritz Skies, and Ultrafilter Relation Extensions

This module develops the theory of nonstandard tensor pairs (`Ultrafilter.IsTensorPair`) and
Puritz's strict sky relation (`Ultrafilter.SkyLt`) over `FirstOrder.Language.fullOn α`, together
with nonstandard monad characterizations of ultrafilter extensions of binary relations. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Tensor pairs and Puritz's theorem**: tensor pairs
  `(x, y) ∈ genMonad₂ e ((genOf e x).fubiniProd (genOf e y))`, standard-coordinate tensor pairs,
  pushforward invariance under unary star maps, and Puritz's characterization
  `Ultrafilter.isTensorPair_iff_forall_mem_range_or_lt` over linear orders with locally finite
  lower intervals (`LocallyFiniteOrderBot`).
- **Puritz skies**: strict sky inequality `Ultrafilter.SkyLt`, equivalence with filter-level
  `Filter.PuritzSkyLt`, tensor-to-sky implication, order monotonicity, multiplicative
  irreducibility (`Ultrafilter.skyLt_mul_iff`), and an explicit counterexample
  `2^α * 3^β ≪ 2^β * 3^γ` in `MonsterExt ℕ+` separating `SkyLt` from `IsTensorPair`.
- **Ultrafilter relation extensions**: nonstandard existential, left-universal, right-universal,
  and strict self-relation characterizations via monads in `κ`-saturated extensions (`1 < κ`).

## Main definitions

* `Ultrafilter.IsTensorPair`: predicate asserting that `(x, y)` generates the Fubini tensor product
  `(genOf e x).fubiniProd (genOf e y)`.
* `Ultrafilter.SkyLt`: Puritz's strict sky relation `x ≪ y`, meaning `*f x < y` for every standard
  map `f : α → α`.

## Main results

* `Ultrafilter.isTensorPair_const_left`, `Ultrafilter.isTensorPair_const_right`,
  `Ultrafilter.IsTensorPair.genOf₂`, `Ultrafilter.IsTensorPair.starFun₁`,
  `Ultrafilter.isTensorPair_iff_forall_mem_range_or_lt`: tensor-pair calculus and Puritz's theorem.
* `Ultrafilter.skyLt_iff_puritzSkyLt`, `Ultrafilter.IsTensorPair.skyLt`, `Ultrafilter.SkyLt.mono`,
  `Ultrafilter.skyLt_mul_iff`, `Ultrafilter.skyLt_mul_pnat_iff`,
  `Ultrafilter.exists_skyLt_not_isTensorPair`: Puritz sky relation, multiplicative irreducibility,
  monotonicity, and separation from tensor pairs in `MonsterExt ℕ+`.
* `Ultrafilter.forall_mem_rel_iff_forall_left_exists_genMonad`,
  `Ultrafilter.forall_mem_rel_iff_forall_right_exists_genMonad`,
  `Ultrafilter.forall_mem_rel_iff_exists_genMonad_starRel`,
  `Ultrafilter.forall_mem_strict_rel_iff_exists_genMonad_ne`: nonstandard characterizations of
  ultrafilter relation extensions.

## References

* C. W. Puritz, *Ultrafilters and Standard Functions in Non-Standard Arithmetic*,
  Proceedings of the London Mathematical Society **s3-22** (1971), 705–733,
  doi:10.1112/plms/s3-22.4.705.
* C. W. Puritz, *Skies, Constellations and Monads*, in *Contributions to Non-Standard Analysis*,
  North-Holland (1972), 215–243, doi:10.1016/s0049-237x(08)71561-1.
* M. Di Nasso, I. Goldbring, and M. Lupini, *Nonstandard Methods in Ramsey Theory and
  Combinatorial Number Theory*, Lecture Notes in Mathematics **2239**, Springer (2019),
  doi:10.1007/978-3-030-17956-4.
* M. Di Nasso, *Hypernatural Numbers as Ultrafilters*, in *Nonstandard Analysis for the Working
  Mathematician*, Springer (2015), doi:10.1007/978-94-017-7327-0_11.
* N. Hindman and D. Strauss, *Algebra in the Stone-Čech Compactification*, 2nd ed.,
  De Gruyter (2011), doi:10.1515/9783110258356.
* R. Goldblatt, *Lectures on the Hyperreals*, Graduate Texts in Mathematics **188**,
  Springer (1998), doi:10.1007/978-1-4612-0615-6.

## Tags

model theory, nonstandard analysis, ultrafilters, tensor pairs, Puritz skies, saturation
-/

public section

namespace Ultrafilter

open Cardinal FirstOrder FirstOrder.Language FirstOrder.Language.fullOn

universe u w

section TensorAndSkyDefinitions

variable {α : Type u} {M : Type w} [(fullOn α).Structure M] (e : α ↪ₑ[fullOn α] M)

/-- A pair `(x, y) : M × M` is a *tensor pair* along `e` if it generates the Fubini tensor product
`(genOf e x).fubiniProd (genOf e y)`. -/
@[expose] def IsTensorPair (x y : M) : Prop :=
  (x, y) ∈ genMonad₂ e ((genOf e x).fubiniProd (genOf e y))

/-- Definitional unfolding of `Ultrafilter.IsTensorPair`. -/
lemma isTensorPair_def (x y : M) :
    IsTensorPair e x y = ((x, y) ∈ genMonad₂ e ((genOf e x).fubiniProd (genOf e y))) := rfl

/-- Unfolding characterization of `Ultrafilter.IsTensorPair`. -/
@[simp, grind =]
theorem isTensorPair_iff {x y : M} :
    IsTensorPair e x y ↔ (x, y) ∈ genMonad₂ e ((genOf e x).fubiniProd (genOf e y)) := Iff.rfl

/-- **Tensor Pair Generator Identification**: `(x, y)` is a tensor pair if and only if
`genOf₂ e x y = (genOf e x).fubiniProd (genOf e y)`. -/
theorem isTensorPair_iff_genOf₂ {x y : M} :
    IsTensorPair e x y ↔ genOf₂ e x y = (genOf e x).fubiniProd (genOf e y) :=
  mem_genMonad₂_iff e

/-- Extraction of `genOf₂ e x y = (genOf e x).fubiniProd (genOf e y)` from `IsTensorPair e x y`.
-/
theorem IsTensorPair.genOf₂ {x y : M} (h : IsTensorPair e x y) :
    genOf₂ e x y = (genOf e x).fubiniProd (genOf e y) :=
  (isTensorPair_iff_genOf₂ e).mp h

/-- **Standard Left Tensor Pair**: `(e a, y)` is always a tensor pair. -/
theorem isTensorPair_const_left (a : α) (y : M) : IsTensorPair e (e a) y := by
  rw [isTensorPair_iff_genOf₂, genOf_const, pure_fubiniProd]
  ext S
  rw [mem_genOf₂_iff, Ultrafilter.mem_map, mem_genOf_iff]
  exact starRel₂_const_left e S a y

/-- **Standard Right Tensor Pair**: `(x, e b)` is always a tensor pair. -/
theorem isTensorPair_const_right (x : M) (b : α) : IsTensorPair e x (e b) := by
  rw [isTensorPair_iff_genOf₂, genOf_const, fubiniProd_pure]
  ext S
  rw [mem_genOf₂_iff, Ultrafilter.mem_map, mem_genOf_iff]
  exact starRel₂_const_right e S x b

/-- **Pushforward Closure of Tensor Pairs**: if `(x, y)` is a tensor pair, then
`(*f x, *g y)` is also a tensor pair. -/
theorem IsTensorPair.starFun₁ {x y : M} (h : IsTensorPair e x y) (f g : α → α) :
    IsTensorPair e (starFun₁ e f x) (starFun₁ e g y) := by
  rw [isTensorPair_iff_genOf₂, genOf₂_starFun₁, genOf_starFun₁, genOf_starFun₁, h.genOf₂]
  ext S
  rw [Ultrafilter.mem_map, mem_fubiniProd_iff, mem_fubiniProd_iff]
  rfl

/-- `Ultrafilter.IsTensorPair` is invariant under pair generator equivalence `GenEquiv₂`. -/
theorem GenEquiv₂.isTensorPair_iff {x₁ y₁ x₂ y₂ : M} (h : GenEquiv₂ e (x₁, y₁) (x₂, y₂)) :
    IsTensorPair e x₁ y₁ ↔ IsTensorPair e x₂ y₂ := by
  rw [isTensorPair_iff_genOf₂, isTensorPair_iff_genOf₂, h, h.genEquiv_fst e, h.genEquiv_snd e]

/-- Puritz's strict sky relation `x ≪ y`: `*f x < y` (in `starRel e (· < ·)`) for every standard
unary function `f : α → α`. -/
@[expose] def SkyLt [LT α] (x y : M) : Prop :=
  ∀ f : α → α, starRel e (· < ·) (starFun₁ e f x) y

/-- Definitional unfolding of `Ultrafilter.SkyLt`. -/
lemma skyLt_def [LT α] (x y : M) :
    SkyLt e x y = (∀ f : α → α, starRel e (· < ·) (starFun₁ e f x) y) := rfl

/-- Unfolding characterization of `Ultrafilter.SkyLt`. -/
@[simp, grind =]
theorem skyLt_iff [LT α] {x y : M} :
    SkyLt e x y ↔ ∀ f : α → α, starRel e (· < ·) (starFun₁ e f x) y := Iff.rfl

/-- Bridge between nonstandard `Ultrafilter.SkyLt` and filter-level `Filter.PuritzSkyLt`. -/
theorem skyLt_iff_puritzSkyLt [LT α] {x y : M} :
    SkyLt e x y ↔ (genOf₂ e x y : Filter (α × α)).PuritzSkyLt Prod.fst Prod.snd := by
  refine forall_congr' fun f ↦ ?_
  rw [Filter.Eventually, Ultrafilter.mem_coe, mem_genOf₂_iff, starRel_iff, starRel₂_preimage_left]
  rfl

/-- Specialization of `Ultrafilter.skyLt_iff_puritzSkyLt` to unary images `*g z ≪ *h z`. -/
theorem skyLt_starFun₁_iff_puritzSkyLt [LT α] (g h : α → α) (z : M) :
    SkyLt e (starFun₁ e g z) (starFun₁ e h z) ↔ (genOf e z : Filter α).PuritzSkyLt g h := by
  refine forall_congr' fun f ↦ ?_
  rw [← starFun₁_comp, starRel_iff, Filter.Eventually, Ultrafilter.mem_coe, mem_genOf_iff]
  exact starRel₂_diag_fun₁ e (f ∘ g) h {p : α × α | p.1 < p.2} z

/-- `Ultrafilter.SkyLt` is invariant under pair generator equivalence `GenEquiv₂`. -/
theorem GenEquiv₂.skyLt_iff [LT α] {x₁ y₁ x₂ y₂ : M} (h : GenEquiv₂ e (x₁, y₁) (x₂, y₂)) :
    SkyLt e x₁ y₁ ↔ SkyLt e x₂ y₂ := by
  rw [skyLt_iff_puritzSkyLt, skyLt_iff_puritzSkyLt, h]

/-- `SkyLt e x y` implies `starRel e (· < ·) x y`. -/
theorem SkyLt.lt [LT α] {x y : M} (h : SkyLt e x y) : starRel e (· < ·) x y := by
  have h0 := h id
  rwa [starFun₁_id] at h0

/-- Irreflexivity of `Ultrafilter.SkyLt` over any preorder. -/
theorem SkyLt.irrefl [Preorder α] (x : M) : ¬ SkyLt e x x :=
  fun h ↦ starRel_lt_irrefl e x h.lt

/-- If `SkyLt e x y`, then `y` cannot belong to the standard embedded image `Set.range e`. -/
theorem SkyLt.notMem_range_right [Preorder α] {x y : M} (h : SkyLt e x y) :
    y ∉ Set.range e := by
  rintro ⟨a, rfl⟩
  have hconst : starFun₁ e (fun _ ↦ a) x = e a := by
    have hmem : starFun₁ e (fun _ ↦ a) x ∈ starSet e ({a} : Set α) := by
      rw [starSet_preimage, Set.preimage_const_of_mem (Set.mem_singleton a), starSet_univ]
      trivial
    rwa [starSet_singleton, Set.mem_singleton_iff] at hmem
  have hlt := h (fun _ ↦ a)
  rw [hconst, starRel_const] at hlt
  exact lt_irrefl a hlt

end TensorAndSkyDefinitions

section PuritzAndSkyProperties

variable {α : Type u} {M : Type w} [(fullOn α).Structure M] (e : α ↪ₑ[fullOn α] M)

/-- **Puritz's Theorem**: in any linear order with locally finite lower intervals
(`LocallyFiniteOrderBot`), `(x, y)` is a tensor pair if and only if for every `f : α → α`,
either `*f y ∈ Set.range e` or `x < *f y` (in `starRel e (· < ·)`). -/
theorem isTensorPair_iff_forall_mem_range_or_lt [LinearOrder α] [LocallyFiniteOrderBot α]
    (x y : M) :
    IsTensorPair e x y ↔
      ∀ f : α → α, starFun₁ e f y ∈ Set.range e ∨ starRel e (· < ·) x (starFun₁ e f y) := by
  classical
  refine ⟨fun h f ↦ ?_, fun h ↦ ?_⟩
  · -- Step 1: forward direction from `genOf₂ e x y = (genOf e x).fubiniProd (genOf e y)`
    by_cases hf : starFun₁ e f y ∈ Set.range e
    · exact Or.inl hf
    · refine Or.inr ?_
      rw [starRel_comp_right, starRel_iff, ← mem_genOf₂_iff, h.genOf₂, mem_fubiniProd_iff]
      have hfib : ∀ a : α, {b : α | a < f b} ∈ genOf e y := by
        intro a
        by_contra hnot
        have hle : {b : α | f b ≤ a} ∈ genOf e y := by
          have hcompl : {b : α | a < f b}ᶜ = {b : α | f b ≤ a} := by ext b; simp
          exact hcompl ▸ Ultrafilter.compl_mem_iff_notMem.mpr hnot
        have hy_pre : starFun₁ e f y ∈ starSet e (Set.Iic a) := by
          rw [starSet_preimage]
          exact (mem_genOf_iff e).mp hle
        rw [starSet_eq_image_of_finite e (Set.finite_Iic a)] at hy_pre
        exact hf (Set.image_subset_range e (Set.Iic a) hy_pre)
      have huniv : {i : α | {j : α | (i, j) ∈ {z : α × α | z.1 < f z.2}} ∈ genOf e y} =
          Set.univ := Set.eq_univ_of_forall hfib
      rw [huniv]
      exact Filter.univ_mem
  · -- Step 2: converse by contrapositive using minimal bad witnesses along `WellFoundedLT α`
    by_contra hnot
    rw [isTensorPair_iff_genOf₂] at hnot
    have hex : ∃ S ∈ (genOf e x).fubiniProd (genOf e y), S ∉ genOf₂ e x y := by
      by_contra hall
      push Not at hall
      exact hnot (Ultrafilter.eq_of_le
        (f := genOf₂ e x y) (g := (genOf e x).fubiniProd (genOf e y)) hall)
    obtain ⟨S, hS_fub, hS_not⟩ := hex
    let A : Set α := {a : α | {b : α | (a, b) ∈ S} ∈ genOf e y}
    have hxA : x ∈ starSet e A := (mem_genOf_iff e).mp (mem_fubiniProd_iff.mp hS_fub)
    have hxyS : (x, y) ∉ starRel₂ e S := (mem_genOf₂_iff e).not.mp hS_not
    let g : α → α := fun b ↦
      if hne : {a : α | a ∈ A ∧ (a, b) ∉ S}.Nonempty then WellFoundedLT.min _ hne else b
    have hg_spec : ∀ a b : α, (a ∈ A ∧ (a, b) ∉ S) →
        g b ∈ A ∧ (g b, b) ∉ S ∧ g b ≤ a := by
      intro a b hab
      have hne : {a' : α | a' ∈ A ∧ (a', b) ∉ S}.Nonempty := ⟨a, hab⟩
      have hmin := WellFounded.min_mem wellFounded_lt {a' : α | a' ∈ A ∧ (a', b) ∉ S} hne
      have hle := WellFoundedLT.min_le (s := {a' : α | a' ∈ A ∧ (a', b) ∉ S}) hab
      have hg_eq : g b = WellFoundedLT.min {a' | a' ∈ A ∧ (a', b) ∉ S} hne := dite_eq_left hne
      rw [hg_eq]
      exact ⟨hmin.1, hmin.2, hle⟩
    have hR1 : starRel e (fun a b ↦ a ∈ A ∧ (a, b) ∉ S) x y := by
      have heq : {p : α × α | p.1 ∈ A ∧ p ∉ S} = (A ×ˢ Set.univ) ∩ Sᶜ := by ext p; simp
      rw [starRel_iff, heq, starRel₂_inter, starRel₂_prod, starSet_univ, starRel₂_compl]
      exact ⟨⟨hxA, trivial⟩, hxyS⟩
    have hR2 := starRel_imp_of_forall e hg_spec hR1
    have hgyA : starFun₁ e g y ∈ starSet e A := by
      have h1 := starRel_imp_of_forall e (fun _ _ hw ↦ hw.1) hR2
      have hprod : {p : α × α | g p.2 ∈ A} = Prod.map id g ⁻¹' (Set.univ ×ˢ A) := by
        ext p; simp
      rw [starRel_iff, hprod, ← starRel₂_preimage_right, starRel₂_prod, starSet_univ] at h1
      exact h1.2
    have hgyS : (starFun₁ e g y, y) ∉ starRel₂ e S := by
      have h2 := starRel_imp_of_forall e (fun _ _ hw ↦ hw.2.1) hR2
      have hprod : {p : α × α | (g p.2, p.2) ∉ S} = Set.univ ×ˢ ({b : α | (g b, b) ∈ S})ᶜ := by
        ext p; simp
      rw [starRel_iff, hprod, starRel₂_prod, starSet_univ, starSet_compl] at h2
      have hdiag := starRel₂_diag_fun₁ e g id S y
      rw [starFun₁_id] at hdiag
      exact hdiag.not.mpr h2.2
    have hgy_le : starRel e (· ≤ ·) (starFun₁ e g y) x := by
      have h3 : starRel e (fun a b ↦ g b ≤ a) x y :=
        starRel_imp_of_forall e (fun _ _ hw ↦ hw.2.2) hR2
      have h3' := (starRel_comp_right e (fun a b ↦ b ≤ a) g x y).mpr h3
      exact (starRel_swap e (· ≤ ·) x (starFun₁ e g y)).mpr h3'
    rcases h g with ⟨a₀, ha₀⟩ | hlt
    · have ha₀A : a₀ ∈ A := (starSet_const e A a₀).mp (ha₀ ▸ hgyA)
      have hy_fib : y ∈ starSet e {b : α | (a₀, b) ∈ S} := (mem_genOf_iff e).mp ha₀A
      have hea₀ : (e a₀, y) ∈ starRel₂ e S := (starRel₂_const_left e S a₀ y).mpr hy_fib
      exact hgyS (ha₀ ▸ hea₀)
    · exact (starRel_not_lt_iff_ge e x (starFun₁ e g y)).mpr hgy_le hlt

/-- **Tensor Pairs Imply Strict Sky Separation**: in any linear order with locally finite
lower intervals (`LocallyFiniteOrderBot`), if `(x, y)` is a tensor pair and `y ∉ Set.range e`,
then `SkyLt e x y`. -/
theorem IsTensorPair.skyLt [LinearOrder α] [LocallyFiniteOrderBot α] {x y : M}
    (ht : IsTensorPair e x y) (hy : y ∉ Set.range e) : SkyLt e x y := by
  classical
  intro f
  by_contra hnot
  have hle : starRel e (· ≤ ·) y (fullOn.starFun₁ e f x) :=
    (starRel_not_lt_iff_ge e (fullOn.starFun₁ e f x) y).mp hnot
  let g : α → α := fun b ↦
    if hne : {a : α | b ≤ f a}.Nonempty then WellFoundedLT.min _ hne else b
  have hg_spec : ∀ b a : α, b ≤ f a → g b ≤ a ∧ b ≤ f (g b) := by
    intro b a hba
    have hne : {a' : α | b ≤ f a'}.Nonempty := ⟨a, hba⟩
    have hmin := WellFounded.min_mem wellFounded_lt {a' : α | b ≤ f a'} hne
    have hle' := WellFoundedLT.min_le (s := {a' : α | b ≤ f a'}) hba
    have hg_eq : g b = WellFoundedLT.min {a' | b ≤ f a'} hne := dite_eq_left hne
    rw [hg_eq]
    exact ⟨hle', hmin⟩
  rw [starRel_comp_right] at hle
  have hR := starRel_imp_of_forall e hg_spec hle
  have hgy_le : starRel e (· ≤ ·) (fullOn.starFun₁ e g y) x := by
    have h1 := starRel_imp_of_forall e (fun _ _ hw ↦ hw.1) hR
    rw [← starRel_comp_left] at h1
    exact h1
  have hy_fg : starRel e (· ≤ ·) y (fullOn.starFun₁ e (f ∘ g) y) := by
    have h2 := starRel_imp_of_forall e (fun _ _ hw ↦ hw.2) hR
    have hprod : {p : α × α | p.1 ≤ f (g p.1)} = {b : α | b ≤ (f ∘ g) b} ×ˢ Set.univ := by
      ext p; simp
    rw [starRel_iff, hprod, starRel₂_prod, starSet_univ] at h2
    have hdiag := (starRel₂_diag_fun₁ e id (f ∘ g) {p : α × α | p.1 ≤ p.2} y).mpr h2.1
    rwa [starFun₁_id] at hdiag
  rcases (isTensorPair_iff_forall_mem_range_or_lt e x y).mp ht g with ⟨m₀, hm₀⟩ | hlt
  · rw [starFun₁_comp, ← hm₀, starFun₁_const] at hy_fg
    have hy_Iic : y ∈ starSet e (Set.Iic (f m₀)) :=
      (starRel₂_const_right e {p : α × α | p.1 ≤ p.2} y (f m₀)).mp hy_fg
    rw [starSet_eq_image_of_finite e (Set.finite_Iic (f m₀))] at hy_Iic
    exact hy (Set.image_subset_range e (Set.Iic (f m₀)) hy_Iic)
  · exact (starRel_not_lt_iff_ge e x (fullOn.starFun₁ e g y)).mpr hgy_le hlt

/-- **Order Monotonicity of Puritz Skies**: if `x₁ ≤ x₂ ≪ y₂ ≤ y₁` in a linear order with
locally finite lower intervals, then `x₁ ≪ y₁`. -/
theorem SkyLt.mono [LinearOrder α] [LocallyFiniteOrderBot α] {x₁ x₂ y₂ y₁ : M}
    (hx : starRel e (· ≤ ·) x₁ x₂) (hxy : SkyLt e x₂ y₂)
    (hy : starRel e (· ≤ ·) y₂ y₁) : SkyLt e x₁ y₁ := by
  classical
  intro f
  let h : α → α := fun n ↦ (Finset.Iic n).sup' ⟨n, Finset.mem_Iic.mpr le_rfl⟩ f
  have hle : ∀ m n : α, m ≤ n → f m ≤ h n := fun m n hmn ↦
    Finset.le_sup' f (Finset.mem_Iic.mpr hmn)
  have hf_le : starRel e (· ≤ ·) (starFun₁ e f x₁) (starFun₁ e h x₂) := by
    rw [starRel_comp]
    exact starRel_imp_of_forall e hle hx
  exact starRel_lt_of_le_of_lt e hf_le (starRel_lt_of_lt_of_le e (hxy h) hy)

/-- **Multiplicative Irreducibility of Puritz Skies**: whenever `α` is a linearly ordered
magma satisfying `a ≤ a * b`, `b ≤ a * b`, and monotonicity `a ≤ c → b ≤ d → a * b ≤ c * d`,
`x ≪ *(y * z) ↔ x ≪ y ∨ x ≪ z`. -/
theorem skyLt_mul_iff [LinearOrder α] [Mul α]
    (hmul_left : ∀ a b : α, a ≤ a * b) (hmul_right : ∀ a b : α, b ≤ a * b)
    (hmul_mono : ∀ a b c d : α, a ≤ c → b ≤ d → a * b ≤ c * d)
    (x y z : M) :
    SkyLt e x (starFun₂ e (· * ·) y z) ↔ SkyLt e x y ∨ SkyLt e x z := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hnot
    rw [not_or] at hnot
    obtain ⟨hny, hnz⟩ := hnot
    simp only [skyLt_iff, not_forall, starRel_not_lt_iff_ge] at hny hnz
    obtain ⟨f, hyf⟩ := hny
    obtain ⟨g, hzg⟩ := hnz
    have hmul_le : starRel e (· ≤ ·) (starFun₂ e (· * ·) y z)
        (starFun₁ e (fun a ↦ f a * g a) x) := by
      rw [← starFun₂_diag_fun₁]
      exact starRel_le_starFun₂_of_le e hmul_mono hyf hzg
    exact (starRel_not_lt_iff_ge e (starFun₁ e (fun a ↦ f a * g a) x)
      (starFun₂ e (· * ·) y z)).mpr hmul_le (h (fun a ↦ f a * g a))
  · rintro (hy | hz) f
    · exact starRel_lt_of_lt_of_le e (hy f) (starRel_left_starFun₂ e hmul_left y z)
    · exact starRel_lt_of_lt_of_le e (hz f) (starRel_right_starFun₂ e hmul_right y z)

/-- Specialization of `Ultrafilter.skyLt_mul_iff` to `ℕ+`. -/
theorem skyLt_mul_pnat_iff {M : Type w} [(fullOn ℕ+).Structure M] (e : ℕ+ ↪ₑ[fullOn ℕ+] M)
    (x y z : M) :
    SkyLt e x (starFun₂ e (· * ·) y z) ↔ SkyLt e x y ∨ SkyLt e x z :=
  skyLt_mul_iff e
    (fun _ b ↦ le_mul_of_one_le_right' b.2)
    (fun a _ ↦ le_mul_of_one_le_left' a.2)
    (fun _ _ _ _ hac hbd ↦ mul_le_mul' hac hbd)
    x y z

/-- **Converse Separation Counterexample (`SkyLt` without `IsTensorPair`)**: in `MonsterExt ℕ+`,
choosing nonstandard elements `α, β, γ ∉ Set.range e` such that `(α, β)` and `(β, γ)` are
tensor pairs, the elements `u = 2^α * 3^β` and `v = 2^β * 3^γ` satisfy `SkyLt e u v` while
`¬ IsTensorPair e u v`. -/
theorem exists_skyLt_not_isTensorPair :
    ∃ u v : MonsterExt ℕ+,
      SkyLt (MonsterExt.emb ℕ+) u v ∧ ¬ IsTensorPair (MonsterExt.emb ℕ+) u v := by
  classical
  -- Step 1: realize nonstandard `α, β, γ` with tensor pairs `(α, β)` and `(β, γ)`
  let e := MonsterExt.emb ℕ+
  have hκ : (1 : Cardinal.{0}) < monsterKappa ℕ+ :=
    Cardinal.one_lt_aleph0.trans_le (MonsterExt.aleph0_le_kappa ℕ+)
  obtain ⟨α₀, hα₀⟩ := MonsterExt.exists_notMem_range_of_infinite ℕ+
  let p := genOf e α₀
  have hp_free : p.IsFree := (isFree_genOf_iff_notMem_range e).mpr hα₀
  obtain ⟨⟨α, β⟩, hαβ_mem⟩ :=
    exists_mem_genMonad₂ e (MonsterExt.isLambdaSaturated ℕ+) hκ (p.fubiniProd p)
  have hαβ_gen : genOf₂ e α β = p.fubiniProd p := (mem_genMonad₂_iff e).mp hαβ_mem
  have hα_gen : genOf e α = p := by
    rw [← map_fst_genOf₂ e α β, hαβ_gen, map_fst_fubiniProd]
  have hβ_gen : genOf e β = p := by
    rw [← map_snd_genOf₂ e α β, hαβ_gen, map_snd_fubiniProd]
  have ht_αβ : IsTensorPair e α β := by
    rw [isTensorPair_iff_genOf₂, hα_gen, hβ_gen]
    exact hαβ_gen
  have hβ_not : β ∉ Set.range e := (isFree_genOf_iff_notMem_range e).mp (hβ_gen ▸ hp_free)
  let r := (genOf e β).fubiniProd (genOf e α)
  have hr_prod : ∀ A ∈ genOf e β, ∀ B ∈ genOf e α, A ×ˢ B ∈ r :=
    fun _ hA _ hB ↦ prod_mem_fubiniProd_iff.mpr ⟨hA, hB⟩
  obtain ⟨γ, hγα, hβγ_mem⟩ :=
    exists_genEquiv_mem_genMonad₂_right e (MonsterExt.isLambdaSaturated ℕ+) hκ hr_prod
  have hβγ_gen : genOf₂ e β γ = (genOf e β).fubiniProd (genOf e α) :=
    (mem_genMonad₂_iff e).mp hβγ_mem
  have ht_βγ : IsTensorPair e β γ := by
    rw [isTensorPair_iff_genOf₂, hβγ_gen, hγα]
  have hγ_not : γ ∉ Set.range e := (hγα.notMem_range_iff e).mpr
    ((isFree_genOf_iff_notMem_range e).mp (hα_gen ▸ hp_free))
  have hsky_αβ : SkyLt e α β := ht_αβ.skyLt e hβ_not
  have hsky_βγ : SkyLt e β γ := ht_βγ.skyLt e hγ_not
  let pow2 : ℕ+ → ℕ+ := fun n ↦ (2 : ℕ+) ^ (n : ℕ)
  let pow3 : ℕ+ → ℕ+ := fun n ↦ (3 : ℕ+) ^ (n : ℕ)
  let combine : ℕ+ → ℕ+ → ℕ+ := fun a b ↦ pow2 a * pow3 b
  let u : MonsterExt ℕ+ := starFun₂ e (· * ·) (starFun₁ e pow2 α) (starFun₁ e pow3 β)
  let v : MonsterExt ℕ+ := starFun₂ e (· * ·) (starFun₁ e pow2 β) (starFun₁ e pow3 γ)
  have hv_eq : v = starFun₂ e combine β γ :=
    (starFun₂_comp_left_right e (h := combine) (k := (· * ·)) (f := pow2) (g := pow3)
      (fun _ _ ↦ rfl) β γ).symm
  have hpow2_mono : Monotone pow2 := fun a b hab ↦
    (PNat.coe_le_coe (pow2 a) (pow2 b)).mp (Nat.pow_le_pow_right (by decide : 0 < 2) hab)
  have hpow3_lt : ∀ a : ℕ+, a < pow3 a := fun a ↦
    (PNat.coe_lt_coe a (pow3 a)).mp (Nat.lt_pow_self (by decide : 1 < 3))
  refine ⟨u, v, ?_, ?_⟩
  · -- Step 2: show `u ≪ v` by dominating `u` by `2^β * 3^β` and using `β ≪ γ`
    intro h
    let diag : ℕ+ → ℕ+ := fun n ↦ combine n n
    let H : ℕ+ → ℕ+ := fun m ↦ (Finset.Iic m).sup' ⟨1, Finset.mem_Iic.mpr m.2⟩ h
    have hH_le : ∀ m : ℕ+, h m ≤ H m := fun m ↦ Finset.le_sup' h (Finset.mem_Iic.mpr le_rfl)
    have hH_mono : Monotone H := fun m n hmn ↦
      Finset.sup'_le _ _ fun k hk ↦ Finset.le_sup' h (Finset.mem_Iic.mpr
        ((Finset.mem_Iic.mp hk).trans hmn))
    have hu_le_diag : starRel e (· ≤ ·) u (starFun₁ e diag β) := by
      have hα_le_β : starRel e (· ≤ ·) α β := starRel_le_of_lt e hsky_αβ.lt
      have hpow2_le := starRel_le_starFun₁_of_le e hpow2_mono hα_le_β
      have hmul := starRel_le_starFun₂_of_le e (op := (· * ·))
        (fun _ _ _ _ hac hbd ↦ mul_le_mul' hac hbd) hpow2_le (starRel_le_refl e (starFun₁ e pow3 β))
      rwa [starFun₂_diag_fun₁] at hmul
    have hhu_le_Hu : starRel e (· ≤ ·) (starFun₁ e h u) (starFun₁ e H u) := by
      rw [starRel_comp]
      exact starRel_transfer_forall₁ e (fun a ↦ hH_le a) u
    have hHu_le_Hdiag : starRel e (· ≤ ·) (starFun₁ e H u) (starFun₁ e (H ∘ diag) β) := by
      rw [starFun₁_comp]
      exact starRel_le_starFun₁_of_le e hH_mono hu_le_diag
    have hHdiag_lt_γ : starRel e (· < ·) (starFun₁ e (H ∘ diag) β) γ := hsky_βγ (H ∘ diag)
    have hγ_lt_pow3 : starRel e (· < ·) γ (starFun₁ e pow3 γ) := by
      rw [starRel_comp_right]
      exact starRel_transfer_forall₁ e hpow3_lt γ
    have hpow3_le_v : starRel e (· ≤ ·) (starFun₁ e pow3 γ) v :=
      starRel_right_starFun₂ e (fun a _ ↦ le_mul_of_one_le_left' a.2)
        (starFun₁ e pow2 β) (starFun₁ e pow3 γ)
    exact starRel_lt_of_le_of_lt e (starRel_le_trans e hhu_le_Hu hHu_le_Hdiag)
      (starRel_lt_trans e hHdiag_lt_γ (starRel_lt_of_lt_of_le e hγ_lt_pow3 hpow3_le_v))
  · -- Step 3: refute `IsTensorPair e u v` via Puritz's theorem and the 2-adic valuation map
    intro ht
    let v₂ : ℕ+ → ℕ+ := fun n ↦ ⟨max 1 (Nat.factorization (n : ℕ) 2), lt_max_of_lt_left zero_lt_one⟩
    have hv₂_spec : ∀ b c : ℕ+, v₂ (combine b c) = b := by
      intro b c
      apply PNat.eq
      change max 1 (Nat.factorization ((pow2 b * pow3 c : ℕ+) : ℕ) 2) = (b : ℕ)
      have hmul : ((pow2 b * pow3 c : ℕ+) : ℕ) = 2 ^ (b : ℕ) * 3 ^ (c : ℕ) := by
        simp [pow2, pow3]
      rw [hmul, Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)),
        Finsupp.add_apply, Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide), add_zero]
      exact max_eq_right b.2
    have hv₂_v : starFun₁ e v₂ v = β := by
      rw [hv_eq, starFun₁_comp_fun₂ e (h := fun b _ ↦ b) hv₂_spec β γ]
      exact starFun₂_eq_fst_of_forall e (fun _ _ ↦ rfl) β γ
    have hu_lt_v₂ : starRel e (· < ·) u (starFun₁ e v₂ v) := by
      rcases (isTensorPair_iff_forall_mem_range_or_lt e u v).mp ht v₂ with hmem | hlt
      · exact False.elim (hβ_not (hv₂_v ▸ hmem))
      · exact hlt
    rw [hv₂_v] at hu_lt_v₂
    have hβ_lt_pow3 : starRel e (· < ·) β (starFun₁ e pow3 β) := by
      rw [starRel_comp_right]
      exact starRel_transfer_forall₁ e hpow3_lt β
    have hpow3_le_u : starRel e (· ≤ ·) (starFun₁ e pow3 β) u :=
      starRel_right_starFun₂ e (fun a _ ↦ le_mul_of_one_le_left' a.2)
        (starFun₁ e pow2 α) (starFun₁ e pow3 β)
    have hβ_lt_u : starRel e (· < ·) β u := starRel_lt_of_lt_of_le e hβ_lt_pow3 hpow3_le_u
    exact starRel_lt_irrefl e β (starRel_lt_trans e hβ_lt_u hu_lt_v₂)

end PuritzAndSkyProperties

section RelationExtensions

variable {α : Type u} {M : Type w} [(fullOn α).Structure M] (e : α ↪ₑ[fullOn α] M)

private lemma exists_mem_rel_of_mem_genMonad {p q : Ultrafilter α} {R : α → α → Prop}
    {x y : M} (hx : x ∈ genMonad e p) (hy : y ∈ genMonad e q) (hxy : starRel e R x y)
    {A B : Set α} (hA : A ∈ p) (hB : B ∈ q) :
    ∃ a ∈ A, ∃ b ∈ B, R a b := by
  have hpair : (x, y) ∈ starRel₂ e ((A ×ˢ B) ∩ {z | R z.1 z.2}) := by
    rw [starRel₂_inter, starRel₂_prod]
    exact ⟨⟨hx A hA, hy B hB⟩, hxy⟩
  have hne : ((A ×ˢ B) ∩ {z | R z.1 z.2}).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty, starRel₂_empty] at hpair
    exact hpair
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := hne
  exact ⟨a, ha, b, hb, hab⟩

/-- **Nonstandard Relation Extension (Left-Universal Form)**: in a `κ`-saturated
`(fullOn α)`-structure with `1 < κ`, `∀ A ∈ p, ∀ B ∈ q, ∃ a ∈ A, ∃ b ∈ B, R a b` holds if and
only if every `x ∈ genMonad e p` has a partner `y ∈ genMonad e q` satisfying `starRel e R x y`. -/
theorem forall_mem_rel_iff_forall_left_exists_genMonad {κ : Cardinal.{w}}
    (hsat : (fullOn α).IsLambdaSaturated M κ) (hκ : 1 < κ)
    (p q : Ultrafilter α) (R : α → α → Prop) :
    (∀ A ∈ p, ∀ B ∈ q, ∃ a ∈ A, ∃ b ∈ B, R a b) ↔
      ∀ x ∈ genMonad e p, ∃ y ∈ genMonad e q, starRel e R x y := by
  refine ⟨fun h x hx ↦ ?_, fun h A hA B hB ↦ ?_⟩
  · let I : Type w := PUnit.{w + 1}
    have hI : #I < κ := by simpa [I] using hκ
    let a : I → M := fun _ ↦ x
    let cond (B : Set α) : (fullOn α).Formula (I ⊕ Unit) :=
      (starSetFormula B (Term.var (Sum.inr ()))) ⊓
        (starRel₂Formula {z | R z.1 z.2} (Term.var (Sum.inl PUnit.unit)) (Term.var (Sum.inr ())))
    have hcond : ∀ (B : Set α) (y : M),
        (cond B).Realize (Sum.elim a (fun _ ↦ y)) ↔ y ∈ starSet e B ∧ starRel e R x y := by
      intro B y
      dsimp only [cond]
      rw [Formula.realize_inf, realize_starSetFormula e, realize_starRel₂Formula e]
      simp [a, starRel_iff]
    let Φ : Set ((fullOn α).Formula (I ⊕ Unit)) :=
      {φ | ∃ B ∈ q, ∀ y : M, y ∈ starSet e B → starRel e R x y →
        φ.Realize (Sum.elim a (fun _ ↦ y))}
    have h_top : ⊤ ∈ Φ :=
      ⟨Set.univ, Filter.univ_mem, fun _ _ _ ↦ Formula.realize_top.mpr trivial⟩
    have h_inf : ∀ φ₁ ∈ Φ, ∀ φ₂ ∈ Φ, φ₁ ⊓ φ₂ ∈ Φ := by
      rintro φ₁ ⟨B₁, hB₁, hφ₁⟩ φ₂ ⟨B₂, hB₂, hφ₂⟩
      refine ⟨B₁ ∩ B₂, Filter.inter_mem hB₁ hB₂, fun y hy hxy ↦ ?_⟩
      rw [starSet_inter] at hy
      exact Formula.realize_inf.mpr ⟨hφ₁ y hy.1 hxy, hφ₂ y hy.2 hxy⟩
    have h_sat : ∀ φ ∈ Φ, ∃ y : M, φ.Realize (Sum.elim a (fun _ ↦ y)) := by
      rintro φ ⟨B, hBq, hφ⟩
      let A_B : Set α := {a₀ : α | ∃ b ∈ B, R a₀ b}
      have hAB_mem : A_B ∈ p := by
        by_contra hnot
        obtain ⟨a₀, ha₀, b, hb, hab⟩ := h A_Bᶜ (Ultrafilter.compl_mem_iff_notMem.mpr hnot) B hBq
        exact ha₀ ⟨b, hb, hab⟩
      have hxA : x ∈ starSet e A_B := (mem_genOf_iff e).mp ((mem_genMonad_iff e).mp hx ▸ hAB_mem)
      obtain ⟨y, hyB, hxy⟩ :=
        exists_starSet_and_starRel_right_of_mem e (A := A_B) (B := B) (R := R) (fun _ h ↦ h) hxA
      exact ⟨y, hφ y hyB hxy⟩
    obtain ⟨y, hy⟩ := hsat.exists_realize_of_directed_one_type hI a Φ h_top h_inf h_sat
    refine ⟨y, fun B hB ↦ ?_, ?_⟩
    · exact ((hcond B y).mp (hy (cond B) ⟨B, hB, fun z hz hxz ↦ (hcond B z).mpr ⟨hz, hxz⟩⟩)).1
    · exact ((hcond Set.univ y).mp (hy (cond Set.univ)
        ⟨Set.univ, Filter.univ_mem, fun z hz hxz ↦ (hcond Set.univ z).mpr ⟨hz, hxz⟩⟩)).2
  · obtain ⟨x, hx⟩ := exists_mem_genMonad e hsat hκ.le p
    obtain ⟨y, hy, hxy⟩ := h x hx
    exact exists_mem_rel_of_mem_genMonad e hx hy hxy hA hB

/-- **Nonstandard Relation Extension (Right-Universal Form)**: in a `κ`-saturated
`(fullOn α)`-structure with `1 < κ`, `∀ A ∈ p, ∀ B ∈ q, ∃ a ∈ A, ∃ b ∈ B, R a b` holds if and
only if every `y ∈ genMonad e q` has a partner `x ∈ genMonad e p` satisfying `starRel e R x y`. -/
theorem forall_mem_rel_iff_forall_right_exists_genMonad {κ : Cardinal.{w}}
    (hsat : (fullOn α).IsLambdaSaturated M κ) (hκ : 1 < κ)
    (p q : Ultrafilter α) (R : α → α → Prop) :
    (∀ A ∈ p, ∀ B ∈ q, ∃ a ∈ A, ∃ b ∈ B, R a b) ↔
      ∀ y ∈ genMonad e q, ∃ x ∈ genMonad e p, starRel e R x y := by
  have hswap : (∀ A ∈ p, ∀ B ∈ q, ∃ a ∈ A, ∃ b ∈ B, R a b) ↔
      (∀ B ∈ q, ∀ A ∈ p, ∃ b ∈ B, ∃ a ∈ A, R a b) := by
    constructor
    · intro h B hB A hA
      obtain ⟨a, ha, b, hb, hab⟩ := h A hA B hB
      exact ⟨b, hb, a, ha, hab⟩
    · intro h A hA B hB
      obtain ⟨b, hb, a, ha, hab⟩ := h B hB A hA
      exact ⟨a, ha, b, hb, hab⟩
  rw [hswap, forall_mem_rel_iff_forall_left_exists_genMonad e hsat hκ q p (fun b a ↦ R a b)]
  refine forall₂_congr fun y _ ↦ exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  exact (starRel_swap e R y x).symm

/-- **Nonstandard Relation Extension (Existential Form)**: in a `κ`-saturated
`(fullOn α)`-structure with `1 < κ`, `∀ A ∈ p, ∀ B ∈ q, ∃ a ∈ A, ∃ b ∈ B, R a b` holds if and
only if there exist `x ∈ genMonad e p` and `y ∈ genMonad e q` satisfying `starRel e R x y`. -/
theorem forall_mem_rel_iff_exists_genMonad_starRel {κ : Cardinal.{w}}
    (hsat : (fullOn α).IsLambdaSaturated M κ) (hκ : 1 < κ)
    (p q : Ultrafilter α) (R : α → α → Prop) :
    (∀ A ∈ p, ∀ B ∈ q, ∃ a ∈ A, ∃ b ∈ B, R a b) ↔
      ∃ x ∈ genMonad e p, ∃ y ∈ genMonad e q, starRel e R x y := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, y, hy, hxy⟩ A hA B hB ↦
    exists_mem_rel_of_mem_genMonad e hx hy hxy hA hB⟩
  obtain ⟨x, hx⟩ := exists_mem_genMonad e hsat hκ.le p
  obtain ⟨y, hy, hxy⟩ :=
    (forall_mem_rel_iff_forall_left_exists_genMonad e hsat hκ p q R).mp h x hx
  exact ⟨x, hx, y, hy, hxy⟩

/-- **Strict Self-Relation Extension**: in a `κ`-saturated `(fullOn α)`-structure with `1 < κ`,
every `A ∈ p` contains distinct elements `a ≠ b` with `R a b` if and only if there exist distinct
elements `x, y ∈ genMonad e p` satisfying `starRel e R x y`. -/
theorem forall_mem_strict_rel_iff_exists_genMonad_ne {κ : Cardinal.{w}}
    (hsat : (fullOn α).IsLambdaSaturated M κ) (hκ : 1 < κ)
    (p : Ultrafilter α) (R : α → α → Prop) :
    (∀ A ∈ p, ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ R a b) ↔
      ∃ x ∈ genMonad e p, ∃ y ∈ genMonad e p, x ≠ y ∧ starRel e R x y := by
  let R' : α → α → Prop := fun a b ↦ a ≠ b ∧ R a b
  have h1 : (∀ A ∈ p, ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ R a b) ↔
      (∀ A ∈ p, ∀ B ∈ p, ∃ a ∈ A, ∃ b ∈ B, R' a b) := by
    refine ⟨fun h A hA B hB ↦ ?_, fun h A hA ↦ h A hA A hA⟩
    obtain ⟨a, ha, b, hb, hab⟩ := h (A ∩ B) (Filter.inter_mem hA hB)
    exact ⟨a, ha.1, b, hb.2, hab⟩
  have h2 := forall_mem_rel_iff_exists_genMonad_starRel e hsat hκ p p R'
  have hsep : ∀ x y : M, starRel e R' x y ↔ x ≠ y ∧ starRel e R x y := by
    intro x y
    have heq : {z : α × α | R' z.1 z.2} = {z | z.1 ≠ z.2} ∩ {z | R z.1 z.2} := rfl
    rw [starRel_iff, heq, starRel₂_inter]
    change (starRel e (· ≠ ·) x y ∧ starRel e R x y) ↔ x ≠ y ∧ starRel e R x y
    rw [starRel_ne_iff]
  rw [h1, h2]
  exact exists_congr fun x ↦ and_congr_right fun _ ↦
    exists_congr fun y ↦ and_congr_right fun _ ↦ hsep x y

end RelationExtensions

end Ultrafilter
