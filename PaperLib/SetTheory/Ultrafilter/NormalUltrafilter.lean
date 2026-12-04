/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Filter.FubiniSum
public import PaperLib.SetTheory.Cardinal.ClubFilter
public import PaperLib.SetTheory.FineStructureDeterminacy.LargeCardinals

/-!
# Uniform Filters, Filter Fubini Products, and Scott's Normal Ultrafilter Theorem

This module develops cardinal-completeness bridges between `Filter.IsKappaComplete` and
`CardinalInterFilter`, uniform filters and ultrafilters (`PaperLib.Filter.IsUniform`), the general
iterated Fubini (tensor) product of filters (`PaperLib.Filter.fubiniProd`) and its
$\kappa$-completeness and ultrafilter compatibility, the structural theory of normal nonprincipal
ultrafilters on initial ordinals `κ.ord.ToType` (automatic uncountability, regularity, club-filter
containment, stationarity of members, and the equivalence between uniformity and
$\kappa$-completeness), and Dana Scott's Normal Ultrafilter Theorem
(`PaperLib.Cardinal.IsMeasurable.exists_isNormal_ultrafilter`).

## Main declarations

- `PaperLib.Filter.isKappaComplete_iff_cardinalInterFilter`,
  `PaperLib.Filter.IsKappaComplete.cardinalInterFilter`,
  `PaperLib.Filter.IsKappaComplete.of_cardinalInterFilter`,
  `PaperLib.Filter.IsKappaComplete.map`, `PaperLib.Filter.isKappaComplete_pure`: equivalence and
  functoriality for $\kappa$-complete filters.
- `PaperLib.Filter.IsUniform`, `PaperLib.Filter.isUniform_def`, `PaperLib.Filter.isUniform_iff`,
  `PaperLib.Ultrafilter.isUniform_iff_forall_mem_card_eq`,
  `PaperLib.Filter.IsUniform.Ioi_mem_ord_toType`, `PaperLib.Filter.IsUniform.Ici_mem_ord_toType`:
  uniform filters, full-cardinality ultrafilter criterion, and upper-ray membership on initial
  ordinals.
- `PaperLib.Filter.fubiniProd`, `PaperLib.Filter.mem_fubiniProd_iff`,
  `PaperLib.Filter.fubiniProd_neBot`,
  `PaperLib.Ultrafilter.coe_fubiniProd_eq_filter_fubiniProd`,
  `PaperLib.Filter.IsKappaComplete.fubiniProd`: general filter Fubini products, compatibility with
  `Ultrafilter.fubiniProd`, and preservation of $\kappa$-completeness.
- `PaperLib.Ultrafilter.not_isNormal_of_isNonprincipal_nat`,
  `PaperLib.Ultrafilter.aleph0_lt_of_isNormal_of_isNonprincipal`,
  `PaperLib.Ultrafilter.isKappaComplete_iff_isUniform_of_isNormal`,
  `PaperLib.Ultrafilter.isClub_mem_of_isNormal_of_isUniform`,
  `PaperLib.Ultrafilter.isMeasurable_of_isNormal_of_isKappaComplete`,
  `PaperLib.Ultrafilter.isMeasurable_of_isNormal_of_isUniform`: nonexistence of normal nonprincipal
  ultrafilters on $\mathbb{N}$, automatic uncountability, equivalence of uniformity and
  $\kappa$-completeness, club containment, and deduction of measurability.
- `PaperLib.Filter.wellFounded_ltMod`,
  `PaperLib.Cardinal.IsMeasurable.exists_isNormal_ultrafilter`,
  `PaperLib.Cardinal.isMeasurable_iff_exists_isNormal_isKappaComplete`,
  `PaperLib.Cardinal.isMeasurable_iff_exists_isNormal_isUniform`: Scott's Normal Ultrafilter Theorem
  and equivalent characterizations of measurable cardinals.
-/

public section

open scoped Cardinal Ordinal

universe u

namespace PaperLib

/-! ### 1. Cardinal-Completeness and Nonprincipality Bridges -/

namespace Filter

open _root_.Filter

section KappaComplete

variable {κ μ : Cardinal.{u}} {α β : Type u} {F : _root_.Filter α}

/-- Indexed $\kappa$-completeness `Filter.IsKappaComplete` is equivalent to the set-family cardinal
intersection property `CardinalInterFilter`. -/
theorem isKappaComplete_iff_cardinalInterFilter :
    F.IsKappaComplete κ ↔ CardinalInterFilter F κ := by
  rw [_root_.Filter.isKappaComplete_iff]
  refine ⟨fun hF ↦ ⟨fun 𝒮 h𝒮 hs ↦ ?_⟩, fun hC ι hι f hf ↦ ?_⟩
  · rw [Set.sInter_eq_iInter]
    exact hF h𝒮 (fun i : 𝒮 ↦ i.1) fun i ↦ hs i.1 i.2
  · have : CardinalInterFilter F κ := hC
    exact (cardinal_iInter_mem hι).mpr hf

/-- Extract a `CardinalInterFilter` structure from `Filter.IsKappaComplete`. -/
theorem IsKappaComplete.cardinalInterFilter (hF : F.IsKappaComplete κ) :
    CardinalInterFilter F κ :=
  isKappaComplete_iff_cardinalInterFilter.mp hF

/-- Construct `Filter.IsKappaComplete` from `CardinalInterFilter`. -/
theorem IsKappaComplete.of_cardinalInterFilter (hF : CardinalInterFilter F κ) :
    F.IsKappaComplete κ :=
  isKappaComplete_iff_cardinalInterFilter.mpr hF

/-- Antitonicity of `Filter.IsKappaComplete` in the cardinal threshold. -/
theorem IsKappaComplete.mono (hF : F.IsKappaComplete κ) (hμκ : μ ≤ κ) :
    F.IsKappaComplete μ := by
  have : CardinalInterFilter F κ := IsKappaComplete.cardinalInterFilter hF
  rw [isKappaComplete_iff_cardinalInterFilter]
  exact CardinalInterFilter.of_cardinalInterFilter_of_le F hμκ

/-- Every $\kappa$-complete filter for $\aleph_0 < \kappa$ is countably complete
(`CountableInterFilter`). -/
theorem IsKappaComplete.countableInterFilter (hF : F.IsKappaComplete κ) (hκ : ℵ₀ < κ) :
    CountableInterFilter F := by
  have : CardinalInterFilter F κ := IsKappaComplete.cardinalInterFilter hF
  exact CardinalInterFilter.toCountableInterFilter F hκ

/-- Pushing forward a $\kappa$-complete filter along any map preserves $\kappa$-completeness. -/
theorem IsKappaComplete.map (hF : F.IsKappaComplete κ) (g : α → β) :
    (F.map g).IsKappaComplete κ := by
  have : CardinalInterFilter F κ := IsKappaComplete.cardinalInterFilter hF
  rw [isKappaComplete_iff_cardinalInterFilter]
  exact inferInstance

/-- Every principal filter `𝓟 s` is $\kappa$-complete for every cardinal $\kappa$. -/
theorem isKappaComplete_principal (κ : Cardinal.{u}) {α : Type u} (s : Set α) :
    (𝓟 s : _root_.Filter α).IsKappaComplete κ := by
  rw [isKappaComplete_iff_cardinalInterFilter]
  exact inferInstance

/-- Every point-mass principal filter `pure a` is $\kappa$-complete for every cardinal $\kappa$. -/
theorem isKappaComplete_pure (κ : Cardinal.{u}) {α : Type u} (a : α) :
    (pure a : _root_.Filter α).IsKappaComplete κ := by
  rw [← principal_singleton]
  exact isKappaComplete_principal κ {a}

/-- The improper filter `⊥` is $\kappa$-complete for every cardinal $\kappa$. -/
theorem isKappaComplete_bot (κ : Cardinal.{u}) {α : Type u} :
    (⊥ : _root_.Filter α).IsKappaComplete κ := by
  rw [isKappaComplete_iff_cardinalInterFilter]
  exact inferInstance

end KappaComplete

section NonprincipalCofinite

/-- A filter `F` is nonprincipal if and only if `F` refines `Filter.cofinite`. -/
theorem isNonprincipal_iff_le_cofinite {α : Type*} {F : _root_.Filter α} :
    F.IsNonprincipal ↔ F ≤ _root_.Filter.cofinite := by
  rw [_root_.Filter.isNonprincipal_iff]
  refine ⟨fun hF A hA ↦ ?_, fun hle x ↦ hle (by simp [mem_cofinite])⟩
  have hEq : A = ⋂ x ∈ Aᶜ, ({x} : Set α)ᶜ := by
    ext y
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun hy x hx hxy ↦ hx (hxy ▸ hy), fun hall ↦ Classical.byContradiction fun hy ↦
      hall y hy rfl⟩
  rw [hEq]
  exact (biInter_mem (mem_cofinite.mp hA)).mpr fun x _ ↦ hF x

/-- Every nonprincipal filter refines `Filter.cofinite`. -/
theorem IsNonprincipal.le_cofinite {α : Type*} {F : _root_.Filter α} (hF : F.IsNonprincipal) :
    F ≤ _root_.Filter.cofinite :=
  isNonprincipal_iff_le_cofinite.mp hF

/-- No finite type admits a proper nonprincipal filter. -/
theorem not_isNonprincipal_of_finite {α : Type*} [Finite α] (F : _root_.Filter α) [F.NeBot] :
    ¬ F.IsNonprincipal := fun hF ↦
  empty_notMem F (IsNonprincipal.le_cofinite hF (mem_cofinite.mpr (by simp [Set.toFinite])))

end NonprincipalCofinite

/-! ### 2. Uniform Filters and Ultrafilters -/

section Uniform

/-- A filter `F` on `α` is *uniform* if the complement `Sᶜ` belongs to `F` for every subset
`S : Set α` of cardinality `#S < #α`. -/
@[expose] def IsUniform {α : Type u} (F : _root_.Filter α) : Prop :=
  ∀ S : Set α, #S < #α → Sᶜ ∈ F

/-- Unfolding equation for `PaperLib.Filter.IsUniform`. -/
theorem isUniform_def {α : Type u} (F : _root_.Filter α) :
    IsUniform F = (∀ S : Set α, #S < #α → Sᶜ ∈ F) :=
  rfl

/-- Characterization of `PaperLib.Filter.IsUniform`. -/
@[grind =]
theorem isUniform_iff {α : Type u} {F : _root_.Filter α} :
    IsUniform F ↔ ∀ S : Set α, #S < #α → Sᶜ ∈ F :=
  Iff.rfl

/-- In a uniform filter `F` on `α`, every subset `S` with `#S < #α` has `Sᶜ ∈ F`. -/
theorem IsUniform.compl_mem_of_card_lt {α : Type u} {F : _root_.Filter α} (hF : IsUniform F)
    {S : Set α} (hS : #S < #α) : Sᶜ ∈ F :=
  hF S hS

/-- No subset `S : Set α` with `#S < #α` belongs to a proper uniform filter `F`. -/
theorem IsUniform.not_mem_of_card_lt {α : Type u} {F : _root_.Filter α} [F.NeBot]
    (hF : IsUniform F) {S : Set α} (hS : #S < #α) : S ∉ F := fun hSF ↦
  empty_notMem F (Set.inter_compl_self S ▸ inter_mem hSF (hF.compl_mem_of_card_lt hS))

/-- Every member of a proper uniform filter on `α` has full cardinality `#α`. -/
theorem IsUniform.card_eq_of_mem {α : Type u} {F : _root_.Filter α} [F.NeBot] (hF : IsUniform F)
    {A : Set α} (hA : A ∈ F) : #A = #α :=
  le_antisymm (Cardinal.mk_set_le A) (not_lt.mp fun hlt ↦ hF.not_mem_of_card_lt hlt hA)

/-- Any filter `G` refining a uniform filter `F` (`G ≤ F`) is uniform. -/
theorem IsUniform.mono {α : Type u} {F G : _root_.Filter α} (hF : IsUniform F) (hGF : G ≤ F) :
    IsUniform G :=
  fun S hS ↦ hGF (hF S hS)

/-- Pushing a uniform filter forward along an equivalence `e : α ≃ β` preserves uniformity. -/
theorem IsUniform.map_equiv {α β : Type u} {F : _root_.Filter α} (hF : IsUniform F)
    (e : α ≃ β) : IsUniform (F.map e) := fun S hS ↦ by
  rw [mem_map, Set.preimage_compl]
  refine hF.compl_mem_of_card_lt ?_
  have hpre : #(e ⁻¹' S) = #S := Cardinal.mk_congr
    { toFun := fun x ↦ ⟨e x.1, x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by simp [y.2]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  rw [hpre, Cardinal.mk_congr e]
  exact hS

/-- Every uniform filter on an infinite type `α` is nonprincipal. -/
theorem IsUniform.isNonprincipal {α : Type u} [Infinite α] {F : _root_.Filter α}
    (hF : IsUniform F) : F.IsNonprincipal := by
  rw [_root_.Filter.isNonprincipal_iff]
  intro x
  refine hF.compl_mem_of_card_lt ?_
  rw [Cardinal.mk_singleton]
  exact Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_mk α)

/-- Every `#α`-complete nonprincipal filter on `α` is uniform. -/
theorem IsKappaComplete.isUniform {α : Type u} {F : _root_.Filter α} (hcomp : F.IsKappaComplete #α)
    (hnp : F.IsNonprincipal) : IsUniform F :=
  fun _ hS ↦ hcomp.compl_mem_of_card_lt hnp hS

/-- Every uniform filter on `κ.ord.ToType` contains every closed upper ray `Set.Ici a`. -/
theorem IsUniform.Ici_mem_ord_toType {κ : Cardinal.{u}} {F : _root_.Filter κ.ord.ToType}
    (hF : IsUniform F) (a : κ.ord.ToType) : Set.Ici a ∈ F := by
  rw [← Set.compl_Iio]
  refine hF.compl_mem_of_card_lt ?_
  exact Cardinal.mk_Iio_lt a (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])

/-- On `κ.ord.ToType` for an infinite cardinal `ℵ₀ ≤ κ`, every uniform filter contains every strict
upper ray `Set.Ioi a`. -/
theorem IsUniform.Ioi_mem_ord_toType {κ : Cardinal.{u}} {F : _root_.Filter κ.ord.ToType}
    (hκ : ℵ₀ ≤ κ) (hF : IsUniform F) (a : κ.ord.ToType) : Set.Ioi a ∈ F := by
  rw [← Set.compl_Iic]
  refine hF.compl_mem_of_card_lt ?_
  rw [Cardinal.mk_ord_toType,
    show Set.Iic a = insert a (Set.Iio a) by ext x; simp [le_iff_eq_or_lt]]
  exact Cardinal.mk_insert_le.trans_lt (Cardinal.add_lt_of_lt hκ
    ((Cardinal.mk_Iio_lt a (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq
      (Cardinal.mk_ord_toType κ))
    (Cardinal.one_lt_aleph0.trans_le hκ))

/-- Concrete `[Nontrivial]` positive witness: `Filter.cofinite` on `ℕ` is uniform. -/
theorem isUniform_cofinite_nat : IsUniform (_root_.Filter.cofinite : _root_.Filter ℕ) :=
  fun S hS ↦ by
    rw [Cardinal.mk_nat, Cardinal.lt_aleph0_iff_set_finite] at hS
    exact mem_cofinite.mpr (by simpa only [compl_compl] using hS)

/-- Concrete `[Nontrivial]` negative witness: no principal filter `pure n` on `ℕ` is uniform. -/
theorem not_isUniform_pure_nat (n : ℕ) : ¬ IsUniform (pure n : _root_.Filter ℕ) :=
  fun h ↦ not_isNonprincipal_pure n h.isNonprincipal

end Uniform

end Filter

namespace Equiv

/-- Bijection invariance of `PaperLib.Filter.IsUniform` under `Filter.map`. -/
theorem isUniform_map_iff {α β : Type u} (e : α ≃ β) {F : _root_.Filter α} :
    PaperLib.Filter.IsUniform (F.map e) ↔ PaperLib.Filter.IsUniform F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_equiv e⟩
  have hmap : _root_.Filter.map e.symm (_root_.Filter.map e F) = F := by
    rw [_root_.Filter.map_map,
      show (e.symm : β → α) ∘ e = id from funext e.symm_apply_apply,
      _root_.Filter.map_id]
  exact hmap ▸ h.map_equiv e.symm

end Equiv

namespace Ultrafilter

/-- An ultrafilter `U` on `α` is uniform if and only if `#A = #α` for every `A ∈ U`. -/
theorem isUniform_iff_forall_mem_card_eq {α : Type u} {U : _root_.Ultrafilter α} :
    PaperLib.Filter.IsUniform (U : _root_.Filter α) ↔ ∀ A ∈ U, #A = #α :=
  ⟨fun hU _ hA ↦ hU.card_eq_of_mem hA,
    fun hall ↦ PaperLib.Filter.isUniform_iff.mpr fun S hS ↦
      _root_.Ultrafilter.mem_coe.mpr
        (_root_.Ultrafilter.compl_mem_iff_notMem.mpr fun hSU ↦ hS.ne (hall S hSU))⟩

/-- Concrete `[Nontrivial]` positive witness: `Filter.hyperfilter ℕ` is a uniform ultrafilter on
`ℕ`. -/
theorem isUniform_hyperfilter_nat :
    PaperLib.Filter.IsUniform ((_root_.Filter.hyperfilter ℕ : _root_.Ultrafilter ℕ) :
      _root_.Filter ℕ) :=
  PaperLib.Filter.isUniform_cofinite_nat.mono _root_.Filter.hyperfilter_le_cofinite

end Ultrafilter

/-! ### 3. General Filter Fubini / Tensor Product -/

namespace Filter

open _root_.Filter

section FubiniProd

variable {α β γ : Type*}

/-- The general iterated Fubini (tensor) product `PaperLib.Filter.fubiniProd F G` of filters
`F : Filter α` and `G : Filter β`, defined via `Filter.bind` so that
`A ∈ PaperLib.Filter.fubiniProd F G` iff `{x : α | {y : β | (x, y) ∈ A} ∈ G} ∈ F`. -/
@[expose] def fubiniProd (F : _root_.Filter α) (G : _root_.Filter β) : _root_.Filter (α × β) :=
  F.bind fun x ↦ G.map (Prod.mk x)

/-- Definitional unfolding equation for `PaperLib.Filter.fubiniProd`. -/
theorem fubiniProd_def (F : _root_.Filter α) (G : _root_.Filter β) :
    fubiniProd F G = F.bind (fun x ↦ G.map (Prod.mk x)) :=
  rfl

/-- Membership characterization for `PaperLib.Filter.fubiniProd`. -/
@[simp, grind =]
theorem mem_fubiniProd_iff {F : _root_.Filter α} {G : _root_.Filter β} {A : Set (α × β)} :
    A ∈ fubiniProd F G ↔ {x : α | {y : β | (x, y) ∈ A} ∈ G} ∈ F :=
  Iff.rfl

/-- Eventuality characterization for `PaperLib.Filter.fubiniProd`. -/
@[simp, grind =]
theorem eventually_fubiniProd {F : _root_.Filter α} {G : _root_.Filter β} {p : α × β → Prop} :
    (∀ᶠ z in fubiniProd F G, p z) ↔ ∀ᶠ x in F, ∀ᶠ y in G, p (x, y) :=
  Iff.rfl

/-- Properness (`Filter.NeBot`) of `fubiniProd F G` when both `F` and `G` are proper. -/
theorem fubiniProd_neBot (F : _root_.Filter α) (G : _root_.Filter β) [F.NeBot] [G.NeBot] :
    (fubiniProd F G).NeBot := by
  refine ⟨fun hbot ↦ ?_⟩
  have hemp : (∅ : Set (α × β)) ∈ fubiniProd F G := empty_mem_iff_bot.mpr hbot
  rw [mem_fubiniProd_iff] at hemp
  have hset : {x : α | (∅ : Set β) ∈ G} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ↦ empty_notMem G
  exact empty_notMem F (hset ▸ hemp)

/-- Typeclass instance propagating `Filter.NeBot` to `PaperLib.Filter.fubiniProd`. -/
instance instFubiniProdNeBot {F : _root_.Filter α} {G : _root_.Filter β} [F.NeBot] [G.NeBot] :
    (fubiniProd F G).NeBot :=
  fubiniProd_neBot F G

/-- Associativity of `PaperLib.Filter.fubiniProd` under `Equiv.prodAssoc`. -/
@[simp, grind =]
theorem map_prodAssoc_fubiniProd (F : _root_.Filter α) (G : _root_.Filter β)
    (H : _root_.Filter γ) :
    (fubiniProd (fubiniProd F G) H).map (_root_.Equiv.prodAssoc α β γ) =
      fubiniProd F (fubiniProd G H) := by
  ext S
  simp only [mem_map, mem_fubiniProd_iff]
  rfl

/-- Monotonicity of `PaperLib.Filter.fubiniProd` in both filter arguments. -/
@[gcongr]
theorem fubiniProd_mono {F₁ F₂ : _root_.Filter α} {G₁ G₂ : _root_.Filter β}
    (hF : F₁ ≤ F₂) (hG : G₁ ≤ G₂) :
    fubiniProd F₁ G₁ ≤ fubiniProd F₂ G₂ := fun A hA ↦ by
  rw [mem_fubiniProd_iff] at hA ⊢
  exact hF (mem_of_superset hA fun x hx ↦ hG hx)

/-- Every Cartesian rectangle `A ×ˢ B` with `A ∈ F` and `B ∈ G` belongs to `fubiniProd F G`. -/
theorem prod_mem_fubiniProd {F : _root_.Filter α} {G : _root_.Filter β} {A : Set α} {B : Set β}
    (hA : A ∈ F) (hB : B ∈ G) : A ×ˢ B ∈ fubiniProd F G := by
  rw [mem_fubiniProd_iff]
  refine mem_of_superset hA fun x hx ↦ ?_
  exact mem_of_superset hB fun y hy ↦ ⟨hx, hy⟩

/-- `fubiniProd F G` refines the Cartesian product filter `F ×ˢ G`. -/
theorem fubiniProd_le_prod (F : _root_.Filter α) (G : _root_.Filter β) :
    fubiniProd F G ≤ F ×ˢ G := by
  intro S hS
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.mp hS
  exact mem_of_superset (prod_mem_fubiniProd hA hB) hAB

/-- Left point-mass law for `PaperLib.Filter.fubiniProd`. -/
@[simp, grind =]
theorem pure_fubiniProd (a : α) (G : _root_.Filter β) :
    fubiniProd (pure a : _root_.Filter α) G = G.map (Prod.mk a) := by
  ext S
  simp only [mem_fubiniProd_iff, mem_pure, mem_map]
  rfl

/-- Right point-mass law for `PaperLib.Filter.fubiniProd`. -/
@[simp, grind =]
theorem fubiniProd_pure (F : _root_.Filter α) (b : β) :
    fubiniProd F (pure b : _root_.Filter β) = F.map (fun x ↦ (x, b)) := by
  ext S
  simp only [mem_fubiniProd_iff, mem_pure, mem_map]
  rfl

/-- First coordinate pushforward of `fubiniProd F G` when `G` is proper. -/
@[simp, grind =]
theorem map_fst_fubiniProd (F : _root_.Filter α) (G : _root_.Filter β) [G.NeBot] :
    (fubiniProd F G).map Prod.fst = F := by
  ext A
  rw [mem_map, mem_fubiniProd_iff]
  have hEq : {x : α | {y : β | (x, y) ∈ Prod.fst ⁻¹' A} ∈ G} = A := by
    ext x
    by_cases hx : x ∈ A
    · simp [Set.mem_preimage, hx, univ_mem]
    · simp [Set.mem_preimage, hx, empty_notMem G]
  rw [hEq]

/-- Second coordinate pushforward of `fubiniProd F G` when `F` is proper. -/
@[simp, grind =]
theorem map_snd_fubiniProd (F : _root_.Filter α) (G : _root_.Filter β) [F.NeBot] :
    (fubiniProd F G).map Prod.snd = G := by
  ext B
  rw [mem_map, mem_fubiniProd_iff]
  by_cases hB : B ∈ G
  · have hEq : {x : α | B ∈ G} = Set.univ := Set.eq_univ_of_forall fun _ ↦ hB
    simp [Set.mem_preimage, hB, univ_mem]
  · simp [Set.mem_preimage, hB, empty_notMem F]

/-- Left nonprincipality is preserved by `PaperLib.Filter.fubiniProd`. -/
theorem IsNonprincipal.fubiniProd_left {F : _root_.Filter α} (hF : F.IsNonprincipal)
    (G : _root_.Filter β) : (fubiniProd F G).IsNonprincipal := by
  rw [_root_.Filter.isNonprincipal_iff] at hF ⊢
  rintro ⟨x₀, y₀⟩
  rw [mem_fubiniProd_iff]
  refine mem_of_superset (hF x₀) fun x hx ↦ ?_
  refine mem_of_superset univ_mem fun y _ hEq ↦ hx ?_
  exact congrArg Prod.fst (Set.mem_singleton_iff.mp hEq)

/-- Right nonprincipality is preserved by `PaperLib.Filter.fubiniProd`. -/
theorem IsNonprincipal.fubiniProd_right (F : _root_.Filter α) {G : _root_.Filter β}
    (hG : G.IsNonprincipal) : (fubiniProd F G).IsNonprincipal := by
  rw [_root_.Filter.isNonprincipal_iff] at hG ⊢
  rintro ⟨x₀, y₀⟩
  rw [mem_fubiniProd_iff]
  refine mem_of_superset univ_mem fun x _ ↦ ?_
  refine mem_of_superset (hG y₀) fun y hy hEq ↦ hy ?_
  exact congrArg Prod.snd (Set.mem_singleton_iff.mp hEq)

end FubiniProd

section FubiniProdCompleteness

variable {κ : Cardinal.{u}} {α β : Type u}

/-- If both `F : Filter α` and `G : Filter β` are $\kappa$-complete, then their Fubini product
`fubiniProd F G` is $\kappa$-complete. -/
theorem IsKappaComplete.fubiniProd {F : _root_.Filter α} {G : _root_.Filter β}
    (hF : F.IsKappaComplete κ) (hG : G.IsKappaComplete κ) :
    (fubiniProd F G).IsKappaComplete κ := by
  rw [_root_.Filter.isKappaComplete_iff] at hF hG ⊢
  intro ι hι A hA
  rw [mem_fubiniProd_iff]
  have hslice : ∀ i, {x : α | {y : β | (x, y) ∈ A i} ∈ G} ∈ F := fun i ↦
    mem_fubiniProd_iff.mp (hA i)
  refine mem_of_superset (hF hι _ hslice) fun x hx ↦ ?_
  have hxG : ∀ i, {y : β | (x, y) ∈ A i} ∈ G := fun i ↦ Set.mem_iInter.mp hx i
  refine mem_of_superset (hG hι _ hxG) fun y hy ↦ ?_
  exact Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mp hy i

/-- Typeclass instance propagating `CardinalInterFilter` across `PaperLib.Filter.fubiniProd`. -/
instance instCardinalInterFilterFubiniProd (F : _root_.Filter α) (G : _root_.Filter β)
    [hF : CardinalInterFilter F κ] [hG : CardinalInterFilter G κ] :
    CardinalInterFilter (fubiniProd F G) κ := by
  have hF' : F.IsKappaComplete κ := by rwa [isKappaComplete_iff_cardinalInterFilter]
  have hG' : G.IsKappaComplete κ := by rwa [isKappaComplete_iff_cardinalInterFilter]
  have hFG : (fubiniProd F G).IsKappaComplete κ := IsKappaComplete.fubiniProd hF' hG'
  exact IsKappaComplete.cardinalInterFilter hFG

end FubiniProdCompleteness

/-- Concrete `[Nontrivial]` positive witness on `ℕ × ℕ`: the strict above-diagonal triangle
`{p : ℕ × ℕ | p.1 < p.2}` belongs to `fubiniProd Filter.atTop Filter.atTop`. -/
theorem lt_mem_fubiniProd_atTop_nat :
    {p : ℕ × ℕ | p.1 < p.2} ∈
      fubiniProd (_root_.Filter.atTop : _root_.Filter ℕ) _root_.Filter.atTop := by
  rw [mem_fubiniProd_iff]
  exact Eventually.of_forall fun m ↦ Ioi_mem_atTop m

/-- Concrete `[Nontrivial]` negative witness on `ℕ × ℕ`: the strict below-diagonal triangle
`{p : ℕ × ℕ | p.2 < p.1}` does not belong to `fubiniProd Filter.atTop Filter.atTop`. -/
theorem not_gt_mem_fubiniProd_atTop_nat :
    {p : ℕ × ℕ | p.2 < p.1} ∉
      fubiniProd (_root_.Filter.atTop : _root_.Filter ℕ) _root_.Filter.atTop := by
  rw [mem_fubiniProd_iff]
  intro hmem
  obtain ⟨m, hm⟩ := _root_.Filter.nonempty_of_mem hmem
  obtain ⟨N, hN⟩ := mem_atTop_sets.mp hm
  have hbad : max N m < m := hN (max N m) (le_max_left N m)
  omega

/-! ### 4. Normal Nonprincipal Ultrafilters on Cardinals -/

/-- No nonprincipal filter on `ℕ` is normal, witnessed by the cofinite family
`X b := {n : ℕ | b + 2 ≤ n}` whose diagonal intersection equals `{0}`. -/
theorem not_isNormal_of_isNonprincipal_nat {F : _root_.Filter ℕ} (hnp : F.IsNonprincipal) :
    ¬ F.IsNormal := by
  intro hnorm
  have : F.NeBot := hnorm.neBot
  let X : ℕ → Set ℕ := fun b ↦ {n : ℕ | b + 2 ≤ n}
  have hX : ∀ b : ℕ, X b ∈ F := fun b ↦ by
    refine IsNonprincipal.le_cofinite hnp (mem_cofinite.mpr ?_)
    exact (Set.finite_lt_nat (b + 2)).subset fun n hn ↦ Set.mem_ofPred_eq.mpr (not_le.mp hn)
  have hdiag : Set.diagInter X = {0} := by
    ext n
    rw [Set.mem_diagInter_iff, Set.mem_singleton_iff]
    rcases n with _ | m
    · simp
    · simp only [Nat.succ_ne_zero, iff_false]
      intro hall
      have hbad : m + 2 ≤ m + 1 := hall m (Nat.lt_succ_self m)
      omega
  exact hnp.not_singleton_mem 0 (hdiag ▸ hnorm.diagInter_mem hX)

end Filter

namespace Ultrafilter

/-- Coercing `Ultrafilter.fubiniProd` to `Filter` coincides with `PaperLib.Filter.fubiniProd`. -/
@[simp, grind =]
theorem coe_fubiniProd_eq_filter_fubiniProd {α β : Type*}
    (U : _root_.Ultrafilter α) (W : _root_.Ultrafilter β) :
    ((U.fubiniProd W : _root_.Ultrafilter (α × β)) : _root_.Filter (α × β)) =
      PaperLib.Filter.fubiniProd (U : _root_.Filter α) (W : _root_.Filter β) :=
  (U.coe_fubiniProd W).trans (PaperLib.Filter.fubiniProd_def _ _).symm

/-- No nonprincipal ultrafilter on `ℕ` is normal. -/
theorem not_isNormal_of_isNonprincipal_nat (U : _root_.Ultrafilter ℕ)
    (hnp : (U : _root_.Filter ℕ).IsNonprincipal) : ¬ (U : _root_.Filter ℕ).IsNormal :=
  PaperLib.Filter.not_isNormal_of_isNonprincipal_nat hnp

private lemma natCast_lt_ord_aleph0 (n : ℕ) : (n : Ordinal.{u}) < (ℵ₀ : Cardinal.{u}).ord := by
  rw [_root_.Cardinal.ord_aleph0]
  exact Ordinal.natCast_lt_omega0 n

private lemma lt_omega0_of_aleph0_ord_toType (x : (ℵ₀ : Cardinal.{u}).ord.ToType) :
    (Ordinal.ToType.mk.symm x).1 < Ordinal.omega0.{u} :=
  (Set.mem_Iio.mp (Ordinal.ToType.mk.symm x).2).trans_eq _root_.Cardinal.ord_aleph0

private noncomputable def natOrderIsoAleph0OrdToType : ℕ ≃o (ℵ₀ : Cardinal.{u}).ord.ToType where
  toFun n := Ordinal.ToType.mk ⟨(n : Ordinal.{u}), Set.mem_Iio.mpr (natCast_lt_ord_aleph0 n)⟩
  invFun x := (Ordinal.lt_omega0.mp (lt_omega0_of_aleph0_ord_toType x)).choose
  left_inv n := by
    rw [← Nat.cast_inj (R := Ordinal.{u})]
    let z : (ℵ₀ : Cardinal.{u}).ord.ToType :=
      Ordinal.ToType.mk ⟨(n : Ordinal.{u}), Set.mem_Iio.mpr (natCast_lt_ord_aleph0 n)⟩
    have hspec := (Ordinal.lt_omega0.mp (lt_omega0_of_aleph0_ord_toType z)).choose_spec
    rw [← hspec]
    simp [z]
  right_inv x := by
    apply Ordinal.ToType.mk.symm.injective
    apply Subtype.ext
    have hspec := (Ordinal.lt_omega0.mp (lt_omega0_of_aleph0_ord_toType x)).choose_spec
    simpa using hspec.symm
  map_rel_iff' := by
    intro n₁ n₂
    change Ordinal.ToType.mk _ ≤ Ordinal.ToType.mk _ ↔ n₁ ≤ n₂
    rw [Ordinal.ToType.mk.le_iff_le, Subtype.mk_le_mk, Nat.cast_le]

/-- Every normal nonprincipal ultrafilter on `κ.ord.ToType` forces `κ` to be uncountable
(`ℵ₀ < κ`). -/
theorem aleph0_lt_of_isNormal_of_isNonprincipal {κ : Cardinal.{u}}
    {U : _root_.Ultrafilter κ.ord.ToType} (hnorm : (U : _root_.Filter κ.ord.ToType).IsNormal)
    (hnp : (U : _root_.Filter κ.ord.ToType).IsNonprincipal) : ℵ₀ < κ := by
  by_contra! hle
  rcases hle.lt_or_eq with hlt | rfl
  · have hfin : Finite κ.ord.ToType :=
      _root_.Cardinal.lt_aleph0_iff_finite.mp ((_root_.Cardinal.mk_ord_toType κ).trans_lt hlt)
    exact PaperLib.Filter.not_isNonprincipal_of_finite (U : _root_.Filter κ.ord.ToType) hnp
  · let e : (ℵ₀ : Cardinal.{u}).ord.ToType ≃o ℕ := natOrderIsoAleph0OrdToType.{u}.symm
    have hnorm_nat : ((U.map e : _root_.Ultrafilter ℕ) : _root_.Filter ℕ).IsNormal := by
      rw [_root_.Ultrafilter.coe_map]
      exact (e.isNormal_map_iff).mpr hnorm
    have hnp_nat : ((U.map e : _root_.Ultrafilter ℕ) : _root_.Filter ℕ).IsNonprincipal := by
      rw [_root_.Ultrafilter.coe_map]
      exact hnp.map_of_injective e.injective
    exact not_isNormal_of_isNonprincipal_nat (U.map e) hnp_nat hnorm_nat

private noncomputable def iioToTypeEquiv {o : Ordinal.{u}} (b : o.ToType) :
    Set.Iio b ≃ (Ordinal.ToType.mk.symm b).1.ToType where
  toFun x := Ordinal.ToType.mk
    ⟨(Ordinal.ToType.mk.symm x.1).1,
      Set.mem_Iio.mpr ((Ordinal.ToType.mk.symm.lt_iff_lt).mpr (Set.mem_Iio.mp x.2))⟩
  invFun y :=
    let hy : (Ordinal.ToType.mk.symm y).1 < (Ordinal.ToType.mk.symm b).1 :=
      Set.mem_Iio.mp (Ordinal.ToType.mk.symm y).2
    let hb : (Ordinal.ToType.mk.symm b).1 < o :=
      Set.mem_Iio.mp (Ordinal.ToType.mk.symm b).2
    ⟨Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm y).1, Set.mem_Iio.mpr (hy.trans hb)⟩,
      Set.mem_Iio.mpr <| by
        rw [← Ordinal.ToType.mk.symm.lt_iff_lt, OrderIso.symm_apply_apply, Subtype.mk_lt_mk]
        exact hy⟩
  left_inv x := by
    apply Subtype.ext
    apply Ordinal.ToType.mk.symm.injective
    apply Subtype.ext
    simp
  right_inv y := by
    apply Ordinal.ToType.mk.symm.injective
    apply Subtype.ext
    simp

/-- If `κ.ord.ToType` carries a normal, uniform, nonprincipal ultrafilter `U`, then
`Order.cof κ.ord.ToType = κ`. -/
theorem cof_ord_toType_eq_of_isNormal_of_isUniform {κ : Cardinal.{u}}
    {U : _root_.Ultrafilter κ.ord.ToType} (hnorm : (U : _root_.Filter κ.ord.ToType).IsNormal)
    (hunif : PaperLib.Filter.IsUniform (U : _root_.Filter κ.ord.ToType))
    (hnp : (U : _root_.Filter κ.ord.ToType).IsNonprincipal) :
    Order.cof κ.ord.ToType = κ := by
  have hω : ℵ₀ < κ := aleph0_lt_of_isNormal_of_isNonprincipal hnorm hnp
  refine le_antisymm
    ((Order.cof_le_cardinalMk κ.ord.ToType).trans_eq (_root_.Cardinal.mk_ord_toType κ)) ?_
  by_contra! hcof_lt
  obtain ⟨C, hC_cof, hC_card⟩ := Order.exists_cof_eq κ.ord.ToType
  have hC_lt : #C < κ := hC_card.trans_lt hcof_lt
  have ho₀ : (#C).ord < κ.ord := _root_.Cardinal.ord_lt_ord.mpr hC_lt
  let b₀ : κ.ord.ToType := Ordinal.ToType.mk ⟨(#C).ord, Set.mem_Iio.mpr ho₀⟩
  have hb₀_card : #(Set.Iio b₀) = #C := by
    rw [_root_.Cardinal.mk_congr (iioToTypeEquiv b₀), _root_.Cardinal.mk_toType]
    simp [b₀, _root_.Cardinal.card_ord]
  obtain ⟨φ⟩ := _root_.Cardinal.eq.mp hb₀_card.symm
  classical
  have hex : ∀ x : κ.ord.ToType, ∃ c : C, x ≤ c.1 := fun x ↦ by
    obtain ⟨c, hcC, hxc⟩ := hC_cof x
    exact ⟨⟨c, hcC⟩, hxc⟩
  let cOf : κ.ord.ToType → C := fun x ↦ (hex x).choose
  have hcOf : ∀ x : κ.ord.ToType, x ≤ (cOf x).1 := fun x ↦ (hex x).choose_spec
  let g : κ.ord.ToType → κ.ord.ToType := fun x ↦ (φ (cOf x)).1
  have hg_reg : Set.IsRegressiveOn g (Set.Ioi b₀) :=
    Set.isRegressiveOn_iff.mpr fun x hx ↦ (φ (cOf x)).2.trans hx
  have hIoi_b₀ : Set.Ioi b₀ ∈ U := hunif.Ioi_mem_ord_toType hω.le b₀
  obtain ⟨y, hy_mem⟩ := U.exists_mem_of_isNormal hnorm hIoi_b₀ hg_reg
  obtain ⟨x₁, -, hx₁_eq⟩ := U.nonempty_of_mem hy_mem
  let c₀ : C := cOf x₁
  have hsub : {x ∈ Set.Ioi b₀ | g x = y} ⊆ Set.Iic c₀.1 := by
    rintro x ⟨-, hgx⟩
    have hφ : φ (cOf x) = φ c₀ := Subtype.ext (hgx.trans hx₁_eq.symm)
    rw [← congrArg Subtype.val (φ.injective hφ)]
    exact hcOf x
  have hIic_mem : Set.Iic c₀.1 ∈ (U : _root_.Filter κ.ord.ToType) :=
    _root_.Filter.mem_of_superset hy_mem hsub
  have hIoi_mem : Set.Ioi c₀.1 ∈ (U : _root_.Filter κ.ord.ToType) :=
    hunif.Ioi_mem_ord_toType hω.le c₀.1
  have hempty : Set.Iic c₀.1 ∩ Set.Ioi c₀.1 = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false,
      not_and]
    exact fun hle hlt ↦ hle.not_gt hlt
  exact U.empty_notMem (hempty ▸ _root_.Filter.inter_mem hIic_mem hIoi_mem)

/-- For any normal nonprincipal ultrafilter `U` on `κ.ord.ToType`, $\kappa$-completeness is
equivalent to uniformity. -/
theorem isKappaComplete_iff_isUniform_of_isNormal {κ : Cardinal.{u}}
    {U : _root_.Ultrafilter κ.ord.ToType} (hnorm : (U : _root_.Filter κ.ord.ToType).IsNormal)
    (hnp : (U : _root_.Filter κ.ord.ToType).IsNonprincipal) :
    (U : _root_.Filter κ.ord.ToType).IsKappaComplete κ ↔
      PaperLib.Filter.IsUniform (U : _root_.Filter κ.ord.ToType) := by
  refine ⟨fun hcomp ↦ ?_, fun hunif ↦ ?_⟩
  · have hcomp' : (U : _root_.Filter κ.ord.ToType).IsKappaComplete #κ.ord.ToType := by
      rwa [_root_.Cardinal.mk_ord_toType]
    exact PaperLib.Filter.IsKappaComplete.isUniform hcomp' hnp
  · have hω : ℵ₀ < κ := aleph0_lt_of_isNormal_of_isNonprincipal hnorm hnp
    have hcof : Order.cof κ.ord.ToType = κ :=
      cof_ord_toType_eq_of_isNormal_of_isUniform hnorm hunif hnp
    have hCI : CardinalInterFilter (U : _root_.Filter κ.ord.ToType) (Order.cof κ.ord.ToType) :=
      hnorm.cardinalInterFilter_of_forall_Ioi_mem (hunif.Ioi_mem_ord_toType hω.le)
    rw [hcof] at hCI
    rwa [PaperLib.Filter.isKappaComplete_iff_cardinalInterFilter]

/-- Every normal uniform ultrafilter on `κ.ord.ToType` is a fine normal filter. -/
theorem isFineNormal_of_isNormal_of_isUniform {κ : Cardinal.{u}}
    {U : _root_.Ultrafilter κ.ord.ToType} (hnorm : (U : _root_.Filter κ.ord.ToType).IsNormal)
    (hunif : PaperLib.Filter.IsUniform (U : _root_.Filter κ.ord.ToType)) :
    (U : _root_.Filter κ.ord.ToType).IsFineNormal :=
  _root_.Filter.isFineNormal_iff.mpr ⟨hnorm, hunif.Ici_mem_ord_toType⟩

/-- **Jech Lemma 10.19**: every club subset `C` of `κ.ord.ToType` belongs to any normal, uniform,
nonprincipal ultrafilter `U` on `κ.ord.ToType`. -/
theorem isClub_mem_of_isNormal_of_isUniform {κ : Cardinal.{u}}
    {U : _root_.Ultrafilter κ.ord.ToType} (hnorm : (U : _root_.Filter κ.ord.ToType).IsNormal)
    (hunif : PaperLib.Filter.IsUniform (U : _root_.Filter κ.ord.ToType))
    (hnp : (U : _root_.Filter κ.ord.ToType).IsNonprincipal)
    {C : Set κ.ord.ToType} (hC : IsClub C) : C ∈ U := by
  have hω : ℵ₀ < κ := aleph0_lt_of_isNormal_of_isNonprincipal hnorm hnp
  have : Nonempty κ.ord.ToType :=
    _root_.Cardinal.nonempty_ord_toType (_root_.Cardinal.aleph0_pos.trans hω).ne'
  by_contra hCnot
  obtain ⟨c₀, hc₀⟩ := hC.nonempty
  have hCcompl : Cᶜ ∈ (U : _root_.Filter κ.ord.ToType) :=
    _root_.Ultrafilter.mem_coe.mpr (_root_.Ultrafilter.compl_mem_iff_notMem.mpr hCnot)
  let S : Set κ.ord.ToType := Cᶜ ∩ Set.Ioi c₀
  have hS : S ∈ U := _root_.Filter.inter_mem hCcompl (hunif.Ioi_mem_ord_toType hω.le c₀)
  have hub_ne : ∀ x ∈ S, (upperBounds (C ∩ Set.Iio x)).Nonempty :=
    fun x _ ↦ ⟨x, fun _ hy ↦ hy.2.le⟩
  classical
  let g : κ.ord.ToType → κ.ord.ToType := fun x ↦
    if hx : x ∈ S then
      WellFounded.min wellFounded_lt (upperBounds (C ∩ Set.Iio x)) (hub_ne x hx)
    else x
  have hg_lub : ∀ x (hx : x ∈ S), IsLUB (C ∩ Set.Iio x) (g x) := fun x hx ↦ by
    simp only [g, hx, ↓reduceDIte]
    refine ⟨WellFounded.min_mem wellFounded_lt _ (hub_ne x hx), fun v hv ↦ not_lt.mp ?_⟩
    exact WellFounded.not_lt_min wellFounded_lt _ hv
  have hg_reg : Set.IsRegressiveOn g S := Set.isRegressiveOn_iff.mpr fun x hx ↦ by
    have hlub := hg_lub x hx
    have hgx_le : g x ≤ x := hlub.2 fun _ hy ↦ hy.2.le
    have hgx_mem : g x ∈ C := hC.dirSupClosed Set.inter_subset_left
      ⟨c₀, hc₀, hx.2⟩ (.of_linearOrder _) hlub
    exact lt_of_le_of_ne hgx_le fun hEq ↦ hx.1 (hEq ▸ hgx_mem)
  obtain ⟨y₀, hy₀_mem⟩ := U.exists_mem_of_isNormal hnorm hS hg_reg
  obtain ⟨z, hz⟩ := U.nonempty_of_mem (hunif.Ioi_mem_ord_toType hω.le y₀)
  obtain ⟨c₁, hc₁C, hzc₁⟩ := hC.2 z
  have hy₀_lt_c₁ : y₀ < c₁ := hz.trans_le hzc₁
  obtain ⟨x, ⟨hxS, hgx_eq⟩, hxc₁⟩ :=
    U.nonempty_of_mem (_root_.Filter.inter_mem hy₀_mem (hunif.Ioi_mem_ord_toType hω.le c₁))
  have hc₁_le : c₁ ≤ g x := (hg_lub x hxS).1 ⟨hc₁C, hxc₁⟩
  exact (hc₁_le.trans_eq hgx_eq).not_gt hy₀_lt_c₁

/-- Every normal, uniform, nonprincipal ultrafilter `U` on `κ.ord.ToType` refines the club filter
`Order.clubFilter κ.ord.ToType hα`. -/
theorem le_clubFilter_of_isNormal_of_isUniform {κ : Cardinal.{u}}
    {U : _root_.Ultrafilter κ.ord.ToType} (hnorm : (U : _root_.Filter κ.ord.ToType).IsNormal)
    (hunif : PaperLib.Filter.IsUniform (U : _root_.Filter κ.ord.ToType))
    (hnp : (U : _root_.Filter κ.ord.ToType).IsNonprincipal) (hα : Order.cof κ.ord.ToType ≠ ℵ₀) :
    (U : _root_.Filter κ.ord.ToType) ≤ Order.clubFilter κ.ord.ToType hα := by
  intro S hS
  obtain ⟨C, hCS, hC⟩ := Order.mem_clubFilter_iff.mp hS
  exact _root_.Filter.mem_of_superset (isClub_mem_of_isNormal_of_isUniform hnorm hunif hnp hC) hCS

/-- Every member `A ∈ U` of a normal, uniform, nonprincipal ultrafilter `U` on `κ.ord.ToType` is
stationary in `κ.ord.ToType`. -/
theorem isStationary_of_mem_of_isNormal_of_isUniform {κ : Cardinal.{u}}
    {U : _root_.Ultrafilter κ.ord.ToType} (hnorm : (U : _root_.Filter κ.ord.ToType).IsNormal)
    (hunif : PaperLib.Filter.IsUniform (U : _root_.Filter κ.ord.ToType))
    (hnp : (U : _root_.Filter κ.ord.ToType).IsNonprincipal) {A : Set κ.ord.ToType} (hA : A ∈ U) :
    IsStationary A :=
  fun _ hC ↦ U.nonempty_of_mem
    (_root_.Filter.inter_mem hA (isClub_mem_of_isNormal_of_isUniform hnorm hunif hnp hC))

/-- If `κ.ord.ToType` carries a normal, $\kappa$-complete, nonprincipal ultrafilter, then `κ` is
measurable. -/
theorem isMeasurable_of_isNormal_of_isKappaComplete {κ : Cardinal.{u}}
    {U : _root_.Ultrafilter κ.ord.ToType} (hnorm : (U : _root_.Filter κ.ord.ToType).IsNormal)
    (hcomp : (U : _root_.Filter κ.ord.ToType).IsKappaComplete κ)
    (hnp : (U : _root_.Filter κ.ord.ToType).IsNonprincipal) : κ.IsMeasurable :=
  _root_.Cardinal.isMeasurable_iff.mpr
    ⟨aleph0_lt_of_isNormal_of_isNonprincipal hnorm hnp, U, hcomp, hnp⟩

/-- If `κ.ord.ToType` carries a normal, uniform, nonprincipal ultrafilter, then `κ` is
measurable. -/
theorem isMeasurable_of_isNormal_of_isUniform {κ : Cardinal.{u}}
    {U : _root_.Ultrafilter κ.ord.ToType} (hnorm : (U : _root_.Filter κ.ord.ToType).IsNormal)
    (hunif : PaperLib.Filter.IsUniform (U : _root_.Filter κ.ord.ToType))
    (hnp : (U : _root_.Filter κ.ord.ToType).IsNonprincipal) : κ.IsMeasurable :=
  isMeasurable_of_isNormal_of_isKappaComplete hnorm
    ((isKappaComplete_iff_isUniform_of_isNormal hnorm hnp).mpr hunif) hnp

/-- Hypothesis-sharpness witness for nonprincipality in
`PaperLib.Ultrafilter.isMeasurable_of_isNormal_of_isKappaComplete` and
`PaperLib.Ultrafilter.isMeasurable_of_isNormal_of_isUniform`: at `κ = 1`, `κ.ord.ToType` carries a
principal ultrafilter that is simultaneously normal, `1`-complete, and uniform, while `1` is not
measurable. -/
theorem exists_isNormal_isUniform_not_isMeasurable_one :
    (∃ U : _root_.Ultrafilter (1 : Cardinal.{u}).ord.ToType,
      (U : _root_.Filter (1 : Cardinal.{u}).ord.ToType).IsNormal ∧
        (U : _root_.Filter (1 : Cardinal.{u}).ord.ToType).IsKappaComplete 1 ∧
        PaperLib.Filter.IsUniform (U : _root_.Filter (1 : Cardinal.{u}).ord.ToType)) ∧
      ¬ _root_.Cardinal.IsMeasurable (1 : Cardinal.{u}) := by
  obtain ⟨x₀⟩ : Nonempty (1 : Cardinal.{u}).ord.ToType :=
    _root_.Cardinal.nonempty_ord_toType one_ne_zero
  refine ⟨⟨pure x₀, ?_, ?_, ?_⟩, fun h ↦ ?_⟩
  · rw [_root_.Ultrafilter.coe_pure]
    exact _root_.Filter.isNormal_pure x₀
  · rw [_root_.Ultrafilter.coe_pure]
    exact PaperLib.Filter.isKappaComplete_pure 1 x₀
  · rw [_root_.Ultrafilter.coe_pure, PaperLib.Filter.isUniform_iff]
    intro S hS
    rw [_root_.Cardinal.mk_ord_toType, _root_.Cardinal.lt_one_iff, _root_.Cardinal.mk_eq_zero_iff,
      Set.isEmpty_coe_sort] at hS
    simp [hS]
  · exact (_root_.Cardinal.one_lt_aleph0.trans h.aleph0_lt).false

end Ultrafilter

/-! ### 5. Scott's Normal Ultrafilter Theorem -/

namespace Filter

open _root_.Filter

/-- Pointwise strict inequality modulo a proper countably complete filter `F` on `X` is
well-founded whenever `<` is well-founded on `α`. -/
theorem wellFounded_ltMod {α X : Type*} [LT α] [WellFoundedLT α] (F : _root_.Filter X) [F.NeBot]
    [CountableInterFilter F] :
    WellFounded (fun g f : X → α ↦ {x : X | g x < f x} ∈ F) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_⟩
  have hinter : (⋂ n : ℕ, {x : X | c (n + 1) x < c n x}) ∈ F :=
    countable_iInter_mem.mpr hc
  obtain ⟨x₀, hx₀⟩ := nonempty_of_mem hinter
  exact (wellFounded_iff_isEmpty_descending_chain.mp (wellFounded_lt (α := α))).false
    ⟨fun n ↦ c n x₀, fun n ↦ Set.mem_iInter.mp hx₀ n⟩

end Filter

namespace Cardinal

/-- **Scott's Normal Ultrafilter Theorem** (Jech, *Set Theory*, Theorem 10.20): every measurable
cardinal `κ` carries an ultrafilter `U` on `κ.ord.ToType` that is normal, $\kappa$-complete, and
nonprincipal. -/
theorem IsMeasurable.exists_isNormal_ultrafilter {κ : _root_.Cardinal.{u}} (hκ : κ.IsMeasurable) :
    ∃ U : _root_.Ultrafilter κ.ord.ToType,
      (U : _root_.Filter κ.ord.ToType).IsNormal ∧
        (U : _root_.Filter κ.ord.ToType).IsKappaComplete κ ∧
        (U : _root_.Filter κ.ord.ToType).IsNonprincipal := by
  obtain ⟨hω, D, hDcomp, hDnp⟩ := _root_.Cardinal.isMeasurable_iff.mp hκ
  have : CountableInterFilter (D : _root_.Filter κ.ord.ToType) :=
    PaperLib.Filter.IsKappaComplete.countableInterFilter hDcomp hω
  let ltModD (g f : κ.ord.ToType → κ.ord.ToType) : Prop :=
    {x : κ.ord.ToType | g x < f x} ∈ D
  have hwf : WellFounded ltModD :=
    PaperLib.Filter.wellFounded_ltMod (D : _root_.Filter κ.ord.ToType)
  let nonConst : Set (κ.ord.ToType → κ.ord.ToType) :=
    {f | ∀ c : κ.ord.ToType, {x : κ.ord.ToType | f x = c} ∉ D}
  have hid : (id : κ.ord.ToType → κ.ord.ToType) ∈ nonConst := fun c hmem ↦
    hDnp.not_singleton_mem c
      (_root_.Ultrafilter.mem_coe.mpr
        (by simpa only [id_eq, Set.ofPred_eq_eq_singleton] using hmem))
  let f₀ : κ.ord.ToType → κ.ord.ToType := hwf.min nonConst ⟨id, hid⟩
  have hf₀_mem : f₀ ∈ nonConst := hwf.min_mem nonConst ⟨id, hid⟩
  let U : _root_.Ultrafilter κ.ord.ToType := D.map f₀
  refine ⟨U, ?_, ?_, ?_⟩
  · rw [_root_.Ultrafilter.isNormal_iff]
    intro A hA h hh
    have hlt : ltModD (h ∘ f₀) f₀ :=
      _root_.Filter.mem_of_superset (_root_.Ultrafilter.mem_map.mp hA) fun x hx ↦
        Set.isRegressiveOn_iff.mp hh (f₀ x) hx
    have hnot : ¬ ∀ c : κ.ord.ToType, {x : κ.ord.ToType | h (f₀ x) = c} ∉ D :=
      fun hmem ↦ hwf.not_lt_min nonConst hmem hlt
    push Not at hnot
    obtain ⟨c, hc⟩ := hnot
    have hcU : {y : κ.ord.ToType | h y = c} ∈ U := hc
    exact ⟨c, _root_.Filter.inter_mem hA hcU⟩
  · rw [_root_.Ultrafilter.coe_map]
    exact PaperLib.Filter.IsKappaComplete.map hDcomp f₀
  · rw [_root_.Filter.isNonprincipal_iff]
    intro c
    rw [_root_.Ultrafilter.mem_coe, _root_.Ultrafilter.compl_mem_iff_notMem,
      _root_.Ultrafilter.mem_map]
    exact hf₀_mem c

/-- A cardinal `κ` is measurable if and only if `κ.ord.ToType` carries a normal, $\kappa$-complete,
nonprincipal ultrafilter. -/
theorem isMeasurable_iff_exists_isNormal_isKappaComplete {κ : _root_.Cardinal.{u}} :
    κ.IsMeasurable ↔
      ∃ U : _root_.Ultrafilter κ.ord.ToType,
        (U : _root_.Filter κ.ord.ToType).IsNormal ∧
          (U : _root_.Filter κ.ord.ToType).IsKappaComplete κ ∧
          (U : _root_.Filter κ.ord.ToType).IsNonprincipal :=
  ⟨IsMeasurable.exists_isNormal_ultrafilter,
    fun ⟨_, hnorm, hcomp, hnp⟩ ↦
      PaperLib.Ultrafilter.isMeasurable_of_isNormal_of_isKappaComplete hnorm hcomp hnp⟩

/-- A cardinal `κ` is measurable if and only if `κ.ord.ToType` carries a normal, uniform,
nonprincipal ultrafilter. -/
theorem isMeasurable_iff_exists_isNormal_isUniform {κ : _root_.Cardinal.{u}} :
    κ.IsMeasurable ↔
      ∃ U : _root_.Ultrafilter κ.ord.ToType,
        (U : _root_.Filter κ.ord.ToType).IsNormal ∧
          PaperLib.Filter.IsUniform (U : _root_.Filter κ.ord.ToType) ∧
          (U : _root_.Filter κ.ord.ToType).IsNonprincipal := by
  rw [isMeasurable_iff_exists_isNormal_isKappaComplete]
  refine exists_congr fun U ↦ and_congr_right fun hnorm ↦ ?_
  exact ⟨fun ⟨hcomp, hnp⟩ ↦
      ⟨(PaperLib.Ultrafilter.isKappaComplete_iff_isUniform_of_isNormal hnorm hnp).mp hcomp, hnp⟩,
    fun ⟨hunif, hnp⟩ ↦
      ⟨(PaperLib.Ultrafilter.isKappaComplete_iff_isUniform_of_isNormal hnorm hnp).mpr hunif, hnp⟩⟩

end Cardinal

end PaperLib
