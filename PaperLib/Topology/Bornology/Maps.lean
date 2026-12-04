module

public import PaperLib.Topology.Bornology.Base
public import PaperLib.Topology.Bornology.Order

/-!
# Cobounded Maps, Inducing--Proper Factorization, and Bornological Quotients

This module develops the morphism theory of bornological spaces:
- **Cobounded maps** (`Bornology.IsCoboundedMap`): maps pulling bounded sets back to bounded sets,
  with base criteria, fiber bounds, left-cancellation, and antilipschitz/proper bridges.
- **Inducing--proper factorization and embeddings** (`Bornology.IsInducing`,
  `Bornology.IsEmbedding`): inducing maps coincide with locally bounded cobounded maps.
- **Bornological quotient maps** (`Bornology.IsQuotientMap`): surjective maps coinducing the
  codomain bornology, characterized by bounded-image lifting and universal descent.
- **Witnesses on `ℝ`**: `x ↦ x ^ 2`, `x ↦ x / (1 + |x|)`, `x ↦ (x, 0)`, `Prod.fst`, and
  `id : (ℝ, ⊥) → ℝ`.

## Main declarations

- `Bornology.IsCoboundedMap`, `Bornology.isCoboundedMap_iff_isBounded_preimage`,
  `Bornology.isCoboundedMap_iff_induced_le`, `Bornology.IsCoboundedMap.of_comp`: cobounded maps,
  preimage/order characterizations, and left-cancellation.
- `Bornology.IsInducing`, `Bornology.IsEmbedding`,
  `Bornology.isInducing_iff_comap_le_and_isCoboundedMap`,
  `LocallyBoundedMap.isInducing_iff_isCoboundedMap`: bornologically inducing maps, embeddings, and
  inducing--proper factorization.
- `Bornology.IsQuotientMap`, `Bornology.IsQuotientMap.isBounded_iff`,
  `Bornology.IsQuotientMap.comap_cobounded_le_iff`,
  `Bornology.isQuotientMap_of_surjective_forall_comap_le`: bornological quotient maps and descent.
- `Bornology.isInducing_sq_real`, `Bornology.not_isEmbedding_sq_real`,
  `Bornology.not_isCoboundedMap_div_one_add_abs_real`, `Bornology.isEmbedding_prodMk_zero_real`,
  `Bornology.isQuotientMap_fst_real`, `Bornology.not_isCoboundedMap_id_bot_real`,
  `Bornology.not_isQuotientMap_id_bot_real`: separation witnesses on Euclidean and discrete `ℝ`.
-/

@[expose] public section

open Filter Function Set

namespace Bornology

/-! ### Definitions of cobounded, inducing, embedding, and quotient maps -/

section Defs

/-- A function `f : α → β` between bornological spaces is *cobounded* (or *bornologically proper*)
if `f` tends to `cobounded β` along `cobounded α`. -/
def IsCoboundedMap {α β : Type*} [Bornology α] [Bornology β] (f : α → β) : Prop :=
  Tendsto f (cobounded α) (cobounded β)

/-- `Bornology.IsCoboundedMap f` is equivalent to `Tendsto f (cobounded α) (cobounded β)`. -/
@[simp, grind =]
theorem isCoboundedMap_iff_tendsto {α β : Type*} [Bornology α] [Bornology β] {f : α → β} :
    IsCoboundedMap f ↔ Tendsto f (cobounded α) (cobounded β) := Iff.rfl

/-- Filter-pullback characterization of `Bornology.IsCoboundedMap`. -/
theorem isCoboundedMap_iff_comap_le {α β : Type*} [Bornology α] [Bornology β] {f : α → β} :
    IsCoboundedMap f ↔ cobounded α ≤ (cobounded β).comap f :=
  tendsto_iff_comap

/-- A function `f : α → β` between bornological spaces is *bornologically inducing* if the ambient
bornology on `α` equals the pullback bornology `Bornology.induced f`. -/
structure IsInducing {α β : Type*} [bα : Bornology α] [Bornology β] (f : α → β) : Prop where
  /-- The ambient bornology on the domain equals `Bornology.induced f`. -/
  eq_induced : bα = Bornology.induced f

/-- Unfolding characterization of `Bornology.IsInducing`. -/
theorem isInducing_iff {α β : Type*} [Bornology α] [Bornology β] {f : α → β} :
    IsInducing f ↔ ‹Bornology α› = Bornology.induced f :=
  ⟨fun h ↦ h.eq_induced, fun h ↦ ⟨h⟩⟩

/-- Along a bornologically inducing map `f : α → β`, `cobounded α = (cobounded β).comap f`. -/
theorem IsInducing.cobounded_eq {α β : Type*} [Bornology α] [Bornology β] {f : α → β}
    (hf : IsInducing f) : cobounded α = (cobounded β).comap f :=
  congrArg (@cobounded α) hf.eq_induced

/-- Filter characterization of `Bornology.IsInducing` via equality of cobounded filters. -/
theorem isInducing_iff_cobounded_eq {α β : Type*} [Bornology α] [Bornology β] {f : α → β} :
    IsInducing f ↔ cobounded α = (cobounded β).comap f :=
  ⟨IsInducing.cobounded_eq, fun h ↦ ⟨Bornology.ext _ _ h⟩⟩

/-- A function `f : α → β` is a *bornological embedding* if it is inducing and injective. -/
structure IsEmbedding {α β : Type*} [Bornology α] [Bornology β] (f : α → β) : Prop
    extends IsInducing f where
  /-- A bornological embedding is injective. -/
  injective : Injective f

/-- Characterization of `Bornology.IsEmbedding` as `Bornology.IsInducing` and injectivity. -/
theorem isEmbedding_iff {α β : Type*} [Bornology α] [Bornology β] {f : α → β} :
    IsEmbedding f ↔ IsInducing f ∧ Injective f :=
  ⟨fun h ↦ ⟨h.toIsInducing, h.injective⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Every bornological embedding is bornologically inducing. -/
protected theorem IsEmbedding.isInducing {α β : Type*} [Bornology α] [Bornology β] {f : α → β}
    (hf : IsEmbedding f) : IsInducing f :=
  hf.toIsInducing

/-- A function `f : α → β` is a *bornological quotient map* if it is surjective and the ambient
bornology on `β` equals `Bornology.coinduced f`. -/
structure IsQuotientMap {α β : Type*} [Bornology α] [bβ : Bornology β] (f : α → β) : Prop where
  /-- A bornological quotient map is surjective. -/
  surjective : Surjective f
  /-- The ambient bornology on the codomain equals `Bornology.coinduced f`. -/
  eq_coinduced : bβ = Bornology.coinduced f

/-- Unfolding characterization of `Bornology.IsQuotientMap`. -/
theorem isQuotientMap_iff {α β : Type*} [Bornology α] [Bornology β] {f : α → β} :
    IsQuotientMap f ↔ Surjective f ∧ ‹Bornology β› = Bornology.coinduced f :=
  ⟨fun h ↦ ⟨h.surjective, h.eq_coinduced⟩, fun h ↦ ⟨h.1, h.2⟩⟩

end Defs

/-! ### Calculus of cobounded maps and inducing--proper factorization -/

section CoboundedCalculus

variable {α β γ : Type*} [Bornology α] [Bornology β] [Bornology γ]

/-- A function `f : α → β` is cobounded iff preimages of bounded subsets of `β` are bounded. -/
theorem isCoboundedMap_iff_isBounded_preimage {f : α → β} :
    IsCoboundedMap f ↔ ∀ ⦃s : Set β⦄, IsBounded s → IsBounded (f ⁻¹' s) := by
  rw [isCoboundedMap_iff_tendsto, tendsto_def]
  refine ⟨fun hf s hs ↦ isBounded_def.mpr (by simpa only [preimage_compl] using hf sᶜ hs.compl),
    fun h u hu ↦ ?_⟩
  simpa only [isCobounded_def, preimage_compl, compl_compl] using (h (IsCobounded.compl hu)).compl

/-- Preimages of bounded sets along a cobounded map are bounded. -/
theorem IsCoboundedMap.isBounded_preimage {f : α → β} (hf : IsCoboundedMap f) {s : Set β}
    (hs : IsBounded s) : IsBounded (f ⁻¹' s) :=
  isCoboundedMap_iff_isBounded_preimage.mp hf hs

/-- Preimages of cobounded sets along a cobounded map are cobounded. -/
theorem IsCoboundedMap.isCobounded_preimage {f : α → β} (hf : IsCoboundedMap f) {s : Set β}
    (hs : IsCobounded s) : IsCobounded (f ⁻¹' s) :=
  isCobounded_def.mpr (tendsto_def.mp (isCoboundedMap_iff_tendsto.mp hf) s hs)

/-- Refinement-order characterization: `IsCoboundedMap f ↔ Bornology.induced f ≤ ‹Bornology α›`. -/
theorem isCoboundedMap_iff_induced_le {f : α → β} :
    IsCoboundedMap f ↔ Bornology.induced f ≤ ‹Bornology α› :=
  isCoboundedMap_iff_comap_le

/-- Base criterion: for a bornology base `B` on `β`, `IsCoboundedMap f` iff `f ⁻¹' b` is bounded
for every `b ∈ B`. -/
theorem IsBase.isCoboundedMap_iff {B : Set (Set β)} (hB : IsBase B) {f : α → β} :
    IsCoboundedMap f ↔ ∀ b ∈ B, IsBounded (f ⁻¹' b) := by
  rw [isCoboundedMap_iff_isBounded_preimage]
  refine ⟨fun hf b hb ↦ hf (hB.isBounded hb), fun hf s hs ↦ ?_⟩
  obtain ⟨b, hb, hsb⟩ := hB.exists_subset hs
  exact (hf b hb).subset (preimage_mono hsb)

/-- Every cobounded map has bounded point fibers `f ⁻¹' {y}`. -/
theorem IsCoboundedMap.isBounded_preimage_singleton {f : α → β} (hf : IsCoboundedMap f) (y : β) :
    IsBounded (f ⁻¹' {y}) :=
  hf.isBounded_preimage isBounded_singleton

/-- Every cobounded map out of a `DiscreteBornology` has finite point fibers. -/
theorem IsCoboundedMap.finite_preimage_singleton [DiscreteBornology α] {f : α → β}
    (hf : IsCoboundedMap f) (y : β) : (f ⁻¹' {y}).Finite :=
  DiscreteBornology.isBounded_iff_finite.mp (hf.isBounded_preimage_singleton y)

/-- The identity map on any bornological space is cobounded. -/
theorem isCoboundedMap_id : IsCoboundedMap (id : α → α) :=
  isCoboundedMap_iff_tendsto.mpr tendsto_id

/-- Every function out of a `BoundedSpace` is cobounded. -/
theorem IsCoboundedMap.of_boundedSpace [BoundedSpace α] (f : α → β) : IsCoboundedMap f :=
  isCoboundedMap_iff_isBounded_preimage.mpr fun _ _ ↦ IsBounded.all _

/-- Cobounded maps are closed under composition. -/
theorem IsCoboundedMap.comp {f : α → β} {g : β → γ} (hg : IsCoboundedMap g)
    (hf : IsCoboundedMap f) : IsCoboundedMap (g ∘ f) :=
  isCoboundedMap_iff_tendsto.mpr
    ((isCoboundedMap_iff_tendsto.mp hg).comp (isCoboundedMap_iff_tendsto.mp hf))

/-- Left-cancellation for cobounded maps along a locally bounded map `g`. -/
theorem IsCoboundedMap.of_comp {f : α → β} {g : β → γ}
    (hg : (cobounded γ).comap g ≤ cobounded β) (hgf : IsCoboundedMap (g ∘ f)) :
    IsCoboundedMap f := by
  rw [isCoboundedMap_iff_comap_le] at hgf ⊢
  rw [← Filter.comap_comap] at hgf
  exact hgf.trans (Filter.comap_mono hg)

/-- Bundled left-cancellation for cobounded maps along any `LocallyBoundedMapClass` morphism. -/
theorem IsCoboundedMap.of_comp_locallyBounded {G : Type*} [FunLike G β γ]
    [LocallyBoundedMapClass G β γ] {f : α → β} (g : G) (hgf : IsCoboundedMap (g ∘ f)) :
    IsCoboundedMap f :=
  hgf.of_comp (comap_cobounded_le g)

/-- Any cobounded map into a `BoundedSpace` forces its domain to be a `BoundedSpace`. -/
theorem IsCoboundedMap.boundedSpace_of_codomain [BoundedSpace β] {f : α → β}
    (hf : IsCoboundedMap f) : BoundedSpace α :=
  isBounded_univ.mp (by simpa only [preimage_univ] using hf.isBounded_preimage (IsBounded.all univ))

/-- No cobounded map exists from an unbounded bornological space into a `BoundedSpace`. -/
theorem not_exists_isCoboundedMap_of_not_boundedSpace [BoundedSpace β] (hα : ¬ BoundedSpace α) :
    ¬ ∃ f : α → β, IsCoboundedMap f :=
  fun ⟨_, hf⟩ ↦ hα hf.boundedSpace_of_codomain

end CoboundedCalculus

section MetricAndCompactBridges

/-- Every antilipschitz map between pseudometric spaces is cobounded. -/
theorem _root_.AntilipschitzWith.isCoboundedMap {α β : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β] {K : NNReal} {f : α → β} (hf : AntilipschitzWith K f) :
    IsCoboundedMap f :=
  isCoboundedMap_iff_tendsto.mpr hf.tendsto_cobounded

/-- For `Bornology.inCompact`, `IsCoboundedMap f` iff `Tendsto f (cocompact T₁) (cocompact T₂)`. -/
theorem isCoboundedMap_inCompact_iff_tendsto_cocompact {T₁ T₂ : Type*} [TopologicalSpace T₁]
    [TopologicalSpace T₂] {f : T₁ → T₂} :
    @IsCoboundedMap T₁ T₂ (inCompact T₁) (inCompact T₂) f ↔
      Tendsto f (cocompact T₁) (cocompact T₂) :=
  @isCoboundedMap_iff_tendsto T₁ T₂ (inCompact T₁) (inCompact T₂) f

/-- Under `Bornology.inCompact`, `f : T₁ → T₂` is cobounded iff every compact subset of `T₂` pulls
back into a compact subset of `T₁`. -/
theorem isCoboundedMap_inCompact_iff_forall_isCompact_exists_subset {T₁ T₂ : Type*}
    [TopologicalSpace T₁] [TopologicalSpace T₂] {f : T₁ → T₂} :
    @IsCoboundedMap T₁ T₂ (inCompact T₁) (inCompact T₂) f ↔
      ∀ ⦃K : Set T₂⦄, IsCompact K → ∃ L : Set T₁, IsCompact L ∧ f ⁻¹' K ⊆ L := by
  rw [@isCoboundedMap_iff_isBounded_preimage T₁ T₂ (inCompact T₁) (inCompact T₂)]
  refine ⟨fun hf K hK ↦ inCompact.isBounded_iff.mp (hf (inCompact.isBounded_iff.mpr
    ⟨K, hK, Subset.rfl⟩)), fun hf s hs ↦ ?_⟩
  obtain ⟨K, hK, hsK⟩ := inCompact.isBounded_iff.mp hs
  obtain ⟨L, hL, hKL⟩ := hf hK
  exact inCompact.isBounded_iff.mpr ⟨L, hL, (preimage_mono hsK).trans hKL⟩

/-- For continuous `f : T₁ → T₂` into Hausdorff `T₂`, `f` is cobounded under `Bornology.inCompact`
iff `f ⁻¹' K` is compact for every compact `K ⊆ T₂`. -/
theorem isCoboundedMap_inCompact_iff_forall_isCompact_preimage {T₁ T₂ : Type*}
    [TopologicalSpace T₁] [TopologicalSpace T₂] [T2Space T₂] {f : T₁ → T₂} (hf : Continuous f) :
    @IsCoboundedMap T₁ T₂ (inCompact T₁) (inCompact T₂) f ↔
      ∀ ⦃K : Set T₂⦄, IsCompact K → IsCompact (f ⁻¹' K) := by
  rw [isCoboundedMap_inCompact_iff_forall_isCompact_exists_subset]
  refine ⟨fun h K hK ↦ ?_, fun h K hK ↦ ⟨f ⁻¹' K, h hK, Subset.rfl⟩⟩
  obtain ⟨L, hL, hKL⟩ := h hK
  exact hL.of_isClosed_subset (hK.isClosed.preimage hf) hKL

/-- Every topologically proper map `f : T₁ → T₂` is cobounded under `Bornology.inCompact`. -/
theorem _root_.IsProperMap.isCoboundedMap_inCompact {T₁ T₂ : Type*} [TopologicalSpace T₁]
    [TopologicalSpace T₂] {f : T₁ → T₂} (hf : IsProperMap f) :
    @IsCoboundedMap T₁ T₂ (inCompact T₁) (inCompact T₂) f :=
  isCoboundedMap_inCompact_iff_forall_isCompact_exists_subset.mpr fun _ hK ↦
    ⟨_, hf.isCompact_preimage hK, Subset.rfl⟩

end MetricAndCompactBridges

section InducingAndEmbedding

variable {α β γ : Type*}

/-- Any map `f : α → β` is bornologically inducing from `(α, Bornology.induced f)`. -/
protected theorem IsInducing.induced [b : Bornology β] (f : α → β) :
    @IsInducing α β (Bornology.induced f) b f :=
  @IsInducing.mk α β (Bornology.induced f) b f rfl

/-- Any injective map `f : α → β` is a bornological embedding from `(α, Bornology.induced f)`. -/
protected theorem IsEmbedding.induced [b : Bornology β] {f : α → β} (hf : Injective f) :
    @IsEmbedding α β (Bornology.induced f) b f :=
  @IsEmbedding.mk α β (Bornology.induced f) b f (.induced f) hf

section Ambient

variable [Bornology α] [Bornology β] [Bornology γ]

/-- `IsInducing f` holds iff `s ⊆ α` is bounded precisely when `f '' s` is bounded in `β`. -/
theorem isInducing_iff_isBounded_image {f : α → β} :
    IsInducing f ↔ ∀ s : Set α, IsBounded s ↔ IsBounded (f '' s) := by
  rw [isInducing_iff, ext_iff_isBounded]
  exact forall_congr' fun s ↦ by rw [isBounded_induced]

/-- Inducing--proper factorization: `f` is bornologically inducing iff `f` is locally bounded and
cobounded. -/
theorem isInducing_iff_comap_le_and_isCoboundedMap {f : α → β} :
    IsInducing f ↔ (cobounded β).comap f ≤ cobounded α ∧ IsCoboundedMap f := by
  rw [isInducing_iff, le_antisymm_iff, le_induced_iff, isCoboundedMap_iff_induced_le]

/-- Every bornologically inducing map is locally bounded. -/
theorem IsInducing.comap_cobounded_le {f : α → β} (hf : IsInducing f) :
    (cobounded β).comap f ≤ cobounded α :=
  (isInducing_iff_comap_le_and_isCoboundedMap.mp hf).1

/-- Every bornologically inducing map is cobounded. -/
theorem IsInducing.isCoboundedMap {f : α → β} (hf : IsInducing f) : IsCoboundedMap f :=
  (isInducing_iff_comap_le_and_isCoboundedMap.mp hf).2

/-- A bornologically inducing map preserves and reflects boundedness of subsets. -/
theorem IsInducing.isBounded_iff {f : α → β} (hf : IsInducing f) {s : Set α} :
    IsBounded s ↔ IsBounded (f '' s) :=
  isInducing_iff_isBounded_image.mp hf s

/-- Bundle a bornologically inducing map `f : α → β` as a `LocallyBoundedMap`. -/
def IsInducing.toLocallyBoundedMap {f : α → β} (hf : IsInducing f) : LocallyBoundedMap α β where
  toFun := f
  comap_cobounded_le' := hf.comap_cobounded_le

/-- Definitional unfolding of `Bornology.IsInducing.toLocallyBoundedMap`. -/
theorem IsInducing.toLocallyBoundedMap_def {f : α → β} (hf : IsInducing f) :
    hf.toLocallyBoundedMap = ⟨f, hf.comap_cobounded_le⟩ := rfl

/-- Coercion of `hf.toLocallyBoundedMap` to a function is `f`. -/
@[simp, grind =]
theorem IsInducing.coe_toLocallyBoundedMap {f : α → β} (hf : IsInducing f) :
    ⇑hf.toLocallyBoundedMap = f := rfl

/-- Evaluation of `hf.toLocallyBoundedMap` at `a` equals `f a`. -/
@[simp, grind =]
theorem IsInducing.toLocallyBoundedMap_apply {f : α → β} (hf : IsInducing f) (a : α) :
    hf.toLocallyBoundedMap a = f a := rfl

/-- A bundled `LocallyBoundedMap` is bornologically inducing if and only if it is cobounded. -/
theorem _root_.LocallyBoundedMap.isInducing_iff_isCoboundedMap (f : LocallyBoundedMap α β) :
    IsInducing f ↔ IsCoboundedMap f := by
  rw [isInducing_iff_comap_le_and_isCoboundedMap, and_iff_right (comap_cobounded_le f)]

/-- A bundled `LocallyBoundedMap` is a bornological embedding iff it is injective and cobounded. -/
theorem _root_.LocallyBoundedMap.isEmbedding_iff_injective_and_isCoboundedMap
    (f : LocallyBoundedMap α β) :
    IsEmbedding f ↔ Injective f ∧ IsCoboundedMap f := by
  rw [isEmbedding_iff, f.isInducing_iff_isCoboundedMap, and_comm]

/-- The identity map on any bornological space is bornologically inducing. -/
protected theorem IsInducing.id : IsInducing (id : α → α) :=
  ⟨induced_id.symm⟩

/-- Bornologically inducing maps are closed under composition. -/
protected theorem IsInducing.comp {f : α → β} {g : β → γ} (hg : IsInducing g)
    (hf : IsInducing f) : IsInducing (g ∘ f) :=
  isInducing_iff_comap_le_and_isCoboundedMap.mpr
    ⟨Filter.comap_comap.ge.trans
      ((Filter.comap_mono hg.comap_cobounded_le).trans hf.comap_cobounded_le),
      hg.isCoboundedMap.comp hf.isCoboundedMap⟩

/-- Left-cancellation for bornologically inducing maps along locally bounded maps. -/
theorem IsInducing.of_comp {f : α → β} {g : β → γ} (hf : (cobounded β).comap f ≤ cobounded α)
    (hg : (cobounded γ).comap g ≤ cobounded β) (hgf : IsInducing (g ∘ f)) : IsInducing f :=
  isInducing_iff_comap_le_and_isCoboundedMap.mpr ⟨hf, hgf.isCoboundedMap.of_comp hg⟩

/-- The canonical inclusion `Subtype.val : Subtype p → α` is bornologically inducing. -/
theorem IsInducing.subtypeVal {p : α → Prop} : IsInducing (Subtype.val : Subtype p → α) :=
  ⟨rfl⟩

/-- The identity map on any bornological space is a bornological embedding. -/
protected theorem IsEmbedding.id : IsEmbedding (id : α → α) :=
  ⟨.id, injective_id⟩

/-- Bornological embeddings are closed under composition. -/
protected theorem IsEmbedding.comp {f : α → β} {g : β → γ} (hg : IsEmbedding g)
    (hf : IsEmbedding f) : IsEmbedding (g ∘ f) :=
  ⟨hg.isInducing.comp hf.isInducing, hg.injective.comp hf.injective⟩

/-- Left-cancellation for bornological embeddings along locally bounded maps. -/
protected theorem IsEmbedding.of_comp {f : α → β} {g : β → γ}
    (hf : (cobounded β).comap f ≤ cobounded α) (hg : (cobounded γ).comap g ≤ cobounded β)
    (hgf : IsEmbedding (g ∘ f)) : IsEmbedding f :=
  ⟨hgf.isInducing.of_comp hf hg, hgf.injective.of_comp⟩

/-- The canonical inclusion `Subtype.val : Subtype p → α` is a bornological embedding. -/
theorem IsEmbedding.subtypeVal {p : α → Prop} : IsEmbedding (Subtype.val : Subtype p → α) :=
  ⟨.subtypeVal, Subtype.val_injective⟩

/-- Left slice inclusion `x ↦ (x, b₀)` into a product bornology is a bornological embedding. -/
theorem IsEmbedding.prodMkLeft (b₀ : β) : IsEmbedding (fun x : α ↦ (x, b₀)) := by
  refine IsEmbedding.of_comp (g := Prod.fst) ?_ ?_ .id
  · refine comap_cobounded_le_iff.mpr fun s hs ↦ isBounded_image_fst_and_snd.mp ⟨?_, ?_⟩
    · simpa only [image_image, image_id'] using hs
    · refine (isBounded_singleton (x := b₀)).subset fun _ ↦ ?_
      rintro ⟨_, ⟨_, _, rfl⟩, rfl⟩; exact mem_singleton b₀
  · exact comap_cobounded_le_iff.mpr fun _ hs ↦ hs.image_fst

/-- Right slice inclusion `y ↦ (a₀, y)` into a product bornology is a bornological embedding. -/
theorem IsEmbedding.prodMkRight (a₀ : α) : IsEmbedding (fun y : β ↦ (a₀, y)) := by
  refine IsEmbedding.of_comp (g := Prod.snd) ?_ ?_ .id
  · refine comap_cobounded_le_iff.mpr fun s hs ↦ isBounded_image_fst_and_snd.mp ⟨?_, ?_⟩
    · refine (isBounded_singleton (x := a₀)).subset fun _ ↦ ?_
      rintro ⟨_, ⟨_, _, rfl⟩, rfl⟩; exact mem_singleton a₀
    · simpa only [image_image, image_id'] using hs
  · exact comap_cobounded_le_iff.mpr fun _ hs ↦ hs.image_snd

end Ambient

end InducingAndEmbedding

/-! ### Bornological quotient maps -/

section QuotientMaps

universe u

/-- Any surjective map `q : α → β` is a bornological quotient map onto `(β, coinduced q)`. -/
protected theorem IsQuotientMap.coinduced {α β : Type*} [b : Bornology α] {q : α → β}
    (hq : Surjective q) : @IsQuotientMap α β b (Bornology.coinduced q) q :=
  @IsQuotientMap.mk α β b (Bornology.coinduced q) q hq rfl

section Ambient

variable {α : Type*} {β : Type u} {γ : Type*} [Bornology α] [Bornology β] [Bornology γ]

/-- Along `hq : IsQuotientMap q`, `t ⊆ β` is bounded iff `t` is the image of a bounded `s ⊆ α`. -/
theorem IsQuotientMap.isBounded_iff {q : α → β} (hq : IsQuotientMap q) {t : Set β} :
    IsBounded t ↔ ∃ s : Set α, IsBounded s ∧ q '' s = t :=
  (ext_iff_isBounded.mp hq.eq_coinduced t).trans
    (isBounded_coinduced_iff_of_surjective hq.surjective)

/-- Along `hq : IsQuotientMap q`, `t ⊆ β` is bounded iff `t ⊆ q '' s` for a bounded `s ⊆ α`. -/
theorem IsQuotientMap.isBounded_iff_subset_image {q : α → β} (hq : IsQuotientMap q) {t : Set β} :
    IsBounded t ↔ ∃ s : Set α, IsBounded s ∧ t ⊆ q '' s :=
  (ext_iff_isBounded.mp hq.eq_coinduced t).trans
    (isBounded_coinduced_iff_subset_image_of_surjective hq.surjective)

/-- Characterization of `Bornology.IsQuotientMap` via surjectivity and exact bounded images. -/
theorem isQuotientMap_iff_surjective_and_isBounded_iff {q : α → β} :
    IsQuotientMap q ↔
      Surjective q ∧ ∀ t : Set β, IsBounded t ↔ ∃ s : Set α, IsBounded s ∧ q '' s = t := by
  rw [isQuotientMap_iff]
  refine and_congr_right fun hsurj ↦ ?_
  rw [ext_iff_isBounded]
  exact forall_congr' fun t ↦ by rw [isBounded_coinduced_iff_of_surjective hsurj]

/-- Characterization of `Bornology.IsQuotientMap` via surjectivity and bounded-image domination. -/
theorem isQuotientMap_iff_surjective_and_subset_image {q : α → β} :
    IsQuotientMap q ↔
      Surjective q ∧ ∀ t : Set β, IsBounded t ↔ ∃ s : Set α, IsBounded s ∧ t ⊆ q '' s := by
  rw [isQuotientMap_iff]
  refine and_congr_right fun hsurj ↦ ?_
  rw [ext_iff_isBounded]
  exact forall_congr' fun t ↦ by rw [isBounded_coinduced_iff_subset_image_of_surjective hsurj]

/-- Every bornological quotient map is locally bounded. -/
theorem IsQuotientMap.comap_cobounded_le {q : α → β} (hq : IsQuotientMap q) :
    (cobounded β).comap q ≤ cobounded α :=
  le_induced_iff.mp (coinduced_le_iff.mp hq.eq_coinduced.symm.le)

/-- Bundle a bornological quotient map `q : α → β` as a `LocallyBoundedMap`. -/
def IsQuotientMap.toLocallyBoundedMap {q : α → β} (hq : IsQuotientMap q) :
    LocallyBoundedMap α β where
  toFun := q
  comap_cobounded_le' := hq.comap_cobounded_le

/-- Definitional unfolding of `Bornology.IsQuotientMap.toLocallyBoundedMap`. -/
theorem IsQuotientMap.toLocallyBoundedMap_def {q : α → β} (hq : IsQuotientMap q) :
    hq.toLocallyBoundedMap = ⟨q, hq.comap_cobounded_le⟩ := rfl

/-- Coercion of `hq.toLocallyBoundedMap` to a function is `q`. -/
@[simp, grind =]
theorem IsQuotientMap.coe_toLocallyBoundedMap {q : α → β} (hq : IsQuotientMap q) :
    ⇑hq.toLocallyBoundedMap = q := rfl

/-- Evaluation of `hq.toLocallyBoundedMap` at `a` equals `q a`. -/
@[simp, grind =]
theorem IsQuotientMap.toLocallyBoundedMap_apply {q : α → β} (hq : IsQuotientMap q) (a : α) :
    hq.toLocallyBoundedMap a = q a := rfl

/-- Universal descent along `hq : IsQuotientMap q`: `g` is locally bounded iff `g ∘ q` is. -/
theorem IsQuotientMap.comap_cobounded_le_iff {q : α → β} (hq : IsQuotientMap q) {g : β → γ} :
    (cobounded γ).comap g ≤ cobounded β ↔ (cobounded γ).comap (g ∘ q) ≤ cobounded α := by
  rw [← le_induced_iff, hq.eq_coinduced, coinduced_le_iff, induced_comp, le_induced_iff]

/-- Bounded-image form of universal descent along a bornological quotient map `q : α → β`. -/
theorem IsQuotientMap.isBounded_image_comp_iff {q : α → β} (hq : IsQuotientMap q) {g : β → γ} :
    (∀ ⦃t : Set β⦄, IsBounded t → IsBounded (g '' t)) ↔
      ∀ ⦃s : Set α⦄, IsBounded s → IsBounded ((g ∘ q) '' s) := by
  rw [← Bornology.comap_cobounded_le_iff, hq.comap_cobounded_le_iff,
    Bornology.comap_cobounded_le_iff]

/-- Descend `g : β → γ` along `hq : IsQuotientMap q` once `g ∘ q` is locally bounded. -/
def _root_.LocallyBoundedMap.liftOfIsQuotientMap {q : α → β} (hq : IsQuotientMap q) (g : β → γ)
    (hg : (cobounded γ).comap (g ∘ q) ≤ cobounded α) : LocallyBoundedMap β γ where
  toFun := g
  comap_cobounded_le' := hq.comap_cobounded_le_iff.mpr hg

/-- Definitional unfolding of `LocallyBoundedMap.liftOfIsQuotientMap`. -/
theorem _root_.LocallyBoundedMap.liftOfIsQuotientMap_def {q : α → β} (hq : IsQuotientMap q)
    (g : β → γ) (hg : (cobounded γ).comap (g ∘ q) ≤ cobounded α) :
    LocallyBoundedMap.liftOfIsQuotientMap hq g hg = ⟨g, hq.comap_cobounded_le_iff.mpr hg⟩ := rfl

/-- Coercion of `LocallyBoundedMap.liftOfIsQuotientMap` recovers `g`. -/
@[simp, grind =]
theorem _root_.LocallyBoundedMap.coe_liftOfIsQuotientMap {q : α → β} (hq : IsQuotientMap q)
    (g : β → γ) (hg : (cobounded γ).comap (g ∘ q) ≤ cobounded α) :
    ⇑(LocallyBoundedMap.liftOfIsQuotientMap hq g hg) = g := rfl

/-- Pointwise evaluation of `LocallyBoundedMap.liftOfIsQuotientMap`. -/
@[simp, grind =]
theorem _root_.LocallyBoundedMap.liftOfIsQuotientMap_apply {q : α → β} (hq : IsQuotientMap q)
    (g : β → γ) (hg : (cobounded γ).comap (g ∘ q) ≤ cobounded α) (b : β) :
    LocallyBoundedMap.liftOfIsQuotientMap hq g hg b = g b := rfl

/-- Converse universal property: any surjective `q : α → β` satisfying universal descent of locally
bounded maps into all bornological spaces in `Type u` is a bornological quotient map. -/
theorem isQuotientMap_of_surjective_forall_comap_le {q : α → β} (hq : Surjective q)
    (h : ∀ {δ : Type u} [bδ : Bornology δ] (g : β → δ),
      (@cobounded δ bδ).comap g ≤ cobounded β ↔ (@cobounded δ bδ).comap (g ∘ q) ≤ cobounded α) :
    IsQuotientMap q := by
  refine ⟨hq, le_antisymm ?_ ?_⟩
  · have hcoind : (@cobounded β (coinduced q)).comap (id ∘ q) ≤ cobounded α :=
      le_induced_iff.mp (coinduced_le_iff.mp le_rfl)
    have hid := (@h β (coinduced q) id).mpr hcoind
    rw [Filter.comap_id] at hid
    exact le_def.mpr hid
  · have hid : (cobounded β).comap (id ∘ q) ≤ cobounded α :=
      (@h β ‹Bornology β› id).mp Filter.comap_id.le
    exact coinduced_le_iff.mpr (le_induced_iff.mpr hid)

/-- The identity map on any bornological space is a bornological quotient map. -/
protected theorem IsQuotientMap.id : IsQuotientMap (id : α → α) :=
  ⟨surjective_id, coinduced_id.symm⟩

/-- Bornological quotient maps are closed under composition. -/
protected theorem IsQuotientMap.comp {q₁ : α → β} {q₂ : β → γ} (hq₂ : IsQuotientMap q₂)
    (hq₁ : IsQuotientMap q₁) : IsQuotientMap (q₂ ∘ q₁) :=
  ⟨hq₂.surjective.comp hq₁.surjective,
    hq₂.eq_coinduced.trans ((congrArg (fun b ↦ @coinduced β γ b q₂) hq₁.eq_coinduced).trans
      coinduced_comp)⟩

/-- Right-cancellation for bornological quotient maps along locally bounded maps. -/
theorem IsQuotientMap.of_comp_of_comap_le {q₁ : α → β} {q₂ : β → γ}
    (hq₁ : (cobounded β).comap q₁ ≤ cobounded α) (hq₂ : (cobounded γ).comap q₂ ≤ cobounded β)
    (hq₂₁ : IsQuotientMap (q₂ ∘ q₁)) : IsQuotientMap q₂ := by
  refine ⟨Surjective.of_comp hq₂₁.surjective, le_antisymm ?_ ?_⟩
  · have hmono : @coinduced β γ (coinduced q₁) q₂ ≤ coinduced q₂ :=
      coinduced_mono (coinduced_le_iff.mpr (le_induced_iff.mpr hq₁))
    rw [coinduced_comp, ← hq₂₁.eq_coinduced] at hmono
    exact hmono
  · exact coinduced_le_iff.mpr (le_induced_iff.mpr hq₂)

/-- Right-cancellation for bornological quotient maps when `q₁` is itself a quotient map. -/
theorem IsQuotientMap.of_comp {q₁ : α → β} {q₂ : β → γ} (hq₁ : IsQuotientMap q₁)
    (hq₂₁ : IsQuotientMap (q₂ ∘ q₁)) : IsQuotientMap q₂ :=
  hq₂₁.of_comp_of_comap_le hq₁.comap_cobounded_le
    (hq₁.comap_cobounded_le_iff.mpr hq₂₁.comap_cobounded_le)

/-- First projection `Prod.fst : α × γ → α` with `[Nonempty γ]` is a bornological quotient map. -/
theorem IsQuotientMap.fst [Nonempty γ] : IsQuotientMap (Prod.fst : α × γ → α) := by
  obtain ⟨c₀⟩ := ‹Nonempty γ›
  exact IsQuotientMap.id.of_comp_of_comap_le
    (IsEmbedding.prodMkLeft c₀).isInducing.comap_cobounded_le
    (Bornology.comap_cobounded_le_iff.mpr fun _ hs ↦ hs.image_fst)

/-- Second projection `Prod.snd : α × γ → γ` with `[Nonempty α]` is a bornological quotient map. -/
theorem IsQuotientMap.snd [Nonempty α] : IsQuotientMap (Prod.snd : α × γ → γ) := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  exact IsQuotientMap.id.of_comp_of_comap_le
    (IsEmbedding.prodMkRight a₀).isInducing.comap_cobounded_le
    (Bornology.comap_cobounded_le_iff.mpr fun _ hs ↦ hs.image_snd)

end Ambient

end QuotientMaps

/-! ### Separation witnesses on `ℝ` -/

section RealWitnesses

/-- Squaring `x ↦ x ^ 2` on Euclidean `ℝ` is locally bounded. -/
theorem comap_cobounded_le_sq_real :
    (cobounded ℝ).comap (fun x : ℝ ↦ x ^ 2) ≤ cobounded ℝ := by
  refine comap_cobounded_le_iff.mpr fun s hs ↦ ?_
  obtain ⟨r, hr⟩ := hs.subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := (max r 0) ^ 2)).subset ?_
  rintro _ ⟨x, hxs, rfl⟩
  have hmem : |x| ≤ r := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hr hxs
  have hx : |x| ≤ max r 0 := hmem.trans (le_max_left r 0)
  have hsq : x ^ 2 ≤ (max r 0) ^ 2 :=
    sq_le_sq.mpr (by simpa only [abs_of_nonneg (le_max_right r 0)] using hx)
  simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg x)] using hsq

/-- Bundled `LocallyBoundedMap` for squaring `x ↦ x ^ 2` on Euclidean `ℝ`. -/
def _root_.LocallyBoundedMap.sqReal : LocallyBoundedMap ℝ ℝ where
  toFun x := x ^ 2
  comap_cobounded_le' := comap_cobounded_le_sq_real

/-- Definitional unfolding of `LocallyBoundedMap.sqReal`. -/
theorem _root_.LocallyBoundedMap.sqReal_def :
    LocallyBoundedMap.sqReal = ⟨fun x : ℝ ↦ x ^ 2, comap_cobounded_le_sq_real⟩ := rfl

/-- Coercion of `LocallyBoundedMap.sqReal` to a function is `fun x : ℝ ↦ x ^ 2`. -/
@[simp, grind =]
theorem _root_.LocallyBoundedMap.coe_sqReal : ⇑LocallyBoundedMap.sqReal = fun x : ℝ ↦ x ^ 2 := rfl

/-- Evaluation of `LocallyBoundedMap.sqReal` at `x` equals `x ^ 2`. -/
@[simp, grind =]
theorem _root_.LocallyBoundedMap.sqReal_apply (x : ℝ) : LocallyBoundedMap.sqReal x = x ^ 2 := rfl

/-- Squaring `x ↦ x ^ 2` on Euclidean `ℝ` is cobounded. -/
theorem isCoboundedMap_sq_real : IsCoboundedMap (fun x : ℝ ↦ x ^ 2) := by
  refine isCoboundedMap_iff_isBounded_preimage.mpr fun s hs ↦ ?_
  obtain ⟨r, hr⟩ := hs.subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := max r 0 + 1)).subset ?_
  intro x hx
  have hxsq : x ^ 2 ≤ max r 0 := by
    have habs : x ^ 2 ≤ r := by
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero,
        abs_of_nonneg (sq_nonneg x)] using hr hx
    exact habs.trans (le_max_left r 0)
  have hxabs : |x| ≤ max r 0 + 1 := by
    rcases le_total |x| 1 with hle | hge
    · linarith [le_max_right r 0]
    · have hmul : |x| ≤ x ^ 2 := by
        simpa only [← sq, sq_abs] using le_mul_of_one_le_left (abs_nonneg x) hge
      linarith
  simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hxabs

/-- Squaring `x ↦ x ^ 2` on Euclidean `ℝ` is bornologically inducing. -/
theorem isInducing_sq_real : IsInducing (fun x : ℝ ↦ x ^ 2) :=
  isInducing_iff_comap_le_and_isCoboundedMap.mpr
    ⟨comap_cobounded_le_sq_real, isCoboundedMap_sq_real⟩

/-- Squaring `x ↦ x ^ 2` on Euclidean `ℝ` is not a bornological embedding (`(-1) ^ 2 = 1 ^ 2`). -/
theorem not_isEmbedding_sq_real : ¬ IsEmbedding (fun x : ℝ ↦ x ^ 2) := by
  intro h
  have h1 : (-1 : ℝ) = 1 := h.injective (by norm_num)
  norm_num at h1

private lemma abs_div_one_add_abs_le_one (x : ℝ) : |x / (1 + |x|)| ≤ 1 := by
  have hpos : 0 < 1 + |x| := by positivity
  rw [abs_div, abs_of_pos hpos]
  exact div_le_one_of_le₀ (by linarith [abs_nonneg x]) hpos.le

/-- Bounded compression `x ↦ x / (1 + |x|)` on Euclidean `ℝ` (`1 + |x| > 0`) is locally bounded. -/
theorem comap_cobounded_le_div_one_add_abs_real :
    (cobounded ℝ).comap (fun x : ℝ ↦ x / (1 + |x|)) ≤ cobounded ℝ := by
  refine comap_cobounded_le_iff.mpr fun s _ ↦ ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := 1)).subset ?_
  rintro _ ⟨x, -, rfl⟩
  simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using abs_div_one_add_abs_le_one x

/-- Bounded compression `x ↦ x / (1 + |x|)` on `ℝ` is injective. -/
theorem injective_div_one_add_abs_real : Injective (fun x : ℝ ↦ x / (1 + |x|)) := by
  intro x y hxy
  rw [div_eq_div_iff (by positivity) (by positivity)] at hxy
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy] at hxy; linarith
  · rw [abs_of_nonneg hx, abs_of_nonpos hy] at hxy; linarith [mul_nonpos_of_nonneg_of_nonpos hx hy]
  · rw [abs_of_nonpos hx, abs_of_nonneg hy] at hxy; linarith [mul_nonpos_of_nonpos_of_nonneg hx hy]
  · rw [abs_of_nonpos hx, abs_of_nonpos hy] at hxy; linarith

/-- Bounded compression `x ↦ x / (1 + |x|)` on Euclidean `ℝ` is not cobounded. -/
theorem not_isCoboundedMap_div_one_add_abs_real :
    ¬ IsCoboundedMap (fun x : ℝ ↦ x / (1 + |x|)) := by
  intro hf
  have huniv : (fun x : ℝ ↦ x / (1 + |x|)) ⁻¹' Metric.closedBall 0 1 = Set.univ := by
    ext x
    simpa only [mem_preimage, Metric.mem_closedBall, Real.dist_eq, sub_zero, mem_univ, iff_true]
      using abs_div_one_add_abs_le_one x
  have hbdd : IsBounded (Set.univ : Set ℝ) :=
    huniv ▸ hf.isBounded_preimage Metric.isBounded_closedBall
  exact not_boundedSpace_real (isBounded_univ.mp hbdd)

/-- Bounded compression `x ↦ x / (1 + |x|)` on Euclidean `ℝ` is not bornologically inducing. -/
theorem not_isInducing_div_one_add_abs_real : ¬ IsInducing (fun x : ℝ ↦ x / (1 + |x|)) :=
  fun h ↦ not_isCoboundedMap_div_one_add_abs_real h.isCoboundedMap

/-- Axis inclusion `x ↦ (x, 0)` from Euclidean `ℝ` into `ℝ × ℝ` is a bornological embedding. -/
theorem isEmbedding_prodMk_zero_real : IsEmbedding (fun x : ℝ ↦ (x, (0 : ℝ))) :=
  IsEmbedding.prodMkLeft 0

/-- First projection `Prod.fst : ℝ × ℝ → ℝ` on Euclidean `ℝ × ℝ` is a bornological quotient map. -/
theorem isQuotientMap_fst_real : IsQuotientMap (Prod.fst : ℝ × ℝ → ℝ) :=
  IsQuotientMap.fst

/-- The locally bounded bijection `id : (ℝ, ⊥) → ℝ` into Euclidean `ℝ` is not cobounded. -/
theorem not_isCoboundedMap_id_bot_real : ¬ @IsCoboundedMap ℝ ℝ ⊥ inferInstance id := by
  intro h
  have hle : @induced ℝ ℝ inferInstance id ≤ (⊥ : Bornology ℝ) :=
    (@isCoboundedMap_iff_induced_le ℝ ℝ ⊥ inferInstance id).mp h
  rw [induced_id] at hle
  exact bot_lt_instBornology_real.not_ge hle

/-- The surjective locally bounded map `id : (ℝ, ⊥) → ℝ` is not a bornological quotient map. -/
theorem not_isQuotientMap_id_bot_real : ¬ @IsQuotientMap ℝ ℝ ⊥ inferInstance id := fun hq ↦
  bot_lt_instBornology_real.ne'
    ((@IsQuotientMap.eq_coinduced ℝ ℝ ⊥ inferInstance id hq).trans (coinduced_id (b := ⊥)))

end RealWitnesses

end Bornology
