module

public import PaperLib.Topology.Bornology.Maps

/-!
# Bornological Equivalences

This module develops bundled bornological equivalences (`BornologyEquiv`, `α ≃ᵇ β`): bijections
between bornological spaces that are locally bounded in both directions, dualizing topological
homeomorphisms (`Homeomorph`):
- **`EquivLike` and `LocallyBoundedMapClass` instances**: automatic coercion to functions,
  pointwise extensionality, bounded-image preservation, and coercion to `LocallyBoundedMap`.
- **Groupoid structure**: `BornologyEquiv.refl`, `BornologyEquiv.symm`, `BornologyEquiv.trans`,
  groupoid identities, and bounded-image constructor `BornologyEquiv.ofMapBounded`.
- **Invariance and cobounded-bijection characterization**: preservation and reflection of bounded
  and cobounded sets, automatic `IsCoboundedMap`/`IsInducing`/`IsEmbedding`/`IsQuotientMap`
  properties, invariance of `BoundedSpace`, `DiscreteBornology`, and
  `(cobounded α).IsCountablyGenerated`, and characterization of bornological equivalences as
  bijective cobounded locally bounded maps
  (`LocallyBoundedMap.exists_bornologyEquiv_iff_bijective_and_isCoboundedMap`).
- **Canonical structural equivalences**: binary product commutativity, associativity, and
  congruence, `PUnit` unitors, and universe-lift equivalences (`ULift.instBornology`,
  `BornologyEquiv.ulift`).
- **Witnesses on `ℝ`**: non-identity reflection `BornologyEquiv.negReal` (`x ↦ -x`) on Euclidean
  `ℝ` versus obstruction between discrete `(ℝ, ⊥)` and Euclidean `ℝ`.

## Main declarations

- `ULift.instBornology`, `ULift.instBoundedSpace`: induced bornology on `ULift.{v} α`.
- `BornologyEquiv` (`≃ᵇ`), `BornologyEquiv.refl`, `BornologyEquiv.symm`, `BornologyEquiv.trans`,
  `BornologyEquiv.ofMapBounded`: bundled bornological equivalences and their groupoid structure.
- `BornologyEquiv.isBounded_image`, `BornologyEquiv.isBounded_preimage`,
  `BornologyEquiv.boundedSpace_iff`, `BornologyEquiv.discreteBornology_iff`,
  `BornologyEquiv.isCountablyGenerated_cobounded_iff`: invariance of bornological predicates and
  classes.
- `BornologyEquiv.ofBijectiveOfIsCoboundedMap`,
  `LocallyBoundedMap.exists_bornologyEquiv_iff_bijective_and_isCoboundedMap`: promotion of
  bijective cobounded `LocallyBoundedMap`s to `BornologyEquiv`.
- `BornologyEquiv.prodComm`, `BornologyEquiv.prodAssoc`, `BornologyEquiv.prodCongr`,
  `BornologyEquiv.punitProd`, `BornologyEquiv.prodPUnit`, `BornologyEquiv.ulift`: canonical
  structural bornological equivalences.
- `BornologyEquiv.negReal`, `Bornology.exists_ne_refl_bornologyEquiv_real`,
  `Bornology.not_exists_bornologyEquiv_id_bot_real`, `Bornology.isEmpty_bornologyEquiv_bot_real`:
  positive and negative `[Nontrivial]` separation witnesses on `ℝ`.
-/

@[expose] public section

open Filter Function Set

namespace ULift

universe u v

/-- A universe lift `ULift.{v} α` inherits the bornology induced from `α` along `ULift.down`. -/
instance instBornology {α : Type u} [Bornology α] : Bornology (ULift.{v} α) :=
  Bornology.induced ULift.down

/-- A universe lift `ULift.{v} α` of a `BoundedSpace` is a `BoundedSpace`. -/
instance instBoundedSpace {α : Type u} [Bornology α] [BoundedSpace α] :
    BoundedSpace (ULift.{v} α) :=
  Bornology.isBounded_univ.mp (Bornology.isBounded_induced.mpr (Bornology.IsBounded.all _))

end ULift

/-! ### Bundled bornological equivalences -/

/-- A *bornological equivalence* between bornological spaces `α` and `β`, denoted `α ≃ᵇ β`, is a
bijection `α ≃ β` that is locally bounded in both directions. -/
structure BornologyEquiv (α β : Type*) [Bornology α] [Bornology β] extends α ≃ β where
  /-- Pullback of `cobounded β` along the forward map is bounded by `cobounded α`. -/
  comap_cobounded_toFun_le' : (Bornology.cobounded β).comap toFun ≤ Bornology.cobounded α
  /-- Pullback of `cobounded α` along the inverse map is bounded by `cobounded β`. -/
  comap_cobounded_invFun_le' : (Bornology.cobounded α).comap invFun ≤ Bornology.cobounded β

namespace BornologyEquiv

/-- Scoped notation `α ≃ᵇ β` for `BornologyEquiv α β`, the type of bornological equivalences
between `α` and `β`. -/
scoped[BornologyEquiv] infixl:25 " ≃ᵇ " => BornologyEquiv

open Bornology

section Basic

variable {α β : Type*} [Bornology α] [Bornology β]

/-- Forgetting the bornology bounds to `α ≃ β` is injective. -/
theorem toEquiv_injective : Injective (toEquiv : (α ≃ᵇ β) → α ≃ β)
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

/-- `EquivLike` instance on `α ≃ᵇ β`. -/
@[macro_inline]
instance instEquivLike : EquivLike (α ≃ᵇ β) α β where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' _ _ h _ := toEquiv_injective (DFunLike.ext' h)

/-- `LocallyBoundedMapClass` instance on `α ≃ᵇ β`, enabling `Bornology.IsBounded.image` and
coercion to `LocallyBoundedMap α β`. -/
instance instLocallyBoundedMapClass : LocallyBoundedMapClass (α ≃ᵇ β) α β where
  comap_cobounded_le e := e.comap_cobounded_toFun_le'

/-- Extensionality for `BornologyEquiv` by pointwise evaluation. -/
@[ext]
theorem ext {e₁ e₂ : α ≃ᵇ β} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Coercion of the underlying `Equiv` of `e : α ≃ᵇ β` agrees with `⇑e`. -/
@[simp, grind =]
theorem coe_toEquiv (e : α ≃ᵇ β) : ⇑e.toEquiv = e := rfl

/-- Forget the inverse of `e : α ≃ᵇ β` to obtain a bundled `LocallyBoundedMap α β`. -/
def toLocallyBoundedMap (e : α ≃ᵇ β) : LocallyBoundedMap α β where
  toFun := e
  comap_cobounded_le' := e.comap_cobounded_toFun_le'

/-- Definitional unfolding of `BornologyEquiv.toLocallyBoundedMap`. -/
theorem toLocallyBoundedMap_def (e : α ≃ᵇ β) :
    e.toLocallyBoundedMap = ⟨e, e.comap_cobounded_toFun_le'⟩ := rfl

/-- Coercion of `e.toLocallyBoundedMap` to a function is `⇑e`. -/
@[simp, grind =]
theorem coe_toLocallyBoundedMap (e : α ≃ᵇ β) : ⇑e.toLocallyBoundedMap = e := rfl

/-- Evaluation of `e.toLocallyBoundedMap` at `x` equals `e x`. -/
@[simp, grind =]
theorem toLocallyBoundedMap_apply (e : α ≃ᵇ β) (x : α) : e.toLocallyBoundedMap x = e x := rfl

end Basic

/-! ### Groupoid structure -/

section Groupoid

/-- The identity map as a `BornologyEquiv`. -/
@[refl]
protected def refl (α : Type*) [Bornology α] : α ≃ᵇ α where
  toEquiv := Equiv.refl α
  comap_cobounded_toFun_le' := Filter.comap_id.le
  comap_cobounded_invFun_le' := Filter.comap_id.le

/-- Definitional unfolding of `BornologyEquiv.refl`. -/
theorem refl_def (α : Type*) [Bornology α] :
    BornologyEquiv.refl α = ⟨Equiv.refl α, Filter.comap_id.le, Filter.comap_id.le⟩ := rfl

variable {α β γ δ : Type*} [Bornology α] [Bornology β] [Bornology γ] [Bornology δ]

/-- Pointwise evaluation of `BornologyEquiv.refl`. -/
@[simp, grind =]
theorem refl_apply (x : α) : BornologyEquiv.refl α x = x := rfl

/-- Coercion of `BornologyEquiv.refl α` to a function is `id`. -/
@[simp, grind =]
theorem coe_refl : ⇑(BornologyEquiv.refl α) = id := rfl

/-- Inverse of a `BornologyEquiv`. -/
@[symm]
protected def symm (e : α ≃ᵇ β) : β ≃ᵇ α where
  toEquiv := e.toEquiv.symm
  comap_cobounded_toFun_le' := e.comap_cobounded_invFun_le'
  comap_cobounded_invFun_le' := e.comap_cobounded_toFun_le'

/-- Definitional unfolding of `BornologyEquiv.symm`. -/
theorem symm_def (e : α ≃ᵇ β) :
    e.symm = ⟨e.toEquiv.symm, e.comap_cobounded_invFun_le', e.comap_cobounded_toFun_le'⟩ := rfl

/-- The inverse of `BornologyEquiv.refl` is `BornologyEquiv.refl`. -/
@[simp, grind =]
theorem symm_refl : (BornologyEquiv.refl α).symm = BornologyEquiv.refl α := rfl

/-- Involution law `(e.symm).symm = e` for `BornologyEquiv`. -/
@[simp, grind =]
theorem symm_symm (e : α ≃ᵇ β) : e.symm.symm = e := rfl

/-- Applying `e` after `e.symm` is the identity on `β`. -/
@[simp, grind =]
theorem apply_symm_apply (e : α ≃ᵇ β) (y : β) : e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y

/-- Applying `e.symm` after `e` is the identity on `α`. -/
@[simp, grind =]
theorem symm_apply_apply (e : α ≃ᵇ β) (x : α) : e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x

/-- Coercion of `e.toEquiv.symm` agrees with `⇑e.symm`. -/
@[simp, grind =]
theorem coe_symm_toEquiv (e : α ≃ᵇ β) : ⇑e.toEquiv.symm = e.symm := rfl

/-- Composition of two `BornologyEquiv`s. -/
@[trans]
protected def trans (e₁ : α ≃ᵇ β) (e₂ : β ≃ᵇ γ) : α ≃ᵇ γ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  comap_cobounded_toFun_le' := by
    change Filter.comap (e₂.toFun ∘ e₁.toFun) (cobounded γ) ≤ cobounded α
    rw [← Filter.comap_comap]
    exact (Filter.comap_mono e₂.comap_cobounded_toFun_le').trans e₁.comap_cobounded_toFun_le'
  comap_cobounded_invFun_le' := by
    change Filter.comap (e₁.invFun ∘ e₂.invFun) (cobounded α) ≤ cobounded γ
    rw [← Filter.comap_comap]
    exact (Filter.comap_mono e₁.comap_cobounded_invFun_le').trans e₂.comap_cobounded_invFun_le'

/-- Underlying `Equiv` of `e₁.trans e₂` is `e₁.toEquiv.trans e₂.toEquiv`. -/
theorem trans_def (e₁ : α ≃ᵇ β) (e₂ : β ≃ᵇ γ) :
    (e₁.trans e₂).toEquiv = e₁.toEquiv.trans e₂.toEquiv := rfl

/-- Pointwise evaluation of `e₁.trans e₂`. -/
@[simp, grind =]
theorem trans_apply (e₁ : α ≃ᵇ β) (e₂ : β ≃ᵇ γ) (x : α) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Coercion of `e₁.trans e₂` to a function is `e₂ ∘ e₁`. -/
@[simp, grind =]
theorem coe_trans (e₁ : α ≃ᵇ β) (e₂ : β ≃ᵇ γ) : ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

/-- Contravariance of `symm` over `trans`. -/
@[simp, grind =]
theorem symm_trans (e₁ : α ≃ᵇ β) (e₂ : β ≃ᵇ γ) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm := rfl

/-- Pointwise evaluation of `(e₁.trans e₂).symm`. -/
theorem symm_trans_apply (e₁ : α ≃ᵇ β) (e₂ : β ≃ᵇ γ) (z : γ) :
    (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl

/-- Left identity law for `BornologyEquiv.trans`. -/
@[simp, grind =]
theorem refl_trans (e : α ≃ᵇ β) : (BornologyEquiv.refl α).trans e = e :=
  ext fun _ ↦ rfl

/-- Right identity law for `BornologyEquiv.trans`. -/
@[simp, grind =]
theorem trans_refl (e : α ≃ᵇ β) : e.trans (BornologyEquiv.refl β) = e :=
  ext fun _ ↦ rfl

/-- Associativity of `BornologyEquiv.trans`. -/
theorem trans_assoc (e₁ : α ≃ᵇ β) (e₂ : β ≃ᵇ γ) (e₃ : γ ≃ᵇ δ) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := rfl

/-- Left inverse law `e.symm.trans e = refl`. -/
@[simp, grind =]
theorem symm_trans_self (e : α ≃ᵇ β) : e.symm.trans e = BornologyEquiv.refl β :=
  ext e.apply_symm_apply

/-- Right inverse law `e.trans e.symm = refl`. -/
@[simp, grind =]
theorem self_trans_symm (e : α ≃ᵇ β) : e.trans e.symm = BornologyEquiv.refl α :=
  ext e.symm_apply_apply

/-- Construct a `BornologyEquiv` from an equivalence `e : α ≃ β` that preserves bounded sets in
both directions. -/
def ofMapBounded (e : α ≃ β) (h₁ : ∀ ⦃s : Set α⦄, IsBounded s → IsBounded (e '' s))
    (h₂ : ∀ ⦃t : Set β⦄, IsBounded t → IsBounded (e.symm '' t)) : α ≃ᵇ β where
  toEquiv := e
  comap_cobounded_toFun_le' := comap_cobounded_le_iff.mpr h₁
  comap_cobounded_invFun_le' := comap_cobounded_le_iff.mpr h₂

/-- Definitional unfolding of `BornologyEquiv.ofMapBounded`. -/
theorem ofMapBounded_def (e : α ≃ β) (h₁ : ∀ ⦃s : Set α⦄, IsBounded s → IsBounded (e '' s))
    (h₂ : ∀ ⦃t : Set β⦄, IsBounded t → IsBounded (e.symm '' t)) :
    ofMapBounded e h₁ h₂ = ⟨e, comap_cobounded_le_iff.mpr h₁, comap_cobounded_le_iff.mpr h₂⟩ := rfl

/-- Coercion of `BornologyEquiv.ofMapBounded` agrees with `⇑e`. -/
@[simp, grind =]
theorem coe_ofMapBounded (e : α ≃ β) (h₁ : ∀ ⦃s : Set α⦄, IsBounded s → IsBounded (e '' s))
    (h₂ : ∀ ⦃t : Set β⦄, IsBounded t → IsBounded (e.symm '' t)) :
    ⇑(ofMapBounded e h₁ h₂) = e := rfl

/-- Pointwise evaluation of `BornologyEquiv.ofMapBounded`. -/
@[simp, grind =]
theorem ofMapBounded_apply (e : α ≃ β) (h₁ : ∀ ⦃s : Set α⦄, IsBounded s → IsBounded (e '' s))
    (h₂ : ∀ ⦃t : Set β⦄, IsBounded t → IsBounded (e.symm '' t)) (x : α) :
    ofMapBounded e h₁ h₂ x = e x := rfl

/-- Pointwise evaluation of `(BornologyEquiv.ofMapBounded e h₁ h₂).symm`. -/
@[simp, grind =]
theorem ofMapBounded_symm_apply (e : α ≃ β)
    (h₁ : ∀ ⦃s : Set α⦄, IsBounded s → IsBounded (e '' s))
    (h₂ : ∀ ⦃t : Set β⦄, IsBounded t → IsBounded (e.symm '' t)) (y : β) :
    (ofMapBounded e h₁ h₂).symm y = e.symm y := rfl

end Groupoid

/-! ### Invariance and cobounded-bijection characterization -/

section InvarianceAndCharacterization

variable {α β : Type*} [Bornology α] [Bornology β]

/-- Every `BornologyEquiv` is bijective. -/
protected theorem bijective (e : α ≃ᵇ β) : Bijective e :=
  EquivLike.bijective e

/-- Every `BornologyEquiv` is injective. -/
protected theorem injective (e : α ≃ᵇ β) : Injective e :=
  EquivLike.injective e

/-- Every `BornologyEquiv` is surjective. -/
protected theorem surjective (e : α ≃ᵇ β) : Surjective e :=
  EquivLike.surjective e

/-- A `BornologyEquiv` preserves and reflects boundedness of direct images. -/
@[simp, grind =]
theorem isBounded_image (e : α ≃ᵇ β) {s : Set α} : IsBounded (e '' s) ↔ IsBounded s :=
  ⟨fun h ↦ by simpa only [image_image, symm_apply_apply, image_id'] using IsBounded.image e.symm h,
    IsBounded.image e⟩

/-- A `BornologyEquiv` preserves and reflects boundedness of preimages. -/
@[simp, grind =]
theorem isBounded_preimage (e : α ≃ᵇ β) {t : Set β} : IsBounded (e ⁻¹' t) ↔ IsBounded t := by
  rw [← e.isBounded_image, e.surjective.image_preimage]

/-- A `BornologyEquiv` preserves and reflects coboundedness of preimages. -/
@[simp, grind =]
theorem isCobounded_preimage (e : α ≃ᵇ β) {t : Set β} : IsCobounded (e ⁻¹' t) ↔ IsCobounded t := by
  rw [← isBounded_compl_iff, ← preimage_compl, e.isBounded_preimage, isBounded_compl_iff]

/-- A `BornologyEquiv` preserves and reflects coboundedness of direct images. -/
@[simp, grind =]
theorem isCobounded_image (e : α ≃ᵇ β) {s : Set α} : IsCobounded (e '' s) ↔ IsCobounded s := by
  rw [← e.coe_toEquiv, e.toEquiv.image_eq_preimage_symm, e.coe_symm_toEquiv,
    e.symm.isCobounded_preimage]

/-- Every `BornologyEquiv` is cobounded. -/
theorem isCoboundedMap (e : α ≃ᵇ β) : IsCoboundedMap e :=
  isCoboundedMap_iff_isBounded_preimage.mpr fun _ ↦ e.isBounded_preimage.mpr

/-- Every `BornologyEquiv` is bornologically inducing. -/
theorem isInducing (e : α ≃ᵇ β) : IsInducing e :=
  isInducing_iff_comap_le_and_isCoboundedMap.mpr ⟨comap_cobounded_le e, e.isCoboundedMap⟩

/-- Pulling back `cobounded β` along `e : α ≃ᵇ β` recovers `cobounded α`. -/
theorem cobounded_comap (e : α ≃ᵇ β) : Filter.comap e (cobounded β) = cobounded α :=
  e.isInducing.cobounded_eq.symm

/-- Pushing forward `cobounded α` along `e : α ≃ᵇ β` recovers `cobounded β`. -/
theorem cobounded_map (e : α ≃ᵇ β) : Filter.map e (cobounded α) = cobounded β := by
  rw [← e.cobounded_comap, map_comap_of_surjective e.surjective]

/-- Every `BornologyEquiv` is a bornological embedding. -/
theorem isEmbedding (e : α ≃ᵇ β) : IsEmbedding e :=
  ⟨e.isInducing, e.injective⟩

/-- Every `BornologyEquiv` is a bornological quotient map. -/
theorem isQuotientMap (e : α ≃ᵇ β) : IsQuotientMap e :=
  isQuotientMap_iff_surjective_and_isBounded_iff.mpr
    ⟨e.surjective, fun t ↦
      ⟨fun ht ↦ ⟨e ⁻¹' t, e.isBounded_preimage.mpr ht, e.surjective.image_preimage t⟩,
        fun ⟨_, hs, hst⟩ ↦ hst ▸ e.isBounded_image.mpr hs⟩⟩

/-- `BoundedSpace` is invariant under `BornologyEquiv`. -/
theorem boundedSpace_iff (e : α ≃ᵇ β) : BoundedSpace α ↔ BoundedSpace β := by
  rw [← isBounded_univ, ← isBounded_univ, ← e.isBounded_image, image_univ, e.surjective.range_eq]

/-- Transfer `DiscreteBornology` forward along `e : α ≃ᵇ β`. -/
protected theorem discreteBornology [DiscreteBornology α] (e : α ≃ᵇ β) : DiscreteBornology β := by
  rw [discreteBornology_iff_forall_isBounded_finite]
  intro t ht
  have hfin : (e.symm '' t).Finite :=
    DiscreteBornology.isBounded_iff_finite.mp (e.symm.isBounded_image.mpr ht)
  simpa only [image_image, apply_symm_apply, image_id'] using hfin.image e

/-- `DiscreteBornology` is invariant under `BornologyEquiv`. -/
theorem discreteBornology_iff (e : α ≃ᵇ β) : DiscreteBornology α ↔ DiscreteBornology β :=
  ⟨fun _ ↦ e.discreteBornology, fun _ ↦ e.symm.discreteBornology⟩

/-- Transfer `Filter.IsCountablyGenerated (cobounded _)` backward along `e : α ≃ᵇ β`. -/
protected theorem isCountablyGenerated_cobounded [(cobounded β).IsCountablyGenerated]
    (e : α ≃ᵇ β) : (cobounded α).IsCountablyGenerated := by
  rw [← e.cobounded_comap]
  exact Filter.comap.isCountablyGenerated (cobounded β) e

/-- `Filter.IsCountablyGenerated (cobounded _)` is invariant under `BornologyEquiv`. -/
theorem isCountablyGenerated_cobounded_iff (e : α ≃ᵇ β) :
    (cobounded α).IsCountablyGenerated ↔ (cobounded β).IsCountablyGenerated :=
  ⟨fun _ ↦ e.symm.isCountablyGenerated_cobounded, fun _ ↦ e.isCountablyGenerated_cobounded⟩

/-- A bijective `LocallyBoundedMap` is cobounded if and only if its set-theoretic inverse maps
bounded sets to bounded sets. -/
theorem _root_.LocallyBoundedMap.isCoboundedMap_iff_isBounded_image_symm
    (f : LocallyBoundedMap α β) (hf : Bijective f) :
    IsCoboundedMap f ↔
      ∀ s : Set β, IsBounded s → IsBounded ((Equiv.ofBijective f hf).symm '' s) := by
  rw [isCoboundedMap_iff_isBounded_preimage]
  exact forall_congr' fun s ↦ by
    rw [(Equiv.ofBijective f hf).symm.image_eq_preimage_symm s, Equiv.symm_symm,
      Equiv.coe_ofBijective]

/-- Promote a bijective cobounded `LocallyBoundedMap` to a `BornologyEquiv`. -/
noncomputable def ofBijectiveOfIsCoboundedMap (f : LocallyBoundedMap α β) (hf : Bijective f)
    (hcob : IsCoboundedMap f) : α ≃ᵇ β :=
  ofMapBounded (Equiv.ofBijective f hf)
    (fun _ hs ↦ by simpa only [Equiv.coe_ofBijective] using IsBounded.image f hs)
    ((f.isCoboundedMap_iff_isBounded_image_symm hf).mp hcob)

/-- Underlying `Equiv` of `BornologyEquiv.ofBijectiveOfIsCoboundedMap` is `Equiv.ofBijective`. -/
theorem ofBijectiveOfIsCoboundedMap_def (f : LocallyBoundedMap α β) (hf : Bijective f)
    (hcob : IsCoboundedMap f) :
    (ofBijectiveOfIsCoboundedMap f hf hcob).toEquiv = Equiv.ofBijective f hf := rfl

/-- Coercion of `BornologyEquiv.ofBijectiveOfIsCoboundedMap` agrees with `⇑f`. -/
@[simp, grind =]
theorem coe_ofBijectiveOfIsCoboundedMap (f : LocallyBoundedMap α β) (hf : Bijective f)
    (hcob : IsCoboundedMap f) : ⇑(ofBijectiveOfIsCoboundedMap f hf hcob) = f := rfl

/-- Pointwise evaluation of `BornologyEquiv.ofBijectiveOfIsCoboundedMap`. -/
@[simp, grind =]
theorem ofBijectiveOfIsCoboundedMap_apply (f : LocallyBoundedMap α β) (hf : Bijective f)
    (hcob : IsCoboundedMap f) (x : α) : ofBijectiveOfIsCoboundedMap f hf hcob x = f x := rfl

/-- A `LocallyBoundedMap` extends to a `BornologyEquiv` if and only if it is bijective and
cobounded. -/
theorem _root_.LocallyBoundedMap.exists_bornologyEquiv_iff_bijective_and_isCoboundedMap
    (f : LocallyBoundedMap α β) :
    (∃ e : α ≃ᵇ β, ⇑e = ⇑f) ↔ Bijective f ∧ IsCoboundedMap f :=
  ⟨fun ⟨e, he⟩ ↦ ⟨he ▸ e.bijective, he ▸ e.isCoboundedMap⟩,
    fun ⟨hf, hcob⟩ ↦ ⟨ofBijectiveOfIsCoboundedMap f hf hcob, rfl⟩⟩

end InvarianceAndCharacterization

/-! ### Canonical structural equivalences -/

section StructuralEquivs

universe u v

/-- Commutativity of binary product bornologies `α × β ≃ᵇ β × α`. -/
def prodComm {α β : Type*} [Bornology α] [Bornology β] : α × β ≃ᵇ β × α :=
  ofMapBounded (Equiv.prodComm α β)
    (fun _ hs ↦ isBounded_image_fst_and_snd.mp
      ⟨by simpa only [image_image, Equiv.prodComm_apply, Prod.fst_swap] using hs.image_snd,
        by simpa only [image_image, Equiv.prodComm_apply, Prod.snd_swap] using hs.image_fst⟩)
    (fun _ hs ↦ isBounded_image_fst_and_snd.mp
      ⟨by simpa only [image_image, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.fst_swap] using
          hs.image_snd,
        by simpa only [image_image, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.snd_swap] using
          hs.image_fst⟩)

/-- Underlying `Equiv` of `BornologyEquiv.prodComm` is `Equiv.prodComm α β`. -/
theorem prodComm_def {α β : Type*} [Bornology α] [Bornology β] :
    (prodComm : α × β ≃ᵇ β × α).toEquiv = Equiv.prodComm α β := rfl

/-- Pointwise evaluation of `BornologyEquiv.prodComm`. -/
@[simp, grind =]
theorem prodComm_apply {α β : Type*} [Bornology α] [Bornology β] (p : α × β) :
    (prodComm : α × β ≃ᵇ β × α) p = p.swap := rfl

/-- Pointwise evaluation of `BornologyEquiv.prodComm.symm`. -/
@[simp, grind =]
theorem prodComm_symm_apply {α β : Type*} [Bornology α] [Bornology β] (p : β × α) :
    (prodComm : α × β ≃ᵇ β × α).symm p = p.swap := rfl

/-- Associativity of binary product bornologies `(α × β) × γ ≃ᵇ α × (β × γ)`. -/
def prodAssoc {α β γ : Type*} [Bornology α] [Bornology β] [Bornology γ] :
    (α × β) × γ ≃ᵇ α × (β × γ) :=
  ofMapBounded (Equiv.prodAssoc α β γ)
    (fun _ hs ↦ isBounded_image_fst_and_snd.mp
      ⟨by simpa only [image_image, Equiv.prodAssoc_apply] using hs.image_fst.image_fst,
        isBounded_image_fst_and_snd.mp
          ⟨by simpa only [image_image, Equiv.prodAssoc_apply] using hs.image_fst.image_snd,
            by simpa only [image_image, Equiv.prodAssoc_apply] using hs.image_snd⟩⟩)
    (fun _ hs ↦ isBounded_image_fst_and_snd.mp
      ⟨isBounded_image_fst_and_snd.mp
          ⟨by simpa only [image_image, Equiv.prodAssoc_symm_apply] using hs.image_fst,
            by simpa only [image_image, Equiv.prodAssoc_symm_apply] using hs.image_snd.image_fst⟩,
        by simpa only [image_image, Equiv.prodAssoc_symm_apply] using hs.image_snd.image_snd⟩)

/-- Underlying `Equiv` of `BornologyEquiv.prodAssoc` is `Equiv.prodAssoc α β γ`. -/
theorem prodAssoc_def {α β γ : Type*} [Bornology α] [Bornology β] [Bornology γ] :
    (prodAssoc : (α × β) × γ ≃ᵇ α × (β × γ)).toEquiv = Equiv.prodAssoc α β γ := rfl

/-- Pointwise evaluation of `BornologyEquiv.prodAssoc`. -/
@[simp, grind =]
theorem prodAssoc_apply {α β γ : Type*} [Bornology α] [Bornology β] [Bornology γ]
    (p : (α × β) × γ) :
    (prodAssoc : (α × β) × γ ≃ᵇ α × (β × γ)) p = (p.1.1, (p.1.2, p.2)) := rfl

/-- Pointwise evaluation of `BornologyEquiv.prodAssoc.symm`. -/
@[simp, grind =]
theorem prodAssoc_symm_apply {α β γ : Type*} [Bornology α] [Bornology β] [Bornology γ]
    (p : α × (β × γ)) :
    (prodAssoc : (α × β) × γ ≃ᵇ α × (β × γ)).symm p = ((p.1, p.2.1), p.2.2) := rfl

/-- Congruence of binary product bornologies `α × β ≃ᵇ α' × β'`. -/
def prodCongr {α α' β β' : Type*} [Bornology α] [Bornology α'] [Bornology β] [Bornology β']
    (e₁ : α ≃ᵇ α') (e₂ : β ≃ᵇ β') : α × β ≃ᵇ α' × β' :=
  ofMapBounded (Equiv.prodCongr e₁.toEquiv e₂.toEquiv)
    (fun _ hs ↦ isBounded_image_fst_and_snd.mp
      ⟨by simpa only [image_image, Equiv.prodCongr_apply, Prod.map_fst, coe_toEquiv] using
          IsBounded.image e₁ hs.image_fst,
        by simpa only [image_image, Equiv.prodCongr_apply, Prod.map_snd, coe_toEquiv] using
          IsBounded.image e₂ hs.image_snd⟩)
    (fun _ hs ↦ isBounded_image_fst_and_snd.mp
      ⟨by simpa only [image_image, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_fst,
          coe_symm_toEquiv] using IsBounded.image e₁.symm hs.image_fst,
        by simpa only [image_image, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_snd,
          coe_symm_toEquiv] using IsBounded.image e₂.symm hs.image_snd⟩)

/-- Underlying `Equiv` of `BornologyEquiv.prodCongr e₁ e₂` is `Equiv.prodCongr`. -/
theorem prodCongr_def {α α' β β' : Type*} [Bornology α] [Bornology α'] [Bornology β]
    [Bornology β'] (e₁ : α ≃ᵇ α') (e₂ : β ≃ᵇ β') :
    (prodCongr e₁ e₂).toEquiv = Equiv.prodCongr e₁.toEquiv e₂.toEquiv := rfl

/-- Pointwise evaluation of `BornologyEquiv.prodCongr`. -/
@[simp, grind =]
theorem prodCongr_apply {α α' β β' : Type*} [Bornology α] [Bornology α'] [Bornology β]
    [Bornology β'] (e₁ : α ≃ᵇ α') (e₂ : β ≃ᵇ β') (p : α × β) :
    prodCongr e₁ e₂ p = (e₁ p.1, e₂ p.2) := rfl

/-- Pointwise evaluation of `(BornologyEquiv.prodCongr e₁ e₂).symm`. -/
@[simp, grind =]
theorem prodCongr_symm_apply {α α' β β' : Type*} [Bornology α] [Bornology α'] [Bornology β]
    [Bornology β'] (e₁ : α ≃ᵇ α') (e₂ : β ≃ᵇ β') (p : α' × β') :
    (prodCongr e₁ e₂).symm p = (e₁.symm p.1, e₂.symm p.2) := rfl

/-- Left unit bornological equivalence `PUnit × α ≃ᵇ α`. -/
def punitProd {α : Type*} [Bornology α] : PUnit × α ≃ᵇ α :=
  ofMapBounded (Equiv.punitProd α)
    (fun _ hs ↦ hs.image_snd)
    (fun _ hs ↦ isBounded_image_fst_and_snd.mp
      ⟨IsBounded.all _,
        by simpa only [image_image, Equiv.punitProd_symm_apply, image_id'] using hs⟩)

/-- Underlying `Equiv` of `BornologyEquiv.punitProd` is `Equiv.punitProd α`. -/
theorem punitProd_def {α : Type*} [Bornology α] :
    (punitProd : PUnit × α ≃ᵇ α).toEquiv = Equiv.punitProd α := rfl

/-- Pointwise evaluation of `BornologyEquiv.punitProd`. -/
@[simp, grind =]
theorem punitProd_apply {α : Type*} [Bornology α] (p : PUnit × α) :
    (punitProd : PUnit × α ≃ᵇ α) p = p.2 := rfl

/-- Pointwise evaluation of `BornologyEquiv.punitProd.symm`. -/
@[simp, grind =]
theorem punitProd_symm_apply {α : Type*} [Bornology α] (a : α) :
    (punitProd : PUnit × α ≃ᵇ α).symm a = (PUnit.unit, a) := rfl

/-- Right unit bornological equivalence `α × PUnit ≃ᵇ α`. -/
def prodPUnit {α : Type*} [Bornology α] : α × PUnit ≃ᵇ α :=
  ofMapBounded (Equiv.prodPUnit α)
    (fun _ hs ↦ hs.image_fst)
    (fun _ hs ↦ isBounded_image_fst_and_snd.mp
      ⟨by simpa only [image_image, Equiv.prodPUnit_symm_apply, image_id'] using hs,
        IsBounded.all _⟩)

/-- Underlying `Equiv` of `BornologyEquiv.prodPUnit` is `Equiv.prodPUnit α`. -/
theorem prodPUnit_def {α : Type*} [Bornology α] :
    (prodPUnit : α × PUnit ≃ᵇ α).toEquiv = Equiv.prodPUnit α := rfl

/-- Pointwise evaluation of `BornologyEquiv.prodPUnit`. -/
@[simp, grind =]
theorem prodPUnit_apply {α : Type*} [Bornology α] (p : α × PUnit) :
    (prodPUnit : α × PUnit ≃ᵇ α) p = p.1 := rfl

/-- Pointwise evaluation of `BornologyEquiv.prodPUnit.symm`. -/
@[simp, grind =]
theorem prodPUnit_symm_apply {α : Type*} [Bornology α] (a : α) :
    (prodPUnit : α × PUnit ≃ᵇ α).symm a = (a, PUnit.unit) := rfl

/-- Universe-lift bornological equivalence `ULift.{v} α ≃ᵇ α`. -/
def ulift {α : Type u} [Bornology α] : ULift.{v} α ≃ᵇ α :=
  ofMapBounded Equiv.ulift
    (fun _ hs ↦ isBounded_induced.mp hs)
    (fun _ hs ↦ isBounded_induced.mpr
      (by simpa only [image_image, Equiv.ulift_apply, Equiv.ulift_symm_apply, image_id'] using hs))

/-- Underlying `Equiv` of `BornologyEquiv.ulift` is `Equiv.ulift`. -/
theorem ulift_def {α : Type u} [Bornology α] :
    (ulift : ULift.{v} α ≃ᵇ α).toEquiv = Equiv.ulift := rfl

/-- Pointwise evaluation of `BornologyEquiv.ulift`. -/
@[simp, grind =]
theorem ulift_apply {α : Type u} [Bornology α] (x : ULift.{v} α) :
    (ulift : ULift.{v} α ≃ᵇ α) x = x.down := rfl

/-- Pointwise evaluation of `BornologyEquiv.ulift.symm`. -/
@[simp, grind =]
theorem ulift_symm_apply {α : Type u} [Bornology α] (a : α) :
    (ulift : ULift.{v} α ≃ᵇ α).symm a = ULift.up a := rfl

end StructuralEquivs

/-! ### Reflection and separation witnesses on `ℝ` -/

section RealWitnesses

/-- Negation `x ↦ -x` on Euclidean `ℝ` as a non-identity `BornologyEquiv`. -/
def negReal : ℝ ≃ᵇ ℝ :=
  ofMapBounded (Equiv.neg ℝ)
    (fun s hs ↦ by
      obtain ⟨r, hr⟩ := hs.subset_closedBall 0
      refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := r)).subset ?_
      rintro _ ⟨x, hxs, rfl⟩
      simpa only [Equiv.neg_apply, Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_neg] using
        Metric.mem_closedBall.mp (hr hxs))
    (fun s hs ↦ by
      obtain ⟨r, hr⟩ := hs.subset_closedBall 0
      refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := r)).subset ?_
      rintro _ ⟨x, hxs, rfl⟩
      change |-x - 0| ≤ r
      simpa only [sub_zero, abs_neg, Metric.mem_closedBall, Real.dist_eq] using hr hxs)

/-- Underlying `Equiv` of `BornologyEquiv.negReal` is `Equiv.neg ℝ`. -/
theorem negReal_def : negReal.toEquiv = Equiv.neg ℝ := rfl

/-- Pointwise evaluation of `BornologyEquiv.negReal`. -/
@[simp, grind =]
theorem negReal_apply (x : ℝ) : negReal x = -x := rfl

/-- Pointwise evaluation of `BornologyEquiv.negReal.symm`. -/
@[simp, grind =]
theorem negReal_symm_apply (x : ℝ) : negReal.symm x = -x := rfl

end RealWitnesses

end BornologyEquiv

open scoped BornologyEquiv

namespace Bornology

section RealEquivWitnesses

/-- Euclidean `ℝ` admits a non-identity bornological self-equivalence (`BornologyEquiv.negReal`). -/
theorem exists_ne_refl_bornologyEquiv_real :
    ∃ e : ℝ ≃ᵇ ℝ, e ≠ BornologyEquiv.refl ℝ := by
  refine ⟨BornologyEquiv.negReal, fun h ↦ ?_⟩
  have h1 : BornologyEquiv.negReal 1 = BornologyEquiv.refl ℝ 1 := congrArg (fun e ↦ e 1) h
  simp only [BornologyEquiv.negReal_apply, BornologyEquiv.refl_apply] at h1
  norm_num at h1

/-- The locally bounded bijection `id : (ℝ, ⊥) → ℝ` does not lift to a `BornologyEquiv`. -/
theorem not_exists_bornologyEquiv_id_bot_real :
    ¬ ∃ e : @BornologyEquiv ℝ ℝ ⊥ inferInstance, ⇑e = id := by
  rintro ⟨e, he⟩
  have hcob : @IsCoboundedMap ℝ ℝ ⊥ inferInstance id :=
    he ▸ @BornologyEquiv.isCoboundedMap ℝ ℝ ⊥ inferInstance e
  exact not_isCoboundedMap_id_bot_real hcob

/-- No `BornologyEquiv` exists between discrete `(ℝ, ⊥)` and Euclidean `ℝ`. -/
theorem isEmpty_bornologyEquiv_bot_real :
    IsEmpty (@BornologyEquiv ℝ ℝ ⊥ inferInstance) :=
  ⟨fun e ↦ not_discreteBornology_real (@BornologyEquiv.discreteBornology ℝ ℝ ⊥ inferInstance _ e)⟩

end RealEquivWitnesses

end Bornology
