module

public import PaperLib.GroupTheory.Presentation.HigmanEmbedding.Benign
public import Mathlib.GroupTheory.Torsion

import PaperLib.GroupTheory.GraphOfGroups.TorsionFree
import PaperLib.GroupTheory.Presentation.FinitelyPresented.Basic
import PaperLib.GroupTheory.Presentation.FinitelyPresented.Extension
import TauCeti.GroupTheory.HNNExtension

/-!
# Torsion-Free Benign Subgroups and Torsion-Free Higman Rope Trick

Refinement of `Subgroup.IsBenign` and Higman's Rope Trick from
`PaperLib.GroupTheory.Presentation.HigmanEmbedding.Benign` preserving `IsMulTorsionFree`:
every closure operation of benign subgroups (`of_fg`, `bot`, `top`, `inf`, `sup`,
`iSup_mulAut_zpow`, `comap_of_injective`, `map_of_injective`, `of_mulEquiv`, `prod`) and Higman's
Rope Trick preserve torsion-freeness of the ambient finitely presented overgroup.

## Main declarations

* `Group.AmalgProd.isMulTorsionFree`: `IsMulTorsionFree (Group.AmalgProd f₁ f₂)` when `G₁, G₂`
  are torsion-free and `f₁, f₂` are injective.
* `Subgroup.IsBenignTorsionFree`, `Subgroup.isBenignTorsionFree_def`,
  `Subgroup.isBenignTorsionFree_iff`, `Subgroup.isBenignTorsionFree_iff_type0`,
  `Subgroup.IsBenignTorsionFree.isBenign`.
* `Subgroup.IsBenignTorsionFree.{of_fg,bot,top,inf,sup,iSup_mulAut_zpow,comap_of_injective,
  map_of_injective,of_mulEquiv,prod}`: closure operations on torsion-free benign subgroups.
* `Subgroup.IsBenignTorsionFree.exists_torsionFree_fp_embedding_quotient`: torsion-free Higman
  Rope Trick embedding a torsion-free quotient `G ⧸ N` by a torsion-free benign normal subgroup
  into a torsion-free finitely presented group.
-/

public section

universe u v

open scoped Monoid.Coprod

namespace Group
namespace AmalgProd

/-- Any binary amalgamated free product `Group.AmalgProd f₁ f₂` of torsion-free groups along
injective boundary homomorphisms is torsion-free. -/
theorem isMulTorsionFree {H G₁ G₂ : Type*} [Group H] [Group G₁] [Group G₂]
    [IsMulTorsionFree G₁] [IsMulTorsionFree G₂] {f₁ : H →* G₁} {f₂ : H →* G₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) :
    IsMulTorsionFree (AmalgProd f₁ f₂) :=
  Group.IsPushoutSquare.isMulTorsionFree hf₁ hf₂ (isPushoutSquare f₁ f₂)

end AmalgProd
end Group

namespace Subgroup

section BenignTFDef

/-- A subgroup `H ≤ G` is **torsion-free benign** in `G` if `G` embeds into a **torsion-free**
finitely presented group `K : Type u` containing a finitely generated subgroup `L ≤ K` with
`ι(G) ∩ L = ι(H)`. -/
def IsBenignTorsionFree {G : Type u} [Group G] (H : Subgroup G) : Prop :=
  ∃ (K : Type u) (_ : Group K) (_ : Group.IsFinitelyPresented K) (_ : IsMulTorsionFree K)
    (ι : G →* K) (L : Subgroup K),
    Function.Injective ι ∧ Group.FG L ∧ ι.range ⊓ L = H.map ι

/-- Definitional unfolding of `Subgroup.IsBenignTorsionFree`. -/
lemma isBenignTorsionFree_def {G : Type u} [Group G] (H : Subgroup G) :
    H.IsBenignTorsionFree =
      (∃ (K : Type u) (_ : Group K) (_ : Group.IsFinitelyPresented K) (_ : IsMulTorsionFree K)
        (ι : G →* K) (L : Subgroup K),
        Function.Injective ι ∧ Group.FG L ∧ ι.range ⊓ L = H.map ι) := (rfl)

/-- Characterization of `Subgroup.IsBenignTorsionFree`. -/
@[simp, grind =]
lemma isBenignTorsionFree_iff {G : Type u} [Group G] (H : Subgroup G) :
    H.IsBenignTorsionFree ↔
      ∃ (K : Type u) (_ : Group K) (_ : Group.IsFinitelyPresented K) (_ : IsMulTorsionFree K)
        (ι : G →* K) (L : Subgroup K),
        Function.Injective ι ∧ Group.FG L ∧ ι.range ⊓ L = H.map ι := by rfl

private lemma map_range_inf_eq_tf {G K K' : Type*} [Group G] [Group K] [Group K']
    {ι : G →* K} {H : Subgroup G} {L : Subgroup K} (e : K ≃* K') (hEq : ι.range ⊓ L = H.map ι) :
    (e.toMonoidHom.comp ι).range ⊓ L.map e.toMonoidHom = H.map (e.toMonoidHom.comp ι) := by
  rw [← MonoidHom.map_range, ← Subgroup.map_inf_eq ι.range L e.toMonoidHom e.injective, hEq,
    Subgroup.map_map]

/-- Universe-lowering characterization of `Subgroup.IsBenignTorsionFree`. -/
theorem isBenignTorsionFree_iff_type0 {G : Type u} [Group G] {H : Subgroup G} :
    H.IsBenignTorsionFree ↔
      ∃ (K : Type) (_ : Group K) (_ : Group.IsFinitelyPresented K) (_ : IsMulTorsionFree K)
        (ι : G →* K) (L : Subgroup K),
        Function.Injective ι ∧ Group.FG L ∧ ι.range ⊓ L = H.map ι := by
  constructor
  · rintro ⟨K, _, _, _, ι, L, hι, hL, hEq⟩
    obtain ⟨n, s, hsfin, ⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := K)
    have : Finite s := hsfin.to_subtype
    have : IsMulTorsionFree (PresentedGroup s) :=
      e.symm.injective.isMulTorsionFree e.symm.toMonoidHom
    exact ⟨PresentedGroup s, inferInstance, inferInstance, inferInstance, e.toMonoidHom.comp ι,
      L.map e.toMonoidHom, e.injective.comp hι, inferInstance, map_range_inf_eq_tf e hEq⟩
  · rintro ⟨K, _, _, _, ι, L, hι, hL, hEq⟩
    let e : K ≃* ULift.{u} K := MulEquiv.ulift.symm
    have : Group.IsFinitelyPresented (ULift.{u} K) := Group.IsFinitelyPresented.equiv e
    have : IsMulTorsionFree (ULift.{u} K) := e.symm.injective.isMulTorsionFree e.symm.toMonoidHom
    exact ⟨ULift.{u} K, inferInstance, inferInstance, inferInstance, e.toMonoidHom.comp ι,
      L.map e.toMonoidHom, e.injective.comp hι, inferInstance, map_range_inf_eq_tf e hEq⟩

private lemma comap_eq_of_range_inf_eq_map_tf {G K : Type*} [Group G] [Group K]
    {ι : G →* K} (hι : Function.Injective ι) {H : Subgroup G} {L : Subgroup K}
    (hEq : ι.range ⊓ L = H.map ι) : L.comap ι = H := by
  ext g; refine ⟨fun hg ↦ ?_, fun hg ↦ (hEq.ge ⟨g, hg, rfl⟩).2⟩
  obtain ⟨g', hg', hgg'⟩ : ι g ∈ H.map ι := hEq ▸ ⟨⟨g, rfl⟩, hg⟩; exact hι hgg' ▸ hg'

private lemma fg_sup_tf {G : Type*} [Group G] {H K : Subgroup G}
    (hH : Group.FG H) (hK : Group.FG K) : Group.FG ↥(H ⊔ K) := by
  classical
  obtain ⟨S, hS⟩ := Subgroup.isMulFG_iff.mp hH; obtain ⟨T, hT⟩ := Subgroup.isMulFG_iff.mp hK
  exact Subgroup.isMulFG_iff.mpr ⟨S ∪ T, by rw [Finset.coe_union, Subgroup.closure_union, hS, hT]⟩

/-- Every torsion-free benign subgroup is benign. -/
theorem IsBenignTorsionFree.isBenign {G : Type u} [Group G] {H : Subgroup G}
    (hH : H.IsBenignTorsionFree) : H.IsBenign := by
  obtain ⟨K, _, _, _, ι, L, hι, hL, hEq⟩ := hH
  exact ⟨K, inferInstance, inferInstance, ι, L, hι, hL, hEq⟩

end BenignTFDef

section BenignTFClosure

/-- Every finitely generated subgroup of a torsion-free finitely presented group is torsion-free
benign. -/
theorem IsBenignTorsionFree.of_fg {G : Type u} [Group G] [Group.IsFinitelyPresented G]
    [IsMulTorsionFree G] {H : Subgroup G} [Group.FG H] : H.IsBenignTorsionFree :=
  ⟨G, inferInstance, inferInstance, inferInstance, MonoidHom.id G, H, Function.injective_id, ‹_›,
    by rw [MonoidHom.range_eq_top.mpr Function.surjective_id, top_inf_eq, Subgroup.map_id]⟩

/-- The trivial subgroup of a torsion-free finitely presented group is torsion-free benign. -/
theorem IsBenignTorsionFree.bot {G : Type u} [Group G] [Group.IsFinitelyPresented G]
    [IsMulTorsionFree G] : (⊥ : Subgroup G).IsBenignTorsionFree := IsBenignTorsionFree.of_fg

/-- The full subgroup `⊤` of a torsion-free finitely presented group is torsion-free benign. -/
theorem IsBenignTorsionFree.top {G : Type u} [Group G] [Group.IsFinitelyPresented G]
    [IsMulTorsionFree G] : (⊤ : Subgroup G).IsBenignTorsionFree := IsBenignTorsionFree.of_fg

private lemma isBenignTorsionFree_hnn_amalg_aux {G : Type u} [Group G]
    [Group.IsFinitelyPresented G] {H₁ H₂ H₃ : Subgroup G}
    (h₁ : H₁.IsBenignTorsionFree) (h₂ : H₂.IsBenignTorsionFree)
    (hpick : ∀ {M₁ M₂ : Type u} [Group M₁] [Group M₂] (L₁ : Subgroup M₁) (L₂ : Subgroup M₂)
      {ι₁ : G →* M₁} {ι₂ : G →* M₂}, Function.Injective ι₁ → Function.Injective ι₂ →
      L₁.comap ι₁ = H₁ → L₂.comap ι₂ = H₂ →
      let j₁ : G →* HNNExtension M₁ L₁ L₁ (MulEquiv.refl L₁) := HNNExtension.of.comp ι₁
      let j₂ : G →* HNNExtension M₂ L₂ L₂ (MulEquiv.refl L₂) := HNNExtension.of.comp ι₂
      let ιG : G →* Group.AmalgProd j₁ j₂ := (Group.AmalgProd.inl j₁ j₂).comp j₁
      ∃ L : Subgroup (Group.AmalgProd j₁ j₂), Group.FG L ∧ ιG.range ⊓ L = H₃.map ιG) :
    H₃.IsBenignTorsionFree := by
  obtain ⟨M₁, _, _, _, ι₁, L₁, hι₁, hL₁, hEq₁⟩ := h₁
  obtain ⟨M₂, _, _, _, ι₂, L₂, hι₂, hL₂, hEq₂⟩ := h₂
  have := Group.IsFinitelyPresented.hnnExtension (MulEquiv.refl L₁)
  have := Group.IsFinitelyPresented.hnnExtension (MulEquiv.refl L₂)
  have : IsMulTorsionFree (HNNExtension M₁ L₁ L₁ (MulEquiv.refl L₁)) :=
    HNNExtension.isMulTorsionFree
  have : IsMulTorsionFree (HNNExtension M₂ L₂ L₂ (MulEquiv.refl L₂)) :=
    HNNExtension.isMulTorsionFree
  let j₁ : G →* HNNExtension M₁ L₁ L₁ (MulEquiv.refl L₁) := HNNExtension.of.comp ι₁
  let j₂ : G →* HNNExtension M₂ L₂ L₂ (MulEquiv.refl L₂) := HNNExtension.of.comp ι₂
  have hj₁ := (HNNExtension.of_injective (φ := MulEquiv.refl L₁)).comp hι₁
  have hj₂ := (HNNExtension.of_injective (φ := MulEquiv.refl L₂)).comp hι₂
  have := Group.IsFinitelyPresented.amalgProd j₁ j₂
  have : IsMulTorsionFree (Group.AmalgProd j₁ j₂) := Group.AmalgProd.isMulTorsionFree hj₁ hj₂
  obtain ⟨L, hLfg, hLeq⟩ := hpick L₁ L₂ hι₁ hι₂ (comap_eq_of_range_inf_eq_map_tf hι₁ hEq₁)
    (comap_eq_of_range_inf_eq_map_tf hι₂ hEq₂)
  exact ⟨Group.AmalgProd j₁ j₂, inferInstance, inferInstance, inferInstance,
    (Group.AmalgProd.inl j₁ j₂).comp j₁, L, (Group.AmalgProd.inl_injective hj₁ hj₂).comp hj₁,
    hLfg, hLeq⟩

/-- The intersection of two torsion-free benign subgroups of a finitely presented group is
torsion-free benign. -/
theorem IsBenignTorsionFree.inf {G : Type u} [Group G] [Group.IsFinitelyPresented G]
    {H₁ H₂ : Subgroup G} (h₁ : H₁.IsBenignTorsionFree) (h₂ : H₂.IsBenignTorsionFree) :
    (H₁ ⊓ H₂).IsBenignTorsionFree :=
  isBenignTorsionFree_hnn_amalg_aux h₁ h₂ <| by
    intro _ _ _ _ L₁ L₂ ι₁ ι₂ hι₁ hι₂ hC₁ hC₂ j₁ j₂ ιG
    exact ⟨ιG.range.map (MulAut.conj (Group.AmalgProd.inl j₁ j₂ HNNExtension.t *
        Group.AmalgProd.inr j₁ j₂ HNNExtension.t)⁻¹).toMonoidHom, inferInstance,
      by simpa [hC₁, hC₂] using Group.AmalgProd.inf_range_conj_mul_hnn L₁ L₂ hι₁ hι₂⟩

/-- The join of two torsion-free benign subgroups of a finitely presented group is torsion-free
benign. -/
theorem IsBenignTorsionFree.sup {G : Type u} [Group G] [Group.IsFinitelyPresented G]
    {H₁ H₂ : Subgroup G} (h₁ : H₁.IsBenignTorsionFree) (h₂ : H₂.IsBenignTorsionFree) :
    (H₁ ⊔ H₂).IsBenignTorsionFree :=
  isBenignTorsionFree_hnn_amalg_aux h₁ h₂ <| by
    intro _ _ _ _ L₁ L₂ ι₁ ι₂ hι₁ hι₂ hC₁ hC₂ j₁ j₂ ιG
    exact ⟨ιG.range.map (MulAut.conj (Group.AmalgProd.inl j₁ j₂ HNNExtension.t)⁻¹).toMonoidHom ⊔
      ιG.range.map (MulAut.conj (Group.AmalgProd.inr j₁ j₂ HNNExtension.t)⁻¹).toMonoidHom,
      fg_sup_tf inferInstance inferInstance,
      by simpa [hC₁, hC₂] using Group.AmalgProd.inf_range_sup_conj_hnn L₁ L₂ hι₁ hι₂⟩

/-- The join of all `ℤ`-power images of a torsion-free benign subgroup of a torsion-free finitely
presented group under `θ : MulAut G` is torsion-free benign. -/
theorem IsBenignTorsionFree.iSup_mulAut_zpow {G : Type u} [Group G] [Group.IsFinitelyPresented G]
    [IsMulTorsionFree G] {H : Subgroup G} (hH : H.IsBenignTorsionFree) (θ : MulAut G) :
    (⨆ k : ℤ, H.map (θ ^ k).toMonoidHom).IsBenignTorsionFree := by
  obtain ⟨M, _, _, _, ι, L, hι, hL, hEq⟩ := hH
  have hC := comap_eq_of_range_inf_eq_map_tf hι hEq
  let φ : Multiplicative ℤ →* MulAut G := zpowersHom (MulAut G) θ
  have := Group.IsFinitelyPresented.hnnExtension (MulEquiv.refl L)
  have : IsMulTorsionFree (G ⋊[φ] Multiplicative ℤ) := SemidirectProduct.isMulTorsionFree
  have : IsMulTorsionFree (HNNExtension M L L (MulEquiv.refl L)) :=
    HNNExtension.isMulTorsionFree
  let f₁ : G →* G ⋊[φ] Multiplicative ℤ := SemidirectProduct.inl
  let f₂ : G →* HNNExtension M L L (MulEquiv.refl L) := HNNExtension.of.comp ι
  have hf₂ := (HNNExtension.of_injective (φ := MulEquiv.refl L)).comp hι
  have := Group.IsFinitelyPresented.amalgProd f₁ f₂
  have : IsMulTorsionFree (Group.AmalgProd f₁ f₂) :=
    Group.AmalgProd.isMulTorsionFree SemidirectProduct.inl_injective hf₂
  let ιG : G →* Group.AmalgProd f₁ f₂ := (Group.AmalgProd.inl f₁ f₂).comp f₁
  let s := Group.AmalgProd.inl f₁ f₂ (SemidirectProduct.inr (Multiplicative.ofAdd 1))
  let τ := Group.AmalgProd.inr f₁ f₂ HNNExtension.t
  have hzfg : Group.FG (Subgroup.zpowers s) := inferInstance
  refine ⟨Group.AmalgProd f₁ f₂, inferInstance, inferInstance, inferInstance, ιG,
    ιG.range.map (MulAut.conj τ⁻¹).toMonoidHom ⊔ Subgroup.zpowers s,
    (Group.AmalgProd.inl_injective SemidirectProduct.inl_injective hf₂).comp
      SemidirectProduct.inl_injective, fg_sup_tf inferInstance hzfg, ?_⟩
  simpa [hC] using Group.AmalgProd.inf_range_sup_zpowers_conj_hnn L hι θ

/-- Preimages of torsion-free benign subgroups under injective homomorphisms are torsion-free
benign. -/
theorem IsBenignTorsionFree.comap_of_injective {G : Type u} {G' : Type v} [Group G] [Group G']
    {f : G →* G'} (hf : Function.Injective f) {H' : Subgroup G'} (hH' : H'.IsBenignTorsionFree) :
    (H'.comap f).IsBenignTorsionFree := by
  rw [isBenignTorsionFree_iff_type0] at hH' ⊢
  obtain ⟨K, _, _, _, ι, L, hι, hL, hEq⟩ := hH'
  refine ⟨K, inferInstance, inferInstance, inferInstance, ι.comp f, L, hι.comp hf, hL, ?_⟩
  ext x
  refine ⟨fun ⟨⟨g, hg⟩, hxL⟩ ↦ ?_, fun ⟨g, hg, hx⟩ ↦ ⟨⟨g, hx⟩, hx ▸ (hEq.ge ⟨f g, hg, rfl⟩).2⟩⟩
  obtain ⟨y, hyH', hy⟩ : ι (f g) ∈ H'.map ι := hEq ▸ ⟨⟨f g, rfl⟩, hg ▸ hxL⟩
  exact ⟨g, show f g ∈ H' by rw [← hι hy]; exact hyH', hg⟩

/-- Images of torsion-free benign subgroups of a finitely generated group under an injective
homomorphism into a torsion-free finitely presented group are torsion-free benign. -/
theorem IsBenignTorsionFree.map_of_injective {G : Type u} {G' : Type v} [Group G] [Group G']
    [Group.FG G] [Group.IsFinitelyPresented G'] [IsMulTorsionFree G']
    {f : G →* G'} (hf : Function.Injective f) {H : Subgroup G} (hH : H.IsBenignTorsionFree) :
    (H.map f).IsBenignTorsionFree := by
  rw [isBenignTorsionFree_iff_type0] at hH
  obtain ⟨K, _, _, _, ι, L, hι, hL, hEq⟩ := hH
  let P := Group.AmalgProd f ι; have := Group.IsFinitelyPresented.amalgProd f ι
  have : IsMulTorsionFree P := Group.AmalgProd.isMulTorsionFree hf hι
  let in₁ : G' →* P := Group.AmalgProd.inl f ι; let in₂ : K →* P := Group.AmalgProd.inr f ι
  have hin₁ := Group.AmalgProd.inl_injective hf hι; have hin₂ := Group.AmalgProd.inr_injective hf hι
  obtain ⟨n, s, hsfin, ⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := P)
  have : Finite s := hsfin.to_subtype
  have : IsMulTorsionFree (PresentedGroup s) := e.symm.injective.isMulTorsionFree e.symm.toMonoidHom
  have hPeq : in₁.range ⊓ L.map in₂ = (H.map f).map in₁ := by
    rw [show in₁.range ⊓ L.map in₂ = (in₁.range ⊓ in₂.range) ⊓ L.map in₂ by
        rw [inf_assoc, inf_eq_right.mpr (Subgroup.map_le_range in₂ L)],
      Group.AmalgProd.inf_range_eq hf hι, Group.AmalgProd.inl_comp, ← MonoidHom.map_range,
      ← Subgroup.map_inf_eq ι.range L in₂ hin₂, hEq, Subgroup.map_map,
      ← Group.AmalgProd.inl_comp, ← Subgroup.map_map]
  exact isBenignTorsionFree_iff_type0.mpr ⟨PresentedGroup s, inferInstance, inferInstance,
    inferInstance, e.toMonoidHom.comp in₁, (L.map in₂).map e.toMonoidHom, e.injective.comp hin₁,
    inferInstance, map_range_inf_eq_tf e hPeq⟩

/-- Torsion-free benignness transfers across group isomorphisms. -/
theorem IsBenignTorsionFree.of_mulEquiv {G : Type u} {G' : Type v} [Group G] [Group G']
    (e : G ≃* G') {H : Subgroup G} (hH : H.IsBenignTorsionFree) :
    (H.map e.toMonoidHom).IsBenignTorsionFree := by
  rw [show H.map e.toMonoidHom = H.comap e.symm.toMonoidHom from by
    ext y; exact ⟨fun ⟨x, hx, h⟩ ↦ by simpa [← h] using hx,
      fun h ↦ ⟨e.symm y, h, e.apply_symm_apply y⟩⟩]
  exact hH.comap_of_injective e.symm.injective

/-- The direct product `H₁.prod H₂` of torsion-free benign subgroups of torsion-free finitely
presented groups is torsion-free benign. -/
theorem IsBenignTorsionFree.prod {G₁ G₂ : Type u} [Group G₁] [Group G₂]
    [Group.IsFinitelyPresented G₁] [Group.IsFinitelyPresented G₂]
    [IsMulTorsionFree G₁] [IsMulTorsionFree G₂]
    {H₁ : Subgroup G₁} {H₂ : Subgroup G₂}
    (h₁ : H₁.IsBenignTorsionFree) (h₂ : H₂.IsBenignTorsionFree) :
    (H₁.prod H₂).IsBenignTorsionFree := by
  have : IsMulTorsionFree (G₁ × G₂) :=
    IsMulTorsionFree.of_not_isOfFinOrder fun ⟨a, b⟩ hne hfin ↦ by
      obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
      have ha : a ^ n = 1 := congrArg Prod.fst hpow
      have hb : b ^ n = 1 := congrArg Prod.snd hpow
      exact hne (Prod.ext ((pow_eq_one_iff_left hn.ne').mp ha)
        ((pow_eq_one_iff_left hn.ne').mp hb))
  have hEq : H₁.prod H₂ = H₁.map (MonoidHom.inl G₁ G₂) ⊔ H₂.map (MonoidHom.inr G₁ G₂) := by
    refine le_antisymm ?_ (sup_le (by rintro _ ⟨a, ha, rfl⟩; exact ⟨ha, H₂.one_mem⟩)
      (by rintro _ ⟨b, hb, rfl⟩; exact ⟨H₁.one_mem, hb⟩))
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    rw [show (a, b) = (a, 1) * (1, b) by simp]
    exact mul_mem (Subgroup.mem_sup_left ⟨a, ha, rfl⟩) (Subgroup.mem_sup_right ⟨b, hb, rfl⟩)
  rw [hEq]
  exact (h₁.map_of_injective (Prod.mk_left_injective 1)).sup
    (h₂.map_of_injective (Prod.mk_right_injective 1))

end BenignTFClosure

section TorsionFreeRopeTrick
open HNNExtension

private lemma injective_lift_hnn_self_tf {G K : Type*} [Group G] [Group K]
    (L : Subgroup K) {ι : G →* K} (hι : Function.Injective ι) :
    let N : Subgroup G := L.comap ι
    let j₁ : G →* HNNExtension K L L (MulEquiv.refl L) := of.comp ι
    let t : HNNExtension K L L (MulEquiv.refl L) := HNNExtension.t (φ := MulEquiv.refl L)
    let j₂ : G →* HNNExtension K L L (MulEquiv.refl L) := (MulAut.conj t⁻¹).toMonoidHom.comp j₁
    have hcomm : j₁.comp N.subtype = j₂.comp N.subtype := by
      ext ⟨g, hg⟩
      simpa [j₁, j₂, MulAut.conj_apply] using equiv_symm_eq_conj (φ := MulEquiv.refl L) ⟨ι g, hg⟩
    Function.Injective (Group.AmalgProd.lift j₁ j₂ hcomm) := by
  intro N j₁ t j₂ hcomm
  let Φ := Group.AmalgProd.lift j₁ j₂ hcomm
  have hj₁ : Function.Injective j₁ := (of_injective (φ := MulEquiv.refl L)).comp hι
  have hstep : ∀ (k : ℕ) (ls : List (G ⊕ G)) (g : G), ls.length < k →
      Group.AmalgProd.IsAlternatingReduced N.subtype N.subtype (Sum.inr g :: ls) →
      ∃ w' : NormalWord.ReducedWord K L L, w'.head = 1 ∧ w'.toList ≠ [] ∧
        w'.prod (MulEquiv.refl L) =
          Φ (Group.AmalgProd.eval N.subtype N.subtype (Sum.inr g :: ls)) := by
    intro k; induction k with
    | zero => intro _ _ h; omega
    | succ k ih =>
      intro ls g hlen hr
      have hgL : ι g ∉ L := fun hL ↦ hr.2 (Sum.inr g) (by simp) ⟨⟨g, hL⟩, rfl⟩
      match ls with
      | [] =>
        refine ⟨{ head := 1, toList := [(-1, ι g), (1, 1)],
                  chain := List.isChain_cons_cons.mpr ⟨fun h ↦ (hgL h).elim,
                    List.isChain_singleton _⟩ },
          rfl, by simp, by simp [NormalWord.ReducedWord.prod, Φ, j₁, j₂, t, mul_assoc]⟩
      | Sum.inr _ :: _ => exact False.elim ((List.isChain_cons_cons.mp hr.1).1 (by simp))
      | Sum.inl g' :: [] =>
        refine ⟨{ head := 1, toList := [(-1, ι g), (1, ι g')],
                  chain := List.isChain_cons_cons.mpr ⟨fun h ↦ (hgL h).elim,
                    List.isChain_singleton _⟩ },
          rfl, by simp, by simp [NormalWord.ReducedWord.prod, Φ, j₁, j₂, t, mul_assoc]⟩
      | Sum.inl _ :: Sum.inl _ :: _ =>
        exact False.elim ((List.isChain_cons_cons.mp (List.isChain_cons.mp hr.1).2).1 (by simp))
      | Sum.inl g' :: Sum.inr g'' :: rest =>
        have hg'L : ι g' ∉ L := fun hL ↦ hr.2 (Sum.inl g') (by simp) ⟨⟨g', hL⟩, rfl⟩
        obtain ⟨w', hw'h, -, hw'p⟩ := ih rest g'' (by simp at hlen; omega)
          ⟨(List.isChain_cons.mp (List.isChain_cons.mp hr.1).2).2,
            fun u hu ↦ hr.2 u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))⟩
        refine ⟨{ head := 1, toList := (-1, ι g) :: (1, ι g') :: w'.toList,
                  chain := List.isChain_cons_cons.mpr ⟨fun h ↦ (hgL h).elim,
                    List.isChain_cons.mpr ⟨fun _ _ h ↦ (hg'L h).elim, w'.chain⟩⟩ },
          rfl, by simp, ?_⟩
        simp only [NormalWord.ReducedWord.prod, hw'h, map_one, one_mul] at hw'p
        simp only [NormalWord.ReducedWord.prod, map_one, one_mul, List.map_cons, List.prod_cons,
          Units.val_neg, Units.val_one, zpow_neg, zpow_one, Group.AmalgProd.eval_cons,
          Sum.elim_inr, Sum.elim_inl, map_mul, Φ, Group.AmalgProd.lift_inr,
          Group.AmalgProd.lift_inl]
        rw [hw'p]; simp [Group.AmalgProd.eval_cons, Φ, j₁, j₂, t, mul_assoc]
  rw [injective_iff_map_eq_one]; intro w hw
  obtain ⟨n, l, hred, rfl⟩ :=
    Group.AmalgProd.exists_base_mul_alternatingReduced N.subtype_injective N.subtype_injective w
  rcases hl : l with _ | ⟨x, rest⟩
  · have hn1 : (n : G) = 1 := hj₁ (by simpa [Φ, hl] using hw); simp [hn1]
  · exfalso; have hred1 := hl ▸ hred
    have heval : Φ (Group.AmalgProd.eval N.subtype N.subtype (x :: rest)) = (j₁ n)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by simpa [Φ, hl, map_mul] using hw)
    cases x with
    | inr g =>
      obtain ⟨w', -, hw'ne, hw'p⟩ := hstep (rest.length + 1) rest g (Nat.lt_succ_self _) hred1
      exact hw'ne (ReducedWord.toList_eq_nil_of_mem_of_range (MulEquiv.refl L) w'
        ⟨(ι n)⁻¹, by rw [hw'p, heval, map_inv]; rfl⟩)
    | inl g =>
      rcases rest with _ | ⟨y, rest'⟩
      · have h1 : j₁ (n.1 * g) = 1 := by simpa [Φ, hl, map_mul] using hw
        exact hred1.2 (Sum.inl g) (by simp) ⟨⟨g,
          (eq_inv_of_mul_eq_one_right (hj₁ (h1.trans (map_one j₁).symm))) ▸ N.inv_mem n.2⟩, rfl⟩
      · cases y with
        | inl _ => exact (List.isChain_cons_cons.mp hred1.1).1 (by simp)
        | inr g' =>
          obtain ⟨w', hw'h, hw'ne, hw'p⟩ := hstep (rest'.length + 1) rest' g' (Nat.lt_succ_self _)
            ⟨(List.isChain_cons.mp hred1.1).2, fun u hu ↦ hred1.2 u (List.mem_cons_of_mem _ hu)⟩
          let w'' : NormalWord.ReducedWord K L L :=
            { head := ι g, toList := w'.toList, chain := w'.chain }
          refine hw'ne (ReducedWord.toList_eq_nil_of_mem_of_range (MulEquiv.refl L) w''
            ⟨(ι n)⁻¹, ?_⟩)
          simp only [NormalWord.ReducedWord.prod, hw'h, map_one, one_mul] at hw'p
          have hmul : w''.prod (MulEquiv.refl L) = (j₁ n)⁻¹ := by
            rw [← heval]; simp only [w'', NormalWord.ReducedWord.prod, Group.AmalgProd.eval_cons,
              Sum.elim_inl, map_mul, Φ, Group.AmalgProd.lift_inl]; rw [hw'p]
            simp [Group.AmalgProd.eval_cons, Φ, j₁]
          rw [hmul, map_inv]; rfl

private def conjMulSubgroup_tf {A B : Type*} [Group A] [Group B] (s : B) (f₁ f₂ : A →* B)
    (hcomm : ∀ a b, f₁ a * f₂ b = f₂ b * f₁ a) : Subgroup A where
  carrier := {a : A | s * f₁ a * s⁻¹ = f₁ a * f₂ a}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb ↦ by
    simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢
    calc s * (f₁ a * f₁ b) * s⁻¹ = (s * f₁ a * s⁻¹) * (s * f₁ b * s⁻¹) := by group
      _ = f₁ a * (f₂ a * f₁ b) * f₂ b := by rw [ha, hb]; group
      _ = f₁ a * (f₁ b * f₂ a) * f₂ b := by rw [hcomm]
      _ = f₁ a * f₁ b * (f₂ a * f₂ b) := by group
  inv_mem' := fun {a} ha ↦ by
    simp only [Set.mem_ofPred_eq, map_inv] at ha ⊢
    have hinv := congrArg Inv.inv ha
    rw [show (s * f₁ a * s⁻¹)⁻¹ = s * (f₁ a)⁻¹ * s⁻¹ by group, mul_inv_rev] at hinv
    exact hinv.trans (by simpa [map_inv] using (hcomm a⁻¹ a⁻¹).symm)

private lemma ropeTrick_hnn_core_tf {G K₁ : Type u} [Group G] [Group K₁]
    [Group.IsFinitelyPresented G] [Group.IsFinitelyPresented K₁] {N : Subgroup G} [N.Normal]
    {j₁ j₂ : G →* K₁} (hcomm : j₁.comp N.subtype = j₂.comp N.subtype)
    (hΦ_inj : Function.Injective (Group.AmalgProd.lift j₁ j₂ hcomm)) :
    ∃ (A₀ B₀ : Subgroup (K₁ × (G ⧸ N))) (φ₀ : A₀ ≃* B₀),
      Group.IsFinitelyPresented (HNNExtension (K₁ × (G ⧸ N)) A₀ B₀ φ₀) ∧
      Function.Injective ((HNNExtension.of (φ := φ₀)).comp (MonoidHom.inr K₁ (G ⧸ N))) := by
  let Φ := Group.AmalgProd.lift j₁ j₂ hcomm; let M : Subgroup K₁ := Φ.range
  let eAM : Group.AmalgProd N.subtype N.subtype ≃* M := MonoidHom.ofInjective hΦ_inj
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  have hcommQ : q.comp N.subtype = (1 : G →* G ⧸ N).comp N.subtype := by
    ext ⟨n, hn⟩; exact (QuotientGroup.eq_one_iff n).mpr hn
  let ψ : M →* G ⧸ N := (Group.AmalgProd.lift q 1 hcommQ).comp eAM.symm.toMonoidHom
  have hΦ₁ : ∀ g, Φ (Group.AmalgProd.inl N.subtype N.subtype g) = j₁ g :=
    Group.AmalgProd.lift_inl j₁ j₂ hcomm
  have hΦ₂ : ∀ g, Φ (Group.AmalgProd.inr N.subtype N.subtype g) = j₂ g :=
    Group.AmalgProd.lift_inr j₁ j₂ hcomm
  have hψ₁ : ∀ g, ψ ⟨j₁ g, _, hΦ₁ g⟩ = q g := fun g ↦ by
    have he := eAM.injective <| Subtype.ext <|
      (congrArg Subtype.val (eAM.apply_symm_apply ⟨j₁ g, _, hΦ₁ g⟩)).trans (hΦ₁ g).symm
    simp [ψ, he]
  have hψ₂ : ∀ g, ψ ⟨j₂ g, _, hΦ₂ g⟩ = 1 := fun g ↦ by
    have he := eAM.injective <| Subtype.ext <|
      (congrArg Subtype.val (eAM.apply_symm_apply ⟨j₂ g, _, hΦ₂ g⟩)).trans (hΦ₂ g).symm
    simp [ψ, he]
  let A₀ : Subgroup (K₁ × (G ⧸ N)) := M.map (MonoidHom.inl K₁ (G ⧸ N))
  let B₀ : Subgroup (K₁ × (G ⧸ N)) := (MonoidHom.prod M.subtype ψ).range
  have heMA : Function.Injective ((MonoidHom.inl K₁ (G ⧸ N)).comp M.subtype) :=
    (Prod.mk_left_injective 1).comp M.subtype_injective
  have heMB : Function.Injective (MonoidHom.prod M.subtype ψ) := fun _ _ h ↦
    M.subtype_injective (congrArg Prod.fst h)
  let eA₀ : M ≃* A₀ := (MonoidHom.ofInjective heMA).trans
    (MulEquiv.subgroupCongr (by ext ⟨k, x⟩; simp [A₀]))
  let φ₀ : A₀ ≃* B₀ := eA₀.symm.trans (MonoidHom.ofInjective heMB)
  have hφ₀_apply : ∀ m : M, (φ₀ ⟨(m.1, 1), ⟨m.1, m.2, rfl⟩⟩ : K₁ × (G ⧸ N)) = (m.1, ψ m) := by
    intro m; have h1 : eA₀.symm ⟨(m.1, 1), ⟨m.1, m.2, rfl⟩⟩ = m :=
      eA₀.injective (Subtype.ext (congrArg Subtype.val (eA₀.apply_symm_apply _)))
    change ((MonoidHom.ofInjective heMB) (eA₀.symm _) : K₁ × (G ⧸ N)) = _; rw [h1]; rfl
  let E := HNNExtension (K₁ × (G ⧸ N)) A₀ B₀ φ₀; let s : E := t (φ := φ₀)
  let P₀ := (K₁ × G) ∗ Multiplicative ℤ; let inl' : K₁ × G →* P₀ := Monoid.Coprod.inl
  let s₀ : P₀ := Monoid.Coprod.inr (Multiplicative.ofAdd 1)
  let π : P₀ →* E :=
    Monoid.Coprod.lift (of.comp (MonoidHom.prodMap (MonoidHom.id K₁) q)) (zpowersHom E s)
  have hπ_s₀ : π s₀ = s := (Monoid.Coprod.lift_apply_inr _ _ _).trans (by simp)
  have hπ_surj : Function.Surjective π := fun x ↦ by
    induction x using induction_on with
    | of p =>
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective N p.2
      exact ⟨inl' (p.1, g), by change of (p.1, q g) = _; rw [show q g = p.2 from hg]⟩
    | t => exact ⟨s₀, hπ_s₀⟩
    | mul _ _ ih₁ ih₂ =>
      obtain ⟨w₁, rfl⟩ := ih₁; obtain ⟨w₂, rfl⟩ := ih₂; exact ⟨w₁ * w₂, map_mul π w₁ w₂⟩
    | inv _ ih => obtain ⟨w, rfl⟩ := ih; exact ⟨w⁻¹, map_inv π w⟩
  obtain ⟨SG, hSGcl, hSGfin⟩ := Group.fg_iff.mp (Group.IsFinitelyPresented.fg G)
  let r₁ : G → P₀ := fun g ↦ s₀ * inl' (j₁ g, 1) * s₀⁻¹ * (inl' (j₁ g, g))⁻¹
  let r₂ : G → P₀ := fun g ↦ s₀ * inl' (j₂ g, 1) * s₀⁻¹ * (inl' (j₂ g, 1))⁻¹
  have hE_fp : Group.IsFinitelyPresented E := by
    refine Group.IsFinitelyPresented.of_surjective π hπ_surj
      ⟨r₁ '' SG ∪ r₂ '' SG, (hSGfin.image r₁).union (hSGfin.image r₂), ?_⟩
    set W := Subgroup.normalClosure (r₁ '' SG ∪ r₂ '' SG)
    refine le_antisymm (Subgroup.normalClosure_le_normal ?_) ?_
    · have hπ_inl : ∀ k g', π (inl' (k, g')) = of (k, q g') := fun _ _ ↦ rfl
      rintro _ (⟨g, -, rfl⟩ | ⟨g, -, rfl⟩)
      · change π (r₁ g) = 1
        have hc := equiv_eq_conj (φ := φ₀) ⟨(j₁ g, 1), ⟨j₁ g, ⟨_, hΦ₁ g⟩, rfl⟩⟩
        rw [hφ₀_apply ⟨j₁ g, _, hΦ₁ g⟩, hψ₁ g] at hc
        simp only [r₁, map_mul, map_inv, hπ_s₀, hπ_inl, map_one]
        rw [show s * of (j₁ g, 1) * s⁻¹ = of (j₁ g, q g) from hc.symm, mul_inv_cancel]
      · change π (r₂ g) = 1
        have hc := equiv_eq_conj (φ := φ₀) ⟨(j₂ g, 1), ⟨j₂ g, ⟨_, hΦ₂ g⟩, rfl⟩⟩
        rw [hφ₀_apply ⟨j₂ g, _, hΦ₂ g⟩, hψ₂ g] at hc
        simp only [r₂, map_mul, map_inv, hπ_s₀, hπ_inl, map_one]
        rw [show s * of (j₂ g, 1) * s⁻¹ = of (j₂ g, 1) from hc.symm, mul_inv_cancel]
    · let p := QuotientGroup.mk' W; let sQ : P₀ ⧸ W := p s₀
      let ι₁ : K₁ →* P₀ ⧸ W := p.comp (inl'.comp (MonoidHom.inl K₁ G))
      let ι₂ : G →* P₀ ⧸ W := p.comp (inl'.comp (MonoidHom.inr K₁ G))
      have hcomm12 : ∀ (k : K₁) (g : G), ι₁ k * ι₂ g = ι₂ g * ι₁ k := fun k g ↦ by
        simp only [ι₁, ι₂, MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply,
          ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
      have hrel1 : ∀ g : G, sQ * ι₁ (j₁ g) * sQ⁻¹ = ι₁ (j₁ g) * ι₂ g := fun g ↦
        (show ⊤ ≤ conjMulSubgroup_tf sQ (ι₁.comp j₁) ι₂ (fun a b ↦ hcomm12 (j₁ a) b) by
          rw [← hSGcl, Subgroup.closure_le]; intro g hg
          have h1 : p (r₁ g) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inl ⟨g, hg, rfl⟩))
          have hp_eq : p (inl' (j₁ g, g)) = ι₁ (j₁ g) * ι₂ g := by
            simp only [ι₁, ι₂, MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply,
              ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
          exact mul_inv_eq_one.mp (by simpa [r₁, sQ, hp_eq, ι₁, map_mul, map_inv] using h1))
          (Subgroup.mem_top g)
      have hrel2 : ∀ g : G, sQ * ι₁ (j₂ g) * sQ⁻¹ = ι₁ (j₂ g) := fun g ↦ by
        have hle : ⊤ ≤ conjMulSubgroup_tf sQ (ι₁.comp j₂) 1 (fun _ _ ↦ by simp) := by
          rw [← hSGcl, Subgroup.closure_le]; intro g hg
          have h1 : p (r₂ g) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inr ⟨g, hg, rfl⟩))
          exact show sQ * ι₁ (j₂ g) * sQ⁻¹ = ι₁ (j₂ g) * 1 by
            simpa [r₂, sQ, ι₁, map_mul, map_inv, mul_inv_eq_one] using h1
        simpa [conjMulSubgroup_tf] using hle (Subgroup.mem_top g)
      have hN_ker : N ≤ ι₂.ker := fun n hn ↦ by
        rw [MonoidHom.mem_ker]; have h1 := hrel1 n
        rw [show j₁ n = j₂ n from DFunLike.congr_fun hcomm ⟨n, hn⟩, hrel2 n] at h1
        exact mul_left_cancel (h1.symm.trans (mul_one _).symm)
      let ι₂' : G ⧸ N →* P₀ ⧸ W := QuotientGroup.lift N ι₂ hN_ker
      have hcomm12' : ∀ (k : K₁) (x : G ⧸ N), ι₁ k * ι₂' x = ι₂' x * ι₁ k := fun k x ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x; exact hcomm12 k g
      let f : K₁ × (G ⧸ N) →* P₀ ⧸ W :=
        { toFun := fun z ↦ ι₁ z.1 * ι₂' z.2, map_one' := by simp
          map_mul' := fun z₁ z₂ ↦ by
            simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
            calc ι₁ z₁.1 * ι₁ z₂.1 * (ι₂' z₁.2 * ι₂' z₂.2)
                = ι₁ z₁.1 * (ι₁ z₂.1 * ι₂' z₁.2) * ι₂' z₂.2 := by group
              _ = ι₁ z₁.1 * (ι₂' z₁.2 * ι₁ z₂.1) * ι₂' z₂.2 := by rw [hcomm12']
              _ = ι₁ z₁.1 * ι₂' z₁.2 * (ι₁ z₂.1 * ι₂' z₂.2) := by group }
      have hM_rel : ∀ m : M, sQ * ι₁ m.1 * sQ⁻¹ = ι₁ m.1 * ι₂' (ψ m) := by
        let M' := conjMulSubgroup_tf sQ (ι₁.comp M.subtype) (ι₂'.comp ψ)
          (fun a b ↦ hcomm12' a.1 (ψ b))
        have hM'_top : ∀ a : Group.AmalgProd N.subtype N.subtype, eAM a ∈ M' := fun a ↦ by
          induction a using Group.AmalgProd.induction_on with
          | inl g =>
            rw [show eAM (Group.AmalgProd.inl _ _ g) = ⟨j₁ g, _, hΦ₁ g⟩ from Subtype.ext (hΦ₁ g)]
            change sQ * ι₁ (j₁ g) * sQ⁻¹ = ι₁ (j₁ g) * ι₂' (ψ ⟨j₁ g, _⟩); rw [hψ₁ g]; exact hrel1 g
          | inr g =>
            rw [show eAM (Group.AmalgProd.inr _ _ g) = ⟨j₂ g, _, hΦ₂ g⟩ from Subtype.ext (hΦ₂ g)]
            change sQ * ι₁ (j₂ g) * sQ⁻¹ = ι₁ (j₂ g) * ι₂' (ψ ⟨j₂ g, _⟩)
            rw [hψ₂ g, map_one, mul_one]; exact hrel2 g
          | mul _ _ iha ihb => rw [map_mul]; exact M'.mul_mem iha ihb
        exact fun m ↦ by simpa [M', conjMulSubgroup_tf] using hM'_top (eAM.symm m)
      have hHNN_rel : ∀ a : A₀, sQ * f a.1 = f (φ₀ a).1 * sQ := by
        rintro ⟨_, m, hm, rfl⟩
        change sQ * f (m, 1) = f (φ₀ ⟨(m, 1), ⟨m, hm, rfl⟩⟩).1 * sQ
        rw [hφ₀_apply ⟨m, hm⟩]; have h1 := hM_rel ⟨m, hm⟩
        simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, map_one, mul_one]
        calc sQ * ι₁ m = sQ * ι₁ m * sQ⁻¹ * sQ := by group
          _ = ι₁ m * ι₂' (ψ ⟨m, hm⟩) * sQ := by rw [h1]
      let σ : E →* P₀ ⧸ W := lift f sQ hHNN_rel
      have hσπ : σ.comp π = p := Monoid.Coprod.hom_ext
        (by ext ⟨k, g⟩; change ι₁ k * ι₂ g = p (inl' (k, g))
            simp only [ι₁, ι₂, MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply,
              ← map_mul, Prod.mk_mul_mk, mul_one, one_mul])
        (MonoidHom.ext_mint (by change σ (π s₀) = p s₀; rw [hπ_s₀]; exact lift_t f sQ hHNN_rel))
      intro w hw; rw [← QuotientGroup.ker_mk' W, MonoidHom.mem_ker]
      change p w = 1; rw [← hσπ, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hw, map_one]
  exact ⟨A₀, B₀, φ₀, hE_fp, (of_injective (φ := φ₀)).comp (Prod.mk_right_injective 1)⟩

/-- **Torsion-free Higman Rope Trick**: if `N` is a torsion-free benign normal subgroup of a
finitely presented group `G` such that the quotient `G ⧸ N` is torsion-free, then `G ⧸ N` embeds
into a **torsion-free** finitely presented group `E`. -/
theorem IsBenignTorsionFree.exists_torsionFree_fp_embedding_quotient {G : Type u} [Group G]
    [Group.IsFinitelyPresented G] {N : Subgroup G} [N.Normal] [IsMulTorsionFree (G ⧸ N)]
    (hN : N.IsBenignTorsionFree) :
    ∃ (E : Type u) (_ : Group E) (_ : Group.IsFinitelyPresented E) (_ : IsMulTorsionFree E)
      (j : G ⧸ N →* E), Function.Injective j := by
  obtain ⟨K, _, _, _, ι, L, hι, hL, hEq⟩ := hN
  have hLN : L.comap ι = N := comap_eq_of_range_inf_eq_map_tf hι hEq
  let K₁ := HNNExtension K L L (MulEquiv.refl L)
  have := Group.IsFinitelyPresented.hnnExtension (MulEquiv.refl L)
  have : IsMulTorsionFree K₁ := HNNExtension.isMulTorsionFree
  let j₁ : G →* K₁ := HNNExtension.of.comp ι
  let t : K₁ := HNNExtension.t (φ := MulEquiv.refl L)
  let j₂ : G →* K₁ := (MulAut.conj t⁻¹).toMonoidHom.comp j₁
  have hcomm : j₁.comp N.subtype = j₂.comp N.subtype := by
    ext ⟨n, hn⟩; simpa [j₁, j₂, t, MulAut.conj_apply] using
      HNNExtension.equiv_symm_eq_conj (φ := MulEquiv.refl L) ⟨ι n, hLN.ge hn⟩
  obtain ⟨A₀, B₀, φ₀, hE_fp, hj⟩ := ropeTrick_hnn_core_tf hcomm
    (by subst hLN; exact injective_lift_hnn_self_tf L hι)
  have : IsMulTorsionFree (K₁ × (G ⧸ N)) :=
    IsMulTorsionFree.of_not_isOfFinOrder fun ⟨a, b⟩ hne hfin ↦ by
      obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
      exact hne (Prod.ext ((pow_eq_one_iff_left hn.ne').mp (congrArg Prod.fst hpow))
        ((pow_eq_one_iff_left hn.ne').mp (congrArg Prod.snd hpow)))
  exact ⟨HNNExtension (K₁ × (G ⧸ N)) A₀ B₀ φ₀, inferInstance, hE_fp,
    HNNExtension.isMulTorsionFree, HNNExtension.of.comp (MonoidHom.inr K₁ (G ⧸ N)), hj⟩

end TorsionFreeRopeTrick
end Subgroup
