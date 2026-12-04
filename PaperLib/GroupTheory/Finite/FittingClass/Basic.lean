module

public import PaperLib.GroupTheory.Finite.FittingClass.Defs

import Mathlib.Data.ULift
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Fitting Radicals, Products, Closures, and Elementary Injector Theory

This module develops the general theory of Fitting radicals, Fitting products, Fitting closures,
prime supports, and elementary properties of $\mathfrak{F}$-maximal subgroups and
$\mathfrak{F}$-injectors on finite groups, continuing
`PaperLib.GroupTheory.Finite.FittingClass.Defs`.

## Main definitions

- `PaperLib.GroupClass.IsFittingClass.fittingRadicalQuotientEquiv`: quotient isomorphism
  `G ⧸ fittingRadical ℭ G ≃* H ⧸ fittingRadical ℭ H` induced by a group isomorphism `G ≃* H`.

## Main results

- **Fitting radicals and products (`\label{thm:fitting-class-basic-radicals}`)**:
  `PaperLib.GroupClass.IsFittingClass.fittingRadical_map_equiv`,
  `PaperLib.GroupClass.IsFittingClass.characteristic_fittingRadical`,
  `PaperLib.GroupClass.IsNonemptyFittingClass.mem_fittingRadical`,
  `PaperLib.GroupClass.IsNonemptyFittingClass.le_fittingRadical_iff`,
  `PaperLib.GroupClass.IsNonemptyFittingClass.fittingRadical_eq_top_iff`,
  `PaperLib.GroupClass.IsNonemptyFittingClass.fittingRadical_of_normal`,
  `PaperLib.GroupClass.IsNonemptyFittingClass.fittingRadical_of_isSubnormal`,
  `PaperLib.GroupClass.IsNonemptyFittingClass.map_subtype_fittingRadical_of_isSubnormal`,
  `PaperLib.GroupClass.le_fittingProduct_left`, `PaperLib.GroupClass.fittingProduct_mono_right`,
  `PaperLib.GroupClass.isNonemptyFittingClass_fittingProduct`,
  `PaperLib.GroupClass.isNonemptyFittingClass_iterFittingPow`,
  `PaperLib.GroupClass.IsNonemptyFittingClass.fittingRadical_quotient_fittingRadical`,
  `PaperLib.GroupClass.IsNonemptyFittingClass.comap_fittingRadical_quotient`,
  `PaperLib.GroupClass.IsNonemptyFittingClass.fittingProduct_assoc_of_finite`.
- **Fitting closure, canonical radicals, and prime support
  (`\label{thm:fitting-class-basic-closure-support}`)**:
  `PaperLib.GroupClass.isFittingClass_fittingClosure`, `PaperLib.GroupClass.le_fittingClosure`,
  `PaperLib.GroupClass.fittingClosure_le_iff`, `PaperLib.GroupClass.fittingClosure_mono`,
  `PaperLib.GroupClass.fittingClosure_eq_self_of_isFittingClass`,
  `PaperLib.GroupClass.isNonemptyFittingClass_fittingClosure`,
  `PaperLib.GroupClass.fittingRadical_nilpotentClass_eq_fittingSubgroup`,
  `PaperLib.GroupClass.fittingRadical_solvableClass_eq_solvableRadical`,
  `PaperLib.GroupClass.fittingRadical_piGroupClass_eq_piCore`,
  `PaperLib.GroupClass.fittingRadical_pGroupClass_eq_pCore`,
  `PaperLib.GroupClass.isPiGroup_primeSupport_of_mem`,
  `PaperLib.GroupClass.primeSupport_subset_iff`,
  `PaperLib.GroupClass.primeSupport_mono`, `PaperLib.GroupClass.primeSupport_piGroupClass`,
  `PaperLib.GroupClass.primeSupport_pGroupClass`, `PaperLib.GroupClass.primeSupport_nilpotentClass`,
  `PaperLib.GroupClass.primeSupport_solvableClass`,
  `PaperLib.GroupClass.primeSupport_trivialGroupClass`, `PaperLib.GroupClass.primeSupport_top`.
- **Elementary properties of $\mathfrak{F}$-injectors
  (`\label{prop:fitting-class-basic-injector}`)**:
  `PaperLib.Subgroup.isFMaximal_map_mulEquiv_iff`, `PaperLib.Subgroup.IsFMaximal.conj_smul`,
  `PaperLib.Subgroup.IsFInjector.isFMaximal`,
  `PaperLib.Subgroup.IsFInjector.subgroupOf_of_isSubnormal`,
  `PaperLib.Subgroup.isFInjector_map_mulEquiv_iff`, `PaperLib.Subgroup.IsFInjector.conj_smul`,
  `PaperLib.Subgroup.isFInjector_of_forall_coatom`,
  `PaperLib.Subgroup.isFInjector_of_forall_maximal_normal`,
  `PaperLib.Subgroup.exists_le_isFMaximal`,
  `PaperLib.GroupClass.IsNonemptyFittingClass.isFInjector_top_iff`,
  `PaperLib.GroupClass.IsNonemptyFittingClass.eq_top_of_isFInjector`,
  `PaperLib.GroupClass.IsNonemptyFittingClass.fittingRadical_le_of_isFInjector`,
  `PaperLib.GroupClass.IsNonemptyFittingClass.le_of_isFMaximal_of_quotientClosed`,
  `PaperLib.GroupClass.IsNonemptyFittingClass.isFInjector_iff_map_quotient_of_quotientClosed`.

## References

- K. Doerk and T. Hawkes, *Finite Soluble Groups*, De Gruyter Expositions in Mathematics 4,
  Walter de Gruyter, Berlin, 1992, doi:10.1515/9783110870138.
- A. Ballester-Bolinches and L. M. Ezquerro, *Classes of Finite Groups*, Mathematics and Its
  Applications 584, Springer, Dordrecht, 2006, doi:10.1007/1-4020-4719-3.
- B. Fischer, W. Gaschütz, and B. Hartley, *Injektoren endlicher auflösbarer Gruppen*,
  Math. Z. 102 (1967), 337–339, doi:10.1007/bf01111070.
-/

public section

open scoped Pointwise

universe u

namespace PaperLib

private noncomputable def mapSubtypeMulEquiv {G : Type*} [Group G] {H : Subgroup G}
    (K : Subgroup H) : K ≃* ↥(K.map H.subtype) :=
  (MonoidHom.ofInjective (f := H.subtype.comp K.subtype)
      (H.subtype_injective.comp K.subtype_injective)).trans
    (MulEquiv.subgroupCongr (by rw [MonoidHom.range_comp, Subgroup.range_subtype]))

/-! ### 1. Basic properties of Fitting radicals and products -/

namespace GroupClass

section FittingRadicalBasic

variable {ℭ ℭ₁ ℭ₂ ℭ₂' ℭ₃ : GroupClass.{u}}

private lemma fittingRadical_map_equiv_le_of_iso
    (hiso : ∀ {A B : Type u} [Group A] [Group B], (A ≃* B) → ℭ A → ℭ B)
    {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    (fittingRadical ℭ G).map e.toMonoidHom ≤ fittingRadical ℭ H := by
  rw [Subgroup.map_le_iff_le_comap, fittingRadical_le_iff]
  intro N _ hCN
  have : (N.map e.toMonoidHom).Normal := Subgroup.Normal.map ‹_› e.toMonoidHom e.surjective
  exact Subgroup.map_le_iff_le_comap.mp
    (le_fittingRadical_of_normal (N.map e.toMonoidHom) (hiso (e.subgroupMap N) hCN))

/-- Group isomorphisms transport the $\mathfrak{F}$-radical whenever $\mathfrak{F}$ is a Fitting
class (without requiring nonemptiness). -/
theorem IsFittingClass.fittingRadical_map_equiv (hℭ : IsFittingClass ℭ)
    {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    (fittingRadical ℭ G).map e.toMonoidHom = fittingRadical ℭ H :=
  le_antisymm (fittingRadical_map_equiv_le_of_iso (fun f ↦ hℭ.of_mulEquiv f) e) <| calc
    fittingRadical ℭ H =
        ((fittingRadical ℭ H).map e.symm.toMonoidHom).map e.toMonoidHom := by
      simp [Subgroup.map_map]
    _ ≤ (fittingRadical ℭ G).map e.toMonoidHom :=
      Subgroup.map_mono (fittingRadical_map_equiv_le_of_iso (fun f ↦ hℭ.of_mulEquiv f) e.symm)

/-- A group isomorphism $e : G \simeq^* H$ induces $G / G_{\mathfrak{F}} \simeq^*
H / H_{\mathfrak{F}}$ for any Fitting class $\mathfrak{F}$. -/
noncomputable def IsFittingClass.fittingRadicalQuotientEquiv (hℭ : IsFittingClass ℭ)
    {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    (G ⧸ fittingRadical ℭ G) ≃* (H ⧸ fittingRadical ℭ H) :=
  QuotientGroup.congr (fittingRadical ℭ G) (fittingRadical ℭ H) e
    (hℭ.fittingRadical_map_equiv e)

/-- For a Fitting class $\mathfrak{F}$, the radical $G_{\mathfrak{F}}$ is characteristic in $G$.
-/
theorem IsFittingClass.characteristic_fittingRadical (hℭ : IsFittingClass ℭ)
    (G : Type u) [Group G] : (fittingRadical ℭ G).Characteristic :=
  Subgroup.characteristic_iff_map_eq.mpr fun ϕ ↦ hℭ.fittingRadical_map_equiv ϕ

private lemma isNormal_and_mem_sup_of_normalJoinClosed
    (hJoin : IsNormalJoinClosed ℭ) {G : Type u} [Group G] [Finite G]
    (s : Finset (Subgroup G))
    (hnorm : ∀ N ∈ s, N.Normal) (hmem : ∀ N ∈ s, ℭ N)
    (h1 : ℭ (⊥ : Subgroup G)) :
    (⨆ N ∈ s, N).Normal ∧ ℭ ↥(⨆ N ∈ s, N) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (⨆ N ∈ (∅ : Finset (Subgroup G)), N) = ⊥ by simp]
    exact ⟨inferInstance, h1⟩
  | insert a s _ ih =>
    have haNorm : a.Normal := hnorm a (Finset.mem_insert_self a s)
    have haMem : ℭ a := hmem a (Finset.mem_insert_self a s)
    obtain ⟨hsNorm, hsMem⟩ := ih (fun N hN ↦ hnorm N (Finset.mem_insert_of_mem hN))
      (fun N hN ↦ hmem N (Finset.mem_insert_of_mem hN))
    rw [Finset.iSup_insert]
    exact ⟨Subgroup.sup_normal _ _, hJoin.sup_of_normal a (⨆ N ∈ s, N) haMem hsMem⟩

/-- In a finite group $G$, the $\mathfrak{F}$-radical $G_{\mathfrak{F}}$ with respect to a
nonempty Fitting class $\mathfrak{F}$ belongs to $\mathfrak{F}$. -/
theorem IsNonemptyFittingClass.mem_fittingRadical (hℭ : IsNonemptyFittingClass ℭ)
    {G : Type u} [Group G] [Finite G] : ℭ (fittingRadical ℭ G) := by
  classical
  let S : Set (Subgroup G) := {N : Subgroup G | ∃ (_ : N.Normal), ℭ N}
  have hfin : S.Finite := Set.toFinite S
  have heq : fittingRadical ℭ G = ⨆ N ∈ hfin.toFinset, N := by
    rw [fittingRadical_def, sSup_eq_iSup]
    refine iSup_congr fun N ↦ ?_
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S]
  have hbot : ℭ (⊥ : Subgroup G) := hℭ.of_subsingleton _
  have hrec := isNormal_and_mem_sup_of_normalJoinClosed hℭ.isNormalJoinClosed hfin.toFinset
    (fun N hN ↦ (hfin.mem_toFinset.mp hN).1)
    (fun N hN ↦ (hfin.mem_toFinset.mp hN).2) hbot
  rw [← heq] at hrec
  exact hrec.2

/-- In a finite group $G$ and nonempty Fitting class $\mathfrak{F}$, a normal subgroup
$N \trianglelefteq G$ satisfies $N \le G_{\mathfrak{F}}$ if and only if $N \in \mathfrak{F}$. -/
theorem IsNonemptyFittingClass.le_fittingRadical_iff (hℭ : IsNonemptyFittingClass ℭ)
    {G : Type u} [Group G] [Finite G] {N : Subgroup G} [N.Normal] :
    N ≤ fittingRadical ℭ G ↔ ℭ N := by
  refine ⟨fun hle ↦ ?_, le_fittingRadical_of_normal N⟩
  have hNnorm : (N.subgroupOf (fittingRadical ℭ G)).Normal := Subgroup.normal_subgroupOf
  have hFmem : ℭ (fittingRadical ℭ G) := hℭ.mem_fittingRadical
  exact hℭ.of_mulEquiv (Subgroup.subgroupOfEquivOfLe hle)
    (hℭ.of_normal (N.subgroupOf (fittingRadical ℭ G)) hFmem)

/-- In a finite group $G$ and nonempty Fitting class $\mathfrak{F}$, $G_{\mathfrak{F}} = \top$
if and only if $G \in \mathfrak{F}$. -/
theorem IsNonemptyFittingClass.fittingRadical_eq_top_iff (hℭ : IsNonemptyFittingClass ℭ)
    {G : Type u} [Group G] [Finite G] :
    fittingRadical ℭ G = ⊤ ↔ ℭ G := by
  rw [← top_le_iff, hℭ.le_fittingRadical_iff]
  exact hℭ.congr Subgroup.topEquiv

/-- Subnormal radical formula (normal case): for a normal subgroup $N \trianglelefteq G$ of a finite
group $G$ and a nonempty Fitting class $\mathfrak{F}$, $N_{\mathfrak{F}} = N \cap
G_{\mathfrak{F}}$ (as `fittingRadical ℭ N = (fittingRadical ℭ G).subgroupOf N`). -/
theorem IsNonemptyFittingClass.fittingRadical_of_normal (hℭ : IsNonemptyFittingClass ℭ)
    {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal] :
    fittingRadical ℭ N = (fittingRadical ℭ G).subgroupOf N := by
  apply le_antisymm
  · let F := fittingRadical ℭ N
    let F' : Subgroup G := F.map N.subtype
    have hFchar : F.Characteristic := hℭ.isFittingClass.characteristic_fittingRadical N
    have hF'norm : F'.Normal := ConjAct.normal_of_characteristic_of_normal
    have hF'mem : ℭ F' :=
      hℭ.of_mulEquiv (mapSubtypeMulEquiv F) hℭ.mem_fittingRadical
    have hF'le : F' ≤ fittingRadical ℭ G := le_fittingRadical_of_normal F' hF'mem
    exact fun x hx ↦ hF'le ⟨x, hx, rfl⟩
  · have hnorm_sub : ((fittingRadical ℭ G).subgroupOf N).Normal := Subgroup.normal_subgroupOf
    refine le_fittingRadical_of_normal ((fittingRadical ℭ G).subgroupOf N) ?_
    let K : Subgroup (fittingRadical ℭ G) := N.subgroupOf (fittingRadical ℭ G)
    have hKnorm : K.Normal := Subgroup.normal_subgroupOf
    have hKmem : ℭ K := hℭ.of_normal K hℭ.mem_fittingRadical
    let e : K ≃* ↥((fittingRadical ℭ G).subgroupOf N) :=
      { toFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, x.1.2⟩
        invFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, x.1.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    exact hℭ.of_mulEquiv e hKmem

/-- Subnormal radical formula: for a subnormal subgroup $K \trianglelefteq\trianglelefteq G$ of a
finite group $G$ and a nonempty Fitting class $\mathfrak{F}$, $K_{\mathfrak{F}} = K \cap
G_{\mathfrak{F}}$ (as `fittingRadical ℭ K = (fittingRadical ℭ G).subgroupOf K`). -/
theorem IsNonemptyFittingClass.fittingRadical_of_isSubnormal (hℭ : IsNonemptyFittingClass ℭ)
    {G : Type u} [Group G] [Finite G] {K : Subgroup G} (hsub : K.IsSubnormal) :
    fittingRadical ℭ K = (fittingRadical ℭ G).subgroupOf K := by
  induction hsub with
  | top =>
    have heq : (fittingRadical ℭ ↥(⊤ : Subgroup G)).map Subgroup.topEquiv.toMonoidHom =
        fittingRadical ℭ G :=
      hℭ.isFittingClass.fittingRadical_map_equiv Subgroup.topEquiv
    rw [← Subgroup.comap_map_eq_self_of_injective
      (f := (Subgroup.topEquiv (G := G)).toMonoidHom) Subgroup.topEquiv.injective
      (fittingRadical ℭ ↥(⊤ : Subgroup G)), heq]
    ext x
    rfl
  | step A B hAB _ hAnorm ih =>
    have : (A.subgroupOf B).Normal := hAnorm
    let e : A ≃* ↥(A.subgroupOf B) := (Subgroup.subgroupOfEquivOfLe hAB).symm
    have hrad_e := hℭ.isFittingClass.fittingRadical_map_equiv e
    have heq1 : fittingRadical ℭ ↥(A.subgroupOf B) =
        (fittingRadical ℭ B).subgroupOf (A.subgroupOf B) :=
      hℭ.fittingRadical_of_normal (A.subgroupOf B)
    rw [ih] at heq1
    have hmap_back : fittingRadical ℭ A =
        (((fittingRadical ℭ G).subgroupOf B).subgroupOf (A.subgroupOf B)).comap e.toMonoidHom := by
      rw [← heq1, ← hrad_e, Subgroup.comap_map_eq_self_of_injective e.injective]
    rw [hmap_back]
    ext a
    rfl

/-- Mapped subnormal radical formula: $(K_{\mathfrak{F}}) \hookrightarrow G$ equals
$K \sqcap G_{\mathfrak{F}}$. -/
theorem IsNonemptyFittingClass.map_subtype_fittingRadical_of_isSubnormal
    (hℭ : IsNonemptyFittingClass ℭ) {G : Type u} [Group G] [Finite G]
    {K : Subgroup G} (hsub : K.IsSubnormal) :
    (fittingRadical ℭ K).map K.subtype = K ⊓ fittingRadical ℭ G := by
  rw [hℭ.fittingRadical_of_isSubnormal hsub]
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype, Subgroup.mem_inf]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨hyx ▸ y.2, hyx ▸ hy⟩, fun ⟨hxK, hxF⟩ ↦ ⟨⟨x, hxK⟩, hxF, rfl⟩⟩

/-- Every Fitting class $\mathfrak{F}$ is contained in $\mathfrak{F}\mathfrak{H}$ whenever
$\mathfrak{H}$ contains all trivial groups (`IsGroupClass`). -/
theorem le_fittingProduct_left (hℭ₁ : IsFittingClass ℭ₁) (hℭ₂ : IsGroupClass ℭ₂) :
    ℭ₁ ≤ fittingProduct ℭ₁ ℭ₂ := by
  intro G _ hG
  rw [fittingProduct_apply]
  have htop : fittingRadical ℭ₁ G = ⊤ :=
    top_unique (le_fittingRadical_of_normal ⊤ (hℭ₁.of_mulEquiv Subgroup.topEquiv.symm hG))
  have : Subsingleton (G ⧸ fittingRadical ℭ₁ G) := by
    rw [htop]
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective ⊤ a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective ⊤ b
    exact QuotientGroup.eq.mpr (Subgroup.mem_top _)
  exact hℭ₂.of_subsingleton _

/-- Monotonicity of the Fitting product in its right argument. -/
theorem fittingProduct_mono_right (h : ℭ₂ ≤ ℭ₂') :
    fittingProduct ℭ₁ ℭ₂ ≤ fittingProduct ℭ₁ ℭ₂' :=
  fun G _ hG ↦ (fittingProduct_apply ℭ₁ ℭ₂' G).mpr
    (apply_le h _ ((fittingProduct_apply ℭ₁ ℭ₂ G).mp hG))

private noncomputable def normalQuotientEquivQuotientMap {G : Type u} [Group G]
    (N F : Subgroup G) [F.Normal] :
    (N ⧸ F.subgroupOf N) ≃* ↥(N.map (QuotientGroup.mk' F)) := by
  let φ : N →* G ⧸ F := (QuotientGroup.mk' F).comp N.subtype
  have hker : φ.ker = F.subgroupOf N := by
    ext x
    change QuotientGroup.mk' F (x : G) = 1 ↔ (x : G) ∈ F
    exact QuotientGroup.eq_one_iff (x : G)
  have hrange : φ.range = N.map (QuotientGroup.mk' F) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    ((QuotientGroup.quotientKerEquivRange φ).trans (MulEquiv.subgroupCongr hrange))

/-- The Fitting product $\mathfrak{F}\mathfrak{H}$ of two nonempty Fitting classes is a nonempty
Fitting class. -/
theorem isNonemptyFittingClass_fittingProduct (h₁ : IsNonemptyFittingClass ℭ₁)
    (h₂ : IsNonemptyFittingClass ℭ₂) :
    IsNonemptyFittingClass (fittingProduct ℭ₁ ℭ₂) := by
  refine isNonemptyFittingClass_iff.mpr
    ⟨isGroupClass_iff.mpr ⟨fun G _ _ ↦ ?_, fun e hG ↦ ?_⟩, ?_, ?_⟩
  · rw [fittingProduct_apply]
    have : Subsingleton (G ⧸ fittingRadical ℭ₁ G) := by
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ a
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ b
      rw [Subsingleton.elim x y]
    exact h₂.of_subsingleton _
  · rw [fittingProduct_apply] at hG ⊢
    exact h₂.of_mulEquiv (h₁.isFittingClass.fittingRadicalQuotientEquiv e) hG
  · rw [isSnClosed_iff]
    intro G _ _ N _ hG
    rw [fittingProduct_apply] at hG ⊢
    have heq : fittingRadical ℭ₁ N = (fittingRadical ℭ₁ G).subgroupOf N :=
      h₁.fittingRadical_of_normal N
    let q := QuotientGroup.mk' (fittingRadical ℭ₁ G)
    have hNmapNorm : (N.map q).Normal := Subgroup.Normal.map ‹_› q (QuotientGroup.mk'_surjective _)
    have hmemQ : ℭ₂ ↥(N.map q) := h₂.of_normal (N.map q) hG
    let e : (N ⧸ fittingRadical ℭ₁ N) ≃* ↥(N.map q) :=
      (QuotientGroup.quotientMulEquivOfEq heq).trans
        (normalQuotientEquivQuotientMap N (fittingRadical ℭ₁ G))
    exact h₂.of_mulEquiv e.symm hmemQ
  · rw [isNormalJoinClosed_iff]
    intro G _ _ N₁ N₂ _ _ hN₁ hN₂
    rw [fittingProduct_apply] at hN₁ hN₂ ⊢
    let M : Subgroup G := N₁ ⊔ N₂
    let M₁ : Subgroup M := N₁.subgroupOf M
    let M₂ : Subgroup M := N₂.subgroupOf M
    have hM₁_norm : M₁.Normal := Subgroup.normal_subgroupOf
    have hM₂_norm : M₂.Normal := Subgroup.normal_subgroupOf
    let e₁ : M₁ ≃* N₁ := Subgroup.subgroupOfEquivOfLe le_sup_left
    let e₂ : M₂ ≃* N₂ := Subgroup.subgroupOfEquivOfLe le_sup_right
    have hM₁_quot : ℭ₂ (M₁ ⧸ fittingRadical ℭ₁ M₁) :=
      h₂.of_mulEquiv (h₁.isFittingClass.fittingRadicalQuotientEquiv e₁).symm hN₁
    have hM₂_quot : ℭ₂ (M₂ ⧸ fittingRadical ℭ₁ M₂) :=
      h₂.of_mulEquiv (h₁.isFittingClass.fittingRadicalQuotientEquiv e₂).symm hN₂
    let F := fittingRadical ℭ₁ M
    let q := QuotientGroup.mk' F
    have hF₁ : fittingRadical ℭ₁ M₁ = F.subgroupOf M₁ := h₁.fittingRadical_of_normal M₁
    have hF₂ : fittingRadical ℭ₁ M₂ = F.subgroupOf M₂ := h₁.fittingRadical_of_normal M₂
    have hQ₁_norm : (M₁.map q).Normal :=
      Subgroup.Normal.map hM₁_norm q (QuotientGroup.mk'_surjective _)
    have hQ₂_norm : (M₂.map q).Normal :=
      Subgroup.Normal.map hM₂_norm q (QuotientGroup.mk'_surjective _)
    have hQ₁_mem : ℭ₂ ↥(M₁.map q) :=
      h₂.of_mulEquiv ((QuotientGroup.quotientMulEquivOfEq hF₁).trans
        (normalQuotientEquivQuotientMap M₁ F)) hM₁_quot
    have hQ₂_mem : ℭ₂ ↥(M₂.map q) :=
      h₂.of_mulEquiv ((QuotientGroup.quotientMulEquivOfEq hF₂).trans
        (normalQuotientEquivQuotientMap M₂ F)) hM₂_quot
    have hsup_M : M₁ ⊔ M₂ = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨x, hx⟩ _
      change x ∈ (N₁ ⊔ N₂ : Subgroup G) at hx
      rw [← SetLike.mem_coe, Subgroup.mul_normal N₁ N₂] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      exact Subgroup.mul_mem _
        (Subgroup.mem_sup_left (show (⟨a, Subgroup.mem_sup_left ha⟩ : M) ∈ M₁ from ha))
        (Subgroup.mem_sup_right (show (⟨b, Subgroup.mem_sup_right hb⟩ : M) ∈ M₂ from hb))
    have hsup_Q : (M₁.map q) ⊔ (M₂.map q) = ⊤ := by
      rw [← Subgroup.map_sup, hsup_M, Subgroup.map_top,
        MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective F)]
    exact h₂.of_mulEquiv ((MulEquiv.subgroupCongr hsup_Q).trans Subgroup.topEquiv)
      (h₂.sup_of_normal (M₁.map q) (M₂.map q) hQ₁_mem hQ₂_mem)

/-- Every iterated Fitting power $\mathfrak{F}^k$ of a nonempty Fitting class is a nonempty Fitting
class. -/
theorem isNonemptyFittingClass_iterFittingPow (hℭ : IsNonemptyFittingClass ℭ) (k : ℕ) :
    IsNonemptyFittingClass (iterFittingPow ℭ k) := by
  induction k with
  | zero =>
    rw [iterFittingPow_zero]
    exact isNonemptyFittingClass_trivialGroupClass
  | succ k ih =>
    rw [iterFittingPow_succ]
    exact isNonemptyFittingClass_fittingProduct ih hℭ

/-- Quotient radical identity (pullback form): in a finite group $G$ for nonempty Fitting classes
$\mathfrak{F}, \mathfrak{H}$, the preimage of $(G / G_{\mathfrak{F}})_{\mathfrak{H}}$ under
$\pi : G \twoheadrightarrow G / G_{\mathfrak{F}}$ equals $G_{\mathfrak{F}\mathfrak{H}}$. -/
theorem IsNonemptyFittingClass.comap_fittingRadical_quotient (h₁ : IsNonemptyFittingClass ℭ₁)
    (h₂ : IsNonemptyFittingClass ℭ₂) {G : Type u} [Group G] [Finite G] :
    (fittingRadical ℭ₂ (G ⧸ fittingRadical ℭ₁ G)).comap (QuotientGroup.mk' (fittingRadical ℭ₁ G)) =
      fittingRadical (fittingProduct ℭ₁ ℭ₂) G := by
  let F := fittingRadical ℭ₁ G
  let q := QuotientGroup.mk' F
  let Q := fittingRadical ℭ₂ (G ⧸ F)
  have hprod : IsNonemptyFittingClass (fittingProduct ℭ₁ ℭ₂) :=
    isNonemptyFittingClass_fittingProduct h₁ h₂
  have hF_le : F ≤ fittingRadical (fittingProduct ℭ₁ ℭ₂) G :=
    le_fittingRadical_of_normal F
      (apply_le (le_fittingProduct_left h₁.isFittingClass h₂.isGroupClass) F
        h₁.mem_fittingRadical)
  have hQuotEquiv : ∀ (K : Subgroup G) [K.Normal], F ≤ K →
      ((K ⧸ F.subgroupOf K) ≃* ↥(K.map q)) :=
    fun K _ _ ↦ normalQuotientEquivQuotientMap K F
  have hK_iff : ∀ (K : Subgroup G) [K.Normal], F ≤ K →
      (fittingProduct ℭ₁ ℭ₂ K ↔ ℭ₂ ↥(K.map q)) := by
    intro K _ hFK
    rw [fittingProduct_apply]
    have hKrad : fittingRadical ℭ₁ K = F.subgroupOf K := h₁.fittingRadical_of_normal K
    exact h₂.congr ((QuotientGroup.quotientMulEquivOfEq hKrad).trans (hQuotEquiv K hFK))
  apply le_antisymm
  · let K := Q.comap q
    have hK_norm : K.Normal := inferInstance
    have hFK : F ≤ K := (QuotientGroup.ker_mk' F).symm.le.trans (MonoidHom.ker_le_comap q Q)
    have hKmap : K.map q = Q := Subgroup.map_comap_eq_self_of_surjective
      (QuotientGroup.mk'_surjective F) Q
    have hK_mem : fittingProduct ℭ₁ ℭ₂ K :=
      (hK_iff K hFK).mpr (hKmap ▸ h₂.mem_fittingRadical)
    exact le_fittingRadical_of_normal K hK_mem
  · let L := fittingRadical (fittingProduct ℭ₁ ℭ₂) G
    rw [← Subgroup.map_le_iff_le_comap]
    have hL_norm : L.Normal := inferInstance
    have hLmap_norm : (L.map q).Normal :=
      Subgroup.Normal.map hL_norm q (QuotientGroup.mk'_surjective _)
    have hL_mem : fittingProduct ℭ₁ ℭ₂ L := hprod.mem_fittingRadical
    exact le_fittingRadical_of_normal (L.map q) ((hK_iff L hF_le).mp hL_mem)

/-- Quotient radical identity: in a finite group $G$ for nonempty Fitting classes $\mathfrak{F}$
and $\mathfrak{H}$, $(G / G_{\mathfrak{F}})_{\mathfrak{H}} = G_{\mathfrak{F}\mathfrak{H}} /
G_{\mathfrak{F}}$. -/
theorem IsNonemptyFittingClass.fittingRadical_quotient_fittingRadical
    (h₁ : IsNonemptyFittingClass ℭ₁) (h₂ : IsNonemptyFittingClass ℭ₂)
    {G : Type u} [Group G] [Finite G] :
    fittingRadical ℭ₂ (G ⧸ fittingRadical ℭ₁ G) =
      (fittingRadical (fittingProduct ℭ₁ ℭ₂) G).map
        (QuotientGroup.mk' (fittingRadical ℭ₁ G)) := by
  rw [← h₁.comap_fittingRadical_quotient h₂,
    Subgroup.map_comap_eq_self_of_surjective
      (QuotientGroup.mk'_surjective (fittingRadical ℭ₁ G))]

/-- Associativity of Fitting products on finite groups: for nonempty Fitting classes
$\mathfrak{F}, \mathfrak{H}, \mathfrak{K}$ and finite $G$,
$G \in (\mathfrak{F}\mathfrak{H})\mathfrak{K} \iff G \in \mathfrak{F}(\mathfrak{H}\mathfrak{K})$.
-/
theorem IsNonemptyFittingClass.fittingProduct_assoc_of_finite
    (h₁ : IsNonemptyFittingClass ℭ₁) (h₂ : IsNonemptyFittingClass ℭ₂)
    (h₃ : IsNonemptyFittingClass ℭ₃) {G : Type u} [Group G] [Finite G] :
    fittingProduct (fittingProduct ℭ₁ ℭ₂) ℭ₃ G ↔
      fittingProduct ℭ₁ (fittingProduct ℭ₂ ℭ₃) G := by
  rw [fittingProduct_apply, fittingProduct_apply, fittingProduct_apply]
  let F₁ := fittingRadical ℭ₁ G
  let F₁₂ := fittingRadical (fittingProduct ℭ₁ ℭ₂) G
  have hF_le : F₁ ≤ F₁₂ :=
    le_fittingRadical_of_normal F₁
      (apply_le (le_fittingProduct_left h₁.isFittingClass h₂.isGroupClass) F₁
        h₁.mem_fittingRadical)
  let q := QuotientGroup.mk' F₁
  have hQrad : fittingRadical ℭ₂ (G ⧸ F₁) = F₁₂.map q :=
    h₁.fittingRadical_quotient_fittingRadical h₂
  let e : ((G ⧸ F₁) ⧸ fittingRadical ℭ₂ (G ⧸ F₁)) ≃* (G ⧸ F₁₂) :=
    (QuotientGroup.quotientMulEquivOfEq hQrad).trans
      (QuotientGroup.quotientQuotientEquivQuotient F₁ F₁₂ hF_le)
  exact (h₃.congr e).symm

end FittingRadicalBasic

/-! ### 2. Fitting closures, canonical radicals, and prime support -/

section FittingClosureAndSupport

variable {X ℭ ℭ₁ ℭ₂ : GroupClass.{u}}

/-- For any group class $\mathfrak{X}$, `fittingClosure X` is a Fitting class. -/
theorem isFittingClass_fittingClosure (X : GroupClass.{u}) :
    IsFittingClass (fittingClosure X) := by
  refine isFittingClass_iff.mpr ⟨fun {G H} _ _ e hG ↦ ?_, ?_, ?_⟩
  · rw [fittingClosure_apply] at hG ⊢
    exact fun ℭ hℭ hXℭ ↦ hℭ.of_mulEquiv e (hG ℭ hℭ hXℭ)
  · rw [isSnClosed_iff]
    intro G _ _ N _ hG
    rw [fittingClosure_apply] at hG ⊢
    exact fun ℭ hℭ hXℭ ↦ hℭ.of_normal N (hG ℭ hℭ hXℭ)
  · rw [isNormalJoinClosed_iff]
    intro G _ _ N₁ N₂ _ _ h₁ h₂
    rw [fittingClosure_apply] at h₁ h₂ ⊢
    exact fun ℭ hℭ hXℭ ↦ hℭ.sup_of_normal N₁ N₂ (h₁ ℭ hℭ hXℭ) (h₂ ℭ hℭ hXℭ)

/-- Every group class $\mathfrak{X}$ is contained in its Fitting closure
$\mathrm{Fit}(\mathfrak{X})$. -/
theorem le_fittingClosure (X : GroupClass.{u}) : X ≤ fittingClosure X :=
  fun G _ hG ↦ (fittingClosure_apply X G).mpr fun _ _ hXℭ ↦ apply_le hXℭ G hG

/-- `fittingClosure X` is the smallest Fitting class containing $\mathfrak{X}$. -/
theorem fittingClosure_le_iff {X ℭ : GroupClass.{u}} (hℭ : IsFittingClass ℭ) :
    fittingClosure X ≤ ℭ ↔ X ≤ ℭ :=
  ⟨fun hle ↦ (le_fittingClosure X).trans hle,
    fun hXℭ _ _ hG ↦ (fittingClosure_apply X _).mp hG ℭ hℭ hXℭ⟩

/-- The Fitting closure operator is monotone. -/
theorem fittingClosure_mono : Monotone fittingClosure.{u} :=
  fun _ _ hXY ↦ (fittingClosure_le_iff (isFittingClass_fittingClosure _)).mpr
    (hXY.trans (le_fittingClosure _))

/-- Any Fitting class coincides with its own Fitting closure. -/
theorem fittingClosure_eq_self_of_isFittingClass (hℭ : IsFittingClass ℭ) :
    fittingClosure ℭ = ℭ :=
  le_antisymm ((fittingClosure_le_iff hℭ).mpr le_rfl) (le_fittingClosure ℭ)

/-- If $\mathfrak{X}$ contains some trivial (subsingleton) group, then
$\mathrm{Fit}(\mathfrak{X})$ is a nonempty Fitting class. -/
theorem isNonemptyFittingClass_fittingClosure
    (htriv : ∃ (G : Type u) (_ : Group G), Subsingleton G ∧ X G) :
    IsNonemptyFittingClass (fittingClosure X) := by
  obtain ⟨G, _, hsub, hXG⟩ := htriv
  refine isNonemptyFittingClass_iff_isFittingClass_and_subsingleton.mpr
    ⟨isFittingClass_fittingClosure X, ?_⟩
  rw [fittingClosure_apply]
  intro ℭ hℭ hXℭ
  have : Unique G := uniqueOfSubsingleton 1
  exact hℭ.of_mulEquiv (MulEquiv.ofUnique (M := G) (N := Multiplicative PUnit.{u + 1}))
    (apply_le hXℭ G hXG)

/-- On any group $G$, the $\mathfrak{N}$-radical equals `Subgroup.fittingSubgroup G`. -/
theorem fittingRadical_nilpotentClass_eq_fittingSubgroup (G : Type u) [Group G] :
    fittingRadical nilpotentClass.{u} G = Subgroup.fittingSubgroup G := by
  rw [fittingRadical_def, Subgroup.fittingSubgroup_def]
  congr 1
  ext N
  simp only [Set.mem_ofPred_eq, nilpotentClass_apply]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨‹_›, h⟩, fun ⟨_, h⟩ ↦ ⟨‹_›, h⟩⟩

/-- On any group $G$, the $\mathfrak{S}$-radical equals `Subgroup.solvableRadical G`. -/
theorem fittingRadical_solvableClass_eq_solvableRadical (G : Type u) [Group G] :
    fittingRadical solvableClass.{u} G = Subgroup.solvableRadical G := by
  rw [fittingRadical_def, Subgroup.solvableRadical_def]
  congr 1
  ext N
  simp only [Set.mem_ofPred_eq, solvableClass_apply]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨‹_›, h⟩, fun ⟨_, h⟩ ↦ ⟨‹_›, h⟩⟩

/-- On any group $G$, the $\mathfrak{E}_\pi$-radical equals `Subgroup.piCore π G`. -/
theorem fittingRadical_piGroupClass_eq_piCore (π : Set ℕ) (G : Type u) [Group G] :
    fittingRadical (piGroupClass.{u} π) G = Subgroup.piCore π G := by
  rw [fittingRadical_def, Subgroup.piCore_def]
  congr 1
  ext N
  simp only [Set.mem_ofPred_eq, piGroupClass_apply]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨‹_›, h⟩, fun ⟨_, h⟩ ↦ ⟨‹_›, h⟩⟩

/-- On any group $G$, the $\mathfrak{N}_p$-radical equals `Subgroup.pCore p G`. -/
theorem fittingRadical_pGroupClass_eq_pCore (p : ℕ) (G : Type u) [Group G] :
    fittingRadical (pGroupClass.{u} p) G = Subgroup.pCore p G := by
  rw [fittingRadical_def, Subgroup.pCore_def]
  congr 1
  ext N
  simp only [Set.mem_ofPred_eq, pGroupClass_apply]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨‹_›, h⟩, fun ⟨_, h⟩ ↦ ⟨‹_›, h⟩⟩

/-- Every finite group $G \in \mathfrak{F}$ is a $\pi(\mathfrak{F})$-group. -/
theorem isPiGroup_primeSupport_of_mem {G : Type u} [Group G] [Finite G] (hG : ℭ G) :
    IsPiGroup (primeSupport ℭ) G :=
  isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦
    (mem_primeSupport_iff).mpr ⟨hp, G, ‹_›, ‹_›, hG, hdvd⟩

/-- $\pi(\mathfrak{F}) \subseteq \pi$ if and only if every finite group in $\mathfrak{F}$ is a
$\pi$-group. -/
theorem primeSupport_subset_iff {π : Set ℕ} :
    primeSupport ℭ ⊆ π ↔ ∀ (G : Type u) [Group G] [Finite G], ℭ G → IsPiGroup π G := by
  refine ⟨fun hsub G _ _ hG ↦ (isPiGroup_primeSupport_of_mem hG).mono hsub, fun hall p hp ↦ ?_⟩
  rw [mem_primeSupport_iff] at hp
  obtain ⟨hp_prime, G, _, _, hG, hdvd⟩ := hp
  exact (isPiGroup_iff_prime_dvd_card.mp (hall G hG)) p hp_prime hdvd

/-- Monotonicity of prime support with respect to class inclusion. -/
theorem primeSupport_mono (h : ℭ₁ ≤ ℭ₂) : primeSupport ℭ₁ ⊆ primeSupport ℭ₂ := by
  intro p hp
  rw [mem_primeSupport_iff] at hp ⊢
  obtain ⟨hp_prime, G, instG, hfinG, hG, hdvd⟩ := hp
  exact ⟨hp_prime, G, instG, hfinG, apply_le h G hG, hdvd⟩

private noncomputable def uliftZModGroupEquiv (p : ℕ) :
    ULift.{u} (Multiplicative (ZMod p)) ≃* Multiplicative (ZMod p) where
  toFun := ULift.down
  invFun := ULift.up
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private lemma card_ulift_multiplicative_zmod (p : ℕ) [NeZero p] :
    Nat.card (ULift.{u} (Multiplicative (ZMod p))) = p := by
  rw [Nat.card_congr (uliftZModGroupEquiv p).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_of_bijective Multiplicative.toAdd.bijective, ZMod.card]

/-- The prime support of `piGroupClass π` is `{p ∈ π | p.Prime}`. -/
@[simp]
theorem primeSupport_piGroupClass (π : Set ℕ) :
    primeSupport (piGroupClass.{u} π) = {p : ℕ | p ∈ π ∧ p.Prime} := by
  ext p
  rw [mem_primeSupport_iff, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨hpπ, hp⟩ ↦ ?_⟩
  · rintro ⟨hp, G, _, _, hG, hdvd⟩
    rw [piGroupClass_apply] at hG
    exact ⟨(isPiGroup_iff_prime_dvd_card.mp hG) p hp hdvd, hp⟩
  · have : NeZero p := ⟨hp.ne_zero⟩
    let G := ULift.{u} (Multiplicative (ZMod p))
    have hcard : Nat.card G = p := card_ulift_multiplicative_zmod p
    have hGpi : IsPiGroup π G := isPiGroup_iff_prime_dvd_card.mpr fun q hq hdvd ↦ by
      rw [hcard] at hdvd
      exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd).symm ▸ hpπ
    exact ⟨hp, G, inferInstance, inferInstance, (piGroupClass_apply _ _).mpr hGpi, hcard ▸ dvd_rfl⟩

/-- For a prime $p$, the prime support of `pGroupClass p` is `{p}`. -/
@[simp]
theorem primeSupport_pGroupClass {p : ℕ} (hp : p.Prime) :
    primeSupport (pGroupClass.{u} p) = {p} := by
  rw [pGroupClass_eq_piGroupClass hp, primeSupport_piGroupClass]
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun ⟨hq, _⟩ ↦ hq, fun hq ↦ ⟨hq, hq ▸ hp⟩⟩

/-- The prime support of `nilpotentClass` is the set of all primes. -/
@[simp]
theorem primeSupport_nilpotentClass :
    primeSupport nilpotentClass.{u} = {p : ℕ | p.Prime} := by
  ext p
  rw [mem_primeSupport_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ h.1, fun hp ↦ ?_⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Nat.card (ULift.{u} (Multiplicative (ZMod p))) = p :=
    card_ulift_multiplicative_zmod.{u} p
  exact ⟨hp, ULift.{u} (Multiplicative (ZMod p)), inferInstance, inferInstance,
    (nilpotentClass_apply _).mpr CommGroup.isNilpotent, by rw [hcard]⟩

/-- The prime support of `solvableClass` is the set of all primes. -/
@[simp]
theorem primeSupport_solvableClass :
    primeSupport solvableClass.{u} = {p : ℕ | p.Prime} := by
  ext p
  rw [mem_primeSupport_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ h.1, fun hp ↦ ?_⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Nat.card (ULift.{u} (Multiplicative (ZMod p))) = p :=
    card_ulift_multiplicative_zmod.{u} p
  exact ⟨hp, ULift.{u} (Multiplicative (ZMod p)), inferInstance, inferInstance,
    (solvableClass_apply _).mpr (Group.isSolvable_of_comm fun a b ↦ mul_comm a b),
    by rw [hcard]⟩

/-- The prime support of `trivialGroupClass` is empty. -/
@[simp]
theorem primeSupport_trivialGroupClass :
    primeSupport trivialGroupClass.{u} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_primeSupport_iff] at hp
  obtain ⟨hp_prime, G, _, _, hsub, hdvd⟩ := hp
  have : Subsingleton G := (trivialGroupClass_apply G).mp hsub
  have : Unique G := uniqueOfSubsingleton 1
  rw [Nat.card_unique] at hdvd
  exact hp_prime.not_dvd_one hdvd

/-- The prime support of `⊤ : GroupClass.{u}` is the set of all primes. -/
@[simp]
theorem primeSupport_top :
    primeSupport (⊤ : GroupClass.{u}) = {p : ℕ | p.Prime} := by
  apply Set.Subset.antisymm
  · intro p hp
    exact ((mem_primeSupport_iff).mp hp).1
  · rw [← primeSupport_nilpotentClass.{u}]
    exact primeSupport_mono le_top

end FittingClosureAndSupport

end GroupClass

/-! ### 3. Elementary properties of $\mathfrak{F}$-maximal subgroups and $\mathfrak{F}$-injectors
-/

section InjectorElementary

open GroupClass

variable {ℭ : GroupClass.{u}}

private lemma subgroupOf_map_mulEquiv {G H : Type u} [Group G] [Group H] (e : G ≃* H)
    (V K : Subgroup G) :
    (V.subgroupOf K).map (e.subgroupMap K).toMonoidHom =
      (V.map e.toMonoidHom).subgroupOf (K.map e.toMonoidHom) := by
  ext ⟨y, hy⟩
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨⟨x, hxK⟩, hxV, hxy⟩
    exact ⟨x, hxV, congrArg Subtype.val hxy⟩
  · rintro ⟨x, hxV, hxy⟩
    obtain ⟨k, hkK, rfl⟩ := hy
    have hxk : x = k := e.injective hxy
    subst hxk
    exact ⟨⟨x, hkK⟩, hxV, rfl⟩

/-- Group isomorphisms preserve $\mathfrak{F}$-maximal subgroups whenever $\mathfrak{F}$ is
isomorphism-closed. -/
theorem Subgroup.isFMaximal_map_mulEquiv_iff (hℭ : IsGroupClass ℭ)
    {G H : Type u} [Group G] [Group H] (e : G ≃* H) {V : Subgroup G} :
    Subgroup.IsFMaximal ℭ (V.map e.toMonoidHom) ↔ Subgroup.IsFMaximal ℭ V := by
  have heq : ∀ {A B : Type u} [Group A] [Group B] (f : A ≃* B) (U : Subgroup A),
      Subgroup.IsFMaximal ℭ (U.map f.toMonoidHom) → Subgroup.IsFMaximal ℭ U := by
    intro A B _ _ f U hU
    rw [Subgroup.isFMaximal_iff]
    refine ⟨hℭ.of_mulEquiv (f.subgroupMap U).symm hU.mem, fun W hUW hW ↦ ?_⟩
    have hmap_eq : W.map f.toMonoidHom = U.map f.toMonoidHom :=
      hU.eq_of_le (Subgroup.map_mono hUW) (hℭ.of_mulEquiv (f.subgroupMap W) hW)
    exact Subgroup.map_injective f.injective hmap_eq
  refine ⟨heq e V, fun hV ↦ ?_⟩
  have hcomp : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G := by
    ext x
    exact e.symm_apply_apply x
  refine heq e.symm (V.map e.toMonoidHom) ?_
  rwa [Subgroup.map_map, hcomp, Subgroup.map_id]

/-- Conjugation preserves $\mathfrak{F}$-maximal subgroups when $\mathfrak{F}$ is
isomorphism-closed. -/
theorem Subgroup.IsFMaximal.conj_smul {G : Type u} [Group G] {V : Subgroup G}
    (hV : Subgroup.IsFMaximal ℭ V) (hℭ : IsGroupClass ℭ) (g : G) :
    Subgroup.IsFMaximal ℭ (MulAut.conj g • V) :=
  (Subgroup.isFMaximal_map_mulEquiv_iff hℭ (MulAut.conj g)).mpr hV

/-- Every $\mathfrak{F}$-injector of $G$ is $\mathfrak{F}$-maximal in $G$ (when $\mathfrak{F}$ is
isomorphism-closed). -/
theorem Subgroup.IsFInjector.isFMaximal {G : Type u} [Group G] {V : Subgroup G}
    (hV : Subgroup.IsFInjector ℭ V) (hℭ : IsGroupClass ℭ) : Subgroup.IsFMaximal ℭ V := by
  have htop := hV.isFMaximal_subgroupOf Subgroup.IsSubnormal.top
  have hmap : (V.subgroupOf (⊤ : Subgroup G)).map Subgroup.topEquiv.toMonoidHom = V := by
    ext x
    exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, Subgroup.mem_top x⟩, hx, rfl⟩⟩
  rwa [← hmap, Subgroup.isFMaximal_map_mulEquiv_iff hℭ Subgroup.topEquiv]

/-- Restriction to subnormal subgroups: if $V$ is an $\mathfrak{F}$-injector of $G$ and
$N \trianglelefteq\trianglelefteq G$, then `V.subgroupOf N` ($V \cap N$) is an
$\mathfrak{F}$-injector of $N$. -/
theorem Subgroup.IsFInjector.subgroupOf_of_isSubnormal {G : Type u} [Group G] {V : Subgroup G}
    (hV : Subgroup.IsFInjector ℭ V) (hℭ : IsGroupClass ℭ) {N : Subgroup G} (hN : N.IsSubnormal) :
    Subgroup.IsFInjector ℭ (V.subgroupOf N) := by
  rw [Subgroup.isFInjector_iff]
  intro K hKsub
  let K' : Subgroup G := K.map N.subtype
  have hK'sub : K'.IsSubnormal := by
    refine Subgroup.IsSubnormal.trans (Subgroup.map_subtype_le K) ?_ hN
    have hKeq : K'.subgroupOf N = K := by
      ext x
      simp [K', Subgroup.mem_subgroupOf, Subgroup.mem_map]
    exact hKeq ▸ hKsub
  have hVK'_max := hV.isFMaximal_subgroupOf hK'sub
  let e : K ≃* K' := mapSubtypeMulEquiv K
  have hmap : ((V.subgroupOf N).subgroupOf K).map e.toMonoidHom = V.subgroupOf K' := by
    ext ⟨y, hy⟩
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨⟨⟨x, hxN⟩, hxK⟩, hxV, hxy⟩
      have hyx : x = y := congrArg Subtype.val hxy
      exact hyx ▸ hxV
    · intro hyV
      obtain ⟨⟨x, hxN⟩, hxK, rfl⟩ := hy
      exact ⟨⟨⟨x, hxN⟩, hxK⟩, hyV, rfl⟩
  rw [← Subgroup.isFMaximal_map_mulEquiv_iff hℭ e, hmap]
  exact hVK'_max

/-- Group isomorphisms preserve $\mathfrak{F}$-injectors whenever $\mathfrak{F}$ is
isomorphism-closed. -/
theorem Subgroup.isFInjector_map_mulEquiv_iff (hℭ : IsGroupClass ℭ)
    {G H : Type u} [Group G] [Group H] (e : G ≃* H) {V : Subgroup G} :
    Subgroup.IsFInjector ℭ (V.map e.toMonoidHom) ↔ Subgroup.IsFInjector ℭ V := by
  have hdir : ∀ {A B : Type u} [Group A] [Group B] (ϕ : A ≃* B) {U : Subgroup A},
      Subgroup.IsFInjector ℭ U → Subgroup.IsFInjector ℭ (U.map ϕ.toMonoidHom) := by
    intro A B _ _ ϕ U hU
    rw [Subgroup.isFInjector_iff]
    intro K hK
    let K₀ : Subgroup A := K.comap ϕ.toMonoidHom
    have hK₀sub : K₀.IsSubnormal := hK.comap ϕ.toMonoidHom
    have hK₀map : K₀.map ϕ.toMonoidHom = K :=
      Subgroup.map_comap_eq_self_of_surjective ϕ.surjective K
    have hUmax : Subgroup.IsFMaximal ℭ (U.subgroupOf K₀) := hU.isFMaximal_subgroupOf hK₀sub
    let eK : K₀ ≃* K := (ϕ.subgroupMap K₀).trans (MulEquiv.subgroupCongr hK₀map)
    have hmap : ((U.subgroupOf K₀).map eK.toMonoidHom) = (U.map ϕ.toMonoidHom).subgroupOf K := by
      ext ⟨y, hyK⟩
      simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
      constructor
      · rintro ⟨⟨x, hx⟩, hxU, hxy⟩
        exact ⟨x, hxU, congrArg Subtype.val hxy⟩
      · rintro ⟨x, hxU, hxy⟩
        have hxK₀ : x ∈ K₀ := by
          change ϕ x ∈ K
          exact hxy.symm ▸ hyK
        exact ⟨⟨x, hxK₀⟩, hxU, Subtype.ext hxy⟩
    rw [← Subgroup.isFMaximal_map_mulEquiv_iff hℭ eK, hmap] at hUmax
    exact hUmax
  refine ⟨fun h ↦ ?_, hdir e⟩
  have hm := hdir e.symm h
  have hcomp : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G := by
    ext x
    exact e.symm_apply_apply x
  rwa [Subgroup.map_map, hcomp, Subgroup.map_id] at hm

/-- Conjugation preserves $\mathfrak{F}$-injectors when $\mathfrak{F}$ is isomorphism-closed. -/
theorem Subgroup.IsFInjector.conj_smul {G : Type u} [Group G] {V : Subgroup G}
    (hV : Subgroup.IsFInjector ℭ V) (hℭ : IsGroupClass ℭ) (g : G) :
    Subgroup.IsFInjector ℭ (MulAut.conj g • V) :=
  (Subgroup.isFInjector_map_mulEquiv_iff hℭ (MulAut.conj g)).mpr hV

/-- Maximal-normal criterion for $\mathfrak{F}$-injectors: in a finite group $G$, if $V$ is
$\mathfrak{F}$-maximal in $G$ and `V.subgroupOf M.toSubgroup` is an $\mathfrak{F}$-injector of $M$
for every maximal normal subgroup (coatom in `NormalSubgroup G`), then $V$ is an
$\mathfrak{F}$-injector of $G$. -/
theorem Subgroup.isFInjector_of_forall_coatom (hℭ : IsGroupClass ℭ)
    {G : Type u} [Group G] [Finite G] {V : Subgroup G} (hmax : Subgroup.IsFMaximal ℭ V)
    (hcoat : ∀ M : NormalSubgroup G, IsCoatom M →
      Subgroup.IsFInjector ℭ (V.subgroupOf M.toSubgroup)) :
    Subgroup.IsFInjector ℭ V := by
  rw [Subgroup.isFInjector_iff]
  intro K hKsub
  by_cases hKtop : K = ⊤
  · subst hKtop
    have hmap : (V.subgroupOf (⊤ : Subgroup G)).map Subgroup.topEquiv.toMonoidHom = V := by
      ext x
      exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, Subgroup.mem_top x⟩, hx, rfl⟩⟩
    rw [← Subgroup.isFMaximal_map_mulEquiv_iff hℭ Subgroup.topEquiv, hmap]
    exact hmax
  · obtain ⟨N₁, hN₁norm, hKN₁, hN₁top⟩ := hKsub.exists_normal_and_le_and_lt_top_of_ne hKtop
    let S : Set (NormalSubgroup G) :=
      {L : NormalSubgroup G | NormalSubgroup.ofSubgroup N₁ ≤ L ∧ L < ⊤}
    have hmemS : NormalSubgroup.ofSubgroup N₁ ∈ S := ⟨le_rfl, hN₁top⟩
    obtain ⟨M, ⟨hNM, hMlt⟩, hMmax⟩ := S.toFinite.exists_maximal ⟨_, hmemS⟩
    have hMcoat : IsCoatom M := by
      refine ⟨hMlt.ne, fun L hML ↦ ?_⟩
      by_contra hLtop
      have hLS : L ∈ S := ⟨hNM.trans hML.le, lt_top_iff_ne_top.mpr hLtop⟩
      exact hML.not_ge (hMmax hLS hML.le)
    have hKM : K ≤ M.toSubgroup := hKN₁.trans hNM
    have hK_M_sub : (K.subgroupOf M.toSubgroup).IsSubnormal := hKsub.subgroupOf
    have hVM_inj : Subgroup.IsFInjector ℭ (V.subgroupOf M.toSubgroup) := hcoat M hMcoat
    have hmax_M := hVM_inj.isFMaximal_subgroupOf hK_M_sub
    let e : ↥(K.subgroupOf M.toSubgroup) ≃* K := Subgroup.subgroupOfEquivOfLe hKM
    have hmap : ((V.subgroupOf M.toSubgroup).subgroupOf (K.subgroupOf M.toSubgroup)).map
        e.toMonoidHom = V.subgroupOf K := by
      ext ⟨y, hyK⟩
      simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
      constructor
      · rintro ⟨⟨⟨x, hxM⟩, hxK⟩, hxV, hxy⟩
        have hyx : x = y := congrArg Subtype.val hxy
        exact hyx ▸ hxV
      · intro hyV
        exact ⟨⟨⟨y, hKM hyK⟩, hyK⟩, hyV, rfl⟩
    rw [← Subgroup.isFMaximal_map_mulEquiv_iff hℭ e, hmap] at hmax_M
    exact hmax_M

/-- Subgroup-style maximal-normal criterion for $\mathfrak{F}$-injectors in finite groups. -/
theorem Subgroup.isFInjector_of_forall_maximal_normal (hℭ : IsGroupClass ℭ)
    {G : Type u} [Group G] [Finite G] {V : Subgroup G} (hmax : Subgroup.IsFMaximal ℭ V)
    (hM : ∀ M : Subgroup G, M.Normal → M < ⊤ →
      (∀ K : Subgroup G, K.Normal → M ≤ K → K = M ∨ K = ⊤) →
      Subgroup.IsFInjector ℭ (V.subgroupOf M)) :
    Subgroup.IsFInjector ℭ V := by
  refine Subgroup.isFInjector_of_forall_coatom hℭ hmax fun M hcoat ↦ ?_
  have hMlt : M.toSubgroup < ⊤ := lt_top_iff_ne_top.mpr fun heq ↦
    hcoat.1 (NormalSubgroup.toSubgroup_inj.mp heq)
  refine hM M.toSubgroup M.isNormal' hMlt fun K hK hMK ↦ ?_
  rcases eq_or_lt_of_le hMK with rfl | hlt
  · exact Or.inl rfl
  · exact Or.inr (NormalSubgroup.toSubgroup_inj.mpr (hcoat.2 (NormalSubgroup.ofSubgroup K) hlt))

/-- Every $\mathfrak{F}$-subgroup of a finite group $G$ is contained in an $\mathfrak{F}$-maximal
subgroup of $G$. -/
theorem Subgroup.exists_le_isFMaximal {ℭ : GroupClass.{u}} {G : Type u} [Group G] [Finite G]
    {H : Subgroup G} (hH : ℭ H) :
    ∃ V : Subgroup G, H ≤ V ∧ Subgroup.IsFMaximal ℭ V := by
  let S : Set (Subgroup G) := {V : Subgroup G | H ≤ V ∧ ℭ V}
  obtain ⟨V, ⟨hHV, hVmem⟩, hVmax⟩ := S.toFinite.exists_maximal ⟨H, le_rfl, hH⟩
  refine ⟨V, hHV, Subgroup.isFMaximal_iff.mpr ⟨hVmem, fun W hVW hWmem ↦ ?_⟩⟩
  exact (hVmax ⟨hHV.trans hVW, hWmem⟩ hVW).antisymm hVW

/-- In a finite group $G$ and nonempty Fitting class $\mathfrak{F}$, $\top$ is an
$\mathfrak{F}$-injector of $G$ if and only if $G \in \mathfrak{F}$. -/
theorem GroupClass.IsNonemptyFittingClass.isFInjector_top_iff (hℭ : IsNonemptyFittingClass ℭ)
    {G : Type u} [Group G] [Finite G] :
    Subgroup.IsFInjector ℭ (⊤ : Subgroup G) ↔ ℭ G := by
  refine ⟨fun htop ↦ ?_, fun hG ↦ Subgroup.isFInjector_iff.mpr fun K hKsub ↦ ?_⟩
  · exact hℭ.of_mulEquiv Subgroup.topEquiv (htop.isFMaximal hℭ.isGroupClass).mem
  · have hKmem : ℭ K := hℭ.of_isSubnormal hKsub hG
    have htop_eq : (⊤ : Subgroup G).subgroupOf K = ⊤ := by
      ext x
      simp
    rw [htop_eq, Subgroup.isFMaximal_iff]
    refine ⟨hℭ.of_mulEquiv Subgroup.topEquiv.symm hKmem, fun W hW _ ↦ eq_top_iff.mpr hW⟩

/-- If $G \in \mathfrak{F}$, then every $\mathfrak{F}$-injector of $G$ equals $\top$. -/
theorem GroupClass.IsNonemptyFittingClass.eq_top_of_isFInjector (hℭ : IsNonemptyFittingClass ℭ)
    {G : Type u} [Group G] {V : Subgroup G} (hV : Subgroup.IsFInjector ℭ V) (hG : ℭ G) :
    V = ⊤ :=
  ((hV.isFMaximal hℭ.isGroupClass).eq_of_le le_top
    (hℭ.of_mulEquiv Subgroup.topEquiv.symm hG)).symm

/-- Every $\mathfrak{F}$-injector of a finite group $G$ contains the $\mathfrak{F}$-radical
$G_{\mathfrak{F}}$. -/
theorem GroupClass.IsNonemptyFittingClass.fittingRadical_le_of_isFInjector
    (hℭ : IsNonemptyFittingClass ℭ)
    {G : Type u} [Group G] [Finite G] {V : Subgroup G} (hV : Subgroup.IsFInjector ℭ V) :
    fittingRadical ℭ G ≤ V := by
  let F := fittingRadical ℭ G
  have hF_sub : F.IsSubnormal := Subgroup.Normal.isSubnormal inferInstance
  have hVF_max := hV.isFMaximal_subgroupOf hF_sub
  have hF_mem : ℭ F := hℭ.mem_fittingRadical
  have htop_eq : V.subgroupOf F = ⊤ :=
    (hVF_max.eq_of_le le_top (hℭ.of_mulEquiv Subgroup.topEquiv.symm hF_mem)).symm
  exact Subgroup.subgroupOf_eq_top.mp htop_eq

/-- Quotient-and-extension invariance of $\mathfrak{F}$-maximality: if $\mathfrak{F}$ is
quotient-closed on finite groups and closed under normal extensions by subgroups of
$N \trianglelefteq G$, then $N \le V$ for every $\mathfrak{F}$-maximal subgroup $V \le G$. -/
theorem GroupClass.IsNonemptyFittingClass.le_of_isFMaximal_of_quotientClosed
    (hℭ : IsNonemptyFittingClass ℭ) (hQ : IsQuotientClosed ℭ)
    {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hExt : ∀ (U : Type u) [Group U] [Finite U] (M : Subgroup U) [M.Normal],
      (∃ K : Subgroup N, Nonempty (M ≃* K)) → ℭ (U ⧸ M) → ℭ U)
    {V : Subgroup G} (hV : Subgroup.IsFMaximal ℭ V) : N ≤ V := by
  let W : Subgroup G := V ⊔ N
  have hVN_mem : ℭ (V ⧸ N.subgroupOf V) := (isQuotientClosed_iff.mp hQ) V (N.subgroupOf V) hV.mem
  have heq : (V ⧸ N.subgroupOf V) ≃* (W ⧸ N.subgroupOf W) :=
    QuotientGroup.quotientInfEquivProdNormalQuotient V N
  have hW_quot : ℭ (W ⧸ N.subgroupOf W) := hℭ.of_mulEquiv heq hVN_mem
  have hNW_iso : (N.subgroupOf W) ≃* (⊤ : Subgroup N) :=
    (Subgroup.subgroupOfEquivOfLe le_sup_right).trans Subgroup.topEquiv.symm
  have hW_mem : ℭ W := hExt W (N.subgroupOf W) ⟨⊤, ⟨hNW_iso⟩⟩ hW_quot
  have hVW_eq : W = V := hV.eq_of_le le_sup_left hW_mem
  exact hVW_eq ▸ le_sup_right

/-- Quotient lifting of $\mathfrak{F}$-injectors: under quotient closure and closure under normal
extensions by subgroups of $N \trianglelefteq G$, a subgroup $V \le G$ containing $N$ is an
$\mathfrak{F}$-injector of $G$ if and only if $V / N$ is an $\mathfrak{F}$-injector of $G / N$.
-/
theorem GroupClass.IsNonemptyFittingClass.isFInjector_iff_map_quotient_of_quotientClosed
    (hℭ : IsNonemptyFittingClass ℭ) (hQ : IsQuotientClosed ℭ)
    {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hExt : ∀ (U : Type u) [Group U] [Finite U] (M : Subgroup U) [M.Normal],
      (∃ K : Subgroup N, Nonempty (M ≃* K)) → ℭ (U ⧸ M) → ℭ U)
    {V : Subgroup G} (hNV : N ≤ V) :
    Subgroup.IsFInjector ℭ V ↔ Subgroup.IsFInjector ℭ (V.map (QuotientGroup.mk' N)) := by
  let q := QuotientGroup.mk' N
  have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hmem_map_iff : ∀ g : G, q g ∈ V.map q ↔ g ∈ V := fun g ↦ by
    refine ⟨?_, fun hg ↦ Subgroup.mem_map_of_mem q hg⟩
    rintro ⟨v, hv, hvg⟩
    have hmul : v⁻¹ * g ∈ N := by
      refine (QuotientGroup.eq_one_iff (N := N) (v⁻¹ * g)).mp ?_
      change q (v⁻¹ * g) = 1
      rw [map_mul, map_inv, hvg, inv_mul_cancel]
    simpa [mul_assoc] using V.mul_mem hv (hNV hmul)
  constructor
  · intro hV
    rw [Subgroup.isFInjector_iff]
    intro Q hQsub
    let L : Subgroup G := Q.comap q
    have hLsub : L.IsSubnormal := hQsub.comap q
    have hNL : N ≤ L := (QuotientGroup.ker_mk' N).symm.le.trans (MonoidHom.ker_le_comap q Q)
    have hVL_max := hV.isFMaximal_subgroupOf hLsub
    let NL : Subgroup L := N.subgroupOf L
    have hNL_norm : NL.Normal := Subgroup.normal_subgroupOf
    let ψ : L →* Q := (q.comp L.subtype).codRestrict Q fun x ↦ x.2
    have hψ_ker : ψ.ker = NL := by
      ext x
      rw [MonoidHom.mem_ker, Subtype.ext_iff]
      exact QuotientGroup.eq_one_iff (N := N) (x : G)
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨y, hy⟩
      obtain ⟨g, rfl⟩ := hq_surj y
      exact ⟨⟨g, hy⟩, rfl⟩
    let e : (L ⧸ NL) ≃* Q :=
      (QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)
    let qL := QuotientGroup.mk' NL
    let V' : Subgroup L := V.subgroupOf L
    have hmap_sub : (V'.map qL).map e.toMonoidHom = (V.map q).subgroupOf Q := by
      ext ⟨y, hy⟩
      obtain ⟨g, rfl⟩ := hq_surj y
      simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
      constructor
      · rintro ⟨_, ⟨⟨x, hxL⟩, hxV, rfl⟩, hxy⟩
        have hgx : q x = q g := congrArg Subtype.val hxy
        exact hgx ▸ Subgroup.mem_map_of_mem q hxV
      · intro hgV
        have hg' : g ∈ V := (hmem_map_iff g).mp hgV
        exact ⟨qL ⟨g, hy⟩, ⟨⟨g, hy⟩, hg', rfl⟩, rfl⟩
    rw [← hmap_sub, Subgroup.isFMaximal_map_mulEquiv_iff hℭ.isGroupClass e,
      Subgroup.isFMaximal_iff]
    refine ⟨?_, fun Wbar hle hWbar ↦ ?_⟩
    · have hNLV_norm : (NL.subgroupOf V').Normal := Subgroup.normal_subgroupOf
      have hV_quot : ℭ (↥V' ⧸ NL.subgroupOf V') := (isQuotientClosed_iff.mp hQ) _ _ hVL_max.mem
      let φV : ↥V' →* ↥(V'.map qL) :=
        (qL.comp V'.subtype).codRestrict _ fun x ↦ ⟨x.1, x.2, rfl⟩
      have hφV_ker : φV.ker = NL.subgroupOf V' := by
        ext x
        rw [MonoidHom.mem_ker, Subtype.ext_iff]
        exact QuotientGroup.eq_one_iff x.1
      have hφV_surj : Function.Surjective φV := by
        rintro ⟨_, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
      let eV : (↥V' ⧸ NL.subgroupOf V') ≃* ↥(V'.map qL) :=
        (QuotientGroup.quotientMulEquivOfEq hφV_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective φV hφV_surj)
      exact hℭ.of_mulEquiv eV hV_quot
    · let W : Subgroup L := Wbar.comap qL
      have hNL_W : NL ≤ W :=
        (QuotientGroup.ker_mk' NL).symm.le.trans (MonoidHom.ker_le_comap qL Wbar)
      have hV'W : V' ≤ W := fun v hv ↦ hle ⟨v, hv, rfl⟩
      have hWmap : W.map qL = Wbar :=
        Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) Wbar
      have hNW_norm : (NL.subgroupOf W).Normal := Subgroup.normal_subgroupOf
      have hW_quot : ℭ (W ⧸ NL.subgroupOf W) := by
        let φW : W →* Wbar := (qL.comp W.subtype).codRestrict Wbar fun x ↦ x.2
        have hφW_ker : φW.ker = NL.subgroupOf W := by
          ext x
          rw [MonoidHom.mem_ker, Subtype.ext_iff]
          exact QuotientGroup.eq_one_iff x.1
        have hφW_surj : Function.Surjective φW := by
          rintro ⟨y, hy⟩
          obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ y
          exact ⟨⟨x, hy⟩, rfl⟩
        let eW : (W ⧸ NL.subgroupOf W) ≃* Wbar :=
          (QuotientGroup.quotientMulEquivOfEq hφW_ker.symm).trans
            (QuotientGroup.quotientKerEquivOfSurjective φW hφW_surj)
        exact hℭ.of_mulEquiv eW.symm hWbar
      let eNW : ↥(NL.subgroupOf W) ≃* ↥(⊤ : Subgroup N) :=
        { toFun := fun x ↦ ⟨⟨x.1.1.1, x.2⟩, Subgroup.mem_top _⟩
          invFun := fun y ↦ ⟨⟨⟨y.1.1, hNL y.1.2⟩, hNL_W y.1.2⟩, y.1.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl }
      have hW_mem : ℭ W := hExt W (NL.subgroupOf W) ⟨⊤, ⟨eNW⟩⟩ hW_quot
      have hWV' : W = V' := hVL_max.eq_of_le hV'W hW_mem
      rw [← hWmap, hWV']
  · intro hVq
    rw [Subgroup.isFInjector_iff]
    intro K hKsub
    let KN : Subgroup (G ⧸ N) := K.map q
    have hKNsub : KN.IsSubnormal := hKsub.quotient
    have hKN_max := hVq.isFMaximal_subgroupOf hKNsub
    let B : Subgroup G := (V ⊓ K) ⊔ N
    have hBV : B ≤ V := sup_le inf_le_left hNV
    have hNB : N ≤ B := le_sup_right
    have hNB_norm : (N.subgroupOf B).Normal := Subgroup.normal_subgroupOf
    let φB : B →* ↥((V.map q).subgroupOf KN) :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨q x, by
          have hx' : x ∈ (V ⊓ K) ⊔ N := hx
          obtain ⟨y, hyVK, n, hnN, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx'
          have hqn : q n = 1 := (QuotientGroup.eq_one_iff (N := N) n).mpr hnN
          change q (y * n) ∈ KN
          rw [map_mul, hqn, mul_one]
          exact ⟨y, hyVK.2, rfl⟩⟩, Subgroup.mem_map_of_mem q (hBV hx)⟩
        map_one' := Subtype.ext (Subtype.ext (map_one q))
        map_mul' := fun a b ↦ Subtype.ext (Subtype.ext (map_mul q a.1 b.1)) }
    have hφB_ker : φB.ker = N.subgroupOf B := by
      ext x
      rw [MonoidHom.mem_ker, Subtype.ext_iff, Subtype.ext_iff]
      exact QuotientGroup.eq_one_iff (N := N) (x : G)
    have hφB_surj : Function.Surjective φB := by
      rintro ⟨⟨y, hyKN⟩, hyVq⟩
      obtain ⟨k, hkK, rfl⟩ := hyKN
      have hkV : k ∈ V := (hmem_map_iff k).mp hyVq
      exact ⟨⟨k, Subgroup.mem_sup_left ⟨hkV, hkK⟩⟩, rfl⟩
    let eB : (B ⧸ N.subgroupOf B) ≃* ↥((V.map q).subgroupOf KN) :=
      (QuotientGroup.quotientMulEquivOfEq hφB_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φB hφB_surj)
    have hB_quot : ℭ (B ⧸ N.subgroupOf B) := hℭ.of_mulEquiv eB.symm hKN_max.mem
    let eNB : ↥(N.subgroupOf B) ≃* ↥(⊤ : Subgroup N) :=
      { toFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, Subgroup.mem_top _⟩
        invFun := fun y ↦ ⟨⟨y.1.1, hNB y.1.2⟩, y.1.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    have hB_mem : ℭ B := hExt B (N.subgroupOf B) ⟨⊤, ⟨eNB⟩⟩ hB_quot
    have hKB_sub : (K.subgroupOf B).IsSubnormal := hKsub.subgroupOf
    have hKB_mem : ℭ ↥(K.subgroupOf B) := hℭ.of_isSubnormal hKB_sub hB_mem
    let eKV : ↥(K.subgroupOf B) ≃* ↥(V.subgroupOf K) :=
      { toFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, hBV x.1.2⟩
        invFun := fun y ↦ ⟨⟨y.1.1, Subgroup.mem_sup_left ⟨y.2, y.1.2⟩⟩, y.1.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    rw [Subgroup.isFMaximal_iff]
    refine ⟨hℭ.of_mulEquiv eKV hKB_mem, fun X hVX hXmem ↦ ?_⟩
    let X' : Subgroup G := X.map K.subtype
    have hXK : X' ≤ K := Subgroup.map_subtype_le X
    let Wbar : Subgroup KN := (X'.map q).subgroupOf KN
    have hNX_norm : (N.subgroupOf X').Normal := Subgroup.normal_subgroupOf
    let φX : X' →* Wbar :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨q x, x, hXK hx, rfl⟩, ⟨x, hx, rfl⟩⟩
        map_one' := Subtype.ext (Subtype.ext (map_one q))
        map_mul' := fun a b ↦ Subtype.ext (Subtype.ext (map_mul q a.1 b.1)) }
    have hφX_ker : φX.ker = N.subgroupOf X' := by
      ext x
      rw [MonoidHom.mem_ker, Subtype.ext_iff, Subtype.ext_iff]
      exact QuotientGroup.eq_one_iff (N := N) (x : G)
    have hφX_surj : Function.Surjective φX := by
      rintro ⟨⟨y, _⟩, x, hx, hxy⟩
      have hy_eq : q x = y := hxy
      exact ⟨⟨x, hx⟩, Subtype.ext (Subtype.ext hy_eq)⟩
    have hX'_mem : ℭ X' := hℭ.of_mulEquiv (mapSubtypeMulEquiv X) hXmem
    have hX_quot : ℭ (X' ⧸ N.subgroupOf X') :=
      (isQuotientClosed_iff.mp hQ) X' (N.subgroupOf X') hX'_mem
    let eX : (X' ⧸ N.subgroupOf X') ≃* Wbar :=
      (QuotientGroup.quotientMulEquivOfEq hφX_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φX hφX_surj)
    have hWbar_mem : ℭ Wbar := hℭ.of_mulEquiv eX hX_quot
    have hle_Wbar : (V.map q).subgroupOf KN ≤ Wbar := by
      rintro ⟨y, k, hkK, rfl⟩ hyVq
      have hkV : k ∈ V := (hmem_map_iff k).mp hyVq
      have hkX : (⟨k, hkK⟩ : K) ∈ X := hVX hkV
      exact ⟨k, ⟨⟨k, hkK⟩, hkX, rfl⟩, rfl⟩
    have hWbar_eq : Wbar = (V.map q).subgroupOf KN := hKN_max.eq_of_le hle_Wbar hWbar_mem
    refine le_antisymm (fun ⟨x, hxK⟩ hxX ↦ ?_) hVX
    have hx_Wbar : (⟨q x, x, hxK, rfl⟩ : KN) ∈ Wbar := ⟨x, ⟨⟨x, hxK⟩, hxX, rfl⟩, rfl⟩
    have hx_Vq : q x ∈ V.map q := by
      rw [hWbar_eq] at hx_Wbar
      exact hx_Wbar
    exact (hmem_map_iff x).mp hx_Vq

end InjectorElementary

end PaperLib
