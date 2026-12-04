module

public import PaperLib.GroupTheory.Formation.Defs
public import PaperLib.GroupTheory.Finite.Carter
public import PaperLib.GroupTheory.Finite.Fitting
public import PaperLib.GroupTheory.Finite.Hall.Solvable
public import PaperLib.GroupTheory.Finite.Gaschutz.FrattiniSplitting

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SemidirectProduct

/-!
# $\mathfrak{F}$-Covering Subgroups, $\mathfrak{F}$-Projectors, and Gaschütz's Theorem

This module develops $\mathfrak{F}$-covering subgroups (`PaperLib.Subgroup.IsFormationCovering`),
$\mathfrak{F}$-maximal subgroups (`PaperLib.Subgroup.IsFormationMaximal`), and
$\mathfrak{F}$-projectors (`PaperLib.Subgroup.IsFormationProjector`) for `GroupClass.{u}`,
proving the intermediate-projector characterization of covering subgroups, Gaschütz's existence,
conjugacy, and covering–projector equivalence for saturated formations in finite solvable groups,
and identifications with Carter subgroups and Hall $\pi$-subgroups.

## Main declarations

- `PaperLib.Subgroup.IsFormationCovering`, `PaperLib.Subgroup.IsFormationMaximal`,
  `PaperLib.Subgroup.IsFormationProjector`: definitions and persistence properties.
- `PaperLib.Subgroup.isFormationCovering_iff_forall_subgroupOf_isFormationProjector`:
  covering subgroups as projectors in all intermediate subgroups.
- `PaperLib.Group.IsSolvable.exists_isFormationCovering`,
  `PaperLib.Subgroup.IsFormationCovering.exists_conj_eq`,
  `PaperLib.Subgroup.IsFormationProjector.isFormationCovering`,
  `PaperLib.Subgroup.isFormationCovering_iff_isFormationProjector`,
  `PaperLib.Group.IsSolvable.exists_isFormationProjector`,
  `PaperLib.Subgroup.IsFormationProjector.exists_conj_eq`: Gaschütz's theorem for saturated
  formations in finite solvable groups.
- `PaperLib.Subgroup.isFormationCovering_nilpotentClass_iff_isCarterSubgroup`,
  `PaperLib.Subgroup.isFormationCovering_piGroupClass_iff_isHallPiSubgroup`: Carter and Hall
  $\pi$-subgroup specializations.
- `PaperLib.Subgroup.isFormationCovering_zpowers_swap_perm_fin_three`,
  `PaperLib.Subgroup.not_isFormationCovering_alternatingGroup_fin_three`,
  `PaperLib.Group.not_exists_isFormationCovering_alternatingGroup_fin_five`: examples on
  $\mathrm{Sym}(3)$, $A_3$, and $A_5$.
-/

public section

open PaperLib
open scoped Pointwise IsMulCommutative

universe u

namespace PaperLib

/-! ### 1. Covering subgroups, maximal subgroups, and projectors -/

section CoveringAndProjector

private lemma isGroupClass_of {ℭ : GroupClass.{u}} (hF : IsFormation ℭ) : IsGroupClass ℭ :=
  (isFormation_iff.mp hF).1

private lemma isQuotientClosed_of {ℭ : GroupClass.{u}} (hF : IsFormation ℭ) : IsQuotientClosed ℭ :=
  (isFormation_iff.mp hF).2.1

private lemma isSubdirectClosed_of {ℭ : GroupClass.{u}} (hF : IsFormation ℭ) :
    IsSubdirectClosed ℭ := (isFormation_iff.mp hF).2.2

private lemma isGroupClass_of_surjective {ℭ : GroupClass.{u}} (hG : IsGroupClass ℭ)
    (hQ : IsQuotientClosed ℭ) {A B : Type u} [Group A] [Group B]
    (f : A →* B) (hf : Function.Surjective f) (hA : ℭ A) : ℭ B :=
  hG.of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective f hf)
    (isQuotientClosed_iff.mp hQ A f.ker hA)

private noncomputable def quotientMapMulEquivComap {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Surjective f) {K : Subgroup B} [K.Normal] :
    (A ⧸ K.comap f) ≃* (B ⧸ K) :=
  let φ : A →* B ⧸ K := (QuotientGroup.mk' K).comp f
  (QuotientGroup.quotientMulEquivOfEq (by ext x; simp [φ] : K.comap f = φ.ker)).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ ((QuotientGroup.mk'_surjective K).comp hf))

private lemma isGroupClass_quotient_of_surjective {ℭ : GroupClass.{u}} (hG : IsGroupClass ℭ)
    {A B : Type u} [Group A] [Group B] {K : Subgroup B} [K.Normal]
    (f : A →* B) (hf : Function.Surjective f) (hB : ℭ (B ⧸ K)) : ℭ (A ⧸ K.comap f) :=
  hG.of_mulEquiv (quotientMapMulEquivComap f hf).symm hB

private noncomputable def quotientMulEquivMap {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (K : Subgroup A) [K.Normal] [(K.map e.toMonoidHom).Normal] :
    (A ⧸ K) ≃* (B ⧸ K.map e.toMonoidHom) :=
  let φ : A →* B ⧸ K.map e.toMonoidHom :=
    (QuotientGroup.mk' (K.map e.toMonoidHom)).comp e.toMonoidHom
  have hker : K = φ.ker := by
    ext x; simp only [φ, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, Subgroup.mem_map]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy⟩
  (QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ
      ((QuotientGroup.mk'_surjective _).comp e.surjective))

private noncomputable def quotientSubgroupOfEquiv {G : Type*} [Group G] (N E : Subgroup G)
    [N.Normal] : (E ⧸ N.subgroupOf E) ≃* E.map (QuotientGroup.mk' N) :=
  let q := QuotientGroup.mk' N
  let φ : E →* E.map q :=
    (q.comp E.subtype).codRestrict (E.map q) fun x ↦ Subgroup.mem_map_of_mem q x.2
  have hker : N.subgroupOf E = φ.ker := by
    ext x; rw [MonoidHom.mem_ker, Subtype.ext_iff]; exact (QuotientGroup.eq_one_iff (x : G)).symm
  (QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩)

private lemma map_quotient_quotientMapMulEquivComap {A B : Type*} [Group A] [Group B]
    (φ : A →* B) (hφ : Function.Surjective φ) (M : Subgroup B) [M.Normal] (F : Subgroup A) :
    (F.map (QuotientGroup.mk' (M.comap φ))).map (quotientMapMulEquivComap φ hφ).toMonoidHom =
      (F.map φ).map (QuotientGroup.mk' M) := by
  ext y; obtain ⟨xbar, rfl⟩ := QuotientGroup.mk'_surjective M y
  obtain ⟨x, rfl⟩ := hφ xbar; simp only [Subgroup.mem_map, QuotientGroup.mk'_apply]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨φ a, ⟨a, ha, rfl⟩, h⟩,
    fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨QuotientGroup.mk a, ⟨a, ha, rfl⟩, h⟩⟩

private lemma sup_map_eq_of_map_quotient_eq_top {G : Type*} [Group G] {F H : Subgroup G}
    {K : Subgroup H} [K.Normal] (hFH : F ≤ H)
    (htop : (F.subgroupOf H).map (QuotientGroup.mk' K) = ⊤) : F ⊔ K.map H.subtype = H := by
  have hc := congrArg (Subgroup.comap (QuotientGroup.mk' K)) htop
  rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', Subgroup.comap_top] at hc
  have hm := congrArg (Subgroup.map H.subtype) hc
  rwa [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le hFH,
    Subgroup.map_top, Subgroup.range_subtype] at hm

private lemma map_symm_map {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') (F : Subgroup G) :
    (F.map e.toMonoidHom).map e.symm.toMonoidHom = F := by
  rw [Subgroup.map_map, (MonoidHom.ext e.symm_apply_apply :
    e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G), Subgroup.map_id]

namespace Subgroup

/-- A subgroup $F \le G$ is a *$\mathfrak{C}$-covering subgroup*
(`PaperLib.Subgroup.IsFormationCovering`) if $F \in \mathfrak{C}$ and $F K = H$ for every
intermediate subgroup $F \le H \le G$ and normal subgroup $K \trianglelefteq H$ with
$H / K \in \mathfrak{C}$. -/
def IsFormationCovering (ℭ : GroupClass.{u}) {G : Type u} [Group G] (F : Subgroup G) : Prop :=
  ℭ F ∧ ∀ (H : Subgroup G) (K : Subgroup H) [K.Normal],
    F ≤ H → ℭ (H ⧸ K) → F ⊔ K.map H.subtype = H

/-- Characterization of `PaperLib.Subgroup.IsFormationCovering`. -/
theorem isFormationCovering_iff {ℭ : GroupClass.{u}} {G : Type u} [Group G] {F : Subgroup G} :
    IsFormationCovering ℭ F ↔
      ℭ F ∧ ∀ (H : Subgroup G) (K : Subgroup H) [K.Normal],
        F ≤ H → ℭ (H ⧸ K) → F ⊔ K.map H.subtype = H := Iff.rfl

/-- Every $\mathfrak{C}$-covering subgroup belongs to $\mathfrak{C}$. -/
theorem IsFormationCovering.mem_class {ℭ : GroupClass.{u}} {G : Type u} [Group G] {F : Subgroup G}
    (hF : IsFormationCovering ℭ F) : ℭ F := hF.1

/-- Covering property of a $\mathfrak{C}$-covering subgroup $F \le H$ against $K \trianglelefteq H$
with $H / K \in \mathfrak{C}$. -/
theorem IsFormationCovering.sup_eq_of_normal {ℭ : GroupClass.{u}} {G : Type u} [Group G]
    {F : Subgroup G} (hF : IsFormationCovering ℭ F) {H : Subgroup G} (K : Subgroup H)
    [K.Normal] (hFH : F ≤ H) (hQ : ℭ (H ⧸ K)) : F ⊔ K.map H.subtype = H := hF.2 H K hFH hQ

/-- Covering property expressed inside the intermediate subgroup $H$:
`F.subgroupOf H ⊔ K = ⊤`. -/
theorem IsFormationCovering.sup_subgroupOf_eq_top {ℭ : GroupClass.{u}} {G : Type u} [Group G]
    {F : Subgroup G} (hF : IsFormationCovering ℭ F) {H : Subgroup G} (K : Subgroup H)
    [K.Normal] (hFH : F ≤ H) (hQ : ℭ (H ⧸ K)) : F.subgroupOf H ⊔ K = ⊤ := by
  refine Subgroup.map_injective H.subtype_injective ?_
  rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le hFH, Subgroup.map_top,
    Subgroup.range_subtype]; exact hF.sup_eq_of_normal K hFH hQ

/-- For an isomorphism-closed group class $\mathfrak{C}$, the full group $\top \le G$ is
$\mathfrak{C}$-covering if and only if $G \in \mathfrak{C}$. -/
theorem isFormationCovering_top_iff {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G : Type u} [Group G] : IsFormationCovering ℭ (⊤ : Subgroup G) ↔ ℭ G :=
  ⟨fun h ↦ hℭ.of_mulEquiv Subgroup.topEquiv h.mem_class, fun hG ↦
    ⟨hℭ.of_mulEquiv Subgroup.topEquiv.symm hG, fun _ _ _ htop _ ↦
      by obtain rfl := top_unique htop; exact top_unique le_sup_left⟩⟩

/-- If $\mathfrak{C}$ is isomorphism-closed and $G \in \mathfrak{C}$, then the only
$\mathfrak{C}$-covering subgroup of $G$ is $\top$. -/
theorem IsFormationCovering.eq_top_of_mem {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G : Type u} [Group G] {F : Subgroup G} (hF : IsFormationCovering ℭ F) (hG : ℭ G) : F = ⊤ := by
  have hQ : ℭ ((⊤ : Subgroup G) ⧸ (⊥ : Subgroup (⊤ : Subgroup G))) :=
    hℭ.of_mulEquiv (QuotientGroup.quotientBot.trans Subgroup.topEquiv).symm hG
  simpa using hF.sup_eq_of_normal (H := ⊤) (⊥ : Subgroup (⊤ : Subgroup G)) le_top hQ

/-- Group isomorphisms transport $\mathfrak{C}$-covering subgroups when $\mathfrak{C}$ is
isomorphism-closed. -/
theorem IsFormationCovering.map_mulEquiv {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G G' : Type u} [Group G] [Group G'] {F : Subgroup G} (hF : IsFormationCovering ℭ F)
    (e : G ≃* G') : IsFormationCovering ℭ (F.map e.toMonoidHom) := by
  refine ⟨hℭ.of_mulEquiv (e.subgroupMap F) hF.mem_class, fun H' K' _ hFH' hQ' ↦ ?_⟩
  let H : Subgroup G := H'.comap e.toMonoidHom
  let eH : H ≃* H' := (H.equivMapOfInjective e.toMonoidHom e.injective).trans
    (MulEquiv.subgroupCongr (H'.map_comap_eq_self_of_surjective e.surjective))
  have hsup := congrArg (Subgroup.map e.toMonoidHom)
    (hF.sup_eq_of_normal (K'.comap eH.toMonoidHom) (Subgroup.map_le_iff_le_comap.mp hFH')
      (isGroupClass_quotient_of_surjective hℭ eH.toMonoidHom eH.surjective hQ'))
  rw [Subgroup.map_sup, Subgroup.map_comap_eq_self_of_surjective e.surjective] at hsup
  have hK' : ((K'.comap eH.toMonoidHom).map H.subtype).map e.toMonoidHom = K'.map H'.subtype := by
    ext y; simp only [Subgroup.mem_map, Subgroup.coe_subtype]; constructor
    · rintro ⟨_, ⟨⟨a, ha⟩, haK, rfl⟩, rfl⟩; exact ⟨⟨e a, ha⟩, haK, rfl⟩
    · rintro ⟨⟨x, hx⟩, hxK, rfl⟩
      obtain ⟨a, rfl⟩ := e.surjective x; exact ⟨a, ⟨⟨a, hx⟩, hxK, rfl⟩, rfl⟩
  rwa [hK'] at hsup

/-- Isomorphism invariance of `PaperLib.Subgroup.IsFormationCovering` for isomorphism-closed
classes. -/
theorem isFormationCovering_map_mulEquiv_iff {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G G' : Type u} [Group G] [Group G'] (e : G ≃* G') {F : Subgroup G} :
    IsFormationCovering ℭ (F.map e.toMonoidHom) ↔ IsFormationCovering ℭ F :=
  ⟨fun h ↦ map_symm_map e F ▸ h.map_mulEquiv hℭ e.symm, fun h ↦ h.map_mulEquiv hℭ e⟩

/-- Conjugation preserves $\mathfrak{C}$-covering subgroups. -/
theorem IsFormationCovering.conj_smul {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G : Type u} [Group G] {F : Subgroup G} (hF : IsFormationCovering ℭ F) (g : G) :
    IsFormationCovering ℭ (MulAut.conj g • F) := hF.map_mulEquiv hℭ (MulAut.conj g)

/-- Conjugation invariance of `PaperLib.Subgroup.IsFormationCovering`. -/
theorem isFormationCovering_conj_smul_iff {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G : Type u} [Group G] (g : G) {F : Subgroup G} :
    IsFormationCovering ℭ (MulAut.conj g • F) ↔ IsFormationCovering ℭ F :=
  isFormationCovering_map_mulEquiv_iff hℭ (MulAut.conj g)

/-- **Subgroup persistence**: if $F$ is $\mathfrak{C}$-covering in $G$ and $F \le M \le G$, then
`F.subgroupOf M` is $\mathfrak{C}$-covering in $M$. -/
theorem IsFormationCovering.subgroupOf {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G : Type u} [Group G] {F M : Subgroup G} (hF : IsFormationCovering ℭ F) (hFM : F ≤ M) :
    IsFormationCovering ℭ (F.subgroupOf M) := by
  refine ⟨hℭ.of_mulEquiv (Subgroup.subgroupOfEquivOfLe hFM).symm hF.mem_class,
    fun H₀ K₀ _ hFH₀ hQ₀ ↦ ?_⟩
  let H : Subgroup G := H₀.map M.subtype
  have hFH : F ≤ H := (Subgroup.map_subgroupOf_eq_of_le hFM) ▸ Subgroup.map_mono hFH₀
  let eH : H₀ ≃* H := H₀.equivMapOfInjective M.subtype M.subtype_injective
  let K : Subgroup H := K₀.map eH.toMonoidHom
  have : K.Normal := Subgroup.Normal.map inferInstance eH.toMonoidHom eH.surjective
  have hsup := hF.sup_eq_of_normal K hFH (hℭ.of_mulEquiv (quotientMulEquivMap eH K₀) hQ₀)
  refine Subgroup.map_injective M.subtype_injective ?_
  rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le hFM]
  have hK_eq : (K₀.map H₀.subtype).map M.subtype = K.map H.subtype := by
    ext x; simp only [Subgroup.mem_map, Subgroup.coe_subtype]; constructor
    · rintro ⟨_, ⟨⟨b, hbH⟩, hbK, hba⟩, rfl⟩
      exact ⟨eH ⟨b, hbH⟩, ⟨⟨b, hbH⟩, hbK, rfl⟩, congrArg Subtype.val hba⟩
    · rintro ⟨_, ⟨⟨b, hbH⟩, hbK, rfl⟩, rfl⟩; exact ⟨b, ⟨⟨b, hbH⟩, hbK, rfl⟩, rfl⟩
  rwa [hK_eq]

/-- **Quotient persistence**: if $\mathfrak{C}$ is isomorphism- and quotient-closed, $F$ is
$\mathfrak{C}$-covering in $G$, and $N \trianglelefteq G$, then $F N / N$ is
$\mathfrak{C}$-covering in $G / N$. -/
theorem IsFormationCovering.map_quotient {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    (hQ : IsQuotientClosed ℭ) {G : Type u} [Group G] {F : Subgroup G}
    (hF : IsFormationCovering ℭ F) (N : Subgroup G) [N.Normal] :
    IsFormationCovering ℭ (F.map (QuotientGroup.mk' N)) := by
  let q := QuotientGroup.mk' N; have hq_surj := QuotientGroup.mk'_surjective N
  refine ⟨isGroupClass_of_surjective hℭ hQ
    ((q.comp F.subtype).codRestrict (F.map q) fun x ↦ Subgroup.mem_map_of_mem q x.2)
    (fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩) hF.mem_class, fun Hbar Kbar _ hFHbar hQbar ↦ ?_⟩
  let H : Subgroup G := Hbar.comap q
  let ψ : H →* Hbar := (q.comp H.subtype).codRestrict Hbar fun x ↦ x.2
  have hsup := congrArg (Subgroup.map q) (hF.sup_eq_of_normal (Kbar.comap ψ)
    (Subgroup.map_le_iff_le_comap.mp hFHbar) (isGroupClass_quotient_of_surjective hℭ ψ
      (fun ⟨y, hy⟩ ↦ by obtain ⟨x, rfl⟩ := hq_surj y; exact ⟨⟨x, hy⟩, rfl⟩) hQbar))
  rw [Subgroup.map_sup, Subgroup.map_comap_eq_self_of_surjective hq_surj] at hsup
  refine le_antisymm (sup_le hFHbar (Subgroup.map_subtype_le Kbar)) (hsup.symm.trans_le ?_)
  refine sup_le_sup_left (fun _ hmem ↦ ?_) _
  rcases hmem with ⟨_, ⟨k, hk, rfl⟩, rfl⟩; exact Subgroup.mem_map.mpr ⟨ψ k, hk, rfl⟩

/-- **Lifting persistence**: if $N \trianglelefteq G$, $N \le E \le G$, $F \le E$, $E / N$ is
$\mathfrak{C}$-covering in $G / N$, and $F$ is $\mathfrak{C}$-covering in $E$, then $F$ is
$\mathfrak{C}$-covering in $G$. -/
theorem IsFormationCovering.of_map_quotient_of_subgroupOf {ℭ : GroupClass.{u}}
    (hℭ : IsGroupClass ℭ) (hQ : IsQuotientClosed ℭ) {G : Type u} [Group G]
    {N E F : Subgroup G} [N.Normal] (hNE : N ≤ E) (hFE : F ≤ E)
    (hEbar : IsFormationCovering ℭ (E.map (QuotientGroup.mk' N)))
    (hFE_cov : IsFormationCovering ℭ (F.subgroupOf E)) : IsFormationCovering ℭ F := by
  let q := QuotientGroup.mk' N
  have hE_quot : ℭ (E ⧸ N.subgroupOf E) :=
    hℭ.of_mulEquiv (quotientSubgroupOfEquiv N E).symm hEbar.mem_class
  have hF_sup_N : F ⊔ N = E := by
    let K_E : Subgroup (⊤ : Subgroup E) := (N.subgroupOf E).comap (⊤ : Subgroup E).subtype
    have : K_E.Normal := Subgroup.normal_comap _
    have hs := congrArg (Subgroup.map E.subtype) <| congrArg (Subgroup.map (⊤ : Subgroup E).subtype)
      (hFE_cov.sup_subgroupOf_eq_top (H := ⊤) K_E le_top <| hℭ.of_mulEquiv
        (quotientMapMulEquivComap (⊤ : Subgroup E).subtype Subgroup.topEquiv.surjective).symm
        hE_quot)
    rwa [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le le_top,
      Subgroup.map_comap_eq_self_of_surjective Subgroup.topEquiv.surjective, Subgroup.map_top,
      Subgroup.range_subtype, Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le hFE,
      Subgroup.map_subgroupOf_eq_of_le hNE, Subgroup.map_top, Subgroup.range_subtype] at hs
  refine ⟨hℭ.of_mulEquiv (Subgroup.subgroupOfEquivOfLe hFE) hFE_cov.mem_class,
    fun H K hK hFH hHK ↦ ?_⟩
  let K_G : Subgroup G := K.map H.subtype; have hKG_le : K_G ≤ H := Subgroup.map_subtype_le K
  have hH_norm_KG : H ≤ Subgroup.normalizer (K_G : Set G) := fun h hh k ↦
    have hdir : ∀ h ∈ H, ∀ k ∈ K_G, h * k * h⁻¹ ∈ K_G := by
      rintro h hh _ ⟨⟨x, hxH⟩, hxK, rfl⟩
      exact ⟨⟨h * x * h⁻¹, H.mul_mem (H.mul_mem hh hxH) (H.inv_mem hh)⟩,
        hK.conj_mem _ hxK ⟨h, hh⟩, rfl⟩
    ⟨hdir h hh k, fun hk ↦ by simpa [mul_assoc] using hdir h⁻¹ (H.inv_mem hh) _ hk⟩
  let Hbar : Subgroup (G ⧸ N) := H.map q; let Kbar : Subgroup Hbar := (K_G.map q).subgroupOf Hbar
  have : Kbar.Normal := ⟨fun ⟨y, hy⟩ hy_mem ⟨z, hz⟩ ↦ by
    obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hz; obtain ⟨k, hk, hky⟩ := Subgroup.mem_map.mp hy_mem
    refine Subgroup.mem_map.mpr ⟨h * k * h⁻¹, (hH_norm_KG hh k).mp hk, ?_⟩
    change q (h * k * h⁻¹) = q h * Hbar.subtype ⟨y, hy⟩ * (q h)⁻¹
    rw [map_mul, map_mul, map_inv, hky]⟩
  let φ : H →* Hbar ⧸ Kbar := (QuotientGroup.mk' Kbar).comp
    ((q.comp H.subtype).codRestrict Hbar fun x ↦ Subgroup.mem_map_of_mem q x.2)
  have hφ_surj : Function.Surjective φ :=
    (QuotientGroup.mk'_surjective Kbar).comp fun ⟨_, h, hh, rfl⟩ ↦ ⟨⟨h, hh⟩, rfl⟩
  have hsup_bar := hEbar.sup_subgroupOf_eq_top Kbar (by
    rw [← hF_sup_N, Subgroup.map_sup, (Subgroup.map_eq_bot_iff N).mpr (QuotientGroup.ker_mk' N).ge,
      sup_bot_eq]; exact Subgroup.map_mono hFH) <| isGroupClass_of_surjective hℭ hQ
    (QuotientGroup.lift K φ fun k hk ↦ (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.mem_map.mpr ⟨k.1, ⟨k, hk, rfl⟩, rfl⟩))
    (fun y ↦ by obtain ⟨x, rfl⟩ := hφ_surj y; exact ⟨QuotientGroup.mk x, rfl⟩) hHK
  have hded : H = (H ⊓ E) ⊔ K_G := by
    refine le_antisymm (fun h hh ↦ ?_) (sup_le inf_le_left hKG_le)
    obtain ⟨_, ⟨e, heE, hye⟩, _, ⟨k, hkKG, hyk⟩, hyh⟩ := Subgroup.mem_sup_of_normal_right.mp
      (hsup_bar ▸ Subgroup.mem_top (⟨q h, Subgroup.mem_map_of_mem q hh⟩ : Hbar))
    have hq_eq : q (e * k) = q h := by rw [map_mul, hye, hyk]; exact congrArg Subtype.val hyh
    rw [show h = (h * k⁻¹) * k by group]
    exact Subgroup.mul_mem_sup ⟨H.mul_mem hh (H.inv_mem (hKG_le hkKG)), by
      rw [show h * k⁻¹ = (h / (e * k)) * e by rw [div_eq_mul_inv]; group]
      exact E.mul_mem (hNE (QuotientGroup.eq_iff_div_mem.mp hq_eq.symm)) heE⟩ hkKG
  let M : Subgroup E := (H ⊓ E).subgroupOf E
  have hFM' : F.subgroupOf E ≤ M := fun x hx ↦ ⟨hFH hx, x.2⟩
  let L : Subgroup M := (K_G.subgroupOf E).subgroupOf M
  have : L.Normal := ⟨fun x hxL g ↦ (hH_norm_KG g.2.1 x.1.1).mp hxL⟩
  let ι : M →* H ⧸ K := MonoidHom.mk ⟨fun x ↦ QuotientGroup.mk ⟨x.1.1, x.2.1⟩, rfl⟩ fun _ _ ↦ rfl
  have hι_surj : Function.Surjective ι := fun y ↦ by
    obtain ⟨⟨h, hh⟩, rfl⟩ := QuotientGroup.mk_surjective y
    have hsupH : (H ⊓ E).subgroupOf H ⊔ K = ⊤ := Subgroup.map_injective H.subtype_injective <| by
      rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le inf_le_left, Subgroup.map_top,
        Subgroup.range_subtype]; exact hded.symm
    obtain ⟨u, hu, k, hk, huk⟩ :=
      Subgroup.mem_sup_of_normal_right.mp (hsupH ▸ Subgroup.mem_top (⟨h, hh⟩ : H))
    refine ⟨⟨⟨u.1, hu.2⟩, hu⟩, ?_⟩
    change (QuotientGroup.mk ⟨u.1, hu.1⟩ : H ⧸ K) = QuotientGroup.mk ⟨h, hh⟩
    rw [show (⟨u.1, hu.1⟩ : H) = u from rfl, ← huk, QuotientGroup.mk_mul,
      (QuotientGroup.eq_one_iff k).mpr hk, mul_one]
  have hι_ker : L = ι.ker := by
    ext x; rw [MonoidHom.mem_ker]
    change x.1.1 ∈ K_G ↔ (QuotientGroup.mk ⟨x.1.1, x.2.1⟩ : H ⧸ K) = 1
    rw [QuotientGroup.eq_one_iff]
    exact ⟨fun ⟨y, hyK, hyx⟩ ↦ (Subtype.ext hyx : y = ⟨x.1.1, x.2.1⟩) ▸ hyK,
      fun hx ↦ ⟨⟨x.1.1, x.2.1⟩, hx, rfl⟩⟩
  have hcovE := congrArg (Subgroup.map E.subtype) <| congrArg (Subgroup.map M.subtype)
    (hFE_cov.sup_subgroupOf_eq_top L hFM' (hℭ.of_mulEquiv ((QuotientGroup.quotientMulEquivOfEq
      hι_ker).trans (QuotientGroup.quotientKerEquivOfSurjective ι hι_surj)).symm hHK))
  rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le hFM', Subgroup.map_top,
    Subgroup.range_subtype, Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le hFE,
    Subgroup.map_subgroupOf_eq_of_le inf_le_right] at hcovE
  have hLE_le : (L.map M.subtype).map E.subtype ≤ K_G := by
    rintro _ ⟨_, ⟨_, hxL, rfl⟩, rfl⟩; exact hxL
  refine le_antisymm (sup_le hFH hKG_le) (le_of_eq ?_)
  calc H = (H ⊓ E) ⊔ K_G := hded
    _ = (F ⊔ (L.map M.subtype).map E.subtype) ⊔ K_G := by rw [hcovE]
    _ = F ⊔ ((L.map M.subtype).map E.subtype ⊔ K_G) := by ac_rfl
    _ = F ⊔ K_G := by rw [sup_of_le_right hLE_le]

/-- A subgroup $M \le G$ is *$\mathfrak{C}$-maximal* (`PaperLib.Subgroup.IsFormationMaximal`)
if $M \in \mathfrak{C}$ and $L = M$ for every $M \le L \le G$ with $L \in \mathfrak{C}$. -/
def IsFormationMaximal (ℭ : GroupClass.{u}) {G : Type u} [Group G] (M : Subgroup G) : Prop :=
  ℭ M ∧ ∀ (L : Subgroup G), M ≤ L → ℭ L → L = M

/-- Characterization of `PaperLib.Subgroup.IsFormationMaximal`. -/
theorem isFormationMaximal_iff {ℭ : GroupClass.{u}} {G : Type u} [Group G] {M : Subgroup G} :
    IsFormationMaximal ℭ M ↔ ℭ M ∧ ∀ (L : Subgroup G), M ≤ L → ℭ L → L = M := Iff.rfl

/-- Every $\mathfrak{C}$-maximal subgroup belongs to $\mathfrak{C}$. -/
theorem IsFormationMaximal.mem_class {ℭ : GroupClass.{u}} {G : Type u} [Group G] {M : Subgroup G}
    (hM : IsFormationMaximal ℭ M) : ℭ M := hM.1

/-- Any $\mathfrak{C}$-subgroup containing a $\mathfrak{C}$-maximal subgroup equals it. -/
theorem IsFormationMaximal.eq_of_le {ℭ : GroupClass.{u}} {G : Type u} [Group G] {M L : Subgroup G}
    (hM : IsFormationMaximal ℭ M) (hML : M ≤ L) (hL : ℭ L) : L = M := hM.2 L hML hL

/-- Group isomorphisms transport $\mathfrak{C}$-maximal subgroups. -/
theorem IsFormationMaximal.map_mulEquiv {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G G' : Type u} [Group G] [Group G'] {M : Subgroup G} (hM : IsFormationMaximal ℭ M)
    (e : G ≃* G') : IsFormationMaximal ℭ (M.map e.toMonoidHom) := by
  refine ⟨hℭ.of_mulEquiv (e.subgroupMap M) hM.mem_class, fun L hML hL ↦ ?_⟩
  have heq := hM.eq_of_le (Subgroup.map_le_iff_le_comap.mp hML) (hℭ.of_mulEquiv
    ((L.comap e.toMonoidHom).equivMapOfInjective e.toMonoidHom e.injective |>.trans
      (MulEquiv.subgroupCongr (L.map_comap_eq_self_of_surjective e.surjective))).symm hL)
  have hmap := congrArg (Subgroup.map e.toMonoidHom) heq
  rwa [Subgroup.map_comap_eq_self_of_surjective e.surjective] at hmap

/-- Isomorphism invariance of `PaperLib.Subgroup.IsFormationMaximal`. -/
theorem isFormationMaximal_map_mulEquiv_iff {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G G' : Type u} [Group G] [Group G'] (e : G ≃* G') {M : Subgroup G} :
    IsFormationMaximal ℭ (M.map e.toMonoidHom) ↔ IsFormationMaximal ℭ M :=
  ⟨fun h ↦ map_symm_map e M ▸ h.map_mulEquiv hℭ e.symm, fun h ↦ h.map_mulEquiv hℭ e⟩

/-- Every $\mathfrak{C}$-covering subgroup is $\mathfrak{C}$-maximal when $\mathfrak{C}$ is
isomorphism-closed. -/
theorem IsFormationCovering.isFormationMaximal {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G : Type u} [Group G] {F : Subgroup G} (hF : IsFormationCovering ℭ F) :
    IsFormationMaximal ℭ F :=
  ⟨hF.mem_class, fun L hFL hL ↦ by
    simpa using (hF.sup_eq_of_normal (⊥ : Subgroup L) hFL
      (hℭ.of_mulEquiv QuotientGroup.quotientBot.symm hL)).symm⟩

/-- A subgroup $F \le G$ is a *$\mathfrak{C}$-projector*
(`PaperLib.Subgroup.IsFormationProjector`) if for every normal subgroup $N \trianglelefteq G$,
the image $F N / N$ is $\mathfrak{C}$-maximal in $G / N$. -/
def IsFormationProjector (ℭ : GroupClass.{u}) {G : Type u} [Group G] (F : Subgroup G) : Prop :=
  ∀ (N : Subgroup G) [N.Normal], IsFormationMaximal ℭ (F.map (QuotientGroup.mk' N))

/-- Characterization of `PaperLib.Subgroup.IsFormationProjector`. -/
theorem isFormationProjector_iff {ℭ : GroupClass.{u}} {G : Type u} [Group G] {F : Subgroup G} :
    IsFormationProjector ℭ F ↔
      ∀ (N : Subgroup G) [N.Normal], IsFormationMaximal ℭ (F.map (QuotientGroup.mk' N)) := Iff.rfl

/-- Every $\mathfrak{C}$-projector of $G$ has $\mathfrak{C}$-maximal image in $G / N$ for every
$N \trianglelefteq G$. -/
theorem IsFormationProjector.isFormationMaximal_quotient {ℭ : GroupClass.{u}} {G : Type u}
    [Group G] {F : Subgroup G} (hF : IsFormationProjector ℭ F) (N : Subgroup G) [N.Normal] :
    IsFormationMaximal ℭ (F.map (QuotientGroup.mk' N)) := hF N

/-- Every $\mathfrak{C}$-projector is $\mathfrak{C}$-maximal in the ambient group (when
$\mathfrak{C}$ is isomorphism-closed). -/
theorem IsFormationProjector.isFormationMaximal {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G : Type u} [Group G] {F : Subgroup G} (hF : IsFormationProjector ℭ F) :
    IsFormationMaximal ℭ F := by
  have heq : (F.map (QuotientGroup.mk' (⊥ : Subgroup G))).map
      QuotientGroup.quotientBot.toMonoidHom = F := by
    ext x; exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ h ▸ ha, fun hx ↦ ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩
  exact heq ▸ (hF (⊥ : Subgroup G)).map_mulEquiv hℭ QuotientGroup.quotientBot

/-- Every $\mathfrak{C}$-projector belongs to $\mathfrak{C}$ (when $\mathfrak{C}$ is
isomorphism-closed). -/
theorem IsFormationProjector.mem_class {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G : Type u} [Group G] {F : Subgroup G} (hF : IsFormationProjector ℭ F) : ℭ F :=
  (hF.isFormationMaximal hℭ).mem_class

/-- Group isomorphisms transport $\mathfrak{C}$-projectors when $\mathfrak{C}$ is
isomorphism-closed. -/
theorem IsFormationProjector.map_mulEquiv {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G G' : Type u} [Group G] [Group G'] {F : Subgroup G} (hF : IsFormationProjector ℭ F)
    (e : G ≃* G') : IsFormationProjector ℭ (F.map e.toMonoidHom) := fun N' _ ↦
  (map_quotient_quotientMapMulEquivComap e.toMonoidHom e.surjective N' F) ▸
    (hF (N'.comap e.toMonoidHom)).map_mulEquiv hℭ
      (quotientMapMulEquivComap e.toMonoidHom e.surjective)

/-- Isomorphism invariance of `PaperLib.Subgroup.IsFormationProjector` for isomorphism-closed
classes. -/
theorem isFormationProjector_map_mulEquiv_iff {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G G' : Type u} [Group G] [Group G'] (e : G ≃* G') {F : Subgroup G} :
    IsFormationProjector ℭ (F.map e.toMonoidHom) ↔ IsFormationProjector ℭ F :=
  ⟨fun h ↦ map_symm_map e F ▸ h.map_mulEquiv hℭ e.symm, fun h ↦ h.map_mulEquiv hℭ e⟩

/-- Conjugation preserves $\mathfrak{C}$-projectors when $\mathfrak{C}$ is isomorphism-closed. -/
theorem IsFormationProjector.conj_smul {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G : Type u} [Group G] {F : Subgroup G} (hF : IsFormationProjector ℭ F) (g : G) :
    IsFormationProjector ℭ (MulAut.conj g • F) := hF.map_mulEquiv hℭ (MulAut.conj g)

/-- Conjugation invariance of `PaperLib.Subgroup.IsFormationProjector`. -/
theorem isFormationProjector_conj_smul_iff {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G : Type u} [Group G] (g : G) {F : Subgroup G} :
    IsFormationProjector ℭ (MulAut.conj g • F) ↔ IsFormationProjector ℭ F :=
  isFormationProjector_map_mulEquiv_iff hℭ (MulAut.conj g)

/-- Quotient persistence of $\mathfrak{C}$-projectors when $\mathfrak{C}$ is isomorphism-closed. -/
theorem IsFormationProjector.map_quotient {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G : Type u} [Group G] {F : Subgroup G} (hF : IsFormationProjector ℭ F)
    (N : Subgroup G) [N.Normal] : IsFormationProjector ℭ (F.map (QuotientGroup.mk' N)) := fun M _ ↦
  (map_quotient_quotientMapMulEquivComap (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    M F) ▸ (hF (M.comap (QuotientGroup.mk' N))).map_mulEquiv hℭ
      (quotientMapMulEquivComap (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N))

/-- For any isomorphism- and quotient-closed group class $\mathfrak{C}$, every
$\mathfrak{C}$-covering subgroup is a $\mathfrak{C}$-projector. -/
theorem IsFormationCovering.isFormationProjector {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    (hQ : IsQuotientClosed ℭ) {G : Type u} [Group G] {F : Subgroup G}
    (hF : IsFormationCovering ℭ F) : IsFormationProjector ℭ F :=
  fun N _ ↦ (hF.map_quotient hℭ hQ N).isFormationMaximal hℭ

/-- **Doerk–Hawkes Intermediate-Projector Characterization**: for any isomorphism- and
quotient-closed group class $\mathfrak{C}$, a subgroup $F \le G$ is $\mathfrak{C}$-covering if and
only if $F$ is a $\mathfrak{C}$-projector in every intermediate subgroup $F \le H \le G$. -/
theorem isFormationCovering_iff_forall_subgroupOf_isFormationProjector {ℭ : GroupClass.{u}}
    (hℭ : IsGroupClass ℭ) (hQ : IsQuotientClosed ℭ) {G : Type u} [Group G] {F : Subgroup G} :
    IsFormationCovering ℭ F ↔
      ∀ (H : Subgroup G), F ≤ H → IsFormationProjector ℭ (F.subgroupOf H) := by
  refine ⟨fun hF H hFH ↦ (hF.subgroupOf hℭ hFH).isFormationProjector hℭ hQ, fun h ↦ ?_⟩
  refine ⟨hℭ.of_mulEquiv (Subgroup.subgroupOfEquivOfLe le_rfl) ((h F le_rfl).mem_class hℭ),
    fun H K _ hFH hHK ↦ sup_map_eq_of_map_quotient_eq_top hFH
      (((h H hFH).isFormationMaximal_quotient K).eq_of_le le_top
        (hℭ.of_mulEquiv Subgroup.topEquiv.symm hHK)).symm⟩

end Subgroup

end CoveringAndProjector

/-! ### 2. Gaschütz's existence and conjugacy theorem for saturated formations -/

section GaschutzTheorem

private lemma subgroup_inf_sup_of_normal_left {G : Type*} [Group G]
    {N F H : Subgroup G} [N.Normal] (hFH : F ≤ H) (hsup : N ⊔ F = ⊤) : (N ⊓ H) ⊔ F = H := by
  refine le_antisymm (sup_le inf_le_right hFH) fun h hh ↦ ?_
  obtain ⟨n, hn, f, hf, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp (hsup ▸ Subgroup.mem_top h)
  exact Subgroup.mul_mem_sup ⟨hn, by simpa using H.mul_mem hh (H.inv_mem (hFH hf))⟩ hf

private lemma subgroup_sup_inf_of_normal_left {G : Type*} [Group G]
    {N M F : Subgroup G} [N.Normal] (hNM : N ≤ M) (hsup : N ⊔ F = ⊤) : N ⊔ (M ⊓ F) = M := by
  refine le_antisymm (sup_le hNM inf_le_left) fun m hm ↦ ?_
  obtain ⟨n, hn, f, hf, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp (hsup ▸ Subgroup.mem_top m)
  exact Subgroup.mul_mem_sup hn ⟨by simpa using M.mul_mem (M.inv_mem (hNM hn)) hm, hf⟩

private lemma subgroupOf_sup_eq_top {G : Type*} [Group G] {A B E : Subgroup G}
    (hAE : A ≤ E) (hBE : B ≤ E) (hsup : A ⊔ B = E) : A.subgroupOf E ⊔ B.subgroupOf E = ⊤ :=
  Subgroup.map_injective E.subtype_injective <| by
    rwa [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le hAE,
      Subgroup.map_subgroupOf_eq_of_le hBE, Subgroup.map_top, Subgroup.range_subtype]

private lemma isComplement'_subgroupOf {G : Type*} [Group G] {A B E : Subgroup G} [A.Normal]
    (hAE : A ≤ E) (hBE : B ≤ E) (hdisj : A ⊓ B = ⊥) (hsup : A ⊔ B = E) :
    (A.subgroupOf E).IsComplement' (B.subgroupOf E) :=
  Subgroup.isLocalComplement_top_iff.mp ⟨Subgroup.map_injective E.subtype_injective <| by
    rw [Subgroup.map_bot]
    change ((A ⊓ B).subgroupOf E).map E.subtype = ⊥
    rw [Subgroup.map_subgroupOf_eq_of_le (inf_le_left.trans hAE), hdisj],
    subgroupOf_sup_eq_top hAE hBE hsup⟩

private lemma isMulCommutative_map_quotient {G : Type*} [Group G] {N Q : Subgroup G} [Q.Normal]
    (hN : IsMulCommutative N) : IsMulCommutative (N.map (QuotientGroup.mk' Q)) := ⟨⟨fun a b ↦ by
  obtain ⟨_, x, hx, rfl⟩ := a; obtain ⟨_, y, hy, rfl⟩ := b
  have hxy : x * y = y * x := congrArg Subtype.val (hN.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  exact Subtype.ext (show QuotientGroup.mk' Q x * QuotientGroup.mk' Q y =
    QuotientGroup.mk' Q y * QuotientGroup.mk' Q x by rw [← map_mul, hxy, map_mul])⟩⟩

private lemma isMulCommutative_subgroupOf {G : Type*} [Group G] {N E : Subgroup G}
    (hN : IsMulCommutative N) : IsMulCommutative (N.subgroupOf E) :=
  ⟨⟨fun a b ↦ Subtype.ext <| Subtype.ext <| show (a.1.1 : G) * b.1.1 = b.1.1 * a.1.1 from
    congrArg Subtype.val (hN.is_comm.comm ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩)⟩⟩

private lemma map_conj_smul_quotient {G : Type*} [Group G] (Q F : Subgroup G) [Q.Normal] (g : G) :
    (MulAut.conj g • F).map (QuotientGroup.mk' Q) =
      MulAut.conj (QuotientGroup.mk' Q g) • (F.map (QuotientGroup.mk' Q)) := by
  change (F.map (MulAut.conj g).toMonoidHom).map (QuotientGroup.mk' Q) =
    (F.map (QuotientGroup.mk' Q)).map (MulAut.conj (QuotientGroup.mk' Q g)).toMonoidHom
  rw [Subgroup.map_map, Subgroup.map_map]
  exact congrArg (Subgroup.map · F) (MonoidHom.ext fun x ↦ by simp [MulAut.conj_apply])

private lemma eq_left_or_eq_top_of_isComplement'_of_isMinimalNormal {G : Type*} [Group G]
    {N F H : Subgroup G} (hN : PaperLib.Subgroup.IsMinimalNormal N) [IsMulCommutative N]
    (hcomp : N.IsComplement' F) (hFH : F ≤ H) : H = F ∨ H = ⊤ := by
  have : N.Normal := hN.normal
  have hsup : N ⊔ H = ⊤ :=
    top_unique <| hcomp.sup_eq_top.symm.trans_le (sup_le le_sup_left (hFH.trans le_sup_right))
  rcases hN.eq_bot_or_eq_self (PaperLib.Subgroup.normal_inf_of_normal_comm_of_sup_eq_top hsup)
      inf_le_left with hbot | hself
  · exact Or.inl (by rw [← subgroup_inf_sup_of_normal_left hFH hcomp.sup_eq_top, hbot, bot_sup_eq])
  · exact Or.inr (top_unique <| hcomp.sup_eq_top.symm.trans_le (sup_le (hself ▸ inf_le_right) hFH))

private lemma isGroupClass_congr_complement {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G : Type u} [Group G] {N F : Subgroup G} [N.Normal] (hcomp : N.IsComplement' F) :
    ℭ F ↔ ℭ (G ⧸ N) := by
  let φ : F →* G ⧸ N := (QuotientGroup.mk' N).comp F.subtype
  exact hℭ.congr (MulEquiv.ofBijective φ ⟨(MonoidHom.ker_eq_bot_iff _).mp <| eq_bot_iff.mpr
    fun x hx ↦ Subgroup.mem_bot.mpr (Subtype.ext
      (Subgroup.disjoint_def.mp hcomp.disjoint ((QuotientGroup.eq_one_iff (x : G)).mp hx) x.2)),
    fun y ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y
      obtain ⟨n, hn, f, hf, rfl⟩ :=
        Subgroup.mem_sup_of_normal_left.mp (hcomp.sup_eq_top ▸ Subgroup.mem_top g)
      exact ⟨⟨f, hf⟩, (QuotientGroup.eq_iff_div_mem.mpr (by simpa using hn)).symm⟩⟩)

private lemma isSubdirectClosed_mem_of_inf_eq_bot {ℭ : GroupClass.{u}} (hF : IsFormation ℭ)
    {G : Type u} [Group G] {N₁ N₂ : Subgroup G} [N₁.Normal] [N₂.Normal]
    (hinf : N₁ ⊓ N₂ = ⊥) (h₁ : ℭ (G ⧸ N₁)) (h₂ : ℭ (G ⧸ N₂)) : ℭ G :=
  (isGroupClass_of hF).of_mulEquiv
    ((QuotientGroup.quotientMulEquivOfEq hinf).trans QuotientGroup.quotientBot)
    (isSubdirectClosed_iff.mp (isSubdirectClosed_of hF) G N₁ N₂ h₁ h₂)

private lemma isMinimalNormal_map_of_disjoint {G : Type*} [Group G] {N Q : Subgroup G}
    (hN : PaperLib.Subgroup.IsMinimalNormal N) [Q.Normal] (hNQ : N ⊓ Q = ⊥) :
    PaperLib.Subgroup.IsMinimalNormal (N.map (QuotientGroup.mk' Q)) := by
  let q := QuotientGroup.mk' Q; have hN_norm : N.Normal := hN.normal
  refine ⟨Subgroup.Normal.map hN_norm q (QuotientGroup.mk'_surjective Q), fun hbot ↦ hN.ne_bot ?_,
    fun Lbar _ hLN ↦ ?_⟩
  · rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot
    exact le_bot_iff.mp (hNQ ▸ le_inf le_rfl hbot)
  · rcases hN.eq_bot_or_eq_self (inferInstance : (Lbar.comap q ⊓ N).Normal) inf_le_right
        with hLbot | hLself
    · left; refine eq_bot_iff.mpr fun y hyL ↦ ?_; obtain ⟨n, hn, rfl⟩ := hLN hyL
      have hn1 : n = 1 := Subgroup.mem_bot.mp (hLbot ▸ (⟨hyL, hn⟩ : n ∈ Lbar.comap q ⊓ N))
      rw [hn1, map_one]; exact Subgroup.one_mem _
    · right; refine le_antisymm hLN fun y hy ↦ ?_
      obtain ⟨n, hn, rfl⟩ := hy; exact (hLself.symm ▸ hn : n ∈ Lbar.comap q ⊓ N).1

private lemma isComplement'_map_of_le {G : Type*} [Group G] {N F Q : Subgroup G}
    [N.Normal] [Q.Normal] (hcomp : N.IsComplement' F) (hQF : Q ≤ F) :
    (N.map (QuotientGroup.mk' Q)).IsComplement' (F.map (QuotientGroup.mk' Q)) := by
  let q := QuotientGroup.mk' Q
  refine Subgroup.isLocalComplement_top_iff.mp ⟨eq_bot_iff.mpr ?_, ?_⟩
  · rintro y ⟨⟨n, hn, rfl⟩, ⟨f, hf, hnf⟩⟩
    have hn_F : n ∈ F := by
      simpa [div_eq_mul_inv] using
        F.mul_mem (F.inv_mem (hQF (QuotientGroup.eq_iff_div_mem.mp hnf))) hf
    rw [Subgroup.disjoint_def.mp hcomp.disjoint hn hn_F, map_one]; exact Subgroup.one_mem _
  · rw [← Subgroup.map_sup, hcomp.sup_eq_top,
      Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective Q)]

private lemma mem_quotient_quotient_map {ℭ : GroupClass.{u}} (hF : IsFormation ℭ)
    {G : Type u} [Group G] {N Q : Subgroup G} [N.Normal] [Q.Normal] (hQN : ℭ (G ⧸ N)) :
    ℭ ((G ⧸ Q) ⧸ N.map (QuotientGroup.mk' Q)) := by
  let qQ := QuotientGroup.mk' Q; let φ : G →* (G ⧸ Q) ⧸ N.map qQ := (QuotientGroup.mk' _).comp qQ
  have hφ : Function.Surjective φ :=
    (QuotientGroup.mk'_surjective (N.map qQ)).comp (QuotientGroup.mk'_surjective Q)
  exact isGroupClass_of_surjective (isGroupClass_of hF) (isQuotientClosed_of hF)
    (QuotientGroup.lift N φ fun n hn ↦ (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.mem_map_of_mem qQ hn))
    (fun y ↦ by obtain ⟨g, rfl⟩ := hφ y; exact ⟨QuotientGroup.mk g, rfl⟩) hQN

private lemma conj_smul_eq_of_map_quotient_eq {G : Type*} [Group G] {Q F₁ F₂ : Subgroup G}
    [Q.Normal] (hQF₁ : Q ≤ F₁) (hQF₂ : Q ≤ F₂) {g : G}
    (hmap : MulAut.conj (QuotientGroup.mk' Q g) • F₁.map (QuotientGroup.mk' Q) =
      F₂.map (QuotientGroup.mk' Q)) : MulAut.conj g • F₁ = F₂ := by
  let q := QuotientGroup.mk' Q
  have hcomap := congrArg (Subgroup.comap q) ((map_conj_smul_quotient Q F₁ g).trans hmap)
  rw [Subgroup.comap_map_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk'] at hcomap
  have hQ_conj : Q ≤ MulAut.conj g • F₁ :=
    (Subgroup.Normal.conj_smul_eq_self g Q) ▸ Subgroup.map_mono hQF₁
  rwa [sup_eq_left.mpr hQ_conj, sup_eq_left.mpr hQF₂] at hcomap

private lemma card_quotient_lt_of_ne_bot {G : Type*} [Group G] [Finite G] {N : Subgroup G}
    (hN : N ≠ ⊥) : Nat.card (G ⧸ N) < Nat.card G := by
  rw [← N.card_mul_index, N.index_eq_card]
  exact lt_mul_of_one_lt_left Nat.card_pos (N.one_lt_card_iff_ne_bot.mpr hN)

private lemma subgroup_normalizer_inter_normal {G : Type*} [Group G] {M F : Subgroup G}
    [hM : M.Normal] : F ≤ Subgroup.normalizer ((M ⊓ F : Subgroup G) : Set G) := fun f hf y ↦
  ⟨fun hy ↦ ⟨hM.conj_mem y hy.1 f, F.mul_mem (F.mul_mem hf hy.2) (F.inv_mem hf)⟩,
    fun hy ↦ ⟨by simpa [mul_assoc] using hM.conj_mem (f * y * f⁻¹) hy.1 f⁻¹,
      by simpa [mul_assoc] using F.mul_mem (F.mul_mem (F.inv_mem hf) hy.2) hf⟩⟩

private lemma map_conj_smul_subgroupOf {G : Type*} [Group G] {E F : Subgroup G} (hFE : F ≤ E)
    (h : E) : (MulAut.conj h • F.subgroupOf E).map E.subtype = MulAut.conj (h : G) • F := by
  ext x; simp only [Subgroup.mem_map, Subgroup.coe_subtype]
  exact ⟨fun ⟨_, ⟨⟨a, _⟩, haF, rfl⟩, hax⟩ ↦ ⟨a, haF, hax⟩,
    fun ⟨a, haF, hax⟩ ↦ ⟨_, ⟨⟨a, hFE haF⟩, haF, rfl⟩, hax⟩⟩

private lemma normal_inf_of_sup_eq_top_of_isMulCommutative {E : Type*} [Group E]
    {N F : Subgroup E} [N.Normal] (hN : IsMulCommutative N) (hsup : F ⊔ N = ⊤) :
    (F ⊓ N).Normal := ⟨fun x hx e ↦ by
  obtain ⟨f, hf, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hsup ▸ Subgroup.mem_top e)
  have hcomm : n * x = x * n := congrArg Subtype.val (hN.is_comm.comm ⟨n, hn⟩ ⟨x, hx.2⟩)
  rw [show f * n * x * (f * n)⁻¹ = f * (n * x * n⁻¹) * f⁻¹ by group, hcomm, mul_inv_cancel_right]
  exact ⟨F.mul_mem (F.mul_mem hf hx.1) (F.inv_mem hf), ‹N.Normal›.conj_mem x hx.2 f⟩⟩

private lemma isComplement'_map_quotient_of_inf_le {G : Type*} [Group G] {N K Q : Subgroup G}
    [N.Normal] [Q.Normal] (hQN : Q ≤ N) (hsup : K ⊔ N = ⊤) (hinf : K ⊓ N ≤ Q) :
    (N.map (QuotientGroup.mk' Q)).IsComplement' (K.map (QuotientGroup.mk' Q)) := by
  let q := QuotientGroup.mk' Q; refine Subgroup.isLocalComplement_top_iff.mp ⟨eq_bot_iff.mpr ?_, ?_⟩
  · rintro y ⟨⟨n, hn, rfl⟩, ⟨k, hk, hnk⟩⟩
    have hkN : k ∈ N := by
      rw [← div_mul_cancel k n]; exact N.mul_mem (hQN (QuotientGroup.eq_iff_div_mem.mp hnk)) hn
    rw [← hnk]; exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff k).mpr (hinf ⟨hk, hkN⟩))
  · rw [← Subgroup.map_sup, sup_comm, hsup,
      Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective Q)]

private theorem complement_conj_inductive {ℭ : GroupClass.{u}} (hF : IsFormation ℭ) :
    ∀ (n : ℕ) (G : Type u) [Group G] [Finite G] [Group.IsSolvable G], Nat.card G = n →
      ∀ {N F₁ F₂ : Subgroup G} [N.Normal], PaperLib.Subgroup.IsMinimalNormal N →
        ℭ (G ⧸ N) → ¬ ℭ G → N.IsComplement' F₁ → N.IsComplement' F₂ →
        ∃ g : G, MulAut.conj g • F₁ = F₂ := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ _ hcard N F₁ F₂ hN_norm hN hQN hnot h₁ h₂
    obtain ⟨_, p, hp, hNP, -⟩ := hN.exists_prime_isPGroup_exponent_of_isSolvable
    have : Fact p.Prime := ⟨hp⟩
    let qN := QuotientGroup.mk' N; have hqN_surj := QuotientGroup.mk'_surjective N
    by_cases hnt : Nontrivial (G ⧸ N)
    · obtain ⟨M_atom, hAtom, -⟩ :=
        (eq_bot_or_exists_atom_le (⊤ : PaperLib.NormalSubgroup (G ⧸ N))).resolve_left top_ne_bot
      let Mbar : Subgroup (G ⧸ N) := M_atom.toSubgroup
      have hMbar_min : PaperLib.Subgroup.IsMinimalNormal Mbar :=
        (PaperLib.NormalSubgroup.isAtom_iff M_atom).mp hAtom
      obtain ⟨-, q, hq, hMq, -⟩ := hMbar_min.exists_prime_isPGroup_exponent_of_isSolvable
      have : Fact q.Prime := ⟨hq⟩
      let M : Subgroup G := Mbar.comap qN; have hM_norm : M.Normal := Subgroup.normal_comap _
      have hNM : N ≤ M := (QuotientGroup.ker_mk' N).symm.le.trans (MonoidHom.ker_le_comap qN Mbar)
      have hN_lt_M : N < M := lt_of_le_of_ne hNM fun hEq ↦ hMbar_min.ne_bot <| by
        rw [← Subgroup.map_comap_eq_self_of_surjective hqN_surj Mbar,
          show Mbar.comap qN = M from rfl, ← hEq, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
      have : (N.subgroupOf M).Normal := Subgroup.normal_subgroupOf
      have hMN_equiv : (M ⧸ N.subgroupOf M) ≃* Mbar := (quotientSubgroupOfEquiv N M).trans
        (MulEquiv.subgroupCongr (Subgroup.map_comap_eq_self_of_surjective hqN_surj Mbar))
      by_cases hqp : q = p
      · subst hqp
        have : Group.IsNilpotent M := (isPiGroup_singleton_iff_isPGroup.mp <|
          IsPiGroup.of_subgroup_of_quotient (N := N.subgroupOf M)
            (isPiGroup_singleton_iff_isPGroup.mpr
              (hNP.of_equiv (Subgroup.subgroupOfEquivOfLe hNM).symm))
            (isPiGroup_singleton_iff_isPGroup.mpr (hMq.of_equiv hMN_equiv.symm))).isNilpotent
        have hNM_ne_bot : N.subgroupOf M ≠ ⊥ := fun hbot ↦ hN.ne_bot <| by
          have hm := congrArg (Subgroup.map M.subtype) hbot
          rwa [Subgroup.map_subgroupOf_eq_of_le hNM, Subgroup.map_bot] at hm
        let Z_G : Subgroup G := (Subgroup.center M).map M.subtype
        have : Z_G.Normal := ConjAct.normal_of_characteristic_of_normal
        have hNZ_ne : N ⊓ Z_G ≠ ⊥ := fun hbot ↦ Group.IsNilpotent.inf_center_ne_bot_of_normal
          hNM_ne_bot <| eq_bot_iff.mpr fun x ⟨hxN, hxZ⟩ ↦ Subgroup.mem_bot.mpr (Subtype.ext
            (Subgroup.mem_bot.mp (hbot ▸ ⟨hxN, Subgroup.mem_map_of_mem M.subtype hxZ⟩)))
        have hN_le_ZG :=
          (hN.eq_bot_or_eq_self inferInstance inf_le_left).resolve_left hNZ_ne ▸ inf_le_right
        let P₁ : Subgroup G := M ⊓ F₁
        have hP₁_norm : P₁.Normal := by
          rw [← Subgroup.normalizer_eq_top_iff, ← top_le_iff, ← h₁.sup_eq_top, sup_le_iff]
          refine ⟨fun n hn x ↦ ?_, subgroup_normalizer_inter_normal⟩
          obtain ⟨z, hzZ, rfl⟩ := Subgroup.mem_map.mp (hN_le_ZG hn)
          have hcomm : ∀ y ∈ M, M.subtype z * y * (M.subtype z)⁻¹ = y := fun y hy ↦ by
            have hzc := congrArg Subtype.val (Subgroup.mem_center_iff.mp hzZ ⟨y, hy⟩).symm
            change M.subtype z * y = y * M.subtype z at hzc; rw [hzc, mul_inv_cancel_right]
          exact ⟨fun hx ↦ (hcomm x hx.1).symm ▸ hx, fun hx ↦ by
            have hxM : x ∈ M := by
              simpa [mul_assoc] using
                hM_norm.conj_mem (M.subtype z * x * (M.subtype z)⁻¹) hx.1 (M.subtype z)⁻¹
            rwa [hcomm x hxM] at hx⟩
        have hP₁_ne_bot : P₁ ≠ ⊥ := fun hbot ↦ hN_lt_M.ne <| by
          rw [← subgroup_sup_inf_of_normal_left hNM h₁.sup_eq_top,
            show M ⊓ F₁ = P₁ from rfl, hbot, sup_bot_eq]
        have hP₁_inf_N : P₁ ⊓ N = ⊥ := eq_bot_iff.mpr fun x ⟨hxP, hxN⟩ ↦
          Subgroup.mem_bot.mpr (Subgroup.disjoint_def.mp h₁.disjoint hxN hxP.2)
        by_cases hP₁F₂ : P₁ ≤ F₂
        · obtain ⟨gbar, hgbar⟩ := ih (Nat.card (G ⧸ P₁))
            (hcard ▸ card_quotient_lt_of_ne_bot hP₁_ne_bot) (G ⧸ P₁) rfl
            (isMinimalNormal_map_of_disjoint hN (inf_comm P₁ N ▸ hP₁_inf_N))
            (mem_quotient_quotient_map hF hQN)
            (fun hQP₁ ↦ hnot (isSubdirectClosed_mem_of_inf_eq_bot hF hP₁_inf_N hQP₁ hQN))
            (isComplement'_map_of_le h₁ inf_le_right) (isComplement'_map_of_le h₂ hP₁F₂)
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective P₁ gbar
          exact ⟨g, conj_smul_eq_of_map_quotient_eq inf_le_right hP₁F₂ hgbar⟩
        · have hF₂_sup_P₁ : F₂ ⊔ P₁ = ⊤ :=
            (eq_left_or_eq_top_of_isComplement'_of_isMinimalNormal hN h₂ le_sup_left).resolve_left
              (lt_of_le_of_ne le_sup_left fun hEq ↦ hP₁F₂ (le_sup_right.trans hEq.symm.le)).ne'
          let qP₁ := QuotientGroup.mk' P₁
          have hF₂_map_top : F₂.map qP₁ = ⊤ := by
            rw [← Subgroup.map_top_of_surjective qP₁ (QuotientGroup.mk'_surjective P₁),
              ← hF₂_sup_P₁, Subgroup.map_sup,
              (Subgroup.map_eq_bot_iff P₁).mpr (QuotientGroup.ker_mk' P₁).ge, sup_bot_eq]
          exact absurd (isSubdirectClosed_mem_of_inf_eq_bot hF hP₁_inf_N
            (isGroupClass_of_surjective (isGroupClass_of hF) (isQuotientClosed_of hF)
              (qP₁.comp F₂.subtype) (fun y ↦ by
                obtain ⟨x, hxF₂, rfl⟩ := Subgroup.mem_map.mp (hF₂_map_top ▸ Subgroup.mem_top y)
                exact ⟨⟨x, hxF₂⟩, rfl⟩)
              ((isGroupClass_congr_complement (isGroupClass_of hF) h₂).mpr hQN)) hQN) hnot
      · let Q₁ : Subgroup G := M ⊓ F₁; let Q₂ : Subgroup G := M ⊓ F₂
        have hsylow_mk : ∀ {F : Subgroup G}, N.IsComplement' F →
            IsPGroup q (↥((M ⊓ F).subgroupOf M)) ∧ ¬ q ∣ ((M ⊓ F).subgroupOf M).index := by
          intro F hcomp
          have hsub_comp : (N.subgroupOf M).IsComplement' ((M ⊓ F).subgroupOf M) :=
            isComplement'_subgroupOf hNM inf_le_left
              (eq_bot_iff.mpr fun x ⟨hxN, _, hxF⟩ ↦
                Subgroup.mem_bot.mpr (Subgroup.disjoint_def.mp hcomp.disjoint hxN hxF))
              (subgroup_sup_inf_of_normal_left hNM hcomp.sup_eq_top)
          let φ : ↥((M ⊓ F).subgroupOf M) →* (M ⧸ N.subgroupOf M) :=
            (QuotientGroup.mk' (N.subgroupOf M)).comp ((M ⊓ F).subgroupOf M).subtype
          have hQ_equiv : ↥((M ⊓ F).subgroupOf M) ≃* Mbar :=
            (MulEquiv.ofBijective φ ⟨(MonoidHom.ker_eq_bot_iff _).mp <| eq_bot_iff.mpr fun x hx ↦
              Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.disjoint_def.mp hsub_comp.disjoint
                ((QuotientGroup.eq_one_iff (x : M)).mp hx) x.2)), fun y ↦ by
              obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective (N.subgroupOf M) y
              obtain ⟨n, hn, k, hk, hmk⟩ := Subgroup.mem_sup_of_normal_left.mp
                (hsub_comp.sup_eq_top ▸ Subgroup.mem_top m)
              refine ⟨⟨k, hk⟩, ?_⟩; change QuotientGroup.mk k = QuotientGroup.mk m
              rw [← hmk]; exact (QuotientGroup.eq_iff_div_mem.mpr (by simpa using hn)).symm⟩).trans
              hMN_equiv
          refine ⟨hMq.of_equiv hQ_equiv.symm, fun hdvd ↦ ?_⟩
          rw [hsub_comp.index_eq_card, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNM).toEquiv]
            at hdvd
          obtain ⟨k, hk⟩ := hNP.exists_card_eq; rw [hk] at hdvd
          exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))
        obtain ⟨hQ₁_p, hQ₁_ndvd⟩ := hsylow_mk h₁; obtain ⟨hQ₂_p, hQ₂_ndvd⟩ := hsylow_mk h₂
        obtain ⟨m, hm⟩ := MulAction.exists_smul_eq M
          (hQ₁_p.toSylow hQ₁_ndvd) (hQ₂_p.toSylow hQ₂_ndvd)
        have hm_sub : MulAut.conj m • Q₁.subgroupOf M = Q₂.subgroupOf M :=
          congrArg (fun S : Sylow q M ↦ (S : Subgroup M)) hm
        have hm_G : MulAut.conj (m : G) • Q₁ = Q₂ := by
          have hm_map := congrArg (Subgroup.map M.subtype) hm_sub
          rwa [map_conj_smul_subgroupOf (inf_le_left : Q₁ ≤ M),
            Subgroup.map_subgroupOf_eq_of_le (inf_le_left : Q₂ ≤ M)] at hm_map
        let F₁' : Subgroup G := MulAut.conj (m : G) • F₁
        have h₁' : N.IsComplement' F₁' := h₁.conj_smul (m : G)
        have hMF₁' : M ⊓ F₁' = Q₂ := by
          calc M ⊓ F₁' = (MulAut.conj (m : G) • M) ⊓ (MulAut.conj (m : G) • F₁) := by
                rw [Subgroup.Normal.conj_smul_eq_self (m : G) M]
            _ = MulAut.conj (m : G) • (M ⊓ F₁) := (Subgroup.map_inf M F₁
                (MulAut.conj (m : G)).toMonoidHom (MulAut.conj (m : G)).injective).symm
            _ = Q₂ := hm_G
        have hQ₂_le_F₁' : Q₂ ≤ F₁' := hMF₁' ▸ inf_le_right
        have hQ₂_ne_bot : Q₂ ≠ ⊥ := fun hbot ↦ hN_lt_M.ne <| by
          rw [← subgroup_sup_inf_of_normal_left hNM h₂.sup_eq_top, show M ⊓ F₂ = Q₂ from rfl, hbot,
            sup_bot_eq]
        let L : Subgroup G := Subgroup.normalizer (Q₂ : Set G)
        have hF₁'_le_L : F₁' ≤ L := by
          dsimp only [L]; rw [← hMF₁']; exact subgroup_normalizer_inter_normal
        have hF₂_le_L : F₂ ≤ L := subgroup_normalizer_inter_normal
        have hNL_sup : N ⊔ L = ⊤ := top_unique <|
          h₂.sup_eq_top.symm.trans_le (sup_le le_sup_left (hF₂_le_L.trans le_sup_right))
        rcases hN.eq_bot_or_eq_self (PaperLib.Subgroup.normal_inf_of_normal_comm_of_sup_eq_top
            hNL_sup) inf_le_left with hbot | hself
        · exact ⟨(m : G),
            (by rw [← subgroup_inf_sup_of_normal_left hF₁'_le_L h₁'.sup_eq_top, hbot, bot_sup_eq] :
              L = F₁').symm.trans
            (by rw [← subgroup_inf_sup_of_normal_left hF₂_le_L h₂.sup_eq_top, hbot, bot_sup_eq])⟩
        · have : Q₂.Normal := Subgroup.normalizer_eq_top_iff.mp <| top_unique <|
            h₂.sup_eq_top.symm.trans_le (sup_le (hself ▸ inf_le_right) hF₂_le_L)
          have hQ₂_inf_N : Q₂ ⊓ N = ⊥ := eq_bot_iff.mpr fun x ⟨hxQ, hxN⟩ ↦
            Subgroup.mem_bot.mpr (Subgroup.disjoint_def.mp h₂.disjoint hxN hxQ.2)
          obtain ⟨gbar, hgbar⟩ := ih (Nat.card (G ⧸ Q₂))
            (hcard ▸ card_quotient_lt_of_ne_bot hQ₂_ne_bot) (G ⧸ Q₂) rfl
            (isMinimalNormal_map_of_disjoint hN (inf_comm Q₂ N ▸ hQ₂_inf_N))
            (mem_quotient_quotient_map hF hQN)
            (fun hQQ₂ ↦ hnot (isSubdirectClosed_mem_of_inf_eq_bot hF hQ₂_inf_N hQQ₂ hQN))
            (isComplement'_map_of_le h₁' hQ₂_le_F₁') (isComplement'_map_of_le h₂ inf_le_right)
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Q₂ gbar
          exact ⟨g * (m : G), by rw [map_mul, mul_smul]; exact
            conj_smul_eq_of_map_quotient_eq hQ₂_le_F₁' inf_le_right hgbar⟩
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have hN_top : N = ⊤ := eq_top_iff.mpr fun g _ ↦
        (QuotientGroup.eq_one_iff g).mp (Subsingleton.elim (qN g) 1)
      exact ⟨1, by simp [top_disjoint.mp (hN_top ▸ h₁.disjoint),
        top_disjoint.mp (hN_top ▸ h₂.disjoint)]⟩

namespace Subgroup

/-- **Gaschütz Covering Criterion for Minimal Normal Complements**: if $\mathfrak{C}$ is a
formation, $G$ is solvable, $N \trianglelefteq G$ is a minimal normal subgroup with
$G / N \in \mathfrak{C}$ and $G \notin \mathfrak{C}$, then any complement $F$ of $N$ in $G$ is
$\mathfrak{C}$-covering. -/
theorem isFormationCovering_of_isComplement'_of_isMinimalNormal
    {ℭ : GroupClass.{u}} (hF : IsFormation ℭ) {G : Type u} [Group G] [Group.IsSolvable G]
    {N F : Subgroup G} [N.Normal] (hN : PaperLib.Subgroup.IsMinimalNormal N)
    (hQ : ℭ (G ⧸ N)) (hnot : ¬ ℭ G) (hcomp : N.IsComplement' F) : IsFormationCovering ℭ F := by
  have : IsMulCommutative N := hN.isMulCommutative_of_isSolvable
  refine ⟨(isGroupClass_congr_complement (isGroupClass_of hF) hcomp).mpr hQ, fun H K _ hFH hHK ↦ ?_⟩
  rcases eq_left_or_eq_top_of_isComplement'_of_isMinimalNormal hN hcomp hFH with rfl | rfl
  · exact sup_of_le_left (Subgroup.map_subtype_le K)
  · let K₀ : Subgroup G := K.map Subgroup.topEquiv.toMonoidHom
    have : K₀.Normal := Subgroup.Normal.map inferInstance _ Subgroup.topEquiv.surjective
    have hGK₀ : ℭ (G ⧸ K₀) := (isGroupClass_of hF).of_mulEquiv
      (quotientMulEquivMap Subgroup.topEquiv K) hHK
    rcases hN.eq_bot_or_eq_self (inferInstance : (N ⊓ K₀).Normal) inf_le_left with hbot | hself
    · exact absurd (isSubdirectClosed_mem_of_inf_eq_bot hF hbot hQ hGK₀) hnot
    · exact top_unique <| hcomp.sup_eq_top.symm.trans_le
        (sup_le ((hself ▸ inf_le_right).trans le_sup_right) le_sup_left)

end Subgroup

private theorem gaschutz_inductive_step {ℭ : GroupClass.{u}} (hF : IsFormation ℭ)
    (hSat : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ℭ (H ⧸ frattini H) → ℭ H) :
    ∀ (n : ℕ) (G : Type u) [Group G] [Finite G] [Group.IsSolvable G], Nat.card G = n →
      (∃ F : Subgroup G, Subgroup.IsFormationCovering ℭ F) ∧
      (∀ {F₁ F₂ : Subgroup G}, Subgroup.IsFormationCovering ℭ F₁ →
        Subgroup.IsFormationCovering ℭ F₂ → ∃ g : G, MulAut.conj g • F₁ = F₂) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ _ hcard
    by_cases hnt : Nontrivial G
    · obtain ⟨M_atom, hAtom, -⟩ :=
        (eq_bot_or_exists_atom_le (⊤ : PaperLib.NormalSubgroup G)).resolve_left top_ne_bot
      let N : Subgroup G := M_atom.toSubgroup
      have hN : PaperLib.Subgroup.IsMinimalNormal N :=
        (PaperLib.NormalSubgroup.isAtom_iff M_atom).mp hAtom
      have : N.Normal := hN.normal; have : IsMulCommutative N := hN.isMulCommutative_of_isSolvable
      let q := QuotientGroup.mk' N; have hq_surj := QuotientGroup.mk'_surjective N
      obtain ⟨⟨Ebar, hEbar⟩, hconj_quot⟩ := ih (Nat.card (G ⧸ N))
        (hcard ▸ card_quotient_lt_of_ne_bot hN.ne_bot) (G ⧸ N) rfl
      refine ⟨?_, ?_⟩
      · let E : Subgroup G := Ebar.comap q
        rcases eq_or_lt_of_le (le_top : E ≤ ⊤) with hE_top | hE_lt
        · have hEbar_top : Ebar = ⊤ := by
            rw [← Subgroup.map_comap_eq_self_of_surjective hq_surj Ebar,
              show Ebar.comap q = E from rfl, hE_top, Subgroup.map_top_of_surjective q hq_surj]
          have hQN : ℭ (G ⧸ N) :=
            (Subgroup.isFormationCovering_top_iff (isGroupClass_of hF)).mp (hEbar_top ▸ hEbar)
          by_cases hG : ℭ G
          · exact ⟨⊤, (Subgroup.isFormationCovering_top_iff (isGroupClass_of hF)).mpr hG⟩
          · have hnot_frat : ¬ N ≤ frattini G := fun hle ↦ hG <| hSat G inferInstance <|
              isGroupClass_of_surjective (isGroupClass_of hF) (isQuotientClosed_of hF)
                (QuotientGroup.lift N (QuotientGroup.mk' (frattini G)) fun x hx ↦
                  (QuotientGroup.eq_one_iff x).mpr (hle hx))
                (fun y ↦ by obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (frattini G) y
                            exact ⟨QuotientGroup.mk g, rfl⟩) hQN
            obtain ⟨F, hcomp⟩ := ((open PaperLib.Subgroup in
              IsMinimalNormal.exists_isComplement'_iff_not_le_frattini_of_isSolvable) hN).mpr
              hnot_frat
            exact ⟨F, Subgroup.isFormationCovering_of_isComplement'_of_isMinimalNormal hF hN hQN hG
              hcomp⟩
        · obtain ⟨⟨F₀, hF₀⟩, -⟩ := ih (Nat.card E)
            (hcard ▸ (Subgroup.card_lt_of_lt hE_lt).trans_eq Subgroup.card_top) E rfl
          let F : Subgroup G := F₀.map E.subtype; have hFE : F ≤ E := Subgroup.map_subtype_le F₀
          have hF_sub : F.subgroupOf E = F₀ :=
            Subgroup.comap_map_eq_self_of_injective E.subtype_injective F₀
          have hNE : N ≤ E :=
            (QuotientGroup.ker_mk' N).symm.le.trans (MonoidHom.ker_le_comap q Ebar)
          have hE_map : E.map q = Ebar := Subgroup.map_comap_eq_self_of_surjective hq_surj Ebar
          exact ⟨F, Subgroup.IsFormationCovering.of_map_quotient_of_subgroupOf (isGroupClass_of hF)
            (isQuotientClosed_of hF) hNE hFE (hE_map ▸ hEbar) (hF_sub ▸ hF₀)⟩
      · intro F₁ F₂ h₁ h₂
        obtain ⟨gbar, hgbar⟩ := hconj_quot
          (h₁.map_quotient (isGroupClass_of hF) (isQuotientClosed_of hF) N)
          (h₂.map_quotient (isGroupClass_of hF) (isQuotientClosed_of hF) N)
        obtain ⟨g₁, rfl⟩ := hq_surj gbar; let F₁' : Subgroup G := MulAut.conj g₁ • F₁
        have h₁' := h₁.conj_smul (isGroupClass_of hF) g₁
        have hmap_eq : F₁'.map q = F₂.map q := (map_conj_smul_quotient N F₁ g₁).trans hgbar
        let E : Subgroup G := F₂ ⊔ N
        have hF₁'_le_E : F₁' ≤ E := by
          have hc := Subgroup.le_comap_map q F₁'
          rwa [hmap_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk'] at hc
        rcases eq_or_lt_of_le (le_top : E ≤ ⊤) with hE_top | hE_lt
        · by_cases hG : ℭ G
          · exact ⟨g₁, (h₁'.eq_top_of_mem (isGroupClass_of hF) hG).trans
              (h₂.eq_top_of_mem (isGroupClass_of hF) hG).symm⟩
          · have hF₁'_sup : F₁' ⊔ N = ⊤ := by
              rw [← QuotientGroup.ker_mk' N, ← Subgroup.comap_map_eq, hmap_eq,
                Subgroup.comap_map_eq, QuotientGroup.ker_mk']; exact hE_top
            have hcomp_mk : ∀ {F : Subgroup G}, Subgroup.IsFormationCovering ℭ F →
                F ⊔ N = ⊤ → N.IsComplement' F := fun hcov hsup ↦ by
              rcases hN.eq_bot_or_eq_self (PaperLib.Subgroup.normal_inf_of_normal_comm_of_sup_eq_top
                  (sup_comm _ N ▸ hsup)) inf_le_left with hbot | hself
              · exact Subgroup.isLocalComplement_top_iff.mp ⟨hbot, sup_comm _ N ▸ hsup⟩
              · exact absurd ((Subgroup.isFormationCovering_top_iff (isGroupClass_of hF)).mp
                  ((top_unique <| hsup.symm.trans_le (sup_le le_rfl (hself ▸ inf_le_right))) ▸
                    hcov)) hG
            have hcomp₂ : N.IsComplement' F₂ := hcomp_mk h₂ hE_top
            obtain ⟨g₂, hg₂⟩ := complement_conj_inductive hF (Nat.card G) G rfl hN
              ((isGroupClass_congr_complement (isGroupClass_of hF) hcomp₂).mp h₂.mem_class)
              hG (hcomp_mk h₁' hF₁'_sup) hcomp₂
            exact ⟨g₂ * g₁, by rw [map_mul, mul_smul]; exact hg₂⟩
        · obtain ⟨h, hh⟩ := (ih (Nat.card E)
            (hcard ▸ (Subgroup.card_lt_of_lt hE_lt).trans_eq Subgroup.card_top) E rfl).2
            (h₁'.subgroupOf (isGroupClass_of hF) hF₁'_le_E)
            (h₂.subgroupOf (isGroupClass_of hF) le_sup_left)
          refine ⟨(h : G) * g₁, ?_⟩; rw [map_mul, mul_smul]
          have hmap := congrArg (Subgroup.map E.subtype) hh
          rwa [map_conj_smul_subgroupOf hF₁'_le_E, Subgroup.map_subgroupOf_eq_of_le le_sup_left]
            at hmap
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact ⟨⟨⊤, (Subgroup.isFormationCovering_top_iff (isGroupClass_of hF)).mpr
        ((isGroupClass_of hF).of_subsingleton G)⟩, fun _ _ ↦ ⟨1, Subsingleton.elim _ _⟩⟩

private lemma inter_normal_le_of_isFormationMaximal {ℭ : GroupClass.{u}} (hF : IsFormation ℭ)
    {E : Type u} [Group E] {N F₁ F₂ : Subgroup E} [N.Normal] (hN_comm : IsMulCommutative N)
    (h₁ : Subgroup.IsFormationMaximal ℭ F₁) (h₂ : Subgroup.IsFormationMaximal ℭ F₂)
    (hsup₁ : F₁ ⊔ N = ⊤) (hsup₂ : F₂ ⊔ N = ⊤) : F₁ ⊓ N ≤ F₂ ⊓ N := by
  let N₁ : Subgroup E := F₁ ⊓ N
  have hN₁_le_N : N₁ ≤ N := inf_le_right; have hN₁_le_F₁ : N₁ ≤ F₁ := inf_le_left
  have hcomm_N : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x := fun x hx y hy ↦
    congrArg Subtype.val (hN_comm.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  have hN₁_norm : N₁.Normal := normal_inf_of_sup_eq_top_of_isMulCommutative hN_comm hsup₁
  let φ : F₁ →* MulAut N₁ := (MulAut.conjNormal (H := N₁)).comp F₁.subtype; let W := N₁ ⋊[φ] F₁
  let μ : W →* F₁ := SemidirectProduct.lift (Subgroup.inclusion hN₁_le_F₁) (MonoidHom.id F₁)
    fun f ↦ by ext n; simp [φ, MulAut.conjNormal_apply, mul_assoc]
  have hμ_surj : Function.Surjective μ := fun f ↦
    ⟨SemidirectProduct.inr f, SemidirectProduct.lift_inr _ _ _ f⟩
  have hinf_W : μ.ker ⊓ (SemidirectProduct.rightHom : W →* F₁).ker = ⊥ := eq_bot_iff.mpr
    fun w ⟨hμw, hrw⟩ ↦ by
      have hr : w.right = 1 := hrw; have h1 : μ w = 1 := hμw
      rw [← SemidirectProduct.inl_left_mul_inr_right w, map_mul, hr, map_one SemidirectProduct.inr,
        map_one, mul_one, SemidirectProduct.lift_inl] at h1
      have hl : w.left = 1 := Subgroup.inclusion_injective hN₁_le_F₁ h1
      exact Subgroup.mem_bot.mpr (by ext <;> simp [hl, hr])
  have hW_mem : ℭ W := isSubdirectClosed_mem_of_inf_eq_bot hF hinf_W
    ((isGroupClass_of hF).of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective μ hμ_surj).symm
      h₁.mem_class)
    ((isGroupClass_of hF).of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective
      (SemidirectProduct.rightHom : W →* F₁) fun f ↦ ⟨SemidirectProduct.inr f, rfl⟩).symm
      h₁.mem_class)
  let K_W : Subgroup W :=
    { carrier := {w | w.left = 1 ∧ (w.right : E) ∈ N₁}, one_mem' := ⟨rfl, N₁.one_mem⟩
      mul_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦
        ⟨show _ * φ _ _ = 1 by rw [ha1, hb1, map_one, mul_one], N₁.mul_mem ha2 hb2⟩
      inv_mem' := fun ⟨ha1, ha2⟩ ↦
        ⟨show φ _ _ = 1 by rw [ha1, inv_one, map_one], N₁.inv_mem ha2⟩ }
  have hKW_norm : K_W.Normal := ⟨fun x ⟨hx1, hx2⟩ g ↦ by
    refine ⟨?_, hN₁_norm.conj_mem _ hx2 g.right⟩
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, SemidirectProduct.inv_left]
    have htriv : φ x.right (φ g.right⁻¹ g.left⁻¹) = φ g.right⁻¹ g.left⁻¹ := by
      ext1; change (x.right : E) * (φ g.right⁻¹ g.left⁻¹ : E) * (x.right : E)⁻¹ =
        φ g.right⁻¹ g.left⁻¹
      rw [hcomm_N _ (hN₁_le_N hx2) _ (hN₁_le_N (φ g.right⁻¹ g.left⁻¹).2), mul_inv_cancel_right]
    rw [hx1, map_one, mul_one, SemidirectProduct.mul_right, map_mul, MulAut.mul_apply, htriv,
      ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply, mul_inv_cancel]⟩
  let qN := QuotientGroup.mk' N
  have hqN_one : ∀ {z : E}, z ∈ N → qN z = 1 := fun hz ↦ (QuotientGroup.eq_one_iff _).mpr hz
  let P : Subgroup (W × F₂) :=
    { carrier := {p | qN p.1.right = qN p.2}, one_mem' := rfl
      mul_mem' := fun ha hb ↦ by
        change qN ((_ : E) * _) = qN ((_ : E) * _); rw [map_mul, map_mul, ha, hb]
      inv_mem' := fun ha ↦ by change qN (_ : E)⁻¹ = qN (_ : E)⁻¹; rw [map_inv, map_inv, ha] }
  let π₂ : P →* F₂ := MonoidHom.mk ⟨fun p ↦ p.1.2, rfl⟩ fun _ _ ↦ rfl
  let π₁ : P →* (W ⧸ K_W) := MonoidHom.mk ⟨fun p ↦ QuotientGroup.mk p.1.1, rfl⟩ fun _ _ ↦ rfl
  have hP_quot : ℭ (P ⧸ (π₂.ker ⊓ π₁.ker)) := isSubdirectClosed_iff.mp (isSubdirectClosed_of hF)
    P π₂.ker π₁.ker
    ((isGroupClass_of hF).of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective π₂ fun f₂ ↦ by
      obtain ⟨f₁, hf₁, n, hn, hf₂⟩ := Subgroup.mem_sup_of_normal_right.mp
        (hsup₁ ▸ Subgroup.mem_top f₂.1)
      exact ⟨⟨(SemidirectProduct.inr ⟨f₁, hf₁⟩, f₂), by
        change qN f₁ = qN f₂.1; rw [← hf₂, map_mul, hqN_one hn, mul_one]⟩, rfl⟩).symm
      h₂.mem_class)
    ((isGroupClass_of hF).of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective π₁ fun wb ↦ by
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective wb
      obtain ⟨f₂, hf₂, n, hn, hw⟩ := Subgroup.mem_sup_of_normal_right.mp
        (hsup₂ ▸ Subgroup.mem_top (w.right : E))
      exact ⟨⟨(w, ⟨f₂, hf₂⟩), by
        change qN (w.right : E) = qN f₂; rw [← hw, map_mul, hqN_one hn, mul_one]⟩, rfl⟩).symm
      (isQuotientClosed_iff.mp (isQuotientClosed_of hF) W K_W hW_mem))
  let ψ₀ : P →* (F₂ ⊔ N₁ : Subgroup E) :=
    { toFun := fun p ↦ ⟨(p.1.1.left : E) * p.1.2,
        (F₂ ⊔ N₁).mul_mem (Subgroup.mem_sup_right p.1.1.left.2) (Subgroup.mem_sup_left p.1.2.2)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext <| by
        let n : E := (a.1.1.right : E)⁻¹ * a.1.2
        have hn : n ∈ N := by
          simpa [n, div_eq_mul_inv, mul_assoc] using
            ‹N.Normal›.conj_mem _ (QuotientGroup.eq_iff_div_mem.mp a.2.symm) (a.1.1.right : E)⁻¹
        have hconj_eq : (a.1.2 : E) * b.1.1.left * (a.1.2 : E)⁻¹ =
            (a.1.1.right : E) * b.1.1.left * (a.1.1.right : E)⁻¹ := by
          rw [show (a.1.2 : E) = a.1.1.right * n by simp [n], mul_inv_rev,
            show (a.1.1.right : E) * n * b.1.1.left * (n⁻¹ * (a.1.1.right : E)⁻¹) =
              (a.1.1.right : E) * (n * b.1.1.left * n⁻¹) * (a.1.1.right : E)⁻¹ by group,
            hcomm_N n hn _ (hN₁_le_N b.1.1.left.2), mul_inv_cancel_right]
        change (a.1.1.left : E) * ((a.1.1.right : E) * b.1.1.left * (a.1.1.right : E)⁻¹) *
            ((a.1.2 : E) * b.1.2) = ((a.1.1.left : E) * a.1.2) * ((b.1.1.left : E) * b.1.2)
        rw [← hconj_eq]; group }
  have hsup_mem : ℭ (F₂ ⊔ N₁ : Subgroup E) := isGroupClass_of_surjective (isGroupClass_of hF)
    (isQuotientClosed_of hF) (QuotientGroup.lift (π₂.ker ⊓ π₁.ker) ψ₀ fun p ⟨hp₂, hp₁⟩ ↦ by
      have h2 : p.1.2 = 1 := hp₂
      have h1 : p.1.1.left = 1 := ((QuotientGroup.eq_one_iff p.1.1).mp hp₁).1
      rw [MonoidHom.mem_ker, Subtype.ext_iff]; change (p.1.1.left : E) * p.1.2 = 1; simp [h1, h2])
    (fun y ↦ by
      have hy : (y : E) ∈ N₁ ⊔ F₂ := by rw [sup_comm]; exact y.2
      obtain ⟨n, hn, f₂, hf₂, hnf⟩ := Subgroup.mem_sup_of_normal_left.mp hy
      obtain ⟨f₁, hf₁, m, hm, hf₂'⟩ := Subgroup.mem_sup_of_normal_right.mp
        (hsup₁ ▸ Subgroup.mem_top f₂)
      exact ⟨QuotientGroup.mk ⟨(⟨⟨n, hn⟩, ⟨f₁, hf₁⟩⟩, ⟨f₂, hf₂⟩), by
        change qN f₁ = qN f₂; rw [← hf₂', map_mul, hqN_one hm, mul_one]⟩, Subtype.ext hnf⟩)
    hP_quot
  exact le_inf (le_sup_right.trans (h₂.eq_of_le le_sup_left hsup_mem).le) hN₁_le_N

private theorem exists_conj_complement_of_isFormationCovering {ℭ : GroupClass.{u}}
    (hF : IsFormation ℭ) :
    ∀ (n : ℕ) (E : Type u) [Group E] [Finite E] [Group.IsSolvable E], Nat.card E = n →
      ∀ {N C F : Subgroup E} [N.Normal], IsMulCommutative N →
        Subgroup.IsFormationCovering ℭ C → N.IsComplement' C → N.IsComplement' F →
        ∃ g : E, MulAut.conj g • F = C := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E _ _ _ hcard N C F hN_norm hN_comm hC hcomp_C hcomp_F
    by_cases hN_bot : N = ⊥
    · exact ⟨1, by simp [show C = ⊤ by simpa [hN_bot] using hcomp_C.sup_eq_top,
        show F = ⊤ by simpa [hN_bot] using hcomp_F.sup_eq_top]⟩
    · obtain ⟨M_atom, hAtom, hM_le⟩ := (eq_bot_or_exists_atom_le
        (PaperLib.NormalSubgroup.ofSubgroup N)).resolve_left fun hbot ↦
        hN_bot (congrArg PaperLib.NormalSubgroup.toSubgroup hbot)
      let M : Subgroup E := M_atom.toSubgroup
      have hM_min : PaperLib.Subgroup.IsMinimalNormal M :=
        (PaperLib.NormalSubgroup.isAtom_iff M_atom).mp hAtom
      have hM_norm : M.Normal := hM_min.normal; have hMN : M ≤ N := hM_le
      let q := QuotientGroup.mk' M; have hq_surj := QuotientGroup.mk'_surjective M
      obtain ⟨gbar, hgbar⟩ := ih (Nat.card (E ⧸ M))
        (hcard ▸ card_quotient_lt_of_ne_bot hM_min.ne_bot) (E ⧸ M) rfl
        (isMulCommutative_map_quotient hN_comm)
        (hC.map_quotient (isGroupClass_of hF) (isQuotientClosed_of hF) M)
        (isComplement'_map_quotient_of_inf_le hMN (sup_comm N C ▸ hcomp_C.sup_eq_top)
          ((inf_comm C N).trans_le hcomp_C.disjoint.le_bot |>.trans bot_le))
        (isComplement'_map_quotient_of_inf_le hMN (sup_comm N F ▸ hcomp_F.sup_eq_top)
          ((inf_comm F N).trans_le hcomp_F.disjoint.le_bot |>.trans bot_le))
      obtain ⟨g₁, rfl⟩ := hq_surj gbar; let F' : Subgroup E := MulAut.conj g₁ • F
      have hmap_eq : F'.map q = C.map q := (map_conj_smul_quotient M F g₁).trans hgbar
      let E₁ : Subgroup E := M ⊔ C
      have hME₁ : M ≤ E₁ := le_sup_left; have hCE₁ : C ≤ E₁ := le_sup_right
      have hF'E₁ : F' ≤ E₁ := by
        have hc := Subgroup.le_comap_map q F'
        rwa [hmap_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_comm] at hc
      have hM_min_E₁ : PaperLib.Subgroup.IsMinimalNormal (M.subgroupOf E₁) :=
        ⟨Subgroup.normal_subgroupOf, fun hbot ↦ hM_min.ne_bot <| by
          have hm := congrArg (Subgroup.map E₁.subtype) hbot
          rwa [Subgroup.map_subgroupOf_eq_of_le hME₁, Subgroup.map_bot] at hm,
        fun K hK_norm hKM ↦ by
          let K_E : Subgroup E := K.map E₁.subtype
          have hKE_le_M : K_E ≤ M := (Subgroup.map_subgroupOf_eq_of_le hME₁) ▸ Subgroup.map_mono hKM
          have hKE_norm : K_E.Normal := ⟨fun x hx g ↦ by
            obtain ⟨n, hn, c, hc, rfl⟩ :=
              Subgroup.mem_sup_of_normal_left.mp (hcomp_C.sup_eq_top ▸ Subgroup.mem_top g)
            obtain ⟨⟨y, hyE₁⟩, hyK, rfl⟩ := Subgroup.mem_map.mp hx
            have hcy : ⟨c * y * c⁻¹, E₁.mul_mem (E₁.mul_mem (hCE₁ hc) hyE₁)
                (E₁.inv_mem (hCE₁ hc))⟩ ∈ K := hK_norm.conj_mem _ hyK ⟨c, hCE₁ hc⟩
            have hcomm := congrArg Subtype.val
              (hN_comm.is_comm.comm ⟨n, hn⟩ ⟨c * y * c⁻¹, hMN (hKE_le_M ⟨_, hcy, rfl⟩)⟩)
            change n * (c * y * c⁻¹) = c * y * c⁻¹ * n at hcomm; change n * c * y * (n * c)⁻¹ ∈ K_E
            rw [show n * c * y * (n * c)⁻¹ = n * (c * y * c⁻¹) * n⁻¹ by group, hcomm,
              mul_inv_cancel_right]
            exact ⟨_, hcy, rfl⟩⟩
          rcases hM_min.eq_bot_or_eq_self hKE_norm hKE_le_M with hbot | hself
          · exact Or.inl (Subgroup.map_injective E₁.subtype_injective (by simpa [K_E] using hbot))
          · exact Or.inr (Subgroup.map_injective E₁.subtype_injective
              (by rwa [Subgroup.map_subgroupOf_eq_of_le hME₁]))⟩
      have hcomp_mk_E₁ : ∀ {K : Subgroup E}, K ≤ E₁ → N.IsComplement' K → M ⊔ K = E₁ →
          (M.subgroupOf E₁).IsComplement' (K.subgroupOf E₁) := fun hKE₁ hcomp hsupK ↦
        isComplement'_subgroupOf hME₁ hKE₁ (eq_bot_iff.mpr fun _ ⟨hxM, hxK⟩ ↦
          Subgroup.mem_bot.mpr (Subgroup.disjoint_def.mp hcomp.disjoint (hMN hxM) hxK)) hsupK
      have hcomp_C₁ := hcomp_mk_E₁ hCE₁ hcomp_C rfl
      have hF'_sup : M ⊔ F' = E₁ := by
        have hcomap := congrArg (Subgroup.comap q) hmap_eq
        rw [Subgroup.comap_map_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk'] at hcomap
        simpa [E₁, sup_comm] using hcomap
      have hC₁_cov := hC.subgroupOf (isGroupClass_of hF) hCE₁
      have hnot_E₁ : ¬ ℭ E₁ := fun hE₁ ↦ hM_min_E₁.ne_bot <| by
        have hdisj := hcomp_C₁.disjoint
        rwa [hC₁_cov.eq_top_of_mem (isGroupClass_of hF) hE₁, disjoint_top] at hdisj
      obtain ⟨e₂, he₂⟩ := complement_conj_inductive hF (Nat.card E₁) E₁ rfl hM_min_E₁
        ((isGroupClass_congr_complement (isGroupClass_of hF) hcomp_C₁).mp hC₁_cov.mem_class)
        hnot_E₁ (hcomp_mk_E₁ hF'E₁ (hcomp_F.conj_smul g₁) hF'_sup) hcomp_C₁
      refine ⟨(e₂ : E) * g₁, ?_⟩; rw [map_mul, mul_smul]
      have hmap := congrArg (Subgroup.map E₁.subtype) he₂
      rwa [map_conj_smul_subgroupOf hF'E₁, Subgroup.map_subgroupOf_eq_of_le hCE₁] at hmap

private theorem projector_isFormationCovering_inductive {ℭ : GroupClass.{u}} (hF : IsFormation ℭ)
    (hSat : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ℭ (H ⧸ frattini H) → ℭ H) :
    ∀ (n : ℕ) (G : Type u) [Group G] [Finite G] [Group.IsSolvable G], Nat.card G = n →
      ∀ {F : Subgroup G}, Subgroup.IsFormationProjector ℭ F → Subgroup.IsFormationCovering ℭ F := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ _ hcard F hproj
    by_cases hnt : Nontrivial G
    · obtain ⟨M_atom, hAtom, -⟩ :=
        (eq_bot_or_exists_atom_le (⊤ : PaperLib.NormalSubgroup G)).resolve_left top_ne_bot
      let N : Subgroup G := M_atom.toSubgroup
      have hN : PaperLib.Subgroup.IsMinimalNormal N :=
        (PaperLib.NormalSubgroup.isAtom_iff M_atom).mp hAtom
      have : N.Normal := hN.normal; have hN_comm := hN.isMulCommutative_of_isSolvable
      let q := QuotientGroup.mk' N; have hq_surj := QuotientGroup.mk'_surjective N
      have hcard_lt : Nat.card (G ⧸ N) < n := hcard ▸ card_quotient_lt_of_ne_bot hN.ne_bot
      obtain ⟨C, hC⟩ := (gaschutz_inductive_step hF hSat (Nat.card G) G rfl).1
      obtain ⟨gbar, hgbar⟩ := (gaschutz_inductive_step hF hSat (Nat.card (G ⧸ N)) (G ⧸ N) rfl).2
        (ih (Nat.card (G ⧸ N)) hcard_lt (G ⧸ N) rfl (hproj.map_quotient (isGroupClass_of hF) N))
        (hC.map_quotient (isGroupClass_of hF) (isQuotientClosed_of hF) N)
      obtain ⟨g₁, rfl⟩ := hq_surj gbar; let F' : Subgroup G := MulAut.conj g₁ • F
      have hproj' : Subgroup.IsFormationProjector ℭ F' := hproj.conj_smul (isGroupClass_of hF) g₁
      have hmap_eq : F'.map q = C.map q := (map_conj_smul_quotient N F g₁).trans hgbar
      let E : Subgroup G := C ⊔ N; have hCE : C ≤ E := le_sup_left; have hNE : N ≤ E := le_sup_right
      have hF'E : F' ≤ E := by
        have hc := Subgroup.le_comap_map q F'
        rwa [hmap_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk'] at hc
      have hF'_sup_E : F'.subgroupOf E ⊔ N.subgroupOf E = ⊤ := subgroupOf_sup_eq_top hF'E hNE <| by
        have hc := congrArg (Subgroup.comap q) hmap_eq
        rwa [Subgroup.comap_map_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk'] at hc
      have hC_sup_E : C.subgroupOf E ⊔ N.subgroupOf E = ⊤ := subgroupOf_sup_eq_top hCE hNE rfl
      have hF'_max : Subgroup.IsFormationMaximal ℭ (F'.subgroupOf E) :=
        ⟨(isGroupClass_of hF).of_mulEquiv (Subgroup.subgroupOfEquivOfLe hF'E).symm
          (hproj'.mem_class (isGroupClass_of hF)), fun L hFL hL ↦ Subgroup.map_injective
          E.subtype_injective <| by rw [(hproj'.isFormationMaximal (isGroupClass_of hF)).eq_of_le
            (by rw [← Subgroup.map_subgroupOf_eq_of_le hF'E]; exact Subgroup.map_mono hFL)
            ((isGroupClass_of hF).of_mulEquiv (L.equivMapOfInjective E.subtype E.subtype_injective)
              hL), Subgroup.map_subgroupOf_eq_of_le hF'E]⟩
      have hCE_cov := hC.subgroupOf (isGroupClass_of hF) hCE
      have hC_max := hCE_cov.isFormationMaximal (isGroupClass_of hF)
      have hNE_comm : IsMulCommutative (N.subgroupOf E) := isMulCommutative_subgroupOf hN_comm
      have hN₀_eq : F'.subgroupOf E ⊓ N.subgroupOf E = C.subgroupOf E ⊓ N.subgroupOf E :=
        le_antisymm
          (inter_normal_le_of_isFormationMaximal hF hNE_comm hF'_max hC_max hF'_sup_E hC_sup_E)
          (inter_normal_le_of_isFormationMaximal hF hNE_comm hC_max hF'_max hC_sup_E hF'_sup_E)
      let N₀ : Subgroup E := C.subgroupOf E ⊓ N.subgroupOf E
      have hN₀_norm : N₀.Normal := normal_inf_of_sup_eq_top_of_isMulCommutative hNE_comm hC_sup_E
      obtain ⟨ebar, hebar⟩ := exists_conj_complement_of_isFormationCovering hF (Nat.card (E ⧸ N₀))
        (E ⧸ N₀) rfl (isMulCommutative_map_quotient hNE_comm)
        (hCE_cov.map_quotient (isGroupClass_of hF) (isQuotientClosed_of hF) N₀)
        (isComplement'_map_quotient_of_inf_le inf_le_right hC_sup_E le_rfl)
        (isComplement'_map_quotient_of_inf_le inf_le_right hF'_sup_E hN₀_eq.le)
      obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective N₀ ebar
      have he_eq := conj_smul_eq_of_map_quotient_eq
        (fun x hx ↦ (hN₀_eq ▸ hx : x ∈ F'.subgroupOf E ⊓ N.subgroupOf E).1) inf_le_left hebar
      have hconj_G : MulAut.conj ((e : G) * g₁) • F = C := by
        rw [map_mul, mul_smul]; have hmap := congrArg (Subgroup.map E.subtype) he_eq
        rwa [map_conj_smul_subgroupOf hF'E, Subgroup.map_subgroupOf_eq_of_le hCE] at hmap
      exact (Subgroup.isFormationCovering_conj_smul_iff (isGroupClass_of hF) ((e : G) * g₁)).mp
        (hconj_G ▸ hC)
    · rw [not_nontrivial_iff_subsingleton] at hnt; rw [Subsingleton.elim F ⊤]
      exact (Subgroup.isFormationCovering_top_iff (isGroupClass_of hF)).mpr
        ((isGroupClass_of hF).of_subsingleton G)

section GaschutzPublic

variable {ℭ : GroupClass.{u}} (hF : IsFormation ℭ)
  (hSat : ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H → ℭ (H ⧸ frattini H) → ℭ H)
  {G : Type u} [Group G] [Finite G] [Group.IsSolvable G]

include hF hSat

/-- **Gaschütz's Existence Theorem**: for any saturated formation $\mathfrak{C}$, every finite
solvable group admits a $\mathfrak{C}$-covering subgroup. -/
theorem Group.IsSolvable.exists_isFormationCovering :
    ∃ F : Subgroup G, Subgroup.IsFormationCovering ℭ F :=
  (gaschutz_inductive_step hF hSat (Nat.card G) G rfl).1

/-- **Gaschütz's Conjugacy Theorem**: for any saturated formation $\mathfrak{C}$, any two
$\mathfrak{C}$-covering subgroups of a finite solvable group $G$ are conjugate in $G$. -/
theorem Subgroup.IsFormationCovering.exists_conj_eq {F₁ F₂ : Subgroup G}
    (h₁ : Subgroup.IsFormationCovering ℭ F₁) (h₂ : Subgroup.IsFormationCovering ℭ F₂) :
    ∃ g : G, MulAut.conj g • F₁ = F₂ :=
  (gaschutz_inductive_step hF hSat (Nat.card G) G rfl).2 h₁ h₂

/-- Any two $\mathfrak{C}$-covering subgroups of a finite solvable group have equal cardinality
when $\mathfrak{C}$ is a saturated formation. -/
theorem Subgroup.IsFormationCovering.natCard_eq {F₁ F₂ : Subgroup G}
    (h₁ : Subgroup.IsFormationCovering ℭ F₁) (h₂ : Subgroup.IsFormationCovering ℭ F₂) :
    Nat.card F₁ = Nat.card F₂ := by
  obtain ⟨g, rfl⟩ := h₁.exists_conj_eq hF hSat h₂
  exact (Subgroup.card_map_of_injective (MulAut.conj g).injective).symm

/-- For any saturated formation $\mathfrak{C}$, every $\mathfrak{C}$-projector of a finite solvable
group is $\mathfrak{C}$-covering. -/
theorem Subgroup.IsFormationProjector.isFormationCovering {F : Subgroup G}
    (hproj : Subgroup.IsFormationProjector ℭ F) : Subgroup.IsFormationCovering ℭ F :=
  projector_isFormationCovering_inductive hF hSat (Nat.card G) G rfl hproj

/-- **Doerk–Hawkes Equivalence for Saturated Formations**: in a finite solvable group $G$, for
any saturated formation $\mathfrak{C}$, a subgroup $F \le G$ is $\mathfrak{C}$-covering if and
only if $F$ is a $\mathfrak{C}$-projector of $G$. -/
theorem Subgroup.isFormationCovering_iff_isFormationProjector {F : Subgroup G} :
    Subgroup.IsFormationCovering ℭ F ↔ Subgroup.IsFormationProjector ℭ F :=
  ⟨fun h ↦ h.isFormationProjector (isGroupClass_of hF) (isQuotientClosed_of hF),
    fun h ↦ Subgroup.IsFormationProjector.isFormationCovering hF hSat h⟩

/-- **Gaschütz's Existence Theorem (Projector form)**: for any saturated formation $\mathfrak{C}$,
every finite solvable group admits a $\mathfrak{C}$-projector. -/
theorem Group.IsSolvable.exists_isFormationProjector :
    ∃ F : Subgroup G, Subgroup.IsFormationProjector ℭ F := by
  obtain ⟨F, hF_cov⟩ := Group.IsSolvable.exists_isFormationCovering (G := G) hF hSat
  exact ⟨F, hF_cov.isFormationProjector (isGroupClass_of hF) (isQuotientClosed_of hF)⟩

/-- **Gaschütz's Conjugacy Theorem (Projector form)**: for any saturated formation $\mathfrak{C}$,
any two $\mathfrak{C}$-projectors of a finite solvable group $G$ are conjugate in $G$. -/
theorem Subgroup.IsFormationProjector.exists_conj_eq {F₁ F₂ : Subgroup G}
    (h₁ : Subgroup.IsFormationProjector ℭ F₁) (h₂ : Subgroup.IsFormationProjector ℭ F₂) :
    ∃ g : G, MulAut.conj g • F₁ = F₂ :=
  (h₁.isFormationCovering hF hSat).exists_conj_eq hF hSat (h₂.isFormationCovering hF hSat)

/-- Subgroup persistence of $\mathfrak{C}$-projectors for saturated formations in finite solvable
groups. -/
theorem Subgroup.IsFormationProjector.subgroupOf {F M : Subgroup G}
    (hproj : Subgroup.IsFormationProjector ℭ F) (hFM : F ≤ M) :
    Subgroup.IsFormationProjector ℭ (F.subgroupOf M) :=
  ((hproj.isFormationCovering hF hSat).subgroupOf (isGroupClass_of hF) hFM).isFormationProjector
    (isGroupClass_of hF) (isQuotientClosed_of hF)

end GaschutzPublic

end GaschutzTheorem

/-! ### 3. Specializations to Carter subgroups and Hall $\pi$-subgroups -/

section Specializations

private lemma isSubdirectClosed_of_prod_subgroup {P : ∀ (G : Type u) [Group G], Prop}
    (hiso : ∀ {G H : Type u} [Group G] [Group H], (G ≃* H) → P G → P H)
    (hsub : ∀ {G : Type u} [Group G] (K : Subgroup G), P G → P K)
    (hprod : ∀ {G H : Type u} [Group G] [Group H], P G → P H → P (G × H)) :
    IsSubdirectClosed (fun (G : Type u) (_ : Group G) ↦ P G) := by
  rw [isSubdirectClosed_iff]; intro G _ N₁ N₂ _ _ h₁ h₂
  let φ : G ⧸ (N₁ ⊓ N₂) →* (G ⧸ N₁) × (G ⧸ N₂) := QuotientGroup.lift (N₁ ⊓ N₂)
    (MonoidHom.prod (QuotientGroup.mk' N₁) (QuotientGroup.mk' N₂)) fun x hx ↦ by
    simp [MonoidHom.mem_ker, (QuotientGroup.eq_one_iff x).mpr hx.1,
      (QuotientGroup.eq_one_iff x).mpr hx.2]
  exact hiso (MonoidHom.ofInjective <| (MonoidHom.ker_eq_bot_iff _).mp <| eq_bot_iff.mpr fun y hy ↦
    by obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (N₁ ⊓ N₂) y
       have hxy := Prod.ext_iff.mp (hy : (QuotientGroup.mk' N₁ x, QuotientGroup.mk' N₂ x) = (1, 1))
       exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr
         ⟨(QuotientGroup.eq_one_iff x).mp hxy.1, (QuotientGroup.eq_one_iff x).mp hxy.2⟩)).symm
    (hsub φ.range (hprod h₁ h₂))

/-- The class of nilpotent groups is a formation in universe `u`. -/
theorem Group.isFormation_nilpotentClass :
    IsFormation (fun (H : Type u) (_ : Group H) ↦ Group.IsNilpotent H) := by
  rw [isFormation_iff, isGroupClass_iff, isQuotientClosed_iff]
  exact ⟨⟨fun _ _ _ ↦ CommGroup.isNilpotent,
      fun e _ ↦ (Group.isNilpotent_congr e).mp inferInstance⟩,
    fun _ _ _ _ _ ↦ inferInstance,
    isSubdirectClosed_of_prod_subgroup (fun e _ ↦ (Group.isNilpotent_congr e).mp inferInstance)
      (fun K _ ↦ Subgroup.isNilpotent K) (fun _ _ ↦ inferInstance)⟩

/-- Every covering subgroup for the nilpotent group class is a Carter subgroup (in any group). -/
theorem Subgroup.IsFormationCovering.isCarterSubgroup_of_nilpotentClass {G : Type u} [Group G]
    {C : Subgroup G}
    (hC : Subgroup.IsFormationCovering (fun (H : Type u) (_ : Group H) ↦ Group.IsNilpotent H) C) :
    C.IsCarterSubgroup := by
  refine ⟨hC.mem_class, le_antisymm (fun g hg ↦ ?_) Subgroup.le_normalizer⟩
  let M : Subgroup G := C ⊔ Subgroup.zpowers g; have hCM : C ≤ M := le_sup_left
  have : (C.subgroupOf M).Normal := (Subgroup.normal_subgroupOf_iff hCM).mpr fun c k hc hk ↦
    (Subgroup.mem_normalizer_iff.mp
      ((sup_le Subgroup.le_normalizer (Subgroup.zpowers_le.mpr hg)) hk) c).mp hc
  have : IsMulCommutative (M ⧸ C.subgroupOf M) := ⟨⟨fun a b ↦ by
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk'_surjective (C.subgroupOf M) a
    obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientGroup.mk'_surjective (C.subgroupOf M) b
    let gM : M := ⟨g, Subgroup.mem_sup_right (Subgroup.mem_zpowers g)⟩
    have hmk : ∀ (z : G) (hz : z ∈ M), ∃ k : ℤ, (QuotientGroup.mk ⟨z, hz⟩ : M ⧸ C.subgroupOf M) =
        (QuotientGroup.mk gM : M ⧸ C.subgroupOf M) ^ k := fun z hz ↦ by
      obtain ⟨c, hc, z₀, hz₀, hcz⟩ := Subgroup.mem_sup_of_normal_left.mp
        ((subgroupOf_sup_eq_top hCM le_sup_right rfl) ▸ Subgroup.mem_top (⟨z, hz⟩ : M))
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hz₀
      have heq : (⟨z, hz⟩ : M) = c * gM ^ k := Subtype.ext <| by
        rw [Subgroup.coe_mul, Subgroup.coe_zpow]; dsimp [gM]; rw [hk]
        exact (congrArg Subtype.val hcz).symm
      exact ⟨k, by rw [heq, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff c).mpr hc,
        one_mul, QuotientGroup.mk_zpow]⟩
    obtain ⟨k₁, hk₁⟩ := hmk x hx; obtain ⟨k₂, hk₂⟩ := hmk y hy
    change (QuotientGroup.mk ⟨x, hx⟩ : M ⧸ C.subgroupOf M) * QuotientGroup.mk ⟨y, hy⟩ =
      QuotientGroup.mk ⟨y, hy⟩ * QuotientGroup.mk ⟨x, hx⟩
    rw [hk₁, hk₂, ← zpow_add, ← zpow_add, add_comm]⟩⟩
  have hsup := hC.sup_eq_of_normal (C.subgroupOf M) hCM CommGroup.isNilpotent
  rw [Subgroup.map_subgroupOf_eq_of_le hCM, sup_idem] at hsup
  exact hsup ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers g)

/-- In a finite solvable group, every Carter subgroup is covering for the nilpotent group class. -/
theorem Subgroup.IsCarterSubgroup.isFormationCovering_nilpotentClass {G : Type u} [Group G]
    [Finite G] [Group.IsSolvable G] {C : Subgroup G} (hC : C.IsCarterSubgroup) :
    Subgroup.IsFormationCovering (fun (H : Type u) (_ : Group H) ↦ Group.IsNilpotent H) C :=
  ⟨hC.isNilpotent, fun _ K _ hCH _ ↦ sup_map_eq_of_map_quotient_eq_top hCH
    (Subgroup.isCarterSubgroup_iff_eq_top_of_isNilpotent.mp ((hC.subgroupOf hCH).map_quotient K))⟩

/-- **Carter–Covering Equivalence**: in a finite solvable group $G$, a subgroup $C \le G$ is
covering for the nilpotent group class if and only if $C$ is a Carter subgroup of $G$. -/
theorem Subgroup.isFormationCovering_nilpotentClass_iff_isCarterSubgroup {G : Type u} [Group G]
    [Finite G] [Group.IsSolvable G] {C : Subgroup G} :
    Subgroup.IsFormationCovering (fun (H : Type u) (_ : Group H) ↦ Group.IsNilpotent H) C ↔
      C.IsCarterSubgroup :=
  ⟨fun h ↦ h.isCarterSubgroup_of_nilpotentClass,
    fun h ↦ Subgroup.IsCarterSubgroup.isFormationCovering_nilpotentClass h⟩

/-- In a finite solvable group $G$, a subgroup $C \le G$ is a projector for the nilpotent group
class if and only if $C$ is a Carter subgroup of $G$. -/
theorem Subgroup.isFormationProjector_nilpotentClass_iff_isCarterSubgroup {G : Type u} [Group G]
    [Finite G] [Group.IsSolvable G] {C : Subgroup G} :
    Subgroup.IsFormationProjector (fun (H : Type u) (_ : Group H) ↦ Group.IsNilpotent H) C ↔
      C.IsCarterSubgroup :=
  (Subgroup.isFormationCovering_iff_isFormationProjector Group.isFormation_nilpotentClass
    (fun _ _ _ _ h ↦ Group.isNilpotent_quotient_frattini_iff.mp h)).symm.trans
    Subgroup.isFormationCovering_nilpotentClass_iff_isCarterSubgroup

/-- For any set of primes/naturals $\pi$, the class of torsion $\pi$-groups is a formation in
universe `u`. -/
theorem Group.isFormation_piGroupClass (π : Set ℕ) :
    IsFormation (fun (K : Type u) (_ : Group K) ↦ IsPiGroup π K) := by
  rw [isFormation_iff, isGroupClass_iff, isQuotientClosed_iff]
  exact ⟨⟨fun G _ _ ↦ IsPiGroup.of_subsingleton π G, fun e hG ↦ hG.of_equiv e⟩,
    fun _ _ N _ hG ↦ hG.to_quotient N,
    isSubdirectClosed_of_prod_subgroup (fun e hG ↦ hG.of_equiv e) (fun K hG ↦ hG.to_subgroup K)
      (fun h₁ h₂ ↦ h₁.prod h₂)⟩

/-- **Saturation of $\pi$-groups**: if $G$ is finite and $G / \Phi(G)$ is a $\pi$-group, then
$G$ is a $\pi$-group. -/
theorem Group.isPiGroup_of_quotient_frattini {π : Set ℕ} {G : Type*} [Group G] [Finite G]
    (h : IsPiGroup π (G ⧸ frattini G)) : IsPiGroup π G := by
  rw [isPiGroup_iff_prime_dvd_card]; intro p hp hdvd; by_contra hpπ
  have : Fact p.Prime := ⟨hp⟩; obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hP_ne_bot : (P : Subgroup G) ≠ ⊥ := fun hbot ↦ by
    have hc : Nat.card (P : Subgroup G) = 1 := hbot ▸ Subgroup.card_bot
    rw [P.card_eq_multiplicity] at hc
    have hge := Nat.pow_le_pow_right hp.pos (hp.factorization_pos_of_dvd Nat.card_pos.ne' hdvd)
    rw [hc, pow_one] at hge; exact absurd hge (not_le_of_gt hp.one_lt)
  let Pbar := (P : Subgroup G).map (QuotientGroup.mk' (frattini G))
  have hP_le_frat : (P : Subgroup G) ≤ frattini G := by
    rw [← QuotientGroup.ker_mk' (frattini G), ← Subgroup.map_eq_bot_iff]
    exact eq_bot_iff.mpr fun x hx ↦ by
      have := IsPiGroup.subsingleton_of_disjoint (Set.disjoint_singleton_left.mpr hpπ)
        ((isPiGroup_singleton_iff_isPGroup.mpr P.isPGroup).map (QuotientGroup.mk' (frattini G)))
        (h.to_subgroup Pbar)
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : Pbar) 1))
  have : (P : Subgroup G).Normal := Subgroup.normalizer_eq_top_iff.mp <| frattini_nongenerating <|
    top_unique <| (Sylow.normalizer_sup_eq_top' P hP_le_frat).symm.trans_le
      (sup_le le_sup_left le_sup_right)
  obtain ⟨M, hM⟩ := Subgroup.exists_right_complement'_of_coprime
    (P.card_eq_multiplicity ▸ Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.mpr P.not_dvd_index))
  have hM_top : M = ⊤ := frattini_nongenerating
    (top_unique <| hM.sup_eq_top.symm.trans_le (sup_le (hP_le_frat.trans le_sup_right) le_sup_left))
  exact hP_ne_bot (disjoint_top.mp (hM_top ▸ hM.disjoint))

/-- In any finite group $G$, every Hall $\pi$-subgroup is covering for the $\pi$-group class. -/
theorem Subgroup.IsHallPiSubgroup.isFormationCovering_piGroupClass {π : Set ℕ} {G : Type u}
    [Group G] [Finite G] {H : Subgroup G} (hH : H.IsHallPiSubgroup π) :
    Subgroup.IsFormationCovering (fun (K : Type u) (_ : Group K) ↦ IsPiGroup π K) H := by
  refine ⟨hH.isPiGroup, fun M K _ hHM hQ ↦ sup_map_eq_of_map_quotient_eq_top hHM
    (Subgroup.index_eq_one.mp <| by
      by_contra hne1
      let p := ((H.subgroupOf M).map (QuotientGroup.mk' K)).index.minFac
      have hp : p.Prime := Nat.minFac_prime hne1
      exact ((hH.subgroupOf hHM).map_quotient K).not_dvd_index hp (isPiGroup_iff_prime_dvd_card.mp
        hQ p hp ((Nat.minFac_dvd _).trans (Subgroup.index_dvd_card _))) (Nat.minFac_dvd _))⟩

/-- **Hall–Covering Equivalence**: in a finite solvable group $G$, a subgroup $H \le G$ is covering
for the $\pi$-group class if and only if $H$ is a Hall $\pi$-subgroup of $G$. -/
theorem Subgroup.isFormationCovering_piGroupClass_iff_isHallPiSubgroup {π : Set ℕ} {G : Type u}
    [Group G] [Finite G] [Group.IsSolvable G] {H : Subgroup G} :
    Subgroup.IsFormationCovering (fun (K : Type u) (_ : Group K) ↦ IsPiGroup π K) H ↔
      H.IsHallPiSubgroup π := by
  refine ⟨fun hH ↦ ?_, fun hH ↦ Subgroup.IsHallPiSubgroup.isFormationCovering_piGroupClass hH⟩
  obtain ⟨H₀, hH₀⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := G) π
  obtain ⟨g, rfl⟩ := Subgroup.IsFormationCovering.exists_conj_eq (Group.isFormation_piGroupClass π)
    (fun _ _ _ _ h ↦ Group.isPiGroup_of_quotient_frattini h)
    (Subgroup.IsHallPiSubgroup.isFormationCovering_piGroupClass hH₀) hH
  exact hH₀.conj_smul g

/-- In a finite solvable group $G$, a subgroup $H \le G$ is a projector for the $\pi$-group class
if and only if $H$ is a Hall $\pi$-subgroup of $G$. -/
theorem Subgroup.isFormationProjector_piGroupClass_iff_isHallPiSubgroup {π : Set ℕ} {G : Type u}
    [Group G] [Finite G] [Group.IsSolvable G] {H : Subgroup G} :
    Subgroup.IsFormationProjector (fun (K : Type u) (_ : Group K) ↦ IsPiGroup π K) H ↔
      H.IsHallPiSubgroup π :=
  (Subgroup.isFormationCovering_iff_isFormationProjector (Group.isFormation_piGroupClass π)
    (fun _ _ _ _ h ↦ Group.isPiGroup_of_quotient_frattini h)).symm.trans
    Subgroup.isFormationCovering_piGroupClass_iff_isHallPiSubgroup

end Specializations

/-! ### 4. Concrete examples on $\mathrm{Sym}(3)$, $A_3$, and $A_5$ -/

section ConcreteExamples

/-- **Nilpotent and $\pi$-covering subgroup and projector on $\mathrm{Sym}(3)$**:
$\langle (0\ 1) \rangle$ is both a covering subgroup and a projector for the nilpotent class and
a covering subgroup for the $\{2\}$-group class, while $\top$ is covering for the
$\{2, 3\}$-group class. -/
theorem Subgroup.isFormationCovering_zpowers_swap_perm_fin_three :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      Subgroup.IsFormationCovering (fun (H : Type) (_ : Group H) ↦ Group.IsNilpotent H)
        (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) ∧
      Subgroup.IsFormationProjector (fun (H : Type) (_ : Group H) ↦ Group.IsNilpotent H)
        (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) ∧
      Subgroup.IsFormationCovering (fun (K : Type) (_ : Group K) ↦ IsPiGroup ({2} : Set ℕ) K)
        (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) ∧
      Subgroup.IsFormationCovering (fun (K : Type) (_ : Group K) ↦ IsPiGroup ({2, 3} : Set ℕ) K)
        (⊤ : Subgroup (Equiv.Perm (Fin 3))) := by
  have : Group.IsSolvable (Equiv.Perm (Fin 3)) := Equiv.Perm.isSolvable (by simp)
  have hcov_nil := Subgroup.IsCarterSubgroup.isFormationCovering_nilpotentClass
    Subgroup.isCarterSubgroup_zpowers_swap_zero_one_fin_three
  have htop_pi : IsPiGroup ({2, 3} : Set ℕ) (Equiv.Perm (Fin 3)) := by
    rw [isPiGroup_iff_prime_dvd_card]; intro p hp hdvd
    rw [Nat.card_perm, Nat.card_fin] at hdvd; have hle6 : p ≤ 6 := Nat.le_of_dvd (by decide) hdvd
    interval_cases p <;> first | exact absurd hp (by decide) | exact absurd hdvd (by decide) | simp
  exact ⟨⟨1, Equiv.swap 0 1, by decide⟩, hcov_nil,
    hcov_nil.isFormationProjector (isGroupClass_of Group.isFormation_nilpotentClass)
      (isQuotientClosed_of Group.isFormation_nilpotentClass),
    Subgroup.IsHallPiSubgroup.isFormationCovering_piGroupClass
      Subgroup.isHallPiSubgroup_two_zpowers_swap_zero_one_fin_three,
    (Subgroup.isFormationCovering_top_iff
      (isGroupClass_of (Group.isFormation_piGroupClass ({2, 3} : Set ℕ)))).mpr htop_pi⟩

/-- **Separation of $\mathfrak{N}$-maximality from $\mathfrak{N}$-covering on $\mathrm{Sym}(3)$**:
$A_3$ is nilpotent and nilpotent-maximal in $\mathrm{Sym}(3)$, yet is not nilpotent-covering in
$\mathrm{Sym}(3)$, and $\top$ is not nilpotent-covering in $\mathrm{Sym}(3)$. -/
theorem Subgroup.not_isFormationCovering_alternatingGroup_fin_three :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      Group.IsNilpotent (alternatingGroup (Fin 3)) ∧
      Subgroup.IsFormationMaximal (fun (H : Type) (_ : Group H) ↦ Group.IsNilpotent H)
        (alternatingGroup (Fin 3) : Subgroup (Equiv.Perm (Fin 3))) ∧
      ¬ Subgroup.IsFormationCovering (fun (H : Type) (_ : Group H) ↦ Group.IsNilpotent H)
        (alternatingGroup (Fin 3) : Subgroup (Equiv.Perm (Fin 3))) ∧
      ¬ Subgroup.IsFormationCovering (fun (H : Type) (_ : Group H) ↦ Group.IsNilpotent H)
        (⊤ : Subgroup (Equiv.Perm (Fin 3))) := by
  have hnot_nil_S3 : ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) := fun hnil ↦
    Subgroup.not_isCarterSubgroup_top_perm_fin_three.2 (Subgroup.isCarterSubgroup_top_iff.mpr hnil)
  have hA3_nil := Subgroup.not_isCarterSubgroup_alternatingGroup_fin_three.1
  have hA3_max : Subgroup.IsFormationMaximal (fun (H : Type) (_ : Group H) ↦ Group.IsNilpotent H)
      (alternatingGroup (Fin 3) : Subgroup (Equiv.Perm (Fin 3))) := ⟨hA3_nil, fun L hAL hL_nil ↦ by
    have hdvd : L.index ∣ (alternatingGroup (Fin 3)).index := Subgroup.index_dvd_of_le hAL
    rw [alternatingGroup.index_eq_two] at hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact absurd ((Group.isNilpotent_congr Subgroup.topEquiv).mp
        ((Subgroup.index_eq_one.mp h1) ▸ hL_nil)) hnot_nil_S3
    · refine (Subgroup.eq_of_le_of_card_ge hAL ?_).symm
      have hm := L.card_mul_index; have ha := (alternatingGroup (Fin 3)).card_mul_index
      rw [h2] at hm; rw [alternatingGroup.index_eq_two] at ha; omega⟩
  exact ⟨⟨1, Equiv.swap 0 1, by decide⟩, hA3_nil, hA3_max,
    fun hcov ↦ Subgroup.not_isCarterSubgroup_alternatingGroup_fin_three.2
      (Subgroup.IsFormationCovering.isCarterSubgroup_of_nilpotentClass hcov),
    fun hcov ↦ hnot_nil_S3 ((Subgroup.isFormationCovering_top_iff
      (isGroupClass_of Group.isFormation_nilpotentClass)).mp hcov)⟩

/-- **Non-existence of nilpotent-covering subgroups in $A_5$**: $A_5$ is nontrivial, non-solvable,
and admits no nilpotent-covering subgroup. -/
theorem Group.not_exists_isFormationCovering_alternatingGroup_fin_five :
    Nontrivial (alternatingGroup (Fin 5)) ∧
      ¬ Group.IsSolvable (alternatingGroup (Fin 5)) ∧
      ¬ ∃ C : Subgroup (alternatingGroup (Fin 5)),
        Subgroup.IsFormationCovering (fun (H : Type) (_ : Group H) ↦ Group.IsNilpotent H) C := by
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  exact ⟨inferInstance, alternatingGroup.not_isSolvable_fin_five, fun ⟨C, hC⟩ ↦
    not_exists_isCarterSubgroup_alternatingGroup_fin_five
      ⟨C, Subgroup.IsFormationCovering.isCarterSubgroup_of_nilpotentClass hC⟩⟩

end ConcreteExamples

end PaperLib
