module

public import PaperLib.GroupTheory.Finite.Carter
public import PaperLib.GroupTheory.Finite.FittingClass.PiConstraint

import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
import PaperLib.GroupTheory.Nilpotent.CentralSeries
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Hartley's Carter Lemma and the Shemetkov–Guo and Fischer–Gaschütz–Hartley Injector Theorems

Existence, conjugacy, and overgroup heredity of $\mathfrak{F}$-injectors for nonempty Fitting
classes $\mathfrak{F}$: Hartley's Carter-subgroup lemma, the Shemetkov–Guo theorem for finite
groups $G$ with $\pi$-soluble quotient $G / G_{\mathfrak{F}}$ ($\pi(\mathfrak{F}) \subseteq \pi$),
the Fischer–Gaschütz–Hartley theorem for finite soluble groups, and a private non-soluble witness
on $A_5 \times C_7$ at $\mathfrak{F} = \mathfrak{N}_7$. Proofs use standard Lean axioms.

## Main results

- **Hartley's Carter lemma (`\label{lem:fitting-class-injector-hartley-carter}`)**:
  `PaperLib.Subgroup.isSubnormal_of_le_of_isNilpotent_quotient`,
  `PaperLib.GroupClass.IsNonemptyFittingClass.le_fittingRadical_of_le_of_isNilpotent_quotient`,
  `PaperLib.GroupClass.IsNonemptyFittingClass.hartley_carter_isFMaximal`,
  `PaperLib.GroupClass.IsNonemptyFittingClass.hartley_carter_exists_conj_eq`.
- **Shemetkov–Guo theorem (`\label{thm:fitting-class-injector-shemetkov-guo}`)**:
  `PaperLib.GroupClass.IsNonemptyFittingClass.exists_isFInjector_and_conj_of_isPiSolvable_quotient`,
  `PaperLib.GroupClass.IsNonemptyFittingClass.exists_isFInjector_of_isPiSolvable_quotient`,
  `PaperLib.GroupClass.IsNonemptyFittingClass.isFInjector_exists_conj_eq_of_isPiSolvable_quotient`,
  `PaperLib.GroupClass.IsNonemptyFittingClass.exists_isFInjector_of_isPiSolvable_primeSupport`
  (with combined and conjugacy specializations at $\pi = \pi(\mathfrak{F})$),
  `PaperLib.GroupClass.IsNonemptyFittingClass.isFInjector_subgroupOf_of_le_of_isPiSolvable`.
- **Fischer–Gaschütz–Hartley theorem (`\label{thm:fitting-class-injector-fgh}`)**:
  `PaperLib.Group.IsSolvable.exists_isFInjector`,
  `PaperLib.Subgroup.IsFInjector.exists_conj_eq_of_isSolvable`,
  `PaperLib.Subgroup.IsFInjector.subgroupOf_of_le_of_isSolvable`.

## References

- K. Doerk and T. Hawkes, *Finite Soluble Groups*, De Gruyter, 1992, doi:10.1515/9783110870138.
- B. Fischer, W. Gaschütz, and B. Hartley, *Injektoren endlicher auflösbarer Gruppen*,
  Math. Z. 102 (1967), 337–339, doi:10.1007/bf01111070.
- W. Guo, *The Theory of Classes of Groups*, Kluwer, 2000, doi:10.1007/978-94-011-4054-6.
- B. Hartley, *On Fischer's Dualization of Formation Theory*, Proc. London Math. Soc. (3) 19
  (1969), 193–207, doi:10.1112/plms/s3-19.2.193.
-/

public section

open scoped IsMulCommutative Pointwise commutatorElement

universe u

namespace PaperLib

open _root_.Group

/-! ### 1. Subnormality under nilpotent quotients and Hartley's Carter lemma -/

/-- If $W \trianglelefteq G$ has nilpotent quotient $G / W$, then every subgroup $U \le G$
containing $W$ is subnormal in $G$. -/
theorem Subgroup.isSubnormal_of_le_of_isNilpotent_quotient {G : Type u} [Group G]
    {W U : Subgroup G} [W.Normal] [Group.IsNilpotent (G ⧸ W)] (hWU : W ≤ U) :
    U.IsSubnormal := by
  let q := QuotientGroup.mk' W
  have hbar : (U.map q).IsSubnormal := Subgroup.isSubnormal_of_isNilpotent (U.map q)
  have hcomap : (U.map q).comap q = U := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hWU]
  exact hcomap ▸ hbar.comap q

/-- In a finite group $G$ with $W \trianglelefteq G$ and $G / W$ nilpotent, every
$\mathfrak{F}$-subgroup $U \le G$ containing $W$ lies in the $\mathfrak{F}$-radical
$G_{\mathfrak{F}}$. -/
theorem GroupClass.IsNonemptyFittingClass.le_fittingRadical_of_le_of_isNilpotent_quotient
    {ℭ : GroupClass.{u}} (hℭ : IsNonemptyFittingClass ℭ) {G : Type u} [Group G] [Finite G]
    {W U : Subgroup G} [W.Normal] [Group.IsNilpotent (G ⧸ W)] (hWU : W ≤ U) (hU : ℭ U) :
    U ≤ fittingRadical ℭ G := by
  have hsub : U.IsSubnormal := Subgroup.isSubnormal_of_le_of_isNilpotent_quotient hWU
  have hmap := hℭ.map_subtype_fittingRadical_of_isSubnormal hsub
  rw [hℭ.fittingRadical_eq_top_iff.mpr hU] at hmap
  have htop : (⊤ : Subgroup U).map U.subtype = U := by ext x; simp
  rw [htop] at hmap
  exact hmap ▸ inf_le_right

section InjectorHelpers

open GroupClass

private lemma card_le_card_of_le {G : Type u} [Group G] [Finite G] {A B : Subgroup G}
    (hle : A ≤ B) : Nat.card A ≤ Nat.card B :=
  Nat.card_mono (B : Set G).toFinite (SetLike.coe_subset_coe.mpr hle)

private lemma card_lt_card_of_lt {G : Type u} [Group G] [Finite G] {A B : Subgroup G}
    (hlt : A < B) : Nat.card A < Nat.card B :=
  (B : Set G).toFinite.card_lt_card (SetLike.coe_ssubset_coe.mpr hlt)

private lemma card_lt_card_of_lt_top {G : Type u} [Group G] [Finite G] {K : Subgroup G}
    (hlt : K < ⊤) : Nat.card K < Nat.card G := by
  simpa [Subgroup.card_top] using card_lt_card_of_lt hlt

private lemma card_conj_smul {G : Type u} [Group G] (g : G) (X : Subgroup G) :
    Nat.card ↥(MulAut.conj g • X) = Nat.card X :=
  (Nat.card_congr ((MulAut.conj g).subgroupMap X).toEquiv).symm

private noncomputable def mapSubtypeMulEquiv {G : Type u} [Group G] {H : Subgroup G}
    (K : Subgroup H) : K ≃* ↥(K.map H.subtype) :=
  Subgroup.equivMapOfInjective K H.subtype H.subtype_injective

private def infSubgroupOfEquiv {G : Type u} [Group G] (X N : Subgroup G) :
    ↥((X ⊓ N).subgroupOf N) ≃* ↥(N.subgroupOf X) :=
  { toFun := fun x ↦ ⟨⟨x.1.1, x.2.1⟩, x.2.2⟩
    invFun := fun y ↦ ⟨⟨y.1.1, y.2⟩, ⟨y.1.2, y.2⟩⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }

private lemma subgroupOf_map_subtype_eq {G : Type u} [Group G] {H : Subgroup G} (K : Subgroup H) :
    (K.map H.subtype).subgroupOf H = K :=
  Subgroup.comap_map_eq_self_of_injective H.subtype_injective K

private lemma map_subtype_map_fittingRadical {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G : Type u} [Group G] {K : Subgroup G} (C_sub : Subgroup K) :
    ((fittingRadical ℭ C_sub).map C_sub.subtype).map K.subtype =
      (fittingRadical ℭ (C_sub.map K.subtype)).map (C_sub.map K.subtype).subtype := by
  let eC : C_sub ≃* ↥(C_sub.map K.subtype) := mapSubtypeMulEquiv C_sub
  have hrad := fittingRadical_map_equiv hℭ eC
  ext x; simp only [Subgroup.mem_map]; rw [← hrad]; simp only [Subgroup.mem_map]; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨eC a, ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, hax⟩; exact ⟨a.1, ⟨a, ha, rfl⟩, hax⟩

private lemma map_fittingRadical_eq_subgroupOf {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G : Type u} [Group G] {K : Subgroup G} (C_sub : Subgroup K) :
    (fittingRadical ℭ C_sub).map C_sub.subtype =
      ((fittingRadical ℭ (C_sub.map K.subtype)).map
        (C_sub.map K.subtype).subtype).subgroupOf K := by
  rw [← map_subtype_map_fittingRadical hℭ C_sub]; exact (subgroupOf_map_subtype_eq _).symm

private lemma isFMaximal_of_forall_isFMaximal_conj {ℭ : GroupClass.{u}}
    {G : Type u} [Group G] [Finite G] {L V : Subgroup G} (hLV : L ≤ V) (hV : ℭ V)
    (hconj : ∀ U : Subgroup G, L ≤ U → Subgroup.IsFMaximal ℭ U → ∃ g : G, MulAut.conj g • U = V) :
    Subgroup.IsFMaximal ℭ V := by
  refine Subgroup.isFMaximal_iff.mpr ⟨hV, fun X hVX hX ↦ ?_⟩
  obtain ⟨U, hXU, hU⟩ := Subgroup.exists_le_isFMaximal hX
  obtain ⟨g, hg⟩ := hconj U (hLV.trans (hVX.trans hXU)) hU
  have hcard_le : Nat.card X ≤ Nat.card V :=
    (card_le_card_of_le hXU).trans_eq
      ((card_conj_smul g U).symm.trans (congrArg (fun S : Subgroup G ↦ Nat.card S) hg))
  exact SetLike.coe_injective
    (Set.Finite.eq_of_subset_of_card_le (X : Set G).toFinite
      (SetLike.coe_subset_coe.mpr hVX) hcard_le).symm

private noncomputable def quotientSubgroupOfEquivMapQuotient {G : Type u} [Group G]
    (K W : Subgroup G) [W.Normal] :
    (K ⧸ W.subgroupOf K) ≃* ↥(K.map (QuotientGroup.mk' W)) := by
  let φ : K →* G ⧸ W := (QuotientGroup.mk' W).comp K.subtype
  have hker : φ.ker = W.subgroupOf K := by
    ext x; simp [φ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]; rfl
  have hrange : φ.range = K.map (QuotientGroup.mk' W) := by ext y; simp [φ]
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    ((QuotientGroup.quotientKerEquivRange φ).trans (MulEquiv.subgroupCongr hrange))

private noncomputable def quotientMapQuotientEquiv {G : Type u} [Group G] {W V : Subgroup G}
    [W.Normal] [V.Normal] (hWV : W ≤ V) :
    ((G ⧸ W) ⧸ V.map (QuotientGroup.mk' W)) ≃* (G ⧸ V) := by
  let ψ : G ⧸ W →* G ⧸ V := QuotientGroup.map W V (MonoidHom.id G) hWV
  have hsurj : Function.Surjective ψ := fun y ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective V y
    exact ⟨QuotientGroup.mk' W g, rfl⟩
  have hker : ψ.ker = V.map (QuotientGroup.mk' W) := by
    ext x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective W x
    rw [MonoidHom.mem_ker]
    change (g : G ⧸ V) = 1 ↔ QuotientGroup.mk' W g ∈ V.map (QuotientGroup.mk' W)
    rw [QuotientGroup.eq_one_iff]
    exact ⟨fun hg ↦ ⟨g, hg, rfl⟩, fun ⟨v, hv, hvg⟩ ↦ by
      simpa using V.mul_mem hv (hWV (QuotientGroup.eq.mp hvg))⟩
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hsurj)

private lemma isMulCommutative_of_injective {G H : Type*} [Group G] [Group H]
    (hH : IsMulCommutative H) (f : G →* H) (hf : Function.Injective f) :
    IsMulCommutative G :=
  ⟨⟨fun a b ↦ hf (by rw [map_mul, map_mul, mul_comm])⟩⟩

private lemma isMulCommutative_of_surjective {G H : Type*} [Group G] [Group H]
    (hG : IsMulCommutative G) (f : G →* H) (hf : Function.Surjective f) :
    IsMulCommutative H :=
  ⟨⟨fun x y ↦ by
    obtain ⟨a, rfl⟩ := hf x; obtain ⟨b, rfl⟩ := hf y
    rw [← map_mul, ← map_mul, mul_comm]⟩⟩

private lemma isMulCommutative_quotient_subgroupOf {G : Type u} [Group G]
    (K N : Subgroup G) [N.Normal] (hab : IsMulCommutative (G ⧸ N)) :
    IsMulCommutative (K ⧸ N.subgroupOf K) := by
  have : (N.subgroupOf K).Normal := Subgroup.normal_subgroupOf
  exact isMulCommutative_of_injective
    (isMulCommutative_of_injective hab (K.map (QuotientGroup.mk' N)).subtype
      (K.map (QuotientGroup.mk' N)).subtype_injective)
    (quotientSubgroupOfEquivMapQuotient K N).toMonoidHom
    (quotientSubgroupOfEquivMapQuotient K N).injective

private lemma isMulCommutative_quotient_of_le {G : Type u} [Group G]
    {N M : Subgroup G} [N.Normal] [M.Normal] (hNM : N ≤ M) (hab : IsMulCommutative (G ⧸ N)) :
    IsMulCommutative (G ⧸ M) :=
  isMulCommutative_of_surjective hab (QuotientGroup.map N M (MonoidHom.id G) hNM) fun y ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M y
    exact ⟨QuotientGroup.mk' N g, rfl⟩

private lemma isSolvable_quotient_subgroupOf {G : Type u} [Group G]
    (K W : Subgroup G) [W.Normal] (hsolv : Group.IsSolvable (G ⧸ W)) :
    Group.IsSolvable (K ⧸ W.subgroupOf K) := by
  have : Group.IsSolvable (G ⧸ W) := hsolv
  have : Group.IsSolvable ↥(K.map (QuotientGroup.mk' W)) := inferInstance
  exact Group.isSolvable_of_surjective
    (f := (quotientSubgroupOfEquivMapQuotient K W).symm.toMonoidHom)
    (quotientSubgroupOfEquivMapQuotient K W).symm.surjective

private lemma isSolvable_quotient_of_le {G : Type u} [Group G]
    {W V : Subgroup G} [W.Normal] [V.Normal] (hWV : W ≤ V) (hsolv : Group.IsSolvable (G ⧸ W)) :
    Group.IsSolvable (G ⧸ V) := by
  have : Group.IsSolvable (G ⧸ W) := hsolv
  exact Group.isSolvable_of_surjective (f := QuotientGroup.map W V (MonoidHom.id G) hWV) fun y ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective V y
    exact ⟨QuotientGroup.mk' W g, rfl⟩

private lemma normal_of_le_of_isMulCommutative_quotient {G : Type u} [Group G]
    {N H : Subgroup G} [N.Normal] (hab : IsMulCommutative (G ⧸ N)) (hNH : N ≤ H) :
    H.Normal := by
  refine ⟨fun h hh g ↦ ?_⟩
  have hcomm : g * h * g⁻¹ * h⁻¹ ∈ N := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' N (g * h * g⁻¹ * h⁻¹) = 1
    simp [mul_comm]
  simpa [mul_assoc] using H.mul_mem (hNH hcomm) hh

private lemma isFMaximal_subgroupOf_of_le {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G : Type u} [Group G] {U M : Subgroup G} (hU : Subgroup.IsFMaximal ℭ U) (hUM : U ≤ M) :
    Subgroup.IsFMaximal ℭ (U.subgroupOf M) := by
  rw [Subgroup.isFMaximal_iff]
  refine ⟨hℭ.of_mulEquiv (Subgroup.subgroupOfEquivOfLe hUM).symm hU.mem, fun X hUX hX ↦ ?_⟩
  have hmap_eq : X.map M.subtype = U :=
    hU.eq_of_le (fun u hu ↦ ⟨⟨u, hUM hu⟩, hUX hu, rfl⟩)
      (hℭ.of_mulEquiv (mapSubtypeMulEquiv X) hX)
  simpa [subgroupOf_map_subtype_eq] using congrArg (fun S : Subgroup G ↦ S.subgroupOf M) hmap_eq

private lemma isFMaximal_nested_subgroupOf {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G : Type u} [Group G] {W N K : Subgroup G} (_hWN_le : W ≤ N) (hWK : W ≤ K)
    (hWN : Subgroup.IsFMaximal ℭ (W.subgroupOf N)) :
    Subgroup.IsFMaximal ℭ ((W.subgroupOf K).subgroupOf (N.subgroupOf K)) := by
  have hsub : Subgroup.IsFMaximal ℭ ((W.subgroupOf N).subgroupOf ((K ⊓ N).subgroupOf N)) :=
    isFMaximal_subgroupOf_of_le hℭ hWN fun ⟨x, hxN⟩ hxW ↦ ⟨hWK hxW, hxN⟩
  let e := infSubgroupOfEquiv K N
  have hmap : (((W.subgroupOf N).subgroupOf ((K ⊓ N).subgroupOf N)).map e.toMonoidHom) =
      (W.subgroupOf K).subgroupOf (N.subgroupOf K) := by
    ext ⟨⟨x, hxK⟩, hxN⟩
    simp only [e, infSubgroupOfEquiv, Subgroup.mem_map, Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨⟨⟨y, _⟩, _⟩, hyW, hyx⟩
      have hy_eq : y = x := congrArg (fun z ↦ z.1.1) hyx
      exact hy_eq ▸ hyW
    · exact fun hxW ↦ ⟨⟨⟨x, hxN⟩, hxK, hxN⟩, hxW, rfl⟩
  rwa [← hmap, Subgroup.isFMaximal_map_mulEquiv_iff hℭ e]

private lemma inf_eq_of_isFMaximal_subgroupOf {ℭ : GroupClass.{u}}
    (hℭ : IsNonemptyFittingClass ℭ) {G : Type u} [Group G] [Finite G]
    {W N X : Subgroup G} [N.Normal] (hWN_le : W ≤ N) (hWN : Subgroup.IsFMaximal ℭ (W.subgroupOf N))
    (hWX : W ≤ X) (hX : ℭ X) :
    X ⊓ N = W := by
  have : (N.subgroupOf X).Normal := Subgroup.normal_subgroupOf
  have hle : W.subgroupOf N ≤ (X ⊓ N).subgroupOf N := fun ⟨x, hxN⟩ hxW ↦ ⟨hWX hxW, hxN⟩
  have heq := hWN.eq_of_le hle
    (hℭ.of_mulEquiv (infSubgroupOfEquiv X N).symm (hℭ.of_normal (N.subgroupOf X) hX))
  refine le_antisymm (fun x hx ↦ ?_) (le_inf hWX hWN_le)
  have hx' : (⟨x, hx.2⟩ : N) ∈ (X ⊓ N).subgroupOf N := hx
  rwa [heq] at hx'

private lemma eq_of_le_sup_of_inf_le {G : Type u} [Group G] {N U X : Subgroup G} [N.Normal]
    (hUX : U ≤ X) (hXUN : X ≤ U ⊔ N) (hinf : X ⊓ N ≤ U) :
    X = U := by
  refine le_antisymm (fun x hx ↦ ?_) hUX
  obtain ⟨u, huU, n, hnN, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hXUN hx)
  have hnX : n ∈ X := by simpa using X.mul_mem (X.inv_mem (hUX huU)) hx
  exact U.mul_mem huU (hinf ⟨hnX, hnN⟩)

private lemma isFMaximal_subgroupOf_sup_normal {ℭ : GroupClass.{u}}
    (hℭ : IsNonemptyFittingClass ℭ) {G : Type u} [Group G] [Finite G]
    {W N U : Subgroup G} [N.Normal] (hWN_le : W ≤ N) (hWN : Subgroup.IsFMaximal ℭ (W.subgroupOf N))
    (hWU : W ≤ U) (hU : ℭ U) :
    Subgroup.IsFMaximal ℭ (U.subgroupOf (U ⊔ N)) := by
  rw [Subgroup.isFMaximal_iff]
  refine ⟨hℭ.of_mulEquiv (Subgroup.subgroupOfEquivOfLe le_sup_left).symm hU,
    fun X₁ hUX₁ hX₁ ↦ ?_⟩
  let X : Subgroup G := X₁.map (U ⊔ N).subtype
  have hUX : U ≤ X := fun u hu ↦ ⟨⟨u, Subgroup.mem_sup_left hu⟩, hUX₁ hu, rfl⟩
  have hXN : X ⊓ N = W := inf_eq_of_isFMaximal_subgroupOf hℭ hWN_le hWN (hWU.trans hUX)
    (hℭ.of_mulEquiv (mapSubtypeMulEquiv X₁) hX₁)
  have hX_eq : X = U :=
    eq_of_le_sup_of_inf_le hUX (Subgroup.map_subtype_le X₁) (hXN.le.trans hWU)
  simpa [X, subgroupOf_map_subtype_eq] using
    congrArg (fun S : Subgroup G ↦ S.subgroupOf (U ⊔ N)) hX_eq

private lemma le_map_fittingRadical_of_isNilpotent_quotient {ℭ : GroupClass.{u}}
    (hℭ : IsNonemptyFittingClass ℭ) {G : Type u} [Group G] [Finite G]
    {W U C : Subgroup G} [W.Normal] (hWU : W ≤ U) (hUC : U ≤ C)
    (hnil : Group.IsNilpotent (C ⧸ W.subgroupOf C)) (hU : ℭ U) :
    U ≤ (fittingRadical ℭ C).map C.subtype := by
  have : (W.subgroupOf C).Normal := Subgroup.normal_subgroupOf
  have : Group.IsNilpotent (C ⧸ W.subgroupOf C) := hnil
  have hle := hℭ.le_fittingRadical_of_le_of_isNilpotent_quotient
    (Subgroup.subgroupOf_mono C hWU) (hℭ.of_mulEquiv (Subgroup.subgroupOfEquivOfLe hUC).symm hU)
  exact fun x hx ↦ ⟨⟨x, hUC hx⟩, hle hx, rfl⟩

private lemma conj_map_fittingRadical_eq {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G : Type u} [Group G] {C₁ C₂ : Subgroup G} {g : G} (hg : MulAut.conj g • C₁ = C₂) :
    MulAut.conj g • (fittingRadical ℭ C₁).map C₁.subtype =
      (fittingRadical ℭ C₂).map C₂.subtype := by
  let e : C₁ ≃* C₂ := ((MulAut.conj g).subgroupMap C₁).trans (MulEquiv.subgroupCongr hg)
  rw [← fittingRadical_map_equiv hℭ e]
  ext x
  simp only [e, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
    MulAut.conj_inv_apply, Subgroup.mem_map]
  refine ⟨fun ⟨a, ha, hax⟩ ↦ ?_, fun ⟨_, ⟨a, ha, rfl⟩, hax⟩ ↦ ?_⟩
  · change (a : G) = g⁻¹ * x * g at hax
    refine ⟨⟨g * a.1 * g⁻¹, hg ▸ ?_⟩, ⟨a, ha, rfl⟩,
      by change g * (a : G) * g⁻¹ = x; rw [hax]; group⟩
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
    simp [mul_assoc]
  · change g * (a : G) * g⁻¹ = x at hax
    exact ⟨a, ha, by change (a : G) = g⁻¹ * x * g; rw [← hax]; group⟩

private lemma normalizer_le_normalizer_map_fittingRadical {ℭ : GroupClass.{u}}
    (hℭ : IsGroupClass ℭ) {G : Type u} [Group G] (R : Subgroup G) :
    Subgroup.normalizer (R : Set G) ≤
      Subgroup.normalizer (((fittingRadical ℭ R).map R.subtype : Subgroup G) : Set G) := by
  intro g hg
  have hgR : MulAut.conj g • R = R := by
    ext x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
    simpa using (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hg) x).symm
  have hgV := conj_map_fittingRadical_eq hℭ hgR
  refine Subgroup.mem_normalizer_iff.mpr fun x ↦ ?_
  have hiff := SetLike.ext_iff.mp hgV (g * x * g⁻¹)
  rwa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply,
    show g⁻¹ * (g * x * g⁻¹) * g = x by group] at hiff

private lemma normalizer_eq_self_of_isCarterSubgroup_map_quotient {G : Type u} [Group G]
    {W C : Subgroup G} [W.Normal] (hWC : W ≤ C)
    (hC : (C.map (QuotientGroup.mk' W)).IsCarterSubgroup) :
    Subgroup.normalizer (C : Set G) = C := by
  let q := QuotientGroup.mk' W
  have hcomap : (C.map q).comap q = C := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hWC]
  refine le_antisymm (fun g hg ↦ ?_) Subgroup.le_normalizer
  have hgbar : q g ∈ Subgroup.normalizer (C.map q : Set (G ⧸ W)) := by
    refine Subgroup.mem_normalizer_iff.mpr fun y ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective W y
    rw [show q g * q x * (q g)⁻¹ = q (g * x * g⁻¹) by simp]
    change x ∈ (C.map q).comap q ↔ g * x * g⁻¹ ∈ (C.map q).comap q
    rw [hcomap]; exact Subgroup.mem_normalizer_iff.mp hg x
  rw [hC.normalizer_eq] at hgbar; exact hcomap ▸ hgbar

private lemma isCarterSubgroup_map_quotient_of_le {G : Type u} [Group G] [Finite G]
    {W V C : Subgroup G} [W.Normal] [V.Normal] (hWV : W ≤ V)
    (hsolv : Group.IsSolvable (G ⧸ W))
    (hC : (C.map (QuotientGroup.mk' W)).IsCarterSubgroup) :
    (C.map (QuotientGroup.mk' V)).IsCarterSubgroup := by
  have : Group.IsSolvable (G ⧸ W) := hsolv
  let Vbar := V.map (QuotientGroup.mk' W)
  have : Vbar.Normal := Subgroup.Normal.map ‹_› _ (QuotientGroup.mk'_surjective W)
  let e := quotientMapQuotientEquiv hWV
  have hmap : ((C.map (QuotientGroup.mk' W)).map (QuotientGroup.mk' Vbar)).map e.toMonoidHom =
      C.map (QuotientGroup.mk' V) := by
    ext y; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective V y; simp only [Subgroup.mem_map]
    exact ⟨fun ⟨_, ⟨_, ⟨c, hcC, rfl⟩, rfl⟩, hcg⟩ ↦ ⟨c, hcC, hcg⟩,
      fun ⟨c, hcC, hcg⟩ ↦ ⟨QuotientGroup.mk' Vbar (QuotientGroup.mk' W c),
        ⟨QuotientGroup.mk' W c, ⟨c, hcC, rfl⟩, rfl⟩, hcg⟩⟩
  exact hmap ▸ (hC.map_quotient Vbar).map_mulEquiv e

private lemma le_normalizer_of_normal_of_inf_le {G : Type u} [Group G]
    {U N C : Subgroup G} [hU_norm : U.Normal] [N.Normal] (hab : IsMulCommutative (G ⧸ N))
    (hinf : U ⊓ N ≤ C) :
    U ≤ Subgroup.normalizer (C : Set G) := by
  have hsub : ∀ u ∈ U, ∀ c ∈ C, u * c * u⁻¹ ∈ C := fun u hu c hc ↦ by
    have hcomm_U : u * c * u⁻¹ * c⁻¹ ∈ U := by
      simpa [mul_assoc] using U.mul_mem hu (hU_norm.conj_mem _ (U.inv_mem hu) c)
    have hcomm_N : u * c * u⁻¹ * c⁻¹ ∈ N := by
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' N (u * c * u⁻¹ * c⁻¹) = 1; simp [mul_comm]
    simpa [mul_assoc] using C.mul_mem (hinf ⟨hcomm_U, hcomm_N⟩) hc
  exact fun u hu ↦ Subgroup.mem_normalizer_iff.mpr fun c ↦
    ⟨hsub u hu c, fun hc ↦ by simpa [mul_assoc] using hsub u⁻¹ (U.inv_mem hu) (u * c * u⁻¹) hc⟩

private lemma conj_eq_of_conj_map_quotient_eq {G : Type u} [Group G]
    {W A B : Subgroup G} [hW_norm : W.Normal] (hWA : W ≤ A) (hWB : W ≤ B)
    (hconj : ∃ y : G ⧸ W,
      MulAut.conj y • A.map (QuotientGroup.mk' W) = B.map (QuotientGroup.mk' W)) :
    ∃ g : G, MulAut.conj g • A = B := by
  let q := QuotientGroup.mk' W
  obtain ⟨y, hy⟩ := hconj
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective W y
  have hmap : (MulAut.conj g • A).map q = B.map q := by
    rw [← hy]; ext z; obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective W z
    simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
      MulAut.conj_inv_apply, Subgroup.mem_map]
    refine ⟨fun ⟨a, haA, hax⟩ ↦ ⟨g⁻¹ * a * g, haA, ?_⟩,
      fun ⟨a, haA, hax⟩ ↦ ⟨g * a * g⁻¹, by simpa [mul_assoc] using haA, ?_⟩⟩
    · change q (g⁻¹ * a * g) = (q g)⁻¹ * q x * q g; rw [map_mul, map_mul, map_inv, hax]
    · change q (g * a * g⁻¹) = q x
      rw [map_mul, map_mul, map_inv, hax]; dsimp only [q]; group
  have hWG : W ≤ MulAut.conj g • A := fun w hw ↦ by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
    simpa using hWA (hW_norm.conj_mem w hw g⁻¹)
  have hcA : ((MulAut.conj g • A).map q).comap q = MulAut.conj g • A := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hWG]
  have hcB : (B.map q).comap q = B := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hWB]
  exact ⟨g, by rw [← hcA, hmap, hcB]⟩

private lemma map_subgroupOf_mapSubtypeMulEquiv {G : Type u} [Group G]
    {H : Subgroup G} (K : Subgroup H) (W : Subgroup G) :
    ((W.subgroupOf H).subgroupOf K).map (mapSubtypeMulEquiv K).toMonoidHom =
      W.subgroupOf (K.map H.subtype) := by
  ext ⟨x, hxK⟩; obtain ⟨⟨y, hyH⟩, hyK, rfl⟩ := hxK
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨⟨⟨z, _⟩, _⟩, hzW, hzy⟩
    have hzeq : z = y := congrArg Subtype.val hzy; exact hzeq ▸ hzW
  · exact fun hyW ↦ ⟨⟨⟨y, hyH⟩, hyK⟩, hyW, rfl⟩

private lemma exists_prime_step_of_lt {ℭ : GroupClass.{u}} (hℭ : IsNonemptyFittingClass ℭ)
    {G : Type u} [Group G] [Finite G] {W N U₀ : Subgroup G} [W.Normal] [N.Normal]
    (hWN_le : W ≤ N) (hab : IsMulCommutative (G ⧸ N)) (hWN : Subgroup.IsFMaximal ℭ (W.subgroupOf N))
    (hWU₀ : W < U₀) (hU₀ : ℭ U₀) :
    ∃ U₁ : Subgroup G,
      W < U₁ ∧ U₁ ≤ U₀ ∧ ℭ U₁ ∧ U₁ ⊓ N = W ∧ U₀ ≤ Subgroup.normalizer (U₁ : Set G) := by
  have hU₀N : U₀ ⊓ N = W := inf_eq_of_isFMaximal_subgroupOf hℭ hWN_le hWN hWU₀.le hU₀
  have hW_eq_N_U₀ : W.subgroupOf U₀ = N.subgroupOf U₀ := by
    ext ⟨x, hxU₀⟩; exact ⟨fun hxW ↦ hWN_le hxW, fun hxN ↦ hU₀N ▸ ⟨hxU₀, hxN⟩⟩
  have hWU₀_norm : (W.subgroupOf U₀).Normal := Subgroup.normal_subgroupOf
  let Q₀ := U₀ ⧸ W.subgroupOf U₀
  have habQ₀ : IsMulCommutative Q₀ :=
    isMulCommutative_of_surjective (isMulCommutative_quotient_subgroupOf U₀ N hab)
      (QuotientGroup.quotientMulEquivOfEq hW_eq_N_U₀.symm).toMonoidHom
      (QuotientGroup.quotientMulEquivOfEq hW_eq_N_U₀.symm).surjective
  have hgt1 : 1 < Nat.card Q₀ := by
    obtain ⟨u, huU₀, huW⟩ := IsConcreteLE.exists_of_lt hWU₀
    have hne1 : QuotientGroup.mk' (W.subgroupOf U₀) ⟨u, huU₀⟩ ≠ 1 := fun h1 ↦ by
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1; exact huW h1
    have : Nontrivial Q₀ := ⟨_, 1, hne1⟩; exact Finite.one_lt_card
  obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hgt1)
  have : Fact r.Prime := ⟨hr_prime⟩
  obtain ⟨z, hz_ord⟩ := exists_prime_orderOf_dvd_card' r hr_dvd
  let Z : Subgroup Q₀ := Subgroup.zpowers z
  have hZ_norm : Z.Normal := ⟨fun x hx y ↦ by simpa [mul_comm, mul_assoc] using hx⟩
  let q₀ := QuotientGroup.mk' (W.subgroupOf U₀)
  let U_sub : Subgroup U₀ := Z.comap q₀
  have hU_sub_norm : U_sub.Normal := hZ_norm.comap q₀
  let U₁ : Subgroup G := U_sub.map U₀.subtype
  have hU₁_le : U₁ ≤ U₀ := Subgroup.map_subtype_le U_sub
  have hU₁_mem : ℭ U₁ := hℭ.of_mulEquiv (mapSubtypeMulEquiv U_sub) (hℭ.of_normal U_sub hU₀)
  have hWU₁_le : W ≤ U₁ := fun w hw ↦ by
    have hq1 : q₀ ⟨w, hWU₀.le hw⟩ = 1 := by
      change QuotientGroup.mk' (W.subgroupOf U₀) ⟨w, hWU₀.le hw⟩ = 1
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hw
    exact ⟨⟨w, hWU₀.le hw⟩, by simp [U_sub, hq1], rfl⟩
  have hU₁_lt : W < U₁ := by
    refine lt_of_le_of_ne hWU₁_le fun heq ↦ ?_
    obtain ⟨⟨u, huU₀⟩, hu_eq⟩ := QuotientGroup.mk'_surjective (W.subgroupOf U₀) z
    have hmemU : (⟨u, huU₀⟩ : U₀) ∈ U_sub := by
      change QuotientGroup.mk' (W.subgroupOf U₀) ⟨u, huU₀⟩ ∈ Z
      rw [hu_eq]; exact Subgroup.mem_zpowers z
    have huW : u ∈ W := heq ▸ ⟨⟨u, huU₀⟩, hmemU, rfl⟩
    have hz1 : z = 1 := by
      rw [← hu_eq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact huW
    rw [hz1, orderOf_one] at hz_ord; exact hr_prime.ne_one hz_ord.symm
  have hU₁N : U₁ ⊓ N = W :=
    le_antisymm ((inf_le_inf_right N hU₁_le).trans hU₀N.le) (le_inf hWU₁_le hWN_le)
  have hU₀_norm_U₁ : U₀ ≤ Subgroup.normalizer (U₁ : Set G) := by
    intro u hu; rw [Subgroup.mem_normalizer_iff]; intro x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨u, hu⟩ * a * ⟨u, hu⟩⁻¹, hU_sub_norm.conj_mem a ha ⟨u, hu⟩, rfl⟩
    · rintro ⟨a, ha, hax⟩
      have hu_mem : u * x * u⁻¹ ∈ U₀ := hax ▸ a.2
      have hxU₀ : x ∈ U₀ := by
        simpa [mul_assoc] using U₀.mul_mem (U₀.inv_mem hu) (U₀.mul_mem hu_mem hu)
      have ha_eq : (⟨u, hu⟩ * ⟨x, hxU₀⟩ * ⟨u, hu⟩⁻¹ : U₀) = a := Subtype.ext hax.symm
      have hconj := hU_sub_norm.conj_mem _ (ha_eq ▸ ha) ⟨u, hu⟩⁻¹
      have heq_sub : (⟨u, hu⟩⁻¹ * (⟨u, hu⟩ * ⟨x, hxU₀⟩ * ⟨u, hu⟩⁻¹) * (⟨u, hu⟩⁻¹)⁻¹ : U₀) =
          ⟨x, hxU₀⟩ := Subtype.ext (by simp [mul_assoc])
      rw [heq_sub] at hconj; exact ⟨⟨x, hxU₀⟩, hconj, rfl⟩
  exact ⟨U₁, hU₁_lt, hU₁_le, hU₁_mem, hU₁N, hU₀_norm_U₁⟩

private lemma carter_of_normalizer_step {ℭ : GroupClass.{u}} (hℭ : IsNonemptyFittingClass ℭ)
    {G : Type u} [Group G] [Finite G] {W N U₁ : Subgroup G} [W.Normal] [N.Normal]
    (hWN_le : W ≤ N) (hab : IsMulCommutative (G ⧸ N)) (hWN : Subgroup.IsFMaximal ℭ (W.subgroupOf N))
    (hWU₁ : W ≤ U₁) (hU₁_mem : ℭ U₁) (hU₁N : U₁ ⊓ N = W)
    {C₁_sub : Subgroup ↥(Subgroup.normalizer (U₁ : Set G))}
    (hWC₁ : W.subgroupOf (Subgroup.normalizer (U₁ : Set G)) ≤ C₁_sub)
    (hC₁ : (C₁_sub.map (QuotientGroup.mk'
      (W.subgroupOf (Subgroup.normalizer (U₁ : Set G))))).IsCarterSubgroup) :
    ((C₁_sub.map (Subgroup.normalizer (U₁ : Set G)).subtype).map
      (QuotientGroup.mk' W)).IsCarterSubgroup := by
  let G₁ := Subgroup.normalizer (U₁ : Set G)
  let W₁ := W.subgroupOf G₁
  let N₁ := N.subgroupOf G₁
  have : W₁.Normal := Subgroup.normal_subgroupOf
  have : N₁.Normal := Subgroup.normal_subgroupOf
  have hU₁_G₁_le : U₁ ≤ G₁ := Subgroup.le_normalizer
  have hU₁_G₁_norm : (U₁.subgroupOf G₁).Normal :=
    ⟨fun x hx g ↦ (Subgroup.mem_normalizer_iff.mp g.2 x.1).mp hx⟩
  have hnorm_C₁_sub : Subgroup.normalizer (C₁_sub : Set G₁) = C₁_sub :=
    normalizer_eq_self_of_isCarterSubgroup_map_quotient hWC₁ hC₁
  have hU₁_le_C₁_sub : U₁.subgroupOf G₁ ≤ C₁_sub :=
    hnorm_C₁_sub ▸ le_normalizer_of_normal_of_inf_le (isMulCommutative_quotient_subgroupOf G₁ N hab)
      fun ⟨x, _⟩ ⟨hxU₁, hxN₁⟩ ↦ hWC₁ (hU₁N ▸ ⟨hxU₁, hxN₁⟩)
  let C₁ : Subgroup G := C₁_sub.map G₁.subtype
  have hWC₁_G : W ≤ C₁ := fun w hw ↦ ⟨⟨w, hWU₁.trans hU₁_G₁_le hw⟩, hWC₁ hw, rfl⟩
  have hU₁_le_C₁ : U₁ ≤ C₁ := fun u hu ↦ ⟨⟨u, hU₁_G₁_le hu⟩, hU₁_le_C₁_sub hu, rfl⟩
  have hnil_C₁_quot : Group.IsNilpotent (C₁ ⧸ W.subgroupOf C₁) :=
    (Group.isNilpotent_congr ((quotientSubgroupOfEquivMapQuotient C₁_sub W₁).symm.trans
      (QuotientGroup.congr _ _ (mapSubtypeMulEquiv C₁_sub)
        (map_subgroupOf_mapSubtypeMulEquiv C₁_sub W)))).mp hC₁.isNilpotent
  let V₁ : Subgroup G := (fittingRadical ℭ C₁).map C₁.subtype
  have hU₁_le_V₁ : U₁ ≤ V₁ :=
    le_map_fittingRadical_of_isNilpotent_quotient hℭ hWU₁ hU₁_le_C₁ hnil_C₁_quot hU₁_mem
  have hV₁N : V₁ ⊓ N = W :=
    inf_eq_of_isFMaximal_subgroupOf hℭ hWN_le hWN (hWU₁.trans hU₁_le_V₁)
      (hℭ.of_mulEquiv (mapSubtypeMulEquiv (fittingRadical ℭ C₁)) hℭ.mem_fittingRadical)
  let H₁ : Subgroup G := U₁ ⊔ N
  have hH₁_norm : H₁.Normal := normal_of_le_of_isMulCommutative_quotient hab le_sup_right
  have hV₁H₁ : V₁ ⊓ H₁ = U₁ :=
    eq_of_le_sup_of_inf_le (le_inf hU₁_le_V₁ le_sup_left) inf_le_right
      ((inf_le_inf_right N inf_le_left).trans (hV₁N.le.trans hWU₁))
  have hnorm_C₁_G : Subgroup.normalizer (C₁ : Set G) = C₁ := by
    refine le_antisymm (fun g hg ↦ ?_) Subgroup.le_normalizer
    have hgV₁ := normalizer_le_normalizer_map_fittingRadical hℭ.isGroupClass C₁ hg
    have hgG₁ : g ∈ G₁ := by
      dsimp only [G₁]; rw [← hV₁H₁, Subgroup.mem_normalizer_iff]; intro x
      have hv := Subgroup.mem_normalizer_iff.mp hgV₁ x
      have hh : x ∈ H₁ ↔ g * x * g⁻¹ ∈ H₁ :=
        ⟨fun hx ↦ hH₁_norm.conj_mem x hx g, fun hx ↦ by
          simpa [mul_assoc] using hH₁_norm.conj_mem _ hx g⁻¹⟩
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hv.mp h1, hh.mp h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hv.mpr h1, hh.mpr h2⟩⟩
    have hg_sub : (⟨g, hgG₁⟩ : G₁) ∈ Subgroup.normalizer (C₁_sub : Set G₁) := by
      refine Subgroup.mem_normalizer_iff.mpr fun c ↦ ?_
      have hc := Subgroup.mem_normalizer_iff.mp hg c.1
      simp only [C₁, Subgroup.mem_map] at hc
      refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
      · obtain ⟨d, hd, hdc⟩ := hc.mp ⟨c, hm, rfl⟩
        exact (Subtype.ext hdc : d = ⟨g, hgG₁⟩ * c * ⟨g, hgG₁⟩⁻¹) ▸ hd
      · obtain ⟨d, hd, hdc⟩ := hc.mpr ⟨⟨g, hgG₁⟩ * c * ⟨g, hgG₁⟩⁻¹, hm, rfl⟩
        exact (Subtype.ext hdc : d = c) ▸ hd
    rw [hnorm_C₁_sub] at hg_sub; exact ⟨⟨g, hgG₁⟩, hg_sub, rfl⟩
  refine Subgroup.isCarterSubgroup_iff.mpr
    ⟨(Group.isNilpotent_congr (quotientSubgroupOfEquivMapQuotient C₁ W)).mp hnil_C₁_quot, ?_⟩
  let q := QuotientGroup.mk' W
  have hcomap : (C₁.map q).comap q = C₁ := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hWC₁_G]
  refine le_antisymm (fun y hy ↦ ?_) Subgroup.le_normalizer
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective W y
  have hg : g ∈ Subgroup.normalizer (C₁ : Set G) := by
    refine Subgroup.mem_normalizer_iff.mpr fun x ↦ ?_
    rw [← hcomap]; change q x ∈ C₁.map q ↔ q (g * x * g⁻¹) ∈ C₁.map q
    rw [show q (g * x * g⁻¹) = q g * q x * (q g)⁻¹ by simp]
    exact Subgroup.mem_normalizer_iff.mp hy (q x)
  rw [hnorm_C₁_G] at hg; exact ⟨g, hg, rfl⟩

private lemma hartley_carter_conj_aux {ℭ : GroupClass.{u}} (hℭ : IsNonemptyFittingClass ℭ) :
    ∀ (k : ℕ) (G : Type u) [Group G] [Finite G]
      {W N : Subgroup G} [W.Normal] [N.Normal],
      Nat.card G - Nat.card W = k →
      ∀ (_ : W ≤ N) (_ : Group.IsSolvable (G ⧸ W)) (_ : IsMulCommutative (G ⧸ N))
        (_ : Subgroup.IsFMaximal ℭ (W.subgroupOf N)) {C : Subgroup G} (_ : W ≤ C)
        (_ : (C.map (QuotientGroup.mk' W)).IsCarterSubgroup)
        {U : Subgroup G} (_ : W ≤ U) (_ : Subgroup.IsFMaximal ℭ U),
        ∃ g : G, MulAut.conj g • U = (fittingRadical ℭ C).map C.subtype := by
  intro k
  refine Nat.strongRecOn k fun k ih G _ _ W N _ _ hk hWN_le hsolv hab hWN C hWC hC U hWU hU ↦ ?_
  let V : Subgroup G := (fittingRadical ℭ C).map C.subtype
  have hW_mem : ℭ W := hℭ.of_mulEquiv (Subgroup.subgroupOfEquivOfLe hWN_le) hWN.mem
  have : (W.subgroupOf C).Normal := Subgroup.normal_subgroupOf
  have hWV : W ≤ V := by
    have hle := le_fittingRadical_of_normal (W.subgroupOf C)
      (hℭ.of_mulEquiv (Subgroup.subgroupOfEquivOfLe hWC).symm hW_mem)
    exact fun w hw ↦ ⟨⟨w, hWC hw⟩, hle hw, rfl⟩
  have hV_mem : ℭ V :=
    hℭ.of_mulEquiv (mapSubtypeMulEquiv (fittingRadical ℭ C)) hℭ.mem_fittingRadical
  rcases eq_or_lt_of_le hWU with rfl | hWU_lt
  · exact ⟨1, by rw [map_one, one_smul]; exact (hU.eq_of_le hWV hV_mem).symm⟩
  · obtain ⟨U₁, hWU₁_lt, hU₁U, hU₁_mem, hU₁N, hU_norm_U₁⟩ :=
      exists_prime_step_of_lt hℭ hWN_le hab hWN hWU_lt hU.mem
    let G₁ := Subgroup.normalizer (U₁ : Set G)
    by_cases hG₁_top : G₁ = ⊤
    · have hU₁_norm : U₁.Normal := Subgroup.normalizer_eq_top_iff.mp hG₁_top
      have hU₁C : U₁ ≤ C :=
        (normalizer_eq_self_of_isCarterSubgroup_map_quotient hWC hC) ▸
          le_normalizer_of_normal_of_inf_le hab (hU₁N.le.trans hWC)
      let N' : Subgroup G := U₁ ⊔ N
      have : N'.Normal := Subgroup.sup_normal U₁ N
      exact ih (Nat.card G - Nat.card U₁)
        (by
          have hlt := card_lt_card_of_lt hWU₁_lt
          have hle := card_le_card_of_le (le_top : U₁ ≤ ⊤)
          rw [Subgroup.card_top] at hle; omega)
        G rfl le_sup_left (isSolvable_quotient_of_le hWU₁_lt.le hsolv)
        (isMulCommutative_quotient_of_le le_sup_right hab)
        (isFMaximal_subgroupOf_sup_normal hℭ hWN_le hWN hWU₁_lt.le hU₁_mem)
        hU₁C (isCarterSubgroup_map_quotient_of_le hWU₁_lt.le hsolv hC) hU₁U hU
    · have hG₁_lt : G₁ < ⊤ := lt_top_iff_ne_top.mpr hG₁_top
      let W₁ := W.subgroupOf G₁
      have : W₁.Normal := Subgroup.normal_subgroupOf
      have : (N.subgroupOf G₁).Normal := Subgroup.normal_subgroupOf
      have hsolv_G₁ : Group.IsSolvable (G₁ ⧸ W₁) := isSolvable_quotient_subgroupOf G₁ W hsolv
      obtain ⟨C₁bar, hC₁bar⟩ := @Group.IsSolvable.exists_isCarterSubgroup (G₁ ⧸ W₁) _ _ hsolv_G₁
      let C₁_sub : Subgroup G₁ := C₁bar.comap (QuotientGroup.mk' W₁)
      have hWC₁_sub : W₁ ≤ C₁_sub :=
        (QuotientGroup.ker_mk' W₁).symm.le.trans (MonoidHom.ker_le_comap _ C₁bar)
      have hC₁_sub_carter : (C₁_sub.map (QuotientGroup.mk' W₁)).IsCarterSubgroup :=
        (Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective W₁) C₁bar).symm ▸
          hC₁bar
      have hk_lt : Nat.card G₁ - Nat.card W₁ < k := by
        have hW₁_card : Nat.card W₁ = Nat.card W := Nat.card_congr
          (Subgroup.subgroupOfEquivOfLe (hWU₁_lt.le.trans Subgroup.le_normalizer)).toEquiv
        have hW_le_G₁ : Nat.card W ≤ Nat.card G₁ :=
          card_le_card_of_le (hWU₁_lt.le.trans Subgroup.le_normalizer)
        have hG₁_card_lt := card_lt_card_of_lt_top hG₁_lt; omega
      obtain ⟨g₁, hg₁⟩ := ih (Nat.card G₁ - Nat.card W₁) hk_lt G₁ rfl
        (Subgroup.subgroupOf_mono G₁ hWN_le) hsolv_G₁
        (isMulCommutative_quotient_subgroupOf G₁ N hab)
        (isFMaximal_nested_subgroupOf hℭ.isGroupClass hWN_le
          (hWU₁_lt.le.trans Subgroup.le_normalizer) hWN)
        hWC₁_sub hC₁_sub_carter (Subgroup.subgroupOf_mono G₁ hWU)
        (isFMaximal_subgroupOf_of_le hℭ.isGroupClass hU hU_norm_U₁)
      let C₁ : Subgroup G := C₁_sub.map G₁.subtype
      have hg₁_G : MulAut.conj (g₁ : G) • U = (fittingRadical ℭ C₁).map C₁.subtype := by
        have hmap := congrArg (Subgroup.map G₁.subtype)
          ((Subgroup.conj_smul_subgroupOf hU_norm_U₁ g₁).symm.trans hg₁)
        rwa [Subgroup.map_subgroupOf_eq_of_le (Subgroup.conj_smul_le_of_le hU_norm_U₁ g₁),
          map_subtype_map_fittingRadical hℭ.isGroupClass C₁_sub] at hmap
      have hC₁_carter_W :=
        carter_of_normalizer_step hℭ hWN_le hab hWN hWU₁_lt.le hU₁_mem hU₁N hWC₁_sub hC₁_sub_carter
      have hWC₁ : W ≤ C₁ :=
        fun w hw ↦ ⟨⟨w, (hWU₁_lt.le.trans Subgroup.le_normalizer) hw⟩, hWC₁_sub hw, rfl⟩
      have : Group.IsSolvable (G ⧸ W) := hsolv
      obtain ⟨g₂, hg₂⟩ :=
        conj_eq_of_conj_map_quotient_eq hWC₁ hWC (hC₁_carter_W.exists_conj_eq hC)
      exact ⟨g₂ * (g₁ : G), by rw [map_mul, mul_smul, hg₁_G,
        conj_map_fittingRadical_eq hℭ.isGroupClass hg₂]⟩

end InjectorHelpers

/-- **Hartley's Carter-Subgroup $\mathfrak{F}$-Conjugacy Lemma**: let $\mathfrak{F}$ be a nonempty
Fitting class and $G$ a finite group with normal subgroups $W \le N \trianglelefteq G$ such that
$G / W$ is soluble, $G / N$ is abelian, and $W$ is $\mathfrak{F}$-maximal in $N$. If $W \le C \le
G$ is such that $C / W$ is a Carter subgroup of $G / W$, then every $\mathfrak{F}$-maximal subgroup
$U \le G$ containing $W$ is conjugate in $G$ to $V = C_{\mathfrak{F}}$. -/
theorem GroupClass.IsNonemptyFittingClass.hartley_carter_exists_conj_eq
    {ℭ : GroupClass.{u}} (hℭ : IsNonemptyFittingClass ℭ) {G : Type u} [Group G] [Finite G]
    {W N : Subgroup G} [W.Normal] [N.Normal] (hWN_le : W ≤ N)
    (hsolv : Group.IsSolvable (G ⧸ W)) (hab : IsMulCommutative (G ⧸ N))
    (hWN : Subgroup.IsFMaximal ℭ (W.subgroupOf N)) {C : Subgroup G} (hWC : W ≤ C)
    (hC : (C.map (QuotientGroup.mk' W)).IsCarterSubgroup)
    {U : Subgroup G} (hWU : W ≤ U) (hU : Subgroup.IsFMaximal ℭ U) :
    ∃ g : G, MulAut.conj g • U = (fittingRadical ℭ C).map C.subtype :=
  hartley_carter_conj_aux hℭ (Nat.card G - Nat.card W) G rfl hWN_le hsolv hab hWN hWC hC hWU hU

/-- **Hartley's Carter-Subgroup $\mathfrak{F}$-Maximality Lemma**: under the hypotheses of
`GroupClass.IsNonemptyFittingClass.hartley_carter_exists_conj_eq`, the subgroup
$V = C_{\mathfrak{F}}$ satisfies $W \le V \le C$ and $V$ is $\mathfrak{F}$-maximal in $G$. -/
theorem GroupClass.IsNonemptyFittingClass.hartley_carter_isFMaximal
    {ℭ : GroupClass.{u}} (hℭ : IsNonemptyFittingClass ℭ) {G : Type u} [Group G] [Finite G]
    {W N : Subgroup G} [W.Normal] [N.Normal] (hWN_le : W ≤ N)
    (hsolv : Group.IsSolvable (G ⧸ W)) (hab : IsMulCommutative (G ⧸ N))
    (hWN : Subgroup.IsFMaximal ℭ (W.subgroupOf N)) {C : Subgroup G} (hWC : W ≤ C)
    (hC : (C.map (QuotientGroup.mk' W)).IsCarterSubgroup) :
    W ≤ (fittingRadical ℭ C).map C.subtype ∧
      (fittingRadical ℭ C).map C.subtype ≤ C ∧
      Subgroup.IsFMaximal ℭ ((fittingRadical ℭ C).map C.subtype) := by
  let V : Subgroup G := (fittingRadical ℭ C).map C.subtype
  have hW_mem : ℭ W := hℭ.of_mulEquiv (Subgroup.subgroupOfEquivOfLe hWN_le) hWN.mem
  have : (W.subgroupOf C).Normal := Subgroup.normal_subgroupOf
  have hWV : W ≤ V := by
    have hle := GroupClass.le_fittingRadical_of_normal (W.subgroupOf C)
      (hℭ.of_mulEquiv (Subgroup.subgroupOfEquivOfLe hWC).symm hW_mem)
    exact fun w hw ↦ ⟨⟨w, hWC hw⟩, hle hw, rfl⟩
  have hV_mem : ℭ V :=
    hℭ.of_mulEquiv (mapSubtypeMulEquiv (fittingRadical ℭ C)) hℭ.mem_fittingRadical
  exact ⟨hWV, Subgroup.map_subtype_le _,
    isFMaximal_of_forall_isFMaximal_conj hWV hV_mem fun U hWU hU ↦
      hℭ.hartley_carter_exists_conj_eq hWN_le hsolv hab hWN hWC hC hWU hU⟩

/-! ### 2. The Shemetkov–Guo injector theorem -/

section ShemetkovGuoAux

open GroupClass

private lemma isSimpleGroup_quotient_of_maximal_normal {G : Type u} [Group G]
    (N : Subgroup G) [N.Normal] (hN_lt : N < ⊤)
    (hN_max : ∀ K : Subgroup G, K.Normal → N ≤ K → K = N ∨ K = ⊤) :
    IsSimpleGroup (G ⧸ N) := by
  have : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr hN_lt.ne
  refine ⟨fun M hM ↦ ?_⟩
  have hle : N ≤ M.comap (QuotientGroup.mk' N) := fun x hx ↦ by
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
    exact M.one_mem
  rcases hN_max _ (hM.comap _) hle with hEq | htop
  · left; exact Subgroup.comap_injective (QuotientGroup.mk'_surjective N)
      (hEq.trans (QuotientGroup.ker_mk' N).symm)
  · right; rw [← Subgroup.comap_top (QuotientGroup.mk' N)] at htop
    exact Subgroup.comap_injective (QuotientGroup.mk'_surjective N) htop

private lemma exists_maximal_normal_ge {G : Type u} [Group G] [Finite G]
    (F : Subgroup G) [F.Normal] (hF_lt : F < ⊤) :
    ∃ (N : Subgroup G) (_ : N.Normal), F ≤ N ∧ N < ⊤ ∧
      (∀ K : Subgroup G, K.Normal → N ≤ K → K = N ∨ K = ⊤) ∧ IsSimpleGroup (G ⧸ N) := by
  let S : Set (Subgroup G) := {N | F ≤ N ∧ N.Normal ∧ N < ⊤}
  obtain ⟨N, ⟨hFN, hN_norm, hN_lt⟩, hN_max⟩ := S.toFinite.exists_maximal ⟨F, le_rfl, ‹_›, hF_lt⟩
  have hmax : ∀ K : Subgroup G, K.Normal → N ≤ K → K = N ∨ K = ⊤ := fun K hK hNK ↦ by
    rcases eq_or_lt_of_le (le_top : K ≤ ⊤) with rfl | hlt
    · exact Or.inr rfl
    · exact Or.inl (le_antisymm (hN_max ⟨hFN.trans hNK, hK, hlt⟩ hNK) hNK)
  have : N.Normal := hN_norm
  exact ⟨N, hN_norm, hFN, hN_lt, hmax, isSimpleGroup_quotient_of_maximal_normal N hN_lt hmax⟩

private lemma mem_sup_normal_of_comm_mem {ℭ : GroupClass.{u}} (hℭ : IsNonemptyFittingClass ℭ)
    {G : Type u} [Group G] [Finite G] {U F : Subgroup G} [F.Normal] (hU : ℭ U) (hF : ℭ F)
    (hcomm : ∀ f ∈ F, ∀ u ∈ U, f * u * f⁻¹ * u⁻¹ ∈ U) :
    ℭ ↥(U ⊔ F) := by
  have hF_norm_U : F ≤ Subgroup.normalizer (U : Set G) := by
    have hsub : ∀ f ∈ F, ∀ u ∈ U, f * u * f⁻¹ ∈ U := fun f hf u hu ↦ by
      simpa [mul_assoc] using U.mul_mem (hcomm f hf u hu) hu
    intro f hf; rw [Subgroup.mem_normalizer_iff]
    exact fun u ↦ ⟨hsub f hf u, fun hu ↦ by
      simpa [mul_assoc] using hsub f⁻¹ (F.inv_mem hf) (f * u * f⁻¹) hu⟩
  let UF : Subgroup G := U ⊔ F
  have hU_UF_norm : (U.subgroupOf UF).Normal :=
    ⟨fun x hx y ↦ (Subgroup.mem_normalizer_iff.mp
      ((sup_le Subgroup.le_normalizer hF_norm_U) y.2) x.1).mp hx⟩
  have hF_UF_norm : (F.subgroupOf UF).Normal := Subgroup.normal_subgroupOf
  have hUF_sup : U.subgroupOf UF ⊔ F.subgroupOf UF = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, hxUF⟩ _
    obtain ⟨u, huU, f, hfF, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hxUF
    change (⟨u, Subgroup.mem_sup_left huU⟩ : UF) * ⟨f, Subgroup.mem_sup_right hfF⟩ ∈ _
    exact Subgroup.mul_mem_sup huU hfF
  have htop_mem : ℭ ↥(U.subgroupOf UF ⊔ F.subgroupOf UF) :=
    hℭ.sup_of_normal (U.subgroupOf UF) (F.subgroupOf UF)
      (hℭ.of_mulEquiv (Subgroup.subgroupOfEquivOfLe le_sup_left).symm hU)
      (hℭ.of_mulEquiv (Subgroup.subgroupOfEquivOfLe le_sup_right).symm hF)
  rw [hUF_sup] at htop_mem; exact hℭ.of_mulEquiv Subgroup.topEquiv htop_mem

private lemma isFInjector_map_subtype_subgroupOf_of_normal {ℭ : GroupClass.{u}}
    (hℭ : IsGroupClass ℭ) {G : Type u} [Group G] {M D : Subgroup G} [D.Normal]
    (hDM : D ≤ M) {W_M : Subgroup M} (hW_M : Subgroup.IsFInjector ℭ W_M) :
    Subgroup.IsFInjector ℭ ((W_M.map M.subtype).subgroupOf D) := by
  let eDM : D ≃* ↥(D.subgroupOf M) := (Subgroup.subgroupOfEquivOfLe hDM).symm
  have hDM_norm : (D.subgroupOf M).Normal := Subgroup.normal_subgroupOf
  have hsub := hW_M.subgroupOf_of_isSubnormal hℭ hDM_norm.isSubnormal
  have hmap : ((W_M.map M.subtype).subgroupOf D).map eDM.toMonoidHom =
      W_M.subgroupOf (D.subgroupOf M) := by
    ext ⟨⟨x, hxM⟩, hxD⟩
    simp only [eDM, Subgroup.mem_map, Subgroup.mem_subgroupOf]
    exact ⟨fun ⟨⟨y, _⟩, ⟨⟨z, _⟩, hzW, hzy⟩, hyx⟩ ↦ by
        have hzx : z = x := hzy.trans (congrArg (fun a ↦ a.1.1) hyx)
        subst hzx; exact hzW,
      fun hxW ↦ ⟨⟨x, hxD⟩, ⟨⟨x, hxM⟩, hxW, rfl⟩, rfl⟩⟩
  rwa [← Subgroup.isFInjector_map_mulEquiv_iff hℭ eDM, hmap]

private lemma le_of_isPiGroup_compl_quotient {ℭ : GroupClass.{u}} {π : Set ℕ}
    (hsupp : primeSupport ℭ ⊆ π) {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hcompl : IsPiGroup πᶜ (G ⧸ N))
    {X : Subgroup G} (hX : ℭ X) :
    X ≤ N := by
  have hXpi : IsPiGroup π X := primeSupport_subset_iff.mp hsupp X hX
  have hsub : Subsingleton ↥(X.map (QuotientGroup.mk' N)) :=
    IsPiGroup.subsingleton_of_disjoint disjoint_compl_right
      (hXpi.map (QuotientGroup.mk' N)) (hcompl.to_subgroup _)
  intro x hx
  have h1 : (⟨QuotientGroup.mk' N x, x, hx, rfl⟩ : ↥(X.map (QuotientGroup.mk' N))) = 1 :=
    hsub.elim _ _
  have hq : QuotientGroup.mk' N x = 1 := congrArg Subtype.val h1
  rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hq

private lemma isFInjector_of_isPiGroup_compl_quotient {ℭ : GroupClass.{u}} {π : Set ℕ}
    (hℭ : IsNonemptyFittingClass ℭ) (hsupp : primeSupport ℭ ⊆ π)
    {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hcompl : IsPiGroup πᶜ (G ⧸ N)) {W : Subgroup G} (hWN : W ≤ N)
    (hW_inj : Subgroup.IsFInjector ℭ (W.subgroupOf N)) :
    Subgroup.IsFInjector ℭ W := by
  rw [Subgroup.isFInjector_iff]
  intro K hKsub
  have hmaxN := hW_inj.isFMaximal_subgroupOf hKsub.subgroupOf
  let e : ↥((W.subgroupOf N).subgroupOf (K.subgroupOf N)) ≃* ↥(W.subgroupOf K) :=
    { toFun := fun x ↦ ⟨⟨x.1.1, x.1.2⟩, x.2⟩
      invFun := fun y ↦ ⟨⟨⟨y.1.1, hWN y.2⟩, y.1.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  rw [Subgroup.isFMaximal_iff]
  refine ⟨hℭ.of_mulEquiv e hmaxN.mem, fun X hWX hX ↦ ?_⟩
  let X' : Subgroup G := X.map K.subtype
  have hX'N : X' ≤ N :=
    le_of_isPiGroup_compl_quotient hsupp N hcompl (hℭ.of_mulEquiv (mapSubtypeMulEquiv X) hX)
  let X_N : Subgroup ↥(K.subgroupOf N) := (X'.subgroupOf N).subgroupOf (K.subgroupOf N)
  let eX : X ≃* X_N :=
    { toFun := fun x ↦ ⟨⟨⟨x.1.1, hX'N ⟨x.1, x.2, rfl⟩⟩, x.1.2⟩, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨⟨y.1.1.1, y.1.2⟩, by
        obtain ⟨⟨z, _⟩, hzX, hzy⟩ := y.2
        have hzeq : z = y.1.1.1 := hzy
        subst hzeq; exact hzX⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  have hle_N : (W.subgroupOf N).subgroupOf (K.subgroupOf N) ≤ X_N :=
    fun ⟨⟨x, _⟩, hxK⟩ hxW ↦ ⟨⟨x, hxK⟩, hWX hxW, rfl⟩
  have heqN := hmaxN.eq_of_le hle_N (hℭ.of_mulEquiv eX hX)
  refine le_antisymm (fun ⟨x, hxK⟩ hxX ↦ ?_) hWX
  have hx' : (⟨⟨x, hX'N ⟨⟨x, hxK⟩, hxX, rfl⟩⟩, hxK⟩ : ↥(K.subgroupOf N)) ∈ X_N :=
    ⟨⟨x, hxK⟩, hxX, rfl⟩
  rwa [heqN] at hx'

private lemma isPiSolvable_quotient_fittingRadical_of_isSubnormal {ℭ : GroupClass.{u}}
    {π : Set ℕ} (hℭ : IsNonemptyFittingClass ℭ) {G : Type u} [Group G] [Finite G]
    (hquot : Group.IsPiSolvable π (G ⧸ fittingRadical ℭ G))
    {M : Subgroup G} (hM : M.IsSubnormal) :
    Group.IsPiSolvable π (M ⧸ fittingRadical ℭ M) := by
  let F := fittingRadical ℭ G
  have : (F.subgroupOf M).Normal := Subgroup.normal_subgroupOf
  exact ((hquot.subgroup (M.map (QuotientGroup.mk' F))).of_mulEquiv
    (quotientSubgroupOfEquivMapQuotient M F).symm).of_mulEquiv
    (QuotientGroup.quotientMulEquivOfEq (hℭ.fittingRadical_of_isSubnormal hM).symm)

private lemma exists_isFMaximal_and_conj_of_isMulCommutative_quotient
    {ℭ : GroupClass.{u}} {π : Set ℕ} (hℭ : IsNonemptyFittingClass ℭ)
    (hsupp : primeSupport ℭ ⊆ π) {G : Type u} [Group G] [Finite G]
    (hquot : Group.IsPiSolvable π (G ⧸ fittingRadical ℭ G))
    {L D : Subgroup G} [D.Normal] (hFL : fittingRadical ℭ G ≤ L) (hLD : L ≤ D)
    (hLD_max : Subgroup.IsFMaximal ℭ (L.subgroupOf D)) (hab : IsMulCommutative (G ⧸ D)) :
    ∃ V : Subgroup G,
      L ≤ V ∧ Subgroup.IsFMaximal ℭ V ∧
        ∀ U : Subgroup G, L ≤ U → Subgroup.IsFMaximal ℭ U → ∃ g : G, MulAut.conj g • U = V := by
  let F := fittingRadical ℭ G
  let T := Subgroup.normalizer (L : Set G)
  have hLT_le : L ≤ T := Subgroup.le_normalizer
  let LT := L.subgroupOf T
  have hLT_norm : LT.Normal := ⟨fun x hx t ↦ (Subgroup.mem_normalizer_iff.mp t.2 x.1).mp hx⟩
  let FT := F.subgroupOf T
  have hFT_norm : FT.Normal := Subgroup.normal_subgroupOf
  have hQT : Group.IsPiSolvable π (T ⧸ LT) := by
    have hFT_pisolv : Group.IsPiSolvable π (T ⧸ FT) :=
      (hquot.subgroup (T.map (QuotientGroup.mk' F))).of_mulEquiv
        (quotientSubgroupOfEquivMapQuotient T F).symm
    exact hFT_pisolv.of_surjective
      (f := QuotientGroup.map FT LT (MonoidHom.id T) (Subgroup.subgroupOf_mono T hFL))
      fun y ↦ by
        obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective LT y
        exact ⟨QuotientGroup.mk' FT t, rfl⟩
  obtain ⟨Kbar, hKbar⟩ := hQT.exists_isHallPiSubgroup
  have hKbar_solv : Group.IsSolvable Kbar :=
    (hQT.subgroup Kbar).isSolvable_of_isPiGroup hKbar.isPiGroup
  let K_sub : Subgroup T := Kbar.comap (QuotientGroup.mk' LT)
  have hLK_sub : LT ≤ K_sub :=
    (QuotientGroup.ker_mk' LT).symm.le.trans (MonoidHom.ker_le_comap _ Kbar)
  have hK_sub_map : K_sub.map (QuotientGroup.mk' LT) = Kbar :=
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective LT) Kbar
  let K : Subgroup G := K_sub.map T.subtype
  have hKT : K ≤ T := Subgroup.map_subtype_le K_sub
  have hLK : L ≤ K := fun x hx ↦ ⟨⟨x, hLT_le hx⟩, hLK_sub hx, rfl⟩
  let LK := L.subgroupOf K
  let DK := D.subgroupOf K
  have hLK_norm : LK.Normal := ⟨fun x hx k ↦ (Subgroup.mem_normalizer_iff.mp (hKT k.2) x.1).mp hx⟩
  have hDK_norm : DK.Normal := Subgroup.normal_subgroupOf
  have hK_solv : Group.IsSolvable (K ⧸ LK) := by
    have : Group.IsSolvable Kbar := hKbar_solv
    let e₁ := QuotientGroup.congr _ _ (mapSubtypeMulEquiv K_sub)
      (map_subgroupOf_mapSubtypeMulEquiv K_sub L)
    let e₂ : (K_sub ⧸ LT.subgroupOf K_sub) ≃* Kbar :=
      (quotientSubgroupOfEquivMapQuotient K_sub LT).trans (MulEquiv.subgroupCongr hK_sub_map)
    exact Group.isSolvable_of_surjective (f := (e₂.symm.trans e₁).toMonoidHom)
      (e₂.symm.trans e₁).surjective
  have hab_K : IsMulCommutative (K ⧸ DK) := isMulCommutative_quotient_subgroupOf K D hab
  have hLD_K_max : Subgroup.IsFMaximal ℭ (LK.subgroupOf DK) :=
    isFMaximal_nested_subgroupOf hℭ.isGroupClass hLD hLK hLD_max
  obtain ⟨Cbar, hCbar⟩ := @Group.IsSolvable.exists_isCarterSubgroup (K ⧸ LK) _ _ hK_solv
  let C_sub : Subgroup K := Cbar.comap (QuotientGroup.mk' LK)
  have hLC_sub : LK ≤ C_sub :=
    (QuotientGroup.ker_mk' LK).symm.le.trans (MonoidHom.ker_le_comap _ Cbar)
  have hC_sub_carter : (C_sub.map (QuotientGroup.mk' LK)).IsCarterSubgroup :=
    (Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective LK) Cbar).symm ▸ hCbar
  obtain ⟨hLV_sub, _, _⟩ :=
    hℭ.hartley_carter_isFMaximal (Subgroup.subgroupOf_mono K hLD) hK_solv hab_K hLD_K_max
      hLC_sub hC_sub_carter
  let C : Subgroup G := C_sub.map K.subtype
  let V : Subgroup G := (fittingRadical ℭ C).map C.subtype
  have hVK_eq : ((fittingRadical ℭ C_sub).map C_sub.subtype).map K.subtype = V :=
    map_subtype_map_fittingRadical hℭ.isGroupClass C_sub
  have hVK_le : V ≤ K := hVK_eq ▸ Subgroup.map_subtype_le _
  have hVK_sub : (fittingRadical ℭ C_sub).map C_sub.subtype = V.subgroupOf K :=
    map_fittingRadical_eq_subgroupOf hℭ.isGroupClass C_sub
  have hLV : L ≤ V := fun x hx ↦ hVK_eq ▸ ⟨⟨x, hLK hx⟩, hLV_sub hx, rfl⟩
  have hV_mem : ℭ V :=
    hℭ.of_mulEquiv (mapSubtypeMulEquiv (fittingRadical ℭ C)) hℭ.mem_fittingRadical
  have hconj : ∀ U : Subgroup G, L ≤ U → Subgroup.IsFMaximal ℭ U →
    ∃ g : G, MulAut.conj g • U = V := by
    intro U hLU hU
    have hUD : U ⊓ D = L := inf_eq_of_isFMaximal_subgroupOf hℭ hLD hLD_max hLU hU.mem
    have hUT : U ≤ T := by
      have hsub : ∀ x ∈ U, ∀ l ∈ L, x * l * x⁻¹ ∈ L := fun x hx l hl ↦ by
        have hlUD : l ∈ U ⊓ D := hUD.symm ▸ hl
        exact hUD ▸ ⟨U.mul_mem (U.mul_mem hx hlUD.1) (U.inv_mem hx), ‹D.Normal›.conj_mem l hlUD.2 x⟩
      exact fun x hx ↦ Subgroup.mem_normalizer_iff.mpr fun l ↦
        ⟨hsub x hx l, fun hl ↦ by simpa [mul_assoc] using hsub x⁻¹ (U.inv_mem hx) (x * l * x⁻¹) hl⟩
    have hUT_pi : IsPiGroup π ↥(U.subgroupOf T) :=
      (primeSupport_subset_iff.mp hsupp U hU.mem).of_equiv (Subgroup.subgroupOfEquivOfLe hUT).symm
    obtain ⟨tbar, htbar⟩ :=
      hQT.exists_conj_le_isHallPiSubgroup hKbar (hUT_pi.map (QuotientGroup.mk' LT))
    obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective LT tbar
    let U' := MulAut.conj (t : G) • U
    have hLU' : L ≤ U' := fun l hl ↦ by
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
      have hl' : (t : G) * ((t : G)⁻¹ * l * (t : G)) * (t : G)⁻¹ ∈ L := by
        simpa [mul_assoc] using hl
      exact hLU ((Subgroup.mem_normalizer_iff.mp t.2 _).mpr hl')
    have hU'K : U' ≤ K := fun y hy ↦ by
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
        MulAut.conj_inv_apply] at hy
      have hyT : y ∈ T := by
        simpa [mul_assoc] using T.mul_mem t.2 (T.mul_mem (hUT hy) (T.inv_mem t.2))
      refine ⟨⟨y, hyT⟩, htbar ?_, rfl⟩
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
      exact ⟨t⁻¹ * ⟨y, hyT⟩ * t, hy, by simp⟩
    obtain ⟨k, hk⟩ :=
      hℭ.hartley_carter_exists_conj_eq (Subgroup.subgroupOf_mono K hLD) hK_solv hab_K hLD_K_max
        hLC_sub hC_sub_carter (Subgroup.subgroupOf_mono K hLU')
        (isFMaximal_subgroupOf_of_le hℭ.isGroupClass (hU.conj_smul hℭ.isGroupClass (t : G)) hU'K)
    rw [hVK_sub] at hk
    have hk_G : MulAut.conj (k : G) • U' = V := by
      have hmap := congrArg (Subgroup.map K.subtype)
        ((Subgroup.conj_smul_subgroupOf hU'K k).symm.trans hk)
      rwa [Subgroup.map_subgroupOf_eq_of_le (Subgroup.conj_smul_le_of_le hU'K k),
        Subgroup.map_subgroupOf_eq_of_le hVK_le] at hmap
    exact ⟨(k : G) * (t : G), by rw [map_mul, mul_smul, hk_G]⟩
  exact ⟨V, hLV, isFMaximal_of_forall_isFMaximal_conj hLV hV_mem hconj, hconj⟩

private lemma shemetkov_guo_aux {ℭ : GroupClass.{u}} {π : Set ℕ}
    (hℭ : IsNonemptyFittingClass ℭ) (hsupp : primeSupport ℭ ⊆ π) :
    ∀ (n : ℕ) (G : Type u) [Group G] [Finite G], Nat.card G = n →
      Group.IsPiSolvable π (G ⧸ fittingRadical ℭ G) →
      (∃ V : Subgroup G, Subgroup.IsFInjector ℭ V) ∧
        ∀ V₁ V₂ : Subgroup G, Subgroup.IsFInjector ℭ V₁ → Subgroup.IsFInjector ℭ V₂ →
          ∃ g : G, MulAut.conj g • V₁ = V₂ := by
  intro n
  refine Nat.strongRecOn n fun n ih G _ _ hcard hquot ↦ ?_
  by_cases hG_mem : ℭ G
  · refine ⟨⟨⊤, hℭ.isFInjector_top_iff.mpr hG_mem⟩, fun V₁ V₂ hV₁ hV₂ ↦ ?_⟩
    rw [hℭ.eq_top_of_isFInjector hV₁ hG_mem, hℭ.eq_top_of_isFInjector hV₂ hG_mem]
    exact ⟨1, by simp⟩
  · let F := fittingRadical ℭ G
    have hF_lt : F < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
      hG_mem (hℭ.fittingRadical_eq_top_iff.mp htop)
    obtain ⟨N, hN_norm, hFN, hN_lt, _, hN_simple⟩ := exists_maximal_normal_ge F hF_lt
    have : IsSimpleGroup (G ⧸ N) := hN_simple
    have hN_card : Nat.card N < n := hcard ▸ card_lt_card_of_lt_top hN_lt
    have hGN_subq : IsSimpleSubquotient (G ⧸ N) (G ⧸ F) :=
      isSimpleSubquotient_of_surjective (f := QuotientGroup.map F N (MonoidHom.id G) hFN) fun y ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y; exact ⟨QuotientGroup.mk' F g, rfl⟩
    obtain ⟨⟨W_N, hW_N_inj⟩, hN_conj⟩ := ih (Nat.card N) hN_card N rfl
      (isPiSolvable_quotient_fittingRadical_of_isSubnormal hℭ hquot hN_norm.isSubnormal)
    let W : Subgroup G := W_N.map N.subtype
    have hWN_le : W ≤ N := Subgroup.map_subtype_le W_N
    have hWN_sub : W.subgroupOf N = W_N := subgroupOf_map_subtype_eq W_N
    rcases (Group.isPiSolvable_iff π (G ⧸ F)).mp hquot (G ⧸ N) hGN_subq with hab_GN | hcompl_GN
    · have hFW : F ≤ W := by
        have hle := hℭ.fittingRadical_le_of_isFInjector hW_N_inj
        rw [hℭ.fittingRadical_of_normal N] at hle
        exact fun f hf ↦ ⟨⟨f, hFN hf⟩, hle hf, rfl⟩
      have hWN_max : Subgroup.IsFMaximal ℭ (W.subgroupOf N) :=
        hWN_sub.symm ▸ hW_N_inj.isFMaximal hℭ.isGroupClass
      obtain ⟨V, hWV, hV_max, hV_conj_over_W⟩ :=
        exists_isFMaximal_and_conj_of_isMulCommutative_quotient hℭ hsupp hquot hFW hWN_le
          hWN_max hab_GN
      have hconj_to_V : ∀ U : Subgroup G, Subgroup.IsFInjector ℭ U →
        ∃ g : G, MulAut.conj g • U = V := by
        intro U hU
        obtain ⟨x, hx⟩ := hN_conj (U.subgroupOf N) W_N
          (hU.subgroupOf_of_isSubnormal hℭ.isGroupClass hN_norm.isSubnormal) hW_N_inj
        let U' := MulAut.conj (x : G) • U
        have hWU' : W ≤ U' := by
          rintro _ ⟨w, hwW, rfl⟩; change (w : G) ∈ U'; rw [← hx] at hwW
          obtain ⟨⟨u, _⟩, huU, hux⟩ := hwW
          have huU' : u ∈ U := huU
          rw [show (w : G) = (x : G) * u * (x : G)⁻¹ from (congrArg Subtype.val hux).symm,
            Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
          simpa [mul_assoc] using huU'
        obtain ⟨g, hg⟩ := hV_conj_over_W U' hWU'
          ((hU.conj_smul hℭ.isGroupClass (x : G)).isFMaximal hℭ.isGroupClass)
        exact ⟨g * (x : G), by rw [map_mul, mul_smul, hg]⟩
      have hV_inj : Subgroup.IsFInjector ℭ V := by
        refine Subgroup.isFInjector_of_forall_maximal_normal hℭ.isGroupClass hV_max
          fun M hM_norm hM_lt hM_max_prop ↦ ?_
        by_cases hMN : M = N
        · subst hMN
          have hVN : V ⊓ M = W := inf_eq_of_isFMaximal_subgroupOf hℭ hWN_le hWN_max hWV hV_max.mem
          have hVN_sub : V.subgroupOf M = W_N := by
            rw [← hWN_sub]; ext ⟨x, hxM⟩
            exact ⟨fun hxV ↦ hVN ▸ ⟨hxV, hxM⟩, fun hxW ↦ hWV hxW⟩
          exact hVN_sub.symm ▸ hW_N_inj
        · have hM_card : Nat.card M < n := hcard ▸ card_lt_card_of_lt_top hM_lt
          obtain ⟨⟨U_M, hU_M_inj⟩, _⟩ := ih (Nat.card M) hM_card M rfl
            (isPiSolvable_quotient_fittingRadical_of_isSubnormal hℭ hquot hM_norm.isSubnormal)
          let D : Subgroup G := M ⊓ N
          have hD_norm : D.Normal := Subgroup.normal_inf_normal M N
          obtain ⟨_, hD_conj⟩ := ih (Nat.card D)
            (hcard ▸ card_lt_card_of_lt_top (lt_of_le_of_lt inf_le_left hM_lt)) D rfl
            (isPiSolvable_quotient_fittingRadical_of_isSubnormal hℭ hquot hD_norm.isSubnormal)
          have hUD_inj := isFInjector_map_subtype_subgroupOf_of_normal
            hℭ.isGroupClass (inf_le_left : D ≤ M) hU_M_inj
          have hWD_inj := isFInjector_map_subtype_subgroupOf_of_normal
            hℭ.isGroupClass (inf_le_right : D ≤ N) hW_N_inj
          obtain ⟨d, hd⟩ := hD_conj _ _ hUD_inj hWD_inj
          let dM : M := ⟨d.1, d.2.1⟩
          let U_M' : Subgroup M := MulAut.conj dM • U_M
          have hU_M'_inj : Subgroup.IsFInjector ℭ U_M' := hU_M_inj.conj_smul hℭ.isGroupClass dM
          let U : Subgroup G := U_M'.map M.subtype
          have hUM_le : U ≤ M := Subgroup.map_subtype_le U_M'
          have hUM_sub : U.subgroupOf M = U_M' := subgroupOf_map_subtype_eq U_M'
          have hU_mem : ℭ U :=
            hℭ.of_mulEquiv (mapSubtypeMulEquiv U_M') (hU_M'_inj.isFMaximal hℭ.isGroupClass).mem
          have hUD_eq_WD : U ⊓ D = W ⊓ D := by
            ext x; constructor
            · rintro ⟨⟨⟨y, hyM⟩, hyU', rfl⟩, hxD⟩
              change ⟨y, hyM⟩ ∈ MulAut.conj dM • U_M at hyU'
              rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
                MulAut.conj_inv_apply] at hyU'
              have hdx : (⟨y, hxD⟩ : D) ∈ MulAut.conj d • (U_M.map M.subtype).subgroupOf D := by
                rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
                  MulAut.conj_inv_apply]
                exact ⟨dM⁻¹ * ⟨y, hyM⟩ * dM, hyU', rfl⟩
              rw [hd] at hdx; exact ⟨hdx, hxD⟩
            · rintro ⟨hxW, hxD⟩
              have hdx : (⟨x, hxD⟩ : D) ∈ W.subgroupOf D := hxW
              rw [← hd, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
                MulAut.conj_inv_apply] at hdx
              obtain ⟨⟨y, hyM⟩, hyU, hyx⟩ := hdx
              refine ⟨⟨⟨x, hxD.1⟩, ?_, rfl⟩, hxD⟩
              change ⟨x, hxD.1⟩ ∈ MulAut.conj dM • U_M
              rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
                MulAut.conj_inv_apply]
              exact (Subtype.ext hyx.symm : dM⁻¹ * ⟨x, hxD.1⟩ * dM = ⟨y, hyM⟩) ▸ hyU
          have htransfer_inj : ∀ {V' : Subgroup G}, U ≤ V' → ℭ V' →
              (∃ g : G, MulAut.conj g • V' = V) → Subgroup.IsFInjector ℭ (V.subgroupOf M) := by
            intro V' hUV' hV'_mem ⟨g, hg⟩
            have hV'M : V' ⊓ M = U := inf_eq_of_isFMaximal_subgroupOf hℭ hUM_le
              (hUM_sub.symm ▸ hU_M'_inj.isFMaximal hℭ.isGroupClass) hUV' hV'_mem
            have hV'M_sub : V'.subgroupOf M = U_M' := by
              rw [← hUM_sub]; ext ⟨x, hxM⟩
              exact ⟨fun hxV' ↦ hV'M ▸ ⟨hxV', hxM⟩, fun hxU ↦ hUV' hxU⟩
            let ϕM : M ≃* M := MulAut.conjNormal g
            have hmapM : (V'.subgroupOf M).map ϕM.toMonoidHom = V.subgroupOf M := by
              rw [← hg]; ext ⟨x, hxM⟩
              simp only [ϕM, Subgroup.mem_map, Subgroup.mem_subgroupOf,
                Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
                MulAut.conj_inv_apply]
              refine ⟨fun ⟨⟨y, _⟩, hyV', hyx⟩ ↦ ?_, fun hxV' ↦
                ⟨⟨g⁻¹ * x * g, by simpa [mul_assoc] using hM_norm.conj_mem x hxM g⁻¹⟩,
                  hxV', Subtype.ext (by simp [MulAut.conjNormal_apply, mul_assoc])⟩⟩
              have hyV'' : y ∈ V' := hyV'
              have hyeq : g * y * g⁻¹ = x := by
                simpa [MulAut.conjNormal_apply] using congrArg Subtype.val hyx
              rw [← hyeq]; simpa [mul_assoc] using hyV''
            rwa [← hmapM, Subgroup.isFInjector_map_mulEquiv_iff hℭ.isGroupClass ϕM, hV'M_sub]
          by_cases hFM : F ≤ M
          · have : IsSimpleGroup (G ⧸ M) :=
              isSimpleGroup_quotient_of_maximal_normal M hM_lt hM_max_prop
            have hGM_subq : IsSimpleSubquotient (G ⧸ M) (G ⧸ F) :=
              isSimpleSubquotient_of_surjective
                (f := QuotientGroup.map F M (MonoidHom.id G) hFM) fun y ↦ by
                  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M y
                  exact ⟨QuotientGroup.mk' F g, rfl⟩
            rcases (Group.isPiSolvable_iff π (G ⧸ F)).mp hquot (G ⧸ M) hGM_subq with
              hab_GM | hcompl_GM
            · let L : Subgroup G := W ⊓ D
              have hLD_max : Subgroup.IsFMaximal ℭ (L.subgroupOf D) := by
                have hsub : L.subgroupOf D = W.subgroupOf D := by
                  ext ⟨x, hxD⟩; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hxD⟩⟩
                exact hsub.symm ▸ hWD_inj.isFMaximal hℭ.isGroupClass
              have hab_GD : IsMulCommutative (G ⧸ D) := by
                refine ⟨⟨fun a b ↦ ?_⟩⟩
                obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective D a
                obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective D b
                refine QuotientGroup.eq.mpr ⟨?_, ?_⟩
                · suffices QuotientGroup.mk' M ((x * y)⁻¹ * (y * x)) = 1 by
                    rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this
                  rw [map_mul, map_inv, map_mul, map_mul, mul_comm (QuotientGroup.mk' M y)]
                  exact inv_mul_cancel _
                · suffices QuotientGroup.mk' N ((x * y)⁻¹ * (y * x)) = 1 by
                    rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this
                  rw [map_mul, map_inv, map_mul, map_mul, mul_comm (QuotientGroup.mk' N y)]
                  exact inv_mul_cancel _
              obtain ⟨_, _, _, hconj_L⟩ :=
                exists_isFMaximal_and_conj_of_isMulCommutative_quotient hℭ hsupp hquot
                  (le_inf hFW (le_inf hFM hFN)) inf_le_right hLD_max hab_GD
              obtain ⟨V', hUV', hV'_max⟩ := Subgroup.exists_le_isFMaximal hU_mem
              obtain ⟨g₁, hg₁⟩ := hconj_L V'
                ((hUD_eq_WD.symm.le.trans inf_le_left).trans hUV') hV'_max
              obtain ⟨g₂, hg₂⟩ := hconj_L V (inf_le_left.trans hWV) hV_max
              exact htransfer_inj hUV' hV'_max.mem
                ⟨g₂⁻¹ * g₁, by rw [map_mul, map_inv, mul_smul, hg₁, ← hg₂, inv_smul_smul]⟩
            · have hU_inj_G : Subgroup.IsFInjector ℭ U :=
                isFInjector_of_isPiGroup_compl_quotient hℭ hsupp M hcompl_GM hUM_le
                  (hUM_sub.symm ▸ hU_M'_inj)
              obtain ⟨g, hg⟩ := hconj_to_V U hU_inj_G
              exact (hg ▸ hU_inj_G.conj_smul hℭ.isGroupClass g).subgroupOf_of_isSubnormal
                hℭ.isGroupClass hM_norm.isSubnormal
          · have hMF_top : M ⊔ F = ⊤ :=
              (hM_max_prop (M ⊔ F) (Subgroup.sup_normal M F) le_sup_left).resolve_left
                fun heq ↦ hFM (le_sup_right.trans heq.le)
            have hMF_le_U : M ⊓ F ≤ U := by
              have hle_U := hℭ.fittingRadical_le_of_isFInjector hU_M'_inj
              rw [hℭ.fittingRadical_of_normal M] at hle_U
              exact fun x ⟨hxM, hxF⟩ ↦ ⟨⟨x, hxM⟩, hle_U hxF, rfl⟩
            have hF_norm : F.Normal := inferInstance
            have hUF_mem : ℭ ↥(U ⊔ F) :=
              mem_sup_normal_of_comm_mem hℭ hU_mem hℭ.mem_fittingRadical fun f hf u hu ↦
                hMF_le_U ⟨M.mul_mem (hM_norm.conj_mem u (hUM_le hu) f) (M.inv_mem (hUM_le hu)),
                  by simpa [mul_assoc] using F.mul_mem hf (hF_norm.conj_mem _ (F.inv_mem hf) u)⟩
            have hW_le_UF : W ≤ U ⊔ F := fun w hw ↦ by
              obtain ⟨m, hmM, f, hfF, rfl⟩ :=
                Subgroup.mem_sup_of_normal_right.mp (hMF_top ▸ Subgroup.mem_top w)
              have hmW : m ∈ W := by simpa using W.mul_mem hw (W.inv_mem (hFW hfF))
              have hmD : m ∈ D := ⟨hmM, hWN_le hmW⟩
              exact (U ⊔ F).mul_mem
                (Subgroup.mem_sup_left (hUD_eq_WD.symm.le ⟨hmW, hmD⟩).1)
                (Subgroup.mem_sup_right hfF)
            obtain ⟨V', hUF_le_V', hV'_max⟩ := Subgroup.exists_le_isFMaximal hUF_mem
            exact htransfer_inj (le_sup_left.trans hUF_le_V') hV'_max.mem
              (hV_conj_over_W V' (hW_le_UF.trans hUF_le_V') hV'_max)
      refine ⟨⟨V, hV_inj⟩, fun V₁ V₂ hV₁ hV₂ ↦ ?_⟩
      obtain ⟨g₁, hg₁⟩ := hconj_to_V V₁ hV₁
      obtain ⟨g₂, hg₂⟩ := hconj_to_V V₂ hV₂
      exact ⟨g₂⁻¹ * g₁, by rw [map_mul, map_inv, mul_smul, hg₁, ← hg₂, inv_smul_smul]⟩
    · have hW_inj : Subgroup.IsFInjector ℭ W :=
        isFInjector_of_isPiGroup_compl_quotient hℭ hsupp N hcompl_GN hWN_le
          (hWN_sub.symm ▸ hW_N_inj)
      refine ⟨⟨W, hW_inj⟩, fun V₁ V₂ hV₁ hV₂ ↦ ?_⟩
      have hV₁N := le_of_isPiGroup_compl_quotient hsupp N hcompl_GN
        (hV₁.isFMaximal hℭ.isGroupClass).mem
      have hV₂N := le_of_isPiGroup_compl_quotient hsupp N hcompl_GN
        (hV₂.isFMaximal hℭ.isGroupClass).mem
      obtain ⟨g, hg⟩ := hN_conj (V₁.subgroupOf N) (V₂.subgroupOf N)
        (hV₁.subgroupOf_of_isSubnormal hℭ.isGroupClass hN_norm.isSubnormal)
        (hV₂.subgroupOf_of_isSubnormal hℭ.isGroupClass hN_norm.isSubnormal)
      have hmap := congrArg (Subgroup.map N.subtype)
        ((Subgroup.conj_smul_subgroupOf hV₁N g).symm.trans hg)
      rw [Subgroup.map_subgroupOf_eq_of_le (Subgroup.conj_smul_le_of_le hV₁N g),
        Subgroup.map_subgroupOf_eq_of_le hV₂N] at hmap
      exact ⟨(g : G), hmap⟩

end ShemetkovGuoAux

/-- **Shemetkov–Guo Injector Theorem** (combined existence and conjugacy): let $\mathfrak{F}$ be a
nonempty Fitting class with prime support $\pi(\mathfrak{F}) \subseteq \pi$, and let $G$ be a finite
group such that $G / G_{\mathfrak{F}}$ is $\pi$-soluble. Then $G$ possesses an
$\mathfrak{F}$-injector, and any two $\mathfrak{F}$-injectors of $G$ are conjugate in $G$. -/
theorem GroupClass.IsNonemptyFittingClass.exists_isFInjector_and_conj_of_isPiSolvable_quotient
    {ℭ : GroupClass.{u}} {π : Set ℕ} (hℭ : IsNonemptyFittingClass ℭ)
    (hsupp : primeSupport ℭ ⊆ π) {G : Type u} [Group G] [Finite G]
    (hquot : Group.IsPiSolvable π (G ⧸ fittingRadical ℭ G)) :
    (∃ V : Subgroup G, Subgroup.IsFInjector ℭ V) ∧
      ∀ V₁ V₂ : Subgroup G, Subgroup.IsFInjector ℭ V₁ → Subgroup.IsFInjector ℭ V₂ →
        ∃ g : G, MulAut.conj g • V₁ = V₂ :=
  shemetkov_guo_aux hℭ hsupp (Nat.card G) G rfl hquot

/-- **Shemetkov–Guo Injector Existence Theorem**: if $\mathfrak{F}$ is a nonempty Fitting class
with $\pi(\mathfrak{F}) \subseteq \pi$ and $G$ is a finite group with $G / G_{\mathfrak{F}}$
$\pi$-soluble, then $G$ possesses an $\mathfrak{F}$-injector. -/
theorem GroupClass.IsNonemptyFittingClass.exists_isFInjector_of_isPiSolvable_quotient
    {ℭ : GroupClass.{u}} {π : Set ℕ} (hℭ : IsNonemptyFittingClass ℭ)
    (hsupp : primeSupport ℭ ⊆ π) {G : Type u} [Group G] [Finite G]
    (hquot : Group.IsPiSolvable π (G ⧸ fittingRadical ℭ G)) :
    ∃ V : Subgroup G, Subgroup.IsFInjector ℭ V :=
  (hℭ.exists_isFInjector_and_conj_of_isPiSolvable_quotient hsupp hquot).1

/-- **Shemetkov–Guo Injector Conjugacy Theorem**: if $\mathfrak{F}$ is a nonempty Fitting class
with $\pi(\mathfrak{F}) \subseteq \pi$ and $G$ is a finite group with $G / G_{\mathfrak{F}}$
$\pi$-soluble, then any two $\mathfrak{F}$-injectors of $G$ are conjugate in $G$. -/
theorem GroupClass.IsNonemptyFittingClass.isFInjector_exists_conj_eq_of_isPiSolvable_quotient
    {ℭ : GroupClass.{u}} {π : Set ℕ} (hℭ : IsNonemptyFittingClass ℭ)
    (hsupp : primeSupport ℭ ⊆ π) {G : Type u} [Group G] [Finite G]
    (hquot : Group.IsPiSolvable π (G ⧸ fittingRadical ℭ G))
    {V₁ V₂ : Subgroup G} (hV₁ : Subgroup.IsFInjector ℭ V₁) (hV₂ : Subgroup.IsFInjector ℭ V₂) :
    ∃ g : G, MulAut.conj g • V₁ = V₂ :=
  (hℭ.exists_isFInjector_and_conj_of_isPiSolvable_quotient hsupp hquot).2 V₁ V₂ hV₁ hV₂

/-- **Shemetkov–Guo Theorem at $\pi = \pi(\mathfrak{F})$**: for every nonempty Fitting class
$\mathfrak{F}$ and finite group $G$ such that $G / G_{\mathfrak{F}}$ is
$\pi(\mathfrak{F})$-soluble, $G$ possesses an $\mathfrak{F}$-injector and any two
$\mathfrak{F}$-injectors of $G$ are conjugate in $G$. -/
theorem GroupClass.IsNonemptyFittingClass.exists_isFInjector_and_conj_of_isPiSolvable_primeSupport
    {ℭ : GroupClass.{u}} (hℭ : IsNonemptyFittingClass ℭ) {G : Type u} [Group G] [Finite G]
    (hquot : Group.IsPiSolvable (primeSupport ℭ) (G ⧸ fittingRadical ℭ G)) :
    (∃ V : Subgroup G, Subgroup.IsFInjector ℭ V) ∧
      ∀ V₁ V₂ : Subgroup G, Subgroup.IsFInjector ℭ V₁ → Subgroup.IsFInjector ℭ V₂ →
        ∃ g : G, MulAut.conj g • V₁ = V₂ :=
  hℭ.exists_isFInjector_and_conj_of_isPiSolvable_quotient Set.Subset.rfl hquot

/-- Existence of $\mathfrak{F}$-injectors when $G / G_{\mathfrak{F}}$ is
$\pi(\mathfrak{F})$-soluble. -/
theorem GroupClass.IsNonemptyFittingClass.exists_isFInjector_of_isPiSolvable_primeSupport
    {ℭ : GroupClass.{u}} (hℭ : IsNonemptyFittingClass ℭ) {G : Type u} [Group G] [Finite G]
    (hquot : Group.IsPiSolvable (primeSupport ℭ) (G ⧸ fittingRadical ℭ G)) :
    ∃ V : Subgroup G, Subgroup.IsFInjector ℭ V :=
  hℭ.exists_isFInjector_of_isPiSolvable_quotient Set.Subset.rfl hquot

/-- Conjugacy of $\mathfrak{F}$-injectors when $G / G_{\mathfrak{F}}$ is
$\pi(\mathfrak{F})$-soluble. -/
theorem GroupClass.IsNonemptyFittingClass.isFInjector_exists_conj_eq_of_isPiSolvable_primeSupport
    {ℭ : GroupClass.{u}} (hℭ : IsNonemptyFittingClass ℭ) {G : Type u} [Group G] [Finite G]
    (hquot : Group.IsPiSolvable (primeSupport ℭ) (G ⧸ fittingRadical ℭ G))
    {V₁ V₂ : Subgroup G} (hV₁ : Subgroup.IsFInjector ℭ V₁) (hV₂ : Subgroup.IsFInjector ℭ V₂) :
    ∃ g : G, MulAut.conj g • V₁ = V₂ :=
  hℭ.isFInjector_exists_conj_eq_of_isPiSolvable_quotient Set.Subset.rfl hquot hV₁ hV₂

section OvergroupAux

open GroupClass

private lemma overgroup_isFInjector_aux {ℭ : GroupClass.{u}} {π : Set ℕ}
    (hℭ : IsNonemptyFittingClass ℭ) (hsupp : primeSupport ℭ ⊆ π) :
    ∀ (n : ℕ) (G : Type u) [Group G] [Finite G], Nat.card G = n →
      Group.IsPiSolvable π G →
      ∀ {V H : Subgroup G}, Subgroup.IsFInjector ℭ V → V ≤ H →
        Subgroup.IsFInjector ℭ (V.subgroupOf H) := by
  intro n
  refine Nat.strongRecOn n fun n ih G _ _ hcard hG V H hV hVH ↦ ?_
  by_cases hH_top : H = ⊤
  · subst hH_top
    have hmap : (V.subgroupOf (⊤ : Subgroup G)).map Subgroup.topEquiv.toMonoidHom = V := by
      ext x; exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, Subgroup.mem_top x⟩, hx, rfl⟩⟩
    rwa [← Subgroup.isFInjector_map_mulEquiv_iff hℭ.isGroupClass Subgroup.topEquiv, hmap]
  · have hH_lt : H < ⊤ := lt_top_iff_ne_top.mpr hH_top
    have hbot_lt : (⊥ : Subgroup G) < ⊤ := by
      obtain ⟨x, _, hxH⟩ := IsConcreteLE.exists_of_lt hH_lt
      refine lt_of_le_of_ne bot_le fun hbot ↦ hxH ?_
      exact (Subgroup.mem_bot.mp (hbot.symm ▸ Subgroup.mem_top x)) ▸ H.one_mem
    obtain ⟨N, hN_norm, _, hN_lt, hN_max, hN_simple⟩ :=
      exists_maximal_normal_ge (⊥ : Subgroup G) hbot_lt
    have : IsSimpleGroup (G ⧸ N) := hN_simple
    have hN_card : Nat.card N < n := hcard ▸ card_lt_card_of_lt_top hN_lt
    have hGN_subq : IsSimpleSubquotient (G ⧸ N) G :=
      isSimpleSubquotient_of_surjective (QuotientGroup.mk'_surjective N)
    have hVN_inj : Subgroup.IsFInjector ℭ (V.subgroupOf N) :=
      hV.subgroupOf_of_isSubnormal hℭ.isGroupClass hN_norm.isSubnormal
    let NH : Subgroup H := N.subgroupOf H
    have hNH_norm : NH.Normal := Subgroup.normal_subgroupOf
    have hW_H_inj : Subgroup.IsFInjector ℭ ((V.subgroupOf H).subgroupOf NH) := by
      have hsub_N := ih (Nat.card N) hN_card N rfl (hG.subgroup N) hVN_inj
        (show V.subgroupOf N ≤ (H ⊓ N).subgroupOf N from fun ⟨x, hxN⟩ hxV ↦ ⟨hVH hxV, hxN⟩)
      let eHN := infSubgroupOfEquiv H N
      have hmap : (((V.subgroupOf N).subgroupOf ((H ⊓ N).subgroupOf N)).map eHN.toMonoidHom) =
          (V.subgroupOf H).subgroupOf NH := by
        ext ⟨⟨x, hxH⟩, hxN⟩
        simp only [eHN, infSubgroupOfEquiv, Subgroup.mem_map, Subgroup.mem_subgroupOf]
        constructor
        · rintro ⟨⟨⟨y, _⟩, _⟩, hyV, hyx⟩
          have hy_eq : y = x := congrArg (fun z ↦ z.1.1) hyx; exact hy_eq ▸ hyV
        · exact fun hxV ↦ ⟨⟨⟨x, hxN⟩, hxH, hxN⟩, hxV, rfl⟩
      rwa [← hmap, Subgroup.isFInjector_map_mulEquiv_iff hℭ.isGroupClass eHN]
    rcases (Group.isPiSolvable_iff π G).mp hG (G ⧸ N) hGN_subq with hab_GN | hcompl_GN
    · have hHN_norm : (H ⊔ N).Normal :=
        normal_of_le_of_isMulCommutative_quotient hab_GN le_sup_right
      rcases hN_max (H ⊔ N) hHN_norm le_sup_right with hHN_eq | _
      · have hHN_le : H ≤ N := le_sup_left.trans hHN_eq.le
        have hsub := ih (Nat.card N) hN_card N rfl (hG.subgroup N) hVN_inj
          (Subgroup.subgroupOf_mono N hVH)
        let eH : ↥(H.subgroupOf N) ≃* H := Subgroup.subgroupOfEquivOfLe hHN_le
        have hmap : ((V.subgroupOf N).subgroupOf (H.subgroupOf N)).map eH.toMonoidHom =
            V.subgroupOf H := by
          ext ⟨x, hxH⟩; simp only [eH, Subgroup.mem_map, Subgroup.mem_subgroupOf]
          constructor
          · rintro ⟨⟨⟨y, _⟩, _⟩, hyV, hyx⟩
            have hy_eq : y = x := congrArg Subtype.val hyx; exact hy_eq ▸ hyV
          · exact fun hxV ↦ ⟨⟨⟨x, hHN_le hxH⟩, hxH⟩, hxV, rfl⟩
        rwa [← hmap, Subgroup.isFInjector_map_mulEquiv_iff hℭ.isGroupClass eH]
      · let VH : Subgroup H := V.subgroupOf H
        have hVH_max : Subgroup.IsFMaximal ℭ VH :=
          isFMaximal_subgroupOf_of_le hℭ.isGroupClass (hV.isFMaximal hℭ.isGroupClass) hVH
        have hH_pisolv : Group.IsPiSolvable π H := hG.subgroup H
        obtain ⟨U₀, hU₀_inj⟩ :=
          hℭ.exists_isFInjector_of_isPiSolvable_quotient hsupp (hH_pisolv.quotient _)
        obtain ⟨x, hx⟩ :=
          hℭ.isFInjector_exists_conj_eq_of_isPiSolvable_quotient hsupp
            ((hH_pisolv.subgroup NH).quotient _)
            (hU₀_inj.subgroupOf_of_isSubnormal hℭ.isGroupClass hNH_norm.isSubnormal) hW_H_inj
        let U' : Subgroup H := MulAut.conj (x : H) • U₀
        have hU'_inj : Subgroup.IsFInjector ℭ U' := hU₀_inj.conj_smul hℭ.isGroupClass (x : H)
        let WH : Subgroup H := VH ⊓ NH
        have hWH_sub : WH.subgroupOf NH = VH.subgroupOf NH := by
          ext ⟨y, hyNH⟩; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hyNH⟩⟩
        have hWH_max : Subgroup.IsFMaximal ℭ (WH.subgroupOf NH) :=
          hWH_sub.symm ▸ hW_H_inj.isFMaximal hℭ.isGroupClass
        have hWH_U' : WH ≤ U' := fun y ⟨hyVH, hyNH⟩ ↦ by
          have hy_smul : (⟨y, hyNH⟩ : NH) ∈ VH.subgroupOf NH := hyVH
          rw [← hx, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
            MulAut.conj_inv_apply] at hy_smul
          rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
          exact hy_smul
        have hab_H : IsMulCommutative (H ⧸ NH) := isMulCommutative_quotient_subgroupOf H N hab_GN
        let FH := fittingRadical ℭ H
        have hNH_FH_le_WH : NH ⊓ FH ≤ WH := by
          have hle := hℭ.fittingRadical_le_of_isFInjector hW_H_inj
          rw [hℭ.fittingRadical_of_normal NH] at hle
          intro z ⟨hzNH, hzFH⟩
          have hz' : (⟨z, hzNH⟩ : NH) ∈ FH.subgroupOf NH := hzFH
          exact ⟨hle hz', hzNH⟩
        have hcomm_WH : ∀ f ∈ FH, ∀ y ∈ VH, f * y * f⁻¹ * y⁻¹ ∈ WH := fun f hf y _ ↦ by
          refine hNH_FH_le_WH ⟨?_, ?_⟩
          · suffices QuotientGroup.mk' NH (f * y * f⁻¹ * y⁻¹) = 1 by
              rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this
            simp [mul_comm]
          · have hFH_norm : FH.Normal := inferInstance
            simpa [mul_assoc] using FH.mul_mem hf (hFH_norm.conj_mem _ (FH.inv_mem hf) y)
        have hVF_mem : ℭ ↥(VH ⊔ FH) :=
          mem_sup_normal_of_comm_mem hℭ hVH_max.mem hℭ.mem_fittingRadical
            fun f hf y hy ↦ (hcomm_WH f hf y hy).1
        have hFH_VH : FH ≤ VH := (hVH_max.eq_of_le le_sup_left hVF_mem) ▸ le_sup_right
        let L' : Subgroup H := WH ⊔ FH
        let D' : Subgroup H := L' ⊔ NH
        have hD'_norm : D'.Normal := normal_of_le_of_isMulCommutative_quotient hab_H le_sup_right
        have hL'_mem : ℭ L' :=
          mem_sup_normal_of_comm_mem hℭ
            (hℭ.of_mulEquiv (Subgroup.subgroupOfEquivOfLe inf_le_right) hWH_max.mem)
            hℭ.mem_fittingRadical fun f hf w hw ↦ hcomm_WH f hf w hw.1
        have hL'D'_max : Subgroup.IsFMaximal ℭ (L'.subgroupOf D') :=
          isFMaximal_subgroupOf_sup_normal hℭ inf_le_right hWH_max le_sup_left hL'_mem
        obtain ⟨_, _, _, hconj_H⟩ :=
          exists_isFMaximal_and_conj_of_isMulCommutative_quotient hℭ hsupp
            (hH_pisolv.quotient _) le_sup_right le_sup_left hL'D'_max
            (isMulCommutative_quotient_of_le le_sup_right hab_H)
        obtain ⟨h₁, hh₁⟩ := hconj_H U'
          (sup_le hWH_U' (hℭ.fittingRadical_le_of_isFInjector hU'_inj))
          (hU'_inj.isFMaximal hℭ.isGroupClass)
        obtain ⟨h₂, hh₂⟩ := hconj_H VH (sup_le inf_le_left hFH_VH) hVH_max
        have hconj_U' : MulAut.conj (h₂⁻¹ * h₁) • U' = VH := by
          rw [map_mul, map_inv, mul_smul, hh₁, ← hh₂, inv_smul_smul]
        change Subgroup.IsFInjector ℭ VH
        exact hconj_U' ▸ hU'_inj.conj_smul hℭ.isGroupClass (h₂⁻¹ * h₁)
    · have hVN : V ≤ N :=
        le_of_isPiGroup_compl_quotient hsupp N hcompl_GN (hV.isFMaximal hℭ.isGroupClass).mem
      have hH_compl : IsPiGroup πᶜ (H ⧸ NH) :=
        (hcompl_GN.to_subgroup (H.map (QuotientGroup.mk' N))).of_equiv
          (quotientSubgroupOfEquivMapQuotient H N).symm
      exact isFInjector_of_isPiGroup_compl_quotient hℭ hsupp NH hH_compl
        (fun ⟨x, _⟩ hxV ↦ hVN hxV) hW_H_inj

end OvergroupAux

/-- **Shemetkov–Guo Overgroup Theorem**: in a finite $\pi$-soluble group $G$ with
$\pi(\mathfrak{F}) \subseteq \pi$, if $V$ is an $\mathfrak{F}$-injector of $G$ and $V \le H \le G$,
then `V.subgroupOf H` is an $\mathfrak{F}$-injector of $H$. -/
theorem GroupClass.IsNonemptyFittingClass.isFInjector_subgroupOf_of_le_of_isPiSolvable
    {ℭ : GroupClass.{u}} {π : Set ℕ} (hℭ : IsNonemptyFittingClass ℭ)
    (hsupp : primeSupport ℭ ⊆ π) {G : Type u} [Group G] [Finite G]
    (hG : Group.IsPiSolvable π G) {V H : Subgroup G}
    (hV : Subgroup.IsFInjector ℭ V) (hVH : V ≤ H) :
    Subgroup.IsFInjector ℭ (V.subgroupOf H) :=
  overgroup_isFInjector_aux hℭ hsupp (Nat.card G) G rfl hG hV hVH

/-! ### 3. The Fischer–Gaschütz–Hartley injector theorem -/

/-- **Fischer–Gaschütz–Hartley Existence Theorem**: for every nonempty Fitting class $\mathfrak{F}$,
every finite soluble group $G$ possesses an $\mathfrak{F}$-injector. -/
theorem Group.IsSolvable.exists_isFInjector {ℭ : GroupClass.{u}}
    (hℭ : GroupClass.IsNonemptyFittingClass ℭ) {G : Type u} [Group G] [Finite G]
    [Group.IsSolvable G] :
    ∃ V : Subgroup G, Subgroup.IsFInjector ℭ V :=
  hℭ.exists_isFInjector_of_isPiSolvable_quotient (Set.subset_univ _)
    Group.IsPiSolvable.of_isSolvable

/-- **Fischer–Gaschütz–Hartley Conjugacy Theorem**: for every nonempty Fitting class
$\mathfrak{F}$, any two $\mathfrak{F}$-injectors of a finite soluble group $G$ are conjugate in
$G$. -/
theorem Subgroup.IsFInjector.exists_conj_eq_of_isSolvable {ℭ : GroupClass.{u}}
    {G : Type u} [Group G] [Finite G] [Group.IsSolvable G] {V₁ V₂ : Subgroup G}
    (hV₁ : Subgroup.IsFInjector ℭ V₁) (hV₂ : Subgroup.IsFInjector ℭ V₂)
    (hℭ : GroupClass.IsNonemptyFittingClass ℭ) :
    ∃ g : G, MulAut.conj g • V₁ = V₂ :=
  hℭ.isFInjector_exists_conj_eq_of_isPiSolvable_quotient (Set.subset_univ _)
    Group.IsPiSolvable.of_isSolvable hV₁ hV₂

/-- **Fischer–Gaschütz–Hartley Overgroup Theorem**: if $V$ is an $\mathfrak{F}$-injector of a
finite soluble group $G$ and $V \le H \le G$, then `V.subgroupOf H` is an $\mathfrak{F}$-injector
of $H$. -/
theorem Subgroup.IsFInjector.subgroupOf_of_le_of_isSolvable {ℭ : GroupClass.{u}}
    {G : Type u} [Group G] [Finite G] [Group.IsSolvable G] {V H : Subgroup G}
    (hV : Subgroup.IsFInjector ℭ V) (hℭ : GroupClass.IsNonemptyFittingClass ℭ) (hVH : V ≤ H) :
    Subgroup.IsFInjector ℭ (V.subgroupOf H) :=
  hℭ.isFInjector_subgroupOf_of_le_of_isPiSolvable (Set.subset_univ _)
    Group.IsPiSolvable.of_isSolvable hV hVH

/-! ### 4. Concrete non-soluble witness -/

namespace GroupClass

section Witness

private lemma natCard_alternatingGroup_fin_five : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  have hmul := (alternatingGroup (Fin 5)).card_mul_index
  rw [alternatingGroup.index_eq_two, Nat.card_perm, Nat.card_fin] at hmul
  have h120 : Nat.factorial 5 = 120 := by decide
  omega

/-- **Concrete non-soluble witness** for the Shemetkov–Guo theorem on
$G = A_5 \times \mathrm{Multiplicative}(\mathbb{Z}/7\mathbb{Z})$ at $\mathfrak{F} =
\mathfrak{N}_7$: $G$ is nontrivial and **not** soluble (so the Fischer–Gaschütz–Hartley theorem
does not apply), yet $G$ is $\{7\}$-soluble with $\pi(\mathfrak{N}_7) = \{7\}$, and the subgroup
$\bot \times \top$ is a nontrivial proper $\mathfrak{N}_7$-injector of $G$. -/
private theorem witness_injector_alternatingGroup_fin_five_prod_zmod_seven :
    Nontrivial (alternatingGroup (Fin 5) × Multiplicative (ZMod 7)) ∧
      ¬ Group.IsSolvable (alternatingGroup (Fin 5) × Multiplicative (ZMod 7)) ∧
      Group.IsPiSolvable ({7} : Set ℕ)
        (alternatingGroup (Fin 5) × Multiplicative (ZMod 7)) ∧
      primeSupport (pGroupClass.{0} 7) = {7} ∧
      Nontrivial ↥((⊥ : Subgroup (alternatingGroup (Fin 5))).prod
        (⊤ : Subgroup (Multiplicative (ZMod 7)))) ∧
      Subgroup.IsFInjector (pGroupClass.{0} 7)
        ((⊥ : Subgroup (alternatingGroup (Fin 5))).prod
          (⊤ : Subgroup (Multiplicative (ZMod 7)))) ∧
      ((⊥ : Subgroup (alternatingGroup (Fin 5))).prod
        (⊤ : Subgroup (Multiplicative (ZMod 7)))) < ⊤ := by
  let A5 := alternatingGroup (Fin 5)
  let C7 := Multiplicative (ZMod 7)
  let G := A5 × C7
  let V₀ : Subgroup G := (⊥ : Subgroup A5).prod ⊤
  have hp7 : Nat.Prime 7 := by decide
  have : Fact (Nat.Prime 7) := ⟨hp7⟩
  have hnot_solv : ¬ Group.IsSolvable G := fun hsolv ↦ by
    have : Group.IsSolvable G := hsolv
    have hA5_solv : Group.IsSolvable A5 :=
      Group.isSolvable_of_surjective (f := MonoidHom.fst A5 C7) fun a ↦ ⟨(a, 1), rfl⟩
    exact Group.IsNonabelianSimple.not_isSolvable hA5_solv
  have hA5_7compl : IsPiGroup ({7}ᶜ : Set ℕ) A5 := by
    refine isPiGroup_iff_prime_dvd_card.mpr fun p _ hdvd hp ↦ ?_
    rw [natCard_alternatingGroup_fin_five] at hdvd
    rw [Set.mem_singleton_iff] at hp
    subst hp; omega
  have hG_7solv : Group.IsPiSolvable ({7} : Set ℕ) G :=
    (Group.IsPiSolvable.of_isPiGroup_compl hA5_7compl).prod Group.IsPiSolvable.of_isSolvable
  have hsupp7 : primeSupport (pGroupClass.{0} 7) = {7} := primeSupport_pGroupClass hp7
  have hnt_V₀ : Nontrivial V₀ :=
    ⟨⟨(1, Multiplicative.ofAdd 0), Subgroup.mem_bot.mpr rfl, Subgroup.mem_top _⟩,
      ⟨(1, Multiplicative.ofAdd 1), Subgroup.mem_bot.mpr rfl, Subgroup.mem_top _⟩, by decide⟩
  have hV₀_lt : V₀ < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    obtain ⟨x, hx⟩ := exists_ne (1 : A5)
    have hxV₀ : (x, (1 : C7)) ∈ V₀ := htop ▸ Subgroup.mem_top _
    exact hx (Subgroup.mem_bot.mp hxV₀.1)
  have hFit7 : IsNonemptyFittingClass (pGroupClass.{0} 7) := isNonemptyFittingClass_pGroupClass 7
  obtain ⟨V, hV_inj⟩ :=
    hFit7.exists_isFInjector_of_isPiSolvable_quotient hsupp7.le (hG_7solv.quotient _)
  have hV₀_norm : V₀.Normal := Subgroup.prod_normal ⊥ ⊤
  have hV₀_mem : pGroupClass.{0} 7 V₀ := by
    rw [pGroupClass_apply]
    let eV₀ : V₀ ≃* C7 :=
      { toFun := fun z ↦ z.1.2
        invFun := fun c ↦ ⟨(1, c), Subgroup.mem_bot.mpr rfl, Subgroup.mem_top c⟩
        left_inv := fun ⟨⟨a, c⟩, ha, _⟩ ↦ by have ha1 : a = 1 := ha; subst ha1; rfl
        right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
    have hcard : Nat.card V₀ = 7 ^ 1 := by
      rw [pow_one, Nat.card_congr eV₀.toEquiv, Nat.card_eq_fintype_card]; decide
    exact IsPGroup.of_card hcard
  have hV₀_le_V : V₀ ≤ V :=
    (le_fittingRadical_of_normal V₀ hV₀_mem).trans (hFit7.fittingRadical_le_of_isFInjector hV_inj)
  have hquot_compl : IsPiGroup ({7}ᶜ : Set ℕ) (G ⧸ V₀) := by
    let φ : G →* A5 := MonoidHom.fst A5 C7
    have hker : φ.ker = V₀ := by
      ext ⟨a, c⟩; change a = 1 ↔ a ∈ (⊥ : Subgroup A5) ∧ c ∈ (⊤ : Subgroup C7); simp
    exact hA5_7compl.of_equiv ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ fun a ↦ ⟨(a, 1), rfl⟩)).symm
  have hV_eq : V = V₀ := le_antisymm
    (le_of_isPiGroup_compl_quotient hsupp7.le V₀ hquot_compl
      (hV_inj.isFMaximal hFit7.isGroupClass).mem) hV₀_le_V
  have hV₀_inj : Subgroup.IsFInjector (pGroupClass.{0} 7) V₀ := hV_eq ▸ hV_inj
  exact ⟨inferInstance, hnot_solv, hG_7solv, hsupp7, hnt_V₀, hV₀_inj, hV₀_lt⟩

end Witness

end GroupClass

end PaperLib
