module

public import PaperLib.GroupTheory.Finite.FittingClass.PiConstraint

import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow
import TauCeti.GroupTheory.Index.Basic
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Hall $\pi$-Injectors and the Iranzo–Torres Theorem

This module characterizes $\mathfrak{E}_\pi$-injectors and $\mathfrak{N}_p$-injectors in finite
groups via Hall $\pi$-subgroups and Sylow $p$-subgroups, proves the Iranzo–Torres theorem
characterizing $\mathfrak{N}^{\{p\}}$-injectors ($p$-nilpotent injectors) in finite $p$-soluble
groups both as joins $O_{p'}(G) P$ ($P \in \mathrm{Syl}_p(G)$) and as $\mathfrak{N}^{\{p\}}$-maximal
subgroups containing the $\mathfrak{N}^{\{p\}}$-radical $G_{\mathfrak{N}^{\{p\}}} = O_{p', p}(G)$,
and includes a private nontrivial sharpness witness on $\mathrm{Sym}(3)$ separating
$\mathfrak{N}$-maximality from being an $\mathfrak{N}$-injector. Proofs rely strictly on standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- **Sylow $p$-injectors and Hall $\pi$-injectors**:
  `PaperLib.Subgroup.IsHallPiSubgroup.subgroupOf_of_normal`,
  `PaperLib.Subgroup.IsHallPiSubgroup.subgroupOf_of_isSubnormal`,
  `PaperLib.Subgroup.IsHallPiSubgroup.isFMaximal_piGroupClass`,
  `PaperLib.Subgroup.IsHallPiSubgroup.isFInjector_piGroupClass`,
  `PaperLib.Group.SatisfiesPiSylow.isFInjector_piGroupClass_iff_isHallPiSubgroup`,
  `PaperLib.Group.IsPiSolvable.isFInjector_piGroupClass_iff_isHallPiSubgroup`,
  `PaperLib.Subgroup.isFInjector_pGroupClass_iff_exists_sylow`.
- **Iranzo–Torres characterization of $p$-nilpotent injectors in $p$-soluble groups**:
  `PaperLib.GroupClass.isQuotientClosed_locallyPiNilpotentClass`,
  `PaperLib.GroupClass.fittingRadical_locallyPiNilpotentClass_singleton_eq_upperPSeries_two`,
  `PaperLib.GroupClass.fittingRadical_locallyPiNilpotentClass_singleton_of_piCore_eq_bot`,
  `PaperLib.Group.IsPSolvable.piCore_compl_eq_bot_of_pCore_le_of_isPNilpotent`,
  `PaperLib.Group.IsPSolvable.isPGroup_of_pCore_le_of_isPNilpotent`,
  `PaperLib.Group.IsPSolvable.isFInjector_locallyPiNilpotent_singleton_iff_exists_sylow`,
  `PaperLib.Group.IsPSolvable.isFInjector_locallyPiNilpotent_singleton_iff`,
  `PaperLib.Group.IsPSolvable.exists_isFInjector_locallyPiNilpotent_singleton`,
  `PaperLib.Group.IsPSolvable.isFInjector_locallyPiNilpotent_singleton_exists_conj_eq`.

## References

- K. Doerk and T. Hawkes, *Finite Soluble Groups*, De Gruyter Expositions in Mathematics 4,
  Walter de Gruyter, Berlin, 1992. doi:10.1515/9783110870138.
- A. Ballester-Bolinches and L. M. Ezquerro, *Classes of Finite Groups*, Mathematics and Its
  Applications 584, Springer, Dordrecht, 2006. doi:10.1007/1-4020-4719-3.
- M. J. Iranzo and M. Torres, *The $p^*$-injectors of a finite group*, Rendiconti del Seminario
  Matematico della Università di Padova 83 (1990), 175–178.
-/

public section

open scoped IsMulCommutative Pointwise

universe u

namespace PaperLib

open _root_.Group

/-! ### 1. Sylow $p$-injectors and Hall $\pi$-injectors -/

section SylowAndHallInjectors

private lemma eq_one_of_forall_prime_not_dvd {m : ℕ} (h : ∀ p : ℕ, p.Prime → ¬ p ∣ m) :
    m = 1 := by
  by_contra hm1
  exact h m.minFac (Nat.minFac_prime hm1) (Nat.minFac_dvd m)

/-- Intersecting a Hall $\pi$-subgroup $H \le G$ with a normal subgroup $N \trianglelefteq G$
yields a Hall $\pi$-subgroup `H.subgroupOf N` of $N$. -/
theorem Subgroup.IsHallPiSubgroup.subgroupOf_of_normal {π : Set ℕ} {G : Type u} [Group G]
    {H N : Subgroup G} [N.Normal] (hH : H.IsHallPiSubgroup π) :
    (H.subgroupOf N).IsHallPiSubgroup π := by
  have hmap_le : (H.subgroupOf N).map N.subtype ≤ H := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hsub_pi : IsPiGroup π (H.subgroupOf N) :=
    (hH.isPiGroup.to_le hmap_le).of_equiv
      ((H.subgroupOf N).equivMapOfInjective N.subtype N.subtype_injective).symm
  have hrel_eq : H.relIndex (H ⊔ N) = (H.subgroupOf N).index :=
    Subgroup.relIndex_sup_of_le_normalizer Subgroup.le_normalizer_of_normal
  have hmul : H.relIndex (H ⊔ N) * (H ⊔ N).index = H.index :=
    Subgroup.relIndex_mul_index le_sup_left
  have hdvd_idx : (H.subgroupOf N).index ∣ H.index :=
    ⟨(H ⊔ N).index, by rw [← hmul, hrel_eq]⟩
  refine Subgroup.isHallPiSubgroup_iff.mpr ⟨hsub_pi, ?_, ?_⟩
  · intro hzero
    rcases hdvd_idx with ⟨k, hk⟩
    rw [hzero, zero_mul] at hk
    exact hH.index_ne_zero hk
  · intro p hp hpπ hdvd
    exact hH.not_dvd_index hp hpπ (hdvd.trans hdvd_idx)

/-- Intersecting a Hall $\pi$-subgroup $H \le G$ with any subnormal subgroup
$K \trianglelefteq\trianglelefteq G$ yields a Hall $\pi$-subgroup `H.subgroupOf K` of $K$. -/
theorem Subgroup.IsHallPiSubgroup.subgroupOf_of_isSubnormal {π : Set ℕ} {G : Type u} [Group G]
    {H K : Subgroup G} (hH : H.IsHallPiSubgroup π) (hK : K.IsSubnormal) :
    (H.subgroupOf K).IsHallPiSubgroup π := by
  induction hK with
  | top =>
    have hmap : (H.subgroupOf (⊤ : Subgroup G)).map Subgroup.topEquiv.toMonoidHom = H := by
      ext x
      exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, Subgroup.mem_top x⟩, hx, rfl⟩⟩
    rwa [← Subgroup.isHallPiSubgroup_map_mulEquiv_iff Subgroup.topEquiv, hmap]
  | step A B hAB _ hAnorm ih =>
    have : (A.subgroupOf B).Normal := hAnorm
    have hsub : ((H.subgroupOf B).subgroupOf (A.subgroupOf B)).IsHallPiSubgroup π :=
      Subgroup.IsHallPiSubgroup.subgroupOf_of_normal ih
    let e : ↥(A.subgroupOf B) ≃* A := Subgroup.subgroupOfEquivOfLe hAB
    have hmap : ((H.subgroupOf B).subgroupOf (A.subgroupOf B)).map e.toMonoidHom =
        H.subgroupOf A := by
      ext ⟨a, haA⟩
      simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
      refine ⟨?_, fun haH ↦ ⟨⟨⟨a, hAB haA⟩, haA⟩, haH, rfl⟩⟩
      rintro ⟨⟨⟨x, _⟩, _⟩, hxH, hxa⟩
      have hxa' : x = a := congrArg (fun z : A ↦ (z : G)) hxa
      exact hxa' ▸ hxH
    rwa [← hmap, Subgroup.isHallPiSubgroup_map_mulEquiv_iff e]

/-- Every Hall $\pi$-subgroup of a finite group $G$ is $\mathfrak{E}_\pi$-maximal in $G$. -/
theorem Subgroup.IsHallPiSubgroup.isFMaximal_piGroupClass {π : Set ℕ} {G : Type u} [Group G]
    [Finite G] {H : Subgroup G} (hH : H.IsHallPiSubgroup π) :
    Subgroup.IsFMaximal (GroupClass.piGroupClass.{u} π) H := by
  rw [Subgroup.isFMaximal_iff]
  refine ⟨(GroupClass.piGroupClass_apply π H).mpr hH.isPiGroup, fun W hHW hW ↦ ?_⟩
  have hW_pi : IsPiGroup π W := (GroupClass.piGroupClass_apply π W).mp hW
  have hHW_hall : (H.subgroupOf W).IsHallPiSubgroup π := hH.subgroupOf hHW
  have hrel1 : H.relIndex W = 1 := by
    refine eq_one_of_forall_prime_not_dvd fun p hp hdvd ↦ ?_
    have hdvdW : p ∣ Nat.card W :=
      hdvd.trans ⟨Nat.card (H.subgroupOf W), by
        rw [mul_comm]
        exact (Subgroup.card_mul_index (H.subgroupOf W)).symm⟩
    have hpπ : p ∈ π := (isPiGroup_iff_prime_dvd_card.mp hW_pi) p hp hdvdW
    exact hHW_hall.not_dvd_index hp hpπ hdvd
  exact le_antisymm (Subgroup.relIndex_eq_one.mp hrel1) hHW

/-- Every Hall $\pi$-subgroup of a finite group $G$ is an $\mathfrak{E}_\pi$-injector of $G$. -/
theorem Subgroup.IsHallPiSubgroup.isFInjector_piGroupClass {π : Set ℕ} {G : Type u} [Group G]
    [Finite G] {H : Subgroup G} (hH : H.IsHallPiSubgroup π) :
    Subgroup.IsFInjector (GroupClass.piGroupClass.{u} π) H :=
  Subgroup.isFInjector_iff.mpr fun _ hK ↦
    Subgroup.IsHallPiSubgroup.isFMaximal_piGroupClass
      (Subgroup.IsHallPiSubgroup.subgroupOf_of_isSubnormal hH hK)

/-- In a finite group $G$ satisfying the $\pi$-Sylow property ($D_\pi$), the
$\mathfrak{E}_\pi$-injectors of $G$ are precisely the Hall $\pi$-subgroups of $G$. -/
theorem Group.SatisfiesPiSylow.isFInjector_piGroupClass_iff_isHallPiSubgroup {π : Set ℕ}
    {G : Type u} [Group G] [Finite G] (hD : Group.SatisfiesPiSylow π G) {H : Subgroup G} :
    Subgroup.IsFInjector (GroupClass.piGroupClass.{u} π) H ↔ H.IsHallPiSubgroup π := by
  refine ⟨fun hInj ↦ ?_, Subgroup.IsHallPiSubgroup.isFInjector_piGroupClass⟩
  have hMax : Subgroup.IsFMaximal (GroupClass.piGroupClass.{u} π) H :=
    hInj.isFMaximal (GroupClass.isNonemptyFittingClass_piGroupClass π).isGroupClass
  have hH_pi : IsPiGroup π H := (GroupClass.piGroupClass_apply π H).mp hMax.mem
  obtain ⟨M, hM_hall, hHM⟩ := hD.exists_le_isHallPiSubgroup hH_pi
  have hMH : M = H :=
    hMax.eq_of_le hHM ((GroupClass.piGroupClass_apply π M).mpr hM_hall.isPiGroup)
  exact hMH ▸ hM_hall

/-- In a finite $\pi$-soluble group $G$, a subgroup $H \le G$ is an $\mathfrak{E}_\pi$-injector of
$G$ if and only if $H$ is a Hall $\pi$-subgroup of $G$. -/
theorem Group.IsPiSolvable.isFInjector_piGroupClass_iff_isHallPiSubgroup {π : Set ℕ}
    {G : Type u} [Group G] [Finite G] (hG : Group.IsPiSolvable π G) {H : Subgroup G} :
    Subgroup.IsFInjector (GroupClass.piGroupClass.{u} π) H ↔ H.IsHallPiSubgroup π :=
  Group.SatisfiesPiSylow.isFInjector_piGroupClass_iff_isHallPiSubgroup hG.satisfiesPiSylow

/-- For any prime $p$ and finite group $G$, the $\mathfrak{N}_p$-injectors of $G$ are precisely the
Sylow $p$-subgroups of $G$. -/
theorem Subgroup.isFInjector_pGroupClass_iff_exists_sylow {p : ℕ} {G : Type u} [Group G]
    [Finite G] (hp : p.Prime) {P : Subgroup G} :
    Subgroup.IsFInjector (GroupClass.pGroupClass.{u} p) P ↔
      ∃ S : Sylow p G, (S : Subgroup G) = P := by
  have : Fact p.Prime := ⟨hp⟩
  rw [GroupClass.pGroupClass_eq_piGroupClass hp,
    Group.SatisfiesPiSylow.isFInjector_piGroupClass_iff_isHallPiSubgroup
      (Group.satisfiesPiSylow_singleton p),
    Subgroup.isHallPiSubgroup_singleton_iff]

end SylowAndHallInjectors

/-! ### 2. Iranzo–Torres characterization of $p$-nilpotent injectors in $p$-soluble groups -/

section IranzoTorres

private noncomputable def subgroupQuotientMkMulEquiv {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (U : Subgroup G) :
    (U ⧸ N.subgroupOf U) ≃* U.map (QuotientGroup.mk' N) := by
  let q := QuotientGroup.mk' N
  let ψ : U →* U.map q := (q.comp U.subtype).codRestrict (U.map q) fun x ↦
    Subgroup.mem_map_of_mem q x.2
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨_, x, hxU, rfl⟩
    exact ⟨⟨x, hxU⟩, rfl⟩
  have hψ_ker : ψ.ker = N.subgroupOf U := by
    ext x
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    exact QuotientGroup.eq_one_iff (N := N) (x : G)
  exact (QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)

private noncomputable def comapQuotientMkMulEquiv {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (Q : Subgroup (G ⧸ N)) :
    (↥(Q.comap (QuotientGroup.mk' N)) ⧸ N.subgroupOf (Q.comap (QuotientGroup.mk' N))) ≃* Q :=
  (subgroupQuotientMkMulEquiv N (Q.comap (QuotientGroup.mk' N))).trans
    (MulEquiv.subgroupCongr
      (Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) Q))

private lemma piCore_singleton_eq_pCore {p : ℕ} {G : Type*} [Group G] (hp : p.Prime) :
    Subgroup.piCore {p} G = Subgroup.pCore p G := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Subgroup.piCore_def, Subgroup.pCore_def]
  congr 1
  ext N
  simp only [Set.mem_ofPred_eq, isPiGroup_singleton_iff_isPGroup]

private lemma locallyPiNilpotent_singleton_iff_isPNilpotent {p : ℕ} {H : Type u} [Group H]
    (hp : p.Prime) :
    GroupClass.locallyPiNilpotentClass.{u} {p} H ↔ Group.IsPNilpotent p H :=
  (GroupClass.locallyPiNilpotentClass_apply {p} H).trans
    (Group.isLocallyPiNilpotent_singleton_iff hp)

private lemma isPNilpotent_of_isPGroup {p : ℕ} {H : Type*} [Group H] (hH : IsPGroup p H) :
    Group.IsPNilpotent p H :=
  Group.isPNilpotent_iff_isPGroup_quotient_piCore.mpr
    (hH.to_quotient (Subgroup.piCore ({p}ᶜ : Set ℕ) H))

private lemma isPNilpotent_of_normal_isPiGroup_compl {p : ℕ} {U : Type*} [Group U] [Finite U]
    (M : Subgroup U) [M.Normal] (hM : IsPiGroup ({p}ᶜ : Set ℕ) M)
    (hQ : Group.IsPNilpotent p (U ⧸ M)) : Group.IsPNilpotent p U := by
  let qM := QuotientGroup.mk' M
  let Q := Subgroup.piCore ({p}ᶜ : Set ℕ) (U ⧸ M)
  let L : Subgroup U := Q.comap qM
  have hL_pi : IsPiGroup ({p}ᶜ : Set ℕ) L :=
    (Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) (U ⧸ M)).comap_of_ker_isPiGroup qM
      (by rwa [QuotientGroup.ker_mk'])
  have hL_le : L ≤ Subgroup.piCore ({p}ᶜ : Set ℕ) U := Subgroup.le_piCore_of_isPiGroup hL_pi
  let φ : U →* (U ⧸ M) ⧸ Q := (QuotientGroup.mk' Q).comp qM
  have hφ_surj : Function.Surjective φ :=
    (QuotientGroup.mk'_surjective Q).comp (QuotientGroup.mk'_surjective M)
  have hφ_ker : φ.ker = L := by
    ext x
    simp only [φ, L, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.mem_comap]
    exact QuotientGroup.eq_one_iff (N := Q) (qM x)
  let eL : (U ⧸ L) ≃* ((U ⧸ M) ⧸ Q) :=
    (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
  have hUL_p : IsPGroup p (U ⧸ L) :=
    (Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hQ).of_equiv eL.symm
  let πL : U ⧸ L →* U ⧸ Subgroup.piCore ({p}ᶜ : Set ℕ) U :=
    QuotientGroup.lift L (QuotientGroup.mk' (Subgroup.piCore ({p}ᶜ : Set ℕ) U))
      fun x hx ↦ (QuotientGroup.eq_one_iff x).mpr (hL_le hx)
  have hπL_surj : Function.Surjective πL := fun y ↦ by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ y
    exact ⟨QuotientGroup.mk' L u, rfl⟩
  exact Group.isPNilpotent_iff_isPGroup_quotient_piCore.mpr (hUL_p.of_surjective πL hπL_surj)

private lemma ext_piCore_compl_locallyPiNilpotent_singleton {p : ℕ} {G : Type u} [Group G]
    [Finite G] (hp : p.Prime) :
    ∀ (U : Type u) [Group U] [Finite U] (M : Subgroup U) [M.Normal],
      (∃ K : Subgroup (Subgroup.piCore ({p}ᶜ : Set ℕ) G), Nonempty (M ≃* K)) →
        GroupClass.locallyPiNilpotentClass.{u} {p} (U ⧸ M) →
        GroupClass.locallyPiNilpotentClass.{u} {p} U := by
  rintro U _ _ M _ ⟨K, ⟨eMK⟩⟩ hQU
  have hM_pi : IsPiGroup ({p}ᶜ : Set ℕ) M :=
    ((Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) G).to_subgroup K).of_equiv eMK.symm
  exact (locallyPiNilpotent_singleton_iff_isPNilpotent hp).mpr
    (isPNilpotent_of_normal_isPiGroup_compl M hM_pi
      ((locallyPiNilpotent_singleton_iff_isPNilpotent hp).mp hQU))

/-- For every $\pi \subseteq \mathbb{N}$, the Fitting class $\mathfrak{N}^\pi$
(`GroupClass.locallyPiNilpotentClass π`) is quotient-closed. -/
theorem GroupClass.isQuotientClosed_locallyPiNilpotentClass (π : Set ℕ) :
    IsQuotientClosed (GroupClass.locallyPiNilpotentClass.{u} π) :=
  isQuotientClosed_iff.mpr fun G _ N _ hG ↦
    (GroupClass.locallyPiNilpotentClass_apply π (G ⧸ N)).mpr
      (Group.IsLocallyPiNilpotent.quotient
        ((GroupClass.locallyPiNilpotentClass_apply π G).mp hG) N)

/-- For a prime $p$ and finite group $G$, the $\mathfrak{N}^{\{p\}}$-radical of $G$ equals the
second term $O_{p', p}(G)$ (`Subgroup.upperPSeries p G 2`) of the upper $p$-series of $G$. -/
theorem GroupClass.fittingRadical_locallyPiNilpotentClass_singleton_eq_upperPSeries_two
    {p : ℕ} {G : Type u} [Group G] [Finite G] (hp : p.Prime) :
    GroupClass.fittingRadical (GroupClass.locallyPiNilpotentClass.{u} {p}) G =
      Subgroup.upperPSeries p G 2 := by
  let N := Subgroup.piCore ({p}ᶜ : Set ℕ) G
  let U := Subgroup.upperPSeries p G 2
  apply le_antisymm
  · rw [GroupClass.fittingRadical_le_iff]
    intro M _ hM
    have hM_pnil : Group.IsPNilpotent p M :=
      (locallyPiNilpotent_singleton_iff_isPNilpotent hp).mp hM
    have hK_eq : Subgroup.piCore ({p}ᶜ : Set ℕ) M = N.subgroupOf M := by
      rw [← GroupClass.fittingRadical_piGroupClass_eq_piCore,
        (GroupClass.isNonemptyFittingClass_piGroupClass ({p}ᶜ : Set ℕ)).fittingRadical_of_normal M,
        GroupClass.fittingRadical_piGroupClass_eq_piCore]
    have hMQ_p : IsPGroup p (M ⧸ N.subgroupOf M) :=
      (Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hM_pnil).of_equiv
        (QuotientGroup.quotientMulEquivOfEq hK_eq)
    exact Subgroup.le_upperPSeries_two_iff_of_normal.mpr
      (hMQ_p.of_equiv (subgroupQuotientMkMulEquiv N M))
  · have hmap_le : (N.subgroupOf U).map U.subtype ≤ N := by
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    have hNU_pi : IsPiGroup ({p}ᶜ : Set ℕ) (N.subgroupOf U) :=
      ((Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) G).to_le hmap_le).of_equiv
        ((N.subgroupOf U).equivMapOfInjective U.subtype U.subtype_injective).symm
    have hNU_le : N.subgroupOf U ≤ Subgroup.piCore ({p}ᶜ : Set ℕ) U :=
      Subgroup.le_piCore_of_isPiGroup hNU_pi
    have hUQ_p : IsPGroup p (U ⧸ N.subgroupOf U) :=
      Subgroup.isPGroup_upperPSeries_two_quotient_piCore p G
    let πU : U ⧸ N.subgroupOf U →* U ⧸ Subgroup.piCore ({p}ᶜ : Set ℕ) U :=
      QuotientGroup.lift (N.subgroupOf U) (QuotientGroup.mk' (Subgroup.piCore ({p}ᶜ : Set ℕ) U))
        fun x hx ↦ (QuotientGroup.eq_one_iff x).mpr (hNU_le hx)
    have hπU_surj : Function.Surjective πU := fun y ↦ by
      obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ y
      exact ⟨QuotientGroup.mk' (N.subgroupOf U) u, rfl⟩
    have hU_p : IsPGroup p (U ⧸ Subgroup.piCore ({p}ᶜ : Set ℕ) U) :=
      hUQ_p.of_surjective πU hπU_surj
    exact GroupClass.le_fittingRadical_of_normal U
      ((locallyPiNilpotent_singleton_iff_isPNilpotent hp).mpr
        (Group.isPNilpotent_iff_isPGroup_quotient_piCore.mpr hU_p))

/-- When $O_{p'}(G) = \bot$ in a finite group $G$ ($p$ prime), the $\mathfrak{N}^{\{p\}}$-radical
of $G$ equals $O_p(G)$. -/
theorem GroupClass.fittingRadical_locallyPiNilpotentClass_singleton_of_piCore_eq_bot
    {p : ℕ} {G : Type u} [Group G] [Finite G] (hp : p.Prime)
    (hbot : Subgroup.piCore ({p}ᶜ : Set ℕ) G = ⊥) :
    GroupClass.fittingRadical (GroupClass.locallyPiNilpotentClass.{u} {p}) G =
      Subgroup.pCore p G := by
  have : Fact p.Prime := ⟨hp⟩
  rw [GroupClass.fittingRadical_locallyPiNilpotentClass_of_piCore_eq_bot hbot,
    piCore_singleton_eq_pCore hp, inf_eq_right]
  exact Subgroup.pCore_le_fittingSubgroup

/-- In a finite $p$-soluble group $G$ with $O_{p'}(G) = \bot$, every $p$-nilpotent subgroup
$X \le G$ containing $O_p(G)$ satisfies $O_{p'}(X) = \bot$. -/
theorem Group.IsPSolvable.piCore_compl_eq_bot_of_pCore_le_of_isPNilpotent
    {p : ℕ} {G : Type u} [Group G] [Finite G] (hG : Group.IsPSolvable p G) (hp : p.Prime)
    (hbot : Subgroup.piCore ({p}ᶜ : Set ℕ) G = ⊥) {X : Subgroup G}
    (hOX : Subgroup.pCore p G ≤ X) (hX : Group.IsPNilpotent p X) :
    Subgroup.piCore ({p}ᶜ : Set ℕ) X = ⊥ := by
  have _ : Group.IsPNilpotent p X := hX
  have : Fact p.Prime := ⟨hp⟩
  let O := Subgroup.pCore p G
  let OX : Subgroup X := O.subgroupOf X
  let K : Subgroup X := Subgroup.piCore ({p}ᶜ : Set ℕ) X
  have hOX_norm : OX.Normal := Subgroup.normal_subgroupOf
  have hOX_pi : IsPiGroup {p} OX :=
    isPiGroup_singleton_iff_isPGroup.mpr
      ((Subgroup.isPGroup_pCore p G).of_equiv (Subgroup.subgroupOfEquivOfLe hOX).symm)
  have hK_pi : IsPiGroup ({p}ᶜ : Set ℕ) K := Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) X
  have hdisj : OX ⊓ K = ⊥ :=
    disjoint_iff.mp (IsPiGroup.disjoint_of_disjoint disjoint_compl_right hOX_pi hK_pi)
  have hK_cent : K.map X.subtype ≤ Subgroup.centralizer (O : Set G) := by
    rintro _ ⟨k, hkK, rfl⟩
    rw [Subgroup.mem_centralizer_iff]
    intro a haO
    let a' : X := ⟨a, hOX haO⟩
    have ha'OX : a' ∈ OX := haO
    have hc_OX : a' * k * a'⁻¹ * k⁻¹ ∈ OX := by
      have hconj : k * a'⁻¹ * k⁻¹ ∈ OX := hOX_norm.conj_mem a'⁻¹ (OX.inv_mem ha'OX) k
      simpa [mul_assoc] using OX.mul_mem ha'OX hconj
    have hc_K : a' * k * a'⁻¹ * k⁻¹ ∈ K :=
      K.mul_mem ((inferInstance : K.Normal).conj_mem k hkK a') (K.inv_mem hkK)
    have hc_one : a' * k * a'⁻¹ * k⁻¹ = 1 :=
      Subgroup.mem_bot.mp (hdisj ▸ Subgroup.mem_inf.mpr ⟨hc_OX, hc_K⟩)
    have hak : a' * k = k * a' := by
      calc
        a' * k = (a' * k * a'⁻¹ * k⁻¹) * (k * a') := by group
        _ = k * a' := by rw [hc_one, one_mul]
    exact congrArg Subtype.val hak
  have hG_pi : Group.IsPiSolvable {p} G := (Group.isPiSolvable_singleton_iff hp).mpr hG
  have hcent_le : Subgroup.centralizer (O : Set G) ≤ O := by
    simpa only [O, piCore_singleton_eq_pCore hp] using
      hG_pi.centralizer_piCore_le_of_compl_eq_bot hbot
  have hKO : K.map X.subtype ≤ O := hK_cent.trans hcent_le
  have hKmap_p : IsPiGroup {p} (K.map X.subtype) :=
    (isPiGroup_singleton_iff_isPGroup.mpr (Subgroup.isPGroup_pCore p G)).to_le hKO
  have hKmap_compl : IsPiGroup ({p}ᶜ : Set ℕ) (K.map X.subtype) := hK_pi.map X.subtype
  have hsub_map : Subsingleton (K.map X.subtype) :=
    IsPiGroup.subsingleton_of_disjoint disjoint_compl_right hKmap_p hKmap_compl
  have hsub_K : Subsingleton K :=
    (K.equivMapOfInjective X.subtype X.subtype_injective).toEquiv.subsingleton_congr.mpr hsub_map
  exact Subgroup.eq_bot_of_subsingleton K

/-- In a finite $p$-soluble group $G$ with $O_{p'}(G) = \bot$, every $p$-nilpotent subgroup
$X \le G$ containing $O_p(G)$ is a $p$-group. -/
theorem Group.IsPSolvable.isPGroup_of_pCore_le_of_isPNilpotent
    {p : ℕ} {G : Type u} [Group G] [Finite G] (hG : Group.IsPSolvable p G) (hp : p.Prime)
    (hbot : Subgroup.piCore ({p}ᶜ : Set ℕ) G = ⊥) {X : Subgroup G}
    (hOX : Subgroup.pCore p G ≤ X) (hX : Group.IsPNilpotent p X) :
    IsPGroup p X := by
  have hKbot : Subgroup.piCore ({p}ᶜ : Set ℕ) X = ⊥ :=
    Group.IsPSolvable.piCore_compl_eq_bot_of_pCore_le_of_isPNilpotent hG hp hbot hOX hX
  have hQ : IsPGroup p (X ⧸ Subgroup.piCore ({p}ᶜ : Set ℕ) X) :=
    Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hX
  exact hQ.of_equiv
    ((QuotientGroup.quotientMulEquivOfEq hKbot).trans QuotientGroup.quotientBot)

private lemma isFInjector_locallyPiNilpotent_singleton_of_piCore_eq_bot_of_sylow
    {p : ℕ} {G : Type u} [Group G] [Finite G] (hG : Group.IsPSolvable p G) (hp : p.Prime)
    (hbot : Subgroup.piCore ({p}ᶜ : Set ℕ) G = ⊥) (S : Sylow p G) :
    Subgroup.IsFInjector (GroupClass.locallyPiNilpotentClass.{u} {p}) (S : Subgroup G) := by
  have hS_inj : Subgroup.IsFInjector (GroupClass.pGroupClass.{u} p) (S : Subgroup G) :=
    (Subgroup.isFInjector_pGroupClass_iff_exists_sylow hp).mpr ⟨S, rfl⟩
  rw [Subgroup.isFInjector_iff]
  intro K hKsub
  have hSK_pmax : Subgroup.IsFMaximal (GroupClass.pGroupClass.{u} p)
      ((S : Subgroup G).subgroupOf K) :=
    hS_inj.isFMaximal_subgroupOf hKsub
  have hSK_p : IsPGroup p ((S : Subgroup G).subgroupOf K) :=
    (GroupClass.pGroupClass_apply p _).mp hSK_pmax.mem
  obtain ⟨SK, hSK_le⟩ := hSK_p.exists_le_sylow
  have hSK_eq : (SK : Subgroup K) = (S : Subgroup G).subgroupOf K :=
    hSK_pmax.eq_of_le hSK_le ((GroupClass.pGroupClass_apply p _).mpr SK.isPGroup)
  have hK_bot : Subgroup.piCore ({p}ᶜ : Set ℕ) K = ⊥ := by
    rw [← GroupClass.fittingRadical_piGroupClass_eq_piCore,
      (GroupClass.isNonemptyFittingClass_piGroupClass
        ({p}ᶜ : Set ℕ)).fittingRadical_of_isSubnormal hKsub,
      GroupClass.fittingRadical_piGroupClass_eq_piCore, hbot]
    ext x
    simp
  have hOK_le : Subgroup.pCore p K ≤ (S : Subgroup G).subgroupOf K := by
    rw [Subgroup.pCore_eq_normalCore_sylow SK, hSK_eq]
    exact Subgroup.normalCore_le _
  rw [Subgroup.isFMaximal_iff]
  refine ⟨(locallyPiNilpotent_singleton_iff_isPNilpotent hp).mpr (isPNilpotent_of_isPGroup hSK_p),
    fun W hW_le hW_mem ↦ ?_⟩
  have hW_pnil : Group.IsPNilpotent p W :=
    (locallyPiNilpotent_singleton_iff_isPNilpotent hp).mp hW_mem
  have hW_p : IsPGroup p W :=
    Group.IsPSolvable.isPGroup_of_pCore_le_of_isPNilpotent (hG.subgroup K) hp hK_bot
      (hOK_le.trans hW_le) hW_pnil
  exact hSK_pmax.eq_of_le hW_le ((GroupClass.pGroupClass_apply p W).mpr hW_p)

private lemma isFMaximal_and_rad_le_imp_exists_sylow_of_piCore_eq_bot
    {p : ℕ} {G : Type u} [Group G] [Finite G] (hG : Group.IsPSolvable p G) (hp : p.Prime)
    (hbot : Subgroup.piCore ({p}ᶜ : Set ℕ) G = ⊥) {U : Subgroup G}
    (hmax : Subgroup.IsFMaximal (GroupClass.locallyPiNilpotentClass.{u} {p}) U)
    (hrad : GroupClass.fittingRadical (GroupClass.locallyPiNilpotentClass.{u} {p}) G ≤ U) :
    ∃ S : Sylow p G, (S : Subgroup G) = U := by
  have hOU : Subgroup.pCore p G ≤ U := by
    rwa [← GroupClass.fittingRadical_locallyPiNilpotentClass_singleton_of_piCore_eq_bot hp hbot]
  have hU_pnil : Group.IsPNilpotent p U :=
    (locallyPiNilpotent_singleton_iff_isPNilpotent hp).mp hmax.mem
  have hU_p : IsPGroup p U :=
    Group.IsPSolvable.isPGroup_of_pCore_le_of_isPNilpotent hG hp hbot hOU hU_pnil
  obtain ⟨S, hUS⟩ := hU_p.exists_le_sylow
  refine ⟨S, hmax.eq_of_le hUS ?_⟩
  exact (locallyPiNilpotent_singleton_iff_isPNilpotent hp).mpr
    (isPNilpotent_of_isPGroup S.isPGroup)

/-- **Explicit Sylow formula for $p$-nilpotent injectors**: in a finite $p$-soluble group $G$
($p$ prime), a subgroup $V \le G$ is an $\mathfrak{N}^{\{p\}}$-injector of $G$ if and only if
$V = O_{p'}(G) \sqcup P$ for some Sylow $p$-subgroup $P \in \mathrm{Syl}_p(G)$. -/
theorem Group.IsPSolvable.isFInjector_locallyPiNilpotent_singleton_iff_exists_sylow
    {p : ℕ} {G : Type u} [Group G] [Finite G] (hG : Group.IsPSolvable p G) (hp : p.Prime)
    {V : Subgroup G} :
    Subgroup.IsFInjector (GroupClass.locallyPiNilpotentClass.{u} {p}) V ↔
      ∃ P : Sylow p G, V = Subgroup.piCore ({p}ᶜ : Set ℕ) G ⊔ (P : Subgroup G) := by
  have : Fact p.Prime := ⟨hp⟩
  let ℭ := GroupClass.locallyPiNilpotentClass.{u} {p}
  let N := Subgroup.piCore ({p}ᶜ : Set ℕ) G
  let q := QuotientGroup.mk' N
  have hℭ : GroupClass.IsNonemptyFittingClass ℭ :=
    GroupClass.isNonemptyFittingClass_locallyPiNilpotentClass {p}
  have hQ : IsQuotientClosed ℭ := GroupClass.isQuotientClosed_locallyPiNilpotentClass {p}
  have hExt := ext_piCore_compl_locallyPiNilpotent_singleton (G := G) hp
  have hGbar : Group.IsPSolvable p (G ⧸ N) := hG.quotient N
  have hbot : Subgroup.piCore ({p}ᶜ : Set ℕ) (G ⧸ N) = ⊥ :=
    Subgroup.piCore_quotient_piCore_eq_bot ({p}ᶜ : Set ℕ) G
  constructor
  · intro hV
    have hVmax : Subgroup.IsFMaximal ℭ V := hV.isFMaximal hℭ.isGroupClass
    have hNV : N ≤ V := hℭ.le_of_isFMaximal_of_quotientClosed hQ N hExt hVmax
    have hVq_inj : Subgroup.IsFInjector ℭ (V.map q) :=
      (hℭ.isFInjector_iff_map_quotient_of_quotientClosed hQ N hExt hNV).mp hV
    obtain ⟨Sbar, hSbar_eq⟩ := isFMaximal_and_rad_le_imp_exists_sylow_of_piCore_eq_bot hGbar hp
      hbot (hVq_inj.isFMaximal hℭ.isGroupClass) (hℭ.fittingRadical_le_of_isFInjector hVq_inj)
    have hVq_hall : (V.map q).IsHallPiSubgroup {p} :=
      Subgroup.isHallPiSubgroup_singleton_iff.mpr ⟨Sbar, hSbar_eq⟩
    have hV_comap : (V.map q).comap q = V := by
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hNV]
    have hV_idx_eq : V.index = (V.map q).index := by
      calc
        V.index = ((V.map q).comap q).index := congrArg Subgroup.index hV_comap.symm
        _ = (V.map q).index :=
          Subgroup.index_comap_of_surjective (V.map q) (QuotientGroup.mk'_surjective N)
    obtain ⟨PV, _⟩ := (IsPGroup.of_bot (p := p) (G := V)).exists_le_sylow
    let P' : Subgroup G := (PV : Subgroup V).map V.subtype
    have hP'_le : P' ≤ V := Subgroup.map_subtype_le _
    have hP'_sub : P'.subgroupOf V = (PV : Subgroup V) := by
      ext x
      simp [P', Subgroup.mem_subgroupOf, Subgroup.mem_map]
    have hPV_hall : (PV : Subgroup V).IsHallPiSubgroup {p} :=
      Subgroup.isHallPiSubgroup_singleton_iff.mpr ⟨PV, rfl⟩
    have hP'_hall : P'.IsHallPiSubgroup {p} := by
      refine Subgroup.isHallPiSubgroup_iff_of_finite.mpr
        ⟨(isPiGroup_singleton_iff_isPGroup.mpr PV.isPGroup).map V.subtype, ?_⟩
      intro r _ hrp hdvd
      rcases Set.mem_singleton_iff.mp hrp with rfl
      have hmul : P'.relIndex V * V.index = P'.index := Subgroup.relIndex_mul_index hP'_le
      have hrel_eq : P'.relIndex V = (PV : Subgroup V).index :=
        congrArg Subgroup.index hP'_sub
      rw [← hmul, hrel_eq, hV_idx_eq] at hdvd
      rcases hp.dvd_mul.mp hdvd with hdvd1 | hdvd2
      · exact hPV_hall.not_dvd_index hp rfl hdvd1
      · exact hVq_hall.not_dvd_index hp rfl hdvd2
    obtain ⟨P, hP_eq⟩ := Subgroup.isHallPiSubgroup_singleton_iff.mp hP'_hall
    refine ⟨P, ?_⟩
    rw [hP_eq]
    have hsup_le : N ⊔ P' ≤ V := sup_le hNV hP'_le
    suffices hrel1 : (N ⊔ P').relIndex V = 1 from
      le_antisymm (Subgroup.relIndex_eq_one.mp hrel1) hsup_le
    refine eq_one_of_forall_prime_not_dvd fun r hr hdvd ↦ ?_
    have hdvd_PV : r ∣ (PV : Subgroup V).index := by
      have h1 : P'.relIndex (N ⊔ P') * (N ⊔ P').relIndex V = P'.relIndex V :=
        Subgroup.relIndex_mul_relIndex P' (N ⊔ P') V le_sup_right hsup_le
      have hrel_eq : P'.relIndex V = (PV : Subgroup V).index :=
        congrArg Subgroup.index hP'_sub
      exact hdvd.trans ⟨P'.relIndex (N ⊔ P'), by rw [mul_comm, h1, hrel_eq]⟩
    have hdvd_NV : r ∣ (N.subgroupOf V).index := by
      have h2 : N.relIndex (N ⊔ P') * (N ⊔ P').relIndex V = N.relIndex V :=
        Subgroup.relIndex_mul_relIndex N (N ⊔ P') V le_sup_left hsup_le
      exact hdvd.trans ⟨N.relIndex (N ⊔ P'), by rw [mul_comm, h2]; rfl⟩
    have hNV_pi : IsPiGroup {p} (V ⧸ N.subgroupOf V) :=
      hVq_hall.isPiGroup.of_equiv (subgroupQuotientMkMulEquiv N V).symm
    have hdvd_card : r ∣ Nat.card (V ⧸ N.subgroupOf V) := by
      rwa [← Subgroup.index_eq_card]
    have hrp : r = p :=
      Set.mem_singleton_iff.mp ((isPiGroup_iff_prime_dvd_card.mp hNV_pi) r hr hdvd_card)
    exact hPV_hall.not_dvd_index hp rfl (hrp ▸ hdvd_PV)
  · rintro ⟨P, rfl⟩
    have hNV : N ≤ N ⊔ (P : Subgroup G) := le_sup_left
    rw [hℭ.isFInjector_iff_map_quotient_of_quotientClosed hQ N hExt hNV]
    have hN_map : N.map q = ⊥ := by
      rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    have hsup_map : (N ⊔ (P : Subgroup G)).map q = (P : Subgroup G).map q := by
      rw [Subgroup.map_sup, hN_map, bot_sup_eq]
    rw [hsup_map]
    have hP_hall : (P : Subgroup G).IsHallPiSubgroup {p} :=
      Subgroup.isHallPiSubgroup_singleton_iff.mpr ⟨P, rfl⟩
    obtain ⟨Sbar, hSbar⟩ := Subgroup.isHallPiSubgroup_singleton_iff.mp (hP_hall.map_quotient N)
    rw [← hSbar]
    exact isFInjector_locallyPiNilpotent_singleton_of_piCore_eq_bot_of_sylow hGbar hp hbot Sbar

/-- **Iranzo–Torres theorem**: in a finite $p$-soluble group $G$ ($p$ prime), a subgroup $V \le G$
is an $\mathfrak{N}^{\{p\}}$-injector of $G$ if and only if $V$ is $\mathfrak{N}^{\{p\}}$-maximal
in $G$ and contains the $\mathfrak{N}^{\{p\}}$-radical $G_{\mathfrak{N}^{\{p\}}}$. -/
theorem Group.IsPSolvable.isFInjector_locallyPiNilpotent_singleton_iff
    {p : ℕ} {G : Type u} [Group G] [Finite G] (hG : Group.IsPSolvable p G) (hp : p.Prime)
    {V : Subgroup G} :
    Subgroup.IsFInjector (GroupClass.locallyPiNilpotentClass.{u} {p}) V ↔
      Subgroup.IsFMaximal (GroupClass.locallyPiNilpotentClass.{u} {p}) V ∧
        GroupClass.fittingRadical (GroupClass.locallyPiNilpotentClass.{u} {p}) G ≤ V := by
  let ℭ := GroupClass.locallyPiNilpotentClass.{u} {p}
  let N := Subgroup.piCore ({p}ᶜ : Set ℕ) G
  let q := QuotientGroup.mk' N
  have hℭ : GroupClass.IsNonemptyFittingClass ℭ :=
    GroupClass.isNonemptyFittingClass_locallyPiNilpotentClass {p}
  have hQ : IsQuotientClosed ℭ := GroupClass.isQuotientClosed_locallyPiNilpotentClass {p}
  have hExt := ext_piCore_compl_locallyPiNilpotent_singleton (G := G) hp
  refine ⟨fun hV ↦ ⟨hV.isFMaximal hℭ.isGroupClass, hℭ.fittingRadical_le_of_isFInjector hV⟩,
    fun ⟨hVmax, hrad⟩ ↦ ?_⟩
  have hNV : N ≤ V := hℭ.le_of_isFMaximal_of_quotientClosed hQ N hExt hVmax
  rw [hℭ.isFInjector_iff_map_quotient_of_quotientClosed hQ N hExt hNV]
  have hGbar : Group.IsPSolvable p (G ⧸ N) := hG.quotient N
  have hbot : Subgroup.piCore ({p}ᶜ : Set ℕ) (G ⧸ N) = ⊥ :=
    Subgroup.piCore_quotient_piCore_eq_bot ({p}ᶜ : Set ℕ) G
  have hVq_max : Subgroup.IsFMaximal ℭ (V.map q) := by
    rw [Subgroup.isFMaximal_iff]
    have hVq_mem : ℭ (V.map q) :=
      hℭ.of_mulEquiv (subgroupQuotientMkMulEquiv N V)
        ((isQuotientClosed_iff.mp hQ) V (N.subgroupOf V) hVmax.mem)
    refine ⟨hVq_mem, fun Wbar hVW hWbar ↦ ?_⟩
    let W : Subgroup G := Wbar.comap q
    have hVW_le : V ≤ W := Subgroup.map_le_iff_le_comap.mp hVW
    have hNW_iso : (N.subgroupOf W) ≃* (⊤ : Subgroup N) :=
      (Subgroup.subgroupOfEquivOfLe (hNV.trans hVW_le)).trans Subgroup.topEquiv.symm
    have hW_mem : ℭ W := hExt W (N.subgroupOf W) ⟨⊤, ⟨hNW_iso⟩⟩
      (hℭ.of_mulEquiv (comapQuotientMkMulEquiv N Wbar).symm hWbar)
    have hWV : W = V := hVmax.eq_of_le hVW_le hW_mem
    calc
      Wbar = W.map q := (Subgroup.map_comap_eq_self_of_surjective
        (QuotientGroup.mk'_surjective N) Wbar).symm
      _ = V.map q := by rw [hWV]
  have hrad_bar : GroupClass.fittingRadical ℭ (G ⧸ N) ≤ V.map q := by
    rw [GroupClass.fittingRadical_le_iff]
    intro Mbar _ hMbar
    let M : Subgroup G := Mbar.comap q
    have hNM : N ≤ M := (QuotientGroup.ker_mk' N).symm.le.trans (MonoidHom.ker_le_comap q Mbar)
    have hNM_iso : (N.subgroupOf M) ≃* (⊤ : Subgroup N) :=
      (Subgroup.subgroupOfEquivOfLe hNM).trans Subgroup.topEquiv.symm
    have hM_mem : ℭ M := hExt M (N.subgroupOf M) ⟨⊤, ⟨hNM_iso⟩⟩
      (hℭ.of_mulEquiv (comapQuotientMkMulEquiv N Mbar).symm hMbar)
    have hMV : M ≤ V := (GroupClass.le_fittingRadical_of_normal M hM_mem).trans hrad
    calc
      Mbar = M.map q := (Subgroup.map_comap_eq_self_of_surjective
        (QuotientGroup.mk'_surjective N) Mbar).symm
      _ ≤ V.map q := Subgroup.map_mono hMV
  obtain ⟨Sbar, hSbar⟩ :=
    isFMaximal_and_rad_le_imp_exists_sylow_of_piCore_eq_bot hGbar hp hbot hVq_max hrad_bar
  rw [← hSbar]
  exact isFInjector_locallyPiNilpotent_singleton_of_piCore_eq_bot_of_sylow hGbar hp hbot Sbar

/-- Every finite $p$-soluble group ($p$ prime) possesses at least one
$\mathfrak{N}^{\{p\}}$-injector. -/
theorem Group.IsPSolvable.exists_isFInjector_locallyPiNilpotent_singleton
    {p : ℕ} {G : Type u} [Group G] [Finite G] (hG : Group.IsPSolvable p G) (hp : p.Prime) :
    ∃ V : Subgroup G, Subgroup.IsFInjector (GroupClass.locallyPiNilpotentClass.{u} {p}) V := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, _⟩ := (IsPGroup.of_bot (p := p) (G := G)).exists_le_sylow
  exact ⟨Subgroup.piCore ({p}ᶜ : Set ℕ) G ⊔ (P : Subgroup G),
    (Group.IsPSolvable.isFInjector_locallyPiNilpotent_singleton_iff_exists_sylow hG hp).mpr
      ⟨P, rfl⟩⟩

/-- Any two $\mathfrak{N}^{\{p\}}$-injectors of a finite $p$-soluble group $G$ ($p$ prime) are
conjugate in $G$. -/
theorem Group.IsPSolvable.isFInjector_locallyPiNilpotent_singleton_exists_conj_eq
    {p : ℕ} {G : Type u} [Group G] [Finite G] (hG : Group.IsPSolvable p G) (hp : p.Prime)
    {V₁ V₂ : Subgroup G}
    (h₁ : Subgroup.IsFInjector (GroupClass.locallyPiNilpotentClass.{u} {p}) V₁)
    (h₂ : Subgroup.IsFInjector (GroupClass.locallyPiNilpotentClass.{u} {p}) V₂) :
    ∃ g : G, MulAut.conj g • V₁ = V₂ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P₁, rfl⟩ :=
    (Group.IsPSolvable.isFInjector_locallyPiNilpotent_singleton_iff_exists_sylow hG hp).mp h₁
  obtain ⟨P₂, rfl⟩ :=
    (Group.IsPSolvable.isFInjector_locallyPiNilpotent_singleton_iff_exists_sylow hG hp).mp h₂
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P₁ P₂
  refine ⟨g, ?_⟩
  let N := Subgroup.piCore ({p}ᶜ : Set ℕ) G
  change (N ⊔ (P₁ : Subgroup G)).map (MulAut.conj g).toMonoidHom =
    N ⊔ ((g • P₁ : Sylow p G) : Subgroup G)
  rw [Subgroup.map_sup]
  have hN_conj : N.map (MulAut.conj g).toMonoidHom = N := Subgroup.Normal.conj_smul_eq_self g N
  have hP_conj : (P₁ : Subgroup G).map (MulAut.conj g).toMonoidHom =
      ((g • P₁ : Sylow p G) : Subgroup G) := rfl
  rw [hN_conj, hP_conj]

end IranzoTorres

/-! ### 3. Concrete `[Nontrivial]` sharpness witness on $\mathrm{Sym}(3)$ -/

namespace GroupClass

section SharpnessWitness

/-- **Concrete sharpness witness** on $\mathrm{Sym}(3)$: $\mathrm{Sym}(3)$ is nontrivial, its
Fitting subgroup $A_3$ is an $\mathfrak{N}$-injector of $\mathrm{Sym}(3)$, while the Sylow
$2$-subgroup $\langle (0\;1) \rangle \le \mathrm{Sym}(3)$ is $\mathfrak{N}$-maximal in
$\mathrm{Sym}(3)$ yet is **not** an $\mathfrak{N}$-injector of $\mathrm{Sym}(3)$ (since it fails to
contain $F(\mathrm{Sym}(3)) = A_3$). -/
private theorem witness_isFMaximal_not_isFInjector_perm_fin_three :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      Subgroup.IsFInjector GroupClass.nilpotentClass.{0} (alternatingGroup (Fin 3)) ∧
      Subgroup.IsFMaximal GroupClass.nilpotentClass.{0}
        (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) ∧
      ¬ Subgroup.IsFInjector GroupClass.nilpotentClass.{0}
          (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) := by
  let S3 := Equiv.Perm (Fin 3)
  let A3 := alternatingGroup (Fin 3)
  let H := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
  have hnotNilTop : ¬ nilpotentClass.{0} (⊤ : Subgroup S3) := fun htop ↦ by
    have : Group.IsNilpotent (⊤ : Subgroup S3) := (nilpotentClass_apply _).mp htop
    have hle : (⊤ : Subgroup S3) ≤ Subgroup.fittingSubgroup S3 :=
      Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent
    rw [Subgroup.fittingSubgroup_perm_fin_three] at hle
    exact absurd (Equiv.Perm.mem_alternatingGroup.mp (hle (Subgroup.mem_top (Equiv.swap 0 1))))
      (by decide)
  have hcommA3 : IsMulCommutative A3 :=
    alternatingGroup.isMulCommutative_of_card_le_three (by simp)
  have hnilA3 : Group.IsNilpotent A3 := CommGroup.isNilpotent
  have hA3_max : Subgroup.IsFMaximal nilpotentClass.{0} A3 := by
    rw [Subgroup.isFMaximal_iff]
    refine ⟨(nilpotentClass_apply A3).mpr hnilA3, fun W hAW hW ↦ ?_⟩
    have hmul : A3.relIndex W * W.index = 2 := by
      rw [Subgroup.relIndex_mul_index hAW, alternatingGroup.index_eq_two]
    have hW_ne1 : W.index ≠ 1 := fun h1 ↦ hnotNilTop ((Subgroup.index_eq_one.mp h1) ▸ hW)
    have hdvd : W.index ∣ 2 := ⟨A3.relIndex W, by rw [mul_comm, hmul]⟩
    have hle2 : W.index ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < W.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have hrel1 : A3.relIndex W = 1 := by
      interval_cases W.index
      · exact absurd rfl hW_ne1
      · omega
    exact le_antisymm (Subgroup.relIndex_eq_one.mp hrel1) hAW
  have hcardS3 : Nat.card S3 = 6 := by
    rw [Nat.card_perm, Nat.card_fin]
    rfl
  have hA3_inj : Subgroup.IsFInjector nilpotentClass.{0} A3 := by
    rw [Subgroup.isFInjector_iff]
    intro K hKsub
    by_cases hKtop : K = ⊤
    · subst hKtop
      have hmap : (A3.subgroupOf (⊤ : Subgroup S3)).map Subgroup.topEquiv.toMonoidHom = A3 := by
        ext x
        exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, Subgroup.mem_top x⟩, hx, rfl⟩⟩
      rwa [← Subgroup.isFMaximal_map_mulEquiv_iff
        isNonemptyFittingClass_nilpotentClass.isGroupClass Subgroup.topEquiv, hmap]
    · obtain ⟨M, hMnorm, hKM, hMlt⟩ := hKsub.exists_normal_and_le_and_lt_top_of_ne hKtop
      have hM_idx_ne1 : M.index ≠ 1 := mt Subgroup.index_eq_one.mp hMlt.ne
      have hM_idx_pos : 0 < M.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      have hM_mul : Nat.card M * M.index = 6 := by
        rw [Subgroup.card_mul_index, hcardS3]
      have hM_nil : Group.IsNilpotent M := by
        have hle_mul : Nat.card M * 2 ≤ Nat.card M * M.index :=
          Nat.mul_le_mul_left (Nat.card M) (by omega)
        have hM_le3 : Nat.card M ≤ 3 := by omega
        have hM_pos : 0 < Nat.card M := Nat.card_pos
        interval_cases hcardM : Nat.card M
        · have : Subsingleton M := (Nat.card_eq_one_iff_unique.mp hcardM).1
          exact CommGroup.isNilpotent
        · have : Fact (Nat.Prime 2) := ⟨by decide⟩
          have hcyc : IsCyclic M := isCyclic_of_prime_card hcardM
          exact CommGroup.isNilpotent
        · have : Fact (Nat.Prime 3) := ⟨by decide⟩
          have hcyc : IsCyclic M := isCyclic_of_prime_card hcardM
          exact CommGroup.isNilpotent
      have hMA3 : M ≤ A3 := by
        change M ≤ alternatingGroup (Fin 3)
        rw [← Subgroup.fittingSubgroup_perm_fin_three]
        exact Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent
      have hKA3 : K ≤ A3 := hKM.trans hMA3
      have htopK : A3.subgroupOf K = ⊤ := Subgroup.subgroupOf_eq_top.mpr hKA3
      have hK_comm : IsMulCommutative K :=
        ⟨⟨fun a b ↦ Subtype.ext (congrArg (fun z : A3 ↦ (z : S3))
          (mul_comm (⟨a.1, hKA3 a.2⟩ : A3) ⟨b.1, hKA3 b.2⟩))⟩⟩
      have hK_nil : Group.IsNilpotent K := CommGroup.isNilpotent
      rw [htopK, Subgroup.isFMaximal_iff]
      exact ⟨(isNonemptyFittingClass_nilpotentClass.congr Subgroup.topEquiv).mpr
        ((nilpotentClass_apply K).mpr hK_nil), fun W hW _ ↦ eq_top_iff.mpr hW⟩
  have hH_stab : MulAction.stabilizer S3 (2 : Fin 3) = H := by
    have h21 : ((2 : Fin 3) + 1) = 0 := by decide
    have h22 : ((2 : Fin 3) + 2) = 1 := by decide
    simpa only [H, h21, h22] using TauCeti.stabilizer_perm_fin_three_eq_zpowers (2 : Fin 3)
  have hcardH : Nat.card H = 2 := by
    rw [← hH_stab]
    exact TauCeti.card_stabilizer_perm_fin_three (2 : Fin 3)
  have hidxH : H.index = 3 := by
    have hmul : Nat.card H * H.index = 6 := by
      rw [Subgroup.card_mul_index, hcardS3]
    rw [hcardH] at hmul
    omega
  have hH_max : Subgroup.IsFMaximal nilpotentClass.{0} H := by
    rw [Subgroup.isFMaximal_iff]
    have hH_nil : Group.IsNilpotent H := CommGroup.isNilpotent
    refine ⟨(nilpotentClass_apply H).mpr hH_nil, fun W hHW hW ↦ ?_⟩
    have hmul : H.relIndex W * W.index = 3 := by
      rw [Subgroup.relIndex_mul_index hHW, hidxH]
    have hW_ne1 : W.index ≠ 1 := fun h1 ↦ hnotNilTop ((Subgroup.index_eq_one.mp h1) ▸ hW)
    have hdvd : W.index ∣ 3 := ⟨H.relIndex W, by rw [mul_comm, hmul]⟩
    have hle3 : W.index ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < W.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have hrel1 : H.relIndex W = 1 := by
      interval_cases W.index
      · exact absurd rfl hW_ne1
      · omega
      · omega
    exact le_antisymm (Subgroup.relIndex_eq_one.mp hrel1) hHW
  have hH_not_inj : ¬ Subgroup.IsFInjector nilpotentClass.{0} H := fun hinj ↦ by
    have hrad : fittingRadical nilpotentClass.{0} S3 ≤ H :=
      isNonemptyFittingClass_nilpotentClass.fittingRadical_le_of_isFInjector hinj
    rw [fittingRadical_nilpotentClass_eq_fittingSubgroup,
      Subgroup.fittingSubgroup_perm_fin_three] at hrad
    have hrot_A3 : finRotate 3 ∈ A3 := Equiv.Perm.mem_alternatingGroup.mpr (by decide)
    have hrot_stab : finRotate 3 ∈ MulAction.stabilizer S3 (2 : Fin 3) :=
      hH_stab.symm ▸ hrad hrot_A3
    have hfix : (finRotate 3) (2 : Fin 3) = 2 := hrot_stab
    exact absurd hfix (by decide)
  exact ⟨⟨1, Equiv.swap 0 1, by decide⟩, hA3_inj, hH_max, hH_not_inj⟩

end SharpnessWitness

end GroupClass

end PaperLib
