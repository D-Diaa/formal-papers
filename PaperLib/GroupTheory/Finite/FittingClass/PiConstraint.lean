module

public import PaperLib.GroupTheory.Finite.FittingClass.PiSolvable

import PaperLib.GroupTheory.Commutator.ThreeSubgroups
import PaperLib.GroupTheory.Finite.Fitting
import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Sylow
import TauCeti.GroupTheory.Index.Basic

/-!
# Čunihin's Hall $\pi$-Subgroup Theorem and $\mathfrak{N}^\pi$-Constrained Groups

This module proves Čunihin's Hall $\pi$-subgroup theorem
(`PaperLib.Group.IsPiSolvable.satisfiesPiSylow`), the $\pi$-Fitting self-centralizer theorem
(`PaperLib.Group.IsPiSolvable.isLocallyPiNilpotentConstrained` and its $O_{\pi^c}(G) = \bot$
specializations), the Iranzo–Pérez Monasor theorem that the class $\mathfrak{C}^\pi$ of
$\mathfrak{N}^\pi$-constrained groups (`PaperLib.GroupClass.locallyPiNilpotentConstrainedClass`)
is a nonempty Fitting class, and a private nontrivial separation witness on $A_5$ at $\pi = \{2\}$
and $\pi = \{7\}$. Proofs rely strictly on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.GroupClass.locallyPiNilpotentConstrainedClass`,
  `PaperLib.GroupClass.locallyPiNilpotentConstrainedFittingClass`: the class $\mathfrak{C}^\pi$ of
  $\mathfrak{N}^\pi$-constrained groups and its bundled `FittingClass`.

## Main results

- **Čunihin's Hall $\pi$-subgroup theorem (`\label{thm:fitting-class-piconstraint-cunihin}`)**:
  `PaperLib.Group.IsPiSolvable.satisfiesPiSylow`,
  `PaperLib.Group.IsPiSolvable.exists_isHallPiSubgroup`,
  `PaperLib.Group.IsPiSolvable.exists_le_isHallPiSubgroup`,
  `PaperLib.Group.IsPiSolvable.hallPiSubgroup_exists_conj_eq`,
  `PaperLib.Group.IsPiSolvable.exists_conj_le_isHallPiSubgroup`,
  `PaperLib.Group.IsPiSolvable.normalCore_hallPiSubgroup_eq_piCore`.
- **$\pi$-Fitting self-centralizer theorem
  (`\label{thm:fitting-class-piconstraint-centralizer}`)**:
  `PaperLib.Group.IsPiSolvable.isLocallyPiNilpotentConstrained`,
  `PaperLib.Group.IsPiSolvable.centralizer_fittingSubgroup_inf_piCore_le_of_compl_eq_bot`,
  `PaperLib.Group.IsPiSolvable.centralizer_piCore_le_of_compl_eq_bot`.
- **Iranzo–Pérez Monasor theorem (`\label{def:fitting-class-piconstraint-class}`,
  `\label{thm:fitting-class-piconstraint-iranzo}`)**:
  `PaperLib.Group.IsFConstrained.of_locallyPiNilpotent`,
  `PaperLib.Group.IsFConstrained.normal_locallyPiNilpotent`,
  `PaperLib.Group.IsFConstrained.isSubnormal_locallyPiNilpotent`,
  `PaperLib.GroupClass.isGroupClass_locallyPiNilpotentConstrainedClass`,
  `PaperLib.GroupClass.isSnClosed_locallyPiNilpotentConstrainedClass`,
  `PaperLib.GroupClass.isNormalJoinClosed_locallyPiNilpotentConstrainedClass`,
  `PaperLib.GroupClass.isNonemptyFittingClass_locallyPiNilpotentConstrainedClass`.

## References

- K. Doerk and T. Hawkes, *Finite Soluble Groups*, De Gruyter Expositions in Mathematics 4,
  Walter de Gruyter, Berlin, 1992, doi:10.1515/9783110870138.
- D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in
  Mathematics 80, Springer-Verlag, New York, 1996, doi:10.1007/978-1-4419-8594-1.
- P. Hall, *Theorems Like Sylow's*, Proc. London Math. Soc. (3) 6 (1956), 286–304,
  doi:10.1112/plms/s3-6.2.286.
- M. J. Iranzo and F. Pérez Monasor, *$\pi$-constraint with respect to a Fitting class*,
  Arch. Math. (Basel) 46 (1986), 205–210, doi:10.1007/bf01194184.
-/

public section

open scoped IsMulCommutative Pointwise commutatorElement

universe u

namespace PaperLib

open _root_.Group

/-! ### 1. Čunihin's Hall $\pi$-subgroup theorem -/

section CunihinHelpers

private lemma eq_one_of_forall_prime_not_dvd {m : ℕ} (h : ∀ p : ℕ, p.Prime → ¬ p ∣ m) :
    m = 1 := by
  by_contra hm1
  exact h m.minFac (Nat.minFac_prime hm1) (Nat.minFac_dvd m)

private lemma eq_bot_of_subsingleton_coe {G : Type*} [Group G] {K : Subgroup G}
    (h : Subsingleton K) : K = ⊥ :=
  eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (congrArg Subtype.val (h.elim ⟨x, hx⟩ 1))

private lemma natCard_lt_of_lt_top {G : Type*} [Group G] [Finite G] {M : Subgroup G}
    (hM : M < ⊤) : Nat.card M < Nat.card G := by
  have hne1 : M.index ≠ 1 := mt Subgroup.index_eq_one.mp hM.ne
  have hne0 : M.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  rw [← M.card_mul_index]
  exact lt_mul_of_one_lt_right Nat.card_pos (by omega)

private lemma natCard_quotient_lt_of_ne_bot {G : Type*} [Group G] [Finite G] (N : Subgroup G)
    (hN : N ≠ ⊥) : Nat.card (G ⧸ N) < Nat.card G := by
  rw [← N.card_mul_index, N.index_eq_card]
  exact lt_mul_of_one_lt_left Nat.card_pos ((N.one_lt_card_iff_ne_bot).mpr hN)

private lemma normal_le_of_isHallPiSubgroup {π : Set ℕ} {G : Type*} [Group G] [Finite G]
    {N H : Subgroup G} [N.Normal] (hN : IsPiGroup π N) (hH : H.IsHallPiSubgroup π) :
    N ≤ H := by
  rw [← Subgroup.relIndex_eq_one]
  refine eq_one_of_forall_prime_not_dvd fun p hp hdvd ↦ ?_
  have hpπ : p ∈ π := (isPiGroup_iff_prime_dvd_card.mp hN) p hp
    (hdvd.trans (Subgroup.relIndex_dvd_card H N))
  have hrel_eq : H.relIndex (H ⊔ N) = H.relIndex N :=
    Subgroup.relIndex_sup_of_le_normalizer Subgroup.le_normalizer_of_normal
  exact hH.not_dvd_index hp hpπ
    (hdvd.trans ⟨(H ⊔ N).index, by rw [← hrel_eq, Subgroup.relIndex_mul_index le_sup_left]⟩)

private lemma isHallPiSubgroup_comap_of_normal_isPiGroup {π : Set ℕ} {G : Type*} [Group G]
    [Finite G] {N : Subgroup G} [N.Normal] (hN : IsPiGroup π N) {Q : Subgroup (G ⧸ N)}
    (hQ : Q.IsHallPiSubgroup π) :
    (Q.comap (QuotientGroup.mk' N)).IsHallPiSubgroup π := by
  let q := QuotientGroup.mk' N
  have hidx : (Q.comap q).index = Q.index :=
    Subgroup.index_comap_of_surjective Q (QuotientGroup.mk'_surjective N)
  refine Subgroup.isHallPiSubgroup_iff_of_finite.mpr
    ⟨hQ.isPiGroup.comap_of_ker_isPiGroup q (by rwa [QuotientGroup.ker_mk']),
      fun p hp hpπ ↦ hidx ▸ hQ.not_dvd_index hp hpπ⟩

private lemma conj_smul_map_quotient {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (g : G) (K : Subgroup G) :
    (MulAut.conj g • K).map (QuotientGroup.mk' N) =
      MulAut.conj (QuotientGroup.mk' N g) • K.map (QuotientGroup.mk' N) := by
  let q := QuotientGroup.mk' N
  change Subgroup.map q (Subgroup.map (MulAut.conj g).toMonoidHom K) =
    Subgroup.map (MulAut.conj (q g)).toMonoidHom (Subgroup.map q K)
  rw [Subgroup.map_map, Subgroup.map_map]
  rfl

private lemma satisfiesPiSylow_of_normal_isPiGroup {π : Set ℕ} {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hN : IsPiGroup π N) (hQ : Group.SatisfiesPiSylow π (G ⧸ N)) :
    Group.SatisfiesPiSylow π G := by
  let q := QuotientGroup.mk' N
  refine ⟨fun K hK ↦ ?_, fun H₁ H₂ h₁ h₂ ↦ ?_⟩
  · obtain ⟨Q, hQh, hKQ⟩ := hQ.exists_le_isHallPiSubgroup (hK.map q)
    exact ⟨Q.comap q, isHallPiSubgroup_comap_of_normal_isPiGroup hN hQh,
      Subgroup.map_le_iff_le_comap.mp hKQ⟩
  · obtain ⟨gbar, hgbar⟩ := hQ.exists_conj_eq (h₁.map_quotient N) (h₂.map_quotient N)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N gbar
    have hN₁ : N ≤ MulAut.conj g • H₁ := normal_le_of_isHallPiSubgroup hN (h₁.conj_smul g)
    have hN₂ : N ≤ H₂ := normal_le_of_isHallPiSubgroup hN h₂
    have hcomap := congrArg (Subgroup.comap q) ((conj_smul_map_quotient N g H₁).trans hgbar)
    rw [Subgroup.comap_map_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
      sup_eq_left.mpr hN₁, sup_eq_left.mpr hN₂] at hcomap
    exact ⟨g, hcomap⟩

private lemma isHallPiSubgroup_map_subtype {π : Set ℕ} {G : Type*} [Group G] [Finite G]
    {M : Subgroup G} (hM_idx : ∀ p : ℕ, p.Prime → p ∈ π → ¬ p ∣ M.index) {H₀ : Subgroup M}
    (hH₀ : H₀.IsHallPiSubgroup π) :
    (H₀.map M.subtype).IsHallPiSubgroup π := by
  have hpi : IsPiGroup π (H₀.map M.subtype) :=
    hH₀.isPiGroup.of_equiv (H₀.equivMapOfInjective M.subtype M.subtype_injective)
  refine Subgroup.isHallPiSubgroup_iff_of_finite.mpr ⟨hpi, fun p hp hpπ hdvd ↦ ?_⟩
  rw [Subgroup.index_map_subtype] at hdvd
  exact (hp.dvd_mul.mp hdvd).elim (hH₀.not_dvd_index hp hpπ) (hM_idx p hp hpπ)

private lemma not_dvd_relIndex_sup_of_isPiGroup_compl {π : Set ℕ} {G : Type*} [Group G]
    [Finite G] (K N : Subgroup G) [N.Normal] (hN : IsPiGroup πᶜ N) {p : ℕ} (hp : p.Prime)
    (hpπ : p ∈ π) : ¬ p ∣ K.relIndex (K ⊔ N) := by
  rw [Subgroup.relIndex_sup_of_le_normalizer Subgroup.le_normalizer_of_normal]
  exact fun hdvd ↦ (isPiGroup_iff_prime_dvd_card.mp hN) p hp
    (hdvd.trans (Subgroup.relIndex_dvd_card K N)) hpπ

private lemma isHallPiSubgroup_subgroupOf_sup_of_isPiGroup_compl {π : Set ℕ} {G : Type*}
    [Group G] [Finite G] {K N : Subgroup G} [N.Normal] (hK : IsPiGroup π K)
    (hN : IsPiGroup πᶜ N) : (K.subgroupOf (K ⊔ N)).IsHallPiSubgroup π :=
  Subgroup.isHallPiSubgroup_iff_of_finite.mpr
    ⟨hK.of_equiv (Subgroup.subgroupOfEquivOfLe le_sup_left).symm,
      fun _ hp hpπ ↦ not_dvd_relIndex_sup_of_isPiGroup_compl K N hN hp hpπ⟩

private lemma eq_top_of_isHallPiSubgroup_of_isPiGroup {π : Set ℕ} {M : Type*} [Group M]
    [Finite M] (hM : IsPiGroup π M) {Q : Subgroup M} (hQ : Q.IsHallPiSubgroup π) :
    Q = ⊤ := by
  rw [← Subgroup.index_eq_one]
  refine eq_one_of_forall_prime_not_dvd fun p hp hdvd ↦
    hQ.not_dvd_index hp
      ((isPiGroup_iff_prime_dvd_card.mp hM) p hp (hdvd.trans (Subgroup.index_dvd_card Q))) hdvd

private lemma sylow_sup_normal_eq_comap {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal] {Lbar : Subgroup (G ⧸ N)} {p : ℕ}
    (hp : p.Prime) [Fact p.Prime] (hLbar_p : IsPGroup p Lbar)
    (P : Sylow p ↥(Lbar.comap (QuotientGroup.mk' N))) :
    (P : Subgroup ↥(Lbar.comap (QuotientGroup.mk' N))).map
        (Lbar.comap (QuotientGroup.mk' N)).subtype ⊔ N =
      Lbar.comap (QuotientGroup.mk' N) := by
  let q := QuotientGroup.mk' N
  let L : Subgroup G := Lbar.comap q
  let P₀ : Subgroup G := (P : Subgroup L).map L.subtype
  have hNL : N ≤ L := (QuotientGroup.ker_mk' N).symm.le.trans (MonoidHom.ker_le_comap q Lbar)
  let S : Subgroup L := (P₀ ⊔ N).subgroupOf L
  have hPS : (P : Subgroup L) ≤ S := fun x hx ↦
    Subgroup.mem_sup_left (Subgroup.mem_map_of_mem L.subtype hx)
  have hNS : N.subgroupOf L ≤ S := fun _ hx ↦ Subgroup.mem_sup_right hx
  let φ : L →* Lbar := (q.domRestrict L).codRestrict Lbar fun x ↦ x.2
  have hφ_surj : Function.Surjective φ := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    exact ⟨⟨x, hy⟩, rfl⟩
  have hφ_ker : φ.ker = N.subgroupOf L := by
    ext x
    exact (Subtype.ext_iff).trans (QuotientGroup.eq_one_iff (x : G))
  have hNL_idx : (N.subgroupOf L).index = Nat.card Lbar :=
    (N.subgroupOf L).index_eq_card.trans <| Nat.card_congr
      ((QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)).toEquiv
  have hStop : S = ⊤ := by
    rw [← Subgroup.index_eq_one]
    refine eq_one_of_forall_prime_not_dvd fun r hr hdvd ↦ ?_
    have hdvdP : r ∣ (P : Subgroup L).index :=
      hdvd.trans ⟨(P : Subgroup L).relIndex S, by rw [mul_comm, Subgroup.relIndex_mul_index hPS]⟩
    have hdvdLbar : r ∣ Nat.card Lbar := hNL_idx ▸ hdvd.trans
      ⟨(N.subgroupOf L).relIndex S, by rw [mul_comm, Subgroup.relIndex_mul_index hNS]⟩
    obtain ⟨k, hk⟩ := hLbar_p.exists_card_eq
    have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow (hk ▸ hdvdLbar))
    exact (Subgroup.isHallPiSubgroup_singleton_iff.mpr ⟨P, rfl⟩).not_dvd_index hp rfl
      (hrp ▸ hdvdP)
  refine le_antisymm (sup_le (Subgroup.map_subtype_le _) hNL) fun x hx ↦ ?_
  have hxS : (⟨x, hx⟩ : L) ∈ S := hStop ▸ Subgroup.mem_top _
  exact hxS

private lemma exists_conj_le_normalizer_sylow {π : Set ℕ} {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal] (hN : IsPiGroup πᶜ N) (hQpi : IsPiGroup π (G ⧸ N))
    {Lbar : Subgroup (G ⧸ N)} [hLbar_norm : Lbar.Normal] {p : ℕ} (hp : p.Prime) (hpπ : p ∈ π)
    (hLbar_p : IsPGroup p Lbar) [Fact p.Prime]
    (P : Sylow p ↥(Lbar.comap (QuotientGroup.mk' N)))
    {H : Subgroup G} (hH : H.IsHallPiSubgroup π) :
    ∃ l : ↥(Lbar.comap (QuotientGroup.mk' N)),
      MulAut.conj (l : G) • H ≤
        Subgroup.normalizer
          (((P : Subgroup ↥(Lbar.comap (QuotientGroup.mk' N))).map
            (Lbar.comap (QuotientGroup.mk' N)).subtype : Subgroup G) : Set G) := by
  let q := QuotientGroup.mk' N
  let L : Subgroup G := Lbar.comap q
  have hLnorm : L.Normal := Subgroup.Normal.comap hLbar_norm q
  have hNL : N ≤ L := (QuotientGroup.ker_mk' N).symm.le.trans (MonoidHom.ker_le_comap q Lbar)
  have hHN : H ⊔ N = ⊤ := by
    have hc := congrArg (Subgroup.comap q)
      (eq_top_of_isHallPiSubgroup_of_isPiGroup hQpi (hH.map_quotient N))
    rwa [Subgroup.comap_map_eq, Subgroup.comap_top, QuotientGroup.ker_mk'] at hc
  have hHL : H ⊔ L = ⊤ := eq_top_iff.mpr (hHN ▸ sup_le_sup_left hNL H)
  let S : Subgroup L := H.subgroupOf L
  let φ : L →* Lbar := (q.domRestrict L).codRestrict Lbar fun x ↦ x.2
  have hinj : Function.Injective (φ.comp S.subtype) := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subtype.ext_iff] at hx
    have hdisj := IsPiGroup.disjoint_of_disjoint disjoint_compl_right hH.isPiGroup hN
    have hx1 : ((x : L) : G) = 1 := Subgroup.mem_bot.mp
      ((disjoint_iff.mp hdisj) ▸ Subgroup.mem_inf.mpr ⟨x.2, (QuotientGroup.eq_one_iff _).mp hx⟩)
    exact Subtype.ext (Subtype.ext hx1)
  have hSp : IsPiGroup {p} S :=
    (isPiGroup_singleton_iff_isPGroup.mpr hLbar_p).of_injective (φ.comp S.subtype) hinj
  have hS_idx : S.index = H.index := by
    change H.relIndex L = H.index
    rw [← Subgroup.relIndex_sup_of_le_normalizer Subgroup.le_normalizer_of_normal, hHL,
      Subgroup.relIndex_top_right]
  have hS_hall : S.IsHallPiSubgroup {p} :=
    Subgroup.isHallPiSubgroup_iff_of_finite.mpr ⟨hSp, fun r _ hrp ↦ by
      rw [Set.mem_singleton_iff.mp hrp, hS_idx]
      exact hH.not_dvd_index hp hpπ⟩
  obtain ⟨Q, hQS⟩ := Subgroup.isHallPiSubgroup_singleton_iff.mp hS_hall
  obtain ⟨l, hl⟩ := MulAction.exists_smul_eq L Q P
  have hlS : MulAut.conj l • S = (P : Subgroup L) := by
    rw [← hQS, ← hl, Sylow.smul_def]
    rfl
  let H' : Subgroup G := MulAut.conj (l : G) • H
  let P₀ : Subgroup G := (P : Subgroup L).map L.subtype
  have hsub_eq : H'.subgroupOf L = (P : Subgroup L) := by
    rw [← hlS]
    ext x
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    simp only [MulAut.smul_def]
    rfl
  have hinf_eq : H' ⊓ L = P₀ := by
    ext g
    simp only [Subgroup.mem_inf, P₀, Subgroup.mem_map, ← hsub_eq, Subgroup.mem_subgroupOf,
      Subgroup.coe_subtype]
    exact ⟨fun ⟨hgH, hgL⟩ ↦ ⟨⟨g, hgL⟩, hgH, rfl⟩,
      fun ⟨y, hyH, hyg⟩ ↦ ⟨hyg ▸ hyH, hyg ▸ y.2⟩⟩
  refine ⟨l, fun x hx ↦ Subgroup.mem_normalizer_iff.mpr fun g ↦ ?_⟩
  change g ∈ P₀ ↔ x * g * x⁻¹ ∈ P₀
  rw [← hinf_eq, Subgroup.mem_inf, Subgroup.mem_inf]
  exact and_congr
    ⟨fun hg ↦ H'.mul_mem (H'.mul_mem hx hg) (H'.inv_mem hx),
      fun hc ↦ by simpa [mul_assoc] using H'.mul_mem (H'.mul_mem (H'.inv_mem hx) hc) hx⟩
    ⟨fun hg ↦ hLnorm.conj_mem g hg x,
      fun hc ↦ by simpa [mul_assoc] using hLnorm.conj_mem _ hc x⁻¹⟩

private lemma inf_sup_normal_eq_of_sup_eq_top {G : Type*} [Group G] {E T N : Subgroup G}
    [N.Normal] (hNE : N ≤ E) (hTN : T ⊔ N = ⊤) :
    (E ⊓ T) ⊔ N = E := by
  refine le_antisymm (sup_le inf_le_left hNE) fun e he ↦ ?_
  have he_top : e ∈ (T ⊔ N : Subgroup G) := hTN ▸ Subgroup.mem_top e
  rw [← SetLike.mem_coe, Subgroup.mul_normal T N] at he_top
  obtain ⟨t, htT, n, hnN, rfl⟩ := he_top
  have htE : t ∈ E := by
    simpa [mul_assoc] using E.mul_mem he (E.inv_mem (hNE hnN))
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨htE, htT⟩) (Subgroup.mem_sup_right hnN)

private lemma conj_smul_eq_of_subgroupOf_eq {G : Type*} [Group G] {M A B : Subgroup G}
    (hAM : A ≤ M) (hBM : B ≤ M) {m : M}
    (h : MulAut.conj m • A.subgroupOf M = B.subgroupOf M) :
    MulAut.conj (m : G) • A = B := by
  have hm := congrArg (Subgroup.map M.subtype) h
  change Subgroup.map M.subtype (Subgroup.map (MulAut.conj m).toMonoidHom (A.subgroupOf M)) =
    (B.subgroupOf M).map M.subtype at hm
  have hcomm_hom : M.subtype.comp (MulAut.conj m).toMonoidHom =
      (MulAut.conj (m : G)).toMonoidHom.comp M.subtype := rfl
  rwa [Subgroup.map_map, hcomm_hom, ← Subgroup.map_map, Subgroup.map_subgroupOf_eq_of_le hAM,
    Subgroup.map_subgroupOf_eq_of_le hBM] at hm

private lemma satisfiesPiSylow_of_isPiGroup_compl {π : Set ℕ} {G : Type*} [Group G] [Finite G]
    (hG : IsPiGroup πᶜ G) : Group.SatisfiesPiSylow π G := by
  have hbot_eq : ∀ K : Subgroup G, IsPiGroup π K → K = ⊥ := fun K hK ↦
    eq_bot_of_subsingleton_coe
      (IsPiGroup.subsingleton_of_disjoint disjoint_compl_right hK (hG.to_subgroup K))
  have hbot_hall : (⊥ : Subgroup G).IsHallPiSubgroup π :=
    Subgroup.isHallPiSubgroup_iff_of_finite.mpr ⟨IsPiGroup.of_bot π G, fun p hp hpπ hdvd ↦
      (isPiGroup_iff_prime_dvd_card.mp hG) p hp (Subgroup.index_bot (G := G) ▸ hdvd) hpπ⟩
  refine ⟨fun K hK ↦ ⟨⊥, hbot_hall, (hbot_eq K hK).le⟩, fun H₁ H₂ h₁ h₂ ↦ ⟨1, ?_⟩⟩
  rw [hbot_eq H₁ h₁.isPiGroup, hbot_eq H₂ h₂.isPiGroup, map_one, one_smul]

end CunihinHelpers

namespace Group

/-- **Čunihin's Hall $\pi$-Subgroup Theorem**: every finite $\pi$-soluble group $G$ satisfies
`Group.SatisfiesPiSylow π G` (existence, domination of all $\pi$-subgroups, and conjugacy of
Hall $\pi$-subgroups). -/
theorem IsPiSolvable.satisfiesPiSylow {π : Set ℕ} {G : Type u} [Group G] [Finite G]
    (hG : IsPiSolvable π G) : SatisfiesPiSylow π G := by
  suffices h : ∀ (n : ℕ) (G' : Type u) [Group G'] [Finite G'],
      IsPiSolvable π G' → Nat.card G' = n → SatisfiesPiSylow π G' from
    h (Nat.card G) G hG rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G' _ _ hG' hcard
    by_cases hnt : Nontrivial G'
    · obtain ⟨N, hNmin, _⟩ :=
        Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot (G := G') (K := ⊤) top_ne_bot
      have hNnorm : N.Normal := hNmin.normal
      let q := QuotientGroup.mk' N
      have hQ_lt : Nat.card (G' ⧸ N) < n := hcard ▸ natCard_quotient_lt_of_ne_bot N hNmin.ne_bot
      have hQ_sylow : SatisfiesPiSylow π (G' ⧸ N) :=
        ih (Nat.card (G' ⧸ N)) hQ_lt (G' ⧸ N) (hG'.quotient N) rfl
      rcases Subgroup.IsMinimalNormal.isPGroup_or_isPiGroup_compl_of_isPiSolvable hG' hNmin with
        ⟨p, hpπ, hp, _, hNP⟩ | hNcompl
      · have : Fact p.Prime := ⟨hp⟩
        exact satisfiesPiSylow_of_normal_isPiGroup N
          ((isPiGroup_singleton_iff_isPGroup.mpr hNP).mono (Set.singleton_subset_iff.mpr hpπ))
          hQ_sylow
      · by_cases hQpi : IsPiGroup π (G' ⧸ N)
        · have hQsolv : Group.IsSolvable (G' ⧸ N) := (hG'.quotient N).isSolvable_of_isPiGroup hQpi
          by_cases hQnt : Nontrivial (G' ⧸ N)
          · obtain ⟨Lbar, hLbar_min, _⟩ :=
              Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot
                (G := G' ⧸ N) (K := ⊤) top_ne_bot
            have hLbar_norm : Lbar.Normal := hLbar_min.normal
            obtain ⟨_, p, hp, hLbar_p, _⟩ :=
              hLbar_min.exists_prime_isPGroup_exponent_of_isSolvable
            have : Fact p.Prime := ⟨hp⟩
            have hpπ : p ∈ π := by
              have h1lt : 1 < Nat.card Lbar := (Lbar.one_lt_card_iff_ne_bot).mpr hLbar_min.ne_bot
              obtain ⟨k, hk⟩ := hLbar_p.exists_card_eq
              have hk0 : k ≠ 0 := by rintro rfl; rw [pow_zero] at hk; exact (hk ▸ h1lt).ne rfl
              exact (isPiGroup_iff_prime_dvd_card.mp hQpi) p hp
                ((hk ▸ dvd_pow_self p hk0).trans (Subgroup.card_subgroup_dvd_card Lbar))
            let L : Subgroup G' := Lbar.comap q
            have hLnorm : L.Normal := Subgroup.Normal.comap hLbar_norm q
            let P : Sylow p L := Classical.arbitrary (Sylow p L)
            let P₀ : Subgroup G' := (P : Subgroup L).map L.subtype
            let T : Subgroup G' := Subgroup.normalizer (P₀ : Set G')
            have hP₀N : P₀ ⊔ N = L := sylow_sup_normal_eq_comap hp hLbar_p P
            have hTL : T ⊔ L = ⊤ := Sylow.normalizer_sup_eq_top P
            have hTN : T ⊔ N = ⊤ := eq_top_iff.mpr
              (hTL ▸ sup_le le_sup_left (hP₀N ▸ sup_le_sup_right Subgroup.le_normalizer N))
            rcases eq_or_lt_of_le (le_top : T ≤ ⊤) with hTtop | hTlt
            · have hP₀_norm : P₀.Normal := Subgroup.normalizer_eq_top_iff.mp hTtop
              have hP₀_ne : P₀ ≠ ⊥ := fun hbot ↦ by
                have hmap := congrArg (Subgroup.map q) ((bot_sup_eq N).symm.trans (hbot ▸ hP₀N))
                rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N),
                  (Subgroup.map_eq_bot_iff N).mpr (QuotientGroup.ker_mk' N).ge] at hmap
                exact hLbar_min.ne_bot hmap.symm
              have hP₀_pi : IsPiGroup π P₀ :=
                ((isPiGroup_singleton_iff_isPGroup.mpr P.isPGroup).mono
                  (Set.singleton_subset_iff.mpr hpπ)).map L.subtype
              exact satisfiesPiSylow_of_normal_isPiGroup P₀ hP₀_pi
                (ih (Nat.card (G' ⧸ P₀)) (hcard ▸ natCard_quotient_lt_of_ne_bot P₀ hP₀_ne)
                  (G' ⧸ P₀) (hG'.quotient P₀) rfl)
            · have hT_sylow : SatisfiesPiSylow π T :=
                ih (Nat.card T) (hcard ▸ natCard_lt_of_lt_top hTlt) T (hG'.subgroup T) rfl
              have hT_idx : ∀ r : ℕ, r.Prime → r ∈ π → ¬ r ∣ T.index := fun r hr hrπ ↦ by
                rw [← Subgroup.relIndex_top_right T, ← hTN]
                exact not_dvd_relIndex_sup_of_isPiGroup_compl T N hNcompl hr hrπ
              refine ⟨fun K hK ↦ ?_, fun H₁ H₂ h₁ h₂ ↦ ?_⟩
              · let E : Subgroup G' := K ⊔ N
                rcases eq_or_lt_of_le (le_top : E ≤ ⊤) with hEtop | hElt
                · refine ⟨K, Subgroup.isHallPiSubgroup_iff_of_finite.mpr ⟨hK, fun r hr hrπ ↦ ?_⟩,
                    le_rfl⟩
                  rw [← Subgroup.relIndex_top_right K, ← hEtop]
                  exact not_dvd_relIndex_sup_of_isPiGroup_compl K N hNcompl hr hrπ
                · have hE_sylow : SatisfiesPiSylow π E :=
                    ih (Nat.card E) (hcard ▸ natCard_lt_of_lt_top hElt) E (hG'.subgroup E) rfl
                  let W : Subgroup G' := E ⊓ T
                  have hW_sylow : SatisfiesPiSylow π W := ih (Nat.card W)
                    (hcard ▸ natCard_lt_of_lt_top (lt_of_le_of_lt inf_le_right hTlt))
                    W (hG'.subgroup W) rfl
                  obtain ⟨KW, hKW⟩ := hW_sylow.exists_isHallPiSubgroup
                  let K' : Subgroup G' := KW.map W.subtype
                  have hK'_W : K' ≤ W := Subgroup.map_subtype_le KW
                  have hWE : W ≤ E := inf_le_left
                  have hWN : W ⊔ N = E := inf_sup_normal_eq_of_sup_eq_top le_sup_right hTN
                  have hcard_K'E : Nat.card ↥(K'.subgroupOf E) = Nat.card KW := by
                    have e₁ := Subgroup.subgroupOfEquivOfLe (hK'_W.trans hWE)
                    have e₂ := (KW.equivMapOfInjective W.subtype W.subtype_injective).symm
                    exact (Nat.card_congr e₁.toEquiv).trans (Nat.card_congr e₂.toEquiv)
                  have hidx_K'E : (K'.subgroupOf E).index = KW.index * W.relIndex E := by
                    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥(K'.subgroupOf E)))
                    calc
                      Nat.card ↥(K'.subgroupOf E) * (K'.subgroupOf E).index
                        = Nat.card E := (K'.subgroupOf E).card_mul_index
                      _ = Nat.card ↥(W.subgroupOf E) * (W.subgroupOf E).index :=
                          (W.subgroupOf E).card_mul_index.symm
                      _ = (Nat.card KW * KW.index) * W.relIndex E := by
                          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hWE).toEquiv,
                            ← KW.card_mul_index]
                          rfl
                      _ = Nat.card ↥(K'.subgroupOf E) * (KW.index * W.relIndex E) := by
                          rw [hcard_K'E, mul_assoc]
                  have hK'E_hall : (K'.subgroupOf E).IsHallPiSubgroup π := by
                    refine Subgroup.isHallPiSubgroup_iff_of_finite.mpr
                      ⟨(hKW.isPiGroup.map W.subtype).of_equiv
                        (Subgroup.subgroupOfEquivOfLe (hK'_W.trans hWE)).symm,
                        fun r hr hrπ hdvd ↦ ?_⟩
                    rcases hr.dvd_mul.mp (hidx_K'E ▸ hdvd) with hdvd₁ | hdvd₂
                    · exact hKW.not_dvd_index hr hrπ hdvd₁
                    · exact not_dvd_relIndex_sup_of_isPiGroup_compl W N hNcompl hr hrπ (hWN ▸ hdvd₂)
                  obtain ⟨e, he⟩ := hE_sylow.exists_conj_eq
                    (isHallPiSubgroup_subgroupOf_sup_of_isPiGroup_compl hK hNcompl) hK'E_hall
                  have hconj_eq : MulAut.conj (e : G') • K = K' :=
                    conj_smul_eq_of_subgroupOf_eq le_sup_left (hK'_W.trans hWE) he
                  obtain ⟨HT, hHT, hK'HT⟩ := hT_sylow.exists_le_isHallPiSubgroup
                    ((hKW.isPiGroup.map W.subtype).of_equiv
                      (Subgroup.subgroupOfEquivOfLe (hK'_W.trans inf_le_right)).symm)
                  let H₀ : Subgroup G' := HT.map T.subtype
                  have hK'_le_H₀ : K' ≤ H₀ := fun x hx ↦
                    ⟨⟨x, hK'_W.trans inf_le_right hx⟩, hK'HT hx, rfl⟩
                  refine ⟨MulAut.conj (e : G')⁻¹ • H₀,
                    (isHallPiSubgroup_map_subtype hT_idx hHT).conj_smul _, fun x hx ↦ ?_⟩
                  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv]
                  exact hK'_le_H₀ (hconj_eq ▸
                    Subgroup.smul_mem_pointwise_smul x (MulAut.conj (e : G')) K hx)
              · obtain ⟨l₁, hl₁⟩ :=
                  exists_conj_le_normalizer_sylow hNcompl hQpi hp hpπ hLbar_p P h₁
                obtain ⟨l₂, hl₂⟩ :=
                  exists_conj_le_normalizer_sylow hNcompl hQpi hp hpπ hLbar_p P h₂
                let U₁ : Subgroup G' := MulAut.conj (l₁ : G') • H₁
                let U₂ : Subgroup G' := MulAut.conj (l₂ : G') • H₂
                obtain ⟨t, ht⟩ := hT_sylow.exists_conj_eq
                  ((h₁.conj_smul (l₁ : G')).subgroupOf hl₁)
                  ((h₂.conj_smul (l₂ : G')).subgroupOf hl₂)
                have ht_eq : MulAut.conj (t : G') • U₁ = U₂ :=
                  conj_smul_eq_of_subgroupOf_eq hl₁ hl₂ ht
                refine ⟨(l₂ : G')⁻¹ * (t : G') * (l₁ : G'), ?_⟩
                calc
                  MulAut.conj ((l₂ : G')⁻¹ * (t : G') * (l₁ : G')) • H₁
                    = MulAut.conj (l₂ : G')⁻¹ • (MulAut.conj (t : G') • U₁) := by
                      simp [U₁, mul_smul]
                  _ = MulAut.conj (l₂ : G')⁻¹ • U₂ := by rw [ht_eq]
                  _ = H₂ := by simp [U₂, ← mul_smul]
          · rw [not_nontrivial_iff_subsingleton] at hQnt
            have hNtop : N = ⊤ := eq_top_iff.mpr fun x _ ↦
              (QuotientGroup.eq_one_iff x).mp (Subsingleton.elim (q x) 1)
            exact satisfiesPiSylow_of_isPiGroup_compl
              (hNcompl.of_equiv ((MulEquiv.subgroupCongr hNtop).trans Subgroup.topEquiv))
        · have hcomap_lt : ∀ Q : Subgroup (G' ⧸ N), Q.IsHallPiSubgroup π → Q.comap q < ⊤ := by
            intro Q hQh
            rw [lt_top_iff_ne_top]
            intro htop
            have hQtop : Q = ⊤ := by
              have hm := congrArg (Subgroup.map q) htop
              rwa [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N),
                Subgroup.map_top, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N)]
                at hm
            exact hQpi (hQh.isPiGroup.of_equiv
              ((MulEquiv.subgroupCongr hQtop).trans Subgroup.topEquiv))
          refine ⟨fun K hK ↦ ?_, fun H₁ H₂ h₁ h₂ ↦ ?_⟩
          · obtain ⟨Q, hQh, hKQ⟩ := hQ_sylow.exists_le_isHallPiSubgroup (hK.map q)
            let M : Subgroup G' := Q.comap q
            have hM_sylow : SatisfiesPiSylow π M := ih (Nat.card M)
              (hcard ▸ natCard_lt_of_lt_top (hcomap_lt Q hQh)) M (hG'.subgroup M) rfl
            have hKM : K ≤ M := Subgroup.map_le_iff_le_comap.mp hKQ
            obtain ⟨H₀, hH₀, hKH₀⟩ := hM_sylow.exists_le_isHallPiSubgroup
              (hK.of_equiv (Subgroup.subgroupOfEquivOfLe hKM).symm)
            have hM_idx : M.index = Q.index :=
              Subgroup.index_comap_of_surjective Q (QuotientGroup.mk'_surjective N)
            exact ⟨H₀.map M.subtype, isHallPiSubgroup_map_subtype
              (fun p hp hpπ ↦ hM_idx ▸ hQh.not_dvd_index hp hpπ) hH₀,
              fun x hx ↦ ⟨⟨x, hKM hx⟩, hKH₀ hx, rfl⟩⟩
          · obtain ⟨gbar, hgbar⟩ := hQ_sylow.exists_conj_eq (h₁.map_quotient N) (h₂.map_quotient N)
            obtain ⟨g₁, rfl⟩ := QuotientGroup.mk'_surjective N gbar
            let H₁' : Subgroup G' := MulAut.conj g₁ • H₁
            let M : Subgroup G' := (H₂.map q).comap q
            have hM_sylow : SatisfiesPiSylow π M := ih (Nat.card M)
              (hcard ▸ natCard_lt_of_lt_top (hcomap_lt (H₂.map q) (h₂.map_quotient N)))
              M (hG'.subgroup M) rfl
            have hH₁'M : H₁' ≤ M :=
              Subgroup.map_le_iff_le_comap.mp ((conj_smul_map_quotient N g₁ H₁).trans hgbar).le
            have hH₂M : H₂ ≤ M := Subgroup.le_comap_map q H₂
            obtain ⟨m, hm⟩ := hM_sylow.exists_conj_eq
              ((h₁.conj_smul g₁).subgroupOf hH₁'M) (h₂.subgroupOf hH₂M)
            exact ⟨(m : G') * g₁,
              by simp [H₁', mul_smul, conj_smul_eq_of_subgroupOf_eq hH₁'M hH₂M hm]⟩
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact satisfiesPiSylow_of_isPiGroup_compl (IsPiGroup.of_subsingleton πᶜ G')

/-- **Čunihin's Existence Theorem**: every finite $\pi$-soluble group admits a Hall
$\pi$-subgroup. -/
theorem IsPiSolvable.exists_isHallPiSubgroup {π : Set ℕ} {G : Type u} [Group G] [Finite G]
    (hG : IsPiSolvable π G) : ∃ H : Subgroup G, H.IsHallPiSubgroup π :=
  hG.satisfiesPiSylow.exists_isHallPiSubgroup

/-- **Čunihin's Domination Theorem**: in a finite $\pi$-soluble group $G$, every $\pi$-subgroup
$K \le G$ is contained in a Hall $\pi$-subgroup of $G$. -/
theorem IsPiSolvable.exists_le_isHallPiSubgroup {π : Set ℕ} {G : Type u} [Group G] [Finite G]
    (hG : IsPiSolvable π G) {K : Subgroup G} (hK : IsPiGroup π K) :
    ∃ H : Subgroup G, H.IsHallPiSubgroup π ∧ K ≤ H :=
  hG.satisfiesPiSylow.exists_le_isHallPiSubgroup hK

/-- **Čunihin's Conjugacy Theorem**: any two Hall $\pi$-subgroups of a finite $\pi$-soluble group
$G$ are conjugate in $G$. -/
theorem IsPiSolvable.hallPiSubgroup_exists_conj_eq {π : Set ℕ} {G : Type u} [Group G] [Finite G]
    (hG : IsPiSolvable π G) {H₁ H₂ : Subgroup G} (h₁ : H₁.IsHallPiSubgroup π)
    (h₂ : H₂.IsHallPiSubgroup π) : ∃ g : G, MulAut.conj g • H₁ = H₂ :=
  hG.satisfiesPiSylow.exists_conj_eq h₁ h₂

/-- Conjugate-embedding form of Čunihin's theorem: given a fixed Hall $\pi$-subgroup $H$ and any
$\pi$-subgroup $K$ of a finite $\pi$-soluble group $G$, some $G$-conjugate of $K$ lies in $H$. -/
theorem IsPiSolvable.exists_conj_le_isHallPiSubgroup {π : Set ℕ} {G : Type u} [Group G]
    [Finite G] (hG : IsPiSolvable π G) {H K : Subgroup G} (hH : H.IsHallPiSubgroup π)
    (hK : IsPiGroup π K) : ∃ g : G, MulAut.conj g • K ≤ H := by
  obtain ⟨H₀, hH₀, hKH₀⟩ := hG.exists_le_isHallPiSubgroup hK
  obtain ⟨g, rfl⟩ := hG.hallPiSubgroup_exists_conj_eq hH₀ hH
  exact ⟨g, fun _ hx ↦ Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr
    (hKH₀ (Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hx))⟩

/-- In a finite $\pi$-soluble group $G$, the normal core of every Hall $\pi$-subgroup equals
$O_\pi(G)$. -/
theorem IsPiSolvable.normalCore_hallPiSubgroup_eq_piCore {π : Set ℕ} {G : Type u} [Group G]
    [Finite G] (hG : IsPiSolvable π G) {H : Subgroup G} (hH : H.IsHallPiSubgroup π) :
    H.normalCore = Subgroup.piCore π G :=
  hG.satisfiesPiSylow.normalCore_eq_piCore hH

end Group

/-! ### 2. $\pi$-Fitting self-centralizer theorem -/

section CentralizerHelpers

private lemma normal_centralizer_of_normal {G : Type*} [Group G] (S : Subgroup G)
    [hS : S.Normal] : (Subgroup.centralizer (S : Set G)).Normal := by
  refine ⟨fun c hc g ↦ Subgroup.mem_centralizer_iff.mpr fun s hs ↦ ?_⟩
  have hcomm := Subgroup.mem_centralizer_iff.mp hc (g⁻¹ * s * g)
    (by simpa using hS.conj_mem s hs g⁻¹)
  calc
    s * (g * c * g⁻¹) = g * ((g⁻¹ * s * g) * c) * g⁻¹ := by simp [mul_assoc]
    _ = g * (c * (g⁻¹ * s * g)) * g⁻¹ := by rw [hcomm]
    _ = (g * c * g⁻¹) * s := by simp [mul_assoc]

private lemma commutator_le_of_normal_left {G : Type*} [Group G] (A B : Subgroup G)
    [hA : A.Normal] : ⁅A, B⁆ ≤ A :=
  Subgroup.commutator_le.mpr fun a ha b _ ↦ by
    simpa [commutatorElement_def, mul_assoc] using A.mul_mem ha (hA.conj_mem a⁻¹ (A.inv_mem ha) b)

private lemma commutator_le_of_normal_right {G : Type*} [Group G] (A B : Subgroup G)
    [B.Normal] : ⁅A, B⁆ ≤ B :=
  Subgroup.commutator_comm A B ▸ commutator_le_of_normal_left B A

end CentralizerHelpers

namespace Group

open GroupClass

/-- **$\pi$-Fitting Self-Centralizer Theorem**: every finite $\pi$-soluble group $G$ is
$\mathfrak{N}^\pi$-constrained, i.e., $C_G(G_{\mathfrak{N}^\pi}) \le G_{\mathfrak{N}^\pi}$. -/
theorem IsPiSolvable.isLocallyPiNilpotentConstrained {π : Set ℕ} {G : Type u} [Group G]
    [Finite G] (hG : IsPiSolvable π G) : IsFConstrained (locallyPiNilpotentClass.{u} π) G := by
  rw [isFConstrained_iff]
  let ℭ := locallyPiNilpotentClass.{u} π
  let F := fittingRadical ℭ G
  let C := Subgroup.centralizer (F : Set G)
  have hCnorm : C.Normal := normal_centralizer_of_normal F
  by_contra hnot
  let q := QuotientGroup.mk' F
  have hCmap_ne : C.map q ≠ ⊥ := by
    rwa [ne_eq, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  have hCmap_norm : (C.map q).Normal :=
    Subgroup.Normal.map hCnorm q (QuotientGroup.mk'_surjective F)
  obtain ⟨Mbar, hMbar_min, hMbar_le⟩ :=
    Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot (hK := hCmap_norm) hCmap_ne
  have hMbar_norm : Mbar.Normal := hMbar_min.normal
  let M : Subgroup G := Mbar.comap q
  have hMnorm : M.Normal := Subgroup.Normal.comap hMbar_norm q
  let L : Subgroup G := M ⊓ C
  have hLnorm : L.Normal := inferInstance
  have hLmap : L.map q = Mbar :=
    le_antisymm (Subgroup.map_le_iff_le_comap.mpr inf_le_left) fun y hy ↦ by
      obtain ⟨c, hcC, rfl⟩ := Subgroup.mem_map.mp (hMbar_le hy)
      exact ⟨c, ⟨hy, hcC⟩, rfl⟩
  let φ : L →* Mbar := (q.domRestrict L).codRestrict Mbar fun x ↦ x.2.1
  have hφ_ker : φ.ker = F.subgroupOf L := by
    ext x
    exact (Subtype.ext_iff).trans (QuotientGroup.eq_one_iff (x : G))
  have hFL_center : F.subgroupOf L ≤ Subgroup.center L := fun x hx ↦
    Subgroup.mem_center_iff.mpr fun y ↦
      Subtype.ext (Subgroup.mem_centralizer_iff.mp y.2.2 (x : G) hx).symm
  have hL_mem : IsLocallyPiNilpotent π L := by
    rcases Subgroup.IsMinimalNormal.isPGroup_or_isPiGroup_compl_of_isPiSolvable (hG.quotient F)
        hMbar_min with
      ⟨_, _, _, hcomm, _⟩ | hcompl
    · have hLL_F : ⁅L, L⁆ ≤ F := Subgroup.commutator_le.mpr fun a ha b hb ↦ by
        rw [← QuotientGroup.eq_one_iff]
        change q ⁅a, b⁆ = 1
        rw [map_commutatorElement]
        exact commutatorElement_eq_one_iff_mul_comm.mpr
          (congrArg Subtype.val (mul_comm' (⟨q a, ha.1⟩ : Mbar) ⟨q b, hb.1⟩))
      have hFL_bot : ⁅F, L⁆ = ⊥ := by
        rw [Subgroup.commutator_comm, Subgroup.commutator_eq_bot_iff_le_centralizer]
        exact inf_le_right
      have hL_lcs : L.lowerCentralSeries 2 = ⊥ := by
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
          Subgroup.lowerCentralSeries_zero]
        exact le_bot_iff.mp ((Subgroup.commutator_mono_left hLL_F).trans_eq hFL_bot)
      have : Group.IsNilpotent L := Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot hL_lcs
      exact IsLocallyPiNilpotent.of_isNilpotent
    · refine (isLocallyPiNilpotent_iff π L).mpr fun p hpπ hp ↦ ?_
      have : Fact p.Prime := ⟨hp⟩
      let P : Sylow p L := Classical.arbitrary (Sylow p L)
      have hP_pi : IsPiGroup π ((P : Subgroup L).map φ) :=
        ((isPiGroup_singleton_iff_isPGroup.mpr P.isPGroup).mono
          (Set.singleton_subset_iff.mpr hpπ)).map φ
      have hmap_bot : (P : Subgroup L).map φ = ⊥ := eq_bot_of_subsingleton_coe
        (IsPiGroup.subsingleton_of_disjoint disjoint_compl_right hP_pi (hcompl.to_subgroup _))
      have hP_center : (P : Subgroup L) ≤ Subgroup.center L := by
        rw [Subgroup.map_eq_bot_iff, hφ_ker] at hmap_bot
        exact hmap_bot.trans hFL_center
      exact isPNilpotent_of_normalizer_le_centralizer hp P fun x _ ↦
        Subgroup.mem_centralizer_iff.mpr fun y hy ↦
          (Subgroup.mem_center_iff.mp (hP_center hy) x).symm
  have hLF : L ≤ F :=
    le_fittingRadical_of_normal L ((locallyPiNilpotentClass_apply π L).mpr hL_mem)
  exact hMbar_min.ne_bot
    (hLmap ▸ (Subgroup.map_eq_bot_iff L).mpr ((QuotientGroup.ker_mk' F).symm ▸ hLF))

/-- Self-centralizer identity for $F(G) \cap O_\pi(G)$ when $O_{\pi^c}(G) = \bot$: in a finite
$\pi$-soluble group $G$ with trivial $\pi^c$-core,
$C_G(F(G) \cap O_\pi(G)) \le F(G) \cap O_\pi(G)$. -/
theorem IsPiSolvable.centralizer_fittingSubgroup_inf_piCore_le_of_compl_eq_bot
    {π : Set ℕ} {G : Type u} [Group G] [Finite G] (hG : IsPiSolvable π G)
    (hbot : Subgroup.piCore πᶜ G = ⊥) :
    Subgroup.centralizer
        ((Subgroup.fittingSubgroup G ⊓ Subgroup.piCore π G : Subgroup G) : Set G) ≤
      Subgroup.fittingSubgroup G ⊓ Subgroup.piCore π G := by
  have hC := isFConstrained_iff.mp hG.isLocallyPiNilpotentConstrained
  rwa [fittingRadical_locallyPiNilpotentClass_of_piCore_eq_bot hbot] at hC

/-- Self-centralizer corollary for $O_\pi(G)$ when $O_{\pi^c}(G) = \bot$: in a finite
$\pi$-soluble group $G$ with trivial $\pi^c$-core, $C_G(O_\pi(G)) \le O_\pi(G)$. -/
theorem IsPiSolvable.centralizer_piCore_le_of_compl_eq_bot {π : Set ℕ} {G : Type u} [Group G]
    [Finite G] (hG : IsPiSolvable π G) (hbot : Subgroup.piCore πᶜ G = ⊥) :
    Subgroup.centralizer (Subgroup.piCore π G : Set G) ≤ Subgroup.piCore π G :=
  (Subgroup.centralizer_le
      (inf_le_right :
        ((Subgroup.fittingSubgroup G ⊓ Subgroup.piCore π G : Subgroup G) : Set G) ⊆ _)).trans
    ((hG.centralizer_fittingSubgroup_inf_piCore_le_of_compl_eq_bot hbot).trans inf_le_right)

end Group

/-! ### 3. Iranzo–Pérez Monasor theorem on $\mathfrak{N}^\pi$-constrained groups -/

section IranzoHelpers

private lemma isFConstrained_congr {ℭ : GroupClass.{u}} (hℭ : GroupClass.IsFittingClass ℭ)
    {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    Group.IsFConstrained ℭ G ↔ Group.IsFConstrained ℭ H := by
  have hdir : ∀ {A B : Type u} [Group A] [Group B], (A ≃* B) →
      Group.IsFConstrained ℭ A → Group.IsFConstrained ℭ B := by
    intro A B _ _ f hA
    rw [Group.isFConstrained_iff] at hA ⊢
    have hmap := hℭ.fittingRadical_map_equiv f
    refine fun y hy ↦ hmap ▸ ⟨f.symm y, hA (Subgroup.mem_centralizer_iff.mpr fun a ha ↦ ?_),
      f.apply_symm_apply y⟩
    have hfa : f a ∈ (GroupClass.fittingRadical ℭ B : Set B) :=
      hmap ▸ Subgroup.mem_map_of_mem f.toMonoidHom ha
    exact f.injective (by simpa using Subgroup.mem_centralizer_iff.mp hy (f a) hfa)
  exact ⟨hdir e, hdir e.symm⟩

end IranzoHelpers

namespace Group

open GroupClass

/-- Every finite locally $\pi$-nilpotent group is $\mathfrak{N}^\pi$-constrained. -/
theorem IsFConstrained.of_locallyPiNilpotent {π : Set ℕ} {G : Type u} [Group G] [Finite G]
    (hG : IsLocallyPiNilpotent π G) : IsFConstrained (locallyPiNilpotentClass.{u} π) G := by
  rw [isFConstrained_iff,
    (isNonemptyFittingClass_locallyPiNilpotentClass π).fittingRadical_eq_top_iff.mpr
      ((locallyPiNilpotentClass_apply π G).mpr hG)]
  exact le_top

/-- **Iranzo–Pérez Monasor Theorem (normal-subgroup closure)**: every normal subgroup
$N \trianglelefteq G$ of a finite $\mathfrak{N}^\pi$-constrained group $G$ is
$\mathfrak{N}^\pi$-constrained. -/
theorem IsFConstrained.normal_locallyPiNilpotent {π : Set ℕ} {G : Type u} [Group G] [Finite G]
    (hG : IsFConstrained (locallyPiNilpotentClass.{u} π) G) (N : Subgroup G) [N.Normal] :
    IsFConstrained (locallyPiNilpotentClass.{u} π) N := by
  let ℭ := locallyPiNilpotentClass.{u} π
  have hFit : IsNonemptyFittingClass ℭ := isNonemptyFittingClass_locallyPiNilpotentClass π
  rw [isFConstrained_iff] at hG ⊢
  rw [hFit.fittingRadical_of_normal N]
  let F := fittingRadical ℭ G
  let FN : Subgroup G := F ⊓ N
  have hFN_norm : FN.Normal := inferInstance
  let K : Subgroup G := N ⊓ Subgroup.centralizer (FN : Set G)
  have hC_norm : (Subgroup.centralizer (FN : Set G)).Normal := normal_centralizer_of_normal FN
  have hK_norm : K.Normal := inferInstance
  have hFK_le : ⁅F, K⁆ ≤ FN :=
    le_inf (commutator_le_of_normal_left F K)
      ((Subgroup.commutator_mono_right inf_le_left).trans (commutator_le_of_normal_right F N))
  have hFN_K : ⁅FN, K⁆ = ⊥ := by
    rw [Subgroup.commutator_comm, Subgroup.commutator_eq_bot_iff_le_centralizer]
    exact inf_le_right
  have hFKK_bot : ⁅⁅F, K⁆, K⁆ = ⊥ :=
    le_bot_iff.mp ((Subgroup.commutator_mono_left hFK_le).trans_eq hFN_K)
  have hKK_FN : ⁅K, K⁆ ≤ FN := le_inf
    ((Subgroup.commutator_self_le_centralizer_of_commutator_commutator_eq_bot hFKK_bot).trans hG)
    ((Subgroup.commutator_le_self K).trans inf_le_left)
  have hK_lcs : K.lowerCentralSeries 2 = ⊥ := by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
      Subgroup.lowerCentralSeries_zero]
    exact le_bot_iff.mp ((Subgroup.commutator_mono_left hKK_FN).trans_eq hFN_K)
  have : Group.IsNilpotent K := Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot hK_lcs
  have hKF : K ≤ F := le_fittingRadical_of_normal K
    ((locallyPiNilpotentClass_apply π K).mpr IsLocallyPiNilpotent.of_isNilpotent)
  exact fun y hy ↦ hKF ⟨y.2, Subgroup.mem_centralizer_iff.mpr fun z hz ↦
    congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hy ⟨z, hz.2⟩ hz.1)⟩

/-- Every subnormal subgroup $K \trianglelefteq\trianglelefteq G$ of a finite
$\mathfrak{N}^\pi$-constrained group $G$ is $\mathfrak{N}^\pi$-constrained. -/
theorem IsFConstrained.isSubnormal_locallyPiNilpotent {π : Set ℕ} {G : Type u} [Group G]
    [Finite G] (hG : IsFConstrained (locallyPiNilpotentClass.{u} π) G) {K : Subgroup G}
    (hK : K.IsSubnormal) : IsFConstrained (locallyPiNilpotentClass.{u} π) K := by
  have hFit := (isNonemptyFittingClass_locallyPiNilpotentClass.{u} π).isFittingClass
  induction hK with
  | top => exact (isFConstrained_congr hFit Subgroup.topEquiv).mpr hG
  | step A B hAB _ hAnorm ih =>
    have : (A.subgroupOf B).Normal := hAnorm
    exact (isFConstrained_congr hFit (Subgroup.subgroupOfEquivOfLe hAB)).mp
      (ih.normal_locallyPiNilpotent (A.subgroupOf B))

end Group

namespace GroupClass

/-- The class $\mathfrak{C}^\pi$ of $\mathfrak{N}^\pi$-constrained groups
(`Group.IsFConstrained (locallyPiNilpotentClass π) G`). -/
def locallyPiNilpotentConstrainedClass (π : Set ℕ) : GroupClass.{u} :=
  fun G _ ↦ Group.IsFConstrained (locallyPiNilpotentClass.{u} π) G

/-- Definitional expansion of `GroupClass.locallyPiNilpotentConstrainedClass`. -/
theorem locallyPiNilpotentConstrainedClass_def (π : Set ℕ) :
    locallyPiNilpotentConstrainedClass.{u} π =
      fun (G : Type u) [Group G] ↦ Group.IsFConstrained (locallyPiNilpotentClass.{u} π) G := by
  rfl

/-- Membership characterization for `GroupClass.locallyPiNilpotentConstrainedClass`. -/
@[simp, grind =]
theorem locallyPiNilpotentConstrainedClass_apply (π : Set ℕ) (G : Type u) [Group G] :
    locallyPiNilpotentConstrainedClass π G ↔
      Group.IsFConstrained (locallyPiNilpotentClass.{u} π) G := by
  rfl

/-- `locallyPiNilpotentConstrainedClass π` is isomorphism-closed (`IsGroupClass`). -/
theorem isGroupClass_locallyPiNilpotentConstrainedClass (π : Set ℕ) :
    IsGroupClass (locallyPiNilpotentConstrainedClass.{u} π) := by
  refine isGroupClass_iff.mpr ⟨fun G _ _ ↦ ?_, fun e hG ↦ ?_⟩
  · rw [locallyPiNilpotentConstrainedClass_apply, Group.isFConstrained_iff]
    exact fun x _ ↦ Subsingleton.elim x 1 ▸ (fittingRadical _ G).one_mem
  · rw [locallyPiNilpotentConstrainedClass_apply] at hG ⊢
    exact (isFConstrained_congr
      (isNonemptyFittingClass_locallyPiNilpotentClass.{u} π).isFittingClass e).mp hG

/-- `locallyPiNilpotentConstrainedClass π` is closed under normal subgroups of finite groups
(`IsSnClosed`). -/
theorem isSnClosed_locallyPiNilpotentConstrainedClass (π : Set ℕ) :
    IsSnClosed (locallyPiNilpotentConstrainedClass.{u} π) := by
  rw [isSnClosed_iff]
  intro G _ _ N _ hG
  rw [locallyPiNilpotentConstrainedClass_apply] at hG ⊢
  exact hG.normal_locallyPiNilpotent N

private lemma isFConstrained_of_sup_eq_top {π : Set ℕ} {M : Type u} [Group M] [Finite M]
    (M₁ M₂ : Subgroup M) [M₁.Normal] [M₂.Normal] (hsup : M₁ ⊔ M₂ = ⊤)
    (h₁ : Group.IsFConstrained (locallyPiNilpotentClass.{u} π) M₁)
    (h₂ : Group.IsFConstrained (locallyPiNilpotentClass.{u} π) M₂) :
    Group.IsFConstrained (locallyPiNilpotentClass.{u} π) M := by
  let ℭ := locallyPiNilpotentClass.{u} π
  have hFit : IsNonemptyFittingClass ℭ := isNonemptyFittingClass_locallyPiNilpotentClass π
  rw [Group.isFConstrained_iff] at h₁ h₂ ⊢
  let F := fittingRadical ℭ M
  let C := Subgroup.centralizer (F : Set M)
  have hC_norm : C.Normal := normal_centralizer_of_normal F
  have hFC_bot : ⁅F, C⁆ = ⊥ := by
    rw [Subgroup.commutator_comm, Subgroup.commutator_eq_bot_iff_le_centralizer]
  have hcent_i : ∀ (N : Subgroup M) [N.Normal],
      Subgroup.centralizer (fittingRadical ℭ N : Set N) ≤ fittingRadical ℭ N →
        ⁅C, C⁆ ≤ Subgroup.centralizer (N : Set M) := by
    intro N _ hN
    rw [hFit.fittingRadical_of_normal N] at hN
    have hCN_le : C ⊓ N ≤ F := fun x ⟨hxC, hxN⟩ ↦ by
      have hxcent : (⟨x, hxN⟩ : N) ∈ Subgroup.centralizer (F.subgroupOf N : Set N) :=
        Subgroup.mem_centralizer_iff.mpr fun z hz ↦
          Subtype.ext (Subgroup.mem_centralizer_iff.mp hxC (z : M) hz)
      exact hN hxcent
    have hNC_le : ⁅N, C⁆ ≤ F :=
      (le_inf (commutator_le_of_normal_right N C) (commutator_le_of_normal_left N C)).trans hCN_le
    exact Subgroup.commutator_self_le_centralizer_of_commutator_commutator_eq_bot
      (le_bot_iff.mp ((Subgroup.commutator_mono_left hNC_le).trans_eq hFC_bot))
  have hCC_M₁ : ⁅C, C⁆ ≤ Subgroup.centralizer (M₁ : Set M) := hcent_i M₁ h₁
  have hCC_M₂ : ⁅C, C⁆ ≤ Subgroup.centralizer (M₂ : Set M) := hcent_i M₂ h₂
  have hCC_center : ⁅C, C⁆ ≤ Subgroup.centralizer (C : Set M) := fun z hz ↦ by
    have hM₁_z : M₁ ≤ Subgroup.centralizer ({z} : Set M) := fun m hm ↦
      Subgroup.mem_centralizer_iff.mpr fun w hw ↦
        (Set.mem_singleton_iff.mp hw ▸ Subgroup.mem_centralizer_iff.mp (hCC_M₁ hz) m hm).symm
    have hM₂_z : M₂ ≤ Subgroup.centralizer ({z} : Set M) := fun m hm ↦
      Subgroup.mem_centralizer_iff.mpr fun w hw ↦
        (Set.mem_singleton_iff.mp hw ▸ Subgroup.mem_centralizer_iff.mp (hCC_M₂ hz) m hm).symm
    have htop_z : (⊤ : Subgroup M) ≤ Subgroup.centralizer ({z} : Set M) :=
      hsup ▸ sup_le hM₁_z hM₂_z
    exact Subgroup.mem_centralizer_iff.mpr fun c _ ↦
      (Subgroup.mem_centralizer_iff.mp (htop_z (Subgroup.mem_top c)) z rfl).symm
  have hC_lcs : C.lowerCentralSeries 2 = ⊥ := by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
      Subgroup.lowerCentralSeries_zero]
    exact Subgroup.commutator_eq_bot_iff_le_centralizer.mpr hCC_center
  have : Group.IsNilpotent C := Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot hC_lcs
  exact le_fittingRadical_of_normal C
    ((locallyPiNilpotentClass_apply π C).mpr Group.IsLocallyPiNilpotent.of_isNilpotent)

/-- `locallyPiNilpotentConstrainedClass π` is closed under normal joins in finite groups
(`IsNormalJoinClosed`). -/
theorem isNormalJoinClosed_locallyPiNilpotentConstrainedClass (π : Set ℕ) :
    IsNormalJoinClosed (locallyPiNilpotentConstrainedClass.{u} π) := by
  rw [isNormalJoinClosed_iff]
  intro G _ _ N₁ N₂ _ _ hN₁ hN₂
  rw [locallyPiNilpotentConstrainedClass_apply] at hN₁ hN₂ ⊢
  let M : Subgroup G := N₁ ⊔ N₂
  let M₁ : Subgroup M := N₁.subgroupOf M
  let M₂ : Subgroup M := N₂.subgroupOf M
  have hM₁_norm : M₁.Normal := Subgroup.normal_subgroupOf
  have hM₂_norm : M₂.Normal := Subgroup.normal_subgroupOf
  have hFit := (isNonemptyFittingClass_locallyPiNilpotentClass.{u} π).isFittingClass
  have hsup_M : M₁ ⊔ M₂ = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    change x ∈ (N₁ ⊔ N₂ : Subgroup G) at hx
    rw [← SetLike.mem_coe, Subgroup.mul_normal N₁ N₂] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact Subgroup.mul_mem _
      (Subgroup.mem_sup_left (show (⟨a, Subgroup.mem_sup_left ha⟩ : M) ∈ M₁ from ha))
      (Subgroup.mem_sup_right (show (⟨b, Subgroup.mem_sup_right hb⟩ : M) ∈ M₂ from hb))
  exact isFConstrained_of_sup_eq_top M₁ M₂ hsup_M
    ((isFConstrained_congr hFit (Subgroup.subgroupOfEquivOfLe le_sup_left)).mpr hN₁)
    ((isFConstrained_congr hFit (Subgroup.subgroupOfEquivOfLe le_sup_right)).mpr hN₂)

/-- **Iranzo–Pérez Monasor Theorem**: for every set $\pi \subseteq \mathbb{N}$, the class
$\mathfrak{C}^\pi$ of $\mathfrak{N}^\pi$-constrained groups is a nonempty Fitting class. -/
theorem isNonemptyFittingClass_locallyPiNilpotentConstrainedClass (π : Set ℕ) :
    IsNonemptyFittingClass (locallyPiNilpotentConstrainedClass.{u} π) :=
  isNonemptyFittingClass_iff.mpr
    ⟨isGroupClass_locallyPiNilpotentConstrainedClass π,
      isSnClosed_locallyPiNilpotentConstrainedClass π,
      isNormalJoinClosed_locallyPiNilpotentConstrainedClass π⟩

/-- The bundled nonempty Fitting class $\mathfrak{C}^\pi$ of $\mathfrak{N}^\pi$-constrained
groups. -/
def locallyPiNilpotentConstrainedFittingClass (π : Set ℕ) : FittingClass.{u} :=
  ⟨locallyPiNilpotentConstrainedClass π,
    isNonemptyFittingClass_locallyPiNilpotentConstrainedClass π⟩

/-- Underlying group class of `GroupClass.locallyPiNilpotentConstrainedFittingClass`. -/
@[simp]
theorem coe_locallyPiNilpotentConstrainedFittingClass (π : Set ℕ) :
    (locallyPiNilpotentConstrainedFittingClass.{u} π : GroupClass.{u}) =
      locallyPiNilpotentConstrainedClass.{u} π := by
  rfl

/-! ### 4. Domain-authentic `[Nontrivial]` separation witness on $A_5$ -/

private lemma natCard_alternatingGroup_fin_five : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  have hmul := (alternatingGroup (Fin 5)).card_mul_index
  rw [alternatingGroup.index_eq_two, Nat.card_perm, Nat.card_fin] at hmul
  have h120 : Nat.factorial 5 = 120 := by decide
  omega

/-- **Separation witness on $A_5$** at $\pi = \{2\}$ and $\pi = \{7\}$:
- $A_5$ is nontrivial;
- at $\pi = \{2\}$, $A_5$ is neither $\{2\}$-soluble nor $\mathfrak{N}^{\{2\}}$-constrained, with
  $(A_5)_{\mathfrak{N}^{\{2\}}} = \bot$;
- at $\pi = \{7\}$, $A_5$ is both $\{7\}$-soluble and $\mathfrak{N}^{\{7\}}$-constrained, with
  $(A_5)_{\mathfrak{N}^{\{7\}}} = \top$. -/
private theorem witness_piConstraint_alternatingGroup_fin_five :
    Nontrivial (alternatingGroup (Fin 5)) ∧
      ¬ Group.IsPiSolvable ({2} : Set ℕ) (alternatingGroup (Fin 5)) ∧
      fittingRadical (locallyPiNilpotentClass.{0} ({2} : Set ℕ)) (alternatingGroup (Fin 5)) = ⊥ ∧
      ¬ Group.IsFConstrained (locallyPiNilpotentClass.{0} ({2} : Set ℕ))
          (alternatingGroup (Fin 5)) ∧
      Group.IsPiSolvable ({7} : Set ℕ) (alternatingGroup (Fin 5)) ∧
      fittingRadical (locallyPiNilpotentClass.{0} ({7} : Set ℕ)) (alternatingGroup (Fin 5)) = ⊤ ∧
      Group.IsFConstrained (locallyPiNilpotentClass.{0} ({7} : Set ℕ))
          (alternatingGroup (Fin 5)) := by
  let A5 := alternatingGroup (Fin 5)
  have hsimple : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  have hnot2solv : ¬ Group.IsPiSolvable ({2} : Set ℕ) A5 :=
    (Group.isPiSolvable_singleton_iff Nat.prime_two).not.mpr
      Group.not_isPSolvable_two_alternatingGroup_fin_five
  have hrad2 : fittingRadical (locallyPiNilpotentClass.{0} ({2} : Set ℕ)) A5 = ⊥ := by
    rcases hsimple.eq_bot_or_eq_top_of_normal
        (fittingRadical (locallyPiNilpotentClass.{0} ({2} : Set ℕ)) A5) with hbot | htop
    · exact hbot
    · exfalso
      have hFit2 := isNonemptyFittingClass_locallyPiNilpotentClass.{0} ({2} : Set ℕ)
      have hloc : Group.IsLocallyPiNilpotent ({2} : Set ℕ) A5 :=
        (locallyPiNilpotentClass_apply ({2} : Set ℕ) A5).mp
          (hFit2.fittingRadical_eq_top_iff.mp htop)
      exact hnot2solv hloc.isPiSolvable
  have hnot2c : ¬ Group.IsFConstrained (locallyPiNilpotentClass.{0} ({2} : Set ℕ)) A5 := by
    rw [Group.isFConstrained_iff, hrad2]
    refine fun hle ↦ top_ne_bot (le_bot_iff.mp (le_trans (fun _ _ x hx ↦ ?_) hle))
    rw [SetLike.mem_coe, Subgroup.mem_bot] at hx
    simp [hx]
  have h7compl : IsPiGroup ({7}ᶜ : Set ℕ) A5 := by
    refine isPiGroup_iff_prime_dvd_card.mpr fun p _ hdvd hp7 ↦ ?_
    rw [natCard_alternatingGroup_fin_five] at hdvd
    rw [Set.mem_singleton_iff] at hp7
    subst hp7
    omega
  have h7solv : Group.IsPiSolvable ({7} : Set ℕ) A5 :=
    Group.IsPiSolvable.of_isPiGroup_compl h7compl
  have h7loc : Group.IsLocallyPiNilpotent ({7} : Set ℕ) A5 := by
    have hp7 : Nat.Prime 7 := by decide
    have : Fact (Nat.Prime 7) := ⟨hp7⟩
    rw [Group.isLocallyPiNilpotent_singleton_iff hp7,
      ← Group.isPiNilpotent_singleton_iff_isPNilpotent, Group.isPiNilpotent_iff]
    have hcore_top : Subgroup.piCore ({7}ᶜ : Set ℕ) A5 = ⊤ :=
      top_unique (Subgroup.le_piCore_of_isPiGroup (h7compl.of_equiv Subgroup.topEquiv.symm))
    have : Subsingleton (A5 ⧸ Subgroup.piCore ({7}ᶜ : Set ℕ) A5) := by
      rw [hcore_top]
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective ⊤ a
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective ⊤ b
      exact QuotientGroup.eq.mpr (Subgroup.mem_top _)
    exact IsPiGroup.of_subsingleton _ _
  have hrad7 : fittingRadical (locallyPiNilpotentClass.{0} ({7} : Set ℕ)) A5 = ⊤ :=
    (isNonemptyFittingClass_locallyPiNilpotentClass ({7} : Set ℕ)).fittingRadical_eq_top_iff.mpr
      ((locallyPiNilpotentClass_apply ({7} : Set ℕ) A5).mpr h7loc)
  exact ⟨inferInstance, hnot2solv, hrad2, hnot2c, h7solv, hrad7,
    h7solv.isLocallyPiNilpotentConstrained⟩

end GroupClass

end PaperLib
