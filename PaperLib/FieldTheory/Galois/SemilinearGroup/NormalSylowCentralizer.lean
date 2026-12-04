/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.Galois.SemilinearGroup.EnvelopingSubring
public import Mathlib.GroupTheory.Sylow

import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# Normal Sylow Point Centralizers and Hall–Higman Prime-Power Rigidity

Building on `PaperLib.SemilinearGroup.actionImage`,
`PaperLib.SemilinearGroup.actionImageOfEquiv`, and
`PaperLib.SemilinearGroup.IsIrreducibleAddSubgroupAction`, this module develops distributive group
actions whose nonzero point stabilizers contain normal Sylow $s$-subgroups
(`PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers`), together with Hall–Higman
fixed-point partitioning and elementary-abelian prime-power rigidity. All results are proved
unconditionally under standard Lean axioms:

1. **Pointwise normal Sylow $s$-centralizers and transfer**: we define
   `PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` for a distributive group action of
   $H$ on an abelian group $A$, prove descent to `PaperLib.SemilinearGroup.actionImage` for
   finite $H$ and prime $s$, and establish invariance under equivariant pairs of group and
   additive isomorphisms as well as transport to `PaperLib.SemilinearGroup.actionImageOfEquiv`.
2. **Semilinear stabilizer cardinalities and concrete examples**: we compute the action image and
   point stabilizers of $\Gamma(R)$ over any ring $R$, prove $|\mathbf{C}_{\Gamma(F)}(v)| =
   \dim_{\mathbb{F}_p}(F)$ for nonzero $v \in F$ over a finite field $F$ of characteristic $p$, and
   exhibit concrete positive and negative examples via $\Gamma(\mathrm{GF}(4))$ (at $s = 2$) and
   $(\mathbb{Z}/3\mathbb{Z})^\times$ (at $s = 2$).
3. **Sylow centralizer partition and Hall–Higman prime-power rigidity**: for a finite group $H$
   acting on $A$ with normal Sylow $s$-centralizers ($s$ prime), every $a \in A \setminus \{0\}$ is
   fixed by a unique Sylow $s$-subgroup of $\overline{H}$, yielding the fixed-point partition
   identities $|B| - 1 = |\mathrm{Syl}_s(\overline{H})| (|B \cap \mathbf{C}_A(\overline{S})| - 1)$
   and $|A| - 1 = |\mathrm{Syl}_s(\overline{H})| (|\mathbf{C}_A(\overline{S})| - 1)$. When $A$ is
   finite and $s \mid |\overline{H}|$, this forces $|\mathrm{Syl}_s(\overline{H})| > 1$,
   irreducibility on additive subgroups of $A$, and—when $A$ is nontrivial—elementary-abelian
   prime-power order $|A| = p^n$ with $n \ge 2$ for $p = \mathrm{minFac}(|A|)$.
4. **Coprimality to the multiplication subgroup**: when a finite group $H$ acts on a nontrivial
   abelian group $A$ with normal Sylow $s$-centralizers ($s$ prime) and $e : A \simeq_+ R$ is an
   additive equivalence with a ring $R$ without zero divisors, $s$ does not divide
   $|\overline{H}_e \cap \Gamma_0(R)|$.

## Main definitions

* `PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers`: pointwise normal Sylow
  $s$-centralizer condition for a distributive action on an abelian group.
* `PaperLib.SemilinearGroup.sylowActionImageFixing`: the unique Sylow $s$-subgroup of
  $\overline{H} = \mathrm{actionImage}(H, A)$ fixing a given nonzero element $a \in A$.

## Main results

* `PaperLib.SemilinearGroup.hasNormalSylowInPointCentralizers_iff`,
  `PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers.exists_sylow`,
  `PaperLib.SemilinearGroup.hasNormalSylowInPointCentralizers_of_subsingleton`,
  `PaperLib.SemilinearGroup.hasNormalSylowInPointCentralizers_one`,
  `PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers.actionImage`,
  `PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers.of_equiv`,
  `PaperLib.SemilinearGroup.hasNormalSylowInPointCentralizers_congr`,
  `PaperLib.SemilinearGroup.hasNormalSylowInPointCentralizers_actionImageOfEquiv_iff`:
  characterization, boundary cases, and transfer across action images and equivariant equivalences.
* `PaperLib.SemilinearGroup.actionImage_semilinearGroup_eq`,
  `PaperLib.SemilinearGroup.stabilizer_semilinearGroup_map_subtype`,
  `PaperLib.SemilinearGroup.card_stabilizer_semilinearGroup`,
  `PaperLib.SemilinearGroup.hasNormalSylowInPointCentralizers_semilinearGroup_galoisField_two_two`,
  `PaperLib.SemilinearGroup.two_dvd_card_actionImage_semilinearGroup_galoisField_two_two`,
  `PaperLib.SemilinearGroup.not_hasNormalSylowInPointCentralizers_units_zmod_three`: stabilizer
  formulas for $\Gamma(R)$ and $\Gamma(F)$, together with concrete positive and negative examples.
* `PaperLib.SemilinearGroup.existsUnique_sylow_actionImage_fixes`,
  `PaperLib.SemilinearGroup.card_fixedAddSubgroup_sylow_eq`,
  `PaperLib.SemilinearGroup.card_inf_fixedAddSubgroup_sylow_eq_of_invariant`,
  `PaperLib.SemilinearGroup.card_addSubgroup_sub_one_eq_card_sylow_mul_sub_one`,
  `PaperLib.SemilinearGroup.card_sub_one_eq_card_sylow_mul_card_fixedAddSubgroup_sub_one`,
  `PaperLib.SemilinearGroup.one_lt_card_fixedAddSubgroup_sylow`,
  `PaperLib.SemilinearGroup.one_lt_card_sylow_actionImage`: unique Sylow fixed-point assignment on
  $A \setminus \{0\}$ and Sylow centralizer fixed-point partition formulas.
* `PaperLib.SemilinearGroup.eq_bot_or_eq_top_of_invariant_of_hasNormalSylowInPointCentralizers`,
  `PaperLib.SemilinearGroup.isIrreducibleAddSubgroupAction_of_hasNormalSylowInPointCentralizers`,
  `PaperLib.SemilinearGroup.minFac_card_nsmul_eq_zero_of_hasNormalSylowInPointCentralizers`,
  `PaperLib.SemilinearGroup.exists_prime_exponent_of_hasNormalSylowInPointCentralizers`,
  `PaperLib.SemilinearGroup.isPGroup_minFac_card_of_hasNormalSylowInPointCentralizers`,
  `PaperLib.SemilinearGroup.exists_card_eq_minFac_pow_of_hasNormalSylowInPointCentralizers`,
  `PaperLib.SemilinearGroup.exists_isPGroup_of_hasNormalSylowInPointCentralizers`,
  `PaperLib.SemilinearGroup.exists_prime_card_eq_pow_of_hasNormalSylowInPointCentralizers`:
  irreducibility on additive subgroups and elementary-abelian prime-power order $|A| = p^n$
  ($n \ge 2$).
* `PaperLib.SemilinearGroup.not_dvd_card_inf_of_hasNormalSylowInPointCentralizers`: coprimality
  $s \nmid |\overline{H}_e \cap \Gamma_0(R)|$ over rings without zero divisors.

## References

* [D. Gorenstein, *Finite Groups*][Gorenstein1968] (2007), AMS Chelsea Publishing Series, vol. 301,
  Ch. 1, Ch. 3, Ch. 11, ISBN 978-0-8218-4342-0.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Springer New York, NY, Ch. I,
  Ch. V--VI, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

Sylow subgroup, point stabilizer, semilinear group, Hall-Higman, elementary abelian group
-/

public section

namespace PaperLib.SemilinearGroup

section NormalSylowTransfer

section DefAndActionImage

variable {H A : Type*} [Group H] [AddCommGroup A] [DistribMulAction H A]

variable (H A) in
/-- A group $H$ acting distributively by additive automorphisms on an abelian group $A$ satisfies
the pointwise normal Sylow $s$-centralizer condition (`s : ℕ`) if for every nonzero
$a \in A \setminus \{0\}$, the point stabilizer $\mathbf{C}_H(a)$ contains a Sylow $s$-subgroup of
$H$ as a normal subgroup. -/
def HasNormalSylowInPointCentralizers (s : ℕ) : Prop :=
  ∀ a : A, a ≠ 0 → ∃ S : Sylow s H,
    S.toSubgroup ≤ MulAction.stabilizer H a ∧
      (S.toSubgroup.subgroupOf (MulAction.stabilizer H a)).Normal

/-- Definitional unfolding of `PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers`. -/
lemma hasNormalSylowInPointCentralizers_def (s : ℕ) :
    HasNormalSylowInPointCentralizers H A s =
      (∀ a : A, a ≠ 0 → ∃ S : Sylow s H,
        S.toSubgroup ≤ MulAction.stabilizer H a ∧
          (S.toSubgroup.subgroupOf (MulAction.stabilizer H a)).Normal) := by
  rfl

/-- Characterization of `PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers`: every nonzero
$a \in A \setminus \{0\}$ has a Sylow $s$-subgroup of $H$ contained as a normal subgroup in its
point stabilizer. -/
theorem hasNormalSylowInPointCentralizers_iff {s : ℕ} :
    HasNormalSylowInPointCentralizers H A s ↔
      ∀ a : A, a ≠ 0 → ∃ S : Sylow s H,
        S.toSubgroup ≤ MulAction.stabilizer H a ∧
          (S.toSubgroup.subgroupOf (MulAction.stabilizer H a)).Normal := by
  exact Iff.rfl

/-- Extracting a normal Sylow $s$-subgroup inside the point stabilizer of a nonzero element from
`PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers`. -/
theorem HasNormalSylowInPointCentralizers.exists_sylow {s : ℕ}
    (hnorm : HasNormalSylowInPointCentralizers H A s) {a : A} (ha : a ≠ 0) :
    ∃ S : Sylow s H,
      S.toSubgroup ≤ MulAction.stabilizer H a ∧
        (S.toSubgroup.subgroupOf (MulAction.stabilizer H a)).Normal := by
  exact hnorm a ha

/-- Every distributive action on a subsingleton abelian group satisfies
`PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers`. -/
@[simp] theorem hasNormalSylowInPointCentralizers_of_subsingleton [Subsingleton A] (s : ℕ) :
    HasNormalSylowInPointCentralizers H A s :=
  fun a ha ↦ (ha (Subsingleton.elim a 0)).elim

/-- Every distributive action satisfies
`PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` at $s = 1$. -/
@[simp] theorem hasNormalSylowInPointCentralizers_one :
    HasNormalSylowInPointCentralizers H A 1 := by
  intro a _
  obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow 1 H))
  have hbot : S.toSubgroup = ⊥ := Sylow.eq_bot_of_one S
  refine ⟨S, hbot.symm ▸ bot_le, ?_⟩
  have hsub : S.toSubgroup.subgroupOf (MulAction.stabilizer H a) = ⊥ := by
    ext x
    simp [hbot]
  rw [hsub]
  infer_instance

/-- If a finite group $H$ acting distributively on an abelian group $A$ satisfies
`PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` for a prime $s$, then its action image
$\overline{H} = \mathrm{actionImage}(H, A)$ also satisfies
`PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` on $A$ for $s$. -/
theorem HasNormalSylowInPointCentralizers.actionImage [Finite H] {s : ℕ} [Fact s.Prime]
    (hnorm : HasNormalSylowInPointCentralizers H A s) :
    HasNormalSylowInPointCentralizers (actionImage H A) A s := by
  intro a ha
  obtain ⟨S, hS_le, hS_norm⟩ := hnorm.exists_sylow ha
  let φ : H →* A ≃ₗ[ℤ] A := distribMulActionToIntLinearEquiv H A
  let π : H →* PaperLib.SemilinearGroup.actionImage H A := φ.rangeRestrict
  have hπ_surj : Function.Surjective π := φ.rangeRestrict_surjective
  have hπ_smul : ∀ h : H, π h • a = h • a := fun h ↦ distribMulActionToIntLinearEquiv_apply h a
  let Ka : Subgroup H := MulAction.stabilizer H a
  let Kbar : Subgroup (PaperLib.SemilinearGroup.actionImage H A) :=
    MulAction.stabilizer (PaperLib.SemilinearGroup.actionImage H A) a
  let Sbar : Sylow s (PaperLib.SemilinearGroup.actionImage H A) := S.mapSurjective hπ_surj
  have hSbar_coe : (Sbar : Subgroup (PaperLib.SemilinearGroup.actionImage H A)) =
      (S : Subgroup H).map π :=
    S.coe_mapSurjective hπ_surj
  have hSbar_le : (Sbar : Subgroup (PaperLib.SemilinearGroup.actionImage H A)) ≤ Kbar := by
    rintro _ ⟨h, hhS, rfl⟩
    rw [MulAction.mem_stabilizer_iff, hπ_smul]
    exact hS_le hhS
  let πa : Ka →* Kbar := π.stabilizerMap a hπ_smul
  have hπa_surj : Function.Surjective πa := MonoidHom.stabilizerMap_surjective π hπ_surj a hπ_smul
  have hmap_S : ((S : Subgroup H).subgroupOf Ka).map πa =
      (Sbar : Subgroup (PaperLib.SemilinearGroup.actionImage H A)).subgroupOf Kbar := by
    ext ⟨g, hg⟩
    rw [Subgroup.mem_map, Subgroup.mem_subgroupOf, hSbar_coe, Subgroup.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hxS, hxg⟩
      exact ⟨x.1, hxS,
        (MonoidHom.stabilizerMap_apply π a hπ_smul x).symm.trans (congrArg Subtype.val hxg)⟩
    · rintro ⟨h, hhS, hhg⟩
      refine ⟨⟨h, hS_le hhS⟩, hhS, Subtype.ext ?_⟩
      exact (MonoidHom.stabilizerMap_apply π a hπ_smul ⟨h, hS_le hhS⟩).trans hhg
  refine ⟨Sbar, hSbar_le, ?_⟩
  rw [← hmap_S]
  exact hS_norm.map πa hπa_surj

end DefAndActionImage

/-- Forward transfer of `PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` along a pair
of group and additive isomorphisms intertwining two distributive group actions. -/
theorem HasNormalSylowInPointCentralizers.of_equiv {H₁ A₁ H₂ A₂ : Type*}
    [Group H₁] [AddCommGroup A₁] [DistribMulAction H₁ A₁]
    [Group H₂] [AddCommGroup A₂] [DistribMulAction H₂ A₂] {s : ℕ}
    (eH : H₁ ≃* H₂) (eA : A₁ ≃+ A₂) (heq : ∀ (h : H₁) (a : A₁), eA (h • a) = eH h • eA a)
    (h1 : HasNormalSylowInPointCentralizers H₁ A₁ s) :
    HasNormalSylowInPointCentralizers H₂ A₂ s := by
  intro a₂ ha₂
  have ha₁ : eA.symm a₂ ≠ 0 := AddEquivClass.map_ne_zero_iff.mpr ha₂
  obtain ⟨S₁, hS₁_le, hS₁_norm⟩ := h1.exists_sylow ha₁
  have hrange : (S₁ : Subgroup H₁) ≤ eH.symm.toMonoidHom.range :=
    le_top.trans (MonoidHom.range_eq_top.mpr eH.symm.surjective).ge
  let S₂ : Sylow s H₂ := S₁.comapOfInjective eH.symm.toMonoidHom eH.symm.injective hrange
  have hstab : ∀ h₂ : H₂, h₂ ∈ MulAction.stabilizer H₂ a₂ ↔
      eH.symm h₂ ∈ MulAction.stabilizer H₁ (eA.symm a₂) := by
    intro h₂
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff]
    refine ⟨fun hh₂ ↦ eA.injective ?_, fun hh₁ ↦ ?_⟩
    · rw [heq, eH.apply_symm_apply, eA.apply_symm_apply, hh₂]
    · have hh := congrArg eA hh₁
      rwa [heq, eH.apply_symm_apply, eA.apply_symm_apply] at hh
  have hS₂_le : (S₂ : Subgroup H₂) ≤ MulAction.stabilizer H₂ a₂ :=
    fun h₂ hh₂ ↦ (hstab h₂).mpr (hS₁_le hh₂)
  refine ⟨S₂, hS₂_le, ?_⟩
  let φ : MulAction.stabilizer H₂ a₂ →* MulAction.stabilizer H₁ (eA.symm a₂) :=
    { toFun := fun x ↦ ⟨eH.symm x.1, (hstab x.1).mp x.2⟩
      map_one' := Subtype.ext (map_one eH.symm)
      map_mul' := fun x y ↦ Subtype.ext (map_mul eH.symm x.1 y.1) }
  have hcomap : (S₂ : Subgroup H₂).subgroupOf (MulAction.stabilizer H₂ a₂) =
      ((S₁ : Subgroup H₁).subgroupOf (MulAction.stabilizer H₁ (eA.symm a₂))).comap φ := rfl
  rw [hcomap]
  exact hS₁_norm.comap φ

/-- Equivalence invariance of `PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` under
group and additive isomorphisms intertwining two distributive group actions. -/
theorem hasNormalSylowInPointCentralizers_congr {H₁ A₁ H₂ A₂ : Type*}
    [Group H₁] [AddCommGroup A₁] [DistribMulAction H₁ A₁]
    [Group H₂] [AddCommGroup A₂] [DistribMulAction H₂ A₂] {s : ℕ}
    (eH : H₁ ≃* H₂) (eA : A₁ ≃+ A₂) (heq : ∀ (h : H₁) (a : A₁), eA (h • a) = eH h • eA a) :
    HasNormalSylowInPointCentralizers H₁ A₁ s ↔ HasNormalSylowInPointCentralizers H₂ A₂ s := by
  refine ⟨fun h1 ↦ h1.of_equiv eH eA heq, fun h2 ↦ h2.of_equiv eH.symm eA.symm fun h₂ a₂ ↦ ?_⟩
  apply eA.injective
  rw [eA.apply_symm_apply, heq, eH.apply_symm_apply, eA.apply_symm_apply]

/-- Given a distributive action of $H$ on an abelian group $A$ and an additive equivalence
$e : A \simeq_+ B$ with an abelian group $B$, `PaperLib.SemilinearGroup.actionImage` satisfies
`PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` on $A$ if and only if
`PaperLib.SemilinearGroup.actionImageOfEquiv` satisfies
`PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` on $B$. -/
theorem hasNormalSylowInPointCentralizers_actionImageOfEquiv_iff
    {H A B : Type*} [Group H] [AddCommGroup A] [DistribMulAction H A] [AddCommGroup B]
    (e : A ≃+ B) {s : ℕ} :
    HasNormalSylowInPointCentralizers (actionImage H A) A s ↔
      HasNormalSylowInPointCentralizers (actionImageOfEquiv H e) B s :=
  hasNormalSylowInPointCentralizers_congr (actionImageEquivOfEquiv e) e fun g a ↦ by
    simp only [Subgroup.smul_def, LinearEquiv.smul_def, coe_actionImageEquivOfEquiv_apply,
      addEquivAutCongr_apply, AddEquiv.symm_apply_apply]

end NormalSylowTransfer

section NormalSylowExamples

/-- Over any ring $R$, the action image of $\Gamma(R)$ acting naturally on $R$ equals
$\Gamma(R)$. -/
theorem actionImage_semilinearGroup_eq {R : Type*} [Ring R] :
    actionImage (semilinearGroup R) R = semilinearGroup R := by
  ext g
  rw [mem_actionImage_iff]
  constructor
  · rintro ⟨h, rfl⟩
    have heq : distribMulActionToIntLinearEquiv (semilinearGroup R) R h = h.1 := by
      ext x
      rw [distribMulActionToIntLinearEquiv_apply]
      rfl
    rw [heq]
    exact h.2
  · intro hg
    refine ⟨⟨g, hg⟩, ?_⟩
    ext x
    rw [distribMulActionToIntLinearEquiv_apply]
    rfl

/-- Over any ring $R$, mapping the point stabilizer in $\Gamma(R)$ of $v \in R$ into
$R \simeq_{\mathbb{Z}} R$ via the subtype inclusion yields
`PaperLib.SemilinearGroup.stabilizerSubgroup` of $v$ in $\Gamma(R)$. -/
theorem stabilizer_semilinearGroup_map_subtype {R : Type*} [Ring R] (v : R) :
    (MulAction.stabilizer (semilinearGroup R) v).map (semilinearGroup R).subtype =
      stabilizerSubgroup (semilinearGroup R) v := by
  ext g
  rw [Subgroup.mem_map, mem_stabilizerSubgroup_iff]
  constructor
  · rintro ⟨h, hhv, rfl⟩
    exact ⟨h.2, hhv⟩
  · rintro ⟨hg, hgv⟩
    exact ⟨⟨g, hg⟩, hgv, rfl⟩

/-- For any finite field $F$ over $\mathrm{ZMod}\ p$ ($p$ prime) and any nonzero element
$v \in F \setminus \{0\}$, the point stabilizer of $v$ in $\Gamma(F)$ has cardinality
$\dim_{\mathbb{F}_p}(F)$. -/
theorem card_stabilizer_semilinearGroup {F : Type*} [Field F] [Finite F] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) F] {v : F} (hv : v ≠ 0) :
    Nat.card (MulAction.stabilizer (semilinearGroup F) v) = Module.finrank (ZMod p) F := by
  rw [← Subgroup.card_map_of_injective (Subgroup.subtype_injective (semilinearGroup F)),
    stabilizer_semilinearGroup_map_subtype, ← Units.val_mk0 hv,
    ← map_conj_semilinearGalSubgroup_eq_stabilizerSubgroup (Units.mk0 v hv),
    Subgroup.card_map_of_injective (MulAut.conj (semilinearMulHom F (Units.mk0 v hv))).injective,
    semilinearGalSubgroup_def, MonoidHom.range_eq_map,
    Subgroup.card_map_of_injective semilinearGalHom_injective, Subgroup.card_top, card_ringAut p]

/-- Concrete positive example: the natural action of $\Gamma(\mathrm{GF}(4))$ (of order $6$) on
$\mathrm{GF}(4)$ satisfies `PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` for
$s = 2$, where every nonzero point stabilizer is a Sylow $2$-subgroup of order $2$. -/
theorem hasNormalSylowInPointCentralizers_semilinearGroup_galoisField_two_two :
    HasNormalSylowInPointCentralizers (semilinearGroup (GaloisField 2 2)) (GaloisField 2 2) 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfinrank : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 :=
    GaloisField.finrank 2 (by decide)
  have hcard_H : Nat.card (semilinearGroup (GaloisField 2 2)) = 6 := by
    rw [card_semilinearGroup 2, hfinrank]
    rfl
  intro v hv
  let K := MulAction.stabilizer (semilinearGroup (GaloisField 2 2)) v
  have hcard_K : Nat.card K = 2 := by
    rw [card_stabilizer_semilinearGroup 2 hv, hfinrank]
  have hpG : IsPGroup 2 K := IsPGroup.iff_card.mpr ⟨1, by rw [pow_one, hcard_K]⟩
  have hndvd : ¬ 2 ∣ K.index := by
    have hmul := K.index_mul_card
    rw [hcard_K, hcard_H] at hmul
    omega
  refine ⟨hpG.toSylow hndvd, le_rfl, ?_⟩
  rw [IsPGroup.toSylow_coe, Subgroup.subgroupOf_self]
  infer_instance

/-- For the natural action of $\Gamma(\mathrm{GF}(4))$ on $\mathrm{GF}(4)$, the prime $s = 2$
divides $|\mathrm{actionImage}(\Gamma(\mathrm{GF}(4)), \mathrm{GF}(4))| = 6$. -/
theorem two_dvd_card_actionImage_semilinearGroup_galoisField_two_two :
    2 ∣ Nat.card (actionImage (semilinearGroup (GaloisField 2 2)) (GaloisField 2 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfinrank : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 :=
    GaloisField.finrank 2 (by decide)
  rw [actionImage_semilinearGroup_eq, card_semilinearGroup 2, hfinrank]
  decide

/-- Concrete counterexample: the multiplicative action of $(\mathbb{Z}/3\mathbb{Z})^\times$ on
$\mathbb{Z}/3\mathbb{Z}$ does not satisfy
`PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` for $s = 2$. -/
theorem not_hasNormalSylowInPointCentralizers_units_zmod_three :
    ¬ HasNormalSylowInPointCentralizers (ZMod 3)ˣ (ZMod 3) 2 := by
  intro h
  obtain ⟨S, hS⟩ := h.exists_sylow (one_ne_zero : (1 : ZMod 3) ≠ 0)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hS_le : S.toSubgroup ≤ MulAction.stabilizer (ZMod 3)ˣ (1 : ZMod 3) := hS.1
  have hstab : MulAction.stabilizer (ZMod 3)ˣ (1 : ZMod 3) = ⊥ := by
    ext u
    rw [MulAction.mem_stabilizer_iff, Subgroup.mem_bot, Units.ext_iff, Units.smul_def, smul_eq_mul,
      mul_one, Units.val_one]
  rw [hstab, le_bot_iff] at hS_le
  have hidx : (S : Subgroup (ZMod 3)ˣ).index = 2 := by
    rw [hS_le, Subgroup.index_bot, Nat.card_eq_fintype_card]
    rfl
  exact S.not_dvd_index (by rw [hidx])

end NormalSylowExamples

section SylowCentralizerPartition

private lemma coe_smul_sylow_eq_map_conj {G : Type*} [Group G] {s : ℕ} (g : G) (P : Sylow s G) :
    ((g • P : Sylow s G) : Subgroup G) = (P : Subgroup G).map (MulAut.conj g).toMonoidHom := by
  rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
  rfl

section UniqueFixingSylowAndConjugation

variable {H A : Type*} [Group H] [Finite H] [AddCommGroup A] [DistribMulAction H A]

/-- For a finite group $H$ acting distributively on an abelian group $A$ and a prime $s$, under
`PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` for $(H, A, s)$, every nonzero element
$a \in A \setminus \{0\}$ is fixed by a unique Sylow $s$-subgroup of
$\overline{H} = \mathrm{actionImage}(H, A)$. -/
theorem existsUnique_sylow_actionImage_fixes {s : ℕ} [Fact s.Prime]
    (hnorm : HasNormalSylowInPointCentralizers H A s) {a : A} (ha : a ≠ 0) :
    ∃! Sbar : Sylow s (actionImage H A),
      a ∈ fixedAddSubgroup (actionImageSubgroup (Sbar : Subgroup (actionImage H A))) := by
  obtain ⟨Sbar₀, hSbar₀_le, hSbar₀_norm⟩ := hnorm.actionImage.exists_sylow ha
  let Kbar : Subgroup (actionImage H A) := MulAction.stabilizer (actionImage H A) a
  have hfix_iff : ∀ Sbar : Sylow s (actionImage H A),
      a ∈ fixedAddSubgroup (actionImageSubgroup (Sbar : Subgroup (actionImage H A))) ↔
        (Sbar : Subgroup (actionImage H A)) ≤ Kbar := fun Sbar ↦ by
    rw [mem_fixedAddSubgroup_actionImageSubgroup_iff]
    exact Iff.rfl
  have huniq : Unique (Sylow s Kbar) := (Sbar₀.subtype hSbar₀_le).unique_of_normal hSbar₀_norm
  refine ⟨Sbar₀, (hfix_iff Sbar₀).mpr hSbar₀_le, fun Sbar hSbar ↦ ?_⟩
  have hSbar_le : (Sbar : Subgroup (actionImage H A)) ≤ Kbar := (hfix_iff Sbar).mp hSbar
  exact Sylow.subtype_injective
    (Subsingleton.elim (Sbar.subtype hSbar_le) (Sbar₀.subtype hSbar₀_le))

/-- For a finite group $H$ acting distributively on an abelian group $A$ and a prime $s$, under
`PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` for $(H, A, s)$, the unique Sylow
$s$-subgroup of $\overline{H} = \mathrm{actionImage}(H, A)$ fixing a nonzero element
$a \in A \setminus \{0\}$. -/
noncomputable def sylowActionImageFixing {s : ℕ} [Fact s.Prime]
    (hnorm : HasNormalSylowInPointCentralizers H A s) {a : A} (ha : a ≠ 0) :
    Sylow s (actionImage H A) :=
  (existsUnique_sylow_actionImage_fixes hnorm ha).choose

/-- Definitional unfolding of `PaperLib.SemilinearGroup.sylowActionImageFixing`. -/
lemma sylowActionImageFixing_def {s : ℕ} [Fact s.Prime]
    (hnorm : HasNormalSylowInPointCentralizers H A s) {a : A} (ha : a ≠ 0) :
    sylowActionImageFixing hnorm ha = (existsUnique_sylow_actionImage_fixes hnorm ha).choose := by
  rfl

/-- For a finite group $H$ acting distributively on an abelian group $A$ and a prime $s$, under
`PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` for $(H, A, s)$, every nonzero element
$a \in A \setminus \{0\}$ lies in the fixed additive subgroup of
`PaperLib.SemilinearGroup.sylowActionImageFixing` at $a$. -/
theorem mem_fixedAddSubgroup_sylowActionImageFixing {s : ℕ} [Fact s.Prime]
    (hnorm : HasNormalSylowInPointCentralizers H A s) {a : A} (ha : a ≠ 0) :
    a ∈ fixedAddSubgroup
      (actionImageSubgroup (sylowActionImageFixing hnorm ha : Subgroup (actionImage H A))) :=
  (existsUnique_sylow_actionImage_fixes hnorm ha).choose_spec.1

/-- For a finite group $H$ acting distributively on an abelian group $A$ and a prime $s$, under
`PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` for $(H, A, s)$, any Sylow
$s$-subgroup of $\overline{H}$ fixing $a \in A \setminus \{0\}$ equals
`PaperLib.SemilinearGroup.sylowActionImageFixing` at $a$. -/
theorem eq_sylowActionImageFixing_of_mem_fixedAddSubgroup {s : ℕ} [Fact s.Prime]
    (hnorm : HasNormalSylowInPointCentralizers H A s) {a : A} (ha : a ≠ 0)
    {Sbar : Sylow s (actionImage H A)}
    (hSbar : a ∈ fixedAddSubgroup (actionImageSubgroup (Sbar : Subgroup (actionImage H A)))) :
    Sbar = sylowActionImageFixing hnorm ha :=
  (existsUnique_sylow_actionImage_fixes hnorm ha).choose_spec.2 Sbar hSbar

/-- For a finite group $H$ acting distributively on an abelian group $A$ and a prime $s$, all Sylow
$s$-subgroups of `PaperLib.SemilinearGroup.actionImage` $H\ A$ have fixed additive subgroups of
equal cardinality in $A$. -/
theorem card_fixedAddSubgroup_sylow_eq {s : ℕ} [Fact s.Prime]
    (S₁ S₂ : Sylow s (actionImage H A)) :
    Nat.card (fixedAddSubgroup (actionImageSubgroup (S₁ : Subgroup (actionImage H A)))) =
      Nat.card (fixedAddSubgroup (actionImageSubgroup (S₂ : Subgroup (actionImage H A)))) := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (actionImage H A) S₁ S₂
  rw [coe_smul_sylow_eq_map_conj, fixedAddSubgroup_actionImageSubgroup_map_conj]
  exact (AddSubgroup.card_map_of_injective (g : A ≃ₗ[ℤ] A).injective).symm

end UniqueFixingSylowAndConjugation

section InvariantSubgroupPartition

variable {H A : Type*} [Group H] [AddCommGroup A] [Finite A] [DistribMulAction H A]

/-- On a finite abelian group $A$, if an additive subgroup $B \le A$ is mapped into itself by an
element $g \in \mathrm{actionImage}(H, A)$ conjugating $\overline{S}_1$ to $\overline{S}_2$, then
$|B \cap \mathbf{C}_A(\overline{S}_1)| = |B \cap \mathbf{C}_A(\overline{S}_2)|$. -/
theorem card_inf_fixedAddSubgroup_sylow_eq_of_invariant {s : ℕ}
    {B : AddSubgroup A} {S₁ S₂ : Sylow s (actionImage H A)} {g : actionImage H A}
    (hB : ∀ b ∈ B, (g : A ≃ₗ[ℤ] A) b ∈ B) (hg : g • S₁ = S₂) :
    Nat.card (B ⊓ fixedAddSubgroup (actionImageSubgroup (S₁ : Subgroup (actionImage H A))) :
        AddSubgroup A) =
      Nat.card (B ⊓ fixedAddSubgroup (actionImageSubgroup (S₂ : Subgroup (actionImage H A))) :
        AddSubgroup A) := by
  have hB_le : B.map (g : A ≃ₗ[ℤ] A).toAddEquiv.toAddMonoidHom ≤ B := by
    rintro _ ⟨b, hb, rfl⟩
    exact hB b hb
  have hB_card : Nat.card (B.map (g : A ≃ₗ[ℤ] A).toAddEquiv.toAddMonoidHom) = Nat.card B :=
    AddSubgroup.card_map_of_injective (g : A ≃ₗ[ℤ] A).injective
  have hB_eq : B.map (g : A ≃ₗ[ℤ] A).toAddEquiv.toAddMonoidHom = B :=
    AddSubgroup.eq_of_le_of_card_ge hB_le hB_card.ge
  have hmap_inf :
      (B ⊓ fixedAddSubgroup (actionImageSubgroup (S₁ : Subgroup (actionImage H A)))).map
          (g : A ≃ₗ[ℤ] A).toAddEquiv.toAddMonoidHom =
        B ⊓ fixedAddSubgroup (actionImageSubgroup (S₂ : Subgroup (actionImage H A))) := by
    rw [← hg, coe_smul_sylow_eq_map_conj, fixedAddSubgroup_actionImageSubgroup_map_conj]
    ext a
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_inf, AddEquiv.coe_toAddMonoidHom,
      LinearEquiv.coe_toAddEquiv]
    constructor
    · rintro ⟨x, ⟨hxB, hxF⟩, rfl⟩
      exact ⟨hB x hxB, ⟨x, hxF, rfl⟩⟩
    · rintro ⟨haB, x, hxF, rfl⟩
      have hxB : x ∈ B := by
        rw [← hB_eq] at haB
        obtain ⟨y, hyB, hyx⟩ := haB
        have hxy : y = x := (g : A ≃ₗ[ℤ] A).injective hyx
        rwa [← hxy]
      exact ⟨x, ⟨hxB, hxF⟩, rfl⟩
  rw [← hmap_inf]
  exact (AddSubgroup.card_map_of_injective (g : A ≃ₗ[ℤ] A).injective).symm

private lemma card_subtype_mem_ne_zero (C : AddSubgroup A) :
    Nat.card {a : A // a ∈ C ∧ a ≠ 0} = Nat.card C - 1 := by
  classical
  have : Fintype C := Fintype.ofFinite C
  let e : {a : A // a ∈ C ∧ a ≠ 0} ≃ {c : C // c ≠ 0} :=
    { toFun := fun u ↦ ⟨⟨u.1, u.2.1⟩, fun h ↦ u.2.2 (congrArg Subtype.val h)⟩
      invFun := fun c ↦ ⟨c.1.1, c.1.2, fun h ↦ c.2 (Subtype.ext h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]

variable [Finite H]

/-- For a finite group $H$ acting distributively on a finite abelian group $A$ and a prime $s$,
under `PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` for $(H, A, s)$, any additive
subgroup $B \le A$ invariant under elements of $\overline{H}$ acting transitively on
$\mathrm{Syl}_s(\overline{H})$ satisfies the fixed-point partition formula
$|B| - 1 = |\mathrm{Syl}_s(\overline{H})| \cdot (|B \cap \mathbf{C}_A(\overline{S})| - 1)$. -/
theorem card_addSubgroup_sub_one_eq_card_sylow_mul_sub_one {s : ℕ} [Fact s.Prime]
    (hnorm : HasNormalSylowInPointCentralizers H A s) {B : AddSubgroup A}
    (htrans : ∀ S₁ S₂ : Sylow s (actionImage H A),
      ∃ g : actionImage H A, (∀ b ∈ B, (g : A ≃ₗ[ℤ] A) b ∈ B) ∧ g • S₁ = S₂)
    (Sbar : Sylow s (actionImage H A)) :
    Nat.card B - 1 =
      Nat.card (Sylow s (actionImage H A)) *
        (Nat.card (B ⊓ fixedAddSubgroup (actionImageSubgroup (Sbar : Subgroup (actionImage H A))) :
          AddSubgroup A) - 1) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have : Fintype (Sylow s (actionImage H A)) := Fintype.ofFinite (Sylow s (actionImage H A))
  let UB := {a : A // a ∈ B ∧ a ≠ 0}
  let FixB (P : Sylow s (actionImage H A)) :=
    {a : A //
      a ∈ (B ⊓ fixedAddSubgroup (actionImageSubgroup (P : Subgroup (actionImage H A))) :
        AddSubgroup A) ∧ a ≠ 0}
  let eSigma : (Σ P : Sylow s (actionImage H A), FixB P) ≃ UB :=
    { toFun := fun x ↦ ⟨x.2.1, x.2.2.1.1, x.2.2.2⟩
      invFun := fun u ↦ ⟨sylowActionImageFixing hnorm u.2.2,
        ⟨u.1, ⟨u.2.1, mem_fixedAddSubgroup_sylowActionImageFixing hnorm u.2.2⟩, u.2.2⟩⟩
      left_inv := fun ⟨P, ⟨a, ⟨haB, haP⟩, ha0⟩⟩ ↦ by
        have hP : P = sylowActionImageFixing hnorm ha0 :=
          eq_sylowActionImageFixing_of_mem_fixedAddSubgroup hnorm ha0 haP
        subst hP
        rfl
      right_inv := fun _ ↦ rfl }
  have hcard_fiber : ∀ P : Sylow s (actionImage H A),
      Fintype.card (FixB P) =
        Nat.card (B ⊓ fixedAddSubgroup (actionImageSubgroup (Sbar : Subgroup (actionImage H A))) :
          AddSubgroup A) - 1 := fun P ↦ by
    obtain ⟨g, hB_g, hg⟩ := htrans P Sbar
    rw [← Nat.card_eq_fintype_card, card_subtype_mem_ne_zero,
      card_inf_fixedAddSubgroup_sylow_eq_of_invariant hB_g hg]
  rw [← card_subtype_mem_ne_zero B, ← Nat.card_congr eSigma, Nat.card_eq_fintype_card,
    Fintype.card_sigma, Finset.sum_congr rfl fun P _ ↦ hcard_fiber P, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card (α := Sylow s (actionImage H A))]

/-- For a finite group $H$ acting distributively on a finite abelian group $A$ and a prime $s$,
under `PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` for $(H, A, s)$, every
$\overline{S} \in \mathrm{Syl}_s(\overline{H})$ satisfies the fixed-point partition identity
$|A| - 1 = |\mathrm{Syl}_s(\overline{H})| \cdot (|\mathbf{C}_A(\overline{S})| - 1)$. -/
theorem card_sub_one_eq_card_sylow_mul_card_fixedAddSubgroup_sub_one
    {s : ℕ} [Fact s.Prime] (hnorm : HasNormalSylowInPointCentralizers H A s)
    (Sbar : Sylow s (actionImage H A)) :
    Nat.card A - 1 =
      Nat.card (Sylow s (actionImage H A)) *
        (Nat.card (fixedAddSubgroup (actionImageSubgroup (Sbar : Subgroup (actionImage H A)))) -
          1) := by
  have htrans : ∀ S₁ S₂ : Sylow s (actionImage H A),
      ∃ g : actionImage H A,
        (∀ b ∈ (⊤ : AddSubgroup A), (g : A ≃ₗ[ℤ] A) b ∈ (⊤ : AddSubgroup A)) ∧ g • S₁ = S₂ := by
    intro S₁ S₂
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (actionImage H A) S₁ S₂
    exact ⟨g, fun _ _ ↦ AddSubgroup.mem_top _, hg⟩
  have hpart := card_addSubgroup_sub_one_eq_card_sylow_mul_sub_one hnorm htrans Sbar
  rwa [AddSubgroup.card_top, top_inf_eq] at hpart

/-- For a finite group $H$ acting distributively on a nontrivial finite abelian group $A$ and a
prime $s$, under `PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` for $(H, A, s)$,
every Sylow $s$-subgroup $\overline{S}$ of $\overline{H}$ satisfies
$|\mathbf{C}_A(\overline{S})| > 1$. -/
theorem one_lt_card_fixedAddSubgroup_sylow [Nontrivial A] {s : ℕ} [Fact s.Prime]
    (hnorm : HasNormalSylowInPointCentralizers H A s) (Sbar : Sylow s (actionImage H A)) :
    1 < Nat.card (fixedAddSubgroup (actionImageSubgroup (Sbar : Subgroup (actionImage H A)))) := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  let P := sylowActionImageFixing hnorm ha
  have hP := mem_fixedAddSubgroup_sylowActionImageFixing hnorm ha
  rw [← card_fixedAddSubgroup_sylow_eq P Sbar]
  have h0 : (⟨0, (fixedAddSubgroup _).zero_mem⟩ :
      fixedAddSubgroup (actionImageSubgroup (P : Subgroup (actionImage H A)))) ≠ ⟨a, hP⟩ :=
    fun h ↦ ha (congrArg Subtype.val h).symm
  have : Nontrivial (fixedAddSubgroup (actionImageSubgroup (P : Subgroup (actionImage H A)))) :=
    ⟨⟨⟨0, (fixedAddSubgroup _).zero_mem⟩, ⟨a, hP⟩, h0⟩⟩
  exact Finite.one_lt_card

/-- For a finite group $H$ acting distributively on a finite abelian group $A$ and a prime $s$,
under `PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` for $(H, A, s)$, if
$s \mid |\overline{H}|$, then $|\mathrm{Syl}_s(\overline{H})| > 1$. -/
theorem one_lt_card_sylow_actionImage {s : ℕ} [Fact s.Prime]
    (hnorm : HasNormalSylowInPointCentralizers H A s)
    (hs_dvd : s ∣ Nat.card (actionImage H A)) :
    1 < Nat.card (Sylow s (actionImage H A)) := by
  let Sbar : Sylow s (actionImage H A) := default
  have hpart := card_sub_one_eq_card_sylow_mul_card_fixedAddSubgroup_sub_one hnorm Sbar
  have hcard_pos : 0 < Nat.card (Sylow s (actionImage H A)) := Nat.card_pos
  by_contra hle
  have hk1 : Nat.card (Sylow s (actionImage H A)) = 1 := by omega
  rw [hk1, one_mul] at hpart
  have hfix_pos :
      0 < Nat.card (fixedAddSubgroup (actionImageSubgroup (Sbar : Subgroup (actionImage H A)))) :=
    Nat.card_pos
  have hA_pos : 0 < Nat.card A := Nat.card_pos
  have hcard_eq :
      Nat.card (fixedAddSubgroup (actionImageSubgroup (Sbar : Subgroup (actionImage H A)))) =
        Nat.card A := by
    omega
  have htop :
      fixedAddSubgroup (actionImageSubgroup (Sbar : Subgroup (actionImage H A))) = ⊤ :=
    AddSubgroup.eq_top_of_card_eq _ hcard_eq
  have hSbar_bot : (Sbar : Subgroup (actionImage H A)) = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    ext a
    have ha : a ∈ fixedAddSubgroup (actionImageSubgroup (Sbar : Subgroup (actionImage H A))) :=
      htop ▸ AddSubgroup.mem_top a
    exact mem_fixedAddSubgroup_actionImageSubgroup_iff.mp ha g hg
  have hidx : (Sbar : Subgroup (actionImage H A)).index = Nat.card (actionImage H A) := by
    rw [hSbar_bot, Subgroup.index_bot]
  exact Sbar.not_dvd_index (hidx.symm ▸ hs_dvd)

end InvariantSubgroupPartition

end SylowCentralizerPartition

section PrimePowerOrder

private lemma eq_of_mul_sub_one_eq_of_dvd {k q₁ x₁ q₂ x₂ : ℕ} (hk : 1 < k) (hx₁ : 1 < x₁)
    (hx₂ : 1 < x₂) (h1 : q₁ * x₁ - 1 = k * (x₁ - 1)) (h2 : q₂ * x₂ - 1 = k * (x₂ - 1))
    (hdvd : q₁ ∣ q₂) : q₁ * x₁ = q₂ * x₂ := by
  -- Step 1: Rewrite both partition identities in terms of `xᵢ - 1` and bound `1 < qᵢ < k`.
  have hpos1 : 0 < k * (x₁ - 1) := Nat.mul_pos (by omega) (by omega)
  have hpos2 : 0 < k * (x₂ - 1) := Nat.mul_pos (by omega) (by omega)
  have h1_dist : q₁ * (x₁ - 1) + q₁ = k * (x₁ - 1) + 1 := by
    have h1_eq : q₁ * x₁ = k * (x₁ - 1) + 1 := by omega
    rw [← mul_add_one, Nat.sub_add_cancel hx₁.le, h1_eq]
  have h2_dist : q₂ * (x₂ - 1) + q₂ = k * (x₂ - 1) + 1 := by
    have h2_eq : q₂ * x₂ = k * (x₂ - 1) + 1 := by omega
    rw [← mul_add_one, Nat.sub_add_cancel hx₂.le, h2_eq]
  have hq_bounds : ∀ {q x : ℕ}, 1 < x → q * (x - 1) + q = k * (x - 1) + 1 → 1 < q ∧ q < k := by
    intro q x hx hdist
    have hgt : 1 < q := by
      rcases q with _ | _ | q
      · rw [zero_mul, zero_add] at hdist
        omega
      · rw [zero_add, one_mul] at hdist
        have hlt : 1 * (x - 1) < k * (x - 1) := Nat.mul_lt_mul_of_pos_right hk (by omega)
        omega
      · omega
    refine ⟨hgt, ?_⟩
    by_contra! hle
    have hmul : k * (x - 1) ≤ q * (x - 1) := Nat.mul_le_mul_right (x - 1) hle
    omega
  obtain ⟨hq₁_gt1, hq₁_lt_k⟩ := hq_bounds hx₁ h1_dist
  obtain ⟨hq₂_gt1, hq₂_lt_k⟩ := hq_bounds hx₂ h2_dist
  -- Step 2: Deduce `k < 2 * q₁` and use `q₁ ∣ q₂` with `q₂ < k` to force `q₂ = q₁`.
  have hk_lt_2q₁ : k < 2 * q₁ := by
    have hqx₁ : q₁ * x₁ ≤ (2 * q₁) * (x₁ - 1) :=
      (Nat.mul_le_mul_left q₁ (by omega : x₁ ≤ 2 * (x₁ - 1))).trans_eq (by ring)
    exact Nat.lt_of_mul_lt_mul_right (by omega : k * (x₁ - 1) < (2 * q₁) * (x₁ - 1))
  obtain ⟨d, rfl⟩ := hdvd
  have hd1 : d = 1 := by
    rcases d with _ | _ | d
    · omega
    · rfl
    · have h2d : 2 * q₁ ≤ q₁ * (d + 1 + 1) :=
        (Nat.mul_comm 2 q₁).trans_le (Nat.mul_le_mul_left q₁ (by omega))
      omega
  -- Step 3: Cancel `k - q₁ > 0` to deduce `x₁ = x₂`.
  rw [hd1, mul_one] at h2_dist ⊢
  have ha : (k - q₁) * (x₁ - 1) = q₁ - 1 := by
    rw [Nat.sub_mul]
    omega
  have hb : (k - q₁) * (x₂ - 1) = q₁ - 1 := by
    rw [Nat.sub_mul]
    omega
  have hx_sub_eq : x₁ - 1 = x₂ - 1 :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < k - q₁) (ha.trans hb.symm)
  have hx_eq : x₁ = x₂ := by omega
  rw [hx_eq]

variable {H A : Type*} [Group H] [Finite H] [AddCommGroup A] [Finite A] [DistribMulAction H A]

/-- For a finite group $H$ acting distributively on a finite abelian group $A$ and a prime $s$, if
`PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` holds for $(H, A, s)$ and
$s \mid |\overline{H}|$, then any additive subgroup $B \le A$ invariant under elements of
$\overline{H}$ acting transitively on $\mathrm{Syl}_s(\overline{H})$ satisfies $B = \bot$ or
$B = \top$. -/
theorem eq_bot_or_eq_top_of_invariant_of_hasNormalSylowInPointCentralizers {s : ℕ} [Fact s.Prime]
    (hnorm : HasNormalSylowInPointCentralizers H A s)
    (hs_dvd : s ∣ Nat.card (actionImage H A)) (B : AddSubgroup A)
    (htrans : ∀ S₁ S₂ : Sylow s (actionImage H A),
      ∃ g : actionImage H A, (∀ b ∈ B, (g : A ≃ₗ[ℤ] A) b ∈ B) ∧ g • S₁ = S₂) :
    B = ⊥ ∨ B = ⊤ := by
  rcases le_or_gt (Nat.card B) 1 with hle1 | hgt1
  · left
    have hcard_pos : 0 < Nat.card B := Nat.card_pos
    exact AddSubgroup.eq_bot_of_card_eq B (by omega)
  · right
    -- Step 1: Apply the fixed-point partition formula to both `B` and `A` for a Sylow `Sbar`.
    have hk : 1 < Nat.card (Sylow s (actionImage H A)) :=
      one_lt_card_sylow_actionImage hnorm hs_dvd
    let Sbar : Sylow s (actionImage H A) := default
    let C : AddSubgroup A :=
      fixedAddSubgroup (actionImageSubgroup (Sbar : Subgroup (actionImage H A)))
    have hpartB : Nat.card B - 1 =
        Nat.card (Sylow s (actionImage H A)) * (Nat.card (B ⊓ C : AddSubgroup A) - 1) :=
      card_addSubgroup_sub_one_eq_card_sylow_mul_sub_one hnorm htrans Sbar
    have hpartA : Nat.card A - 1 = Nat.card (Sylow s (actionImage H A)) * (Nat.card C - 1) :=
      card_sub_one_eq_card_sylow_mul_card_fixedAddSubgroup_sub_one hnorm Sbar
    -- Step 2: Factor `|B|` and `|A|` across `B ∩ C` and `C` via `B →+ A / C`.
    let ψ : B →+ A ⧸ C := (QuotientAddGroup.mk' C).comp B.subtype
    let eKer : ψ.ker ≃ (B ⊓ C : AddSubgroup A) :=
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, (QuotientAddGroup.eq_zero_iff x.1.1).mp x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, (QuotientAddGroup.eq_zero_iff x.1).mpr x.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hker_card : Nat.card ψ.ker = Nat.card (B ⊓ C : AddSubgroup A) := Nat.card_congr eKer
    have hcardB_mul : Nat.card B = Nat.card ψ.range * Nat.card (B ⊓ C : AddSubgroup A) := by
      rw [← hker_card, ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ψ).toEquiv]
      exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup ψ.ker
    have hcardA_mul : Nat.card A = Nat.card (A ⧸ C) * Nat.card C :=
      AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup C
    have hdvd_quot : Nat.card ψ.range ∣ Nat.card (A ⧸ C) :=
      AddSubgroup.card_addSubgroup_dvd_card ψ.range
    -- Step 3: Conclude `|B| = |A|` from the arithmetic divisibility lemma.
    have hx₁_gt1 : 1 < Nat.card (B ⊓ C : AddSubgroup A) := by
      by_contra h0
      have hz : Nat.card (B ⊓ C : AddSubgroup A) - 1 = 0 := by omega
      rw [hz, mul_zero] at hpartB
      omega
    have hx₂_gt1 : 1 < Nat.card C :=
      hx₁_gt1.trans_le (AddSubgroup.card_le_of_le inf_le_right)
    refine AddSubgroup.eq_top_of_card_eq B ?_
    rw [hcardB_mul, hcardA_mul]
    exact eq_of_mul_sub_one_eq_of_dvd hk hx₁_gt1 hx₂_gt1
      (hcardB_mul ▸ hpartB) (hcardA_mul ▸ hpartA) hdvd_quot

/-- For a finite group $H$ acting distributively on a finite abelian group $A$ and a prime $s$,
under `PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` for $(H, A, s)$ and
$s \mid |\overline{H}|$, $H$ acts irreducibly on additive subgroups of $A$. -/
theorem isIrreducibleAddSubgroupAction_of_hasNormalSylowInPointCentralizers {s : ℕ} [Fact s.Prime]
    (hnorm : HasNormalSylowInPointCentralizers H A s)
    (hs_dvd : s ∣ Nat.card (actionImage H A)) :
    IsIrreducibleAddSubgroupAction H A := by
  rw [isIrreducibleAddSubgroupAction_iff]
  intro B hinv
  refine eq_bot_or_eq_top_of_invariant_of_hasNormalSylowInPointCentralizers hnorm hs_dvd B
    fun S₁ S₂ ↦ ?_
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (actionImage H A) S₁ S₂
  refine ⟨g, fun b hb ↦ ?_, rfl⟩
  obtain ⟨h, hh⟩ := mem_actionImage_iff.mp g.2
  rw [← hh, distribMulActionToIntLinearEquiv_apply]
  exact hinv h b hb

/-- For a finite group $H$ acting distributively on a nontrivial finite abelian group $A$ and a
prime $s$, if `PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` holds for $(H, A, s)$ and
$s \mid |\overline{H}|$, then $A$ has prime exponent $p = \mathrm{minFac}(|A|)$, i.e.,
$p \cdot a = 0$ for all $a \in A$. -/
theorem minFac_card_nsmul_eq_zero_of_hasNormalSylowInPointCentralizers [Nontrivial A]
    {s : ℕ} [Fact s.Prime] (hnorm : HasNormalSylowInPointCentralizers H A s)
    (hs_dvd : s ∣ Nat.card (actionImage H A)) (a : A) :
    (Nat.card A).minFac • a = 0 := by
  have hcardA_gt1 : 1 < Nat.card A := Finite.one_lt_card
  set p := (Nat.card A).minFac
  have hp : p.Prime := (Nat.card A).minFac_prime hcardA_gt1.ne'
  have : Fact p.Prime := ⟨hp⟩
  let Bp : AddSubgroup A := (nsmulAddMonoidHom p).ker
  have hBp_inv : ∀ (h : H), ∀ b ∈ Bp, h • b ∈ Bp := fun h b hb ↦ by
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at hb ⊢
    rw [smul_comm, hb, smul_zero]
  obtain ⟨a₀, ha₀_ord⟩ := exists_prime_addOrderOf_dvd_card' p (Nat.card A).minFac_dvd
  have ha₀_ne : a₀ ≠ 0 := fun h0 ↦ hp.ne_one ((h0 ▸ ha₀_ord).symm.trans addOrderOf_zero)
  have ha₀_mem : a₀ ∈ Bp := by
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, ← ha₀_ord]
    exact addOrderOf_nsmul_eq_zero a₀
  have hBp_ne_bot : Bp ≠ ⊥ := fun hbot ↦ ha₀_ne (AddSubgroup.mem_bot.mp (hbot ▸ ha₀_mem))
  have hirred := isIrreducibleAddSubgroupAction_of_hasNormalSylowInPointCentralizers hnorm hs_dvd
  rw [isIrreducibleAddSubgroupAction_iff] at hirred
  have hBp_top : Bp = ⊤ := (hirred Bp hBp_inv).resolve_left hBp_ne_bot
  exact AddMonoidHom.mem_ker.mp (hBp_top.symm ▸ AddSubgroup.mem_top a)

/-- For a finite group $H$ acting distributively on a nontrivial finite abelian group $A$ and a
prime $s$, if `PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` holds for $(H, A, s)$ and
$s \mid |\overline{H}|$, then there exists a prime $p$ such that $p \cdot a = 0$ for all
$a \in A$. -/
theorem exists_prime_exponent_of_hasNormalSylowInPointCentralizers [Nontrivial A]
    {s : ℕ} [Fact s.Prime] (hnorm : HasNormalSylowInPointCentralizers H A s)
    (hs_dvd : s ∣ Nat.card (actionImage H A)) :
    ∃ p : ℕ, p.Prime ∧ ∀ a : A, p • a = 0 :=
  ⟨(Nat.card A).minFac, (Nat.card A).minFac_prime (Finite.one_lt_card (α := A)).ne',
    minFac_card_nsmul_eq_zero_of_hasNormalSylowInPointCentralizers hnorm hs_dvd⟩

/-- For a finite group $H$ acting distributively on a nontrivial finite abelian group $A$ and a
prime $s$, if `PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` holds for $(H, A, s)$ and
$s \mid |\overline{H}|$, then `Multiplicative A` is a $p$-group for $p = \mathrm{minFac}(|A|)$. -/
theorem isPGroup_minFac_card_of_hasNormalSylowInPointCentralizers [Nontrivial A]
    {s : ℕ} [Fact s.Prime] (hnorm : HasNormalSylowInPointCentralizers H A s)
    (hs_dvd : s ∣ Nat.card (actionImage H A)) :
    IsPGroup (Nat.card A).minFac (Multiplicative A) := fun x ↦ ⟨1, by
  rw [pow_one]
  exact (congrArg Multiplicative.ofAdd
    (minFac_card_nsmul_eq_zero_of_hasNormalSylowInPointCentralizers hnorm hs_dvd
      (Multiplicative.toAdd x))).trans ofAdd_zero⟩

/-- For a finite group $H$ acting distributively on a nontrivial finite abelian group $A$ and a
prime $s$, if `PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` holds for $(H, A, s)$ and
$s \mid |\overline{H}|$, then $|A| = p^n$ for some $n \ge 2$, where
$p = \mathrm{minFac}(|A|)$. -/
theorem exists_card_eq_minFac_pow_of_hasNormalSylowInPointCentralizers [Nontrivial A]
    {s : ℕ} [Fact s.Prime] (hnorm : HasNormalSylowInPointCentralizers H A s)
    (hs_dvd : s ∣ Nat.card (actionImage H A)) :
    ∃ n : ℕ, 2 ≤ n ∧ Nat.card A = (Nat.card A).minFac ^ n := by
  let p := (Nat.card A).minFac
  have hp : p.Prime := (Nat.card A).minFac_prime (Finite.one_lt_card (α := A)).ne'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ :=
    IsPGroup.iff_card.mp (isPGroup_minFac_card_of_hasNormalSylowInPointCentralizers hnorm hs_dvd)
  have hcardA_pn : Nat.card A = p ^ n := (Nat.card_congr Multiplicative.ofAdd).trans hn
  refine ⟨n, ?_, hcardA_pn⟩
  let Sbar : Sylow s (actionImage H A) := default
  let C : AddSubgroup A :=
    fixedAddSubgroup (actionImageSubgroup (Sbar : Subgroup (actionImage H A)))
  have hC_gt1 : 1 < Nat.card C := one_lt_card_fixedAddSubgroup_sylow hnorm Sbar
  have hk_gt1 : 1 < Nat.card (Sylow s (actionImage H A)) :=
    one_lt_card_sylow_actionImage hnorm hs_dvd
  have hpart : Nat.card A - 1 = Nat.card (Sylow s (actionImage H A)) * (Nat.card C - 1) :=
    card_sub_one_eq_card_sylow_mul_card_fixedAddSubgroup_sub_one hnorm Sbar
  have hle_mul : 2 * (Nat.card C - 1) ≤ Nat.card (Sylow s (actionImage H A)) * (Nat.card C - 1) :=
    Nat.mul_le_mul_right _ hk_gt1
  have hC_lt_A : Nat.card C < Nat.card A := by omega
  obtain ⟨c, hc_le, hC_eq⟩ :=
    (Nat.dvd_prime_pow hp).mp (hcardA_pn ▸ AddSubgroup.card_addSubgroup_dvd_card C)
  have hc_pos : 1 ≤ c := by
    rcases eq_or_ne c 0 with rfl | hc0
    · rw [pow_zero] at hC_eq
      omega
    · omega
  have hc_ne_n : c ≠ n := fun hceqn ↦
    (hC_lt_A.trans_eq hcardA_pn).ne (hC_eq.trans (congrArg (p ^ ·) hceqn))
  omega

/-- For a finite group $H$ acting distributively on a nontrivial finite abelian group $A$ and a
prime $s$, if `PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` holds for $(H, A, s)$ and
$s \mid |\overline{H}|$, then there exists a prime $p$ such that `Multiplicative A` is a
$p$-group. -/
theorem exists_isPGroup_of_hasNormalSylowInPointCentralizers [Nontrivial A]
    {s : ℕ} [Fact s.Prime] (hnorm : HasNormalSylowInPointCentralizers H A s)
    (hs_dvd : s ∣ Nat.card (actionImage H A)) :
    ∃ p : ℕ, p.Prime ∧ IsPGroup p (Multiplicative A) :=
  ⟨(Nat.card A).minFac, (Nat.card A).minFac_prime (Finite.one_lt_card (α := A)).ne',
    isPGroup_minFac_card_of_hasNormalSylowInPointCentralizers hnorm hs_dvd⟩

/-- For a finite group $H$ acting distributively on a nontrivial finite abelian group $A$ and a
prime $s$, if `PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` holds for $(H, A, s)$ and
$s \mid |\overline{H}|$, then $|A| = p^n$ for some prime $p$ and exponent $n \ge 2$. -/
theorem exists_prime_card_eq_pow_of_hasNormalSylowInPointCentralizers [Nontrivial A]
    {s : ℕ} [Fact s.Prime] (hnorm : HasNormalSylowInPointCentralizers H A s)
    (hs_dvd : s ∣ Nat.card (actionImage H A)) :
    ∃ (p n : ℕ), p.Prime ∧ 2 ≤ n ∧ Nat.card A = p ^ n := by
  obtain ⟨n, hn2, hcard⟩ :=
    exists_card_eq_minFac_pow_of_hasNormalSylowInPointCentralizers hnorm hs_dvd
  exact ⟨(Nat.card A).minFac, n, (Nat.card A).minFac_prime (Finite.one_lt_card (α := A)).ne',
    hn2, hcard⟩

end PrimePowerOrder

section MultiplicationIntersectionCoprimality

/-- For a finite group $H$ acting distributively on a nontrivial abelian group $A$, an additive
equivalence $e : A \simeq_+ R$ with a ring $R$ having no zero divisors, and a prime $s$, if
`PaperLib.SemilinearGroup.HasNormalSylowInPointCentralizers` holds for $(H, A, s)$, then $s$ does
not divide $|\mathrm{actionImageOfEquiv}(H, e) \cap \Gamma_0(R)|$. -/
theorem not_dvd_card_inf_of_hasNormalSylowInPointCentralizers {H A R : Type*}
    [Group H] [Finite H] [AddCommGroup A] [Nontrivial A] [DistribMulAction H A]
    [Ring R] [NoZeroDivisors R] (e : A ≃+ R) {s : ℕ} [Fact s.Prime]
    (hnorm : HasNormalSylowInPointCentralizers H A s) :
    ¬ s ∣ Nat.card
      (actionImageOfEquiv H e ⊓ semilinearMulSubgroup R : Subgroup (R ≃ₗ[ℤ] R)) := by
  -- Step 1: Pick `x ∈ X₀` of order `s` inside some Sylow `s`-subgroup `P` of `He`.
  let He := actionImageOfEquiv H e
  let X₀ : Subgroup (R ≃ₗ[ℤ] R) := He ⊓ semilinearMulSubgroup R
  have hinj : Function.Injective (Subgroup.inclusion (inf_le_left : X₀ ≤ He)) :=
    Subgroup.inclusion_injective _
  have : Finite X₀ := Finite.of_injective (Subgroup.inclusion (inf_le_left : X₀ ≤ He)) hinj
  intro hs_dvd
  obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card' s hs_dvd
  have hx_ne1 : (x : R ≃ₗ[ℤ] R) ≠ 1 := by
    intro h1
    have hsub1 : x = 1 := Subtype.ext h1
    rw [hsub1, orderOf_one] at hx_ord
    exact (Fact.out : s.Prime).ne_one hx_ord.symm
  let x' : He := ⟨x.1, x.2.1⟩
  have hx'_ord : orderOf x' = s := by
    rwa [← orderOf_injective (Subgroup.inclusion (inf_le_left : X₀ ≤ He)) hinj x] at hx_ord
  have hZ_pG : IsPGroup s (Subgroup.zpowers x') :=
    IsPGroup.iff_card.mpr ⟨1, by rw [Nat.card_zpowers, hx'_ord, pow_one]⟩
  obtain ⟨P, hZP⟩ := hZ_pG.exists_le_sylow
  have hx'_mem_P : x' ∈ (P : Subgroup He) := hZP (Subgroup.mem_zpowers x')
  -- Step 2: Transport a Sylow `s`-subgroup fixing `a₀ ≠ 0` to `Se` fixing `e a₀ ≠ 0`.
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : A)
  obtain ⟨S, hS⟩ := hnorm.exists_sylow ha₀
  let φ : H →* He := (actionHomOfEquiv H e).codRestrict He
    (fun h ↦ (mem_actionImageOfEquiv_iff e).mpr ⟨h, rfl⟩)
  have hφ_surj : Function.Surjective φ := fun ⟨_, hg⟩ ↦ by
    obtain ⟨h, rfl⟩ := (mem_actionImageOfEquiv_iff e).mp hg
    exact ⟨h, rfl⟩
  let Se : Sylow s He := S.mapSurjective hφ_surj
  have hSe_fix : ∀ g ∈ (Se : Subgroup He), (g : R ≃ₗ[ℤ] R) (e a₀) = e a₀ := by
    intro g hg
    obtain ⟨h, hhS, rfl⟩ :=
      (Sylow.coe_mapSurjective (f := φ) hφ_surj S ▸ hg : g ∈ (S : Subgroup H).map φ)
    change actionHomOfEquiv H e h (e a₀) = e a₀
    rw [actionHomOfEquiv_apply, e.symm_apply_apply, MulAction.mem_stabilizer_iff.mp (hS.1 hhS)]
  -- Step 3: Conjugate `Se` to `P` so `x` fixes `w = g(e a₀) ≠ 0`, contradicting `x ∈ Γ₀(R)`.
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq He Se P
  have hx'_smul : x' ∈ ((g • Se : Sylow s He) : Subgroup He) := hx'_mem_P
  rw [coe_smul_sylow_eq_map_conj] at hx'_smul
  obtain ⟨y, hySe, hyx⟩ := hx'_smul
  have hx_conj : (x : R ≃ₗ[ℤ] R) = (g : R ≃ₗ[ℤ] R) * (y : R ≃ₗ[ℤ] R) * (g : R ≃ₗ[ℤ] R)⁻¹ :=
    (congrArg Subtype.val hyx).symm
  let w : R := (g : R ≃ₗ[ℤ] R) (e a₀)
  have hw_ne : w ≠ 0 :=
    AddEquivClass.map_ne_zero_iff.mpr (AddEquivClass.map_ne_zero_iff.mpr ha₀)
  have hx_fix : (x : R ≃ₗ[ℤ] R) w = w := by
    dsimp only [w]
    rw [hx_conj, mul_apply_eq_comp, mul_apply_eq_comp]
    change (g : R ≃ₗ[ℤ] R) ((y : R ≃ₗ[ℤ] R) ((g : R ≃ₗ[ℤ] R).symm ((g : R ≃ₗ[ℤ] R) (e a₀)))) =
      (g : R ≃ₗ[ℤ] R) (e a₀)
    rw [LinearEquiv.symm_apply_apply, hSe_fix y hySe]
  exact hx_ne1 ((apply_eq_self_iff_eq_one_of_mem_semilinearMulSubgroup x.2.2 hw_ne).mp hx_fix)

end MultiplicationIntersectionCoprimality

-- Sanity checks on `Γ(GF(4))` acting on `GF(4)` at `s = 2`.
example : ∃ (p n : ℕ), p.Prime ∧ 2 ≤ n ∧ Nat.card (GaloisField 2 2) = p ^ n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact exists_prime_card_eq_pow_of_hasNormalSylowInPointCentralizers
    hasNormalSylowInPointCentralizers_semilinearGroup_galoisField_two_two
    two_dvd_card_actionImage_semilinearGroup_galoisField_two_two

example :
    ¬ 2 ∣ Nat.card
      (actionImageOfEquiv (semilinearGroup (GaloisField 2 2)) (AddEquiv.refl (GaloisField 2 2)) ⊓
        semilinearMulSubgroup (GaloisField 2 2) :
        Subgroup (GaloisField 2 2 ≃ₗ[ℤ] GaloisField 2 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact not_dvd_card_inf_of_hasNormalSylowInPointCentralizers (AddEquiv.refl (GaloisField 2 2))
    hasNormalSylowInPointCentralizers_semilinearGroup_galoisField_two_two

end PaperLib.SemilinearGroup
