module

public import PaperLib.GroupTheory.FarrellCohomology.ExtensionHomology
public import PaperLib.GroupTheory.FarrellCohomology.TatePrimaryBridge

import Mathlib.Algebra.Field.ZMod

/-!
# Condition B', the Implication Lemma, and Sharpness Witnesses

This module formalizes:
1. Condition B' in both finite coprime-kernel form (`Group.SatisfiesConditionBPrimeCoprime`) and
   diagram-compatible general form (`Group.SatisfiesConditionBPrime`).
2. The implication Lemma (`Condition B' => Condition B`): subgroups satisfying Condition B' induce
   isomorphisms on mod-$p$ group homology in all degrees (and, in the finite coprime-kernel case,
   bijections on $p$-primary Tate cohomology for every trivial $G$-module in all integer degrees).
3. `[Nontrivial]` positive, negative, and sharpness witnesses:
   - $S_3 \le S_4$ at $p = 3$ (positive Swan / Condition B' witness),
   - $D_4 \le S_4$ at $p = 2$ (necessity of $p$-normality in Swan's theorem),
   - $3\mathbb{Z} \le \mathbb{Z}$ at $p = 3$ (necessity of diagram compatibility / finite index in
     Condition B').

## Main declarations

* `Group.SatisfiesConditionBPrimeCoprime`, `Group.satisfiesConditionBPrimeCoprime_def`,
  `Group.satisfiesConditionBPrimeCoprime_iff`,
  `Group.SatisfiesConditionBPrimeCoprime.not_dvd_index`,
  `Group.SatisfiesConditionBPrimeCoprime.isIso_groupHomology_zmod`,
  `Group.SatisfiesConditionBPrimeCoprime.bijOn_primaryComponent_tateCohomology_res`.
* `Group.SatisfiesConditionBPrime`, `Group.satisfiesConditionBPrime_def`,
  `Group.satisfiesConditionBPrime_iff`,
  `Group.SatisfiesConditionBPrime.isIso_groupHomology_zmod`.
* `Group.exists_swan_witness_perm_fin_four_three`,
  `Group.exists_not_isPNormal_swan_counterexample_perm_fin_four_two`,
  `Group.exists_infinite_quotient_iso_not_homology_iso`:
  `[Nontrivial]` witnesses and sharpness counterexamples.
-/

public section

open CategoryTheory Limits Rep Representation

namespace Group

/-! ### 1. Condition B', the implication lemma, and `[Nontrivial]` witnesses -/

section ConditionBPrime

attribute [local instance] Subgroup.fintypeOfFinite

private theorem isIso_groupCohomology_res_zmod_of_isIso_homology {p : ℕ} [Fact p.Prime]
    {G : Type} [Group G] [Finite G] {H : Subgroup G} (hidx : ¬ p ∣ H.index) (n : ℕ)
    (hhom : IsIso (groupHomology.map H.subtype
      (𝟙 (Rep.res H.subtype (Rep.trivial (ZMod p) G (ZMod p)))) n)) :
    IsIso (groupCohomology.map H.subtype
      (𝟙 (Rep.res H.subtype (Rep.trivial (ZMod p) G (ZMod p)))) n) := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  let k := ZMod p
  let A : Rep.{0} k G := Rep.trivial k G k
  obtain ⟨u, hu⟩ := ((ZMod.isUnit_iff_coprime H.index p).2
    ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hidx).symm).exists_left_inv
  have hinj :
      Function.Injective (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) n).hom := by
    intro x y hxy
    have hcomp := congrArg (TauCeti.groupCohomology.corestriction H A n).hom hxy
    change (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) n ≫
        TauCeti.groupCohomology.corestriction H A n).hom x =
      (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) n ≫
        TauCeti.groupCohomology.corestriction H A n).hom y at hcomp
    rw [TauCeti.groupCohomology.map_subtype_id_comp_corestriction] at hcomp
    have hsm : ∀ z : groupCohomology A n,
        ((H.index • 𝟙 (groupCohomology A n)).hom z) = (H.index : k) • z := fun z ↦ by
      simp [Nat.cast_smul_eq_nsmul]
    rw [hsm, hsm] at hcomp
    have hu' := congrArg (u • ·) hcomp
    simpa only [← mul_smul, hu, one_smul] using hu'
  have hfinC : ∀ {K : Type} [Group K] [Fintype K] (B : Rep.{0} k K) [Finite B.V],
      Finite (groupCohomology B n) := fun B _ ↦ by
    have hX : Finite ((groupCohomology.inhomogeneousCochains B).X n) := inferInstance
    have hZ : Finite ((groupCohomology.inhomogeneousCochains B).cycles n) :=
      .of_injective _ <| (ModuleCat.mono_iff_injective
        ((groupCohomology.inhomogeneousCochains B).iCycles n)).1 inferInstance
    exact .of_surjective _ <| (ModuleCat.epi_iff_surjective
      ((groupCohomology.inhomogeneousCochains B).homologyπ n)).1 inferInstance
  have : Finite (groupCohomology A n) := hfinC A
  have : Finite (groupCohomology (Rep.res H.subtype A) n) := hfinC (Rep.res H.subtype A)
  have : Module.Finite k (groupCohomology A n) := Module.Finite.of_finite
  have : Module.Finite k (groupCohomology (Rep.res H.subtype A) n) := Module.Finite.of_finite
  have eH : groupHomology (Rep.res H.subtype A) n ≅ groupHomology (Rep.trivial k H k) n :=
    groupHomology.mapIso (MulEquiv.refl H) (LinearEquiv.refl k k) (fun _ ↦ rfl) n
  have eCH : groupCohomology (Rep.res H.subtype A) n ≅ groupCohomology (Rep.trivial k H k) n :=
    groupCohomology.mapIso (MulEquiv.refl H) (LinearEquiv.refl k k) (fun _ ↦ rfl) n
  have hfinH : ∀ {K : Type} [Group K] [Fintype K],
      Module.Finite k (groupHomology (Rep.trivial k K k) n) := fun {K} _ _ ↦ by
    have hX : Finite ((groupHomology.inhomogeneousChains (Rep.trivial k K k)).X n) :=
      Finite.of_injective _ DFunLike.coe_injective
    have hZ : Finite ((groupHomology.inhomogeneousChains (Rep.trivial k K k)).cycles n) :=
      .of_injective _ <| (ModuleCat.mono_iff_injective
        ((groupHomology.inhomogeneousChains (Rep.trivial k K k)).iCycles n)).1 inferInstance
    have : Finite (groupHomology (Rep.trivial k K k) n) := .of_surjective _ <|
      (ModuleCat.epi_iff_surjective
        ((groupHomology.inhomogeneousChains (Rep.trivial k K k)).homologyπ n)).1 inferInstance
    exact Module.Finite.of_finite
  have : Module.Finite k (groupHomology A n) := hfinH
  have : Module.Finite k (groupHomology (Rep.trivial k H k) n) := hfinH
  have hfr : Module.finrank k (groupCohomology A n) =
      Module.finrank k (groupCohomology (Rep.res H.subtype A) n) := by
    rw [(groupHomology.groupCohomologyIsoDualGroupHomology k G n).toLinearEquiv.finrank_eq,
      Subspace.dual_finrank_eq, eCH.toLinearEquiv.finrank_eq,
      (groupHomology.groupCohomologyIsoDualGroupHomology k H n).toLinearEquiv.finrank_eq,
      Subspace.dual_finrank_eq, ← eH.toLinearEquiv.finrank_eq,
      (@asIso _ _ _ _ _ hhom).toLinearEquiv.finrank_eq]
  exact (ConcreteCategory.isIso_iff_bijective _).2
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hinj⟩

private theorem finrank_groupHomology_zmod_eq_of_extension {p : ℕ} [Fact p.Prime]
    {T E Q : Type} [Group T] [Group E] [Group Q] {ι : T →* E} {π : E →* Q}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : ι.range = π.ker)
    (hT : groupHomology.HasTrivialHomology (ZMod p) T) (n : ℕ) :
    Module.finrank (ZMod p) (groupHomology (Rep.trivial (ZMod p) E (ZMod p)) n) =
      Module.finrank (ZMod p) (groupHomology (Rep.trivial (ZMod p) Q (ZMod p)) n) :=
  (@asIso _ _ _ _ _
    (groupHomology.HasTrivialHomology.isIso_map_of_extension hι hπ hex hT n))
    |>.toLinearEquiv.finrank_eq

private theorem finrank_groupHomology_zmod_normalizer_center {p : ℕ} [Fact p.Prime]
    {Q : Type} [Group Q] [Finite Q] (hQ : IsPNormal p Q) (P : Sylow p Q) (n : ℕ) :
    let N : Subgroup Q := Subgroup.normalizer
      (((Subgroup.center (P : Subgroup Q)).map (P : Subgroup Q).subtype : Subgroup Q) : Set Q)
    Module.finrank (ZMod p) (groupHomology (Rep.trivial (ZMod p) N (ZMod p)) n) =
      Module.finrank (ZMod p) (groupHomology (Rep.trivial (ZMod p) Q (ZMod p)) n) := by
  intro N
  have eN : groupHomology (Rep.res N.subtype (Rep.trivial (ZMod p) Q (ZMod p))) n ≅
      groupHomology (Rep.trivial (ZMod p) N (ZMod p)) n :=
    groupHomology.mapIso (MulEquiv.refl N) (LinearEquiv.refl (ZMod p) (ZMod p)) (fun _ ↦ rfl) n
  exact eN.symm.toLinearEquiv.finrank_eq.trans
    (@asIso _ _ _ _ _
      (hQ.isIso_map_normalizer_center_groupHomology_zmod P n)).toLinearEquiv.finrank_eq

/-- **Condition B' (finite coprime-kernel form)**: for a prime `p` and a subgroup `H ≤ G` of a
finite group `G`, there exist normal subgroups `TG ◁ G` and `TH ◁ H` of orders coprime to `p`
such that the quotients `QG := G ⧸ TG` and `QH := H ⧸ TH` satisfy one of:
1. `QH ≃* QG`;
2. `QG` is `p`-normal and `QH ≃* N_{QG}(Z(P))` for some `P : Sylow p QG`;
3. `QG` and `QH` are `p`-normal and there is an exact sequence
   `1 → T → N_{QG}(Z(PG)) → N_{QH}(Z(PH)) → 1` with `T` having order coprime to `p`. -/
def SatisfiesConditionBPrimeCoprime (p : ℕ) {G : Type} [Group G] (H : Subgroup G) : Prop :=
  ∃ (TG : Subgroup G) (_ : TG.Normal) (TH : Subgroup H) (_ : TH.Normal),
    Nat.Coprime (Nat.card TG) p ∧ Nat.Coprime (Nat.card TH) p ∧
    (Nonempty ((H ⧸ TH) ≃* (G ⧸ TG)) ∨
     (IsPNormal p (G ⧸ TG) ∧ ∃ (PG : Sylow p (G ⧸ TG)),
       Nonempty ((H ⧸ TH) ≃* Subgroup.normalizer
         (((Subgroup.center (PG : Subgroup (G ⧸ TG))).map
           (PG : Subgroup (G ⧸ TG)).subtype : Subgroup (G ⧸ TG)) : Set (G ⧸ TG)))) ∨
     (IsPNormal p (G ⧸ TG) ∧ IsPNormal p (H ⧸ TH) ∧
       ∃ (PG : Sylow p (G ⧸ TG)) (PH : Sylow p (H ⧸ TH))
         (T : Type) (_ : Group T)
         (ι : T →* Subgroup.normalizer
           (((Subgroup.center (PG : Subgroup (G ⧸ TG))).map
             (PG : Subgroup (G ⧸ TG)).subtype : Subgroup (G ⧸ TG)) : Set (G ⧸ TG)))
         (π : Subgroup.normalizer
           (((Subgroup.center (PG : Subgroup (G ⧸ TG))).map
             (PG : Subgroup (G ⧸ TG)).subtype : Subgroup (G ⧸ TG)) : Set (G ⧸ TG)) →*
             Subgroup.normalizer
               (((Subgroup.center (PH : Subgroup (H ⧸ TH))).map
                 (PH : Subgroup (H ⧸ TH)).subtype : Subgroup (H ⧸ TH)) : Set (H ⧸ TH))),
         Function.Injective ι ∧ Function.Surjective π ∧ ι.range = π.ker ∧
         Nat.Coprime (Nat.card T) p))

/-- Defining expansion of `Group.SatisfiesConditionBPrimeCoprime`. -/
theorem satisfiesConditionBPrimeCoprime_def (p : ℕ) {G : Type} [Group G] (H : Subgroup G) :
    SatisfiesConditionBPrimeCoprime p H =
      (∃ (TG : Subgroup G) (_ : TG.Normal) (TH : Subgroup H) (_ : TH.Normal),
        Nat.Coprime (Nat.card TG) p ∧ Nat.Coprime (Nat.card TH) p ∧
        (Nonempty ((H ⧸ TH) ≃* (G ⧸ TG)) ∨
         (IsPNormal p (G ⧸ TG) ∧ ∃ (PG : Sylow p (G ⧸ TG)),
           Nonempty ((H ⧸ TH) ≃* Subgroup.normalizer
             (((Subgroup.center (PG : Subgroup (G ⧸ TG))).map
               (PG : Subgroup (G ⧸ TG)).subtype : Subgroup (G ⧸ TG)) : Set (G ⧸ TG)))) ∨
         (IsPNormal p (G ⧸ TG) ∧ IsPNormal p (H ⧸ TH) ∧
           ∃ (PG : Sylow p (G ⧸ TG)) (PH : Sylow p (H ⧸ TH))
             (T : Type) (_ : Group T)
             (ι : T →* Subgroup.normalizer
               (((Subgroup.center (PG : Subgroup (G ⧸ TG))).map
                 (PG : Subgroup (G ⧸ TG)).subtype : Subgroup (G ⧸ TG)) : Set (G ⧸ TG)))
             (π : Subgroup.normalizer
               (((Subgroup.center (PG : Subgroup (G ⧸ TG))).map
                 (PG : Subgroup (G ⧸ TG)).subtype : Subgroup (G ⧸ TG)) : Set (G ⧸ TG)) →*
                 Subgroup.normalizer
                   (((Subgroup.center (PH : Subgroup (H ⧸ TH))).map
                     (PH : Subgroup (H ⧸ TH)).subtype : Subgroup (H ⧸ TH)) : Set (H ⧸ TH))),
             Function.Injective ι ∧ Function.Surjective π ∧ ι.range = π.ker ∧
             Nat.Coprime (Nat.card T) p))) := by
  unfold SatisfiesConditionBPrimeCoprime; rfl

@[simp, grind =]
theorem satisfiesConditionBPrimeCoprime_iff (p : ℕ) {G : Type} [Group G] (H : Subgroup G) :
    SatisfiesConditionBPrimeCoprime p H ↔
      ∃ (TG : Subgroup G) (_ : TG.Normal) (TH : Subgroup H) (_ : TH.Normal),
        Nat.Coprime (Nat.card TG) p ∧ Nat.Coprime (Nat.card TH) p ∧
        (Nonempty ((H ⧸ TH) ≃* (G ⧸ TG)) ∨
         (IsPNormal p (G ⧸ TG) ∧ ∃ (PG : Sylow p (G ⧸ TG)),
           Nonempty ((H ⧸ TH) ≃* Subgroup.normalizer
             (((Subgroup.center (PG : Subgroup (G ⧸ TG))).map
               (PG : Subgroup (G ⧸ TG)).subtype : Subgroup (G ⧸ TG)) : Set (G ⧸ TG)))) ∨
         (IsPNormal p (G ⧸ TG) ∧ IsPNormal p (H ⧸ TH) ∧
           ∃ (PG : Sylow p (G ⧸ TG)) (PH : Sylow p (H ⧸ TH))
             (T : Type) (_ : Group T)
             (ι : T →* Subgroup.normalizer
               (((Subgroup.center (PG : Subgroup (G ⧸ TG))).map
                 (PG : Subgroup (G ⧸ TG)).subtype : Subgroup (G ⧸ TG)) : Set (G ⧸ TG)))
             (π : Subgroup.normalizer
               (((Subgroup.center (PG : Subgroup (G ⧸ TG))).map
                 (PG : Subgroup (G ⧸ TG)).subtype : Subgroup (G ⧸ TG)) : Set (G ⧸ TG)) →*
                 Subgroup.normalizer
                   (((Subgroup.center (PH : Subgroup (H ⧸ TH))).map
                     (PH : Subgroup (H ⧸ TH)).subtype : Subgroup (H ⧸ TH)) : Set (H ⧸ TH))),
             Function.Injective ι ∧ Function.Surjective π ∧ ι.range = π.ker ∧
             Nat.Coprime (Nat.card T) p)) := by
  rw [satisfiesConditionBPrimeCoprime_def]

private theorem card_quotient_factorization_eq_of_coprime {p : ℕ} [Fact p.Prime]
    {K : Type} [Group K] [Finite K] (N : Subgroup K) (hN : Nat.Coprime (Nat.card N) p) :
    (Nat.card (K ⧸ N)).factorization p = (Nat.card K).factorization p := by
  have hp : p.Prime := Fact.out
  have hmul : Nat.card (K ⧸ N) * Nat.card N = Nat.card K := by
    rw [← Subgroup.index_eq_card, Subgroup.index_mul_card]
  have h0 : (Nat.card N).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd ((Nat.Prime.coprime_iff_not_dvd hp).1 hN.symm)
  rw [← hmul, Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', Finsupp.add_apply, h0,
    add_zero]

private theorem factorization_card_normalizer_center {p : ℕ} [Fact p.Prime]
    {Q : Type} [Group Q] [Finite Q] (P : Sylow p Q) :
    let N : Subgroup Q := Subgroup.normalizer
      (((Subgroup.center (P : Subgroup Q)).map (P : Subgroup Q).subtype : Subgroup Q) : Set Q)
    (Nat.card N).factorization p = (Nat.card Q).factorization p := by
  intro N
  have hidx : ¬ p ∣ N.index := fun hdvd ↦
    P.not_dvd_index (hdvd.trans (Subgroup.index_dvd_of_le P.le_normalizer_center))
  have h0 : N.index.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hidx
  rw [← N.index_mul_card, Nat.factorization_mul N.index_pos.ne' Nat.card_pos.ne',
    Finsupp.add_apply, h0, zero_add]

/-- Every subgroup `H ≤ G` of a finite group satisfying `SatisfiesConditionBPrimeCoprime p H` has
index coprime to `p`. -/
theorem SatisfiesConditionBPrimeCoprime.not_dvd_index {p : ℕ} [Fact p.Prime]
    {G : Type} [Group G] [Finite G] {H : Subgroup G}
    (hB : SatisfiesConditionBPrimeCoprime p H) : ¬ p ∣ H.index := by
  have hp : p.Prime := Fact.out
  obtain ⟨TG, _, TH, _, hTG, hTH, hcases⟩ := hB
  have hfac_eq : (Nat.card (H ⧸ TH)).factorization p = (Nat.card (G ⧸ TG)).factorization p := by
    rcases hcases with ⟨⟨e⟩⟩ | ⟨_, PG, ⟨e⟩⟩ | ⟨_, _, PG, PH, T, _, ι, π, hι, hπ, hex, hT⟩
    · rw [Nat.card_congr e.toEquiv]
    · rw [Nat.card_congr e.toEquiv, factorization_card_normalizer_center PG]
    · have : Finite T := Finite.of_injective ι hι
      have hker_card : Nat.card π.ker = Nat.card T :=
        (Nat.card_congr ((MonoidHom.ofInjective hι).trans
          (MulEquiv.subgroupCongr hex)).toEquiv).symm
      have hQ_eq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ).toEquiv
      have hTcop : Nat.Coprime (Nat.card π.ker) p := hker_card.symm ▸ hT
      rw [← factorization_card_normalizer_center PH, ← factorization_card_normalizer_center PG,
        ← hQ_eq, card_quotient_factorization_eq_of_coprime π.ker hTcop]
  have hcard : (Nat.card H).factorization p = (Nat.card G).factorization p := by
    rw [← card_quotient_factorization_eq_of_coprime TH hTH, hfac_eq,
      card_quotient_factorization_eq_of_coprime TG hTG]
  have hadd : H.index.factorization p + (Nat.card H).factorization p =
      (Nat.card G).factorization p := by
    rw [← Finsupp.add_apply, ← Nat.factorization_mul H.index_pos.ne' Nat.card_pos.ne',
      H.index_mul_card]
  have hidx0 : H.index.factorization p = 0 := by omega
  intro hdvd
  exact (Nat.Prime.factorization_pos_of_dvd hp H.index_pos.ne' hdvd).ne' hidx0

/-- **Implication Lemma (`Condition B' => Condition B`, finite coprime-kernel form)**: if `H ≤ G`
satisfies `SatisfiesConditionBPrimeCoprime p H`, then the inclusion `H.subtype : H →* G` induces
an isomorphism `Hₙ(H, ℤ/p) ⟶ Hₙ(G, ℤ/p)` in every degree `n : ℕ`. -/
theorem SatisfiesConditionBPrimeCoprime.isIso_groupHomology_zmod {p : ℕ} [Fact p.Prime]
    {G : Type} [Group G] [Finite G] {H : Subgroup G}
    (hB : SatisfiesConditionBPrimeCoprime p H) (n : ℕ) :
    IsIso (groupHomology.map H.subtype
      (𝟙 (Rep.res H.subtype (Rep.trivial (ZMod p) G (ZMod p)))) n) := by
  have hidx := hB.not_dvd_index
  obtain ⟨TG, _, TH, _, hTG, hTH, hcases⟩ := hB
  refine isIso_groupHomology_map_zmod_of_finrank_eq hidx n ?_
  have hG_q : Module.finrank (ZMod p) (groupHomology (Rep.trivial (ZMod p) G (ZMod p)) n) =
      Module.finrank (ZMod p) (groupHomology (Rep.trivial (ZMod p) (G ⧸ TG) (ZMod p)) n) :=
    (@asIso _ _ _ _ _ (groupHomology.isIso_map_quotientGroupMk'_zmod_of_coprime TG hTG n))
      |>.toLinearEquiv.finrank_eq
  have hH_q : Module.finrank (ZMod p) (groupHomology (Rep.trivial (ZMod p) H (ZMod p)) n) =
      Module.finrank (ZMod p) (groupHomology (Rep.trivial (ZMod p) (H ⧸ TH) (ZMod p)) n) :=
    (@asIso _ _ _ _ _ (groupHomology.isIso_map_quotientGroupMk'_zmod_of_coprime TH hTH n))
      |>.toLinearEquiv.finrank_eq
  rw [hG_q, hH_q]
  rcases hcases with ⟨⟨e⟩⟩ | ⟨hQG, PG, ⟨e⟩⟩ | ⟨hQG, hQH, PG, PH, T, _, ι, π, hι, hπ, hex, hT⟩
  · exact (groupHomology.mapIso e (LinearEquiv.refl (ZMod p) (ZMod p)) (fun _ ↦ rfl) n)
      |>.toLinearEquiv.finrank_eq
  · exact (groupHomology.mapIso e (LinearEquiv.refl (ZMod p) (ZMod p)) (fun _ ↦ rfl) n)
      |>.toLinearEquiv.finrank_eq.trans (finrank_groupHomology_zmod_normalizer_center hQG PG n)
  · have : Finite T := Finite.of_injective ι hι
    have hT_triv := groupHomology.hasTrivialHomology_zmod_of_coprime hT
    rw [← finrank_groupHomology_zmod_normalizer_center hQH PH n,
      ← finrank_groupHomology_zmod_normalizer_center hQG PG n,
      finrank_groupHomology_zmod_eq_of_extension hι hπ hex hT_triv n]

/-- **Implication Lemma (`p`-primary Tate cohomology form)**: if `H ≤ G` of a finite group `G`
satisfies `SatisfiesConditionBPrimeCoprime p H`, then for every trivial `G`-module `M : Rep ℤ G`
and every integer degree `q : ℤ`, Tate restriction induces a bijection between the `p`-primary
components of `Ĥ^q(G; M)` and `Ĥ^q(H; M)`. -/
theorem SatisfiesConditionBPrimeCoprime.bijOn_primaryComponent_tateCohomology_res
    {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G] {H : Subgroup G}
    (hB : SatisfiesConditionBPrimeCoprime p H) (M : Rep.{0} ℤ G) [M.IsTrivial] (q : ℤ) :
    Set.BijOn (TauCeti.TateCohomology.res M H q)
      (AddCommGroup.primaryComponent (tateCohomology M q) p)
      (AddCommGroup.primaryComponent (tateCohomology (Rep.res H.subtype M) q) p) := by
  have hidx := hB.not_dvd_index
  have hres : ∀ n : ℕ, IsIso (groupCohomology.map H.subtype
      (𝟙 (Rep.res H.subtype (Rep.trivial (ZMod p) G (ZMod p)))) n) := fun n ↦
    isIso_groupCohomology_res_zmod_of_isIso_homology hidx n (hB.isIso_groupHomology_zmod n)
  exact TateCohomology.bijOn_primaryComponent_res_of_isIso_groupCohomology_zmod hidx hres M q

/-- **Condition B' (diagram-compatible general form)**: for a prime `p` and a subgroup `H ≤ G`
(not assumed finite in Clauses 1 and 2), there exist normal subgroups `TG ◁ G` and `TH ◁ H` with
trivial mod `p` homology such that one of the following holds:
1. `H.subtype` descends to an isomorphism `e : H ⧸ TH ≃* G ⧸ TG` satisfying
   `e (mk_H h) = mk_G h`;
2. `G ⧸ TG` is finite and `p`-normal, and `H.subtype` descends to an isomorphism
   `e : H ⧸ TH ≃* N_{G ⧸ TG}(Z(PG))` satisfying `(e (mk_H h) : G ⧸ TG) = mk_G h`;
3. `G` is finite with `¬ p ∣ H.index`, `G ⧸ TG` and `H ⧸ TH` are `p`-normal, and there is an exact
   sequence `1 → T → N_{G ⧸ TG}(Z(PG)) → N_{H ⧸ TH}(Z(PH)) → 1` with `T` having trivial mod `p`
   homology. -/
def SatisfiesConditionBPrime (p : ℕ) {G : Type} [Group G] (H : Subgroup G) : Prop :=
  ∃ (TG : Subgroup G) (_ : TG.Normal) (TH : Subgroup H) (_ : TH.Normal),
    groupHomology.HasTrivialHomology (ZMod p) TG ∧
    groupHomology.HasTrivialHomology (ZMod p) TH ∧
    ((∃ e : (H ⧸ TH) ≃* (G ⧸ TG),
       ∀ h : H, e (QuotientGroup.mk' TH h) = QuotientGroup.mk' TG (h : G)) ∨
     (Finite (G ⧸ TG) ∧ IsPNormal p (G ⧸ TG) ∧ ∃ (PG : Sylow p (G ⧸ TG)),
       ∃ e : (H ⧸ TH) ≃* Subgroup.normalizer
         (((Subgroup.center (PG : Subgroup (G ⧸ TG))).map
           (PG : Subgroup (G ⧸ TG)).subtype : Subgroup (G ⧸ TG)) : Set (G ⧸ TG)),
         ∀ h : H, ((e (QuotientGroup.mk' TH h) : _) : G ⧸ TG) = QuotientGroup.mk' TG (h : G)) ∨
     (Finite G ∧ ¬ p ∣ H.index ∧ IsPNormal p (G ⧸ TG) ∧ IsPNormal p (H ⧸ TH) ∧
       ∃ (PG : Sylow p (G ⧸ TG)) (PH : Sylow p (H ⧸ TH))
         (T : Type) (_ : Group T)
         (ι : T →* Subgroup.normalizer
           (((Subgroup.center (PG : Subgroup (G ⧸ TG))).map
             (PG : Subgroup (G ⧸ TG)).subtype : Subgroup (G ⧸ TG)) : Set (G ⧸ TG)))
         (π : Subgroup.normalizer
           (((Subgroup.center (PG : Subgroup (G ⧸ TG))).map
             (PG : Subgroup (G ⧸ TG)).subtype : Subgroup (G ⧸ TG)) : Set (G ⧸ TG)) →*
             Subgroup.normalizer
               (((Subgroup.center (PH : Subgroup (H ⧸ TH))).map
                 (PH : Subgroup (H ⧸ TH)).subtype : Subgroup (H ⧸ TH)) : Set (H ⧸ TH))),
         Function.Injective ι ∧ Function.Surjective π ∧ ι.range = π.ker ∧
         groupHomology.HasTrivialHomology (ZMod p) T))

/-- Defining expansion of `Group.SatisfiesConditionBPrime`. -/
theorem satisfiesConditionBPrime_def (p : ℕ) {G : Type} [Group G] (H : Subgroup G) :
    SatisfiesConditionBPrime p H =
      (∃ (TG : Subgroup G) (_ : TG.Normal) (TH : Subgroup H) (_ : TH.Normal),
        groupHomology.HasTrivialHomology (ZMod p) TG ∧
        groupHomology.HasTrivialHomology (ZMod p) TH ∧
        ((∃ e : (H ⧸ TH) ≃* (G ⧸ TG),
           ∀ h : H, e (QuotientGroup.mk' TH h) = QuotientGroup.mk' TG (h : G)) ∨
         (Finite (G ⧸ TG) ∧ IsPNormal p (G ⧸ TG) ∧ ∃ (PG : Sylow p (G ⧸ TG)),
           ∃ e : (H ⧸ TH) ≃* Subgroup.normalizer
             (((Subgroup.center (PG : Subgroup (G ⧸ TG))).map
               (PG : Subgroup (G ⧸ TG)).subtype : Subgroup (G ⧸ TG)) : Set (G ⧸ TG)),
             ∀ h : H, ((e (QuotientGroup.mk' TH h) : _) : G ⧸ TG) = QuotientGroup.mk' TG (h : G)) ∨
         (Finite G ∧ ¬ p ∣ H.index ∧ IsPNormal p (G ⧸ TG) ∧ IsPNormal p (H ⧸ TH) ∧
           ∃ (PG : Sylow p (G ⧸ TG)) (PH : Sylow p (H ⧸ TH))
             (T : Type) (_ : Group T)
             (ι : T →* Subgroup.normalizer
               (((Subgroup.center (PG : Subgroup (G ⧸ TG))).map
                 (PG : Subgroup (G ⧸ TG)).subtype : Subgroup (G ⧸ TG)) : Set (G ⧸ TG)))
             (π : Subgroup.normalizer
               (((Subgroup.center (PG : Subgroup (G ⧸ TG))).map
                 (PG : Subgroup (G ⧸ TG)).subtype : Subgroup (G ⧸ TG)) : Set (G ⧸ TG)) →*
                 Subgroup.normalizer
                   (((Subgroup.center (PH : Subgroup (H ⧸ TH))).map
                     (PH : Subgroup (H ⧸ TH)).subtype : Subgroup (H ⧸ TH)) : Set (H ⧸ TH))),
             Function.Injective ι ∧ Function.Surjective π ∧ ι.range = π.ker ∧
             groupHomology.HasTrivialHomology (ZMod p) T))) := by
  unfold SatisfiesConditionBPrime; rfl

@[simp, grind =]
theorem satisfiesConditionBPrime_iff (p : ℕ) {G : Type} [Group G] (H : Subgroup G) :
    SatisfiesConditionBPrime p H ↔
      ∃ (TG : Subgroup G) (_ : TG.Normal) (TH : Subgroup H) (_ : TH.Normal),
        groupHomology.HasTrivialHomology (ZMod p) TG ∧
        groupHomology.HasTrivialHomology (ZMod p) TH ∧
        ((∃ e : (H ⧸ TH) ≃* (G ⧸ TG),
           ∀ h : H, e (QuotientGroup.mk' TH h) = QuotientGroup.mk' TG (h : G)) ∨
         (Finite (G ⧸ TG) ∧ IsPNormal p (G ⧸ TG) ∧ ∃ (PG : Sylow p (G ⧸ TG)),
           ∃ e : (H ⧸ TH) ≃* Subgroup.normalizer
             (((Subgroup.center (PG : Subgroup (G ⧸ TG))).map
               (PG : Subgroup (G ⧸ TG)).subtype : Subgroup (G ⧸ TG)) : Set (G ⧸ TG)),
             ∀ h : H, ((e (QuotientGroup.mk' TH h) : _) : G ⧸ TG) = QuotientGroup.mk' TG (h : G)) ∨
         (Finite G ∧ ¬ p ∣ H.index ∧ IsPNormal p (G ⧸ TG) ∧ IsPNormal p (H ⧸ TH) ∧
           ∃ (PG : Sylow p (G ⧸ TG)) (PH : Sylow p (H ⧸ TH))
             (T : Type) (_ : Group T)
             (ι : T →* Subgroup.normalizer
               (((Subgroup.center (PG : Subgroup (G ⧸ TG))).map
                 (PG : Subgroup (G ⧸ TG)).subtype : Subgroup (G ⧸ TG)) : Set (G ⧸ TG)))
             (π : Subgroup.normalizer
               (((Subgroup.center (PG : Subgroup (G ⧸ TG))).map
                 (PG : Subgroup (G ⧸ TG)).subtype : Subgroup (G ⧸ TG)) : Set (G ⧸ TG)) →*
                 Subgroup.normalizer
                   (((Subgroup.center (PH : Subgroup (H ⧸ TH))).map
                     (PH : Subgroup (H ⧸ TH)).subtype : Subgroup (H ⧸ TH)) : Set (H ⧸ TH))),
             Function.Injective ι ∧ Function.Surjective π ∧ ι.range = π.ker ∧
             groupHomology.HasTrivialHomology (ZMod p) T)) := by
  rw [satisfiesConditionBPrime_def]

/-- **Implication Lemma (`Condition B' => Condition B`, diagram-compatible general form)**:
if `H ≤ G` satisfies `SatisfiesConditionBPrime p H`, then `H.subtype : H →* G` induces an
isomorphism `Hₙ(H, ℤ/p) ⟶ Hₙ(G, ℤ/p)` in every degree `n : ℕ`. -/
theorem SatisfiesConditionBPrime.isIso_groupHomology_zmod {p : ℕ} [Fact p.Prime]
    {G : Type} [Group G] {H : Subgroup G} (hB : SatisfiesConditionBPrime p H) (n : ℕ) :
    IsIso (groupHomology.map H.subtype
      (𝟙 (Rep.res H.subtype (Rep.trivial (ZMod p) G (ZMod p)))) n) := by
  let k := ZMod p
  obtain ⟨TG, _, TH, _, hTG, hTH, hcases⟩ := hB
  have : IsIso (groupHomology.map (QuotientGroup.mk' TG)
      (groupHomology.trivialToRes (k := k) (QuotientGroup.mk' TG) k) n) :=
    hTG.isIso_map_quotientGroupMk' n
  have : IsIso (groupHomology.map (QuotientGroup.mk' TH)
      (groupHomology.trivialToRes (k := k) (QuotientGroup.mk' TH) k) n) :=
    hTH.isIso_map_quotientGroupMk' n
  let eH : groupHomology (Rep.res H.subtype (Rep.trivial k G k)) n ≅
      groupHomology (Rep.trivial k H k) n :=
    groupHomology.mapIso (MulEquiv.refl H) (LinearEquiv.refl k k)
      (fun _ ↦ LinearMap.ext fun _ ↦ rfl) n
  rcases hcases with ⟨e, he⟩ | ⟨hfinQ, hQG, PG, e, he⟩ |
      ⟨hfinG, hidx, hQG, hQH, PG, PH, T, _, ι, π, hι, hπ, hex, hT⟩
  · let isoE : groupHomology (Rep.trivial k (H ⧸ TH) k) n ≅
        groupHomology (Rep.trivial k (G ⧸ TG) k) n :=
      groupHomology.mapIso e (LinearEquiv.refl k k) (fun _ ↦ LinearMap.ext fun _ ↦ rfl) n
    have hsq : groupHomology.map H.subtype (𝟙 (Rep.res H.subtype (Rep.trivial k G k))) n ≫
        groupHomology.map (QuotientGroup.mk' TG)
          (groupHomology.trivialToRes (k := k) (QuotientGroup.mk' TG) k) n =
        eH.hom ≫ groupHomology.map (QuotientGroup.mk' TH)
          (groupHomology.trivialToRes (k := k) (QuotientGroup.mk' TH) k) n ≫ isoE.hom := by
      dsimp only [eH, isoE]
      rw [groupHomology.mapIso_hom, groupHomology.mapIso_hom, ← groupHomology.map_comp,
        ← groupHomology.map_comp, ← groupHomology.map_comp]
      refine groupHomology.map_congr (by ext h; exact (he h).symm) ?_ n
      refine LinearMap.ext fun x ↦ ?_
      change (groupHomology.trivialToRes (k := k) (QuotientGroup.mk' TG) k).hom x =
        (groupHomology.trivialToRes (k := k) (QuotientGroup.mk' TH) k).hom x
      rw [groupHomology.trivialToRes_hom_apply, groupHomology.trivialToRes_hom_apply]
    have hcomp : IsIso (groupHomology.map H.subtype
        (𝟙 (Rep.res H.subtype (Rep.trivial k G k))) n ≫
        groupHomology.map (QuotientGroup.mk' TG)
          (groupHomology.trivialToRes (k := k) (QuotientGroup.mk' TG) k) n) := by
      rw [hsq]; infer_instance
    exact IsIso.of_isIso_comp_right _ (groupHomology.map (QuotientGroup.mk' TG)
      (groupHomology.trivialToRes (k := k) (QuotientGroup.mk' TG) k) n)
  · let N : Subgroup (G ⧸ TG) := Subgroup.normalizer
      (((Subgroup.center (PG : Subgroup (G ⧸ TG))).map
        (PG : Subgroup (G ⧸ TG)).subtype : Subgroup (G ⧸ TG)) : Set (G ⧸ TG))
    have : IsIso (groupHomology.map N.subtype
        (𝟙 (Rep.res N.subtype (Rep.trivial k (G ⧸ TG) k))) n) :=
      hQG.isIso_map_normalizer_center_groupHomology_zmod PG n
    let isoE : groupHomology (Rep.trivial k (H ⧸ TH) k) n ≅
        groupHomology (Rep.res N.subtype (Rep.trivial k (G ⧸ TG) k)) n :=
      groupHomology.mapIso e (LinearEquiv.refl k k) (fun _ ↦ LinearMap.ext fun _ ↦ rfl) n
    have hsq : groupHomology.map H.subtype (𝟙 (Rep.res H.subtype (Rep.trivial k G k))) n ≫
        groupHomology.map (QuotientGroup.mk' TG)
          (groupHomology.trivialToRes (k := k) (QuotientGroup.mk' TG) k) n =
        eH.hom ≫ groupHomology.map (QuotientGroup.mk' TH)
          (groupHomology.trivialToRes (k := k) (QuotientGroup.mk' TH) k) n ≫
          isoE.hom ≫ groupHomology.map N.subtype
            (𝟙 (Rep.res N.subtype (Rep.trivial k (G ⧸ TG) k))) n := by
      dsimp only [eH, isoE]
      rw [groupHomology.mapIso_hom, groupHomology.mapIso_hom, ← groupHomology.map_comp,
        ← groupHomology.map_comp, ← groupHomology.map_comp, ← groupHomology.map_comp]
      refine groupHomology.map_congr (by ext h; exact (he h).symm) ?_ n
      refine LinearMap.ext fun x ↦ ?_
      change (groupHomology.trivialToRes (k := k) (QuotientGroup.mk' TG) k).hom x =
        (groupHomology.trivialToRes (k := k) (QuotientGroup.mk' TH) k).hom x
      rw [groupHomology.trivialToRes_hom_apply, groupHomology.trivialToRes_hom_apply]
    have hcomp : IsIso (groupHomology.map H.subtype
        (𝟙 (Rep.res H.subtype (Rep.trivial k G k))) n ≫
        groupHomology.map (QuotientGroup.mk' TG)
          (groupHomology.trivialToRes (k := k) (QuotientGroup.mk' TG) k) n) := by
      rw [hsq]; infer_instance
    exact IsIso.of_isIso_comp_right _ (groupHomology.map (QuotientGroup.mk' TG)
      (groupHomology.trivialToRes (k := k) (QuotientGroup.mk' TG) k) n)
  · refine isIso_groupHomology_map_zmod_of_finrank_eq hidx n ?_
    have hG_q : Module.finrank k (groupHomology (Rep.trivial k G k) n) =
        Module.finrank k (groupHomology (Rep.trivial k (G ⧸ TG) k) n) :=
      (@asIso _ _ _ _ _ (hTG.isIso_map_quotientGroupMk' n)).toLinearEquiv.finrank_eq
    have hH_q : Module.finrank k (groupHomology (Rep.trivial k H k) n) =
        Module.finrank k (groupHomology (Rep.trivial k (H ⧸ TH) k) n) :=
      (@asIso _ _ _ _ _ (hTH.isIso_map_quotientGroupMk' n)).toLinearEquiv.finrank_eq
    rw [hG_q, hH_q, ← finrank_groupHomology_zmod_normalizer_center hQH PH n,
      ← finrank_groupHomology_zmod_normalizer_center hQG PG n,
      finrank_groupHomology_zmod_eq_of_extension hι hπ hex hT n]

/-- **Positive `[Nontrivial]` witness for Swan's Theorem and Condition B'**: in `G = S₄` at `p = 3`,
`G` is `3`-normal, a Sylow `3`-subgroup `P` satisfies `P < N_G(Z(P)) < G` (with `N_G(Z(P)) ≅ S₃`),
and `N_G(Z(P))` satisfies both `SatisfiesConditionBPrimeCoprime 3` and
`SatisfiesConditionBPrime 3`, hence has isomorphic mod `3` homology and `3`-primary Tate cohomology
to `S₄` in every degree. -/
theorem exists_swan_witness_perm_fin_four_three :
    ∃ (P : Sylow 3 (Equiv.Perm (Fin 4))),
      let N : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.normalizer
        (((Subgroup.center (P : Subgroup (Equiv.Perm (Fin 4)))).map
          (P : Subgroup (Equiv.Perm (Fin 4))).subtype : Subgroup (Equiv.Perm (Fin 4))) :
          Set (Equiv.Perm (Fin 4)))
      IsPNormal 3 (Equiv.Perm (Fin 4)) ∧
      (P : Subgroup (Equiv.Perm (Fin 4))) < N ∧ N < ⊤ ∧
      SatisfiesConditionBPrimeCoprime 3 N ∧
      SatisfiesConditionBPrime 3 N := by
  have hPN : IsPNormal 3 (Equiv.Perm (Fin 4)) :=
    IsPNormal.of_not_prime_cube_dvd_card (by rw [Nat.card_perm, Nat.card_fin]; decide)
  let c : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hc3 : orderOf c = 3 := by
    rw [orderOf_eq_iff (by decide)]
    exact ⟨by decide, fun m hm0 hm3 ↦ by interval_cases m <;> decide⟩
  have hfac : (Nat.card (Equiv.Perm (Fin 4))).factorization 3 = 1 := by
    have hcard : Nat.card (Equiv.Perm (Fin 4)) = 2 ^ 3 * 3 := by
      rw [Nat.card_perm, Nat.card_fin]; decide
    rw [hcard, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne (by decide),
      Nat.Prime.factorization Nat.prime_three, Finsupp.single_eq_same, zero_add]
  have hcardP : Nat.card (Subgroup.zpowers c) =
      3 ^ (Nat.card (Equiv.Perm (Fin 4))).factorization 3 := by
    rw [hfac, pow_one, Nat.card_zpowers, hc3]
  let P : Sylow 3 (Equiv.Perm (Fin 4)) := Sylow.ofCard (Subgroup.zpowers c) hcardP
  let Z : Subgroup (Equiv.Perm (Fin 4)) :=
    (Subgroup.center (P : Subgroup (Equiv.Perm (Fin 4)))).map
      (P : Subgroup (Equiv.Perm (Fin 4))).subtype
  let N : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.normalizer (Z : Set (Equiv.Perm (Fin 4)))
  have hZP : Z = (P : Subgroup (Equiv.Perm (Fin 4))) := by
    refine le_antisymm (Subgroup.map_subtype_le _) fun x hx ↦
      Subgroup.mem_map_subtype_center_iff.2 ⟨hx, fun y hy ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    exact (Commute.zpow_zpow_self c m k).eq
  have hmemP : ∀ x, x ∈ (P : Subgroup (Equiv.Perm (Fin 4))) ↔ x = 1 ∨ x = c ∨ x = c ^ 2 := by
    intro x
    change x ∈ Subgroup.zpowers c ↔ _
    constructor
    · intro hx
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
      have hmod : c ^ k = c ^ (k % (3 : ℤ)) := by
        rw [← zpow_mod_orderOf, hc3]; rfl
      rw [hmod]
      have h0 : 0 ≤ k % 3 := Int.emod_nonneg k (by decide)
      have h3 : k % 3 < 3 := Int.emod_lt_of_pos k (by decide)
      interval_cases (k % 3)
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact Subgroup.one_mem _
      · exact Subgroup.mem_zpowers c
      · exact Subgroup.pow_mem _ (Subgroup.mem_zpowers c) 2
  have hswap01_N : Equiv.swap (0 : Fin 4) 1 ∈ N := by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    change x ∈ Z ↔ Equiv.swap 0 1 * x * (Equiv.swap 0 1)⁻¹ ∈ Z
    rw [hZP, hmemP, hmemP]
    have hconj1 : Equiv.swap (0 : Fin 4) 1 * c * (Equiv.swap 0 1)⁻¹ = c ^ 2 := by decide
    have hconj2 : Equiv.swap (0 : Fin 4) 1 * c ^ 2 * (Equiv.swap 0 1)⁻¹ = c := by decide
    constructor
    · rintro (rfl | rfl | rfl)
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inr hconj1)
      · exact Or.inr (Or.inl hconj2)
    · intro h
      have hinv : x = Equiv.swap 0 1 * (Equiv.swap 0 1 * x * (Equiv.swap 0 1)⁻¹) *
          (Equiv.swap 0 1)⁻¹ := by
        have hsq : Equiv.swap (0 : Fin 4) 1 * Equiv.swap 0 1 = 1 := Equiv.swap_mul_self _ _
        simp [Equiv.swap_inv, ← mul_assoc, hsq]
      rw [hinv]
      rcases h with h | h | h <;> rw [h]
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inr hconj1)
      · exact Or.inr (Or.inl hconj2)
  have hswap01_notP : Equiv.swap (0 : Fin 4) 1 ∉ (P : Subgroup (Equiv.Perm (Fin 4))) := by
    rw [hmemP]; decide
  have hswap03_notN : Equiv.swap (0 : Fin 4) 3 ∉ N := by
    intro hmem
    have h1 := (Subgroup.mem_normalizer_iff.1 hmem c).1 (hZP ▸ (hmemP c).2 (Or.inr (Or.inl rfl)))
    rw [hZP, hmemP] at h1
    exact (by decide : ¬ (Equiv.swap (0 : Fin 4) 3 * c * (Equiv.swap 0 3)⁻¹ = 1 ∨
      Equiv.swap 0 3 * c * (Equiv.swap 0 3)⁻¹ = c ∨
      Equiv.swap 0 3 * c * (Equiv.swap 0 3)⁻¹ = c ^ 2)) h1
  let Q := Equiv.Perm (Fin 4) ⧸ (⊥ : Subgroup (Equiv.Perm (Fin 4)))
  let eG : Equiv.Perm (Fin 4) ≃* Q := QuotientGroup.quotientBot.symm
  let eN : (N ⧸ (⊥ : Subgroup N)) ≃* N := QuotientGroup.quotientBot
  let PQ : Sylow 3 Q :=
    P.comapOfInjective eG.symm.toMonoidHom eG.symm.injective
      (fun x _ ↦ ⟨eG x, eG.symm_apply_apply x⟩)
  let ZQ : Subgroup Q := (Subgroup.center (PQ : Subgroup Q)).map (PQ : Subgroup Q).subtype
  have hPQ_map : (PQ : Subgroup Q) = (P : Subgroup _).map eG.toMonoidHom := by
    ext q; obtain ⟨g, rfl⟩ := eG.surjective q
    simp [PQ, Sylow.coe_comapOfInjective, Subgroup.mem_map]
  have hZiff : ∀ u : Equiv.Perm (Fin 4), eG u ∈ ZQ ↔ u ∈ Z := fun u ↦ by
    rw [Subgroup.mem_map_subtype_center_iff, Subgroup.mem_map_subtype_center_iff, hPQ_map]
    constructor
    · rintro ⟨⟨u', hu', hu'e⟩, hc⟩
      have hu : u' = u := eG.injective hu'e
      refine ⟨hu ▸ hu', fun y hy ↦ eG.injective ?_⟩
      rw [map_mul, map_mul]; exact hc (eG y) ⟨y, hy, rfl⟩
    · rintro ⟨hu, hc⟩
      refine ⟨⟨u, hu, rfl⟩, fun y hy ↦ ?_⟩
      obtain ⟨y', hy', rfl⟩ := hy
      simp only [MulEquiv.coe_toMonoidHom, ← map_mul, hc y' hy']
  have hNQ_eq : Subgroup.normalizer (ZQ : Set Q) = N.map eG.toMonoidHom := by
    ext q; obtain ⟨g, rfl⟩ := eG.surjective q
    rw [Subgroup.mem_normalizer_iff, Subgroup.mem_map]
    constructor
    · intro hq
      refine ⟨g, Subgroup.mem_normalizer_iff.2 fun x ↦ ?_, rfl⟩
      have hx := hq (eG x)
      rw [hZiff, ← map_inv, ← map_mul, ← map_mul, hZiff] at hx
      exact hx
    · rintro ⟨g', hg', hge⟩
      have hgg : g' = g := eG.injective hge
      subst hgg
      intro y; obtain ⟨x, rfl⟩ := eG.surjective y
      rw [hZiff, ← map_inv, ← map_mul, ← map_mul, hZiff]
      exact Subgroup.mem_normalizer_iff.1 hg' x
  let eQN : (N ⧸ (⊥ : Subgroup N)) ≃* Subgroup.normalizer (ZQ : Set Q) :=
    eN.trans ((Subgroup.equivMapOfInjective N eG.toMonoidHom eG.injective).trans
      (MulEquiv.subgroupCongr hNQ_eq.symm))
  have hPQN : IsPNormal 3 Q := hPN.of_mulEquiv eG
  have hbotG : Nat.Coprime (Nat.card (⊥ : Subgroup (Equiv.Perm (Fin 4)))) 3 := by
    rw [Nat.card_unique]; exact Nat.coprime_one_left 3
  have hbotN : Nat.Coprime (Nat.card (⊥ : Subgroup N)) 3 := by
    rw [Nat.card_unique]; exact Nat.coprime_one_left 3
  refine ⟨P, hPN, lt_of_le_of_ne P.le_normalizer_center (fun h ↦ hswap01_notP (h ▸ hswap01_N)),
    lt_top_iff_ne_top.2 (fun h ↦ hswap03_notN (by
      change Equiv.swap (0 : Fin 4) 3 ∈ Subgroup.normalizer _; rw [h]; trivial)), ?_, ?_⟩
  · refine ⟨⊥, inferInstance, ⊥, inferInstance, hbotG, hbotN,
      Or.inr (Or.inl ⟨hPQN, PQ, ⟨eQN⟩⟩)⟩
  · refine ⟨⊥, inferInstance, ⊥, inferInstance,
      groupHomology.hasTrivialHomology_zmod_of_coprime hbotG,
      groupHomology.hasTrivialHomology_zmod_of_coprime hbotN,
      Or.inr (Or.inl ⟨inferInstance, hPQN, PQ, eQN, fun _ ↦ rfl⟩)⟩

/-- **Negative sharpness witness (necessity of `p`-normality in Swan's Theorem)**: `G = S₄` is not
`2`-normal, and for a Sylow `2`-subgroup `P` of `S₄`, `N = N_G(Z(P)) = P` has `H₁(N, ℤ/2)` of
dimension `2` while `H₁(G, ℤ/2)` has dimension `1`, so inclusion `N →* G` does **not** induce an
isomorphism on `H₁(-, ℤ/2)` (and `H₁(N, ℤ/2)` is not even isomorphic to `H₁(G, ℤ/2)`). -/
theorem exists_not_isPNormal_swan_counterexample_perm_fin_four_two :
    ¬ IsPNormal 2 (Equiv.Perm (Fin 4)) ∧
    ∃ (P : Sylow 2 (Equiv.Perm (Fin 4))),
      let N : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.normalizer
        (((Subgroup.center (P : Subgroup (Equiv.Perm (Fin 4)))).map
          (P : Subgroup (Equiv.Perm (Fin 4))).subtype : Subgroup (Equiv.Perm (Fin 4))) :
          Set (Equiv.Perm (Fin 4)))
      ¬ IsIso (groupHomology.map N.subtype
        (𝟙 (Rep.res N.subtype (Rep.trivial (ZMod 2) (Equiv.Perm (Fin 4)) (ZMod 2)))) 1) ∧
      IsEmpty (groupHomology (Rep.trivial (ZMod 2) N (ZMod 2)) 1 ≅
        groupHomology (Rep.trivial (ZMod 2) (Equiv.Perm (Fin 4)) (ZMod 2)) 1) := by
  refine ⟨not_isPNormal_two_perm_fin_four, ?_⟩
  let z₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let H₁ : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.centralizer {z₁}
  have hfac : (Nat.card (Equiv.Perm (Fin 4))).factorization 2 = 3 := by
    have hcard : Nat.card (Equiv.Perm (Fin 4)) = 2 ^ 3 * 3 := by
      rw [Nat.card_perm, Nat.card_fin]; decide
    rw [hcard, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.Prime.factorization Nat.prime_three, Finsupp.single_eq_of_ne (by decide), add_zero]
  have hcard₁ : Nat.card H₁ = 2 ^ (Nat.card (Equiv.Perm (Fin 4))).factorization 2 := by
    rw [hfac, Nat.card_congr (show H₁ ≃ {x : Equiv.Perm (Fin 4) // z₁ * x = x * z₁} from
      Equiv.subtypeEquivRight fun x ↦ by simp [H₁, Subgroup.mem_centralizer_iff]),
      Nat.card_eq_fintype_card]
    decide
  let P : Sylow 2 (Equiv.Perm (Fin 4)) := Sylow.ofCard H₁ hcard₁
  let Z : Subgroup (Equiv.Perm (Fin 4)) :=
    (Subgroup.center (P : Subgroup (Equiv.Perm (Fin 4)))).map
      (P : Subgroup (Equiv.Perm (Fin 4))).subtype
  let N : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.normalizer (Z : Set (Equiv.Perm (Fin 4)))
  have hNP : N = H₁ := by
    refine le_antisymm ?_ P.le_normalizer_center
    intro g hg
    have hz₁_Z : z₁ ∈ Z := by
      rw [Subgroup.mem_map_subtype_center_iff]
      refine ⟨Subgroup.mem_centralizer_iff.2 fun _ hy ↦ by rw [hy], fun y hy ↦ ?_⟩
      exact (Subgroup.mem_centralizer_iff.1 hy z₁ rfl).symm
    have hconj : g * z₁ * g⁻¹ ∈ Z := (Subgroup.mem_normalizer_iff.1 hg z₁).1 hz₁_Z
    have hZ_sub : ∀ x ∈ Z, x = 1 ∨ x = z₁ := fun x hx ↦ by
      rw [Subgroup.mem_map_subtype_center_iff] at hx
      have hdec : ∀ x : Equiv.Perm (Fin 4),
          (z₁ * x = x * z₁ ∧ ∀ y : Equiv.Perm (Fin 4), z₁ * y = y * z₁ → y * x = x * y) →
          x = 1 ∨ x = z₁ := by decide
      exact hdec x ⟨Subgroup.mem_centralizer_iff.1 hx.1 z₁ rfl,
        fun y hy ↦ hx.2 y (Subgroup.mem_centralizer_iff.2 fun _ hw ↦ hw ▸ hy)⟩
    rcases hZ_sub _ hconj with h1 | h2
    · have : z₁ = 1 := by
        have := congrArg (fun u ↦ g⁻¹ * u * g) h1; simpa [mul_assoc] using this
      exact absurd this (by decide)
    · rw [Subgroup.mem_centralizer_iff]
      intro w hw; rw [Set.mem_singleton_iff.1 hw]
      calc z₁ * g = (g * z₁ * g⁻¹) * g := by rw [h2]
        _ = g * z₁ := by group
  have hcard_S4 : Nat.card (Additive (Equiv.Perm (Fin 4)) →+ ZMod 2) ≤ 2 := by
    let ev : (Additive (Equiv.Perm (Fin 4)) →+ ZMod 2) → ZMod 2 :=
      fun φ ↦ φ (Additive.ofMul (Equiv.swap 0 1))
    have hinj : Function.Injective ev := fun φ₁ φ₂ hφ ↦ by
      ext x
      have hswap : ∀ a b : Fin 4, a ≠ b →
          φ₁ (Additive.ofMul (Equiv.swap a b)) = φ₂ (Additive.ofMul (Equiv.swap a b)) := by
        intro a b hab
        have hex : ∃ c : Equiv.Perm (Fin 4), c * Equiv.swap 0 1 * c⁻¹ = Equiv.swap a b := by
          revert a b; decide
        obtain ⟨c, hc⟩ := hex
        have hconj : ∀ (φ : Additive (Equiv.Perm (Fin 4)) →+ ZMod 2) (u : Equiv.Perm (Fin 4)),
            φ (Additive.ofMul (c * u * c⁻¹)) = φ (Additive.ofMul u) := fun φ u ↦ by
          rw [ofMul_mul, ofMul_mul, map_add, map_add, ofMul_inv, map_neg, add_right_comm,
            add_neg_cancel, zero_add]
        rw [← hc, hconj, hconj]; exact hφ
      have hgen : ∀ g : Equiv.Perm (Fin 4),
          φ₁ (Additive.ofMul g) = φ₂ (Additive.ofMul g) := fun g ↦ by
        induction g using Equiv.Perm.swap_induction_on with
        | one => change φ₁ 0 = φ₂ 0; simp
        | swap_mul f a b hab ih =>
          rw [ofMul_mul, map_add, map_add, hswap a b hab, ih]
      exact hgen (Additive.toMul x)
    calc Nat.card (Additive (Equiv.Perm (Fin 4)) →+ ZMod 2)
        ≤ Nat.card (ZMod 2) := Nat.card_le_card_of_injective ev hinj
      _ = 2 := Nat.card_zmod 2
  have hcard_N : 4 ≤ Nat.card (Additive N →+ ZMod 2) := by
    let φ₁ : Additive N →+ ZMod 2 :=
      { toFun x := if Equiv.Perm.sign (Additive.toMul x).1 = 1 then 0 else 1
        map_zero' := by simp
        map_add' x y := by
          change (if Equiv.Perm.sign ((Additive.toMul x).1 * (Additive.toMul y).1) = 1
            then (0 : ZMod 2) else 1) = _
          rw [map_mul]
          rcases Int.units_eq_one_or (Equiv.Perm.sign (Additive.toMul x).1) with ha | ha <;>
            rcases Int.units_eq_one_or (Equiv.Perm.sign (Additive.toMul y).1) with hb | hb <;>
            rw [ha, hb] <;> decide }
    let φ₂ : Additive N →+ ZMod 2 :=
      { toFun x := if (Additive.toMul x).1 0 = 0 ∨ (Additive.toMul x).1 0 = 2 then 0 else 1
        map_zero' := by simp
        map_add' x y := by
          have hx : (Additive.toMul x).1 ∈ H₁ := hNP ▸ (Additive.toMul x).2
          have hy : (Additive.toMul y).1 ∈ H₁ := hNP ▸ (Additive.toMul y).2
          have hx' : z₁ * (Additive.toMul x).1 = (Additive.toMul x).1 * z₁ :=
            Subgroup.mem_centralizer_iff.1 hx z₁ rfl
          have hy' : z₁ * (Additive.toMul y).1 = (Additive.toMul y).1 * z₁ :=
            Subgroup.mem_centralizer_iff.1 hy z₁ rfl
          have hdec : ∀ a b : Equiv.Perm (Fin 4),
              z₁ * a = a * z₁ → z₁ * b = b * z₁ →
              (if (a * b) 0 = 0 ∨ (a * b) 0 = 2 then (0 : ZMod 2) else 1) =
              (if a 0 = 0 ∨ a 0 = 2 then (0 : ZMod 2) else 1) +
                (if b 0 = 0 ∨ b 0 = 2 then (0 : ZMod 2) else 1) := by decide
          exact hdec (Additive.toMul x).1 (Additive.toMul y).1 hx' hy' }
    let f : (ZMod 2 × ZMod 2) → (Additive N →+ ZMod 2) := fun ⟨a, b⟩ ↦ a.val • φ₁ + b.val • φ₂
    have hsw02 : Equiv.swap (0 : Fin 4) 2 ∈ N := hNP ▸
      Subgroup.mem_centralizer_iff.2 fun _ hw ↦ hw ▸ (by decide)
    have hsw0123 : Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 ∈ N := hNP ▸
      Subgroup.mem_centralizer_iff.2 fun _ hw ↦ hw ▸ (by decide)
    have hinj : Function.Injective f := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
      have h1 := congrArg (fun φ : Additive N →+ ZMod 2 ↦
        φ (Additive.ofMul ⟨Equiv.swap 0 2, hsw02⟩)) h
      have h2 := congrArg (fun φ : Additive N →+ ZMod 2 ↦
        φ (Additive.ofMul ⟨Equiv.swap 0 1 * Equiv.swap 2 3, hsw0123⟩)) h
      have hφ₁_1 : φ₁ (Additive.ofMul ⟨Equiv.swap 0 2, hsw02⟩) = 1 := by
        change (if Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 2) = 1 then (0 : ZMod 2) else 1) = 1
        decide
      have hφ₂_1 : φ₂ (Additive.ofMul ⟨Equiv.swap 0 2, hsw02⟩) = 0 := by
        change (if (Equiv.swap (0 : Fin 4) 2) 0 = 0 ∨ (Equiv.swap (0 : Fin 4) 2) 0 = 2
          then (0 : ZMod 2) else 1) = 0
        decide
      have hφ₁_2 : φ₁ (Additive.ofMul ⟨Equiv.swap 0 1 * Equiv.swap 2 3, hsw0123⟩) = 0 := by
        change (if Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) = 1
          then (0 : ZMod 2) else 1) = 0
        decide
      have hφ₂_2 : φ₂ (Additive.ofMul ⟨Equiv.swap 0 1 * Equiv.swap 2 3, hsw0123⟩) = 1 := by
        change (if ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 0) = 0 ∨
          ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 0) = 2
          then (0 : ZMod 2) else 1) = 1
        decide
      simp only [f, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, hφ₁_1, hφ₂_1, hφ₁_2, hφ₂_2,
        nsmul_eq_mul, mul_zero, mul_one, add_zero, zero_add, ZMod.natCast_zmod_val] at h1 h2
      exact Prod.ext h1 h2
    have : Finite (Additive N →+ ZMod 2) := Finite.of_injective _ DFunLike.coe_injective
    calc 4 = Nat.card (ZMod 2 × ZMod 2) := by rw [Nat.card_prod, Nat.card_zmod]
      _ ≤ Nat.card (Additive N →+ ZMod 2) := Nat.card_le_card_of_injective f hinj
  have hno_iso : IsEmpty (groupHomology (Rep.trivial (ZMod 2) N (ZMod 2)) 1 ≅
      groupHomology (Rep.trivial (ZMod 2) (Equiv.Perm (Fin 4)) (ZMod 2)) 1) := ⟨fun e ↦ by
    have hdual : groupCohomology (Rep.trivial (ZMod 2) (Equiv.Perm (Fin 4)) (ZMod 2)) 1 ≅
        groupCohomology (Rep.trivial (ZMod 2) N (ZMod 2)) 1 :=
      groupHomology.groupCohomologyIsoDualGroupHomology (ZMod 2) (Equiv.Perm (Fin 4)) 1 ≪≫
        e.toLinearEquiv.dualMap.toModuleIso ≪≫
        (groupHomology.groupCohomologyIsoDualGroupHomology (ZMod 2) N 1).symm
    have hH1 := (groupCohomology.H1IsoOfIsTrivial
      (Rep.trivial (ZMod 2) (Equiv.Perm (Fin 4)) (ZMod 2))).symm ≪≫ hdual ≪≫
      groupCohomology.H1IsoOfIsTrivial (Rep.trivial (ZMod 2) N (ZMod 2))
    have hcard_eq : Nat.card (Additive (Equiv.Perm (Fin 4)) →+ ZMod 2) =
        Nat.card (Additive N →+ ZMod 2) := Nat.card_congr hH1.toLinearEquiv.toEquiv
    omega⟩
  refine ⟨P, fun hiso ↦ hno_iso.false ?_, hno_iso⟩
  exact (groupHomology.mapIso (MulEquiv.refl N) (LinearEquiv.refl (ZMod 2) (ZMod 2))
    (fun _ ↦ rfl) 1).symm ≪≫ @asIso _ _ _ _ _ hiso

/-- **Infinite-group sharpness witness (necessity of diagram compatibility / finite index in
Condition B')**: in the infinite group `G = Multiplicative ℤ` with `H = 3ℤ ≤ G` and `p = 3`,
`H ≃* G` abstractly (so Clause 1's abstract isomorphism `H ⧸ ⊥ ≃* G ⧸ ⊥` holds), yet the
inclusion `H.subtype : H →* G` induces the **zero** map on `H₁(-, ℤ/3)` and is **not** an
isomorphism. -/
theorem exists_infinite_quotient_iso_not_homology_iso :
    ∃ (G : Type) (_ : Group G) (_ : Infinite G) (H : Subgroup G),
      Nonempty (H ≃* G) ∧
      ¬ IsIso (groupHomology.map H.subtype
        (𝟙 (Rep.res H.subtype (Rep.trivial (ZMod 3) G (ZMod 3)))) 1) := by
  let G := Multiplicative ℤ
  let π : G →* Multiplicative (ZMod 3) := (Int.castAddHom (ZMod 3)).toMultiplicative
  let H : Subgroup G := π.ker
  have hH_equiv : H ≃* G :=
    { toFun := fun ⟨x, _⟩ ↦ Multiplicative.ofAdd (Multiplicative.toAdd x / 3)
      invFun := fun y ↦ ⟨Multiplicative.ofAdd (3 * Multiplicative.toAdd y), by
        change ((3 * Multiplicative.toAdd y : ℤ) : ZMod 3) = 0
        rw [Int.cast_mul]; change (3 : ZMod 3) * _ = 0
        have h3 : (3 : ZMod 3) = 0 := by decide
        rw [h3, zero_mul]⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        change Multiplicative.ofAdd (3 * (Multiplicative.toAdd x / 3)) = x
        have hdvd : (3 : ℤ) ∣ Multiplicative.toAdd x :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 hx
        rw [Int.mul_ediv_cancel' hdvd]; rfl
      right_inv := fun y ↦ by
        change Multiplicative.ofAdd (3 * Multiplicative.toAdd y / 3) = y
        rw [Int.mul_ediv_cancel_left _ (by decide)]; rfl
      map_mul' := fun ⟨x, hx⟩ ⟨y, _⟩ ↦ by
        change Multiplicative.ofAdd ((Multiplicative.toAdd x + Multiplicative.toAdd y) / 3) =
          Multiplicative.ofAdd (Multiplicative.toAdd x / 3 + Multiplicative.toAdd y / 3)
        have hdx : (3 : ℤ) ∣ Multiplicative.toAdd x :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 hx
        rw [Int.add_ediv_of_dvd_left hdx] }
  refine ⟨G, inferInstance, inferInstance, H, ⟨hH_equiv⟩, fun hiso ↦ ?_⟩
  let A : Rep.{0} (ZMod 3) G := Rep.trivial (ZMod 3) G (ZMod 3)
  have : H.Normal := MonoidHom.normal_ker π
  have hcomp0 : (groupHomology.HCoresCoinf A H 1).f ≫ (groupHomology.HCoresCoinf A H 1).g = 0 :=
    (groupHomology.HCoresCoinf A H 1).zero
  have hf_iso : IsIso (groupHomology.HCoresCoinf A H 1).f := hiso
  have hg_zero : (groupHomology.HCoresCoinf A H 1).g = 0 :=
    (cancel_epi (groupHomology.HCoresCoinf A H 1).f).1 (by rw [hcomp0, Limits.comp_zero])
  have hg_epi : Epi (groupHomology.HCoresCoinf A H 1).g := groupHomology.epi_coinf_one A H
  have hid0 : 𝟙 (groupHomology.HCoresCoinf A H 1).X₃ = 0 :=
    (cancel_epi (groupHomology.HCoresCoinf A H 1).g).1 (by
      rw [hg_zero, Limits.zero_comp, Limits.comp_zero])
  have hsubQ : Subsingleton (groupHomology (A.quotientToCoinvariants H) 1) :=
    subsingleton_of_forall_eq 0 fun x ↦ by
      have hx := congr($hid0 x)
      exact hx
  let eQ : (G ⧸ H) ≃* Multiplicative (ZMod 3) :=
    QuotientGroup.quotientKerEquivOfSurjective π ZMod.intCast_surjective
  have hker_bot : Representation.Coinvariants.ker (Rep.res H.subtype A).ρ = ⊥ := by
    rw [Representation.Coinvariants.ker, Submodule.span_eq_bot]
    rintro _ ⟨⟨_, v⟩, rfl⟩
    exact sub_self v
  have eTriv : A.quotientToCoinvariants H ≅ Rep.trivial (ZMod 3) (G ⧸ H) (ZMod 3) :=
    Rep.mkIso <| Representation.Equiv.mk
      (Submodule.quotEquivOfEqBot _ hker_bot)
      fun q ↦ QuotientGroup.induction_on q fun _ ↦ LinearMap.ext fun x ↦
        Submodule.Quotient.induction_on _ x fun _ ↦ rfl
  have eH1 : groupHomology (A.quotientToCoinvariants H) 1 ≅
      groupHomology (Rep.trivial (ZMod 3) (Multiplicative (ZMod 3)) (ZMod 3)) 1 :=
    (groupHomology.functor (ZMod 3) (G ⧸ H) 1).mapIso eTriv ≪≫
      groupHomology.mapIso eQ (LinearEquiv.refl (ZMod 3) (ZMod 3)) (fun _ ↦ rfl) 1
  have hsubZ3 : Subsingleton
      (groupHomology (Rep.trivial (ZMod 3) (Multiplicative (ZMod 3)) (ZMod 3)) 1) :=
    eH1.toLinearEquiv.toEquiv.symm.subsingleton
  have hsubCoh := (groupHomology.subsingleton_groupCohomology_trivial_iff
    (ZMod 3) (Multiplicative (ZMod 3)) 1).2 hsubZ3
  have hsubHom : Subsingleton (Additive (Multiplicative (ZMod 3)) →+ ZMod 3) :=
    (groupCohomology.H1IsoOfIsTrivial
      (Rep.trivial (ZMod 3) (Multiplicative (ZMod 3)) (ZMod 3)))
      |>.toLinearEquiv.toEquiv.symm.subsingleton
  have hne : (AddMonoidHom.id (ZMod 3) : Additive (Multiplicative (ZMod 3)) →+ ZMod 3) ≠ 0 :=
    fun h ↦ (by decide : (1 : ZMod 3) ≠ 0) (congrArg (fun φ ↦ φ (1 : ZMod 3)) h)
  exact hne (@Subsingleton.elim _ hsubHom _ _)

end ConditionBPrime

end Group

end
