module

public import PaperLib.GroupTheory.FiniteSimpleGroup.BrauerThirdMain
public import PaperLib.GroupTheory.FiniteSimpleGroup.NagaoVanishing
public import PaperLib.RepresentationTheory.BrauerBlock.BrauerCharacter
public import PaperLib.RepresentationTheory.BrauerBlock.OrdinaryBlockKernel
public import PaperLib.RepresentationTheory.BrauerBlock.PrincipalBlockNilpotent
public import TauCeti.RepresentationTheory.CharacterTable.Table

import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.OfModule

/-!
# Principal 2-Block Character Corollaries (C1), (C2), (C3)

Using Brauer's Third Main Theorem (`BrauerThirdMain`) and the submodule-free Nagao vanishing
theorem (`NagaoVanishing`), this module proves the three modular block-theoretic inputs needed for
Glauberman's $Z^*$-theorem over `ZStarField := AlgebraicClosure ℚ_[2]`:

1. **Corollary (C1)** (`irreducibleCharacter_mul_of_mem_piCore_centralizer`): for any `2`-element
   `x : G`, any `y ∈ O_{2'}(C_G(x))`, and any `χ ∈ Irr(B₀(G))`, `χ(x * y) = χ(x)`.
2. **Corollary (C2)** (`sum_irreducibleCharacter_mul_of_not_inPrincipalTwoBlock`): for any
   nontrivial `2`-element `x : G` with `C_G(x)` $2$-nilpotent and any `χ ∉ Irr(B₀(G))`,
   `∑ y ∈ O_{2'}(C_G(x)), χ(x * y) = 0`.
3. **Corollary (C3)** (`sum_irreducibleCharacter_one_mul_eq_zero_of_even_orderOf`): for every
   $2$-singular `g : G` (`2 ∣ orderOf g`), `∑ χ ∈ Irr(B₀(G)), χ(1) * χ(g) = 0`.
-/

public section

open scoped MonoidAlgebra

namespace PraegerSocle

/-- The embedded Henselian lift of `principalBlockIdempotent ZStarResidue G` in
`MonoidAlgebra ZStarField G`. -/
noncomputable def principalBlockLiftK (G : Type) [Group G] [Finite G] :
    MonoidAlgebra ZStarField G :=
  MonoidAlgebra.mapRingHom G zstarAlgebraMap
    (MonoidAlgebra.centralLift zstarResidue_surj zstarResidue_ker
      (MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent
        ZStarResidue G).mem_centralIdempotents)

/-- Membership of the `i`-th irreducible character of `G` over `ZStarField` in the principal
`2`-block `B₀(G)`. -/
def inPrincipalTwoBlock {G : Type} [Group G] [Finite G]
    [Invertible (Nat.card G : ZStarField)] (i : Fin (Nat.card (ConjClasses G))) : Prop :=
  MonoidAlgebra.BelongsToBlock (principalBlockLiftK G)
    (TauCeti.irreducibleRepresentation ZStarField i).asModule

/-! ### 1. Principal Block Corollaries (C1) and (C2) -/

/-- The trivial character belongs to the principal `2`-block `B₀(G)`. -/
theorem inPrincipalTwoBlock_of_irreducibleCharacter_eq_one {G : Type} [Group G] [Finite G]
    [Invertible (Nat.card G : ZStarField)] {i : Fin (Nat.card (ConjClasses G))}
    (hi : TauCeti.irreducibleCharacter ZStarField i = fun _ : G ↦ (1 : ZStarField)) :
    inPrincipalTwoBlock i := by
  let _ : Algebra ℤ_[2] ZStarField := zstarAlgebraMap.toAlgebra
  have htriv : MonoidAlgebra.BelongsToBlock (principalBlockLiftK G)
      (Representation.trivial ZStarField G ZStarField).asModule :=
    MonoidAlgebra.belongsToBlock_mapRingHom_centralLift_principalBlockIdempotent_trivial
      zstarResidue_surj zstarResidue_ker
  have hdeg : TauCeti.characterDegree ZStarField i = 1 := by
    have h1 := congrFun hi 1
    rw [TauCeti.irreducibleCharacter_one] at h1
    exact Nat.cast_injective h1
  have hker : ∀ g : G, TauCeti.irreducibleRepresentation ZStarField i g = 1 := fun g ↦ by
    have hfin :
        Module.finrank ZStarField
          (Fin (TauCeti.characterDegree ZStarField i) → ZStarField) = 1 := by
      simp [hdeg]
    let ρi := TauCeti.irreducibleRepresentation ZStarField i
    let v₀ : Fin (TauCeti.characterDegree ZStarField i) → ZStarField := fun _ ↦ 1
    have htr_g : LinearMap.trace ZStarField _ (ρi g) = 1 := by
      have h1 := congrFun hi g
      rwa [← TauCeti.character_irreducibleRepresentation] at h1
    have hscal : ∃ c : ZStarField, ρi g = c • LinearMap.id := by
      have hspan : ∀ w : Fin (TauCeti.characterDegree ZStarField i) → ZStarField,
          w = (w ⟨0, by omega⟩) • v₀ := fun w ↦ by
        ext ⟨j, hj⟩
        have hj0 : j = 0 := by omega
        subst hj0; simp [v₀]
      refine ⟨(ρi g v₀) ⟨0, by omega⟩, LinearMap.ext fun w ↦ ?_⟩
      have h1 := hspan (ρi g v₀)
      calc ρi g w = ρi g ((w ⟨0, by omega⟩) • v₀) := by rw [← hspan w]
        _ = (w ⟨0, by omega⟩) • ρi g v₀ := map_smul _ _ _
        _ = (w ⟨0, by omega⟩) • (((ρi g v₀) ⟨0, by omega⟩) • v₀) := by rw [← h1]
        _ = ((ρi g v₀) ⟨0, by omega⟩) • ((w ⟨0, by omega⟩) • v₀) := by
            rw [smul_smul, smul_smul, mul_comm]
        _ = (((ρi g v₀) ⟨0, by omega⟩) • LinearMap.id) w := by
            simp only [LinearMap.smul_apply, LinearMap.id_apply, ← hspan w]
    obtain ⟨c, hc⟩ := hscal
    rw [hc, map_smul, LinearMap.trace_id, hfin, Nat.cast_one, smul_eq_mul, mul_one] at htr_g
    rw [hc, htr_g, one_smul]; rfl
  rw [inPrincipalTwoBlock, MonoidAlgebra.belongsToBlock_asModule_iff]
  have haug : MonoidAlgebra.augmentation ZStarField G (principalBlockLiftK G) = 1 :=
    (MonoidAlgebra.belongsToBlock_trivial_iff_augmentation_eq_one (principalBlockLiftK G)).mp htriv
  have hact_eq : ∀ z : MonoidAlgebra ZStarField G,
      (TauCeti.irreducibleRepresentation ZStarField i).asAlgebraHom z =
        (MonoidAlgebra.augmentation ZStarField G z) • LinearMap.id := fun z ↦ by
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => simp [map_add, add_smul, hu, hv]
    | single g r =>
      rw [Representation.asAlgebraHom_single, hker g]
      simp [MonoidAlgebra.augmentation_single, Module.End.one_eq_id]
  rw [hact_eq, haug, one_smul]; rfl

/-- Helper: `brauerRestrict` on `b₀G` implies `eG * (1 - ι(eH))` and `(1 - eG) * ι(eH)` have
coefficients in `maximalIdeal ℤ_[2]` on `H = C_G(x)`. -/
private lemma mul_centralLift_coeff_mem_maximalIdeal_on_centralizer {G : Type} [Group G] [Finite G]
    {x : G} (hx2 : IsPGroup 2 (Subgroup.zpowers x)) :
    let H := Subgroup.centralizer ({x} : Set G)
    let eG := MonoidAlgebra.centralLift zstarResidue_surj zstarResidue_ker
      (MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent
        ZStarResidue G).mem_centralIdempotents
    let eH : MonoidAlgebra ℤ_[2] G := MonoidAlgebra.mapDomainRingHom ℤ_[2] H.subtype
      (MonoidAlgebra.centralLift zstarResidue_surj zstarResidue_ker
        (MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent
          ZStarResidue H).mem_centralIdempotents)
    (∀ h ∈ H, (eG * (1 - eH)).coeff h ∈ IsLocalRing.maximalIdeal ℤ_[2]) ∧
      (∀ h ∈ H, ((1 - eG) * eH).coeff h ∈ IsLocalRing.maximalIdeal ℤ_[2]) := by
  have _ : CharP ZStarResidue 2 := charP_zstarResidue
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let Q := Subgroup.zpowers x
  let H := Subgroup.centralizer ({x} : Set G)
  have hQH : Subgroup.centralizer (Q : Set G) = H := by
    ext g
    simp only [Q, H, Subgroup.mem_centralizer_iff, SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · intro hg z hz; rw [hz]; exact hg x (Subgroup.mem_zpowers x)
    · intro hg z hz
      obtain ⟨k, rfl⟩ := hz
      have hcomm : Commute x g := hg x rfl
      exact (hcomm.zpow_left k).eq
  let eG := MonoidAlgebra.centralLift zstarResidue_surj zstarResidue_ker
    (MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent
      ZStarResidue G).mem_centralIdempotents
  let eH₀ := MonoidAlgebra.centralLift zstarResidue_surj zstarResidue_ker
    (MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent
      ZStarResidue H).mem_centralIdempotents
  let eH : MonoidAlgebra ℤ_[2] G := MonoidAlgebra.mapDomainRingHom ℤ_[2] H.subtype eH₀
  let bG := MonoidAlgebra.principalBlockIdempotent ZStarResidue G
  let bH₀ := MonoidAlgebra.principalBlockIdempotent ZStarResidue H
  let bH : MonoidAlgebra ZStarResidue G := MonoidAlgebra.mapDomainRingHom ZStarResidue H.subtype bH₀
  have hred_eG : MonoidAlgebra.mapRingHom G (algebraMap ℤ_[2] ZStarResidue) eG = bG :=
    MonoidAlgebra.mapRingHom_centralLift _ _ _
  have hred_eH : MonoidAlgebra.mapRingHom G (algebraMap ℤ_[2] ZStarResidue) eH = bH := by
    have hcomm_map : ∀ u : MonoidAlgebra ℤ_[2] H,
        MonoidAlgebra.mapRingHom G (algebraMap ℤ_[2] ZStarResidue)
          (MonoidAlgebra.mapDomainRingHom ℤ_[2] H.subtype u) =
        MonoidAlgebra.mapDomainRingHom ZStarResidue H.subtype
          (MonoidAlgebra.mapRingHom H (algebraMap ℤ_[2] ZStarResidue) u) := fun u ↦ by
      induction u using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
      | single h r => simp [MonoidAlgebra.mapDomainRingHom]
    rw [hcomm_map, MonoidAlgebra.mapRingHom_centralLift]
  -- By Brauer's Third Main Theorem, `bG` agrees with `bH` on `H`
  have hbG_on_H : ∀ h : H, bG.coeff h.1 = bH₀.coeff h := by
    have hthird := brauerRestrict_principalBlockIdempotent (F := ZStarResidue) Q hx2
    let eEquiv : Subgroup.centralizer (Q : Set G) ≃* H := MulEquiv.subgroupCongr hQH
    have hdom : MonoidAlgebra.domCongr ZStarResidue ZStarResidue eEquiv
        (MonoidAlgebra.principalBlockIdempotent ZStarResidue (Subgroup.centralizer (Q : Set G))) =
        bH₀ := by
      have hbi := MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent ZStarResidue
        (Subgroup.centralizer (Q : Set G))
      let φ := MonoidAlgebra.domCongr ZStarResidue ZStarResidue eEquiv
      have hcent : φ (MonoidAlgebra.principalBlockIdempotent ZStarResidue _) ∈
          TauCeti.centralIdempotents (MonoidAlgebra ZStarResidue H) := by
        rcases TauCeti.mem_centralIdempotents.mp hbi.mem_centralIdempotents with ⟨hid, hc⟩
        refine TauCeti.mem_centralIdempotents.mpr ⟨hid.map φ, Subring.mem_center_iff.mpr fun y ↦ ?_⟩
        simpa only [map_mul, AlgEquiv.apply_symm_apply] using
          congrArg φ (Subring.mem_center_iff.mp hc (φ.symm y))
      have hblock : Ring.IsBlockIdempotent
          (φ (MonoidAlgebra.principalBlockIdempotent ZStarResidue _)) := by
        refine ⟨hcent, fun h0 ↦ hbi.ne_zero (φ.injective (h0.trans (map_zero _).symm)),
          fun c₁ c₂ hc₁ hc₂ hmul hsum ↦ ?_⟩
        have hsymm : ∀ w ∈ TauCeti.centralIdempotents (MonoidAlgebra ZStarResidue H),
            φ.symm w ∈ TauCeti.centralIdempotents
              (MonoidAlgebra ZStarResidue (Subgroup.centralizer (Q : Set G))) := fun w hw ↦ by
          rcases TauCeti.mem_centralIdempotents.mp hw with ⟨hid, hc⟩
          refine TauCeti.mem_centralIdempotents.mpr
            ⟨hid.map φ.symm, Subring.mem_center_iff.mpr fun y ↦ ?_⟩
          simpa only [map_mul, AlgEquiv.symm_apply_apply] using
            congrArg φ.symm (Subring.mem_center_iff.mp hc (φ y))
        rcases hbi.2.2 _ _ (hsymm c₁ hc₁) (hsymm c₂ hc₂)
          (by rw [← map_mul, hmul, map_zero])
          (by rw [← map_add, hsum, AlgEquiv.symm_apply_apply]) with h1 | h2
        · exact Or.inl (φ.symm.injective (h1.trans (map_zero _).symm))
        · exact Or.inr (φ.symm.injective (h2.trans (map_zero _).symm))
      have haug : MonoidAlgebra.augmentation ZStarResidue H
          (φ (MonoidAlgebra.principalBlockIdempotent ZStarResidue _)) = 1 := by
        have haug_dom : ∀ u : MonoidAlgebra ZStarResidue (Subgroup.centralizer (Q : Set G)),
            MonoidAlgebra.augmentation ZStarResidue H (φ u) =
              MonoidAlgebra.augmentation ZStarResidue _ u := fun u ↦ by
          induction u using MonoidAlgebra.induction_linear with
          | zero => simp
          | add a b ha hb => simp [map_add, ha, hb]
          | single g r => simp [φ, MonoidAlgebra.augmentation_single]
        rw [haug_dom, MonoidAlgebra.augmentation_principalBlockIdempotent]
      exact MonoidAlgebra.eq_principalBlockIdempotent_iff.mpr ⟨hblock, haug⟩
    intro h
    have hcoeff := congrArg (fun z : MonoidAlgebra ZStarResidue H ↦ z.coeff h) hdom
    rw [MonoidAlgebra.coeff_domCongr] at hcoeff
    rw [← hcoeff, ← hthird, brauerRestrict_coeff]
    rfl
  have hdiff_H : ∀ h ∈ H, (bG - bH).coeff h = 0 := fun h hh ↦ by
    rw [MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply]
    have hbH_coeff : bH.coeff h = bH₀.coeff ⟨h, hh⟩ := by
      have h1 : ∀ u : MonoidAlgebra ZStarResidue H,
          (MonoidAlgebra.mapDomainRingHom ZStarResidue H.subtype u).coeff h =
            u.coeff ⟨h, hh⟩ := fun u ↦ by
        induction u using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb =>
          simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, ha, hb]
        | single k r =>
          simp only [MonoidAlgebra.mapDomainRingHom, RingHom.coe_mk, MonoidHom.coe_mk,
            OneHom.coe_mk, MonoidAlgebra.mapDomain_single, MonoidAlgebra.coeff_single,
            Finsupp.single_apply, Subgroup.coe_subtype]
          congr 1
          exact propext ⟨fun heq ↦ Subtype.ext heq, fun heq ↦ congrArg Subtype.val heq⟩
      exact h1 bH₀
    rw [hbH_coeff, hbG_on_H ⟨h, hh⟩, sub_self]
  have hmul_zero_on_H : ∀ (u v : MonoidAlgebra ZStarResidue G),
      (∀ h ∈ H, u.coeff h = 0) → (∀ g ∉ H, v.coeff g = 0) →
      ∀ h ∈ H, (u * v).coeff h = 0 := fun u v hu hv h hh ↦ by
    rw [MonoidAlgebra.coeff_mul, Finsupp.sum]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    split_ifs with hab
    · by_cases hbH : b ∈ H
      · have haH : a ∈ H := by
          have : a = h * b⁻¹ := by rw [← hab]; group
          rw [this]; exact H.mul_mem hh (H.inv_mem hbH)
        rw [hu a haH, zero_mul]
      · rw [hv b hbH, mul_zero]
    · rfl
  have hbH_supp : ∀ g ∉ H, bH.coeff g = 0 := fun g hg ↦ by
    have h1 : ∀ u : MonoidAlgebra ZStarResidue H,
        (MonoidAlgebra.mapDomainRingHom ZStarResidue H.subtype u).coeff g = 0 := fun u ↦ by
      induction u using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb =>
        simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, ha, hb,
          add_zero]
      | single k r =>
        simp only [MonoidAlgebra.mapDomainRingHom, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, MonoidAlgebra.mapDomain_single, MonoidAlgebra.coeff_single,
          Finsupp.single_apply, Subgroup.coe_subtype]
        have hne : (k : G) ≠ g := fun heq ↦ hg (heq ▸ k.2)
        simp [hne]
    exact h1 bH₀
  have hone_sub_bH_supp : ∀ g ∉ H, (1 - bH).coeff g = 0 := fun g hg ↦ by
    rw [MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, hbH_supp g hg, sub_zero,
      MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hne : (1 : G) ≠ g := fun heq ↦ hg (heq ▸ H.one_mem)
    simp [hne]
  have hbH_id : bH * bH = bH := by
    rw [← map_mul, (MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent
      ZStarResidue H).isIdempotentElem.eq]
  constructor
  · intro h hh
    have hker : (eG * (1 - eH)).coeff h ∈ RingHom.ker (algebraMap ℤ_[2] ZStarResidue) := by
      rw [RingHom.mem_ker, ← MonoidAlgebra.coeff_mapRingHom, map_mul, map_sub, map_one,
        hred_eG, hred_eH]
      have hrewrite : bG * (1 - bH) = (bG - bH) * (1 - bH) := by
        rw [sub_mul, mul_sub bH, mul_one, hbH_id, sub_self, sub_zero]
      rw [hrewrite]
      exact hmul_zero_on_H (bG - bH) (1 - bH) hdiff_H hone_sub_bH_supp h hh
    rwa [zstarResidue_ker] at hker
  · intro h hh
    have hker : ((1 - eG) * eH).coeff h ∈ RingHom.ker (algebraMap ℤ_[2] ZStarResidue) := by
      rw [RingHom.mem_ker, ← MonoidAlgebra.coeff_mapRingHom, map_mul, map_sub, map_one,
        hred_eG, hred_eH]
      have hrewrite : (1 - bG) * bH = -(bG - bH) * bH := by
        rw [sub_mul, one_mul, neg_mul, sub_mul, hbH_id]; abel
      rw [hrewrite]
      exact hmul_zero_on_H (-(bG - bH)) bH
        (fun k hk ↦ by rw [MonoidAlgebra.coeff_neg, Finsupp.coe_neg, Pi.neg_apply,
          hdiff_H k hk, neg_zero]) hbH_supp h hh
    rwa [zstarResidue_ker] at hker

/-- **Corollary (C1)**: for any `2`-element `x : G`, any `y ∈ O_{2'}(C_G(x))`, and any
`χ ∈ Irr(B₀(G))`, `χ(x * y) = χ(x)`. -/
theorem irreducibleCharacter_mul_of_mem_piCore_centralizer {G : Type} [Group G] [Finite G]
    [Invertible (Nat.card G : ZStarField)] {x : G} (hx2 : IsPGroup 2 (Subgroup.zpowers x))
    {y : Subgroup.centralizer ({x} : Set G)}
    (hy : y ∈ Subgroup.piCore ({2}ᶜ : Set ℕ) (Subgroup.centralizer ({x} : Set G)))
    {i : Fin (Nat.card (ConjClasses G))} (hi : inPrincipalTwoBlock i) :
    TauCeti.irreducibleCharacter ZStarField i (x * y.1) =
      TauCeti.irreducibleCharacter ZStarField i x := by
  have _ : CharP ZStarResidue 2 := charP_zstarResidue
  let _ : Algebra ℤ_[2] ZStarField := zstarAlgebraMap.toAlgebra
  let ρ := TauCeti.irreducibleRepresentation ZStarField i
  let H := Subgroup.centralizer ({x} : Set G)
  have hy_odd : Odd (orderOf y.1) := by
    have hpi := Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) H
    have hndvd : ¬ 2 ∣ orderOf (⟨y, hy⟩ : Subgroup.piCore ({2}ᶜ : Set ℕ) H) := fun hdvd ↦
      hpi.mem_of_prime_dvd_orderOf Nat.prime_two hdvd rfl
    have hord : orderOf (⟨y, hy⟩ : Subgroup.piCore ({2}ᶜ : Set ℕ) H) = orderOf y.1 := by
      calc orderOf (⟨y, hy⟩ : Subgroup.piCore ({2}ᶜ : Set ℕ) H)
          = orderOf y := (Subgroup.orderOf_coe (⟨y, hy⟩ : Subgroup.piCore ({2}ᶜ : Set ℕ) H)).symm
        _ = orderOf y.1 := (Subgroup.orderOf_coe y).symm
    rw [hord] at hndvd
    exact Nat.not_even_iff_odd.mp fun hev ↦ hndvd (even_iff_two_dvd.mp hev)
  have heG_act : ρ.asAlgebraHom (principalBlockLiftK G) = 1 :=
    (MonoidAlgebra.belongsToBlock_asModule_iff ρ _).mp hi
  let eH₀ := MonoidAlgebra.centralLift zstarResidue_surj zstarResidue_ker
    (MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent
      ZStarResidue H).mem_centralIdempotents
  let eH : MonoidAlgebra ℤ_[2] G := MonoidAlgebra.mapDomainRingHom ℤ_[2] H.subtype eH₀
  have hy_ker : MonoidAlgebra.single y (1 : ℤ_[2]) * eH₀ = eH₀ := by
    have hker : y ∈ MonoidAlgebra.ordinaryBlockKernel zstarResidue_surj zstarResidue_ker
        (MonoidAlgebra.principalBlockIdempotent ZStarResidue H) := by
      rw [MonoidAlgebra.ordinaryBlockKernel_principalBlockIdempotent (p := 2)]
      exact hy
    exact (MonoidAlgebra.mem_ordinaryBlockKernel_iff _ _ _).mp hker
  have hy_eH : MonoidAlgebra.single y.1 (1 : ℤ_[2]) * eH = eH := by
    have h := congrArg (MonoidAlgebra.mapDomainRingHom ℤ_[2] H.subtype) hy_ker
    rw [map_mul] at h
    simpa [eH, MonoidAlgebra.mapDomainRingHom] using h
  by_cases hx1 : x = 1
  · subst hx1
    have hHtop : H = ⊤ := eq_top_iff.mpr fun g _ ↦ by
      rw [Subgroup.mem_centralizer_iff]; intro z hz; rw [Set.mem_singleton_iff.mp hz]; simp
    have hyG : y.1 ∈ Subgroup.piCore ({2}ᶜ : Set ℕ) G := by
      let eTop : H ≃* G := (MulEquiv.subgroupCongr hHtop).trans Subgroup.topEquiv
      have hmap := MulEquiv.map_piCore eTop ({2}ᶜ : Set ℕ)
      have hmem : eTop y ∈ (Subgroup.piCore ({2}ᶜ : Set ℕ) H).map eTop.toMonoidHom := ⟨y, hy, rfl⟩
      rw [hmap] at hmem
      exact hmem
    have hy_eG : MonoidAlgebra.single y.1 (1 : ℤ_[2]) *
        MonoidAlgebra.centralLift zstarResidue_surj zstarResidue_ker
          (MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent
            ZStarResidue G).mem_centralIdempotents =
        MonoidAlgebra.centralLift zstarResidue_surj zstarResidue_ker
          (MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent
            ZStarResidue G).mem_centralIdempotents := by
      have hker : y.1 ∈ MonoidAlgebra.ordinaryBlockKernel zstarResidue_surj zstarResidue_ker
          (MonoidAlgebra.principalBlockIdempotent ZStarResidue G) := by
        rw [MonoidAlgebra.ordinaryBlockKernel_principalBlockIdempotent (p := 2)]
        exact hyG
      exact (MonoidAlgebra.mem_ordinaryBlockKernel_iff _ _ _).mp hker
    have hact_y : ρ y.1 = 1 := by
      have h := congrArg (fun z ↦ ρ.asAlgebraHom (MonoidAlgebra.mapRingHom G zstarAlgebraMap z))
        hy_eG
      simp only [map_mul, MonoidAlgebra.mapRingHom_single, map_one,
        Representation.asAlgebraHom_single_one] at h
      change ρ y.1 * ρ.asAlgebraHom (principalBlockLiftK G) =
        ρ.asAlgebraHom (principalBlockLiftK G) at h
      rwa [heG_act, mul_one] at h
    rw [one_mul, ← TauCeti.character_irreducibleRepresentation, Representation.character,
      Representation.character, hact_y, map_one ρ]
  · let eG := MonoidAlgebra.centralLift zstarResidue_surj zstarResidue_ker
      (MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent
        ZStarResidue G).mem_centralIdempotents
    let f : MonoidAlgebra ℤ_[2] G := eG * (1 - eH)
    have heG_cent := MonoidAlgebra.centralLift_mem_centralIdempotents
      zstarResidue_surj zstarResidue_ker
      (MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent
        ZStarResidue G).mem_centralIdempotents
    have heH₀_cent := MonoidAlgebra.centralLift_mem_centralIdempotents
      zstarResidue_surj zstarResidue_ker
      (MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent
        ZStarResidue H).mem_centralIdempotents
    have heG_id : eG * eG = eG := (TauCeti.isIdempotentElem_of_mem_centralIdempotents heG_cent).eq
    have heH_id : eH * eH = eH := by
      rw [← map_mul, (TauCeti.isIdempotentElem_of_mem_centralIdempotents heH₀_cent).eq]
    have heG_comm : ∀ z : MonoidAlgebra ℤ_[2] G, z * eG = eG * z := fun z ↦
      (TauCeti.mul_comm_of_mem_centralIdempotents heG_cent z).symm
    have heH_comm : ∀ h ∈ H,
        MonoidAlgebra.single h (1 : ℤ_[2]) * eH = eH * MonoidAlgebra.single h (1 : ℤ_[2]) := by
      intro h hh
      have hc := TauCeti.mul_comm_of_mem_centralIdempotents heH₀_cent
        (MonoidAlgebra.single (⟨h, hh⟩ : H) (1 : ℤ_[2]))
      have hm := congrArg (MonoidAlgebra.mapDomainRingHom ℤ_[2] H.subtype) hc
      rw [map_mul, map_mul] at hm
      simpa [eH, MonoidAlgebra.mapDomainRingHom] using hm.symm
    have hf_id : f * f = f := by
      calc (eG * (1 - eH)) * (eG * (1 - eH))
          = (eG * eG) * ((1 - eH) * (1 - eH)) := by
            rw [mul_assoc, ← mul_assoc (1 - eH), heG_comm (1 - eH), mul_assoc, ← mul_assoc eG eG]
        _ = eG * (1 - eH) := by
            rw [heG_id]
            have h1 : (1 - eH) * (1 - eH) = 1 - eH := by
              rw [mul_sub, sub_mul, sub_mul, mul_one, mul_one, one_mul, heH_id]; abel
            rw [h1]
    have hf_comm : ∀ h ∈ H,
        MonoidAlgebra.single h (1 : ℤ_[2]) * f = f * MonoidAlgebra.single h (1 : ℤ_[2]) := by
      intro h hh
      calc MonoidAlgebra.single h 1 * (eG * (1 - eH))
          = (MonoidAlgebra.single h 1 * eG) * (1 - eH) := by rw [mul_assoc]
        _ = eG * (MonoidAlgebra.single h 1 * (1 - eH)) := by rw [heG_comm, mul_assoc]
        _ = eG * ((1 - eH) * MonoidAlgebra.single h 1) := by
            rw [mul_sub, sub_mul, mul_one, one_mul, heH_comm h hh]
        _ = eG * (1 - eH) * MonoidAlgebra.single h 1 := by rw [← mul_assoc]
    have hf_mod := (mul_centralLift_coeff_mem_maximalIdeal_on_centralizer hx2).1
    have htr_y := trace_mul_asAlgebraHom_eq_zero_of_nagao zstarAlgebraMap ρ hx1 hx2 y.2 hy_odd
      hf_id hf_comm hf_mod
    have htr_1 := trace_mul_asAlgebraHom_eq_zero_of_nagao zstarAlgebraMap ρ hx1 hx2 H.one_mem
      (by simp) hf_id hf_comm hf_mod
    have hΦf : ρ.asAlgebraHom (MonoidAlgebra.mapRingHom G zstarAlgebraMap f) =
        1 - ρ.asAlgebraHom (MonoidAlgebra.mapRingHom G zstarAlgebraMap eH) := by
      dsimp only [f]
      rw [map_mul, map_mul, map_sub, map_one, map_sub, map_one]
      change ρ.asAlgebraHom (principalBlockLiftK G) * _ = _
      rw [heG_act, one_mul]
    rw [hΦf, LinearMap.comp_sub, Module.End.one_eq_id, LinearMap.comp_id, map_sub,
      sub_eq_zero] at htr_y htr_1
    rw [mul_one] at htr_1
    have hρy_eH : ρ y.1 ∘ₗ ρ.asAlgebraHom (MonoidAlgebra.mapRingHom G zstarAlgebraMap eH) =
        ρ.asAlgebraHom (MonoidAlgebra.mapRingHom G zstarAlgebraMap eH) := by
      have h := congrArg (fun z ↦ ρ.asAlgebraHom (MonoidAlgebra.mapRingHom G zstarAlgebraMap z))
        hy_eH
      simp only [map_mul, MonoidAlgebra.mapRingHom_single, map_one,
        Representation.asAlgebraHom_single_one] at h
      exact h
    rw [← TauCeti.character_irreducibleRepresentation, Representation.character,
      Representation.character, htr_y, htr_1, map_mul]
    change LinearMap.trace ZStarField _
        ((ρ x ∘ₗ ρ y.1) ∘ₗ ρ.asAlgebraHom (MonoidAlgebra.mapRingHom G zstarAlgebraMap eH)) = _
    rw [LinearMap.comp_assoc, hρy_eH]

/-- **Corollary (C2)**: for any nontrivial `2`-element `x : G` whose centralizer `C_G(x)` is
`2`-nilpotent, and any irreducible character `χ ∉ Irr(B₀(G))`,
`∑ y ∈ O_{2'}(C_G(x)), χ(x * y) = 0`. -/
theorem sum_irreducibleCharacter_mul_of_not_inPrincipalTwoBlock {G : Type} [Group G] [Finite G]
    [Invertible (Nat.card G : ZStarField)] {x : G} (hx1 : x ≠ 1)
    (hx2 : IsPGroup 2 (Subgroup.zpowers x))
    (hC_nilp : Group.IsPNilpotent 2 (Subgroup.centralizer ({x} : Set G)))
    {i : Fin (Nat.card (ConjClasses G))} (hi : ¬ inPrincipalTwoBlock i) :
    let _ : Fintype (Subgroup.piCore ({2}ᶜ : Set ℕ) (Subgroup.centralizer ({x} : Set G))) :=
      Fintype.ofFinite _
    ∑ y : Subgroup.piCore ({2}ᶜ : Set ℕ) (Subgroup.centralizer ({x} : Set G)),
      TauCeti.irreducibleCharacter ZStarField i (x * y.1.1) = 0 := by
  have _ : CharP ZStarResidue 2 := charP_zstarResidue
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Algebra ℤ_[2] ZStarField := zstarAlgebraMap.toAlgebra
  classical
  let H := Subgroup.centralizer ({x} : Set G)
  let K₀ := Subgroup.piCore ({2}ᶜ : Set ℕ) H
  let _ : Fintype K₀ := Fintype.ofFinite K₀
  let ρ := TauCeti.irreducibleRepresentation ZStarField i
  let eG := MonoidAlgebra.centralLift zstarResidue_surj zstarResidue_ker
    (MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent
      ZStarResidue G).mem_centralIdempotents
  let eH₀ := MonoidAlgebra.centralLift zstarResidue_surj zstarResidue_ker
    (MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent
      ZStarResidue H).mem_centralIdempotents
  let eH : MonoidAlgebra ℤ_[2] G := MonoidAlgebra.mapDomainRingHom ℤ_[2] H.subtype eH₀
  have heG_cent := MonoidAlgebra.centralLift_mem_centralIdempotents
    zstarResidue_surj zstarResidue_ker
    (MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent
      ZStarResidue G).mem_centralIdempotents
  have heH₀_cent := MonoidAlgebra.centralLift_mem_centralIdempotents
    zstarResidue_surj zstarResidue_ker
    (MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent
      ZStarResidue H).mem_centralIdempotents
  have heG_zero : ρ.asAlgebraHom (principalBlockLiftK G) = 0 := by
    have hsimp : IsSimpleModule (MonoidAlgebra ZStarField G) ρ.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp inferInstance
    have hcent :
        principalBlockLiftK G ∈ TauCeti.centralIdempotents (MonoidAlgebra ZStarField G) := by
      refine TauCeti.mem_centralIdempotents.mpr
        ⟨(TauCeti.isIdempotentElem_of_mem_centralIdempotents heG_cent).map _,
          Subring.mem_center_iff.mpr fun y ↦ ?_⟩
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add u v hu hv => rw [add_mul, mul_add, hu, hv]
      | single g c =>
        have hcomm : MonoidAlgebra.single g (1 : ZStarField) * principalBlockLiftK G =
            principalBlockLiftK G * MonoidAlgebra.single g (1 : ZStarField) := by
          dsimp only [principalBlockLiftK]
          rw [← map_one zstarAlgebraMap, ← MonoidAlgebra.mapRingHom_single, ← map_mul, ← map_mul,
            TauCeti.mul_comm_of_mem_centralIdempotents heG_cent]
        have hs : MonoidAlgebra.single g c =
            MonoidAlgebra.single g (1 : ZStarField) *
              algebraMap ZStarField (MonoidAlgebra ZStarField G) c := by simp
        rw [hs, mul_assoc, Algebra.commute_algebraMap_left, ← mul_assoc, hcomm, mul_assoc]
    rcases MonoidAlgebra.belongsToBlock_or_smul_eq_zero_of_isSimpleModule (S := ρ.asModule)
        hcent with hbel | h0
    · exact absurd hbel hi
    · refine LinearMap.ext fun v ↦ ?_
      have hv := congrArg ρ.asModuleEquiv (h0 (ρ.asModuleEquiv.symm v))
      simpa only [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply,
        map_zero, LinearMap.zero_apply] using hv
  let f : MonoidAlgebra ℤ_[2] G := (1 - eG) * eH
  have heG_id : eG * eG = eG := (TauCeti.isIdempotentElem_of_mem_centralIdempotents heG_cent).eq
  have heH_id : eH * eH = eH := by
    rw [← map_mul, (TauCeti.isIdempotentElem_of_mem_centralIdempotents heH₀_cent).eq]
  have heG_comm : ∀ z : MonoidAlgebra ℤ_[2] G, z * eG = eG * z := fun z ↦
    (TauCeti.mul_comm_of_mem_centralIdempotents heG_cent z).symm
  have heH_comm : ∀ h ∈ H,
      MonoidAlgebra.single h (1 : ℤ_[2]) * eH = eH * MonoidAlgebra.single h (1 : ℤ_[2]) := by
    intro h hh
    have hc := TauCeti.mul_comm_of_mem_centralIdempotents heH₀_cent
      (MonoidAlgebra.single (⟨h, hh⟩ : H) (1 : ℤ_[2]))
    have hm := congrArg (MonoidAlgebra.mapDomainRingHom ℤ_[2] H.subtype) hc
    rw [map_mul, map_mul] at hm
    simpa [eH, MonoidAlgebra.mapDomainRingHom] using hm.symm
  have hf_id : f * f = f := by
    have h1g_comm : ∀ z : MonoidAlgebra ℤ_[2] G, z * (1 - eG) = (1 - eG) * z := fun z ↦ by
      rw [mul_sub, sub_mul, mul_one, one_mul, heG_comm]
    have h1g_id : (1 - eG) * (1 - eG) = 1 - eG := by
      rw [mul_sub, sub_mul, sub_mul, mul_one, mul_one, one_mul, heG_id]; abel
    calc ((1 - eG) * eH) * ((1 - eG) * eH)
        = ((1 - eG) * (1 - eG)) * (eH * eH) := by
          rw [mul_assoc, ← mul_assoc eH, h1g_comm eH, mul_assoc, ← mul_assoc (1 - eG)]
      _ = (1 - eG) * eH := by rw [h1g_id, heH_id]
  have hf_comm : ∀ h ∈ H,
      MonoidAlgebra.single h (1 : ℤ_[2]) * f = f * MonoidAlgebra.single h (1 : ℤ_[2]) := by
    intro h hh
    calc MonoidAlgebra.single h 1 * ((1 - eG) * eH)
        = (MonoidAlgebra.single h 1 * (1 - eG)) * eH := by rw [mul_assoc]
      _ = (1 - eG) * (MonoidAlgebra.single h 1 * eH) := by
          have h1g : MonoidAlgebra.single h (1 : ℤ_[2]) * (1 - eG) =
              (1 - eG) * MonoidAlgebra.single h (1 : ℤ_[2]) := by
            rw [mul_sub, sub_mul, mul_one, one_mul, heG_comm]
          rw [h1g, mul_assoc]
      _ = (1 - eG) * (eH * MonoidAlgebra.single h 1) := by rw [heH_comm h hh]
      _ = (1 - eG) * eH * MonoidAlgebra.single h 1 := by rw [← mul_assoc]
  have hf_mod := (mul_centralLift_coeff_mem_maximalIdeal_on_centralizer hx2).2
  have htr := trace_mul_asAlgebraHom_eq_zero_of_nagao zstarAlgebraMap ρ hx1 hx2 H.one_mem
    (by simp) hf_id hf_comm hf_mod
  rw [mul_one] at htr
  have hΦf : ρ.asAlgebraHom (MonoidAlgebra.mapRingHom G zstarAlgebraMap f) =
      ρ.asAlgebraHom (MonoidAlgebra.mapRingHom G zstarAlgebraMap eH) := by
    dsimp only [f]
    rw [map_mul, map_mul, map_sub, map_one, map_sub, map_one]
    change (1 - ρ.asAlgebraHom (principalBlockLiftK G)) * _ = _
    rw [heG_zero, sub_zero, one_mul]
  rw [hΦf] at htr
  have hbH_norm : MonoidAlgebra.principalBlockIdempotent ZStarResidue H =
      MonoidAlgebra.normCentralIdempotent (F := ZStarResidue) K₀ :=
    MonoidAlgebra.principalBlockIdempotent_eq_normCentralIdempotent_of_isPNilpotent hC_nilp
  have hK₀_odd : ¬ 2 ∣ Nat.card K₀ := fun hdvd ↦
    (isPiGroup_iff_prime_dvd_card.mp (Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) H)) 2
      Nat.prime_two hdvd rfl
  have hK₀_unit : IsUnit (Nat.card K₀ : ℤ_[2]) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← zstarResidue_ker, RingHom.mem_ker, map_natCast]
    exact (CharP.cast_eq_zero_iff ZStarResidue 2 (Nat.card K₀)).not.mpr hK₀_odd
  obtain ⟨uK, huK⟩ := hK₀_unit
  let eK_R : MonoidAlgebra ℤ_[2] H :=
    (uK⁻¹ : Units ℤ_[2]).val • ∑ y : K₀, MonoidAlgebra.single y.1 (1 : ℤ_[2])
  have heK_R_cent : eK_R ∈ TauCeti.centralIdempotents (MonoidAlgebra ℤ_[2] H) := by
    refine TauCeti.mem_centralIdempotents.mpr ⟨?_, Subring.mem_center_iff.mpr fun z ↦ ?_⟩
    · change eK_R * eK_R = eK_R
      dsimp only [eK_R]
      rw [smul_mul_smul_comm, Finset.sum_mul]
      have hterm : ∀ y : K₀,
          MonoidAlgebra.single y.1 (1 : ℤ_[2]) * ∑ z : K₀, MonoidAlgebra.single z.1 (1 : ℤ_[2]) =
            ∑ z : K₀, MonoidAlgebra.single z.1 (1 : ℤ_[2]) := fun y ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_equiv (Equiv.mulLeft y) (fun _ ↦ by simp) fun z _ ↦ ?_
        simp [MonoidAlgebra.single_mul_single]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℤ_[2], smul_smul,
        Fintype.card_eq_nat_card, ← huK, mul_assoc, Units.inv_mul, mul_one]
    · induction z using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => rw [add_mul, mul_add, ha, hb]
      | single h r =>
        have hsum_comm : MonoidAlgebra.single h (1 : ℤ_[2]) *
            (∑ y : K₀, MonoidAlgebra.single y.1 (1 : ℤ_[2])) =
            (∑ y : K₀, MonoidAlgebra.single y.1 (1 : ℤ_[2])) *
              MonoidAlgebra.single h (1 : ℤ_[2]) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          have hK₀_norm : K₀.Normal :=
            Subgroup.instNormalPiCore (G := H) (π := ({2}ᶜ : Set ℕ))
          let conjK : K₀ ≃ K₀ :=
            { toFun := fun y ↦ ⟨h * y.1 * h⁻¹, hK₀_norm.conj_mem y.1 y.2 h⟩
              invFun := fun y ↦ ⟨h⁻¹ * y.1 * h, by
                have hmem := hK₀_norm.conj_mem y.1 y.2 h⁻¹
                simpa using hmem⟩
              left_inv := fun y ↦ Subtype.ext (by group)
              right_inv := fun y ↦ Subtype.ext (by group) }
          refine Finset.sum_equiv conjK (fun _ ↦ by simp) fun y _ ↦ ?_
          simp only [conjK, Equiv.coe_fn_mk, MonoidAlgebra.single_mul_single, mul_one]
          congr 1; group
        have hs : MonoidAlgebra.single h r =
            r • MonoidAlgebra.single h (1 : ℤ_[2]) := by simp [MonoidAlgebra.smul_single]
        rw [hs, smul_mul_assoc, mul_smul_comm]
        dsimp only [eK_R]
        rw [mul_smul_comm, smul_mul_assoc, hsum_comm]
  have heK_R_red : MonoidAlgebra.mapRingHom H (algebraMap ℤ_[2] ZStarResidue) eK_R =
      MonoidAlgebra.principalBlockIdempotent ZStarResidue H := by
    rw [hbH_norm]
    have hinv_map : algebraMap ℤ_[2] ZStarResidue uK⁻¹.val = (Nat.card K₀ : ZStarResidue)⁻¹ := by
      have h1 : algebraMap ℤ_[2] ZStarResidue uK⁻¹.val * (Nat.card K₀ : ZStarResidue) = 1 := by
        rw [← map_natCast (algebraMap ℤ_[2] ZStarResidue), ← huK, ← map_mul, Units.inv_mul,
          map_one]
      exact eq_inv_of_mul_eq_one_left h1
    ext h
    rw [MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.normCentralIdempotent_def K₀]
    dsimp only [eK_R]
    rw [MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul, hinv_map,
      MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      coeff_finset_sum_apply, coeff_finset_sum_apply, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> simp
  have heH₀_eq : eH₀ = eK_R :=
    (MonoidAlgebra.centralLift_eq_iff zstarResidue_surj zstarResidue_ker
      (MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent
        ZStarResidue H).mem_centralIdempotents heK_R_cent).mpr heK_R_red
  have hΦeH : ρ.asAlgebraHom (MonoidAlgebra.mapRingHom G zstarAlgebraMap eH) =
      zstarAlgebraMap uK⁻¹.val • ∑ y : K₀, ρ y.1.1 := by
    have heH_eq : eH = uK⁻¹.val • ∑ y : K₀, MonoidAlgebra.single y.1.1 (1 : ℤ_[2]) := by
      dsimp only [eH]
      rw [heH₀_eq]
      dsimp only [eK_R]
      have hsmul : ∀ (r : ℤ_[2]) (z : MonoidAlgebra ℤ_[2] H),
          MonoidAlgebra.mapDomainRingHom ℤ_[2] H.subtype (r • z) =
            r • MonoidAlgebra.mapDomainRingHom ℤ_[2] H.subtype z := fun r z ↦ by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
        simp [MonoidAlgebra.coe_algebraMap, MonoidAlgebra.mapDomainRingHom]
      rw [hsmul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp [MonoidAlgebra.mapDomainRingHom]
    rw [heH_eq]
    have hmap_smul : ∀ (r : ℤ_[2]) (z : MonoidAlgebra ℤ_[2] G),
        MonoidAlgebra.mapRingHom G zstarAlgebraMap (r • z) =
          zstarAlgebraMap r • MonoidAlgebra.mapRingHom G zstarAlgebraMap z := fun r z ↦ by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      congr 1
      simp [MonoidAlgebra.coe_algebraMap]
    rw [hmap_smul, map_smul, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [MonoidAlgebra.mapRingHom_single, map_one, Representation.asAlgebraHom_single_one]
  rw [hΦeH, LinearMap.comp_smul, map_smul, smul_eq_mul] at htr
  have hcomp_sum : ρ x ∘ₗ ∑ y : K₀, ρ y.1.1 = ∑ y : K₀, ρ x ∘ₗ ρ y.1.1 := by
    change ρ x * ∑ y : K₀, ρ y.1.1 = ∑ y : K₀, ρ x * ρ y.1.1
    exact Finset.mul_sum _ _ _
  rw [hcomp_sum, map_sum] at htr
  have huK_ne : zstarAlgebraMap uK⁻¹.val ≠ 0 := fun h0 ↦ by
    have h1 : zstarAlgebraMap uK⁻¹.val * zstarAlgebraMap uK.val = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hsum0 := (mul_eq_zero.mp htr).resolve_left huK_ne
  rw [← hsum0]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← TauCeti.character_irreducibleRepresentation, Representation.character, map_mul]
  rfl

/-! ### 2. Corollary (C3): 2-Singular Vanishing on `B₀(G)` -/

/-- Auxiliary direct-summand trace: for a central idempotent `e` in `K[G]`, the trace of left
multiplication by `g` on the left ideal `K[G] * e` equals `(Nat.card G : K) * e.coeff g⁻¹`. -/
private lemma trace_leftMul_ideal_eq_card_mul_coeff {K G : Type*} [Field K] [Group G] [Finite G]
    {e : MonoidAlgebra K G} (he : e ∈ TauCeti.centralIdempotents (MonoidAlgebra K G)) (g : G) :
    let P : Submodule (MonoidAlgebra K G) (MonoidAlgebra K G) :=
      LinearMap.range (LinearMap.mulRight (MonoidAlgebra K G) e)
    LinearMap.trace K P ((Representation.ofModule' (k := K) (G := G) P) g) =
      (Nat.card G : K) * e.coeff g⁻¹ := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have he_id : e * e = e := (TauCeti.isIdempotentElem_of_mem_centralIdempotents he).eq
  have he_comm : ∀ x : MonoidAlgebra K G, e * x = x * e := fun x ↦
    TauCeti.mul_comm_of_mem_centralIdempotents he x
  let P : Submodule (MonoidAlgebra K G) (MonoidAlgebra K G) :=
    LinearMap.range (LinearMap.mulRight (MonoidAlgebra K G) e)
  let Q : Submodule (MonoidAlgebra K G) (MonoidAlgebra K G) :=
    LinearMap.range (LinearMap.mulRight (MonoidAlgebra K G) (1 - e))
  have h1e_id : (1 - e) * (1 - e) = 1 - e := by
    rw [mul_sub, sub_mul, sub_mul, mul_one, mul_one, one_mul, he_id]; abel
  have he_1e : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he_id, sub_self]
  have h1e_e : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he_id, sub_self]
  have hmemP : ∀ x : MonoidAlgebra K G, x ∈ P ↔ x * e = x := fun x ↦
    ⟨fun ⟨y, hy⟩ ↦ by rw [← hy, LinearMap.mulRight_apply, mul_assoc, he_id],
      fun hx ↦ ⟨x, hx⟩⟩
  have hmemQ : ∀ x : MonoidAlgebra K G, x ∈ Q ↔ x * (1 - e) = x := fun x ↦
    ⟨fun ⟨y, hy⟩ ↦ by rw [← hy, LinearMap.mulRight_apply, mul_assoc, h1e_id],
      fun hx ↦ ⟨x, hx⟩⟩
  let eqv : (P × Q) ≃ₗ[K] MonoidAlgebra K G :=
    { toFun := fun pq ↦ pq.1.1 + pq.2.1
      map_add' := fun a b ↦ by
        change (a.1.1 + b.1.1) + (a.2.1 + b.2.1) = (a.1.1 + a.2.1) + (b.1.1 + b.2.1); abel
      map_smul' := fun _ _ ↦ by simp [smul_add]
      invFun := fun x ↦ (⟨x * e, ⟨x, rfl⟩⟩, ⟨x * (1 - e), ⟨x, rfl⟩⟩)
      left_inv := fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦ by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change (p + q) * e = p
          rw [add_mul, (hmemP p).mp hp, ← (hmemQ q).mp hq, mul_assoc, h1e_e, mul_zero, add_zero]
        · change (p + q) * (1 - e) = q
          rw [add_mul, ← (hmemP p).mp hp, mul_assoc, he_1e, mul_zero, zero_add, (hmemQ q).mp hq]
      right_inv := fun x ↦ by
        change x * e + x * (1 - e) = x
        rw [mul_sub, mul_one]; abel }
  let T : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G :=
    { toFun := fun x ↦ MonoidAlgebra.single g (1 : K) * x * e
      map_add' := fun x y ↦ by rw [mul_add, add_mul]
      map_smul' := fun r x ↦ by
        dsimp only [RingHom.id_apply]
        rw [mul_smul_comm, smul_mul_assoc] }
  let fP : P →ₗ[K] P := (Representation.ofModule' (k := K) (G := G) P) g
  have hconj : eqv.conj (fP.prodMap (0 : Q →ₗ[K] Q)) = T := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.prodMap_apply, LinearMap.zero_apply]
    change (MonoidAlgebra.single g (1 : K) * (x * e) + 0) =
      MonoidAlgebra.single g (1 : K) * x * e
    rw [add_zero, mul_assoc]
  have htr_eq : LinearMap.trace K P fP = LinearMap.trace K (MonoidAlgebra K G) T := by
    rw [← hconj, LinearMap.trace_conj', LinearMap.trace_prodMap', map_zero, add_zero]
  dsimp only
  rw [htr_eq]
  let B := MonoidAlgebra.basis G K
  rw [LinearMap.trace_eq_matrix_trace K B T, Matrix.trace]
  have hdiag : ∀ h : G, LinearMap.toMatrix B B T h h = e.coeff g⁻¹ := fun h ↦ by
    rw [LinearMap.toMatrix_apply]
    change (MonoidAlgebra.single g (1 : K) * MonoidAlgebra.single h (1 : K) * e).coeff h =
      e.coeff g⁻¹
    rw [MonoidAlgebra.single_mul_single, mul_one]
    have hcoeff : ∀ z : MonoidAlgebra K G,
        (MonoidAlgebra.single (g * h) (1 : K) * z).coeff h = z.coeff ((g * h)⁻¹ * h) := fun z ↦ by
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp
      | add u v hu hv =>
        simp only [mul_add, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hu, hv]
      | single k c =>
        rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single,
          MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
        congr 1
        refine propext ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
        · calc k = (g * h)⁻¹ * (g * h * k) := by group
            _ = (g * h)⁻¹ * h := by rw [heq]
        · calc g * h * k = g * h * ((g * h)⁻¹ * h) := by rw [heq]
            _ = h := by group
    rw [hcoeff]
    have hconj_e : (g * h)⁻¹ * h = h⁻¹ * g⁻¹ * h := by group
    rw [hconj_e]
    have hc := (commute_single_iff_coeff_conj h⁻¹ e).mp (he_comm _).symm g⁻¹
    simpa only [inv_inv] using hc
  simp_rw [Matrix.diag_apply, hdiag]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]

/-- **Corollary (C3)**: for every $2$-singular element `g : G` (`2 ∣ orderOf g`),
`∑ χ ∈ Irr(B₀(G)), χ(1) * χ(g) = 0`. -/
theorem sum_irreducibleCharacter_one_mul_eq_zero_of_even_orderOf {G : Type} [Group G] [Finite G]
    [Invertible (Nat.card G : ZStarField)] {g : G} (hg : 2 ∣ orderOf g) :
    let _ : DecidablePred (inPrincipalTwoBlock (G := G)) := Classical.decPred _
    ∑ i ∈ Finset.univ.filter (inPrincipalTwoBlock (G := G)),
      TauCeti.irreducibleCharacter ZStarField i 1 *
        TauCeti.irreducibleCharacter ZStarField i g = 0 := by
  have _ : CharP ZStarResidue 2 := charP_zstarResidue
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Algebra ℤ_[2] ZStarField := zstarAlgebraMap.toAlgebra
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Module.Finite ZStarField (MonoidAlgebra ZStarField G) :=
    .of_basis (MonoidAlgebra.basis G ZStarField)
  -- Step 1: Projective `ℤ_[2][G]`-module `P_R = ℤ_[2][G] * eG`
  let eG := MonoidAlgebra.centralLift zstarResidue_surj zstarResidue_ker
    (MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent
      ZStarResidue G).mem_centralIdempotents
  have heG_cent := MonoidAlgebra.centralLift_mem_centralIdempotents
    zstarResidue_surj zstarResidue_ker
    (MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent
      ZStarResidue G).mem_centralIdempotents
  have heG_id : eG * eG = eG := (TauCeti.isIdempotentElem_of_mem_centralIdempotents heG_cent).eq
  let P_R : Submodule (MonoidAlgebra ℤ_[2] G) (MonoidAlgebra ℤ_[2] G) :=
    LinearMap.range (LinearMap.mulRight (MonoidAlgebra ℤ_[2] G) eG)
  let projR : MonoidAlgebra ℤ_[2] G →ₗ[MonoidAlgebra ℤ_[2] G] P_R :=
    { toFun := fun x ↦ ⟨x * eG, ⟨x, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (add_mul x y eG)
      map_smul' := fun r x ↦ Subtype.ext (mul_assoc r x eG) }
  have hsplitR : projR.comp P_R.subtype = LinearMap.id := by
    refine LinearMap.ext fun ⟨p, ⟨x, hx⟩⟩ ↦ Subtype.ext ?_
    subst hx
    change (x * eG) * eG = x * eG
    rw [mul_assoc, heG_id]
  have hP_fin : Module.Finite (MonoidAlgebra ℤ_[2] G) P_R :=
    Module.Finite.of_surjective projR fun ⟨p, hp⟩ ↦ ⟨p, LinearMap.congr_fun hsplitR ⟨p, hp⟩⟩
  have hP_proj : Module.Projective (MonoidAlgebra ℤ_[2] G) P_R :=
    Module.Projective.of_split P_R.subtype projR hsplitR
  let PL : (CategoryTheory.ObjectProperty.FullSubcategory
      (TauCeti.finiteProjectiveModules (MonoidAlgebra ℤ_[2] G))) :=
    ⟨ModuleCat.of (MonoidAlgebra ℤ_[2] G) P_R,
      TauCeti.finiteProjectiveModules_iff.mpr ⟨hP_fin, hP_proj⟩⟩
  -- Step 2: Identify `BalancedExtension πK P_R ≃ₗ[K[G]] K[G] * eK`
  let πK := MonoidAlgebra.mapRingHom G zstarAlgebraMap
  let eK : MonoidAlgebra ZStarField G := principalBlockLiftK G
  have heK_cent : eK ∈ TauCeti.centralIdempotents (MonoidAlgebra ZStarField G) := by
    refine TauCeti.mem_centralIdempotents.mpr
      ⟨(TauCeti.isIdempotentElem_of_mem_centralIdempotents heG_cent).map πK,
        Subring.mem_center_iff.mpr fun y ↦ ?_⟩
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => rw [add_mul, mul_add, hu, hv]
    | single h c =>
      have hcomm : MonoidAlgebra.single h (1 : ZStarField) * eK =
          eK * MonoidAlgebra.single h (1 : ZStarField) := by
        dsimp only [eK, principalBlockLiftK]
        rw [← map_one zstarAlgebraMap, ← MonoidAlgebra.mapRingHom_single, ← map_mul, ← map_mul,
          TauCeti.mul_comm_of_mem_centralIdempotents heG_cent]
      have hs : MonoidAlgebra.single h c =
          MonoidAlgebra.single h (1 : ZStarField) *
            algebraMap ZStarField (MonoidAlgebra ZStarField G) c := by simp
      rw [hs, mul_assoc, Algebra.commute_algebraMap_left, ← mul_assoc, hcomm, mul_assoc]
  have heK_id : eK * eK = eK := (TauCeti.isIdempotentElem_of_mem_centralIdempotents heK_cent).eq
  let P_K : Submodule (MonoidAlgebra ZStarField G) (MonoidAlgebra ZStarField G) :=
    LinearMap.range (LinearMap.mulRight (MonoidAlgebra ZStarField G) eK)
  have hmemPK : ∀ x : MonoidAlgebra ZStarField G, x ∈ P_K ↔ x * eK = x := fun x ↦
    ⟨fun ⟨y, hy⟩ ↦ by rw [← hy, LinearMap.mulRight_apply, mul_assoc, heK_id],
      fun hx ↦ ⟨x, hx⟩⟩
  let fwd : TauCeti.BalancedExtension πK P_R →ₗ[MonoidAlgebra ZStarField G] P_K :=
    TauCeti.BalancedExtension.lift (Q := P_K)
      { toFun := fun p ↦ ⟨πK p.1, by
          rcases p.2 with ⟨x, hx⟩
          exact ⟨πK x, by rw [LinearMap.mulRight_apply] at hx ⊢; rw [← hx, map_mul]; rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add πK _ _)
        map_smul' := fun r p ↦ Subtype.ext (map_mul πK r p.1) }
  let e_mem_PR : P_R := ⟨eG, ⟨1, one_mul eG⟩⟩
  let bwd : P_K →ₗ[MonoidAlgebra ZStarField G] TauCeti.BalancedExtension πK P_R :=
    { toFun := fun y ↦ TauCeti.BalancedExtension.tmul πK y.1 e_mem_PR
      map_add' := fun _ _ ↦ TauCeti.BalancedExtension.add_tmul _ _ e_mem_PR
      map_smul' := fun r y ↦ (TauCeti.BalancedExtension.smul_tmul r y.1 e_mem_PR).symm }
  let isoExt : TauCeti.BalancedExtension πK P_R ≃ₗ[MonoidAlgebra ZStarField G] P_K :=
    LinearEquiv.ofLinearMap fwd bwd
      (LinearMap.ext fun y ↦ Subtype.ext <| by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd, LinearMap.coe_mk,
          AddHom.coe_mk, TauCeti.BalancedExtension.lift_tmul]
        change y.1 * πK eG = y.1
        exact (hmemPK y.1).mp y.2)
      (TauCeti.BalancedExtension.hom_ext fun ⟨p, ⟨x, hx⟩⟩ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd, LinearMap.coe_mk,
          AddHom.coe_mk, TauCeti.BalancedExtension.lift_tmul, one_smul]
        change TauCeti.BalancedExtension.tmul πK (πK p) e_mem_PR =
          TauCeti.BalancedExtension.tmul πK 1 ⟨p, ⟨x, hx⟩⟩
        rw [← one_mul (πK p), ← TauCeti.BalancedExtension.tmul_smul]
        congr 1
        refine Subtype.ext ?_
        rw [LinearMap.mulRight_apply] at hx
        change p * eG = p
        rw [← hx, mul_assoc, heG_id])
  -- Step 3: Evaluate `projectiveModuleCharacterK0 uF g` = `(Nat.card G : K) * eK.coeff g⁻¹ = 0`
  let uF := TauCeti.projReductionK0Equiv (G := G) zstarResidue_surj zstarResidue_ker
    (TauCeti.ExactK0.of.{0} PL)
  let ρPK := Representation.ofModule' (k := ZStarField) (G := G) P_K
  let _ : Module.Finite (MonoidAlgebra ZStarField G) P_K :=
    Module.Finite.of_surjective
      ({ toFun := fun x ↦ ⟨x * eK, ⟨x, rfl⟩⟩
         map_add' := fun x y ↦ Subtype.ext (add_mul x y eK)
         map_smul' := fun r x ↦ Subtype.ext (mul_assoc r x eK) } :
          MonoidAlgebra ZStarField G →ₗ[MonoidAlgebra ZStarField G] P_K)
      fun ⟨y, hy⟩ ↦ ⟨y, Subtype.ext ((hmemPK y).mp hy)⟩
  let _ : Module.Finite ZStarField P_K := Module.Finite.trans (MonoidAlgebra ZStarField G) P_K
  let VPK : FDRep ZStarField G := FDRep.of ρPK
  let isoAsMod : P_K ≃ₗ[MonoidAlgebra ZStarField G] Representation.asModule VPK.ρ :=
    (TauCeti.Representation.ofModule'AsModuleEquiv (k := ZStarField) (G := G) P_K).symm
  let _ : Module.Finite (MonoidAlgebra ZStarField G) (Representation.asModule VPK.ρ) :=
    Module.Finite.equiv isoAsMod
  have hlift : TauCeti.brauerLiftK0 (K := ZStarField) zstarResidue_surj zstarResidue_ker uF =
      TauCeti.ExactK0.of.{0}
        (FGModuleCat.of (MonoidAlgebra ZStarField G) (Representation.asModule VPK.ρ)) := by
    rw [TauCeti.brauerLiftK0_projReductionK0Equiv_of, TauCeti.cartanMap_of]
    refine TauCeti.ExactK0.of_congr (CategoryTheory.ObjectProperty.isoMk _ ?_)
    exact CategoryTheory.eqToIso
      (RingHom.finiteProjectiveModulesExtendScalars_obj_obj _ PL) ≪≫
      (isoExt.trans isoAsMod).toModuleIso
  have heK_ginv : eK.coeff g⁻¹ = 0 := by
    have hvanish_g : TauCeti.projectiveModuleCharacterK0 (K := ZStarField)
        zstarResidue_surj zstarResidue_ker uF g = 0 :=
      TauCeti.projectiveModuleCharacterK0_apply_of_not_isPRegularElem (p := 2)
        zstarResidue_surj zstarResidue_ker uF (by
          rw [MonoidAlgebra.isPRegularElem_of_prime_iff Nat.prime_two]
          rintro ⟨-, hndvd⟩; exact hndvd hg)
    rw [TauCeti.projectiveModuleCharacterK0_apply, hlift,
      TauCeti.groupAlgebraCharacterK0_of_asModule] at hvanish_g
    have hcg : VPK.character g = (Nat.card G : ZStarField) * eK.coeff g⁻¹ :=
      trace_leftMul_ideal_eq_card_mul_coeff heK_cent g
    rw [hcg] at hvanish_g
    exact (mul_eq_zero.mp hvanish_g).resolve_left (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  -- Step 4: Expand `eK` into split central idempotents of `Irr(B₀(G))`
  have hsplit := MonoidAlgebra.mapRingHom_centralLift_eq_sum_splitCentralIdempotent_of_charZero
    (K := ZStarField) (G := G) zstarResidue_surj zstarResidue_ker
    (fun i : Fin (Nat.card (ConjClasses G)) ↦ TauCeti.irreducibleRepresentation ZStarField i)
    (MonoidAlgebra.isBlockIdempotent_principalBlockIdempotent ZStarResidue G).mem_centralIdempotents
    (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation ZStarField)
    (fun {W} _ _ σ hσ ↦ by
      have _ : σ.IsIrreducible := hσ
      have _ : FiniteDimensional ZStarField W := by
        have _ : IsSimpleModule (MonoidAlgebra ZStarField G) σ.asModule :=
          (Representation.irreducible_iff_isSimpleModule_asModule σ).mp hσ
        have _ := Algebra.IsSchurSplit.finiteDimensional_of_isSimpleModule
          (k := ZStarField) (A := MonoidAlgebra ZStarField G) σ.asModule
        exact Module.Finite.equiv (σ.asModuleEquiv.restrictScalars ZStarField)
      obtain ⟨i, hi⟩ := TauCeti.exists_irreducibleCharacter_eq ZStarField
        (TauCeti.character_mem_irreducibleCharacters σ)
      have hchar_eq : σ.character = (TauCeti.irreducibleRepresentation ZStarField i).character := by
        rw [TauCeti.character_irreducibleRepresentation, hi]
      exact ⟨i, Representation.nonempty_equiv_of_character_eq σ
        (TauCeti.irreducibleRepresentation ZStarField i) hchar_eq⟩)
  have hcoeff_sum := congrArg (fun z : MonoidAlgebra ZStarField G ↦ z.coeff g⁻¹) hsplit
  change eK.coeff g⁻¹ = _ at hcoeff_sum
  rw [heK_ginv, coeff_finset_sum_apply] at hcoeff_sum
  have hterm_eq : ∀ i : Fin (Nat.card (ConjClasses G)),
      (TauCeti.Representation.splitCentralIdempotent
        (TauCeti.irreducibleRepresentation ZStarField i)).coeff g⁻¹ =
      (Nat.card G : ZStarField)⁻¹ *
        (TauCeti.irreducibleCharacter ZStarField i 1 *
          TauCeti.irreducibleCharacter ZStarField i g) := fun i ↦ by
    rw [TauCeti.Representation.splitCentralIdempotent_coeff, inv_inv,
      TauCeti.character_irreducibleRepresentation, mul_assoc]
  have hfilter_eq : Finset.univ.filter (fun r : Fin (Nat.card (ConjClasses G)) ↦
      MonoidAlgebra.BelongsToBlock
        (MonoidAlgebra.mapRingHom G (algebraMap ℤ_[2] ZStarField) eG)
        (TauCeti.irreducibleRepresentation ZStarField r).asModule) =
      Finset.univ.filter (inPrincipalTwoBlock (G := G)) := by
    ext r; rfl
  rw [hfilter_eq] at hcoeff_sum
  simp_rw [hterm_eq, ← Finset.mul_sum] at hcoeff_sum
  exact (mul_eq_zero.mp hcoeff_sum.symm).resolve_left
    (inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))

end PraegerSocle
