/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm.ArchimedeanMackey

import Mathlib.Tactic.Linarith
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Induction
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Universal
import TauCeti.RepresentationTheory.Homological.ContCohomology.ContinuousMulEquiv
import TauCeti.RepresentationTheory.Induction.Artin.Spanning

/-!
# Modular-Artin Induction and Global Euler–Poincaré Formula on `Q₀`

This file combines the prime-to-`p` induced-representation evaluation
(`q0CohomEulerChar_indFDRep_eq`) with modular Artin induction
(`TauCeti.eq_of_comp_indK0_eq_of_cyclic_coprime`) and dévissage along multiplication by `p` to
prove Tate's global Euler–Poincaré characteristic formula for every finite `p`-primary discrete
`U`-module `M` whenever `U ≤ Q₀⁺` or `p ≠ 2`.

## Main results

* `global_euler_quotInflMod_of_le_plus_or_odd`: equality `q0CohomEulerChar = q0ArchEulerFactor` for
  any finite-dimensional `𝔽_p`-representation `A` of `U ⧸ V` inflated to `U` (when `U ≤ Q₀⁺` or
  `p ≠ 2` and `V' ≤ Q₀⁺`).
* `global_euler_natCard_of_le_plus_or_odd`: Tate's global Euler–Poincaré formula for every finite
  `p`-primary discrete `U`-module `M` whenever `U ≤ Q₀⁺` or `p ≠ 2`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  Chapter VIII, §7.
* J.-P. Serre, *Galois Cohomology*, Springer (1997), Chapter II.
* J.-P. Serre, *Linear Representations of Finite Groups*, Springer (1977), Chapter 17.
-/

public section

noncomputable section

open CategoryTheory Function IntermediateField Module NumberField
open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology TauCeti.ContinuousCohomology
open scoped MonoidAlgebra NumberField Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

/-! ### 1. Full Global Euler–Poincaré Formula for `U ≤ Q₀⁺` or `p ≠ 2` -/

section GlobalEulerFormula

/-- **Global Euler–Poincaré formula on `FDRep (ZMod p) (U ⧸ V)`** whenever `U ≤ Q₀⁺` or `p ≠ 2`,
via modular Artin induction (`TauCeti.eq_of_comp_indK0_eq_of_cyclic_coprime`). -/
theorem global_euler_quotInflMod_of_le_plus_or_odd (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (hUp : U ≤ q0PlusOpenSubgroup p N ∨ p ≠ 2)
    (V : OpenNormalSubgroup U.toSubgroup)
    (hVplus : openSubgroupMap U V.toOpenSubgroup ≤ q0PlusOpenSubgroup p N)
    (A : FDRep (ZMod p) (U.toSubgroup ⧸ V.toSubgroup)) :
    q0CohomEulerChar p N hN U (QuotInflMod A) (isAddPGroup_of_module_zmod p) =
      q0ArchEulerFactor p N U (QuotInflMod A) := by
  let Q := U.toSubgroup ⧸ V.toSubgroup
  have _ : CompactSpace U.toSubgroup := compactSpace_openSubgroup U
  have _ : Finite Q := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
  have hshort : ∀ {S : ShortComplex (FDRep (ZMod p) Q)}, S.ShortExact →
      Injective S.f.hom ∧ Exact S.f.hom S.g.hom ∧ Surjective S.g.hom := fun {S} hS ↦ by
    have h := hS.map_of_exact (forget₂ (FDRep (ZMod p) Q) (Rep (ZMod p) Q) ⋙
      forget₂ (Rep (ZMod p) Q) (ModuleCat (ZMod p)))
    exact ⟨h.moduleCat_injective_f,
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h.exact,
      h.moduleCat_surjective_g⟩
  let chiK0 : ExactK0 (finiteModulesExactStructure (ZMod p)[Q]) →+
      Additive (Units.posSubgroup ℚ) :=
    liftFDRepK0 (fun X ↦ .ofMul (q0CohomEulerChar p N hN U (QuotInflMod X)
        (isAddPGroup_of_module_zmod p))) fun S hS ↦ by
      obtain ⟨hf, hfg, hg⟩ := hshort hS
      let D : DiscreteShortExact U.toSubgroup (QuotInflMod S.X₁) (QuotInflMod S.X₂)
          (QuotInflMod S.X₃) :=
        { incl := (ConcreteCategory.hom S.f.hom).toAddMonoidHom
          proj := (ConcreteCategory.hom S.g.hom).toAddMonoidHom
          incl_equivariant := fun u x ↦ congrArg (fun φ ↦ φ x) (S.f.comm (QuotientGroup.mk u))
          proj_equivariant := fun u x ↦ congrArg (fun φ ↦ φ x) (S.g.comm (QuotientGroup.mk u))
          incl_injective := hf
          proj_surjective := hg
          exact := hfg }
      exact congrArg Additive.ofMul (q0CohomEulerChar_mul_of_exact_of_subsingleton_h3 p N hN U
        (isAddPGroup_of_module_zmod p) (isAddPGroup_of_module_zmod p)
        (isAddPGroup_of_module_zmod p) D
        (subsingleton_h3_q0_of_le_plus_or_odd p N hN U hUp _ (isAddPGroup_of_module_zmod p)))
  let archK0 : ExactK0 (finiteModulesExactStructure (ZMod p)[Q]) →+
      Additive (Units.posSubgroup ℚ) :=
    liftFDRepK0 (fun X ↦ .ofMul (q0ArchEulerFactor p N U (QuotInflMod X))) fun S hS ↦ by
      obtain ⟨hf, hfg, hg⟩ := hshort hS
      let fU : QuotInflMod S.X₁ →+[U.toSubgroup] QuotInflMod S.X₂ :=
        { (ConcreteCategory.hom S.f.hom).toAddMonoidHom with
          map_smul' := fun u x ↦ congrArg (fun φ ↦ φ x) (S.f.comm (QuotientGroup.mk u)) }
      let gU : QuotInflMod S.X₂ →+[U.toSubgroup] QuotInflMod S.X₃ :=
        { (ConcreteCategory.hom S.g.hom).toAddMonoidHom with
          map_smul' := fun u x ↦ congrArg (fun φ ↦ φ x) (S.g.comm (QuotientGroup.mk u)) }
      exact congrArg Additive.ofMul (q0ArchEulerFactor_mul_of_exact_of_le_plus_or_odd p N U hUp
        (isAddPGroup_of_module_zmod p) (isAddPGroup_of_module_zmod p)
        (isAddPGroup_of_module_zmod p) fU gU hf hfg hg)
  have heq : chiK0 = archK0 :=
    eq_of_comp_indK0_eq_of_cyclic_coprime p fun C hC ↦ hom_ext_fdRep fun B ↦ by
      simp only [AddMonoidHom.comp_apply, indK0_of_indFDRep, chiK0, archK0, liftFDRepK0_of]
      exact congrArg Additive.ofMul (q0CohomEulerChar_indFDRep_eq p N hN U V hVplus C hC.2 B)
  have _ : Module.Finite (ZMod p)[Q] (Representation.asModule A.ρ) :=
    Module.Finite.of_restrictScalars_finite (ZMod p) (ZMod p)[Q] _
  have hchi : chiK0 (ExactK0.of (FGModuleCat.of (ZMod p)[Q] (Representation.asModule A.ρ))) =
      Additive.ofMul (q0CohomEulerChar p N hN U (QuotInflMod A) (isAddPGroup_of_module_zmod p)) :=
    liftFDRepK0_of _ _ A
  have harch : archK0 (ExactK0.of (FGModuleCat.of (ZMod p)[Q] (Representation.asModule A.ρ))) =
      Additive.ofMul (q0ArchEulerFactor p N U (QuotInflMod A)) :=
    liftFDRepK0_of _ _ A
  exact Additive.ofMul.injective (hchi.symm.trans ((DFunLike.congr_fun heq _).trans harch))

private def quotientRepOfKernel {p : ℕ} {G : Type} [Group G]
    (V : Subgroup G) [V.Normal] (M : Type) [AddCommGroup M] [Module (ZMod p) M]
    [DistribMulAction G M] [SMulCommClass G (ZMod p) M]
    (hV : ∀ v ∈ V, ∀ m : M, v • m = m) :
    Representation (ZMod p) (G ⧸ V) M :=
  QuotientGroup.lift V (Representation.ofDistribMulAction (ZMod p) G M) fun v hv ↦
    LinearMap.ext fun m ↦ hV v hv m

private theorem natCard_cohom_of_intLinearEquiv {G M N : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] (e : M ≃ₗ[ℤ] N) (he : ∀ (g : G) (m : M), e (g • m) = g • e m) (k : ℕ) :
    Nat.card (continuousCohomology k (ofDiscreteModule ℤ G M)) =
      Nat.card (continuousCohomology k (ofDiscreteModule ℤ G N)) :=
  Nat.card_congr (Equiv.ofBijective _
    (ContinuousCohomology.map_ofDiscreteModulePair_bijective_of_continuousMulEquiv
      (ContinuousMulEquiv.refl G) e he k))

private theorem global_euler_natCard_of_module_zmod (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (hUp : U ≤ q0PlusOpenSubgroup p N ∨ p ≠ 2) (M : Type) [AddCommGroup M] [Module (ZMod p) M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction U.toSubgroup M]
    [ContinuousSMul U.toSubgroup M] [Finite M] (hM : IsAddPGroup p M) :
    q0CohomEulerChar p N hN U M hM = q0ArchEulerFactor p N U M := by
  have _ : Module.Finite (ZMod p) M := Module.Finite.of_finite
  obtain ⟨K₀, hK₀⟩ := (Set.finite_univ (α := M)).exists_openNormalSubgroup_smul_eq_self
    (G := U.toSubgroup)
  let Uplus : OpenNormalSubgroup U.toSubgroup :=
    { toSubgroup := (q0PlusOpenSubgroup p N).toSubgroup.comap U.toSubgroup.subtype
      isOpen' := (q0PlusOpenSubgroup p N).isOpen.preimage continuous_subtype_val
      isNormal' := Subgroup.Normal.comap (normal_q0PlusOpenSubgroup p N) U.toSubgroup.subtype }
  let V : OpenNormalSubgroup U.toSubgroup :=
    { toSubgroup := K₀.toSubgroup ⊓ Uplus.toSubgroup
      isOpen' := K₀.isOpen.inter Uplus.isOpen
      isNormal' := inferInstance }
  have hVplus : openSubgroupMap U V.toOpenSubgroup ≤ q0PlusOpenSubgroup p N := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := (mem_openSubgroupMap_iff U V.toOpenSubgroup w).mp hw
    exact hu.2
  have _ : SMulCommClass U.toSubgroup (ZMod p) M := ⟨fun u r m ↦ by
    rw [← ZMod.natCast_zmod_val r, Nat.cast_smul_eq_nsmul,
      Nat.cast_smul_eq_nsmul, smul_comm]⟩
  let ρQ : Representation (ZMod p) (U.toSubgroup ⧸ V.toSubgroup) M :=
    quotientRepOfKernel V.toSubgroup M fun v hv m ↦ hK₀ v hv.1 m trivial
  let A : FDRep (ZMod p) (U.toSubgroup ⧸ V.toSubgroup) := FDRep.of ρQ
  have hA_eq := global_euler_quotInflMod_of_le_plus_or_odd p N hN U hUp V hVplus A
  have hcohom : q0CohomEulerChar p N hN U M hM =
      q0CohomEulerChar p N hN U (QuotInflMod A) (isAddPGroup_of_module_zmod p) := by
    let eMA : M ≃ₗ[ℤ] QuotInflMod A :=
      { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hnat : ∀ k : ℕ,
        Nat.card (continuousCohomology k (ofDiscreteModule ℤ U.toSubgroup M)) =
          Nat.card (continuousCohomology k
            (ofDiscreteModule ℤ U.toSubgroup (QuotInflMod A))) := fun k ↦
      natCard_cohom_of_intLinearEquiv eMA (fun _ _ ↦ rfl) k
    apply Subtype.ext
    apply Units.ext
    rw [q0CohomEulerChar_val, q0CohomEulerChar_val]
    exact congrArg₂ (· / ·) (congrArg Nat.cast (hnat 1))
      (congrArg₂ (· * ·) (congrArg Nat.cast (hnat 0)) (congrArg Nat.cast (hnat 2)))
  have harch : q0ArchEulerFactor p N U M = q0ArchEulerFactor p N U (QuotInflMod A) := by
    classical
    apply Subtype.ext
    apply Units.ext
    rw [q0ArchEulerFactor_val, q0ArchEulerFactor_val]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    split_ifs
    · congr 1
    · rfl
  exact hcohom.trans (hA_eq.trans harch.symm)

/-- **Tate's Global Euler–Poincaré Formula** for every open subgroup `U ≤ Q₀` with
`U ≤ Q₀⁺ ∨ p ≠ 2` and every finite `p`-primary discrete `U`-module `M`. -/
theorem global_euler_natCard_of_le_plus_or_odd (p N : ℕ) [Fact p.Prime] (hN : 0 < N)
    (U : OpenSubgroup (TauCeti.AbsoluteGaloisGroup ℚ ⧸ sepSRamifiedKer p N))
    (hUp : U ≤ q0PlusOpenSubgroup p N ∨ p ≠ 2) :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction U.toSubgroup M] [ContinuousSMul U.toSubgroup M] [Finite M]
      (hM : IsAddPGroup p M), Nat.card M ≤ n →
        q0CohomEulerChar p N hN U M hM = q0ArchEulerFactor p N U M := by
  intro n
  induction n with
  | zero =>
    intro M _ _ _ _ _ _ _ hle
    exact absurd hle (not_le_of_gt Nat.card_pos)
  | succ n ih =>
    intro M _ _ _ _ _ _ hM hle
    by_cases hpM : ∀ m : M, p • m = 0
    · exact @global_euler_natCard_of_module_zmod p N _ hN U hUp M _
        (AddCommGroup.zmodModule hpM) _ _ _ _ _ hM
    · push Not at hpM
      obtain ⟨m₀, hm₀⟩ := hpM
      let φ : M →+ M := nsmulAddMonoidHom p
      let K : Type := φ.ker
      let Im : Type := φ.range
      let _ : TopologicalSpace K := ⊥
      let _ : DiscreteTopology K := ⟨rfl⟩
      let _ : TopologicalSpace Im := ⊥
      let _ : DiscreteTopology Im := ⟨rfl⟩
      let _ : DistribMulAction U.toSubgroup K :=
        φ.ker.restrictDistribMulAction fun u x hx ↦ by
          change p • (u • x) = 0
          rw [smul_comm, show p • x = 0 from hx, smul_zero]
      let _ : DistribMulAction U.toSubgroup Im :=
        φ.range.restrictDistribMulAction fun u y ⟨x, hx⟩ ↦ ⟨u • x, by
          have hx' : p • x = y := hx
          change p • (u • x) = u • y
          rw [smul_comm, hx']⟩
      have _ : ContinuousSMul U.toSubgroup K :=
        continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦
          Subgroup.isOpen_mono (fun u hu ↦ Subtype.ext hu) (stabilizer_isOpen _ x.1)
      have _ : ContinuousSMul U.toSubgroup Im :=
        continuousSMul_iff_stabilizer_isOpen.mpr fun y ↦
          Subgroup.isOpen_mono (fun u hu ↦ Subtype.ext hu) (stabilizer_isOpen _ y.1)
      have hK_p : IsAddPGroup p K := fun x ↦ ⟨1, Subtype.ext (by rw [pow_one]; exact x.2)⟩
      have hIm_p : IsAddPGroup p Im := fun y ↦ by
        obtain ⟨k, hk⟩ := hM y.1
        exact ⟨k, Subtype.ext hk⟩
      have hIm_gt1 : 1 < Nat.card Im := by
        have hne : (⟨p • m₀, ⟨m₀, rfl⟩⟩ : Im) ≠ 0 := fun h ↦ hm₀ (congrArg Subtype.val h)
        have _ : Nontrivial Im := ⟨⟨_, 0, hne⟩⟩
        exact Finite.one_lt_card
      have hK_gt1 : 1 < Nat.card K := by
        classical
        obtain ⟨k, hk⟩ := hM m₀
        have hex : ∃ t : ℕ, p ^ t • m₀ ≠ 0 ∧ p ^ (t + 1) • m₀ = 0 := by
          have hex0 : ∃ j, p ^ j • m₀ = 0 := ⟨k, hk⟩
          let j₀ := Nat.find hex0
          have hj0 : p ^ j₀ • m₀ = 0 := Nat.find_spec hex0
          have hj0_pos : 0 < j₀ := by
            rcases j₀ with _ | j'
            · rw [pow_zero, one_nsmul] at hj0
              exact absurd (by rw [hj0, smul_zero]) hm₀
            · omega
          refine ⟨j₀ - 1, Nat.find_min hex0 (by omega), ?_⟩
          rwa [Nat.sub_add_cancel hj0_pos]
        obtain ⟨t, ht_ne, ht_zero⟩ := hex
        have hmem : p ^ t • m₀ ∈ φ.ker := by
          change p • (p ^ t • m₀) = 0
          rwa [← mul_nsmul', ← pow_succ']
        have hne : (⟨p ^ t • m₀, hmem⟩ : K) ≠ 0 := fun h ↦ ht_ne (congrArg Subtype.val h)
        have _ : Nontrivial K := ⟨⟨_, 0, hne⟩⟩
        exact Finite.one_lt_card
      have hmul_card : Nat.card K * Nat.card Im = Nat.card M :=
        AddSubgroup.card_ker_mul_card_range φ
      have hK_le : Nat.card K ≤ n := by nlinarith
      have hIm_le : Nat.card Im ≤ n := by nlinarith
      let S : DiscreteShortExact U.toSubgroup K M Im :=
        { incl := φ.ker.subtype
          proj := φ.rangeRestrict
          incl_equivariant := fun _ _ ↦ rfl
          proj_equivariant := fun u m ↦ Subtype.ext (smul_comm p u m)
          incl_injective := Subtype.val_injective
          proj_surjective := φ.rangeRestrict_surjective
          exact := fun m ↦ by
            change φ.rangeRestrict m = 0 ↔ m ∈ Set.range φ.ker.subtype
            rw [Subtype.ext_iff, ZeroMemClass.coe_zero]
            exact ⟨fun h ↦ ⟨⟨m, h⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.2⟩ }
      have hcohom := q0CohomEulerChar_mul_of_exact_of_subsingleton_h3 p N hN U hK_p hM hIm_p S
        (subsingleton_h3_q0_of_le_plus_or_odd p N hN U hUp K hK_p)
      have harch := q0ArchEulerFactor_mul_of_exact_of_le_plus_or_odd p N U hUp hK_p hM hIm_p
        { S.incl with map_smul' := S.incl_equivariant }
        { S.proj with map_smul' := S.proj_equivariant }
        S.incl_injective S.exact S.proj_surjective
      rw [hcohom, harch, ih K hK_p hK_le, ih Im hIm_p hIm_le]

end GlobalEulerFormula

end PaperLib.NumberTheory.EulerSystems.Kato.SouleCycleNorm

end
