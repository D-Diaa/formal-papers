/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.RootSystem.TypeBWeyl
public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddBridge
import TauCeti.Algebra.Lie.HighestWeight.Basis
import TauCeti.Algebra.Lie.HighestWeight.Weyl.Character

/-!
# Classical $s = 1$ Type-$B_r$ Spinor Weyl Character Formula

This file bridges the classical $s = 1$ representation theory of `SoOddQMod.spinorPow r ℂ 1 n`
to the split odd orthogonal Lie algebra $\mathfrak{so}_{2r+1}(\mathbb{C})$, identifies the
combinatorial Weyl vector `soOddTwoRho`, dominant weights `IsSoOddDom`, and Weyl numerators
`soOddWeylNum` with their Lie-theoretic counterparts from `PaperLib.RootSystem.TypeB`, and
proves the classical $s = 1$ Weyl character formula (`classical_irred_weyl_char`) for
irreducible submodules of `SoOddQMod.spinorPow r ℂ 1 n`.
-/

public section

open CategoryTheory
open PaperLib.RootSystem.TypeB
open scoped Matrix

namespace PaperLib.CategoryTheory.ModularTensorExtension

section ClassicalWeyl

local instance instIsTriangularizableSoOddTypeB (m : ℕ) :
    LieModule.IsTriangularizable ℂ (SoOddTypeBCartan m) (SoOddTypeBLie m) :=
  (soOddTypeBBasis m).isTriangularizable

/-! ### 1. Combinatorial Weyl Vector and Numerator Bridge -/

private lemma signedPermSign_val {r : ℕ} (a : SignedPerm r) :
    (signedPermSign a : ℤ) = soOddWeylSign a.perm a.sign := by
  rw [signedPermSign, soOddWeylSign_def, Units.val_mul]
  congr 1
  change (Units.coeHom ℤ) (∏ k : Fin r, if a.sign k then (-1 : ℤˣ) else 1) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  cases a.sign k <;> rfl

private lemma typeB_weylVector_eq_soOddTwoRho (m : ℕ) :
    TauCeti.weylVector (LieAlgebra.IsKilling.rootSystem (SoOddTypeBCartan m))
        (soOddTypeBBasis m).base =
      soOddDoubledWeightToDual m (soOddTwoRho (m + 1)) := by
  rw [typeB_weylVector_eq, soOddDoubledWeightToDual_apply]
  simp [soOddTwoRho_def]

private lemma soOddWeylNum_eq_sum_signedPerm (r : ℕ) (μ : Fin r → ℤ) :
    soOddWeylNum r μ =
      ∑ a : SignedPerm r,
        AddMonoidAlgebra.single (soOddWeylAct a.perm a.sign μ) (signedPermSign a : ℤ) := by
  rw [soOddWeylNum_def, ← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv (SignedPerm.equivProd r) _ _ fun a ↦ ?_
  simp [signedPermSign_val]

private lemma abstract_mapDomain_soOddWeylNum
    {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced]
    [Fintype P.weylGroup] {m : ℕ} (e : (Fin (m + 1) → ℂ) ≃ₗ[ℂ] M)
    (b : P.Base) (baseEquiv : Fin (m + 1) ≃ b.support)
    (hsimple : ∀ (i : Fin (m + 1)) (μ : Fin (m + 1) → ℂ),
      RootPairing.weylGroup.ofIdx P (baseEquiv i : ι) • e μ =
        e (Fin.lastCases
          (signedPermLinEquiv ℂ (lastFlipSignedPerm m) μ)
          (fun j ↦ signedPermLinEquiv ℂ (adjSwapSignedPerm j) μ) i))
    (f : (Fin (m + 1) → ℤ) →+ M)
    (hf : ∀ w : Fin (m + 1) → ℤ, f w = e (fun a ↦ (w a : ℂ) / 2))
    (hweylVec : TauCeti.weylVector P b = f (soOddTwoRho (m + 1)))
    (w : Fin (m + 1) → ℤ) :
    AddMonoidAlgebra.mapDomain f (soOddWeylNum (m + 1) (w + soOddTwoRho (m + 1))) =
      TauCeti.weylNumerator P b (f w) * AddMonoidAlgebra.single (TauCeti.weylVector P b) 1 := by
  have hR : TauCeti.weylNumerator P b (f w) *
      AddMonoidAlgebra.single (TauCeti.weylVector P b) 1 =
      ∑ g : P.weylGroup,
        AddMonoidAlgebra.single (g • (f w + TauCeti.weylVector P b))
          (TauCeti.weylSign P b g : ℤ) := by
    rw [TauCeti.weylNumerator_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [AddMonoidAlgebra.single_mul_single, mul_one, TauCeti.dotAction_add_weylVector]
  let eqv := weylGroupMulEquivSignedPerm P e b baseEquiv hsimple
  have hL : AddMonoidAlgebra.mapDomain f (soOddWeylNum (m + 1) (w + soOddTwoRho (m + 1))) =
      ∑ a : SignedPerm (m + 1),
        AddMonoidAlgebra.single
          (f (soOddWeylAct a⁻¹.perm a⁻¹.sign (w + soOddTwoRho (m + 1))))
          (signedPermSign a : ℤ) := by
    rw [soOddWeylNum_eq_sum_signedPerm]
    change AddMonoidAlgebra.mapDomainRingHom ℤ f _ = _
    rw [map_sum]
    simp_rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
    refine Fintype.sum_equiv (Equiv.inv (SignedPerm (m + 1))) _ _ fun a ↦ ?_
    have hsgn : signedPermSign a = signedPermSign a⁻¹ := by
      have hmul : signedPermSign a * signedPermSign a⁻¹ = 1 := by
        rw [← signedPermSign_mul, mul_inv_cancel, signedPermSign_one]
      have hinv : signedPermSign a⁻¹ = (signedPermSign a)⁻¹ :=
        eq_inv_of_mul_eq_one_right hmul
      rw [hinv]
      rcases Int.units_eq_one_or (signedPermSign a) with h | h <;> simp [h]
    simp [hsgn]
  rw [hL, hR]
  symm
  refine Fintype.sum_equiv eqv.toEquiv _ _ fun g ↦ ?_
  change AddMonoidAlgebra.single (g • (f w + TauCeti.weylVector P b))
      (TauCeti.weylSign P b g : ℤ) =
    AddMonoidAlgebra.single
      (f (soOddWeylAct (eqv g)⁻¹.perm (eqv g)⁻¹.sign (w + soOddTwoRho (m + 1))))
      (signedPermSign (eqv g) : ℤ)
  congr 1
  · rw [hweylVec, ← map_add, hf,
      weylGroupMulEquivSignedPerm_smul P e b baseEquiv hsimple, hf]
    change e (signedPermLinEquiv ℂ (eqv g) _) = e _
    congr 1
    funext k
    simp only [signedPermLinEquiv_apply, soOddWeylAct_apply, SignedPerm.inv_perm,
      SignedPerm.inv_sign]
    cases (eqv g).sign ((eqv g).perm⁻¹ k) <;> simp ; ring
  · rw [weylSign_eq_signedPermSign]

private lemma abstract_weyl_char_from_tau
    {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced]
    [Fintype P.weylGroup] {m : ℕ} (e : (Fin (m + 1) → ℂ) ≃ₗ[ℂ] M)
    (b : P.Base) (baseEquiv : Fin (m + 1) ≃ b.support)
    (hsimple : ∀ (i : Fin (m + 1)) (μ : Fin (m + 1) → ℂ),
      RootPairing.weylGroup.ofIdx P (baseEquiv i : ι) • e μ =
        e (Fin.lastCases
          (signedPermLinEquiv ℂ (lastFlipSignedPerm m) μ)
          (fun j ↦ signedPermLinEquiv ℂ (adjSwapSignedPerm j) μ) i))
    (f : (Fin (m + 1) → ℤ) →+ M) (hf_inj : Function.Injective f)
    (hf : ∀ w : Fin (m + 1) → ℤ, f w = e (fun a ↦ (w a : ℂ) / 2))
    (hweylVec : TauCeti.weylVector P b = f (soOddTwoRho (m + 1)))
    (ch : AddMonoidAlgebra ℤ (Fin (m + 1) → ℤ)) (w : Fin (m + 1) → ℤ)
    (hchar_tau : AddMonoidAlgebra.mapDomain f ch * TauCeti.weylNumerator P b 0 =
      TauCeti.weylNumerator P b (f w)) :
    ch * soOddWeylDen (m + 1) = soOddWeylNum (m + 1) (w + soOddTwoRho (m + 1)) := by
  apply AddMonoidAlgebra.mapDomain_injective hf_inj
  rw [AddMonoidAlgebra.mapDomain_mul, soOddWeylDen_def]
  have hden := abstract_mapDomain_soOddWeylNum P e b baseEquiv hsimple f hf hweylVec 0
  simp only [zero_add, map_zero] at hden
  rw [hden, abstract_mapDomain_soOddWeylNum P e b baseEquiv hsimple f hf hweylVec w,
    ← mul_assoc, hchar_tau]

/-! ### 2. Main Classical Weyl Character Theorem -/

private lemma spinPowToCarrier_symm_eq_zero_of_weight {m n : ℕ}
    (u : SoOddSpinPowCarrier m n) (χ : SoOddTypeBCartan m → ℂ)
    (hu : ∀ A : SoOddTypeBCartan m, ⁅(A : SoOddTypeBLie m), u⁆ = χ A • u)
    (x : Fin n → Fin (m + 1) → Bool)
    (hne : (soOddDoubledWeightToDual m ((SoOddQMod.spinorPow (m + 1) ℂ 1 n).wt x) :
      SoOddTypeBCartan m → ℂ) ≠ χ) :
    ((soOddSpinPowToCarrier m n).symm u) x = 0 := by
  let φ := soOddSpinPowToCarrier m n
  let M_mod := SoOddQMod.spinorPow (m + 1) ℂ 1 n
  obtain ⟨A, hA⟩ :
      ∃ A : SoOddTypeBCartan m, soOddDoubledWeightToDual m (M_mod.wt x) A ≠ χ A := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hu_expand : u = ∑ y, (φ.symm u) y • φ (Pi.single y 1) := by
    have hfun : φ.symm u = ∑ y, (φ.symm u) y • Pi.single y (1 : ℂ) := by
      ext y'; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← φ.apply_symm_apply u, hfun, map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ map_smul _ _ _
  have h1 := hu A
  conv_lhs at h1 => rw [hu_expand, lie_sum]
  conv_rhs at h1 => rw [hu_expand, Finset.smul_sum]
  have h2 := congrFun (congrArg φ.symm h1) x
  simp only [map_sum, Finset.sum_apply] at h2
  have hlhs : (∑ y, φ.symm ⁅(A : SoOddTypeBLie m), (φ.symm u) y • φ (Pi.single y 1)⁆ x) =
      (φ.symm u) x * soOddDoubledWeightToDual m (M_mod.wt x) A := by
    rw [Finset.sum_eq_single x]
    · rw [LieModule.lie_smul, soOddSpinPowToCarrier_cartan_single, map_smul, map_smul,
        LinearEquiv.symm_apply_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]; rfl
    · intro y _ hyx
      rw [LieModule.lie_smul, soOddSpinPowToCarrier_cartan_single, map_smul, map_smul,
        LinearEquiv.symm_apply_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (Ne.symm hyx), mul_zero]
    · intro h; exact (h (Finset.mem_univ x)).elim
  have hrhs : (∑ y, φ.symm (χ A • ((φ.symm u) y • φ (Pi.single y 1))) x) =
      (φ.symm u) x * χ A := by
    rw [Finset.sum_eq_single x]
    · rw [map_smul, map_smul, LinearEquiv.symm_apply_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]; ring
    · intro y _ hyx
      rw [map_smul, map_smul, LinearEquiv.symm_apply_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (Ne.symm hyx), mul_zero]
    · intro h; exact (h (Finset.mem_univ x)).elim
  rw [hlhs, hrhs] at h2
  have h3 : (φ.symm u) x * (soOddDoubledWeightToDual m (M_mod.wt x) A - χ A) = 0 := by
    linear_combination h2
  exact (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr hA)

private lemma classical_cartan_wt {m n : ℕ} (u : (Fin n → Fin (m + 1) → Bool) → ℂ)
    (w0 : Fin (m + 1) → ℤ)
    (hu : ∀ x, (SoOddQMod.spinorPow (m + 1) ℂ 1 n).wt x ≠ w0 → u x = 0)
    (A : SoOddTypeBCartan m) :
    ⁅(A : SoOddTypeBLie m), soOddSpinPowToCarrier m n u⁆ =
      soOddDoubledWeightToDual m w0 A • soOddSpinPowToCarrier m n u := by
  let φ := soOddSpinPowToCarrier m n
  have hu_eq : u = ∑ x, u x • Pi.single x (1 : ℂ) := by
    ext y; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu_eq]
  rw [map_sum, lie_sum]
  conv_rhs => rw [hu_eq, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hwx : (SoOddQMod.spinorPow (m + 1) ℂ 1 n).wt x = w0
  · rw [map_smul, LieModule.lie_smul, soOddSpinPowToCarrier_cartan_single, hwx, smul_comm]
  · rw [hu x hwx, zero_smul, map_zero, lie_zero, smul_zero]

private noncomputable def classicalLieSubmodule {m n : ℕ}
    (W : Submodule ℂ ((Fin n → Fin (m + 1) → Bool) → ℂ))
    (hW : IsSoOddSubmod (SoOddQMod.spinorPow (m + 1) ℂ 1 n) W) :
    LieSubmodule ℂ (SoOddTypeBLie m) (SoOddSpinPowCarrier m n) :=
  { W.map (soOddSpinPowToCarrier m n).toLinearMap with
    lie_mem := by
      let φ := soOddSpinPowToCarrier m n
      let M_mod := SoOddQMod.spinorPow (m + 1) ℂ 1 n
      let S : LieSubalgebra ℂ (SoOddTypeBLie m) :=
        { carrier := {g | ∀ u ∈ W.map φ.toLinearMap, ⁅g, u⁆ ∈ W.map φ.toLinearMap}
          add_mem' := fun hx hy u hu ↦ by
            rw [add_lie]; exact Submodule.add_mem _ (hx u hu) (hy u hu)
          zero_mem' := fun u _ ↦ by rw [zero_lie]; exact Submodule.zero_mem _
          smul_mem' := fun c _ hx u hu ↦ by rw [smul_lie]; exact Submodule.smul_mem _ c (hx u hu)
          lie_mem' := fun hx hy u hu ↦ by
            rw [lie_lie]
            exact Submodule.sub_mem _ (hx _ (hy u hu)) (hy _ (hx u hu)) }
      have htop : S = ⊤ := by
        rw [eq_top_iff, ← (soOddTypeBBasis m).span_ef, LieSubalgebra.lieSpan_le]
        rintro g (⟨i, rfl⟩ | ⟨i, rfl⟩) u hu
        · obtain ⟨x, hxW, rfl⟩ := Submodule.mem_map.mp hu
          refine Submodule.mem_map.mpr ⟨M_mod.eOp i *ᵥ x, hW.2.1 i x hxW, ?_⟩
          exact (soOddSpinPowToCarrier_e m n i x).symm
        · obtain ⟨x, hxW, rfl⟩ := Submodule.mem_map.mp hu
          refine Submodule.mem_map.mpr ⟨M_mod.fOp i *ᵥ x, hW.2.2 i x hxW, ?_⟩
          exact (soOddSpinPowToCarrier_f m n i x).symm
      intro g u hu
      have hg : g ∈ S := by rw [htop]; trivial
      exact hg u hu }

private lemma classical_irred_lieSpan_eq_top {m n : ℕ}
    (W : Submodule ℂ ((Fin n → Fin (m + 1) → Bool) → ℂ))
    (hW : IsSoOddIrredSubmod (SoOddQMod.spinorPow (m + 1) ℂ 1 n) W)
    (v : (Fin n → Fin (m + 1) → Bool) → ℂ) (hvW : v ∈ W) (hv0 : v ≠ 0) :
    LieSubmodule.lieSpan ℂ (SoOddTypeBLie m)
      ({(⟨soOddSpinPowToCarrier m n v, Submodule.mem_map.mpr ⟨v, hvW, rfl⟩⟩ :
        classicalLieSubmodule W hW.1)} : Set (classicalLieSubmodule W hW.1)) = ⊤ := by
  let φ := soOddSpinPowToCarrier m n
  let M_mod := SoOddQMod.spinorPow (m + 1) ℂ 1 n
  let WLie := classicalLieSubmodule W hW.1
  let v' : WLie := ⟨φ v, Submodule.mem_map.mpr ⟨v, hvW, rfl⟩⟩
  let U_lie : LieSubmodule ℂ (SoOddTypeBLie m) (SoOddSpinPowCarrier m n) :=
    (LieSubmodule.lieSpan ℂ (SoOddTypeBLie m) ({v'} : Set WLie)).map WLie.incl
  let U : Submodule ℂ ((Fin n → Fin (m + 1) → Bool) → ℂ) :=
    U_lie.toSubmodule.comap φ.toLinearMap
  have hU_le : U ≤ W := by
    intro x hx
    obtain ⟨⟨u, hu⟩, _, hux⟩ := hx
    obtain ⟨y, hyW, hyu⟩ := Submodule.mem_map.mp hu
    have hxy : x = y := φ.injective (hux.symm.trans hyu.symm)
    rwa [hxy]
  have hU_wt : ∀ u : U_lie, ∀ w0, φ (soOddWeightProj M_mod w0 (φ.symm u.1)) ∈ U_lie := by
    intro u
    have htop : (⨆ χ : LieModule.Weight ℂ (SoOddTypeBCartan m) U_lie,
        (LieModule.weightSpace U_lie (χ : SoOddTypeBCartan m → ℂ)).toSubmodule) = ⊤ := by
      rw [← LieSubmodule.iSup_toSubmodule,
        TauCeti.iSup_weightSpace_eq_top (K := ℂ) (L := SoOddTypeBLie m),
        LieSubmodule.top_toSubmodule]
    have hu_mem : u ∈ (⨆ χ : LieModule.Weight ℂ (SoOddTypeBCartan m) U_lie,
        (LieModule.weightSpace U_lie (χ : SoOddTypeBCartan m → ℂ)).toSubmodule) := by
      rw [htop]; trivial
    refine Submodule.iSup_induction
      (motive := fun z : U_lie ↦ ∀ w0, φ (soOddWeightProj M_mod w0 (φ.symm z.1)) ∈ U_lie)
      _ hu_mem (fun χ y hy w0 ↦ ?_) (fun w0 ↦ ?_)
      (fun y₁ y₂ h₁ h₂ w0 ↦ ?_)
    · have hy_wt :
          ∀ A : SoOddTypeBCartan m, ⁅(A : SoOddTypeBLie m), y.1⁆ = χ A • y.1 := by
        intro A
        rw [LieSubmodule.mem_toSubmodule, LieModule.mem_weightSpace] at hy
        exact congrArg Subtype.val (hy A)
      by_cases heq : (soOddDoubledWeightToDual m w0 : SoOddTypeBCartan m → ℂ) = χ
      · have hproj : soOddWeightProj M_mod w0 (φ.symm y.1) = φ.symm y.1 := by
          ext z
          simp only [soOddWeightProj_apply]
          by_cases hzw : M_mod.wt z = w0
          · simp [hzw]
          · simp only [hzw, ↓reduceIte]
            symm
            refine spinPowToCarrier_symm_eq_zero_of_weight y.1 χ hy_wt z fun hfun ↦ hzw ?_
            exact soOddDoubledWeightToDual_injective m
              (LinearMap.ext fun A ↦ congrFun (hfun.trans heq.symm) A)
        rw [hproj, φ.apply_symm_apply]
        exact y.2
      · have hproj : soOddWeightProj M_mod w0 (φ.symm y.1) = 0 := by
          ext z
          simp only [soOddWeightProj_apply, Pi.zero_apply]
          split_ifs with hzw
          · subst hzw
            exact spinPowToCarrier_symm_eq_zero_of_weight y.1 χ hy_wt z heq
          · rfl
        rw [hproj, map_zero]
        exact Submodule.zero_mem _
    · change φ (soOddWeightProj M_mod w0 (φ.symm 0)) ∈ U_lie
      rw [map_zero, map_zero, map_zero]
      exact Submodule.zero_mem _
    · change φ (soOddWeightProj M_mod w0 (φ.symm (y₁.1 + y₂.1))) ∈ U_lie
      rw [map_add, map_add, map_add]
      exact Submodule.add_mem _ (h₁ w0) (h₂ w0)
  have hU_sub : IsSoOddSubmod M_mod U := by
    refine ⟨fun x hx w0 ↦ ?_, fun i x hx ↦ ?_, fun i x hx ↦ ?_⟩
    · have h := hU_wt ⟨φ x, hx⟩ w0
      simpa [U] using h
    · change φ (M_mod.eOp i *ᵥ x) ∈ U_lie
      rw [← soOddSpinPowToCarrier_e]
      exact U_lie.lie_mem hx
    · change φ (M_mod.fOp i *ᵥ x) ∈ U_lie
      rw [← soOddSpinPowToCarrier_f]
      exact U_lie.lie_mem hx
  have hU_ne : U ≠ ⊥ := by
    intro hbot
    have hvU : v ∈ U := by
      change φ v ∈ U_lie
      exact ⟨v', LieSubmodule.subset_lieSpan (Set.mem_singleton _), rfl⟩
    rw [hbot, Submodule.mem_bot] at hvU
    exact hv0 hvU
  have hU_eq : U = W := (hW.2.2 U hU_sub hU_le).resolve_left hU_ne
  rw [eq_top_iff]
  intro ⟨u, huW⟩ _
  obtain ⟨x, hxW, rfl⟩ := Submodule.mem_map.mp huW
  have hxU : x ∈ U := hU_eq ▸ hxW
  obtain ⟨u', hu', hux⟩ := hxU
  have heq : u' = ⟨φ x, huW⟩ := Subtype.ext hux
  exact heq ▸ hu'

private lemma classical_irred_isSoOddDom {m : ℕ} (w : Fin (m + 1) → ℤ)
    (hdi : TauCeti.IsDominantIntegral (soOddTypeBBasis m).base (soOddDoubledWeightToDual m w)) :
    IsSoOddDom (m + 1) w := by
  have hdi' := (LieAlgebra.Basis.isDominantIntegral_base_iff (soOddTypeBBasis m)).mp hdi
  have hlast : 0 ≤ w (Fin.last m) := by
    obtain ⟨c, hc⟩ := hdi' (Fin.last m)
    rw [soOddDoubledWeightToDual_apply, typeBWeightEquiv_apply_h', Fin.lastCases_last] at hc
    have h1 : (w (Fin.last m) : ℂ) = (c : ℂ) := by
      have := hc; ring_nf at this; exact this
    have h2 : w (Fin.last m) = (c : ℤ) := by exact_mod_cast h1
    omega
  have hstep : ∀ j : Fin m, ∃ c : ℕ, w j.castSucc - w j.succ = 2 * (c : ℤ) := by
    intro j
    obtain ⟨c, hc⟩ := hdi' j.castSucc
    rw [soOddDoubledWeightToDual_apply, typeBWeightEquiv_apply_h', Fin.lastCases_castSucc] at hc
    refine ⟨c, ?_⟩
    have h1 : ((w j.castSucc - w j.succ : ℤ) : ℂ) = ((2 * (c : ℤ) : ℤ) : ℂ) := by
      push_cast
      have := congrArg (· * (2 : ℂ)) hc
      ring_nf at this ⊢
      linear_combination this
    exact_mod_cast h1
  have hmono : ∀ a b : Fin (m + 1), a ≤ b → w b ≤ w a ∧ w a % 2 = w b % 2 := by
    intro a b hab
    induction hdiff : b.1 - a.1 generalizing a b with
    | zero =>
      have heq : a = b := Fin.ext (by omega)
      subst heq; exact ⟨le_rfl, rfl⟩
    | succ d ih =>
      let j : Fin m := ⟨a.1, by omega⟩
      have hja : j.castSucc = a := Fin.ext rfl
      obtain ⟨c, hc⟩ := hstep j
      rw [hja] at hc
      have hle1 : j.succ ≤ b := Fin.le_def.mpr (by simp [j]; omega)
      obtain ⟨h1, h2⟩ := ih j.succ b hle1 (by simp [j]; omega)
      exact ⟨by omega, by omega⟩
  refine ⟨fun a b ↦ ?_, fun a ↦ ?_, fun a b hab ↦ (hmono a b hab).1⟩
  · rcases le_total a b with h | h
    · exact (hmono a b h).2
    · exact (hmono b a h).2.symm
  · have h1 := (hmono a (Fin.last m) (Fin.le_last a)).1
    omega

private lemma classical_irred_finrank_weightSpace {m n : ℕ}
    (W : Submodule ℂ ((Fin n → Fin (m + 1) → Bool) → ℂ))
    (hW : IsSoOddSubmod (SoOddQMod.spinorPow (m + 1) ℂ 1 n) W)
    (w0 : Fin (m + 1) → ℤ) :
    Module.finrank ℂ (LieModule.genWeightSpace (classicalLieSubmodule W hW)
      (soOddDoubledWeightToDual m w0 : SoOddTypeBCartan m → ℂ)) =
      Module.finrank ℂ (soOddWeightSubspace (SoOddQMod.spinorPow (m + 1) ℂ 1 n) W w0) := by
  let φ := soOddSpinPowToCarrier m n
  let M_mod := SoOddQMod.spinorPow (m + 1) ℂ 1 n
  let WLie := classicalLieSubmodule W hW
  have hhonest : (LieModule.genWeightSpace WLie
      (soOddDoubledWeightToDual m w0 : SoOddTypeBCartan m → ℂ)).toSubmodule =
      (LieModule.weightSpace WLie
        (soOddDoubledWeightToDual m w0 : SoOddTypeBCartan m → ℂ)).toSubmodule := by
    rw [TauCeti.genWeightSpace_eq_weightSpace (L := SoOddTypeBLie m)]
  rw [← LieSubmodule.finrank_toSubmodule, hhonest]
  let f : (LieModule.weightSpace WLie
      (soOddDoubledWeightToDual m w0 : SoOddTypeBCartan m → ℂ)).toSubmodule →ₗ[ℂ]
      soOddWeightSubspace M_mod W w0 :=
    { toFun := fun ⟨⟨u, huW⟩, huwt⟩ ↦ ⟨φ.symm u, by
        refine ⟨?_, fun x hwx ↦ ?_⟩
        · obtain ⟨y, hyW, rfl⟩ := Submodule.mem_map.mp huW
          simpa [φ] using hyW
        · refine spinPowToCarrier_symm_eq_zero_of_weight u
            (soOddDoubledWeightToDual m w0)
            (fun A ↦ by
              rw [LieSubmodule.mem_toSubmodule, LieModule.mem_weightSpace] at huwt
              exact congrArg Subtype.val (huwt A))
            x fun hfun ↦ hwx ?_
          exact soOddDoubledWeightToDual_injective m (LinearMap.ext (congrFun hfun))⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  refine LinearEquiv.finrank_eq
    (LinearEquiv.ofBijective f ⟨fun a b hab ↦ ?_, fun ⟨y, hyW, hywt⟩ ↦ ?_⟩)
  · apply Subtype.ext; apply Subtype.ext
    exact φ.symm.injective (congrArg Subtype.val hab)
  · refine ⟨⟨⟨φ y, Submodule.mem_map.mpr ⟨y, hyW, rfl⟩⟩, ?_⟩,
      Subtype.ext (φ.symm_apply_apply y)⟩
    rw [LieSubmodule.mem_toSubmodule, LieModule.mem_weightSpace]
    intro A
    exact Subtype.ext (classical_cartan_wt y w0 hywt A)

private lemma classical_irred_mapDomain_char {m n : ℕ}
    (W : Submodule ℂ ((Fin n → Fin (m + 1) → Bool) → ℂ))
    (hW : IsSoOddSubmod (SoOddQMod.spinorPow (m + 1) ℂ 1 n) W) :
    AddMonoidAlgebra.mapDomain (soOddDoubledWeightToDual m)
        (soOddSubmodChar (SoOddQMod.spinorPow (m + 1) ℂ 1 n) W) =
      TauCeti.formalCharacter ℂ (SoOddTypeBCartan m) (classicalLieSubmodule W hW) := by
  let φ := soOddSpinPowToCarrier m n
  let M_mod := SoOddQMod.spinorPow (m + 1) ℂ 1 n
  let WLie := classicalLieSubmodule W hW
  ext χ
  rw [TauCeti.formalCharacter_coeff]
  by_cases hχ : ∃ w0 : Fin (m + 1) → ℤ, soOddDoubledWeightToDual m w0 = χ
  · obtain ⟨w0, rfl⟩ := hχ
    rw [AddMonoidAlgebra.coeff_mapDomain,
      Finsupp.mapDomain_apply_of_injective (soOddDoubledWeightToDual_injective m),
      coeff_soOddSubmodChar, classical_irred_finrank_weightSpace W hW w0]
  · have hcoeff0 : (AddMonoidAlgebra.mapDomain (soOddDoubledWeightToDual m)
        (soOddSubmodChar M_mod W)).coeff χ = 0 := by
      rw [AddMonoidAlgebra.coeff_mapDomain]
      exact Finsupp.mapDomain_of_notMem_range _ _ hχ
    rw [hcoeff0]
    symm
    have hbot : LieModule.genWeightSpace WLie (χ : SoOddTypeBCartan m → ℂ) = ⊥ := by
      rw [TauCeti.genWeightSpace_eq_weightSpace (L := SoOddTypeBLie m), LieSubmodule.eq_bot_iff]
      intro ⟨u, huW⟩ hu
      rw [LieModule.mem_weightSpace] at hu
      apply Subtype.ext
      change u = 0
      have hu0 : φ.symm u = 0 := by
        ext x
        refine spinPowToCarrier_symm_eq_zero_of_weight u χ
          (fun A ↦ congrArg Subtype.val (hu A)) x fun hfun ↦ hχ ⟨M_mod.wt x, ?_⟩
        exact LinearMap.ext (congrFun hfun)
      have := congrArg φ hu0
      simpa using this
    rw [hbot, ← LieSubmodule.finrank_toSubmodule, LieSubmodule.bot_toSubmodule, finrank_bot,
      Nat.cast_zero]

/-- **Classical $s = 1$ Weyl Character Formula**: for every rank $r \ge 1$, every tensor power
$S^{\otimes n}_1$ over $\mathbb{C}$, and every irreducible $U_1(\mathfrak{so}_{2r+1})$-submodule
$W \subseteq S^{\otimes n}_1$ containing a nonzero highest-weight vector of doubled weight $w$,
the weight $w$ is dominant (`IsSoOddDom r w`) and the formal character of $W$ satisfies
$$\chi(W) \cdot A_{2\rho} = A_{w + 2\rho}.$$ -/
theorem classical_irred_weyl_char {r n : ℕ} (hr : 1 ≤ r)
    (W : Submodule ℂ ((Fin n → Fin r → Bool) → ℂ))
    (hW : IsSoOddIrredSubmod (SoOddQMod.spinorPow r ℂ 1 n) W)
    (w : Fin r → ℤ) (v : (Fin n → Fin r → Bool) → ℂ)
    (hvW : v ∈ W) (hv0 : v ≠ 0)
    (hhw : IsSoOddHW (SoOddQMod.spinorPow r ℂ 1 n) w v) :
    IsSoOddDom r w ∧
      soOddSubmodChar (SoOddQMod.spinorPow r ℂ 1 n) W * soOddWeylDen r =
        soOddWeylNum r (w + soOddTwoRho r) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  let _ : Fintype (LieAlgebra.IsKilling.rootSystem (SoOddTypeBCartan m)).weylGroup :=
    Fintype.ofEquiv _ (typeBWeylGroupMulEquivSignedPerm (K := ℂ) m).toEquiv.symm
  let φ := soOddSpinPowToCarrier m n
  let M_mod := SoOddQMod.spinorPow (m + 1) ℂ 1 n
  let WLie := classicalLieSubmodule W hW.1
  let v' : WLie := ⟨φ v, Submodule.mem_map.mpr ⟨v, hvW, rfl⟩⟩
  have hv_wt : ∀ x, M_mod.wt x ≠ w → v x = 0 := fun x hx ↦
    by_contra fun hvx ↦ hx (hhw.1 x hvx)
  have hv'_hw : TauCeti.IsHighestWeightVector (soOddTypeBBasis m).base
      (soOddDoubledWeightToDual m w) v' := by
    rw [LieAlgebra.Basis.isHighestWeightVector_iff_forall_e]
    refine ⟨fun h0 ↦ hv0 (φ.injective (by simpa [v'] using congrArg Subtype.val h0)),
      fun A ↦ Subtype.ext (classical_cartan_wt v w hv_wt A),
      fun i ↦ Subtype.ext ?_⟩
    change ⁅(soOddTypeBBasis m).e i, φ v⁆ = 0
    rw [soOddSpinPowToCarrier_e, hhw.2 i, map_zero]
  have hv'_gen := classical_irred_lieSpan_eq_top W hW v hvW hv0
  have hdom := classical_irred_isSoOddDom w hv'_hw.isDominantIntegral
  have hchar_tau := TauCeti.formalCharacter_mul_weylDenominator_eq_weylNumerator hv'_hw hv'_gen
  rw [typeB_weylDenominator_eq_weylNumerator_zero (K := ℂ) m,
    ← classical_irred_mapDomain_char W hW.1] at hchar_tau
  refine ⟨hdom, abstract_weyl_char_from_tau
    (LieAlgebra.IsKilling.rootSystem (SoOddTypeBCartan m))
    TauCeti.typeBWeightEquiv (soOddTypeBBasis m).base (soOddTypeBBasis m).baseSupportEquiv
    (typeB_reflection_baseSupportEquiv m) (soOddDoubledWeightToDual m)
    (soOddDoubledWeightToDual_injective m) (soOddDoubledWeightToDual_apply m)
    (typeB_weylVector_eq_soOddTwoRho m) (soOddSubmodChar M_mod W) w hchar_tau⟩

end ClassicalWeyl

end PaperLib.CategoryTheory.ModularTensorExtension
