/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.Topology.Algebra.Group.Basic
import TauCeti.Algebra.Module.ZMod.SMulCommClass
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Prescription
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity
import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.Cardinality
import TauCeti.NumberTheory.ClassFieldTheory.Local.EulerCharacteristic.Theorem
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Local Galois Cohomology Criteria for Unobstructed `GL₂`-Deformations

This module provides local Galois cohomology criteria over `G_{ℚ_p}` (`TauCeti.ClassFieldTheory`)
used to prove unobstructedness (`H² = 0`) and construct non-coboundary tangent cocycles (`H¹ ≠ 0`):

1. `padicModPCyclo`, `exists_padicModPCyclo_ne_one`, `exists_padicModPCyclo_sq_ne_one`: the residual
   mod-`p` cyclotomic character into a characteristic-`p` field `k`.
2. `subsingleton_H2_of_no_equivariant_linearMap`: `k`-linear local Tate duality criterion for
   `H²(G_{ℚ_p}, V) = 0`.
3. `exists_mem_Z1_not_mem_B1_of_nontrivial`: Tate's local Euler characteristic gives a
   non-coboundary `1`-cocycle for any nontrivial finite discrete `k`-representation.
4. `exists_two_linIndep_locallyConstant_addHom`: Tate's local Euler characteristic on trivial
   `ZMod p` produces two linearly independent locally constant homomorphisms `G_{ℚ_p} →+ k`.
5. `exists_cocycle_lift_of_subsingleton_H2`: on-the-nose continuous `1`-cocycle lifting along a
   short exact sequence with vanishing `H²` on the kernel.
-/

public section

namespace PadicLanglands

section GaloisCohomologyBridge

private lemma module_finite_of_finite (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]
    [Finite M] : Module.Finite R M := by
  let _ : Fintype M := Fintype.ofFinite M
  exact ⟨⟨Finset.univ, by
    rw [eq_top_iff]
    intro x _
    exact Submodule.subset_span (Finset.mem_univ x)⟩⟩

private lemma zmod_smul_eq_val_nsmul {p : ℕ} [NeZero p] {M : Type*} [AddCommMonoid M]
    [Module (ZMod p) M] (c : ZMod p) (x : M) : c • x = c.val • x := by
  have hnat (n : ℕ) : (n : ZMod p) • x = n • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_smul, one_smul, succ_nsmul, ih]
  rw [← hnat c.val, ZMod.natCast_zmod_val]

/-- The residual mod-`$p$` cyclotomic character evaluated as an element of a field `$k$` of
characteristic `$p$`. -/
@[expose] noncomputable def padicModPCyclo (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (g : Field.absoluteGaloisGroup ℚ_[p]) : k :=
  ZMod.castHom dvd_rfl k
    (PadicInt.toZMod (TauCeti.localCyclotomicCharacter p ℚ_[p] g : ℤ_[p]))

lemma padicModPCyclo_mul (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (g h : Field.absoluteGaloisGroup ℚ_[p]) :
    padicModPCyclo p k (g * h) = padicModPCyclo p k g * padicModPCyclo p k h := by
  simp only [padicModPCyclo, map_mul, Units.val_mul]

lemma padicModPCyclo_ne_zero (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (g : Field.absoluteGaloisGroup ℚ_[p]) : padicModPCyclo p k g ≠ 0 := by
  have hu : IsUnit (PadicInt.toZMod (TauCeti.localCyclotomicCharacter p ℚ_[p] g : ℤ_[p])) :=
    (TauCeti.localCyclotomicCharacter p ℚ_[p] g).isUnit.map PadicInt.toZMod
  exact (hu.map (ZMod.castHom dvd_rfl k)).ne_zero

/-- For `2 < p`, the residual mod-`p` cyclotomic character into `k` is nontrivial. -/
theorem exists_padicModPCyclo_ne_one {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (k : Type*) [Field k] [CharP k p] :
    ∃ g : Field.absoluteGaloisGroup ℚ_[p], padicModPCyclo p k g ≠ 1 := by
  have hsurj : Function.Surjective (PadicInt.toZMod : ℤ_[p] →+* ZMod p) :=
    ZMod.ringHom_surjective PadicInt.toZMod
  have hu : Function.Surjective (Units.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p).toMonoidHom) :=
    IsLocalRing.surjective_units_map_of_local_ringHom _ hsurj (IsLocalHom.of_surjective _ hsurj)
  obtain ⟨u, hu'⟩ := hu (-1 : (ZMod p)ˣ)
  obtain ⟨g, hg⟩ := TauCeti.surjective_localCyclotomicCharacter_ratPadic p u
  refine ⟨g, fun h ↦ ?_⟩
  have hto : PadicInt.toZMod (TauCeti.localCyclotomicCharacter p ℚ_[p] g : ℤ_[p]) = -1 := by
    rw [hg]
    exact congrArg Units.val hu'
  rw [padicModPCyclo, hto, map_neg, map_one] at h
  have h2 : ((2 : ℕ) : k) = 0 := by
    push_cast
    linear_combination -h
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff k p 2).mp h2
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- For `3 < p`, the square of the residual mod-`p` cyclotomic character into `k` is nontrivial. -/
theorem exists_padicModPCyclo_sq_ne_one {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (k : Type*) [Field k] [CharP k p] :
    ∃ g : Field.absoluteGaloisGroup ℚ_[p], padicModPCyclo p k g ^ 2 ≠ 1 := by
  have hsurj : Function.Surjective (PadicInt.toZMod : ℤ_[p] →+* ZMod p) :=
    ZMod.ringHom_surjective PadicInt.toZMod
  have hu : Function.Surjective (Units.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p).toMonoidHom) :=
    IsLocalRing.surjective_units_map_of_local_ringHom _ hsurj (IsLocalHom.of_surjective _ hsurj)
  have h2ne : (2 : ZMod p) ≠ 0 := fun h ↦ by
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  obtain ⟨u, hu'⟩ := hu (Units.mk0 (2 : ZMod p) h2ne)
  obtain ⟨g, hg⟩ := TauCeti.surjective_localCyclotomicCharacter_ratPadic p u
  refine ⟨g, fun h ↦ ?_⟩
  have hto : PadicInt.toZMod (TauCeti.localCyclotomicCharacter p ℚ_[p] g : ℤ_[p]) = 2 := by
    rw [hg]
    exact congrArg Units.val hu'
  rw [padicModPCyclo, hto, map_ofNat] at h
  have h3 : ((3 : ℕ) : k) = 0 := by
    push_cast
    linear_combination h
  have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff k p 3).mp h3
  have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma val_toZModPow_one_eq_val_toZMod {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    (PadicInt.toZModPow 1 x).val = (PadicInt.toZMod x).val := by
  have hsub : PadicInt.toZMod (x - ((PadicInt.toZModPow 1 x).val : ℤ_[p])) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      ← pow_one (p : ℤ_[p]), ← PadicInt.ker_toZModPow 1, RingHom.mem_ker, map_sub, map_natCast,
      ZMod.natCast_zmod_val, sub_self]
  rw [map_sub, map_natCast, sub_eq_zero] at hsub
  have hlt : (PadicInt.toZModPow 1 x).val < p := by
    simpa [pow_one] using (PadicInt.toZModPow 1 x).val_lt
  rw [hsub, ZMod.val_natCast_of_lt hlt]

private lemma muNRep_rho_eq_zmod_smul (p : ℕ) [Fact p.Prime]
    (g : Field.absoluteGaloisGroup ℚ_[p])
    (x : (TauCeti.ClassFieldTheory.muNRep p ℚ_[p]).V) :
    (TauCeti.ClassFieldTheory.muNRep p ℚ_[p]).ρ g x =
      (PadicInt.toZMod (TauCeti.localCyclotomicCharacter p ℚ_[p] g : ℤ_[p])) • x := by
  have hne : NeZero (p : ℚ_[p]) :=
    ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  set y : TauCeti.KummerCoeff ℚ_[p] p :=
    (TauCeti.ClassFieldTheory.kummerCoeffEquivMuNRep p ℚ_[p]).symm x
  have hxy : TauCeti.ClassFieldTheory.kummerCoeffEquivMuNRep p ℚ_[p] y = x :=
    AddEquiv.apply_symm_apply _ x
  have hsmul := TauCeti.ClassFieldTheory.kummerCoeffEquivMuNRep_smul p ℚ_[p] g y
  rw [hxy] at hsmul
  rw [← hsmul]
  have hpow : p ^ 1 = p := pow_one p
  have hact :
      TauCeti.absoluteGaloisGroupRestrictEquiv ℚ_[p] g • y =
        (PadicInt.toZMod (TauCeti.localCyclotomicCharacter p ℚ_[p] g : ℤ_[p])).val • y := by
    have heq :
        ∀ (m : ℕ) (hm : m = p ^ 1) (z : TauCeti.KummerCoeff ℚ_[p] m),
          TauCeti.absoluteGaloisGroupRestrictEquiv ℚ_[p] g • z =
            (PadicInt.toZModPow 1
              (TauCeti.localCyclotomicCharacter p ℚ_[p] g : ℤ_[p])).val • z := by
      rintro _ rfl z
      have h := TauCeti.smul_kummerCoeff_eq_nsmul_localCyclotomicCharacter (p := p) (K := ℚ_[p])
        (j := 1) (TauCeti.absoluteGaloisGroupRestrictEquiv ℚ_[p] g) z
      rw [(TauCeti.absoluteGaloisGroupRestrictEquiv ℚ_[p]).symm_apply_apply] at h
      exact h
    rw [heq p hpow.symm y, val_toZModPow_one_eq_val_toZMod]
  rw [hact, map_nsmul, hxy]
  exact (zmod_smul_eq_val_nsmul _ x).symm

private lemma smul_eq_transfer_H1 {G V : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
    (a₁ a₂ : DistribMulAction G V)
    (h₁ : @ContinuousSMul G V a₁.toSMul _ _)
    (h₂ : @ContinuousSMul G V a₂.toSMul _ _)
    (heq : ∀ (g : G) (v : V), a₁.smul g v = a₂.smul g v) :
    Nonempty ((@TauCeti.ContCohomology.H1 G _ _ V _ _ _ a₁ h₁) ≃+
      (@TauCeti.ContCohomology.H1 G _ _ V _ _ _ a₂ h₂)) := by
  have ha : a₁ = a₂ := by
    cases a₁; cases a₂
    congr 1
    ext g v
    exact heq g v
  subst ha
  exact ⟨AddEquiv.refl _⟩

private lemma smul_eq_transfer_H2 {G V : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
    (a₁ a₂ : DistribMulAction G V)
    (h₁ : @ContinuousSMul G V a₁.toSMul _ _)
    (h₂ : @ContinuousSMul G V a₂.toSMul _ _)
    (heq : ∀ (g : G) (v : V), a₁.smul g v = a₂.smul g v) :
    Nonempty ((@TauCeti.ContCohomology.H2 G _ _ _ V _ _ _ a₁ h₁) ≃+
      (@TauCeti.ContCohomology.H2 G _ _ _ V _ _ _ a₂ h₂)) := by
  have ha : a₁ = a₂ := by
    cases a₁; cases a₂
    congr 1
    ext g v
    exact heq g v
  subst ha
  exact ⟨AddEquiv.refl _⟩

/-- **`k`-linear local Tate duality criterion for `H² = 0`**: for a finite discrete
`k`-representation `V` of `G_{ℚ_p}` (`CharP k p`), if there is no nonzero `k`-linear map
`Φ : V →ₗ[k] k` satisfying `Φ (g • v) = ω(g) * Φ v`, then `H²(G_{ℚ_p}, V) = 0`. -/
theorem subsingleton_H2_of_no_equivariant_linearMap
    (p : ℕ) [Fact p.Prime]
    (k : Type) [Field k] [Finite k] [CharP k p]
    (V : Type) [AddCommGroup V] [Module k V] [Finite V]
    [TopologicalSpace V] [DiscreteTopology V]
    [DistribMulAction (Field.absoluteGaloisGroup ℚ_[p]) V]
    [SMulCommClass (Field.absoluteGaloisGroup ℚ_[p]) k V]
    [ContinuousSMul (Field.absoluteGaloisGroup ℚ_[p]) V]
    (hno : ∀ Φ : V →ₗ[k] k,
      (∀ (g : Field.absoluteGaloisGroup ℚ_[p]) (v : V),
        Φ (g • v) = padicModPCyclo p k g * Φ v) → Φ = 0) :
    Subsingleton (TauCeti.ContCohomology.H2 (Field.absoluteGaloisGroup ℚ_[p]) V) := by
  let _ : Algebra (ZMod p) k := (ZMod.castHom dvd_rfl k).toAlgebra
  let _ : Module (ZMod p) V := Module.compHom V (ZMod.castHom dvd_rfl k)
  let _ : SMulCommClass k (Field.absoluteGaloisGroup ℚ_[p]) V :=
    SMulCommClass.symm (Field.absoluteGaloisGroup ℚ_[p]) k V
  have hcomm : SMulCommClass (Field.absoluteGaloisGroup ℚ_[p]) (ZMod p) V :=
    ⟨fun g c v ↦ by
      change g • ((ZMod.castHom dvd_rfl k c) • v) = (ZMod.castHom dvd_rfl k c) • (g • v)
      exact smul_comm g (ZMod.castHom dvd_rfl k c) v⟩
  have hcontZ : ContinuousSMul (ZMod p) V := ⟨continuous_of_discreteTopology⟩
  let G := Field.absoluteGaloisGroup ℚ_[p]
  let A : TauCeti.ClassFieldTheory.GalRep p ℚ_[p] := TauCeti.ofDiscreteModule (ZMod p) G V
  let _ : Finite A.V := (inferInstance : Finite V)
  have hsmooth : Fact (TauCeti.IsSmoothDiscrete (ZMod p) A) :=
    ⟨TauCeti.ofDiscreteModule_isSmoothDiscrete (ZMod p) G V⟩
  have hp_unit : IsUnit (p : ℚ_[p]) := (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero).isUnit
  have hcard : Nat.card (continuousCohomology 2 A) =
      Nat.card (A ⟶ TauCeti.ClassFieldTheory.muNRep p ℚ_[p]) :=
    TauCeti.ClassFieldTheory.natCard_continuousCohomology_two_eq_natCard_hom hp_unit A
  have hsub_hom : Subsingleton (A ⟶ TauCeti.ClassFieldTheory.muNRep p ℚ_[p]) := by
    refine subsingleton_of_forall_eq 0 fun f ↦ ?_
    set e : (TauCeti.ClassFieldTheory.muNRep p ℚ_[p]).V ≃+ ZMod p :=
      (TauCeti.ClassFieldTheory.kummerCoeffEquivMuNRep p ℚ_[p]).symm.trans
        (TauCeti.kummerCoeffAddEquivZMod hp_unit)
    set ψ : V →+ ZMod p := e.toAddMonoidHom.comp f.hom.toLinearMap.toAddMonoidHom
    have hψ_smul (g : G) (v : V) :
        ψ (g • v) =
          PadicInt.toZMod (TauCeti.localCyclotomicCharacter p ℚ_[p] g : ℤ_[p]) * ψ v := by
      have hint : f.hom (A.ρ g v) = (TauCeti.ClassFieldTheory.muNRep p ℚ_[p]).ρ g (f.hom v) :=
        f.hom.isIntertwining g v
      have hAv : A.ρ g v = g • v := TauCeti.ofDiscreteModule_ρ_apply_apply g v
      rw [← hAv]
      change e (f.hom (A.ρ g v)) = _
      rw [hint, muNRep_rho_eq_zmod_smul p g (f.hom v)]
      exact ZMod.map_smul e
        (PadicInt.toZMod (TauCeti.localCyclotomicCharacter p ℚ_[p] g : ℤ_[p])) (f.hom v)
    have hfin_k : Module.Finite (ZMod p) k := module_finite_of_finite (ZMod p) k
    let bk := Module.finBasis (ZMod p) k
    have hpos : 0 < Module.finrank (ZMod p) k := Module.finrank_pos
    let i₀ : Fin (Module.finrank (ZMod p) k) := ⟨0, hpos⟩
    let τ : k →ₗ[ZMod p] ZMod p := bk.coord i₀
    have hτ_ne : τ (bk i₀) ≠ 0 := by simp [τ]
    let Θ : k →ₗ[ZMod p] (k →ₗ[ZMod p] ZMod p) :=
      { toFun := fun x ↦
          { toFun := fun y ↦ τ (x * y)
            map_add' := fun y₁ y₂ ↦ by rw [mul_add, map_add]
            map_smul' := fun c y ↦ by
              simp only [RingHom.id_apply]
              rw [mul_smul_comm, map_smul] }
        map_add' := fun x₁ x₂ ↦ by ext y; simp [add_mul, map_add]
        map_smul' := fun c x ↦ by ext y; simp [map_smul] }
    have hΘ_inj : Function.Injective Θ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      by_contra hx0
      have h0 : τ (bk i₀) = 0 := by
        have h1 := LinearMap.congr_fun hx (x⁻¹ * bk i₀)
        simpa [Θ, mul_assoc, mul_inv_cancel_left₀ hx0] using h1
      exact hτ_ne h0
    have hfin_dual : Module.finrank (ZMod p) (k →ₗ[ZMod p] ZMod p) = Module.finrank (ZMod p) k := by
      rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
    have hΘ_surj : Function.Surjective Θ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_dual.symm).mp hΘ_inj
    let Θe : k ≃ₗ[ZMod p] (k →ₗ[ZMod p] ZMod p) := LinearEquiv.ofBijective Θ ⟨hΘ_inj, hΘ_surj⟩
    let ψLin (v : V) : k →ₗ[ZMod p] ZMod p :=
      { toFun := fun y ↦ ψ (y • v)
        map_add' := fun y₁ y₂ ↦ by rw [add_smul, map_add]
        map_smul' := fun c y ↦ by
          simp only [RingHom.id_apply]
          have hsm : (c • y) • v = c • (y • v) := by
            change ((ZMod.castHom dvd_rfl k c) * y) • v = (ZMod.castHom dvd_rfl k c) • (y • v)
            rw [mul_smul]
          rw [hsm, ZMod.map_smul ψ c (y • v)] }
    have hΦ_spec (v : V) (y : k) : τ (Θe.symm (ψLin v) * y) = ψ (y • v) :=
      LinearMap.congr_fun (Θe.apply_symm_apply (ψLin v)) y
    let Φ : V →ₗ[k] k :=
      { toFun := fun v ↦ Θe.symm (ψLin v)
        map_add' := fun v₁ v₂ ↦ hΘ_inj (by
          ext y
          simp only [Θ, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add]
          rw [hΦ_spec, hΦ_spec, hΦ_spec, smul_add, map_add])
        map_smul' := fun c v ↦ hΘ_inj (by
          ext y
          simp only [RingHom.id_apply, Θ, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
          rw [hΦ_spec, mul_comm c (Θe.symm (ψLin v)), mul_assoc, hΦ_spec, ← mul_smul,
            mul_comm y c, mul_smul]) }
    have hΦ_eq (g : G) (v : V) : Φ (g • v) = padicModPCyclo p k g * Φ v := by
      apply hΘ_inj
      ext y
      change τ (Φ (g • v) * y) = τ ((padicModPCyclo p k g * Φ v) * y)
      rw [show τ (Φ (g • v) * y) = ψ (y • (g • v)) from hΦ_spec (g • v) y]
      rw [smul_comm y g v, hψ_smul g (y • v)]
      have hc : (PadicInt.toZMod (TauCeti.localCyclotomicCharacter p ℚ_[p] g : ℤ_[p])) •
          (Φ v * y) = (padicModPCyclo p k g * Φ v) * y := by
        change ZMod.castHom dvd_rfl k
            (PadicInt.toZMod (TauCeti.localCyclotomicCharacter p ℚ_[p] g : ℤ_[p])) *
            (Φ v * y) = _
        rw [padicModPCyclo, mul_assoc]
      rw [← hc, τ.map_smul, show τ (Φ v * y) = ψ (y • v) from hΦ_spec v y]
      rfl
    have hΦ0 : Φ = 0 := hno Φ hΦ_eq
    ext v
    change V at v
    have hψ0 : ψ v = 0 := by
      have h1 : τ (Φ v * 1) = ψ ((1 : k) • v) := hΦ_spec v 1
      rw [hΦ0, LinearMap.zero_apply, zero_mul, map_zero, one_smul] at h1
      exact h1.symm
    exact e.injective (hψ0.trans e.map_zero.symm)
  have hcard_le : Nat.card (continuousCohomology 2 A) = 1 := by
    rw [hcard]
    exact Nat.card_unique
  have hsub_cc : Subsingleton (continuousCohomology 2 A) :=
    (Nat.card_eq_one_iff_unique.mp hcard_le).1
  let _ := A.distribMulAction
  have hcontA : ContinuousSMul G A.V := hsmooth.out.continuousSMul
  have heq_cc : TauCeti.ContCohomology.H2 G A.V ≃+ continuousCohomology 2 A :=
    A.explicitH2AddEquivContinuousCohomologyOfDiscrete
  have hsub_A : Subsingleton (TauCeti.ContCohomology.H2 G A.V) :=
    heq_cc.injective.subsingleton
  obtain ⟨heq_smul⟩ := smul_eq_transfer_H2 (G := G) (V := V)
    inferInstance A.distribMulAction inferInstance hcontA
    fun g v ↦ (TauCeti.ofDiscreteModule_ρ_apply_apply g v).symm
  exact ⟨fun x y ↦ heq_smul.injective (hsub_A.elim _ _)⟩

/-- **Existence of a non-coboundary `1`-cocycle**: for any nontrivial finite discrete
`k`-representation `V` of `G_{ℚ_p}` (`CharP k p`), `H¹(G_{ℚ_p}, V) ≠ 0`, so there exists a
continuous `1`-cocycle `η ∈ Z¹(G_{ℚ_p}, V) \ B¹(G_{ℚ_p}, V)`. -/
theorem exists_mem_Z1_not_mem_B1_of_nontrivial
    (p : ℕ) [Fact p.Prime]
    (k : Type) [Field k] [CharP k p]
    (V : Type) [AddCommGroup V] [Module k V] [Finite V] [Nontrivial V]
    [TopologicalSpace V] [DiscreteTopology V]
    [DistribMulAction (Field.absoluteGaloisGroup ℚ_[p]) V]
    [SMulCommClass (Field.absoluteGaloisGroup ℚ_[p]) k V]
    [ContinuousSMul (Field.absoluteGaloisGroup ℚ_[p]) V] :
    ∃ η : Field.absoluteGaloisGroup ℚ_[p] → V,
      η ∈ TauCeti.ContCohomology.Z1 (Field.absoluteGaloisGroup ℚ_[p]) V ∧
      η ∉ TauCeti.ContCohomology.B1 (Field.absoluteGaloisGroup ℚ_[p]) V := by
  let _ : Module (ZMod p) V := Module.compHom V (ZMod.castHom dvd_rfl k)
  have hcomm : SMulCommClass (Field.absoluteGaloisGroup ℚ_[p]) (ZMod p) V :=
    ⟨fun g c v ↦ by
      change g • ((ZMod.castHom dvd_rfl k c) • v) = (ZMod.castHom dvd_rfl k c) • (g • v)
      exact smul_comm g (ZMod.castHom dvd_rfl k c) v⟩
  have hcontZ : ContinuousSMul (ZMod p) V := ⟨continuous_of_discreteTopology⟩
  let G := Field.absoluteGaloisGroup ℚ_[p]
  let A : TauCeti.ClassFieldTheory.GalRep p ℚ_[p] := TauCeti.ofDiscreteModule (ZMod p) G V
  let _ : Finite A.V := (inferInstance : Finite V)
  let _ : Nontrivial A.V := (inferInstance : Nontrivial V)
  have hsmooth : Fact (TauCeti.IsSmoothDiscrete (ZMod p) A) :=
    ⟨TauCeti.ofDiscreteModule_isSmoothDiscrete (ZMod p) G V⟩
  have hfinV : Module.Finite (ZMod p) A.V := module_finite_of_finite (ZMod p) V
  have heuler := TauCeti.ClassFieldTheory.eulerCharacteristic_finrank_fp p ℚ_[p] A inferInstance
  have hVpos : 0 < Module.finrank (ZMod p) A.V := Module.finrank_pos
  let _ : StrongRankCondition ℚ_[p] :=
    @commRing_strongRankCondition ℚ_[p] (inferInstance : Field ℚ_[p]).toCommRing
      (inferInstance : Field ℚ_[p]).toNontrivial
  have hQ1 : Module.finrank ℚ_[p] ℚ_[p] = 1 := Module.finrank_self ℚ_[p]
  have hH1pos : 0 < Module.finrank (ZMod p) (continuousCohomology 1 A) := by
    rw [heuler, hQ1, one_mul]
    omega
  have hnt_cc : Nontrivial (continuousCohomology 1 A) :=
    Module.nontrivial_of_finrank_pos hH1pos
  let _ := A.distribMulAction
  have hcontA : ContinuousSMul G A.V := hsmooth.out.continuousSMul
  have heq_cc : TauCeti.ContCohomology.H1 G A.V ≃+ continuousCohomology 1 A :=
    A.explicitH1AddEquivContinuousCohomologyOfDiscrete
  obtain ⟨heq_smul⟩ := smul_eq_transfer_H1 (G := G) (V := V)
    inferInstance A.distribMulAction inferInstance hcontA
    fun g v ↦ (TauCeti.ofDiscreteModule_ρ_apply_apply g v).symm
  have hnt_H1 : Nontrivial (TauCeti.ContCohomology.H1 G V) :=
    (heq_smul.trans heq_cc).symm.injective.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : TauCeti.ContCohomology.H1 G V)
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨c.1, c.2, fun hB ↦ hx ?_⟩
  exact TauCeti.ContCohomology.H1pi_eq_zero_iff.mpr hB

/-- **Two linearly independent continuous additive characters of `G_{ℚ_p}`**: for any prime `p`
and finite field `k` of characteristic `p`, there exist locally constant homomorphisms
`α, β : G_{ℚ_p} → k` (`α (g * h) = α g + α h`) and elements `g₁, g₂ ∈ G_{ℚ_p}` satisfying
`(α g₁, β g₁) = (1, 0)` and `(α g₂, β g₂) = (0, 1)`. -/
theorem exists_two_linIndep_locallyConstant_addHom
    (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] :
    ∃ (α β : Field.absoluteGaloisGroup ℚ_[p] → k)
      (g₁ g₂ : Field.absoluteGaloisGroup ℚ_[p]),
      IsLocallyConstant α ∧ IsLocallyConstant β ∧
      (∀ g h, α (g * h) = α g + α h) ∧
      (∀ g h, β (g * h) = β g + β h) ∧
      α g₁ = 1 ∧ β g₁ = 0 ∧ α g₂ = 0 ∧ β g₂ = 1 := by
  let G := Field.absoluteGaloisGroup ℚ_[p]
  let _ : DistribMulAction G (ZMod p) :=
    { smul := fun _ x ↦ x
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl
      smul_zero := fun _ ↦ rfl
      smul_add := fun _ _ _ ↦ rfl }
  have htriv : ∀ (g : G) (x : ZMod p), g • x = x := fun _ _ ↦ rfl
  have hcomm : SMulCommClass G (ZMod p) (ZMod p) := ⟨fun _ _ _ ↦ rfl⟩
  have hcontG : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
  have hcontZ : ContinuousSMul (ZMod p) (ZMod p) := ⟨continuous_of_discreteTopology⟩
  let A : TauCeti.ClassFieldTheory.GalRep p ℚ_[p] := TauCeti.ofDiscreteModule (ZMod p) G (ZMod p)
  let _ : Finite A.V := (inferInstance : Finite (ZMod p))
  let _ : Finite (A.ρ.invariants) := Subtype.finite
  have hsmooth : Fact (TauCeti.IsSmoothDiscrete (ZMod p) A) :=
    ⟨TauCeti.ofDiscreteModule_isSmoothDiscrete (ZMod p) G (ZMod p)⟩
  have heuler := TauCeti.ClassFieldTheory.eulerCharacteristic_finrank_fp p ℚ_[p] A inferInstance
  have hH0pos : 0 < Module.finrank (ZMod p) (continuousCohomology 0 A) := by
    have hinv_nt : Nontrivial (A.ρ.invariants) := by
      let x1 : A.V := (1 : ZMod p)
      let x0 : A.V := (0 : ZMod p)
      refine ⟨⟨x1, fun g ↦ rfl⟩, ⟨x0, fun g ↦ rfl⟩, ?_⟩
      intro h
      exact one_ne_zero (show (1 : ZMod p) = 0 from congrArg Subtype.val h)
    have hfin0 : Finite (continuousCohomology 0 A) :=
      Finite.of_equiv _ (ContinuousCohomology.zeroIso A).toContinuousLinearEquiv.symm.toEquiv
    have hmf0 : Module.Finite (ZMod p) (continuousCohomology 0 A) :=
      module_finite_of_finite (ZMod p) (continuousCohomology 0 A)
    have hnt0 : Nontrivial (continuousCohomology 0 A) :=
      (ContinuousCohomology.zeroIso A).toContinuousLinearEquiv.symm.injective.nontrivial
    exact Module.finrank_pos
  have hV1 : Module.finrank (ZMod p) A.V = 1 := Module.finrank_self (ZMod p)
  let _ : StrongRankCondition ℚ_[p] :=
    @commRing_strongRankCondition ℚ_[p] (inferInstance : Field ℚ_[p]).toCommRing
      (inferInstance : Field ℚ_[p]).toNontrivial
  have hQ1 : Module.finrank ℚ_[p] ℚ_[p] = 1 := Module.finrank_self ℚ_[p]
  have h2le : 2 ≤ Module.finrank (ZMod p) (continuousCohomology 1 A) := by
    rw [heuler, hV1, hQ1, mul_one]
    omega
  let _ := A.distribMulAction
  have hcontA : ContinuousSMul G A.V := hsmooth.out.continuousSMul
  have heq_cc : TauCeti.ContCohomology.H1 G A.V ≃+ continuousCohomology 1 A :=
    A.explicitH1AddEquivContinuousCohomologyOfDiscrete
  obtain ⟨heq_smul⟩ := smul_eq_transfer_H1 (G := G) (V := ZMod p)
    inferInstance A.distribMulAction inferInstance hcontA
    fun g v ↦ (TauCeti.ofDiscreteModule_ρ_apply_apply g v).symm
  let eHom :
      Additive (ContinuousMonoidHom G (Multiplicative (ZMod p))) ≃+ continuousCohomology 1 A :=
    (TauCeti.ContCohomology.H1EquivOfSmulEqSelf htriv).symm.trans (heq_smul.trans heq_cc)
  let W := Additive (ContinuousMonoidHom G (Multiplicative (ZMod p)))
  let _ : Module (ZMod p) W :=
    { smul := fun c w ↦ eHom.symm (c • eHom w)
      one_smul := fun w ↦ by
        change eHom.symm ((1 : ZMod p) • eHom w) = w
        rw [one_smul, eHom.symm_apply_apply]
      mul_smul := fun c₁ c₂ w ↦ by
        change eHom.symm ((c₁ * c₂) • eHom w) = eHom.symm (c₁ • eHom (eHom.symm (c₂ • eHom w)))
        rw [eHom.apply_symm_apply, mul_smul]
      smul_zero := fun c ↦ by
        change eHom.symm (c • eHom 0) = 0
        rw [map_zero, smul_zero, map_zero]
      smul_add := fun c w₁ w₂ ↦ by
        change eHom.symm (c • eHom (w₁ + w₂)) =
          eHom.symm (c • eHom w₁) + eHom.symm (c • eHom w₂)
        rw [map_add, smul_add, map_add]
      add_smul := fun c₁ c₂ w ↦ by
        change eHom.symm ((c₁ + c₂) • eHom w) =
          eHom.symm (c₁ • eHom w) + eHom.symm (c₂ • eHom w)
        rw [add_smul, map_add]
      zero_smul := fun w ↦ by
        change eHom.symm ((0 : ZMod p) • eHom w) = 0
        rw [zero_smul, map_zero] }
  let eLin : W ≃ₗ[ZMod p] continuousCohomology 1 A :=
    { eHom with
      map_smul' := fun c w ↦ by
        change eHom (eHom.symm (c • eHom w)) = c • eHom w
        exact eHom.apply_symm_apply _ }
  have hW_fin : Module.Finite (ZMod p) W := by
    have hfin_cc : Module.Finite (ZMod p) (continuousCohomology 1 A) := by
      have hfin1 : Finite (continuousCohomology 1 A) := by
        have hmix := TauCeti.ClassFieldTheory.eulerCharacteristic_mixed p ℚ_[p] p
          (Fact.out : p.Prime).ne_zero A inferInstance
        have hpos : 0 < Nat.card (continuousCohomology 1 A) := by
          rw [hmix]
          have h0 : 0 < Nat.card (continuousCohomology 0 A) := by
            have : Finite (continuousCohomology 0 A) :=
              Finite.of_equiv _
                (ContinuousCohomology.zeroIso A).toContinuousLinearEquiv.symm.toEquiv
            exact Nat.card_pos
          have h2 : 0 < Nat.card (continuousCohomology 2 A) := by
            have hp_unit : IsUnit (p : ℚ_[p]) :=
              (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero).isUnit
            rw [TauCeti.ClassFieldTheory.natCard_continuousCohomology_two_eq_natCard_hom hp_unit A]
            let eMu : (TauCeti.ClassFieldTheory.muNRep p ℚ_[p]).V ≃+ ZMod p :=
              (TauCeti.ClassFieldTheory.kummerCoeffEquivMuNRep p ℚ_[p]).symm.trans
                (TauCeti.kummerCoeffAddEquivZMod hp_unit)
            let _ : Finite (TauCeti.ClassFieldTheory.muNRep p ℚ_[p]).V :=
              Finite.of_equiv (ZMod p) eMu.symm.toEquiv
            have : Finite (A ⟶ TauCeti.ClassFieldTheory.muNRep p ℚ_[p]) := by
              refine Finite.of_injective
                (fun f : A ⟶ TauCeti.ClassFieldTheory.muNRep p ℚ_[p] ↦
                  f.hom (1 : ZMod p)) ?_
              intro f₁ f₂ h
              ext
              exact h
            exact Nat.card_pos
          exact mul_pos (mul_pos h0 h2) (pow_pos (Fact.out : p.Prime).pos _)
        exact Nat.finite_of_card_ne_zero hpos.ne'
      exact module_finite_of_finite (ZMod p) (continuousCohomology 1 A)
    exact Module.Finite.equiv eLin.symm
  have hW2 : 2 ≤ Module.finrank (ZMod p) W := by rw [eLin.finrank_eq]; exact h2le
  let bW := Module.finBasis (ZMod p) W
  set w₁ : W := bW ⟨0, by omega⟩
  set w₂ : W := bW ⟨1, by omega⟩
  have hind : LinearIndependent (ZMod p) ![w₁, w₂] := by
    have hinj :
        Function.Injective (fun i : Fin 2 ↦ (⟨i.1, by omega⟩ : Fin (Module.finrank (ZMod p) W))) :=
      fun i j h ↦ Fin.ext (Fin.mk.inj h)
    have hcomp := bW.linearIndependent.comp
      (fun i : Fin 2 ↦ (⟨i.1, by omega⟩ : Fin (Module.finrank (ZMod p) W))) hinj
    have hfun :
        (bW ∘ fun i : Fin 2 ↦ (⟨i.1, by omega⟩ : Fin (Module.finrank (ZMod p) W))) = ![w₁, w₂] := by
      ext i; fin_cases i <;> rfl
    rwa [hfun] at hcomp
  set α₀ : G → ZMod p := fun g ↦ Multiplicative.toAdd ((Additive.toMul w₁) g)
  set β₀ : G → ZMod p := fun g ↦ Multiplicative.toAdd ((Additive.toMul w₂) g)
  have hα₀_mul (g h : G) : α₀ (g * h) = α₀ g + α₀ h := by
    simp only [α₀, map_mul, toAdd_mul]
  have hβ₀_mul (g h : G) : β₀ (g * h) = β₀ g + β₀ h := by
    simp only [β₀, map_mul, toAdd_mul]
  have hα₀_loc : IsLocallyConstant α₀ :=
    (IsLocallyConstant.iff_continuous _).mpr (Additive.toMul w₁).continuous_toFun
  have hβ₀_loc : IsLocallyConstant β₀ :=
    (IsLocallyConstant.iff_continuous _).mpr (Additive.toMul w₂).continuous_toFun
  have hcomb (c₁ c₂ : ZMod p) (h0 : ∀ g : G, c₁ * α₀ g + c₂ * β₀ g = 0) :
      c₁ = 0 ∧ c₂ = 0 := by
    have hw_zero : c₁ • w₁ + c₂ • w₂ = 0 := by
      have hsmul_apply (c : ZMod p) (w : W) (g : G) :
          Multiplicative.toAdd ((Additive.toMul (c • w)) g) =
            c * Multiplicative.toAdd ((Additive.toMul w) g) := by
        have hns (n : ℕ) :
            Multiplicative.toAdd ((Additive.toMul (n • w)) g) =
              (n : ZMod p) * Multiplicative.toAdd ((Additive.toMul w) g) := by
          induction n with
          | zero =>
            rw [zero_smul, Nat.cast_zero, zero_mul]
            rfl
          | succ n ih =>
            rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
            have hadd :
                Multiplicative.toAdd ((Additive.toMul (n • w + w)) g) =
                  Multiplicative.toAdd ((Additive.toMul (n • w)) g) +
                    Multiplicative.toAdd ((Additive.toMul w) g) := rfl
            rw [hadd, ih]
        rw [zmod_smul_eq_val_nsmul c w, hns c.val, ZMod.natCast_zmod_val]
      apply Additive.toMul.injective
      apply DFunLike.ext
      intro g
      apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd ((Additive.toMul (c₁ • w₁)) g) +
        Multiplicative.toAdd ((Additive.toMul (c₂ • w₂)) g) = 0
      rw [hsmul_apply, hsmul_apply]
      exact h0 g
    have hli := Fintype.linearIndependent_iff.mp hind ![c₁, c₂] (by
      simpa [Fin.sum_univ_two] using hw_zero)
    exact ⟨hli 0, hli 1⟩
  have hsurj_pair : Function.Surjective (fun g : G ↦ (α₀ g, β₀ g)) := by
    let S : Submodule (ZMod p) (ZMod p × ZMod p) :=
      { carrier := Set.range (fun g : G ↦ (α₀ g, β₀ g))
        add_mem' := by
          rintro _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
          exact ⟨g * h, Prod.ext (hα₀_mul g h) (hβ₀_mul g h)⟩
        zero_mem' := ⟨1, Prod.ext (by simp [α₀]) (by simp [β₀])⟩
        smul_mem' := by
          rintro c _ ⟨g, rfl⟩
          refine ⟨g ^ c.val, ?_⟩
          have hpow_α : ∀ n : ℕ, α₀ (g ^ n) = (n : ZMod p) * α₀ g := fun n ↦ by
            induction n with
            | zero => simp [α₀]
            | succ n ih => rw [pow_succ, hα₀_mul, ih, Nat.cast_succ, add_mul, one_mul]
          have hpow_β : ∀ n : ℕ, β₀ (g ^ n) = (n : ZMod p) * β₀ g := fun n ↦ by
            induction n with
            | zero => simp [β₀]
            | succ n ih => rw [pow_succ, hβ₀_mul, ih, Nat.cast_succ, add_mul, one_mul]
          refine Prod.ext ?_ ?_
          · change α₀ (g ^ c.val) = c * α₀ g
            rw [hpow_α, ZMod.natCast_zmod_val]
          · change β₀ (g ^ c.val) = c * β₀ g
            rw [hpow_β, ZMod.natCast_zmod_val] }
    have hStop : S = ⊤ := by
      by_contra hne
      have hlt : Module.finrank (ZMod p) S < Module.finrank (ZMod p) (ZMod p × ZMod p) :=
        Submodule.finrank_lt hne
      have hdim2 : Module.finrank (ZMod p) (ZMod p × ZMod p) = 2 := by
        rw [Module.finrank_prod, Module.finrank_self]
      have hS_le : Module.finrank (ZMod p) S ≤ 1 := by omega
      have hquot_pos : 0 < Module.finrank (ZMod p) ((ZMod p × ZMod p) ⧸ S) := by
        have hadd := Submodule.finrank_quotient_add_finrank S
        omega
      let bQ := Module.finBasis (ZMod p) ((ZMod p × ZMod p) ⧸ S)
      let φ : (ZMod p × ZMod p) →ₗ[ZMod p] ZMod p :=
        (bQ.coord ⟨0, hquot_pos⟩).comp S.mkQ
      set c₁ : ZMod p := φ (1, 0)
      set c₂ : ZMod p := φ (0, 1)
      have hφ_eq (x : ZMod p × ZMod p) : φ x = c₁ * x.1 + c₂ * x.2 := by
        have hx : x = x.1 • (1, 0) + x.2 • (0, 1) := by ext <;> simp
        conv_lhs => rw [hx]
        simp only [map_add, map_smul, smul_eq_mul, c₁, c₂, mul_comm]
      have h0 : ∀ g : G, c₁ * α₀ g + c₂ * β₀ g = 0 := fun g ↦ by
        rw [← hφ_eq (α₀ g, β₀ g)]
        have hmem : (α₀ g, β₀ g) ∈ S := ⟨g, rfl⟩
        change bQ.coord ⟨0, hquot_pos⟩ (Submodule.Quotient.mk (α₀ g, β₀ g)) = 0
        rw [(Submodule.Quotient.mk_eq_zero S).mpr hmem, map_zero]
      obtain ⟨hc₁, hc₂⟩ := hcomb c₁ c₂ h0
      have hφ0 : φ = 0 := LinearMap.ext fun x ↦ by rw [hφ_eq, hc₁, hc₂]; simp
      obtain ⟨x, hx⟩ := S.mkQ_surjective (bQ ⟨0, hquot_pos⟩)
      have h1 : φ x = 1 := by
        change bQ.coord ⟨0, hquot_pos⟩ (S.mkQ x) = 1
        rw [hx]
        simp
      rw [hφ0, LinearMap.zero_apply] at h1
      exact zero_ne_one h1
    intro y
    have hy : y ∈ S := by rw [hStop]; trivial
    exact hy
  obtain ⟨g₁, hg₁⟩ := hsurj_pair (1, 0)
  obtain ⟨g₂, hg₂⟩ := hsurj_pair (0, 1)
  have hg₁' : α₀ g₁ = 1 ∧ β₀ g₁ = 0 := Prod.mk.inj hg₁
  have hg₂' : α₀ g₂ = 0 ∧ β₀ g₂ = 1 := Prod.mk.inj hg₂
  set f : ZMod p →+* k := ZMod.castHom dvd_rfl k
  refine ⟨f ∘ α₀, f ∘ β₀, g₁, g₂, hα₀_loc.comp f, hβ₀_loc.comp f,
    fun g h ↦ by simp [hα₀_mul], fun g h ↦ by simp [hβ₀_mul], ?_, ?_, ?_, ?_⟩
  · simp only [Function.comp_apply, hg₁'.1, map_one]
  · simp only [Function.comp_apply, hg₁'.2, map_zero]
  · simp only [Function.comp_apply, hg₂'.1, map_zero]
  · simp only [Function.comp_apply, hg₂'.2, map_one]

/-- **On-the-nose continuous `1`-cocycle lifting**: given a short exact sequence
`0 → A → B → C → 0` of discrete `G`-modules with `H²(G, A) = 0`, every continuous `1`-cocycle
`f ∈ Z¹(G, C)` lifts to a continuous `1`-cocycle `e ∈ Z¹(G, B)` with `proj (e g) = f g`. -/
theorem exists_cocycle_lift_of_subsingleton_H2
    {G A B C : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C]
    (incl : A →+ B) (proj : B →+ C)
    (hinj : Function.Injective incl)
    (hsurj : Function.Surjective proj)
    (hexact : ∀ b : B, proj b = 0 ↔ b ∈ Set.range incl)
    (hincl_smul : ∀ (g : G) (a : A), incl (g • a) = g • incl a)
    (hproj_smul : ∀ (g : G) (b : B), proj (g • b) = g • proj b)
    (hH2 : Subsingleton (TauCeti.ContCohomology.H2 G A))
    (f : G → C) (hf : f ∈ TauCeti.ContCohomology.Z1 G C) :
    ∃ e : G → B, e ∈ TauCeti.ContCohomology.Z1 G B ∧ ∀ g : G, proj (e g) = f g := by
  have hf_cont : Continuous f := (TauCeti.ContCohomology.mem_Z1_iff.mp hf).1
  have hf_coc : ∀ g h : G, f (g * h) = g • f h + f g :=
    (TauCeti.ContCohomology.mem_Z1_iff.mp hf).2
  set s : G → B := fun g ↦ Function.surjInv hsurj (f g)
  have hs_proj (g : G) : proj (s g) = f g := Function.surjInv_eq hsurj (f g)
  have hs_cont : Continuous s :=
    (continuous_of_discreteTopology : Continuous (Function.surjInv hsurj)).comp hf_cont
  have hobs_mem (p : G × G) : TauCeti.ContCohomology.d1 G B s p ∈ Set.range incl := by
    rw [← hexact]
    rw [TauCeti.ContCohomology.map_d1_apply proj hproj_smul s p.1 p.2]
    simp only [TauCeti.ContCohomology.d1_apply, hs_proj, hf_coc]
    abel
  set a : G × G → A := fun p ↦ Classical.choose (hobs_mem p)
  have ha_spec (p : G × G) : incl (a p) = TauCeti.ContCohomology.d1 G B s p :=
    Classical.choose_spec (hobs_mem p)
  have ha_Z2 : a ∈ TauCeti.ContCohomology.Z2 G A :=
    TauCeti.ContCohomology.mem_Z2_of_injective_comp_eq_d1 hinj hincl_smul hs_cont fun g h ↦
      (ha_spec (g, h)).trans (TauCeti.ContCohomology.d1_apply s g h)
  have ha_B2 : a ∈ TauCeti.ContCohomology.B2 G A := by
    have hzero : ((⟨a, ha_Z2⟩ : TauCeti.ContCohomology.Z2 G A) :
        TauCeti.ContCohomology.H2 G A) = 0 := Subsingleton.elim _ 0
    exact TauCeti.ContCohomology.H2pi_eq_zero_iff.mp hzero
  obtain ⟨u, hu_cont, hu_eq⟩ := TauCeti.ContCohomology.mem_B2_iff'.mp ha_B2
  refine ⟨fun g ↦ s g - incl (u g), ?_, fun g ↦ ?_⟩
  · refine TauCeti.ContCohomology.mem_Z1_iff.mpr ⟨hs_cont.sub
      (continuous_of_discreteTopology.comp hu_cont), fun g h ↦ ?_⟩
    have hstep : incl (g • u h - u (g * h) + u g) =
        g • s h - s (g * h) + s g := by
      have h1 : g • u h - u (g * h) + u g = a (g, h) := hu_eq g h
      rw [h1]
      exact (ha_spec (g, h)).trans (TauCeti.ContCohomology.d1_apply s g h)
    simp only [map_add, map_sub, hincl_smul] at hstep
    dsimp only
    rw [smul_sub]
    have hfin :
        (g • s h - s (g * h) + s g) - (g • incl (u h) - incl (u (g * h)) + incl (u g)) = 0 :=
      sub_eq_zero.mpr hstep.symm
    have hrearr :
        s (g * h) - incl (u (g * h)) - (g • s h - g • incl (u h) + (s g - incl (u g))) =
          -((g • s h - s (g * h) + s g) - (g • incl (u h) - incl (u (g * h)) + incl (u g))) := by
      abel
    exact sub_eq_zero.mp (by rw [hrearr, hfin, neg_zero])
  · rw [map_sub, hs_proj, (hexact (incl (u g))).mpr ⟨u g, rfl⟩, sub_zero]

end GaloisCohomologyBridge

end PadicLanglands
