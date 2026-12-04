/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.PicardSpecialization
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

import TauCeti.AlgebraicGeometry.Scheme.Place.Proper

/-!
# Prime-to-`ℓ` Torsion Injectivity and Inertia Triviality on `Pic⁰(X₁(L))[p^s]`

For an integer level `L ≥ 4`, a rational prime `ℓ ∤ L`, and a maximal prime ideal `Q` of
`𝓞 (AlgebraicClosure ℚ)` lying over `(ℓ)` with residue field `k_Q := ResidueFieldAt Q`, this module
combines the smooth proper divisor reduction map `redPicZero Q` (`ModularPicardReduction`) with DVR
Picard torsion injectivity (`PicardSpecialization`) to establish:

1. **Prime-to-`ℓ` torsion injectivity of reduction on `Pic⁰(X₁(L))`**:
   - `redPicZero_torsion_injective`: for any natural number `n` with `¬ ℓ ∣ n`, the kernel of
     `redPicZero Q : Pic⁰(Y₁(L)_{ℚ̄}) →+ Pic⁰(Y₁(L)_{k_Q})` meets the `n`-torsion trivially.
   - `redPicZero_primePow_torsion_injective` and `redPicZeroAlgClosure_primePow_torsion_injective`:
     for every prime `p` with `¬ ℓ ∣ L * p` and every `s : ℕ`, both `redPicZero Q` and
     `redPicZeroAlgClosure Q` are injective on `Pic⁰(Y₁(L)_{ℚ̄})[p^s]`.
2. **Galois action on `Y₁(L)`, places, and `Pic⁰[m]`**:
   - `galoisActionY1CoordRing`, `galoisActionY1FunctionField`, `galoisActionPlace`,
     `galoisActionPicZero`, and `galoisActionPicZeroTorsion`.
3. **Good-reduction inertia triviality (`I_Q = 1` on `Pic⁰[p^s]`)**:
   - Every `τ ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)` lifts to a
     `ℤ_{(ℓ)}`-automorphism of `LocalRingAt Q` acting trivially on `ResidueFieldAt Q`, hence fixes
     `redPlace Q v` for every place `v` (`redPlace_galois_of_mem_inertia`) and satisfies
     `redPicZero Q (τ • c) = redPicZero Q c` (`redPicZero_galois_of_mem_inertia`).
   - By torsion injectivity, `inertia_le_ker_galoisActionPicZeroTorsion` proves that
     `Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)` lies in the kernel of
     `galoisActionPicZeroTorsion` on `Pic⁰(Y₁(L)_{ℚ̄})[p^s]` whenever `¬ ℓ ∣ L * p`.

## Main Declarations

* `redPicZero_torsion_injective`, `redPicZero_primePow_torsion_injective`,
  `redPicZeroAlgClosure_primePow_torsion_injective`
* `galoisActionY1CoordRing`, `galoisActionY1FunctionField`, `galoisActionPlace`,
  `galoisActionPicZero`, `galoisActionPicZeroTorsion`
* `redPlace_galois_of_mem_inertia`, `redDivisor_galois_of_mem_inertia`,
  `redPicZero_galois_of_mem_inertia`
* `galoisActionPicZero_eq_self_of_mem_inertia_of_torsion`,
  `inertia_le_ker_galoisActionPicZeroTorsion`
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite Order IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction
open PaperLib.GaloisRepresentation.ModularNewform.ModularInfinitySmooth
open PaperLib.GaloisRepresentation.ModularNewform.ModularProperModel
open PaperLib.GaloisRepresentation.ModularNewform.ModularFiberIntegrality
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurvePicard
open PaperLib.GaloisRepresentation.ModularNewform.ModularDivisorReduction
open PaperLib.GaloisRepresentation.ModularNewform.ModularDivisorDescent
open PaperLib.GaloisRepresentation.ModularNewform.ModularPicardReduction
open PaperLib.GaloisRepresentation.ModularNewform.PicardSpecialization
open scoped NumberField PaperLib.GaloisRepresentation.ModularNewform.ModularDivisorReduction

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularInertiaTriviality

/-! ### 1. Prime-to-`ℓ` Torsion Injectivity of `redPicZero` and `redPicZeroAlgClosure` -/

section TorsionInjectivity

variable (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
  [IsDomain (Y1CoordRing ℚ L)]
  (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
  [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] [Q.IsMaximal]

private theorem addMonoidHom_map_sub {G H : Type*} [AddGroup G] [AddGroup H]
    (f : G →+ H) (a b : G) : f (a - b) = f a - f b :=
  map_sub f a b

private theorem addAut_nsmul_sub_eq_zero {G : Type*} [AddCommGroup G]
    (e : AddAut G) {n : ℕ} {c : G} (hcn : n • c = 0) :
    n • (e c - c) = 0 := by
  rw [smul_sub, ← map_nsmul, hcn, map_zero, sub_self]

private theorem addAut_eq_zero_of_forall {G : Type*} [AddCommGroup G]
    (e : AddAut G) (h : ∀ x, e x = x) : e = 0 :=
  AddEquiv.ext h

private theorem addAut_eq_add_of_forall {G : Type*} [AddCommGroup G]
    (e₁₂ e₁ e₂ : AddAut G) (h : ∀ x, e₁₂ x = e₁ (e₂ x)) : e₁₂ = e₁ + e₂ :=
  AddEquiv.ext h

private noncomputable def addAutTorsionRestriction {Γ G : Type*} [Group Γ] [AddCommGroup G]
    (ρ : Γ →* Multiplicative (AddAut G)) (m : ℤ) :
    Γ →* Multiplicative (AddAut (AddSubgroup.torsionBy G m)) where
  toFun σ := Multiplicative.ofAdd <|
    { toFun := fun x ↦ ⟨Multiplicative.toAdd (ρ σ) x.1, by
        change m • Multiplicative.toAdd (ρ σ) x.1 = 0
        rw [← map_zsmul, show m • x.1 = 0 from x.2, map_zero]⟩
      invFun := fun x ↦ ⟨(Multiplicative.toAdd (ρ σ)).symm x.1, by
        change m • (Multiplicative.toAdd (ρ σ)).symm x.1 = 0
        rw [← map_zsmul, show m • x.1 = 0 from x.2, map_zero]⟩
      left_inv := fun x ↦ Subtype.ext ((Multiplicative.toAdd (ρ σ)).symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext ((Multiplicative.toAdd (ρ σ)).apply_symm_apply x.1)
      map_add' := fun x y ↦ Subtype.ext (map_add (Multiplicative.toAdd (ρ σ)) x.1 y.1) }
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply AddEquiv.ext
    intro x
    apply Subtype.ext
    rw [toAdd_ofAdd, toAdd_one, AddAut.zero_apply]
    change Multiplicative.toAdd (ρ 1) x.1 = x.1
    rw [map_one, toAdd_one, AddAut.zero_apply]
  map_mul' σ₁ σ₂ := by
    apply Multiplicative.toAdd.injective
    apply AddEquiv.ext
    intro x
    apply Subtype.ext
    rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, AddAut.add_apply]
    change Multiplicative.toAdd (ρ (σ₁ * σ₂)) x.1 =
      Multiplicative.toAdd (ρ σ₁) (Multiplicative.toAdd (ρ σ₂) x.1)
    rw [map_mul, toAdd_mul, AddAut.add_apply]

private theorem addAutTorsionRestriction_mem_ker_of_forall {Γ G : Type*} [Group Γ] [AddCommGroup G]
    (ρ : Γ →* Multiplicative (AddAut G)) (m : ℤ) {σ : Γ}
    (h : ∀ x : AddSubgroup.torsionBy G m, Multiplicative.toAdd (ρ σ) x.1 = x.1) :
    σ ∈ (addAutTorsionRestriction ρ m).ker := by
  rw [MonoidHom.mem_ker]
  apply Multiplicative.toAdd.injective
  apply AddEquiv.ext
  intro x
  rw [toAdd_one, AddAut.zero_apply]
  exact Subtype.ext (h x)

private theorem degreeZeroClassGroupEquiv_id_apply
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (hF : TauCeti.IsFunctionField K F)
    (eK : K ≃+* K) (eF : F ≃+* F)
    (h : ∀ x, eF (algebraMap K F x) = algebraMap K F (eK x))
    (hplace : Place.equivOfRingEquiv eK eF h = Equiv.refl _)
    (c : (Divisor.degreeClass hF).ker) :
    Divisor.degreeZeroClassGroupEquivOfRingEquiv eK eF h hF hF c = c := by
  apply Subtype.ext
  obtain ⟨D, hD⟩ := (Place.orderSystem hF).divisorClass_surjective c.1
  rw [Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply, ← hD,
    Divisor.classGroupEquivOfRingEquiv_divisorClass]
  congr 1
  exact Finsupp.ext fun v ↦ by
    change (Finsupp.domCongr (Place.equivOfRingEquiv eK eF h) D) v = D v
    rw [hplace]
    rfl

private theorem degreeZeroClassGroupEquiv_comp_apply
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (hF : TauCeti.IsFunctionField K F)
    (eK₁ eK₂ eK₁₂ : K ≃+* K) (eF₁ eF₂ eF₁₂ : F ≃+* F)
    (h₁ : ∀ x, eF₁ (algebraMap K F x) = algebraMap K F (eK₁ x))
    (h₂ : ∀ x, eF₂ (algebraMap K F x) = algebraMap K F (eK₂ x))
    (h₁₂ : ∀ x, eF₁₂ (algebraMap K F x) = algebraMap K F (eK₁₂ x))
    (hplace : Place.equivOfRingEquiv eK₁₂ eF₁₂ h₁₂ =
      (Place.equivOfRingEquiv eK₂ eF₂ h₂).trans (Place.equivOfRingEquiv eK₁ eF₁ h₁))
    (c : (Divisor.degreeClass hF).ker) :
    Divisor.degreeZeroClassGroupEquivOfRingEquiv eK₁₂ eF₁₂ h₁₂ hF hF c =
      Divisor.degreeZeroClassGroupEquivOfRingEquiv eK₁ eF₁ h₁ hF hF
        (Divisor.degreeZeroClassGroupEquivOfRingEquiv eK₂ eF₂ h₂ hF hF c) := by
  apply Subtype.ext
  obtain ⟨D, hD⟩ := (Place.orderSystem hF).divisorClass_surjective c.1
  rw [Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply,
    Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply,
    Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply, ← hD,
    Divisor.classGroupEquivOfRingEquiv_divisorClass,
    Divisor.classGroupEquivOfRingEquiv_divisorClass,
    Divisor.classGroupEquivOfRingEquiv_divisorClass]
  congr 1
  exact Finsupp.ext fun v ↦ by
    change (Finsupp.domCongr (Place.equivOfRingEquiv eK₁₂ eF₁₂ h₁₂) D) v =
      (Finsupp.domCongr (Place.equivOfRingEquiv eK₁ eF₁ h₁)
        (Finsupp.domCongr (Place.equivOfRingEquiv eK₂ eF₂ h₂) D)) v
    rw [hplace, Finsupp.domCongr_apply, Finsupp.domCongr_apply, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_trans]

private theorem toLineBundleClass_finset_sum_zsmul {X : Scheme.{0}} [IsIntegral X]
    [IsNoetherian X]
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    (hX : ∀ y : X, Order.coheight y ≤ 1) {ι : Type*} (s : Finset ι)
    (c : ι → ℤ) (f : ι → SchemeWeilDivisor X) :
    SchemeWeilDivisor.toLineBundleClass hX (∑ i ∈ s, c i • f i) =
      ∏ i ∈ s, (SchemeWeilDivisor.toLineBundleClass hX (f i)) ^ c i := by
  have : Fact (∀ y : X, Order.coheight y ≤ 1) := ⟨hX⟩
  have hzsmul : ∀ (n : ℤ) (D : SchemeWeilDivisor X),
      SchemeWeilDivisor.toLineBundleClass hX (n • D) =
        (SchemeWeilDivisor.toLineBundleClass hX D) ^ n := fun n D ↦ by
    have h1 := map_zsmul (SchemeWeilDivisor.classGroupAddEquivLineBundleClass X) n
      ((WeilDivisor.OrderSystem.ofScheme X).divisorClass D)
    have h2 := congrArg Additive.toMul h1
    simpa [SchemeWeilDivisor.classGroupAddEquivLineBundleClass_apply, ← map_zsmul,
      SchemeWeilDivisor.classGroupToLineBundleClass_divisorClass] using h2
  induction s using Finset.cons_induction with
  | empty => simp [SchemeWeilDivisor.toLineBundleClass_zero]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.prod_cons, SchemeWeilDivisor.toLineBundleClass_add, hzsmul, ih]

/-- **Prime-to-`ℓ` torsion injectivity of `redPicZero Q`**: if `c ∈ Pic⁰(Y₁(L)_{ℚ̄})` satisfies
`n • c = 0` for `n : ℕ` with `¬ ℓ ∣ n` and `redPicZero Q c = 0`, then `c = 0`. -/
theorem redPicZero_torsion_injective
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (hF : TauCeti.IsFunctionField (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (hFk : TauCeti.IsFunctionField (ResidueFieldAt Q)
      (ModularCurveReduction.Y1FunctionField (ResidueFieldAt Q) L))
    {n : ℕ} (hℓn : ¬ ℓ ∣ n)
    (c : (Divisor.degreeClass hF).ker)
    (hcn : n • c = 0)
    (hred : redPicZero L ℓ h4 hℓL Q hF hFk c = 0) :
    c = 0 := by
  classical
  have hn0 : n ≠ 0 := fun h0 ↦ hℓn (h0 ▸ dvd_zero ℓ)
  obtain ⟨D, hDc⟩ := (Place.orderSystem hF).divisorClass_surjective c.1
  have hnD_cls : (Place.orderSystem hF).divisorClass (n • D) = 0 := by
    rw [map_nsmul, hDc]
    exact congrArg Subtype.val hcn
  obtain ⟨z0, hz0⟩ := (WeilDivisor.OrderSystem.mem_principalSubgroup _).mp
    ((WeilDivisor.OrderSystem.divisorClass_eq_zero_iff _).mp hnD_cls)
  let f : (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)ˣ := Additive.toMul z0
  have hf_eq : Divisor.principal hF f = n • D := by
    rw [← Divisor.principalDivisor_eq hF]
    exact hz0
  let S := (Divisor.principal hF f).support
  have hS_eq : D.support = S := by
    ext v
    simp only [S, Finsupp.mem_support_iff, hf_eq, Finsupp.coe_nsmul, Pi.smul_apply, nsmul_eq_mul]
    simp [mul_eq_zero, hn0]
  obtain ⟨K, hFinK, -, ⟨fK, hfK⟩, hS_desc⟩ :=
    exists_descent_numberField_of_unit_and_places L ℓ h4 hℓL f S ∅
  let _ : Algebra (ZLocAt ℓ) K := (zLocAtToCharZero ℓ K).toAlgebra
  let _ : IsScalarTower (ZLocAt ℓ) K (AlgebraicClosure ℚ) :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      (RingHom.congr_fun (zLocAtToCharZero_comp_intermediateField ℓ K) r).symm
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_charZero L h4 K
  let _ : IsIntegral (X1Fiber L ℓ h4 hℓL K) := isIntegral_x1Fiber_of_charZero L ℓ h4 hℓL K rfl
  choose sK hsK hsK_bc using hS_desc
  have hDΩ : ∑ v ∈ S, D v • WeilDivisor.ofPoint v = D := by
    refine Finsupp.ext fun v ↦ ?_
    rw [← Finsupp.applyAddHom_apply, map_sum]
    simp only [Finsupp.applyAddHom_apply]
    by_cases hv : v ∈ S
    · rw [Finset.sum_eq_single v
        (fun w _ hw ↦ by
          rw [Finsupp.smul_apply, smul_eq_mul]
          change D w * WeilDivisor.coeff (WeilDivisor.ofPoint w) v = 0
          rw [WeilDivisor.coeff_ofPoint_of_ne hw.symm, mul_zero])
        (fun h ↦ absurd hv h)]
      rw [Finsupp.smul_apply, smul_eq_mul]
      change D v * WeilDivisor.coeff (WeilDivisor.ofPoint v) v = D v
      rw [WeilDivisor.coeff_ofPoint_self, mul_one]
    · rw [Finset.sum_eq_zero fun w hw ↦ by
        rw [Finsupp.smul_apply, smul_eq_mul]
        change D w * WeilDivisor.coeff (WeilDivisor.ofPoint w) v = 0
        have hwv : v ≠ w := fun h ↦ hv (h ▸ hw)
        rw [WeilDivisor.coeff_ofPoint_of_ne hwv, mul_zero]]
      have hnot : v ∉ D.support := hS_eq ▸ hv
      exact (Finsupp.notMem_support_iff.mp hnot).symm
  let pK : ∀ _v : S, CodimensionOnePoint (X1Fiber L ℓ h4 hℓL K) := fun v ↦
    ⟨sK v.1 v.2 (closedPoint K),
      (isClosed_singleton_iff_coheight_eq_one L ℓ h4 hℓL K _).mp
        (TauCeti.AlgebraicGeometry.isClosed_singleton_of_section (hsK v.1 v.2))⟩
  let DK : SchemeWeilDivisor (X1Fiber L ℓ h4 hℓL K) :=
    ∑ v ∈ S.attach, D v.1 • WeilDivisor.ofPoint (pK v)
  have hnDK_prin :
      let zK : (X1Fiber L ℓ h4 hℓL K).functionFieldˣ :=
        Units.map (x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL K).symm.toMonoidHom fK
      n • DK = (WeilDivisor.OrderSystem.ofScheme (X1Fiber L ℓ h4 hℓL K)).principalDivisor
        (Additive.ofMul zK) := by
    intro zK
    have hdesc := principalDivisor_descent_eq_sum L ℓ h4 hℓL K f hF fK hfK sK hsK hsK_bc
    dsimp only at hdesc
    rw [hdesc]
    dsimp only [DK]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hv_coeff : (n : ℤ) * D v.1 = Divisor.principal hF f v.1 := by
      rw [hf_eq]
      rfl
    rw [← natCast_zsmul, smul_smul, hv_coeff]
  -- Set up the DVR `V := SubfieldLocalRing Q K` and residue field `kP := SubfieldResidueField Q K`.
  let V := SubfieldLocalRing Q K
  let kP := SubfieldResidueField Q K
  let _ : IsDiscreteValuationRing V := isDiscreteValuationRing_subfieldLocalRing ℓ Q K
  let _ : Algebra (ZLocAt ℓ) V := (zLocAtToSubfieldLocalRing ℓ Q K).toAlgebra
  let _ : Module.Flat (ZLocAt ℓ) V := subfieldLocalRing_flat_zLocAt ℓ Q K
  let _ : Algebra V K := (subfieldLocalRingToField Q K).toAlgebra
  let _ : IsScalarTower (ZLocAt ℓ) V K := IsScalarTower.of_algebraMap_eq fun r ↦
    (RingHom.congr_fun (zLocAtToSubfieldLocalRing_comp_toField ℓ Q K) r).symm
  let _ : IsFractionRing V K := subfieldLocalRingToField_isFractionRing Q K
  let _ : CharP kP ℓ := charP_subfieldResidueField ℓ Q K
  let _ : Algebra (ZLocAt ℓ) kP := (zLocAtToCharP kP ℓ).toAlgebra
  let _ : IsScalarTower (ZLocAt ℓ) V kP := IsScalarTower.of_algebraMap_eq fun r ↦ by
    have h : (IsLocalRing.residue V).comp (zLocAtToSubfieldLocalRing ℓ Q K) =
        zLocAtToCharP kP ℓ :=
      IsLocalization.ringHom_ext (intPrimeIdeal ℓ).primeCompl
        (RingHom.ext fun m ↦ by simp only [eq_intCast])
    exact (RingHom.congr_fun h r).symm
  let _ : Algebra kP (ResidueFieldAt Q) := (subfieldResidueFieldToResidueFieldAt Q K).toAlgebra
  let _ : IsScalarTower (ZLocAt ℓ) kP (ResidueFieldAt Q) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      have : CharP (ResidueFieldAt Q) ℓ := charP_residueFieldAt Q
      have h : (subfieldResidueFieldToResidueFieldAt Q K).comp (zLocAtToCharP kP ℓ) =
          zLocAtToCharP (ResidueFieldAt Q) ℓ :=
        IsLocalization.ringHom_ext (intPrimeIdeal ℓ).primeCompl
          (RingHom.ext fun m ↦ by simp only [eq_intCast])
      exact (RingHom.congr_fun h r).symm
  have : IsIntegral (X1Fiber L ℓ h4 hℓL kP) := isIntegral_x1Fiber_of_charP kP h4 hℓL rfl
  have := isDiscreteValuationRing_stalk_x1Fiber L ℓ h4 hℓL K
  have := isDiscreteValuationRing_stalk_x1Fiber L ℓ h4 hℓL kP
  have := isDiscreteValuationRing_stalk_x1Fiber L ℓ h4 hℓL (ResidueFieldAt Q)
  have := isDiscreteValuationRing_stalk_x1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ)
  let aK : LineBundleClass (X1Fiber L ℓ h4 hℓL K) :=
    SchemeWeilDivisor.toLineBundleClass (coheight_le_one_x1Fiber L ℓ h4 hℓL K) DK
  have haK_pow : aK ^ n = 1 := by
    have hpow : ∀ k : ℕ,
        SchemeWeilDivisor.toLineBundleClass (coheight_le_one_x1Fiber L ℓ h4 hℓL K) (k • DK) =
          aK ^ k := fun k ↦ by
      induction k with
      | zero => simp [SchemeWeilDivisor.toLineBundleClass_zero]
      | succ k ih =>
        rw [succ_nsmul, SchemeWeilDivisor.toLineBundleClass_add, ih, pow_succ]
    rw [← hpow n, hnDK_prin,
      ← SchemeWeilDivisor.classGroupToLineBundleClass_divisorClass,
      WeilDivisor.OrderSystem.divisorClass_principalDivisor,
      SchemeWeilDivisor.classGroupToLineBundleClass_zero]
  -- `redDivisor Q D` is principal since `redPicZero Q c = 0`.
  have hredD_one :
      SchemeWeilDivisor.toLineBundleClass (coheight_le_one_x1Fiber L ℓ h4 hℓL (ResidueFieldAt Q))
        ((schemeWeilDivisorEquivY1Divisor L ℓ h4 hℓL (ResidueFieldAt Q)).symm
          (redDivisor L ℓ h4 hℓL Q D)) = 1 := by
    have hcls : (Place.orderSystem hFk).divisorClass (redDivisor L ℓ h4 hℓL Q D) = 0 := by
      rw [← redClassGroup_divisorClass L ℓ h4 hℓL Q hF hFk D, hDc,
        ← coe_redPicZero_apply L ℓ h4 hℓL Q hF hFk c, hred, AddSubgroup.coe_zero]
    obtain ⟨zk, hzk⟩ := (WeilDivisor.OrderSystem.mem_principalSubgroup _).mp
      ((WeilDivisor.OrderSystem.divisorClass_eq_zero_iff _).mp hcls)
    let eRes := x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL (ResidueFieldAt Q)
    let w : (X1Fiber L ℓ h4 hℓL (ResidueFieldAt Q)).functionFieldˣ :=
      Units.map eRes.symm.toMonoidHom (Additive.toMul zk)
    have hprin : (schemeWeilDivisorEquivY1Divisor L ℓ h4 hℓL (ResidueFieldAt Q)).symm
          (redDivisor L ℓ h4 hℓL Q D) =
        (WeilDivisor.OrderSystem.ofScheme (X1Fiber L ℓ h4 hℓL (ResidueFieldAt Q))).principalDivisor
          (Additive.ofMul w) := by
      apply (schemeWeilDivisorEquivY1Divisor L ℓ h4 hℓL (ResidueFieldAt Q)).injective
      rw [AddEquiv.apply_symm_apply,
        schemeWeilDivisorEquivY1Divisor_principal L ℓ h4 hℓL (ResidueFieldAt Q) hFk w, ← hzk,
        Divisor.principalDivisor_eq hFk]
      congr 1
      apply Units.ext
      simp [w, eRes]
    rw [hprin, ← SchemeWeilDivisor.classGroupToLineBundleClass_divisorClass,
      WeilDivisor.OrderSystem.divisorClass_principalDivisor,
      SchemeWeilDivisor.classGroupToLineBundleClass_zero]
  -- Compatibility gives `pullback (kP → k_Q) (sp_V aK) = 1`.
  have hcompat := redDivisor_compat_picardSpecialization L ℓ h4 hℓL Q K S (fun v ↦ D v)
    sK hsK hsK_bc
  dsimp only at hcompat
  rw [hDΩ, hredD_one] at hcompat
  let akP := picardSpecializationHom L ℓ h4 hℓL V K kP rfl (RingEquiv.refl kP) (fun _ ↦ rfl) aK
  have hakP_pow : akP ^ n = 1 := by
    dsimp only [akP]
    rw [← map_pow, haK_pow, map_one]
  have hakP_deg : LineBundleClass.eulerDegree kP akP = 0 := by
    have : Fact (∀ y : X1Fiber L ℓ h4 hℓL kP, Order.coheight y ≤ 1) :=
      ⟨coheight_le_one_x1Fiber L ℓ h4 hℓL kP⟩
    have : FiniteDimensional kP
        (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (X1Fiber L ℓ h4 hℓL kP)).obj 1) :=
      finiteDimensional_cohomology_one_trivial_x1Fiber L ℓ h4 hℓL kP
    have h1 := LineBundleClass.eulerDegree_zpow (k := kP) akP (n : ℤ)
    rw [zpow_natCast, hakP_pow, LineBundleClass.eulerDegree_one] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (Int.natCast_ne_zero.mpr hn0)
  have hakP_one : akP = 1 :=
    pullback_eq_one_of_eulerDegree_eq_zero L ℓ h4 hℓL kP (ResidueFieldAt Q) akP hakP_deg hcompat
  have haK_one : aK = 1 :=
    picardSpecializationHom_torsion_injective L ℓ h4 hℓL V K kP rfl (RingEquiv.refl kP)
      (fun _ ↦ rfl) hℓn aK haK_pow hakP_one
  -- Pull back `aK = 1` along `K → AlgebraicClosure ℚ` to conclude `D` is principal.
  have hDΩ_one :
      SchemeWeilDivisor.toLineBundleClass
          (coheight_le_one_x1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ))
        ((schemeWeilDivisorEquivY1Divisor L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm D) = 1 := by
    have hsymm_D :
        (schemeWeilDivisorEquivY1Divisor L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm D =
          ∑ v ∈ S.attach, D v.1 •
            WeilDivisor.ofPoint ((codimOneEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm v.1) :=
      by
      conv_lhs => rw [← hDΩ]
      rw [map_sum, ← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [map_zsmul]
      congr 1
      apply (schemeWeilDivisorEquivY1Divisor L ℓ h4 hℓL (AlgebraicClosure ℚ)).injective
      rw [AddEquiv.apply_symm_apply, schemeWeilDivisorEquivY1Divisor_ofPoint,
        Equiv.apply_symm_apply]
    have hpull_eq :
        LineBundleClass.pullback (x1FiberBaseChange L ℓ h4 hℓL K (AlgebraicClosure ℚ)) aK =
          SchemeWeilDivisor.toLineBundleClass
            (coheight_le_one_x1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ))
            ((schemeWeilDivisorEquivY1Divisor L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm D) := by
      dsimp only [aK, DK]
      rw [hsymm_D, toLineBundleClass_finset_sum_zsmul, toLineBundleClass_finset_sum_zsmul,
        ← LineBundleClass.pullbackHom_apply, map_prod]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [map_zpow, LineBundleClass.pullbackHom_apply]
      congr 1
      refine pullback_toLineBundleClass_ofPoint L ℓ h4 hℓL K (AlgebraicClosure ℚ)
        (sK v.1 v.2) (hsK v.1 v.2) (pK v) rfl _ ?_
      have hsec := hsK_bc v.1 v.2
      rw [hsec]
      have h1 : (codimOneEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm v.1 =
          sectionEquivCodimOne L ℓ h4 hℓL (AlgebraicClosure ℚ)
            ((sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm v.1) := by
        apply (codimOneEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).injective
        rw [Equiv.apply_symm_apply, ← sectionEquivY1Place_apply, Equiv.apply_symm_apply]
      rw [h1, coe_sectionEquivCodimOne_apply]
    rw [← hpull_eq, haK_one, LineBundleClass.pullback_one]
  have := isDiscreteValuationRing_stalk_x1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ)
  have hclsΩ : (WeilDivisor.OrderSystem.ofScheme
      (X1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ))).divisorClass
        ((schemeWeilDivisorEquivY1Divisor L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm D) = 0 := by
    apply SchemeWeilDivisor.classGroupToLineBundleClass_injective
      (coheight_le_one_x1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ))
    rw [SchemeWeilDivisor.classGroupToLineBundleClass_divisorClass,
      SchemeWeilDivisor.classGroupToLineBundleClass_zero]
    exact hDΩ_one
  obtain ⟨zΩ, hzΩ⟩ := (WeilDivisor.OrderSystem.mem_principalSubgroup _).mp
    ((WeilDivisor.OrderSystem.divisorClass_eq_zero_iff _).mp hclsΩ)
  have hD_prin : D ∈ (Place.orderSystem hF).principalSubgroup := by
    rw [← (schemeWeilDivisorEquivY1Divisor L ℓ h4 hℓL (AlgebraicClosure ℚ)).apply_symm_apply D,
      ← hzΩ]
    have hz' := schemeWeilDivisorEquivY1Divisor_principal L ℓ h4 hℓL (AlgebraicClosure ℚ) hF
      (Additive.toMul zΩ)
    rw [ofMul_toMul] at hz'
    rw [hz']
    exact (WeilDivisor.OrderSystem.mem_principalSubgroup _).mpr
      ⟨Additive.ofMul (Units.map (x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL
        (AlgebraicClosure ℚ) : _ →* _) (Additive.toMul zΩ)),
        by rw [Divisor.principalDivisor_eq hF, toMul_ofMul]⟩
  apply Subtype.ext
  rw [AddSubgroup.coe_zero, ← hDc, WeilDivisor.OrderSystem.divisorClass_eq_zero_iff]
  exact hD_prin

/-- **Injectivity of `redPicZero Q` on `Pic⁰(Y₁(L)_{ℚ̄})[p^s]`** for any natural number `p` with
`¬ ℓ ∣ L * p` and any exponent `s : ℕ`. -/
theorem redPicZero_primePow_torsion_injective
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (hF : TauCeti.IsFunctionField (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (hFk : TauCeti.IsFunctionField (ResidueFieldAt Q)
      (ModularCurveReduction.Y1FunctionField (ResidueFieldAt Q) L))
    (p s : ℕ) (hℓLp : ¬ ℓ ∣ L * p) :
    Function.Injective (fun x : AddSubgroup.torsionBy (Divisor.degreeClass hF).ker (p ^ s : ℤ) ↦
      redPicZero L ℓ h4 hℓL Q hF hFk x.1) := by
  have hℓp : ¬ ℓ ∣ p := fun hdvd ↦ hℓLp (dvd_mul_of_dvd_right hdvd L)
  have hℓps : ¬ ℓ ∣ p ^ s := fun hdvd ↦ hℓp ((Fact.out : ℓ.Prime).dvd_of_dvd_pow hdvd)
  intro x y hxy
  apply Subtype.ext
  apply sub_eq_zero.mp
  refine redPicZero_torsion_injective L ℓ h4 hℓL Q hF hFk hℓps (x.1 - y.1) ?_ ?_
  · have hx : p ^ s • x.1 = 0 := by
      rw [← natCast_zsmul, Nat.cast_pow]
      exact x.2
    have hy : p ^ s • y.1 = 0 := by
      rw [← natCast_zsmul, Nat.cast_pow]
      exact y.2
    rw [nsmul_sub, hx, hy, sub_self]
  · exact (addMonoidHom_map_sub (redPicZero L ℓ h4 hℓL Q hF hFk) x.1 y.1).trans
      (sub_eq_zero.mpr hxy)

/-- **Injectivity of `redPicZeroAlgClosure Q` on `Pic⁰(Y₁(L)_{ℚ̄})[p^s]`** for any natural number
`p` with `¬ ℓ ∣ L * p` and any exponent `s : ℕ`. -/
theorem redPicZeroAlgClosure_primePow_torsion_injective
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    [IsDomain (Y1CoordRing (AlgebraicClosure (ZMod ℓ)) L)]
    (hF : TauCeti.IsFunctionField (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (hFk : TauCeti.IsFunctionField (ResidueFieldAt Q)
      (ModularCurveReduction.Y1FunctionField (ResidueFieldAt Q) L))
    (hFbar : TauCeti.IsFunctionField (AlgebraicClosure (ZMod ℓ))
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure (ZMod ℓ)) L))
    (p s : ℕ) (hℓLp : ¬ ℓ ∣ L * p) :
    Function.Injective (fun x : AddSubgroup.torsionBy (Divisor.degreeClass hF).ker (p ^ s : ℤ) ↦
      redPicZeroAlgClosure L ℓ h4 hℓL Q hF hFk hFbar x.1) := by
  intro x y hxy
  dsimp only at hxy
  have hsub : redPicZeroAlgClosure L ℓ h4 hℓL Q hF hFk hFbar (x.1 - y.1) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hred0 : redPicZero L ℓ h4 hℓL Q hF hFk (x.1 - y.1) = 0 :=
    (redPicZeroAlgClosure_eq_zero_iff L ℓ h4 hℓL Q hF hFk hFbar (x.1 - y.1)).mp hsub
  refine redPicZero_primePow_torsion_injective L ℓ h4 hℓL Q hF hFk p s hℓLp ?_
  exact sub_eq_zero.mp (by rw [← map_sub]; exact hred0)

end TorsionInjectivity

/-! ### 2. Galois Action on `Y₁(L)`, Places, and `Pic⁰[m]` -/

section GaloisAction

variable (L : ℕ) [NeZero L] (h4 : 4 ≤ L)

/-- Ring automorphism of `Y1CoordRing (AlgebraicClosure ℚ) L` induced by
`σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ`. -/
noncomputable def galoisActionY1CoordRing
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    Y1CoordRing (AlgebraicClosure ℚ) L ≃+* Y1CoordRing (AlgebraicClosure ℚ) L :=
  RingEquiv.ofRingHom
    (y1CoordRingMap σ.toRingHom L h4) (y1CoordRingMap σ.symm.toRingHom L h4)
    (by
      have h : σ.toRingHom.comp σ.symm.toRingHom = RingHom.id _ := by
        ext x; exact σ.apply_symm_apply x
      rw [← y1CoordRingMap_comp, h, y1CoordRingMap_id])
    (by
      have h : σ.symm.toRingHom.comp σ.toRingHom = RingHom.id _ := by
        ext x; exact σ.symm_apply_apply x
      rw [← y1CoordRingMap_comp, h, y1CoordRingMap_id])

@[simp]
theorem galoisActionY1CoordRing_apply (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (a : Y1CoordRing (AlgebraicClosure ℚ) L) :
    galoisActionY1CoordRing L h4 σ a = y1CoordRingMap σ.toRingHom L h4 a := by
  rfl

@[simp]
theorem galoisActionY1CoordRing_symm (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    (galoisActionY1CoordRing L h4 σ).symm = galoisActionY1CoordRing L h4 σ.symm := by
  exact RingEquiv.ext fun _ ↦ rfl

@[simp]
theorem galoisActionY1CoordRing_one :
    galoisActionY1CoordRing L h4 1 = RingEquiv.refl _ := by
  ext a
  change y1CoordRingMap (RingHom.id _) L h4 a = a
  rw [y1CoordRingMap_id, RingHom.id_apply]

theorem galoisActionY1CoordRing_mul (σ₁ σ₂ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (a : Y1CoordRing (AlgebraicClosure ℚ) L) :
    galoisActionY1CoordRing L h4 (σ₁ * σ₂) a =
      galoisActionY1CoordRing L h4 σ₁ (galoisActionY1CoordRing L h4 σ₂ a) := by
  change y1CoordRingMap (σ₁.toRingHom.comp σ₂.toRingHom) L h4 a = _
  rw [y1CoordRingMap_comp, RingHom.comp_apply]
  rfl

/-- Ring automorphism of `Y1FunctionField (AlgebraicClosure ℚ) L` induced by
`σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ`. -/
noncomputable def galoisActionY1FunctionField
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L ≃+*
      ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L :=
  IsFractionRing.ringEquivOfRingEquiv (galoisActionY1CoordRing L h4 σ)

@[simp]
theorem galoisActionY1FunctionField_algebraMap
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (a : Y1CoordRing (AlgebraicClosure ℚ) L) :
    galoisActionY1FunctionField L h4 σ
        (algebraMap (Y1CoordRing (AlgebraicClosure ℚ) L)
          (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L) a) =
      algebraMap (Y1CoordRing (AlgebraicClosure ℚ) L)
        (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)
        (galoisActionY1CoordRing L h4 σ a) := by
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (galoisActionY1CoordRing L h4 σ) a

theorem galoisActionY1FunctionField_const
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (c : AlgebraicClosure ℚ) :
    galoisActionY1FunctionField L h4 σ
        (algebraMap (AlgebraicClosure ℚ)
          (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L) c) =
      algebraMap (AlgebraicClosure ℚ)
        (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L) (σ c) := by
  rw [IsScalarTower.algebraMap_apply (AlgebraicClosure ℚ) (Y1CoordRing (AlgebraicClosure ℚ) L),
    galoisActionY1FunctionField_algebraMap, galoisActionY1CoordRing_apply,
    y1CoordRingMap_algebraMap, ← IsScalarTower.algebraMap_apply]
  rfl

@[simp]
theorem galoisActionY1FunctionField_one :
    galoisActionY1FunctionField L h4 1 = RingEquiv.refl _ := by
  apply RingEquiv.ext
  have h : (galoisActionY1FunctionField L h4 1).toRingHom =
      RingHom.id (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L) :=
    IsLocalization.ringHom_ext (nonZeroDivisors (Y1CoordRing (AlgebraicClosure ℚ) L)) (by
      ext a
      change galoisActionY1FunctionField L h4 1 (algebraMap _ _ a) = algebraMap _ _ a
      rw [galoisActionY1FunctionField_algebraMap, galoisActionY1CoordRing_one,
        RingEquiv.refl_apply])
  exact RingHom.congr_fun h

theorem galoisActionY1FunctionField_mul
    (σ₁ σ₂ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (x : ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L) :
    galoisActionY1FunctionField L h4 (σ₁ * σ₂) x =
      galoisActionY1FunctionField L h4 σ₁ (galoisActionY1FunctionField L h4 σ₂ x) := by
  have h : (galoisActionY1FunctionField L h4 (σ₁ * σ₂)).toRingHom =
      (galoisActionY1FunctionField L h4 σ₁).toRingHom.comp
        (galoisActionY1FunctionField L h4 σ₂).toRingHom :=
    IsLocalization.ringHom_ext (nonZeroDivisors (Y1CoordRing (AlgebraicClosure ℚ) L)) (by
      ext a
      change galoisActionY1FunctionField L h4 (σ₁ * σ₂) (algebraMap _ _ a) =
        galoisActionY1FunctionField L h4 σ₁ (galoisActionY1FunctionField L h4 σ₂ (algebraMap _ _ a))
      rw [galoisActionY1FunctionField_algebraMap, galoisActionY1FunctionField_algebraMap,
        galoisActionY1FunctionField_algebraMap, galoisActionY1CoordRing_mul])
  exact RingHom.congr_fun h x

theorem galoisActionY1FunctionField_symm
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    (galoisActionY1FunctionField L h4 σ).symm = galoisActionY1FunctionField L h4 σ.symm := by
  apply RingEquiv.ext
  intro x
  apply (galoisActionY1FunctionField L h4 σ).injective
  have hmul : σ * σ.symm = 1 := AlgEquiv.ext fun y ↦ σ.apply_symm_apply y
  rw [RingEquiv.apply_symm_apply, ← galoisActionY1FunctionField_mul, hmul,
    galoisActionY1FunctionField_one, RingEquiv.refl_apply]

variable [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]

/-- Induced permutation of places of `Y1FunctionField (AlgebraicClosure ℚ) L` under
`σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ`. -/
noncomputable def galoisActionPlace
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    Place (AlgebraicClosure ℚ) (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L) ≃
      Place (AlgebraicClosure ℚ) (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L) :=
  Place.equivOfRingEquiv σ.toRingEquiv (galoisActionY1FunctionField L h4 σ)
    (galoisActionY1FunctionField_const L h4 σ)

@[simp]
theorem galoisActionPlace_one :
    galoisActionPlace L h4 1 = Equiv.refl _ := by
  ext v z
  change ((galoisActionPlace L h4 1) v).valuation z = v.valuation z
  rw [galoisActionPlace, Place.valuation_equivOfRingEquiv, galoisActionY1FunctionField_one]
  rfl

@[simp]
theorem galoisActionPlace_mul
    (σ₁ σ₂ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (v : Place (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)) :
    galoisActionPlace L h4 (σ₁ * σ₂) v =
      galoisActionPlace L h4 σ₁ (galoisActionPlace L h4 σ₂ v) := by
  apply Place.ext
  apply Valuation.ext
  intro z
  simp only [galoisActionPlace, Place.valuation_equivOfRingEquiv,
    galoisActionY1FunctionField_symm]
  have hsymm : (σ₁ * σ₂).symm = σ₂.symm * σ₁.symm := AlgEquiv.ext fun _ ↦ rfl
  rw [hsymm, galoisActionY1FunctionField_mul]

/-- Additive automorphism of `Pic⁰(Y₁(L)_{ℚ̄})` induced by `σ : Gal(ℚ̄/ℚ)`. -/
private noncomputable def galoisActionPicZeroEquiv
    (hF : TauCeti.IsFunctionField (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    AddAut ((Divisor.degreeClass hF).ker) :=
  Divisor.degreeZeroClassGroupEquivOfRingEquiv σ.toRingEquiv
    (galoisActionY1FunctionField L h4 σ) (galoisActionY1FunctionField_const L h4 σ) hF hF

private theorem galoisActionPicZeroEquiv_one
    (hF : TauCeti.IsFunctionField (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)) :
    galoisActionPicZeroEquiv L h4 hF 1 = 0 :=
  addAut_eq_zero_of_forall _ fun c ↦
    degreeZeroClassGroupEquiv_id_apply hF _ _ _ (galoisActionPlace_one L h4) c

private theorem galoisActionPicZeroEquiv_mul
    (hF : TauCeti.IsFunctionField (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (σ₁ σ₂ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    galoisActionPicZeroEquiv L h4 hF (σ₁ * σ₂) =
      galoisActionPicZeroEquiv L h4 hF σ₁ + galoisActionPicZeroEquiv L h4 hF σ₂ :=
  addAut_eq_add_of_forall _ _ _ fun c ↦
    degreeZeroClassGroupEquiv_comp_apply hF _ _ _ _ _ _ _ _ _
      (Equiv.ext fun v ↦ galoisActionPlace_mul L h4 σ₁ σ₂ v) c

/-- Left Galois action of `Gal(ℚ̄/ℚ)` on `Pic⁰(Y₁(L)_{ℚ̄})`. -/
noncomputable def galoisActionPicZero
    (hF : TauCeti.IsFunctionField (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)) :
    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
      Multiplicative (AddAut ((Divisor.degreeClass hF).ker)) where
  toFun σ := Multiplicative.ofAdd (galoisActionPicZeroEquiv L h4 hF σ)
  map_one' := congrArg Multiplicative.ofAdd (galoisActionPicZeroEquiv_one L h4 hF)
  map_mul' σ₁ σ₂ := congrArg Multiplicative.ofAdd (galoisActionPicZeroEquiv_mul L h4 hF σ₁ σ₂)

@[simp]
theorem coe_galoisActionPicZero_apply
    (hF : TauCeti.IsFunctionField (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (c : (Divisor.degreeClass hF).ker) :
    (Multiplicative.toAdd (galoisActionPicZero L h4 hF σ) c : (Place.orderSystem hF).ClassGroup) =
      Divisor.classGroupEquivOfRingEquiv σ.toRingEquiv (galoisActionY1FunctionField L h4 σ)
        (galoisActionY1FunctionField_const L h4 σ) hF hF c.1 := by
  exact Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply _ _ _ hF hF c

/-- Left Galois action of `Gal(ℚ̄/ℚ)` restricted to the `m`-torsion subgroup
`Pic⁰(Y₁(L)_{ℚ̄})[m]`. -/
noncomputable def galoisActionPicZeroTorsion
    (hF : TauCeti.IsFunctionField (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)) (m : ℤ) :
    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
      Multiplicative (AddAut (AddSubgroup.torsionBy (Divisor.degreeClass hF).ker m)) :=
  addAutTorsionRestriction (galoisActionPicZero L h4 hF) m

@[simp]
theorem coe_galoisActionPicZeroTorsion_apply
    (hF : TauCeti.IsFunctionField (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)) (m : ℤ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (x : AddSubgroup.torsionBy (Divisor.degreeClass hF).ker m) :
    (Multiplicative.toAdd (galoisActionPicZeroTorsion L h4 hF m σ) x :
        (Divisor.degreeClass hF).ker) =
      Multiplicative.toAdd (galoisActionPicZero L h4 hF σ) x.1 := by
  rfl

end GaloisAction

/-! ### 3. Inertia Action on `LocalRingAt Q`, `redPlace`, and `I_Q = 1` on `Pic⁰[p^s]` -/

section InertiaTriviality

variable (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
  [IsDomain (Y1CoordRing ℚ L)]

/-- Any ring automorphism `e : R ≃+* R` fixing `algebraMap (ZLocAt ℓ) R` induces a scheme
automorphism of `X₁(L)_R` over `X₁(L)_{ℤ_{(ℓ)}}` covering `Spec.map e.symm`. -/
private noncomputable def x1FiberAutoOfRingEquiv (R : Type) [CommRing R] [Algebra (ZLocAt ℓ) R]
    (e : R ≃+* R) (he : ∀ r : ZLocAt ℓ, e (algebraMap (ZLocAt ℓ) R r) = algebraMap (ZLocAt ℓ) R r) :
    X1Fiber L ℓ h4 hℓL R ≅ X1Fiber L ℓ h4 hℓL R := by
  have he_symm : ∀ r : ZLocAt ℓ, e.symm (algebraMap (ZLocAt ℓ) R r) = algebraMap (ZLocAt ℓ) R r :=
    fun r ↦ e.injective (by rw [e.apply_symm_apply, he r])
  let fwd : X1Fiber L ℓ h4 hℓL R ⟶ X1Fiber L ℓ h4 hℓL R :=
    (isPullback_x1Fiber L ℓ h4 hℓL R).lift (x1FiberFst L ℓ h4 hℓL R)
      ((X1Fiber L ℓ h4 hℓL R ↘ Spec (.of R)) ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom))
      (by
        rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        have hc : e.symm.toRingHom.comp (algebraMap (ZLocAt ℓ) R) = algebraMap (ZLocAt ℓ) R := by
          ext r; exact he_symm r
        rw [hc]
        exact (isPullback_x1Fiber L ℓ h4 hℓL R).w)
  let bwd : X1Fiber L ℓ h4 hℓL R ⟶ X1Fiber L ℓ h4 hℓL R :=
    (isPullback_x1Fiber L ℓ h4 hℓL R).lift (x1FiberFst L ℓ h4 hℓL R)
      ((X1Fiber L ℓ h4 hℓL R ↘ Spec (.of R)) ≫ Spec.map (CommRingCat.ofHom e.toRingHom))
      (by
        rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        have hc : e.toRingHom.comp (algebraMap (ZLocAt ℓ) R) = algebraMap (ZLocAt ℓ) R := by
          ext r; exact he r
        rw [hc]
        exact (isPullback_x1Fiber L ℓ h4 hℓL R).w)
  refine ⟨fwd, bwd, ?_, ?_⟩
  · refine (isPullback_x1Fiber L ℓ h4 hℓL R).hom_ext ?_ ?_
    · simp only [fwd, bwd, Category.assoc, IsPullback.lift_fst, Category.id_comp]
    · simp only [fwd, bwd, Category.assoc, IsPullback.lift_snd, IsPullback.lift_snd_assoc,
        Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hc : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by
        ext x; exact e.symm_apply_apply x
      rw [hc, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
  · refine (isPullback_x1Fiber L ℓ h4 hℓL R).hom_ext ?_ ?_
    · simp only [fwd, bwd, Category.assoc, IsPullback.lift_fst, Category.id_comp]
    · simp only [fwd, bwd, Category.assoc, IsPullback.lift_snd, IsPullback.lift_snd_assoc,
        Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hc : e.toRingHom.comp e.symm.toRingHom = RingHom.id R := by
        ext x; exact e.apply_symm_apply x
      rw [hc, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]

private theorem x1FiberAutoOfRingEquiv_hom_fst (R : Type) [CommRing R] [Algebra (ZLocAt ℓ) R]
    (e : R ≃+* R) (he : ∀ r : ZLocAt ℓ, e (algebraMap (ZLocAt ℓ) R r) = algebraMap (ZLocAt ℓ) R r) :
    (x1FiberAutoOfRingEquiv L ℓ h4 hℓL R e he).hom ≫ x1FiberFst L ℓ h4 hℓL R =
      x1FiberFst L ℓ h4 hℓL R :=
  IsPullback.lift_fst _ _ _ _

private theorem x1FiberAutoOfRingEquiv_hom_over (R : Type) [CommRing R] [Algebra (ZLocAt ℓ) R]
    (e : R ≃+* R) (he : ∀ r : ZLocAt ℓ, e (algebraMap (ZLocAt ℓ) R r) = algebraMap (ZLocAt ℓ) R r) :
    (x1FiberAutoOfRingEquiv L ℓ h4 hℓL R e he).hom ≫ (X1Fiber L ℓ h4 hℓL R ↘ Spec (.of R)) =
      (X1Fiber L ℓ h4 hℓL R ↘ Spec (.of R)) ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom) :=
  IsPullback.lift_snd _ _ _ _

private theorem x1FiberAffineChart_comp_autoOfRingEquiv (R : Type) [CommRing R]
    [Algebra (ZLocAt ℓ) R] (e : R ≃+* R)
    (he : ∀ r : ZLocAt ℓ, e (algebraMap (ZLocAt ℓ) R r) = algebraMap (ZLocAt ℓ) R r) :
    x1FiberAffineChart L ℓ h4 hℓL R ≫ (x1FiberAutoOfRingEquiv L ℓ h4 hℓL R e he).hom =
      Spec.map (CommRingCat.ofHom (y1CoordRingMap e.symm.toRingHom L h4)) ≫
        x1FiberAffineChart L ℓ h4 hℓL R := by
  have he_symm : ∀ r : ZLocAt ℓ, e.symm (algebraMap (ZLocAt ℓ) R r) = algebraMap (ZLocAt ℓ) R r :=
    fun r ↦ e.injective (by rw [e.apply_symm_apply, he r])
  refine (isPullback_x1Fiber L ℓ h4 hℓL R).hom_ext ?_ ?_
  · rw [Category.assoc, x1FiberAutoOfRingEquiv_hom_fst,
      Category.assoc, ← (isPullback_x1FiberAffineChart L ℓ h4 hℓL R).w,
      ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← y1CoordRingMap_comp]
    have hc : e.symm.toRingHom.comp (algebraMap (ZLocAt ℓ) R) = algebraMap (ZLocAt ℓ) R :=
      RingHom.ext he_symm
    rw [hc]
  · rw [Category.assoc, x1FiberAutoOfRingEquiv_hom_over,
      ← Category.assoc, x1FiberAffineChart_over, Category.assoc, x1FiberAffineChart_over,
      ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 1; apply CommRingCat.hom_ext; ext c
    exact (y1CoordRingMap_algebraMap e.symm.toRingHom L h4 c).symm

/-- For `σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ`, the scheme automorphism
`x1FiberAutoOfRingEquiv σ` induces `(galoisActionY1FunctionField σ).symm` on the function field. -/
private theorem x1FiberAuto_functionFieldMap_eq
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hσZ : ∀ r : ZLocAt ℓ, σ (algebraMap (ZLocAt ℓ) (AlgebraicClosure ℚ) r) =
      algebraMap (ZLocAt ℓ) (AlgebraicClosure ℚ) r)
    (f : (X1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ)).functionField) :
    let g := (x1FiberAutoOfRingEquiv L ℓ h4 hℓL (AlgebraicClosure ℚ) σ.toRingEquiv hσZ).hom
    x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL (AlgebraicClosure ℚ) (g.functionFieldMap f) =
      (galoisActionY1FunctionField L h4 σ).symm
        (x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL (AlgebraicClosure ℚ) f) := by
  intro g
  let XΩ := X1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ)
  let ι := x1FiberAffineChart L ℓ h4 hℓL (AlgebraicClosure ℚ)
  let UΩ := ι ''ᵁ ⊤
  have hV : IsAffineOpen UΩ := (isAffineOpen_top _).image_of_isOpenImmersion ι
  have := functionField_isFractionRing_of_isAffineOpen XΩ UΩ hV
  have hw := x1FiberAffineChart_comp_autoOfRingEquiv L ℓ h4 hℓL (AlgebraicClosure ℚ)
    σ.toRingEquiv hσZ
  have hle : UΩ ≤ g ⁻¹ᵁ UΩ := by
    rintro _ ⟨x, -, rfl⟩
    change g (ι x) ∈ UΩ
    rw [← Scheme.Hom.comp_apply, hw, Scheme.Hom.comp_apply]
    exact ⟨_, trivial, rfl⟩
  have haff : ∀ s : Γ(XΩ, UΩ),
      x1FiberAffineSectionsEquiv L ℓ h4 hℓL (AlgebraicClosure ℚ) (g.appLE UΩ UΩ hle s) =
        y1CoordRingMap σ.toRingEquiv.symm.toRingHom L h4
          (x1FiberAffineSectionsEquiv L ℓ h4 hℓL (AlgebraicClosure ℚ) s) := fun s ↦ by
    have hθ : g.appLE UΩ UΩ hle ≫ (ι.appIso ⊤).hom ≫
          (Scheme.ΓSpecIso (.of (Y1CoordRing (AlgebraicClosure ℚ) L))).hom =
        (ι.appIso ⊤).hom ≫ (Scheme.ΓSpecIso (.of (Y1CoordRing (AlgebraicClosure ℚ) L))).hom ≫
          CommRingCat.ofHom (y1CoordRingMap σ.toRingEquiv.symm.toRingHom L h4) := by
      rw [Scheme.Hom.appIso_hom',
        reassoc_of% Scheme.Hom.appLE_comp_appLE ι g UΩ UΩ ⊤ hle
          (Scheme.Hom.preimage_image_eq _ _).ge]
      have hcomp : ∀ pf : ⊤ ≤ (ι ≫ g) ⁻¹ᵁ UΩ,
          (ι ≫ g).appLE UΩ ⊤ pf ≫ (Scheme.ΓSpecIso _).hom =
            ι.appLE UΩ ⊤ (Scheme.Hom.preimage_image_eq _ _).ge ≫
              (Scheme.ΓSpecIso _).hom ≫
                CommRingCat.ofHom (y1CoordRingMap σ.toRingEquiv.symm.toRingHom L h4) := by
        rw [hw]
        intro pf
        rw [← Scheme.Hom.appLE_comp_appLE
          (Spec.map (CommRingCat.ofHom (y1CoordRingMap σ.toRingEquiv.symm.toRingHom L h4)))
          ι UΩ ⊤ ⊤ (Scheme.Hom.preimage_image_eq _ _).ge le_top, Category.assoc]
        congr 1
        rw [show Scheme.Hom.appLE _ ⊤ ⊤ le_top = Scheme.Hom.appTop _ from Scheme.Hom.appLE_eq_app _,
          Scheme.ΓSpecIso_naturality]
      exact hcomp _
    rw [x1FiberAffineSectionsEquiv_apply, x1FiberAffineSectionsEquiv_apply]
    exact congrArg (fun k : Γ(XΩ, UΩ) ⟶ _ ↦ k.hom s) hθ
  let φ₁ : XΩ.functionField →+* ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L :=
    (x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL (AlgebraicClosure ℚ)).toRingHom.comp
      g.functionFieldMap.hom
  let φ₂ : XΩ.functionField →+* ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L :=
    (galoisActionY1FunctionField L h4 σ).symm.toRingHom.comp
      (x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL (AlgebraicClosure ℚ)).toRingHom
  suffices h : φ₁ = φ₂ from RingHom.congr_fun h f
  refine IsLocalization.ringHom_ext (nonZeroDivisors Γ(XΩ, UΩ)) ?_
  ext s
  change x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL (AlgebraicClosure ℚ)
      (g.functionFieldMap (XΩ.germToFunctionField UΩ s)) =
    (galoisActionY1FunctionField L h4 σ).symm
      (x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL (AlgebraicClosure ℚ)
        (XΩ.germToFunctionField UΩ s))
  have hgerm : g.functionFieldMap (XΩ.germToFunctionField UΩ s) =
      XΩ.germToFunctionField UΩ (g.appLE UΩ UΩ hle s) := by
    have h1 : XΩ.germToFunctionField UΩ ≫ g.functionFieldMap =
        g.appLE UΩ UΩ hle ≫ XΩ.germToFunctionField UΩ := by
      rw [g.germToFunctionField_functionFieldMap UΩ, Scheme.Hom.appLE, Category.assoc]
      congr 1
      have hgenUΩ : genericPoint XΩ ∈ UΩ :=
        ((genericPoint_spec _).mem_open_set_iff UΩ.2).mpr ⟨_, trivial, (Classical.arbitrary UΩ).2⟩
      exact (TopCat.Presheaf.germ_res XΩ.presheaf (homOfLE hle) (genericPoint _) hgenUΩ).symm
    exact congrArg (fun k : Γ(XΩ, UΩ) ⟶ _ ↦ k.hom s) h1
  rw [hgerm, x1FiberFunctionFieldEquivExplicit_germ, x1FiberFunctionFieldEquivExplicit_germ,
    galoisActionY1FunctionField_symm, galoisActionY1FunctionField_algebraMap,
    galoisActionY1CoordRing_apply, haff s]
  have hσeq : σ.toRingEquiv.symm.toRingHom = σ.symm.toRingHom := RingHom.ext fun _ ↦ rfl
  rw [hσeq]

/-- On `AlgebraicClosure ℚ`-sections of `X₁(L)`, conjugating by `σ` and `x1FiberAutoOfRingEquiv σ`
acts on places by `galoisActionPlace σ`. -/
private theorem sectionEquivY1Place_conj_auto
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hσZ : ∀ r : ZLocAt ℓ, σ (algebraMap (ZLocAt ℓ) (AlgebraicClosure ℚ) r) =
      algebraMap (ZLocAt ℓ) (AlgebraicClosure ℚ) r)
    (s : Spec (.of (AlgebraicClosure ℚ)) ⟶ X1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ))
    (hs : s ≫ (X1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ) ↘ Spec (.of (AlgebraicClosure ℚ))) =
      𝟙 (Spec (.of (AlgebraicClosure ℚ)))) :
    let g := (x1FiberAutoOfRingEquiv L ℓ h4 hℓL (AlgebraicClosure ℚ) σ.toRingEquiv hσZ).hom
    let s' := Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ s ≫ g
    have hs' : s' ≫ (X1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ) ↘ Spec (.of (AlgebraicClosure ℚ))) =
        𝟙 (Spec (.of (AlgebraicClosure ℚ))) := by
      dsimp only [s', g]
      rw [Category.assoc, Category.assoc, x1FiberAutoOfRingEquiv_hom_over,
        ← Category.assoc s, hs, Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hc : σ.toRingHom.comp σ.toRingEquiv.symm.toRingHom = RingHom.id _ := by
        ext x; exact σ.apply_symm_apply x
      rw [hc, CommRingCat.ofHom_id, Spec.map_id]
    sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ) ⟨s', hs'⟩ =
      galoisActionPlace L h4 σ (sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ) ⟨s, hs⟩) := by
  intro g s' hs'
  let XΩ := X1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ)
  let eΩ := x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL (AlgebraicClosure ℚ)
  have : XΩ.IsSeparated :=
    ⟨by rw [← Limits.terminal.comp_from (XΩ ↘ Spec (.of (AlgebraicClosure ℚ)))]; infer_instance⟩
  have hex : ValuativeCriterion.Existence (XΩ ↘ Spec (.of (AlgebraicClosure ℚ))) :=
    (UniversallyClosed.eq_valuativeCriterion ▸
      (inferInstance : UniversallyClosed (XΩ ↘ Spec (.of (AlgebraicClosure ℚ))))).1
  have := isDiscreteValuationRing_stalk_x1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ)
  let y := sectionEquivCodimOne L ℓ h4 hℓL (AlgebraicClosure ℚ) ⟨s, hs⟩
  let x := sectionEquivCodimOne L ℓ h4 hℓL (AlgebraicClosure ℚ) ⟨s', hs'⟩
  have hxy : (x : XΩ) = g (y : XΩ) := by
    simp only [x, y, coe_sectionEquivCodimOne_apply, s']
    change g (s ((Spec.map (CommRingCat.ofHom σ.toRingHom)) (closedPoint (AlgebraicClosure ℚ)))) =
      g (s (closedPoint (AlgebraicClosure ℚ)))
    exact congrArg (fun p ↦ g (s p)) (Subsingleton.elim _ _)
  rw [sectionEquivY1Place_apply, sectionEquivY1Place_apply,
    codimOneEquivY1Place_apply L ℓ h4 hℓL (AlgebraicClosure ℚ) hex x,
    codimOneEquivY1Place_apply L ℓ h4 hℓL (AlgebraicClosure ℚ) hex y,
    CodimensionOnePoint.equivPlace_apply, CodimensionOnePoint.equivPlace_apply]
  refine Place.eq_of_integers_le fun z hz ↦ ?_
  have hz' : eΩ.symm z ∈ (XΩ.toPlace (k := AlgebraicClosure ℚ) (x : XΩ)).integers := by
    rw [Place.mem_integers_iff] at hz ⊢
    simpa [Place.mapEquiv_apply, Place.valuation_map] using hz
  obtain ⟨a, ha⟩ := (XΩ.mem_toPlace_integers_iff_exists_stalk (k := AlgebraicClosure ℚ)
    (x : XΩ) (eΩ.symm z)).mp hz'
  have ha'_ex : ∃ a' : XΩ.presheaf.stalk (g (y : XΩ)),
      algebraMap (XΩ.presheaf.stalk (g (y : XΩ))) XΩ.functionField a' = eΩ.symm z := by
    rw [← hxy]
    exact ⟨a, ha⟩
  obtain ⟨a', ha'⟩ := ha'_ex
  have hmap_z : g.functionFieldMap (eΩ.symm z) ∈
      (XΩ.toPlace (k := AlgebraicClosure ℚ) (y : XΩ)).integers := by
    rw [XΩ.mem_toPlace_integers_iff_exists_stalk (k := AlgebraicClosure ℚ) (y : XΩ)]
    refine ⟨g.stalkMap (y : XΩ) a', ?_⟩
    rw [← g.functionFieldMap_algebraMap_stalk (y : XΩ) a', ha']
  have hval_le : (XΩ.toPlace (k := AlgebraicClosure ℚ) (y : XΩ)).valuation
      (g.functionFieldMap (eΩ.symm z)) ≤ 1 :=
    (Place.mem_integers_iff _).mp hmap_z
  have hfun : eΩ (g.functionFieldMap (eΩ.symm z)) =
      (galoisActionY1FunctionField L h4 σ).symm z := by
    rw [x1FiberAuto_functionFieldMap_eq L ℓ h4 hℓL σ hσZ (eΩ.symm z), AlgEquiv.apply_symm_apply]
  rw [Place.mem_integers_iff, galoisActionPlace, Place.valuation_equivOfRingEquiv,
    ← hfun, Place.mapEquiv_apply, Place.valuation_map, AlgEquiv.symm_apply_apply]
  exact hval_le

variable (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
  [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] [Q.IsMaximal]

/-- Every element `τ ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)` induces a
`ℤ_{(ℓ)}`-automorphism of `LocalRingAt Q` compatible with `τ` on `AlgebraicClosure ℚ` and inducing
the identity on `ResidueFieldAt Q`. -/
private noncomputable def localRingAtEquivOfMemInertia
    {τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ}
    (hτ : τ ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) :
    LocalRingAt Q ≃+* LocalRingAt Q := by
  have hτ_inv : τ⁻¹ ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
    (Q.inertia _).inv_mem hτ
  let τO : 𝓞 (AlgebraicClosure ℚ) ≃+* 𝓞 (AlgebraicClosure ℚ) :=
    NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv
  have hτO_smul : ∀ x : 𝓞 (AlgebraicClosure ℚ), τO x = τ • x := fun _ ↦ Subtype.ext rfl
  have hτO_inv_smul : ∀ x : 𝓞 (AlgebraicClosure ℚ), τO.symm x = τ⁻¹ • x := fun _ ↦ Subtype.ext rfl
  have hcomap : Q.comap τO.toRingHom = Q := by
    ext x
    rw [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hτO_smul]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have h1 := Ideal.mem_inertia.mp hτ_inv (τ • x)
      rw [inv_smul_smul] at h1
      have h2 := Q.add_mem h1 hx
      rwa [sub_add_cancel] at h2
    · have h1 := Ideal.mem_inertia.mp hτ x
      have h2 := Q.add_mem h1 hx
      rwa [sub_add_cancel] at h2
  have hcomap_inv : Q.comap τO.symm.toRingHom = Q := by
    ext x
    rw [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hτO_inv_smul]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have h1 := Ideal.mem_inertia.mp hτ (τ⁻¹ • x)
      rw [smul_inv_smul] at h1
      have h2 := Q.add_mem h1 hx
      rwa [sub_add_cancel] at h2
    · have h1 := Ideal.mem_inertia.mp hτ_inv x
      have h2 := Q.add_mem h1 hx
      rwa [sub_add_cancel] at h2
  let fwd : LocalRingAt Q →+* LocalRingAt Q :=
    Localization.localRingHom Q Q τO.toRingHom hcomap.symm
  let bwd : LocalRingAt Q →+* LocalRingAt Q :=
    Localization.localRingHom Q Q τO.symm.toRingHom hcomap_inv.symm
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · refine IsLocalization.ringHom_ext Q.primeCompl ?_
    ext x
    change fwd (bwd (algebraMap (𝓞 (AlgebraicClosure ℚ)) (LocalRingAt Q) x)) =
      algebraMap (𝓞 (AlgebraicClosure ℚ)) (LocalRingAt Q) x
    simp only [fwd, bwd, Localization.localRingHom_to_map, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, RingEquiv.apply_symm_apply]
  · refine IsLocalization.ringHom_ext Q.primeCompl ?_
    ext x
    change bwd (fwd (algebraMap (𝓞 (AlgebraicClosure ℚ)) (LocalRingAt Q) x)) =
      algebraMap (𝓞 (AlgebraicClosure ℚ)) (LocalRingAt Q) x
    simp only [fwd, bwd, Localization.localRingHom_to_map, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, RingEquiv.symm_apply_apply]

omit [Q.IsMaximal] in
private theorem localRingAtEquivOfMemInertia_algebraMap
    {τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ}
    (hτ : τ ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))
    (x : 𝓞 (AlgebraicClosure ℚ)) :
    localRingAtEquivOfMemInertia Q hτ
        (algebraMap (𝓞 (AlgebraicClosure ℚ)) (LocalRingAt Q) x) =
      algebraMap (𝓞 (AlgebraicClosure ℚ)) (LocalRingAt Q)
        (NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv x) := by
  unfold localRingAtEquivOfMemInertia
  simp only [RingEquiv.ofRingHom_apply, Localization.localRingHom_to_map,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]

omit [Q.IsMaximal] in
private theorem localRingAtEquivOfMemInertia_zLocAt
    {τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ}
    (hτ : τ ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) (r : ZLocAt ℓ) :
    localRingAtEquivOfMemInertia Q hτ (zLocAtToLocalRingAt (ℓ := ℓ) Q r) =
      zLocAtToLocalRingAt (ℓ := ℓ) Q r := by
  have h : (localRingAtEquivOfMemInertia Q hτ).toRingHom.comp (zLocAtToLocalRingAt (ℓ := ℓ) Q) =
      zLocAtToLocalRingAt (ℓ := ℓ) Q :=
    IsLocalization.ringHom_ext (intPrimeIdeal ℓ).primeCompl (by
      ext n
      simp only [eq_intCast])
  exact RingHom.congr_fun h r

omit [Q.IsMaximal] in
private theorem localRingAtEquivOfMemInertia_toAlgClosure
    {τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ}
    (hτ : τ ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) (w : LocalRingAt Q) :
    localRingAtToAlgClosure Q (localRingAtEquivOfMemInertia Q hτ w) =
      τ (localRingAtToAlgClosure Q w) := by
  have h : (localRingAtToAlgClosure Q).comp (localRingAtEquivOfMemInertia Q hτ).toRingHom =
      τ.toRingHom.comp (localRingAtToAlgClosure Q) :=
    IsLocalization.ringHom_ext Q.primeCompl (by
      ext x
      change localRingAtToAlgClosure Q
          (localRingAtEquivOfMemInertia Q hτ
            (algebraMap (𝓞 (AlgebraicClosure ℚ)) (LocalRingAt Q) x)) =
        τ (localRingAtToAlgClosure Q (algebraMap (𝓞 (AlgebraicClosure ℚ)) (LocalRingAt Q) x))
      rw [localRingAtEquivOfMemInertia_algebraMap]
      have h1 : ∀ y : 𝓞 (AlgebraicClosure ℚ),
          localRingAtToAlgClosure Q (algebraMap (𝓞 (AlgebraicClosure ℚ)) (LocalRingAt Q) y) =
            (y : AlgebraicClosure ℚ) := fun y ↦ IsLocalization.lift_eq (M := Q.primeCompl) _ y
      rw [h1, h1]
      rfl)
  exact RingHom.congr_fun h w

private theorem localRingAtEquivOfMemInertia_toResidueFieldAt
    {τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ}
    (hτ : τ ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) (w : LocalRingAt Q) :
    localRingAtToResidueFieldAt Q (localRingAtEquivOfMemInertia Q hτ w) =
      localRingAtToResidueFieldAt Q w := by
  have h : (localRingAtToResidueFieldAt Q).comp (localRingAtEquivOfMemInertia Q hτ).toRingHom =
      localRingAtToResidueFieldAt Q :=
    IsLocalization.ringHom_ext Q.primeCompl (by
      ext x
      change localRingAtToResidueFieldAt Q
          (localRingAtEquivOfMemInertia Q hτ
            (algebraMap (𝓞 (AlgebraicClosure ℚ)) (LocalRingAt Q) x)) =
        localRingAtToResidueFieldAt Q (algebraMap (𝓞 (AlgebraicClosure ℚ)) (LocalRingAt Q) x)
      rw [localRingAtEquivOfMemInertia_algebraMap, localRingAtToResidueFieldAt_algebraMap,
        localRingAtToResidueFieldAt_algebraMap, Ideal.Quotient.eq]
      exact Ideal.mem_inertia.mp hτ x)
  exact RingHom.congr_fun h w

/-- **Inertia invariance of point reduction**: for every `τ ∈ Q.inertia Gal(ℚ̄/ℚ)` and every place
`v` of `Y1FunctionField (AlgebraicClosure ℚ) L`, `redPlace Q (τ • v) = redPlace Q v`. -/
theorem redPlace_galois_of_mem_inertia
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    {τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ}
    (hτ : τ ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))
    (v : Place (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)) :
    redPlace L ℓ h4 hℓL Q (galoisActionPlace L h4 τ v) = redPlace L ℓ h4 hℓL Q v := by
  have hτZ : ∀ r : ZLocAt ℓ, τ (algebraMap (ZLocAt ℓ) (AlgebraicClosure ℚ) r) =
      algebraMap (ZLocAt ℓ) (AlgebraicClosure ℚ) r := by
    have h : τ.toRingHom.comp (algebraMap (ZLocAt ℓ) (AlgebraicClosure ℚ)) =
        algebraMap (ZLocAt ℓ) (AlgebraicClosure ℚ) :=
      IsLocalization.ringHom_ext (intPrimeIdeal ℓ).primeCompl (by ext n; simp)
    exact RingHom.congr_fun h
  let τW := localRingAtEquivOfMemInertia Q hτ
  have hτW_Z : ∀ r : ZLocAt ℓ, τW (algebraMap (ZLocAt ℓ) (LocalRingAt Q) r) =
      algebraMap (ZLocAt ℓ) (LocalRingAt Q) r :=
    localRingAtEquivOfMemInertia_zLocAt ℓ Q hτ
  let fW := (x1FiberAutoOfRingEquiv L ℓ h4 hℓL (LocalRingAt Q) τW hτW_Z).hom
  let fΩ := (x1FiberAutoOfRingEquiv L ℓ h4 hℓL (AlgebraicClosure ℚ) τ.toRingEquiv hτZ).hom
  let t := placeToLocalSection L ℓ h4 hℓL Q v
  let t' : Spec (.of (LocalRingAt Q)) ⟶ X1Fiber L ℓ h4 hℓL (LocalRingAt Q) :=
    Spec.map (CommRingCat.ofHom τW.toRingHom) ≫ t.1 ≫ fW
  have ht' : t' ≫ (X1Fiber L ℓ h4 hℓL (LocalRingAt Q) ↘ Spec (.of (LocalRingAt Q))) =
      𝟙 (Spec (.of (LocalRingAt Q))) := by
    dsimp only [t', fW]
    rw [Category.assoc, Category.assoc, x1FiberAutoOfRingEquiv_hom_over,
      ← Category.assoc t.1, t.2, Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hc : τW.toRingHom.comp τW.symm.toRingHom = RingHom.id _ := by
      ext w; exact τW.apply_symm_apply w
    rw [hc, CommRingCat.ofHom_id, Spec.map_id]
  -- Generic fiber of `t'` is the `τ`-conjugate of `s_v`.
  let sΩ := (sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm v
  have ht'_gen : sectionBaseChange L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ) t' ht' =
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ sΩ.1 ≫ fΩ := by
    refine (isPullback_x1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ)).hom_ext ?_ ?_
    · have ht_gen := placeToLocalSection_generic L ℓ h4 hℓL Q v
      conv_lhs =>
        rw [← x1FiberBaseChange_comp_fst L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ),
          ← Category.assoc, sectionBaseChange_comp_baseChange]
        dsimp only [t', fW]
        rw [Category.assoc, Category.assoc, Category.assoc, x1FiberAutoOfRingEquiv_hom_fst,
          ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      conv_rhs =>
        dsimp only [fΩ]
        rw [Category.assoc, Category.assoc, x1FiberAutoOfRingEquiv_hom_fst, ← ht_gen,
          ← x1FiberBaseChange_comp_fst L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ),
          ← Category.assoc (sectionBaseChange L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ)
            t.1 t.2), sectionBaseChange_comp_baseChange, Category.assoc, ← Category.assoc,
          ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 1; apply congrArg Spec.map; apply CommRingCat.hom_ext; ext w
      exact localRingAtEquivOfMemInertia_toAlgClosure Q hτ w
    · dsimp only [fΩ]
      rw [sectionBaseChange_over, Category.assoc, Category.assoc,
        x1FiberAutoOfRingEquiv_hom_over, ← Category.assoc sΩ.1, sΩ.2, Category.id_comp,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hc : τ.toRingHom.comp τ.toRingEquiv.symm.toRingHom = RingHom.id _ := by
        ext x; exact τ.apply_symm_apply x
      rw [hc, CommRingCat.ofHom_id, Spec.map_id]
  -- Special fiber of `t'` is identical to the special fiber of `t`.
  have ht'_spec : sectionBaseChange L ℓ h4 hℓL (LocalRingAt Q) (ResidueFieldAt Q) t' ht' =
      sectionBaseChange L ℓ h4 hℓL (LocalRingAt Q) (ResidueFieldAt Q) t.1 t.2 := by
    refine (isPullback_x1Fiber L ℓ h4 hℓL (ResidueFieldAt Q)).hom_ext ?_ ?_
    · conv_lhs =>
        rw [← x1FiberBaseChange_comp_fst L ℓ h4 hℓL (LocalRingAt Q) (ResidueFieldAt Q),
          ← Category.assoc, sectionBaseChange_comp_baseChange]
        dsimp only [t', fW]
        rw [Category.assoc, Category.assoc, Category.assoc, x1FiberAutoOfRingEquiv_hom_fst,
          ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      conv_rhs =>
        rw [← x1FiberBaseChange_comp_fst L ℓ h4 hℓL (LocalRingAt Q) (ResidueFieldAt Q),
          ← Category.assoc, sectionBaseChange_comp_baseChange, Category.assoc]
      congr 1; apply congrArg Spec.map; apply CommRingCat.hom_ext; ext w
      exact localRingAtEquivOfMemInertia_toResidueFieldAt Q hτ w
    · rw [sectionBaseChange_over, sectionBaseChange_over]
  have hspec := redPlace_of_localSection L ℓ h4 hℓL Q t' ht'
  have hgen_place : sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)
        ⟨sectionBaseChange L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ) t' ht',
          sectionBaseChange_over L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ) t' ht'⟩ =
      galoisActionPlace L h4 τ v := by
    have hconj := sectionEquivY1Place_conj_auto L ℓ h4 hℓL τ hτZ sΩ.1 sΩ.2
    have hsub : (⟨sectionBaseChange L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ) t' ht',
        sectionBaseChange_over L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ) t' ht'⟩ :
        {s : Spec (.of (AlgebraicClosure ℚ)) ⟶ X1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ) //
          s ≫ (X1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ) ↘ Spec (.of (AlgebraicClosure ℚ))) = 𝟙 _}) =
        ⟨Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ sΩ.1 ≫ fΩ, by
          dsimp only [fΩ]
          rw [Category.assoc, Category.assoc, x1FiberAutoOfRingEquiv_hom_over,
            ← Category.assoc sΩ.1, sΩ.2, Category.id_comp, ← Spec.map_comp,
            ← CommRingCat.ofHom_comp]
          have hc : τ.toRingHom.comp τ.toRingEquiv.symm.toRingHom = RingHom.id _ := by
            ext x; exact τ.apply_symm_apply x
          rw [hc, CommRingCat.ofHom_id, Spec.map_id]⟩ :=
      Subtype.ext ht'_gen
    rw [hsub]
    dsimp only [fΩ] at hconj ⊢
    rw [hconj]
    have hη : (⟨sΩ.1, sΩ.2⟩ :
        {s : Spec (.of (AlgebraicClosure ℚ)) ⟶ X1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ) //
          s ≫ (X1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ) ↘ Spec (.of (AlgebraicClosure ℚ))) = 𝟙 _}) =
        sΩ := rfl
    rw [hη, Equiv.apply_symm_apply]
  have horig := redPlace_of_localSection L ℓ h4 hℓL Q t.1 t.2
  have hsub_orig : (⟨sectionBaseChange L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ) t.1 t.2,
      sectionBaseChange_over L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ) t.1 t.2⟩ :
      {s : Spec (.of (AlgebraicClosure ℚ)) ⟶ X1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ) //
        s ≫ (X1Fiber L ℓ h4 hℓL (AlgebraicClosure ℚ) ↘ Spec (.of (AlgebraicClosure ℚ))) = 𝟙 _}) =
      sΩ := Subtype.ext (placeToLocalSection_generic L ℓ h4 hℓL Q v)
  rw [hsub_orig, Equiv.apply_symm_apply] at horig
  rw [hgen_place] at hspec
  rw [hspec, horig]
  congr 1
  exact Subtype.ext ht'_spec

/-- **Inertia invariance of divisor reduction**: `redDivisor Q (τ • D) = redDivisor Q D` for all
`τ ∈ Q.inertia Gal(ℚ̄/ℚ)`. -/
theorem redDivisor_galois_of_mem_inertia
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    {τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ}
    (hτ : τ ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))
    (D : Divisor (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)) :
    redDivisor L ℓ h4 hℓL Q (Finsupp.domCongr (galoisActionPlace L h4 τ) D) =
      redDivisor L ℓ h4 hℓL Q D := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D₁ D₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single v a =>
    have hof : ∀ w : Place (AlgebraicClosure ℚ)
        (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L),
        WeilDivisor.ofPoint w = Finsupp.single w (1 : ℤ) := fun w ↦
      Finsupp.ext fun u ↦ by
        rw [Finsupp.single_apply]
        change WeilDivisor.coeff (WeilDivisor.ofPoint w) u = _
        split_ifs with h
        · subst h; exact WeilDivisor.coeff_ofPoint_self w
        · exact WeilDivisor.coeff_ofPoint_of_ne (Ne.symm h)
    have h1 : Finsupp.single v a = a • WeilDivisor.ofPoint v := by
      rw [hof v, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    rw [Finsupp.domCongr_apply, hof v, Finsupp.equivMapDomain_single,
      ← hof (galoisActionPlace L h4 τ v), ← hof v, redDivisor_ofPoint, redDivisor_ofPoint,
      redPlace_galois_of_mem_inertia L ℓ h4 hℓL Q hτ v]

/-- **Inertia invariance of `redPicZero Q`**: for every `τ ∈ Q.inertia Gal(ℚ̄/ℚ)` and
`c ∈ Pic⁰(Y₁(L)_{ℚ̄})`, `redPicZero Q (τ • c) = redPicZero Q c`. -/
theorem redPicZero_galois_of_mem_inertia
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (hF : TauCeti.IsFunctionField (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (hFk : TauCeti.IsFunctionField (ResidueFieldAt Q)
      (ModularCurveReduction.Y1FunctionField (ResidueFieldAt Q) L))
    {τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ}
    (hτ : τ ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))
    (c : (Divisor.degreeClass hF).ker) :
    redPicZero L ℓ h4 hℓL Q hF hFk (Multiplicative.toAdd (galoisActionPicZero L h4 hF τ) c) =
      redPicZero L ℓ h4 hℓL Q hF hFk c := by
  obtain ⟨D, hD⟩ := (Place.orderSystem hF).divisorClass_surjective c.1
  apply Subtype.ext
  calc (redPicZero L ℓ h4 hℓL Q hF hFk
        (Multiplicative.toAdd (galoisActionPicZero L h4 hF τ) c) :
        (Place.orderSystem hFk).ClassGroup)
      = redClassGroup L ℓ h4 hℓL Q hF hFk
          (Multiplicative.toAdd (galoisActionPicZero L h4 hF τ) c).1 :=
        coe_redPicZero_apply L ℓ h4 hℓL Q hF hFk _
    _ = redClassGroup L ℓ h4 hℓL Q hF hFk
          (Divisor.classGroupEquivOfRingEquiv τ.toRingEquiv
            (galoisActionY1FunctionField L h4 τ) (galoisActionY1FunctionField_const L h4 τ)
            hF hF ((Place.orderSystem hF).divisorClass D)) :=
        congrArg (redClassGroup L ℓ h4 hℓL Q hF hFk)
          ((coe_galoisActionPicZero_apply L h4 hF τ c).trans (congrArg _ hD.symm))
    _ = (Place.orderSystem hFk).divisorClass
          (redDivisor L ℓ h4 hℓL Q (Finsupp.domCongr (galoisActionPlace L h4 τ) D)) :=
        (congrArg (redClassGroup L ℓ h4 hℓL Q hF hFk)
          (Divisor.classGroupEquivOfRingEquiv_divisorClass _ _ _ hF hF D)).trans
          (redClassGroup_divisorClass L ℓ h4 hℓL Q hF hFk _)
    _ = (Place.orderSystem hFk).divisorClass (redDivisor L ℓ h4 hℓL Q D) :=
        congrArg (Place.orderSystem hFk).divisorClass
          (redDivisor_galois_of_mem_inertia L ℓ h4 hℓL Q hτ D)
    _ = redClassGroup L ℓ h4 hℓL Q hF hFk c.1 :=
        (redClassGroup_divisorClass L ℓ h4 hℓL Q hF hFk D).symm.trans
          (congrArg (redClassGroup L ℓ h4 hℓL Q hF hFk) hD)
    _ = (redPicZero L ℓ h4 hℓL Q hF hFk c : (Place.orderSystem hFk).ClassGroup) :=
        (coe_redPicZero_apply L ℓ h4 hℓL Q hF hFk c).symm

include hℓL in
/-- **Pointwise inertia triviality on prime-to-`ℓ` torsion**: every `τ ∈ Q.inertia Gal(ℚ̄/ℚ)` fixes
every `n`-torsion element of `Pic⁰(Y₁(L)_{ℚ̄})` whenever `¬ ℓ ∣ n`. -/
theorem galoisActionPicZero_eq_self_of_mem_inertia_of_torsion
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (hF : TauCeti.IsFunctionField (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (hFk : TauCeti.IsFunctionField (ResidueFieldAt Q)
      (ModularCurveReduction.Y1FunctionField (ResidueFieldAt Q) L))
    {τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ}
    (hτ : τ ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))
    {n : ℕ} (hℓn : ¬ ℓ ∣ n)
    (c : (Divisor.degreeClass hF).ker) (hcn : n • c = 0) :
    Multiplicative.toAdd (galoisActionPicZero L h4 hF τ) c = c := by
  apply sub_eq_zero.mp
  refine redPicZero_torsion_injective L ℓ h4 hℓL Q hF hFk hℓn
    (Multiplicative.toAdd (galoisActionPicZero L h4 hF τ) c - c) ?_ ?_
  · exact addAut_nsmul_sub_eq_zero (Multiplicative.toAdd (galoisActionPicZero L h4 hF τ)) hcn
  · exact (addMonoidHom_map_sub (redPicZero L ℓ h4 hℓL Q hF hFk) _ c).trans
      (sub_eq_zero.mpr (redPicZero_galois_of_mem_inertia L ℓ h4 hℓL Q hF hFk hτ c))

/-- **Good-reduction inertia triviality (`I_Q = 1` on `Pic⁰(X₁(L))[p^s]`)**: for every level
`L ≥ 4`, natural number `p`, exponent `s : ℕ`, prime `ℓ` with `¬ ℓ ∣ L * p`, and maximal prime
`Q ∣ (ℓ)` in `𝓞 (AlgebraicClosure ℚ)`, the inertia subgroup `Q.inertia Gal(ℚ̄/ℚ)` acts trivially on
`Pic⁰(Y₁(L)_{ℚ̄})[p^s]`. -/
theorem inertia_le_ker_galoisActionPicZeroTorsion
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (hF : TauCeti.IsFunctionField (AlgebraicClosure ℚ)
      (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L))
    (hFk : TauCeti.IsFunctionField (ResidueFieldAt Q)
      (ModularCurveReduction.Y1FunctionField (ResidueFieldAt Q) L))
    (p s : ℕ) (hℓLp : ¬ ℓ ∣ L * p) :
    Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤
      (galoisActionPicZeroTorsion L h4 hF (p ^ s : ℤ)).ker := by
  have hℓL' : ¬ ℓ ∣ L := fun hdvd ↦ hℓLp (dvd_mul_of_dvd_left hdvd p)
  have hℓp : ¬ ℓ ∣ p := fun hdvd ↦ hℓLp (dvd_mul_of_dvd_right hdvd L)
  have hℓps : ¬ ℓ ∣ p ^ s := fun hdvd ↦ hℓp ((Fact.out : ℓ.Prime).dvd_of_dvd_pow hdvd)
  intro τ hτ
  refine addAutTorsionRestriction_mem_ker_of_forall (galoisActionPicZero L h4 hF) (p ^ s : ℤ)
    fun x ↦ ?_
  have hxs : p ^ s • x.1 = 0 := by
    rw [← natCast_zsmul, Nat.cast_pow]
    exact x.2
  exact galoisActionPicZero_eq_self_of_mem_inertia_of_torsion L ℓ h4 hℓL' Q hF hFk hτ hℓps x.1 hxs

end InertiaTriviality

end PaperLib.GaloisRepresentation.ModularNewform.ModularInertiaTriviality
