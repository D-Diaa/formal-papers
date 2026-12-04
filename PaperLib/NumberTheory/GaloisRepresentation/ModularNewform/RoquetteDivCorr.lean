module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.DeuringReduction

import TauCeti.FieldTheory.FunctionField.Consequences.Nonspecial
import TauCeti.FieldTheory.FunctionField.Place.Existence

/-!
# Divisorial Correspondences, Faithfulness, Transpose, and Ring Structure

Over an algebraically closed constant field `Ω` and one-variable algebraic function fields
`M / Ω`, `F / Ω`, `L / Ω`, this module develops the Weil–Deuring–Roquette divisorial
correspondence group, faithfulness, transpose, span constructors, and correspondence ring:

1. `DivCorrHom hM hF` and `DivCorr hF`: divisorial correspondence classes modulo principal and
   constant divisors, the `Pic⁰` homomorphism `toPicZeroHom`, and faithfulness
   `toPicZeroHom_injective`.
2. Involutive transpose `transpose : DivCorrHom hM hF →+ DivCorrHom hF hM`.
3. Finite correspondence spans `spanPlace`, `spanDiv`, `spanCorr` with `toPicZeroHom_spanCorr` and
   `transpose_spanCorr`.
4. Explicit correspondence composition `compDivPrime`, `compCorr`, and the `Ring` structure on
   `DivCorr hF`.

## References
* M. Deuring, *Arithmetische Theorie der Korrespondenzen algebraischer Funktionenkörper I*,
  J. Reine Angew. Math. **177** (1937), 161–191.
* P. Roquette, *Arithmetischer Beweis der Riemannschen Vermutung in Kongruenzfunktionenkörpern
  beliebigen Geschlechts*, J. Reine Angew. Math. **191** (1953), 199–252.
* A. Weil, *Sur les courbes algébriques et les variétés qui s'en déduisent*, Actualités Sci. Ind.
  **1041**, Hermann, Paris (1948).
-/

public section

open TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators IntermediateField TensorProduct

namespace PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity

universe u

/-! ### 1. Divisorial Correspondences, `Pic⁰` Action, Faithfulness, and Transpose -/

section DivCorrCore

variable {Ω M F L : Type u} [Field Ω] [IsAlgClosed Ω] [Field M] [Field F] [Field L]
  [Algebra Ω M] [Algebra Ω F] [Algebra Ω L]

/-- Subgroup of trivial correspondence divisors on `DoubleField Ω M F / M`. -/
@[expose] noncomputable def trivialDivSubgroup (_hM : IsFunctionField Ω M)
    (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)] :
    AddSubgroup (Divisor M (DoubleField Ω M F)) :=
  (Place.orderSystem (isFunctionField_doubleField (K := M) hF)).principalSubgroup ⊔
    (constConorm M hF).range

theorem mem_trivialDivSubgroup_iff (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (D : Divisor M (DoubleField Ω M F)) :
    D ∈ trivialDivSubgroup hM hF ↔
      ∃ (u : (DoubleField Ω M F)ˣ) (C : Divisor Ω F),
        D = Divisor.principal (isFunctionField_doubleField (K := M) hF) u + constConorm M hF C := by
  rw [trivialDivSubgroup, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨D₁, hD₁, D₂, hD₂, rfl⟩
    obtain ⟨u, rfl⟩ := (Divisor.mem_principalSubgroup_iff _).mp hD₁
    obtain ⟨C, rfl⟩ := hD₂
    exact ⟨u, C, rfl⟩
  · rintro ⟨u, C, rfl⟩
    exact ⟨_, (Divisor.mem_principalSubgroup_iff _).mpr ⟨u, rfl⟩, _, ⟨C, rfl⟩, rfl⟩

/-- Divisorial correspondence classes from `M / Ω` to `F / Ω`. -/
@[expose] def DivCorrHom (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] : Type u :=
  Divisor M (DoubleField Ω M F) ⧸ trivialDivSubgroup hM hF

noncomputable instance instAddCommGroupDivCorrHom (hM : IsFunctionField Ω M)
    (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)] : AddCommGroup (DivCorrHom hM hF) :=
  inferInstanceAs (AddCommGroup (Divisor M (DoubleField Ω M F) ⧸ trivialDivSubgroup hM hF))

/-- Divisorial correspondence endomorphism group `DivCorr hF := DivCorrHom hF hF`. -/
abbrev DivCorr (hF : IsFunctionField Ω F) [IsDomain (F ⊗[Ω] F)] : Type u := DivCorrHom hF hF

/-- Canonical quotient map `Divisor M (DoubleField Ω M F) →+ DivCorrHom hM hF`. -/
@[expose] noncomputable def mkDivCorr (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] : Divisor M (DoubleField Ω M F) →+ DivCorrHom hM hF :=
  QuotientAddGroup.mk' (trivialDivSubgroup hM hF)

theorem mkDivCorr_surjective (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] : Function.Surjective (mkDivCorr hM hF) :=
  QuotientAddGroup.mk'_surjective _

theorem mkDivCorr_eq_zero_iff (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (D : Divisor M (DoubleField Ω M F)) :
    mkDivCorr hM hF D = 0 ↔ D ∈ trivialDivSubgroup hM hF := QuotientAddGroup.eq_zero_iff D

@[simp]
theorem mkDivCorr_principal (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (z : (DoubleField Ω M F)ˣ) :
    mkDivCorr hM hF (Divisor.principal (isFunctionField_doubleField (K := M) hF) z) = 0 :=
  (mkDivCorr_eq_zero_iff hM hF _).mpr <|
    AddSubgroup.mem_sup_left ((Divisor.mem_principalSubgroup_iff _).mpr ⟨z, rfl⟩)

@[simp]
theorem mkDivCorr_constConorm (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (C : Divisor Ω F) : mkDivCorr hM hF (constConorm M hF C) = 0 :=
  (mkDivCorr_eq_zero_iff hM hF _).mpr (AddSubgroup.mem_sup_right ⟨C, rfl⟩)

@[simp]
theorem mkDivCorr_nonConstPart (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (D : Divisor M (DoubleField Ω M F)) :
    mkDivCorr hM hF (nonConstPart (M := M) hF D) = mkDivCorr hM hF D := by
  change mkDivCorr hM hF (D - constConorm M hF (constPart hF D)) = _
  rw [map_sub, mkDivCorr_constConorm, sub_zero]

omit [IsAlgClosed Ω] in
theorem picZero_hom_ext {hM : IsFunctionField Ω M} {hF : IsFunctionField Ω F}
    {f g : PicZero hM →+ PicZero hF}
    (h : ∀ (A : Divisor Ω M) (hA : Divisor.degree A = 0),
      (f ⟨(Place.orderSystem hM).divisorClass A, by
          rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hA]⟩ :
        (Place.orderSystem hF).ClassGroup) =
      (g ⟨(Place.orderSystem hM).divisorClass A, by
          rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hA]⟩ :
        (Place.orderSystem hF).ClassGroup)) : f = g := by
  refine AddMonoidHom.ext fun ⟨c, hc⟩ ↦ Subtype.ext ?_
  obtain ⟨A, rfl⟩ := (Place.orderSystem hM).divisorClass_surjective c
  exact h A (by rwa [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass] at hc)

private noncomputable def divToClassGroup (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (D : Divisor M (DoubleField Ω M F)) :
    (Place.orderSystem hM).ClassGroup →+ (Place.orderSystem hF).ClassGroup :=
  QuotientAddGroup.lift (Place.orderSystem hM).principalSubgroup
    ((Place.orderSystem hF).divisorClass.comp (divAction hM hF D)) fun A hA ↦ by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, Divisor.divisorClass_eq_zero_iff]
      obtain ⟨f, rfl⟩ := (Divisor.mem_principalSubgroup_iff hM).mp hA
      exact divAction_principal_left hM hF D f

private theorem divToClassGroup_mk (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (D : Divisor M (DoubleField Ω M F)) (A : Divisor Ω M) :
    divToClassGroup hM hF D ((Place.orderSystem hM).divisorClass A) =
      (Place.orderSystem hF).divisorClass (divAction hM hF D A) := by
  rw [WeilDivisor.OrderSystem.divisorClass_eq_mk', divToClassGroup]
  exact QuotientAddGroup.lift_mk' _ _ A

/-- Action of a correspondence divisor on degree-zero Picard groups `Pic⁰(M/Ω) →+ Pic⁰(F/Ω)`. -/
noncomputable def divToPicZeroHom (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] : Divisor M (DoubleField Ω M F) →+ (PicZero hM →+ PicZero hF) where
  toFun D :=
    { toFun := fun c ↦ ⟨divToClassGroup hM hF D c.1, by
        obtain ⟨A, hA⟩ := (Place.orderSystem hM).divisorClass_surjective c.1
        have hdeg : Divisor.degree A = 0 := by
          have hc := c.2; rwa [AddMonoidHom.mem_ker, ← hA, Divisor.degreeClass_divisorClass] at hc
        rw [AddMonoidHom.mem_ker, ← hA, divToClassGroup_mk, Divisor.degreeClass_divisorClass,
          degree_divAction, hdeg, mul_zero]⟩
      map_zero' := Subtype.ext (map_zero (divToClassGroup hM hF D))
      map_add' := fun _ _ ↦ Subtype.ext (map_add (divToClassGroup hM hF D) _ _) }
  map_zero' := picZero_hom_ext fun _ _ ↦ by
    change divToClassGroup hM hF 0 _ = 0
    rw [divToClassGroup_mk, map_zero, AddMonoidHom.zero_apply, map_zero]
  map_add' D₁ D₂ := picZero_hom_ext fun _ _ ↦ by
    change divToClassGroup hM hF (D₁ + D₂) _ =
      divToClassGroup hM hF D₁ _ + divToClassGroup hM hF D₂ _
    rw [divToClassGroup_mk, divToClassGroup_mk, divToClassGroup_mk, map_add,
      AddMonoidHom.add_apply, map_add]

theorem coe_divToPicZeroHom_mk (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] (D : Divisor M (DoubleField Ω M F)) (A : Divisor Ω M)
    (hA : Divisor.degree A = 0) :
    (divToPicZeroHom hM hF D ⟨(Place.orderSystem hM).divisorClass A, by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hA]⟩ :
      (Place.orderSystem hF).ClassGroup) =
      (Place.orderSystem hF).divisorClass (divAction hM hF D A) := divToClassGroup_mk hM hF D A

theorem divToPicZeroHom_eq_zero_of_mem_trivial (hM : IsFunctionField Ω M)
    (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)]
    {D : Divisor M (DoubleField Ω M F)} (hD : D ∈ trivialDivSubgroup hM hF) :
    divToPicZeroHom hM hF D = 0 := by
  refine (sup_le ?_ ?_ : trivialDivSubgroup hM hF ≤ (divToPicZeroHom hM hF).ker) hD
  · intro D' hD'; obtain ⟨z, rfl⟩ := (Divisor.mem_principalSubgroup_iff _).mp hD'
    refine picZero_hom_ext fun A hdeg ↦ ?_
    rw [coe_divToPicZeroHom_mk hM hF _ A hdeg, AddMonoidHom.zero_apply, ZeroMemClass.coe_zero,
      Divisor.divisorClass_eq_zero_iff]; exact divAction_principal_right hM hF z A
  · rintro _ ⟨C, rfl⟩; refine picZero_hom_ext fun A hdeg ↦ ?_
    rw [coe_divToPicZeroHom_mk hM hF _ A hdeg, AddMonoidHom.zero_apply, ZeroMemClass.coe_zero,
      divAction_constConorm, hdeg, zero_zsmul, map_zero]

/-- Canonical homomorphism `DivCorrHom hM hF →+ (PicZero hM →+ PicZero hF)`. -/
noncomputable def toPicZeroHom (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] :
    DivCorrHom hM hF →+ (PicZero hM →+ PicZero hF) :=
  QuotientAddGroup.lift (trivialDivSubgroup hM hF) (divToPicZeroHom hM hF)
    (fun _ hD ↦ divToPicZeroHom_eq_zero_of_mem_trivial hM hF hD)

@[simp]
theorem toPicZeroHom_mkDivCorr (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] (D : Divisor M (DoubleField Ω M F)) :
    toPicZeroHom hM hF (mkDivCorr hM hF D) = divToPicZeroHom hM hF D :=
  QuotientAddGroup.lift_mk' _ _ D

/-- An effective divisor linearly equivalent to an effective divisor `B` of dimension `1` equals
`B`. -/
theorem eq_of_nonneg_of_principal_add_of_dim_eq_one {K E : Type*} [Field K] [Field E] [Algebra K E]
    (hE : IsFunctionField K E) {B A : Divisor K E} (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hdim : B.dim = 1) {u : Eˣ} (hEq : A = B + Divisor.principal hE u) : A = B := by
  have _ := finiteDimensional_riemannRochSpace hE B
  have h1 : (1 : E) ∈ riemannRochSpace B :=
    (mem_riemannRochSpace_iff_neg_le_ord one_ne_zero).mpr fun P ↦ by
      rw [P.ord_one]; have := WeilDivisor.coeff_nonneg hB P; omega
  have hu : (u : E) ∈ riemannRochSpace B :=
    (mem_riemannRochSpace_iff_neg_le_ord u.ne_zero).mpr fun P ↦ by
      have := WeilDivisor.coeff_nonneg hA P
      rw [hEq, WeilDivisor.coeff_add, Divisor.coeff_principal] at this; omega
  have hspan : Submodule.span K ({⟨(1 : E), h1⟩} : Set (riemannRochSpace B)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_span_singleton (show (⟨(1 : E), h1⟩ : riemannRochSpace B) ≠ 0 from
        fun h ↦ one_ne_zero (congrArg Subtype.val h)), ← Divisor.dim_def, hdim]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (show (⟨(u : E), hu⟩ : riemannRochSpace B) ∈ _ from hspan.symm ▸ Submodule.mem_top)
  have huc : (u : E) = algebraMap K E c := by
    have hval := congrArg Subtype.val hc
    rw [Submodule.coe_smul, Algebra.smul_def, mul_one] at hval
    exact hval.symm
  rw [hEq, show Divisor.principal hE u = 0 from WeilDivisor.ext fun P ↦ by
    rw [Divisor.coeff_principal, WeilDivisor.coeff_zero, huc, P.ord_algebraMap c], add_zero]

/-- Place restriction along an `Ω`-algebra homomorphism between function fields. -/
@[expose] noncomputable def placeRestrictAlgHom {K₁ K₂ : Type u} [Field K₁] [Field K₂]
    [Algebra Ω K₁] [Algebra Ω K₂] (h₁ : IsFunctionField Ω K₁) (h₂ : IsFunctionField Ω K₂)
    (ι : K₁ →ₐ[Ω] K₂) (w : Place Ω K₂) : Place Ω K₁ :=
  let _ := ι.toRingHom.toAlgebra
  have _ : IsScalarTower Ω K₁ K₂ := IsScalarTower.of_algebraMap_eq fun c ↦ (ι.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField h₁ h₂ ι
  w.restrict Ω K₁

/-- If an effective divisor `D` on `DoubleField Ω M F` has uniformly bounded specializations
`specDiv P D ≤ B`, then `D` vanishes at every non-constant place. -/
theorem coeff_eq_zero_of_nonneg_of_specDiv_le (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] {D : Divisor M (DoubleField Ω M F)} (hD : 0 ≤ D)
    {B : Divisor Ω F} (hB : ∀ P : Place Ω M, specDiv hM hF P D ≤ B)
    (v : NonConstPlace Ω M F) : D.coeff v.1 = 0 := by
  by_contra hv0
  have hvpos : 1 ≤ D.coeff v.1 := by have := WeilDivisor.coeff_nonneg hD v.1; omega
  let E := PrimeCorrField v; have hE := PrimeCorrField.isFunctionField v hM hF
  have hmemB : ∀ P : Place Ω M, ∃ w : Place Ω E,
      placeRestrictAlgHom hM hE (PrimeCorrField.leftHom v) w = P ∧
      placeRestrictAlgHom hF hE (PrimeCorrField.rightHom v) w ∈ B.support := by
    let _ := (PrimeCorrField.leftHom v).toRingHom.toAlgebra
    have _ : IsScalarTower Ω M E :=
      IsScalarTower.of_algebraMap_eq fun c ↦ ((PrimeCorrField.leftHom v).commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hM hE (PrimeCorrField.leftHom v)
    intro P
    obtain ⟨w, hwP⟩ := Place.restrict_surjective_of_finiteDimensional (k := Ω) (k' := Ω) hM hE P
    dsimp only at hwP; refine ⟨w, hwP, ?_⟩
    have hle_D : WeilDivisor.ofPoint v.1 ≤ D := WeilDivisor.le_iff.mpr fun u ↦ by
      rcases eq_or_ne u v.1 with rfl | hne
      · rwa [WeilDivisor.coeff_ofPoint_self]
      · rw [WeilDivisor.coeff_ofPoint_of_ne hne]; exact WeilDivisor.coeff_nonneg hD u
    have hsp_le : specDivPrime hM hF v (WeilDivisor.ofPoint P) ≤ B := by
      have h1 : specDiv hM hF P (WeilDivisor.ofPoint v.1) ≤ specDiv hM hF P D := by
        have := specDiv_nonneg hM hF P (sub_nonneg.mpr hle_D); rwa [map_sub, sub_nonneg] at this
      rw [specDiv_ofPoint_nonConst] at h1; exact h1.trans (hB P)
    have hcon : WeilDivisor.ofPoint w ≤
        algConormDiv hM hE (PrimeCorrField.leftHom v) (WeilDivisor.ofPoint P) :=
      WeilDivisor.le_iff.mpr fun w' ↦ by
        rcases eq_or_ne w w' with rfl | hne
        · rw [WeilDivisor.coeff_ofPoint_self]
          change 1 ≤ (Divisor.conorm Ω E (WeilDivisor.ofPoint P)).coeff w
          rw [Divisor.coeff_conorm, hwP, WeilDivisor.coeff_ofPoint_self, mul_one]
          exact_mod_cast Place.ramificationIdx_pos M w
        · rw [WeilDivisor.coeff_ofPoint_of_ne hne.symm]
          exact WeilDivisor.coeff_nonneg
            (algConormDiv_nonneg hM hE _ (WeilDivisor.ofPoint_nonneg P)) w'
    let _ := (PrimeCorrField.rightHom v).toRingHom.toAlgebra
    have _ : IsScalarTower Ω F E :=
      IsScalarTower.of_algebraMap_eq fun c ↦ ((PrimeCorrField.rightHom v).commutes c).symm
    have _ := finiteDimensional_of_isFunctionField hF hE (PrimeCorrField.rightHom v)
    let Q := Place.restrict Ω F w
    have h1 := WeilDivisor.coeff_le_coeff (Divisor.norm_mono (k := Ω) (F := F) (F' := E) hcon) Q
    change (Divisor.norm F (WeilDivisor.ofPoint w)).coeff Q ≤
      (specDivPrime hM hF v (WeilDivisor.ofPoint P)).coeff Q at h1
    rw [Divisor.norm_ofPoint, relativeDegree_eq_one_of_isAlgClosed hF hE w, Nat.cast_one,
      one_zsmul, WeilDivisor.coeff_ofPoint_self] at h1
    have hBQ : 1 ≤ B.coeff Q := h1.trans (WeilDivisor.coeff_le_coeff hsp_le Q)
    rw [WeilDivisor.mem_support_iff]; change B.coeff Q ≠ 0; omega
  let _ := (PrimeCorrField.rightHom v).toRingHom.toAlgebra
  have _ : IsScalarTower Ω F E :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((PrimeCorrField.rightHom v).commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hF hE (PrimeCorrField.rightHom v)
  have hfin := B.support.finite_toSet.biUnion fun Q _ ↦
    Place.finite_setOf_restrict_eq (k' := Ω) (F' := E) Ω F Q
  have _ := Place.infinite hM; choose w hwL hwR using hmemB
  have hwinj : Function.Injective w := fun P₁ P₂ h ↦ by rw [← hwL P₁, ← hwL P₂, h]
  exact (Set.infinite_range_of_injective hwinj) <|
    hfin.subset <| by rintro _ ⟨P, rfl⟩; exact Set.mem_biUnion (hwR P) rfl

/-- **Faithfulness of `toPicZeroHom`** (Roquette 1953): a divisorial correspondence acting
trivially on `Pic⁰(M/Ω) → Pic⁰(F/Ω)` is zero in `DivCorrHom hM hF`. -/
theorem toPicZeroHom_injective (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] : Function.Injective (toPicZeroHom hM hF) := by
  classical
  rw [injective_iff_map_eq_zero]; intro ξ hξ
  obtain ⟨D, rfl⟩ := mkDivCorr_surjective hM hF ξ
  rw [toPicZeroHom_mkDivCorr] at hξ; rw [mkDivCorr_eq_zero_iff]
  have _ := Place.infinite hM; have _ := Place.infinite hF; obtain ⟨P₀⟩ := Place.nonempty hM
  let D₀ : Divisor M (DoubleField Ω M F) := D - constConorm M hF (specDiv hM hF P₀ D)
  have hD₀_deg : Divisor.degree D₀ = 0 := by simp [D₀, degree_specDiv]
  have hD₀_princ : ∀ P : Place Ω M, ∃ u : Fˣ, specDiv hM hF P D₀ = Divisor.principal hF u := by
    intro P
    have hdeg0 : Divisor.degree (WeilDivisor.ofPoint P - WeilDivisor.ofPoint P₀) = 0 := by
      simp [place_degree_eq_one hM P, place_degree_eq_one hM P₀]
    have h0 := congrArg (fun f : PicZero hM →+ PicZero hF ↦
      (f ⟨(Place.orderSystem hM).divisorClass (WeilDivisor.ofPoint P - WeilDivisor.ofPoint P₀), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hdeg0]⟩ :
        (Place.orderSystem hF).ClassGroup)) hξ
    rw [coe_divToPicZeroHom_mk hM hF D _ hdeg0, AddMonoidHom.zero_apply, ZeroMemClass.coe_zero,
      map_sub, divAction_ofPoint, divAction_ofPoint, Divisor.divisorClass_eq_zero_iff] at h0
    obtain ⟨u, hu⟩ := h0; exact ⟨u, by simpa [D₀] using hu.symm⟩
  obtain ⟨B, hB0, _, hBdeg, hBdim, _⟩ := Divisor.exists_degree_eq_genus_dim_eq_one hF
    isIntegrallyClosedIn_of_isAlgClosed (T := Set.univ) (fun P _ ↦ place_degree_eq_one hF P)
    (by rw [Set.Infinite.encard_eq Set.infinite_univ]; exact le_top)
  let hE := isFunctionField_doubleField (K := M) hF
  have hdim_pos : 1 ≤ (D₀ + constConorm M hF B).dim := by
    have hRR := Divisor.degree_add_one_sub_genus_le_dim hE (D₀ + constConorm M hF B)
    rw [Divisor.degree_add, hD₀_deg, zero_add, degree_constConorm, hBdeg,
      genus_doubleField hF] at hRR; omega
  obtain ⟨z, hz_mem, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hE _).mp hdim_pos)
  let zu : (DoubleField Ω M F)ˣ := Units.mk0 z hz0
  let D' : Divisor M (DoubleField Ω M F) := D₀ + constConorm M hF B + Divisor.principal hE zu
  have hD'0 : 0 ≤ D' := WeilDivisor.le_iff.mpr fun v ↦ by
    have h1 := (mem_riemannRochSpace_iff_neg_le_ord hz0).mp hz_mem v
    rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_add, Divisor.coeff_principal,
      Units.val_mk0]; omega
  have hspec_eq : ∀ P : Place Ω M, specDiv hM hF P D' = B := fun P ↦ by
    obtain ⟨u₁, hu₁⟩ := hD₀_princ P; obtain ⟨u₂, hu₂⟩ := specDiv_principal_exists hM hF P z hz0
    refine eq_of_nonneg_of_principal_add_of_dim_eq_one hF hB0 (specDiv_nonneg hM hF P hD'0) hBdim
      (u := u₁ * u₂) ?_
    rw [Divisor.principal_mul]; simp only [D', map_add, specDiv_constConorm, hu₁]
    rw [show specDiv hM hF P (Divisor.principal hE zu) = Divisor.principal hF u₂ from hu₂]; abel
  have hD'_eq : D' = constConorm M hF B := by
    have hD'_nc := coeff_eq_zero_of_nonneg_of_specDiv_le hM hF hD'0 (fun P ↦ (hspec_eq P).le)
    have hD'_const : D' = constConorm M hF (constPart hF D') := by
      conv_lhs => rw [← constConorm_constPart_add_nonConstPart hF D']
      rw [show nonConstPart (M := M) hF D' = 0 from WeilDivisor.ext fun v ↦ by
        by_cases hv : v ∈ Set.range (constPlace M hF)
        · rcases hv with ⟨Q, rfl⟩; simp
        · exact (coeff_nonConstPart_nonConst hF D' ⟨v, (mem_nonConstPlace_iff hF v).mpr hv⟩).trans
            (hD'_nc _), add_zero]
    rw [hD'_const, show constPart (M := M) hF D' = B by
      have h1 := hspec_eq P₀; rwa [hD'_const, specDiv_constConorm] at h1]
  have hD₀_eq : D₀ = Divisor.principal hE zu⁻¹ := by
    rw [Divisor.principal_inv]; refine eq_neg_of_add_eq_zero_left
      (add_right_cancel (b := constConorm M hF B) ?_)
    calc D₀ + Divisor.principal hE zu + constConorm M hF B = D' := by dsimp only [D']; abel
      _ = 0 + constConorm M hF B := by rw [hD'_eq, zero_add]
  rw [show D = Divisor.principal hE zu⁻¹ + constConorm M hF (specDiv hM hF P₀ D) by
    rw [← hD₀_eq]; simp [D₀]]
  exact AddSubgroup.add_mem _
    (AddSubgroup.mem_sup_left ((Divisor.mem_principalSubgroup_iff hE).mpr ⟨zu⁻¹, rfl⟩))
    (AddSubgroup.mem_sup_right ⟨specDiv hM hF P₀ D, rfl⟩)

/-- Involutive transpose `transpose hM hF : DivCorrHom hM hF →+ DivCorrHom hF hM`. -/
noncomputable def transpose (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] : DivCorrHom hM hF →+ DivCorrHom hF hM :=
  QuotientAddGroup.lift (trivialDivSubgroup hM hF)
    ((mkDivCorr hF hM).comp (transposeDiv hM hF)) fun D hD ↦
      (sup_le
        (fun _ hD' ↦ by
          obtain ⟨z, rfl⟩ := (Divisor.mem_principalSubgroup_iff _).mp hD'
          rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, transposeDiv_principal,
            mkDivCorr_nonConstPart, mkDivCorr_principal])
        (by rintro _ ⟨C, rfl⟩; rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
            transposeDiv_constConorm, map_zero]) :
        trivialDivSubgroup hM hF ≤ ((mkDivCorr hF hM).comp (transposeDiv hM hF)).ker) hD

@[simp]
theorem transpose_mkDivCorr (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] (D : Divisor M (DoubleField Ω M F)) :
    transpose hM hF (mkDivCorr hM hF D) = mkDivCorr hF hM (transposeDiv hM hF D) :=
  QuotientAddGroup.lift_mk' _ _ D

@[simp]
theorem transpose_transpose (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] (ξ : DivCorrHom hM hF) :
    transpose hF hM (transpose hM hF ξ) = ξ := by
  obtain ⟨D, rfl⟩ := mkDivCorr_surjective hM hF ξ
  rw [transpose_mkDivCorr, transpose_mkDivCorr, transposeDiv_transposeDiv, mkDivCorr_nonConstPart]

end DivCorrCore

/-! ### 2. Finite Correspondence Spans and `spanCorr` -/

section SpanCorr

variable {Ω M F L : Type u} [Field Ω] [IsAlgClosed Ω] [Field M] [Field F] [Field L]
  [Algebra Ω M] [Algebra Ω F] [Algebra Ω L]

/-- Height-one prime of `M ⊗[Ω] F` cut out by a finite span `(L, ι₁, ι₂)`. -/
@[expose] noncomputable def spanPrime (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    (hL : IsFunctionField Ω L) [IsDomain (M ⊗[Ω] F)] (ι₁ : M →ₐ[Ω] L) (ι₂ : F →ₐ[Ω] L) :
    let _ : IsDedekindDomain (M ⊗[Ω] F) := isDedekindDomain_tensorProduct hF
    IsDedekindDomain.HeightOneSpectrum (M ⊗[Ω] F) := by
  let _ : IsDedekindDomain (M ⊗[Ω] F) := isDedekindDomain_tensorProduct hF
  let φ : (M ⊗[Ω] F) →ₐ[Ω] L := Algebra.TensorProduct.lift ι₁ ι₂ (fun _ _ ↦ Commute.all _ _)
  refine ⟨RingHom.ker φ.toRingHom, RingHom.ker_isPrime _, ?_⟩
  obtain ⟨y, hy⟩ := hF.exists_transcendental; let _ := ι₁.toRingHom.toAlgebra
  have _ : IsScalarTower Ω M L := IsScalarTower.of_algebraMap_eq fun c ↦ (ι₁.commutes c).symm
  have _ := finiteDimensional_of_isFunctionField hM hL ι₁
  let p : Polynomial M := minpoly M (ι₂ y)
  have hp0 : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := M) (ι₂ y))
  let u : M ⊗[Ω] F := ∑ i ∈ p.support, p.coeff i ⊗ₜ[Ω] (y ^ i)
  have hu_ker : u ∈ RingHom.ker φ.toRingHom := by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum]
    have hsum : ∑ i ∈ p.support, φ (p.coeff i ⊗ₜ[Ω] (y ^ i)) = Polynomial.aeval (ι₂ y) p := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [φ]; rw [Algebra.TensorProduct.lift_tmul, map_pow]; rfl
    rw [hsum]; exact minpoly.aeval M (ι₂ y)
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hmap := congrArg (algebraMap (M ⊗[Ω] F) (DoubleField Ω M F)) h0
    rw [map_zero, map_sum] at hmap
    exact hp0 (transcendental_iff.mp (transcendental_includeRightDF (K := M) hy) p <| by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, ← hmap]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [algebraMap_tmul_eq, map_pow])
  intro hbot; rw [hbot, Ideal.mem_bot] at hu_ker; exact hu_ne hu_ker

/-- Non-constant place of `DoubleField Ω M F` associated to a finite span `(L, ι₁, ι₂)`. -/
@[expose] noncomputable def spanPlace (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    (hL : IsFunctionField Ω L) [IsDomain (M ⊗[Ω] F)] (ι₁ : M →ₐ[Ω] L) (ι₂ : F →ₐ[Ω] L) :
    NonConstPlace Ω M F := (nonConstPlaceEquivPrime hF).symm (spanPrime hM hF hL ι₁ ι₂)

theorem nonConstPlaceEquivPrime_spanPlace (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    (hL : IsFunctionField Ω L) [IsDomain (M ⊗[Ω] F)] (ι₁ : M →ₐ[Ω] L) (ι₂ : F →ₐ[Ω] L) :
    let _ : IsDedekindDomain (M ⊗[Ω] F) := isDedekindDomain_tensorProduct hF
    (nonConstPlaceEquivPrime hF (spanPlace hM hF hL ι₁ ι₂)).asIdeal =
      (spanPrime hM hF hL ι₁ ι₂).asIdeal := by
  dsimp only [spanPlace]; rw [Equiv.apply_symm_apply]

private theorem spanPlace_center_eq_ker (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    (hL : IsFunctionField Ω L) [IsDomain (M ⊗[Ω] F)] (ι₁ : M →ₐ[Ω] L) (ι₂ : F →ₐ[Ω] L) :
    let _ : IsDedekindDomain (M ⊗[Ω] F) := isDedekindDomain_tensorProduct hF
    let v := spanPlace hM hF hL ι₁ ι₂
    (v.1.center v.2).asIdeal =
      RingHom.ker (Algebra.TensorProduct.lift ι₁ ι₂ (fun _ _ ↦ Commute.all _ _)).toRingHom := by
  let _ : IsDedekindDomain (M ⊗[Ω] F) := isDedekindDomain_tensorProduct hF
  let v := spanPlace hM hF hL ι₁ ι₂
  have h1 : nonConstPlaceEquivPrime hF v = spanPrime hM hF hL ι₁ ι₂ := Equiv.apply_symm_apply _ _
  have h2 : nonConstPlaceEquivPrime hF v = v.1.center v.2 :=
    Place.heightOneSpectrumEquiv_apply M (DoubleField Ω M F) v
  exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal (h2.symm.trans h1)

/-- Canonical `Ω`-algebra embedding `PrimeCorrField (spanPlace ...) →ₐ[Ω] L`. -/
noncomputable def spanEmbed (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    (hL : IsFunctionField Ω L) [IsDomain (M ⊗[Ω] F)] (ι₁ : M →ₐ[Ω] L) (ι₂ : F →ₐ[Ω] L) :
    PrimeCorrField (spanPlace hM hF hL ι₁ ι₂) →ₐ[Ω] L := by
  let _ : IsDedekindDomain (M ⊗[Ω] F) := isDedekindDomain_tensorProduct hF
  let φ : (M ⊗[Ω] F) →ₐ[Ω] L := Algebra.TensorProduct.lift ι₁ ι₂ (fun _ _ ↦ Commute.all _ _)
  let v := spanPlace hM hF hL ι₁ ι₂
  let qLift : ((M ⊗[Ω] F) ⧸ (v.1.center v.2).asIdeal) →+* L :=
    Ideal.Quotient.lift (v.1.center v.2).asIdeal φ.toRingHom
      (fun a ha ↦ RingHom.mem_ker.mp (spanPlace_center_eq_ker hM hF hL ι₁ ι₂ ▸ ha))
  refine { qLift.comp (v.1.quotientRingEquivResidueField v.2).symm.toRingHom with
    commutes' := fun c ↦ ?_ }
  have hc : algebraMap Ω (PrimeCorrField v) c =
      v.1.quotientRingEquivResidueField v.2 (Ideal.Quotient.mk _ (algebraMap Ω M c ⊗ₜ[Ω] 1)) := by
    change algebraMap M v.1.ResidueField (algebraMap Ω M c) = _
    rw [Place.quotientRingEquivResidueField_mk, Place.residueRingHom_apply,
      ← Place.residueHom_apply]; exact ((v.1.residueHom v.2).commutes (algebraMap Ω M c)).symm
  change qLift ((v.1.quotientRingEquivResidueField v.2).symm _) = algebraMap Ω L c
  rw [hc, RingEquiv.symm_apply_apply]; change φ (algebraMap Ω M c ⊗ₜ[Ω] 1) = algebraMap Ω L c
  rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one, ι₁.commutes]

theorem spanEmbed_apply_mk (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    (hL : IsFunctionField Ω L) [IsDomain (M ⊗[Ω] F)] (ι₁ : M →ₐ[Ω] L) (ι₂ : F →ₐ[Ω] L)
    (u : M ⊗[Ω] F) :
    let _ : IsDedekindDomain (M ⊗[Ω] F) := isDedekindDomain_tensorProduct hF
    let v := spanPlace hM hF hL ι₁ ι₂
    spanEmbed hM hF hL ι₁ ι₂ (v.1.quotientRingEquivResidueField v.2 (Ideal.Quotient.mk _ u)) =
      Algebra.TensorProduct.lift ι₁ ι₂ (fun _ _ ↦ Commute.all _ _) u := by
  let _ : IsDedekindDomain (M ⊗[Ω] F) := isDedekindDomain_tensorProduct hF
  let v := spanPlace hM hF hL ι₁ ι₂
  change Ideal.Quotient.lift (v.1.center v.2).asIdeal
      (Algebra.TensorProduct.lift ι₁ ι₂ (fun _ _ ↦ Commute.all _ _)).toRingHom
      (fun a ha ↦ RingHom.mem_ker.mp (spanPlace_center_eq_ker hM hF hL ι₁ ι₂ ▸ ha))
      ((v.1.quotientRingEquivResidueField v.2).symm
        (v.1.quotientRingEquivResidueField v.2 (Ideal.Quotient.mk _ u))) = _
  rw [RingEquiv.symm_apply_apply, Ideal.Quotient.lift_mk]; rfl

theorem spanEmbed_leftHom (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    (hL : IsFunctionField Ω L) [IsDomain (M ⊗[Ω] F)] (ι₁ : M →ₐ[Ω] L) (ι₂ : F →ₐ[Ω] L) :
    (spanEmbed hM hF hL ι₁ ι₂).comp (PrimeCorrField.leftHom (spanPlace hM hF hL ι₁ ι₂)) = ι₁ := by
  let _ : IsDedekindDomain (M ⊗[Ω] F) := isDedekindDomain_tensorProduct hF
  let v := spanPlace hM hF hL ι₁ ι₂; ext m
  have hm : PrimeCorrField.leftHom v m =
      v.1.quotientRingEquivResidueField v.2 (Ideal.Quotient.mk _ (m ⊗ₜ[Ω] 1)) := by
    rw [Place.quotientRingEquivResidueField_mk, Place.residueRingHom_apply,
      ← Place.residueHom_apply]; exact ((v.1.residueHom v.2).commutes m).symm
  rw [AlgHom.comp_apply, hm, spanEmbed_apply_mk, Algebra.TensorProduct.lift_tmul, map_one, mul_one]

theorem spanEmbed_rightHom (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    (hL : IsFunctionField Ω L) [IsDomain (M ⊗[Ω] F)] (ι₁ : M →ₐ[Ω] L) (ι₂ : F →ₐ[Ω] L) :
    (spanEmbed hM hF hL ι₁ ι₂).comp (PrimeCorrField.rightHom (spanPlace hM hF hL ι₁ ι₂)) = ι₂ := by
  let _ : IsDedekindDomain (M ⊗[Ω] F) := isDedekindDomain_tensorProduct hF
  let v := spanPlace hM hF hL ι₁ ι₂; ext y
  have hy : PrimeCorrField.rightHom v y =
      v.1.quotientRingEquivResidueField v.2 (Ideal.Quotient.mk _ (1 ⊗ₜ[Ω] y)) := by
    rw [Place.quotientRingEquivResidueField_mk, Place.residueRingHom_apply,
      ← Place.residueHom_apply, PrimeCorrField.rightHom_apply]
  rw [AlgHom.comp_apply, hy, spanEmbed_apply_mk, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

/-- Divisor attached to a finite span `(L, ι₁, ι₂)`. -/
@[expose] noncomputable def spanDiv (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    (hL : IsFunctionField Ω L) [IsDomain (M ⊗[Ω] F)] (ι₁ : M →ₐ[Ω] L) (ι₂ : F →ₐ[Ω] L) :
    Divisor M (DoubleField Ω M F) :=
  (algFinrank (spanEmbed hM hF hL ι₁ ι₂) : ℤ) • WeilDivisor.ofPoint (spanPlace hM hF hL ι₁ ι₂).1

/-- Correspondence class attached to a finite span `(L, ι₁, ι₂)`. -/
@[expose] noncomputable def spanCorr (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    (hL : IsFunctionField Ω L) [IsDomain (M ⊗[Ω] F)] (ι₁ : M →ₐ[Ω] L) (ι₂ : F →ₐ[Ω] L) :
    DivCorrHom hM hF := mkDivCorr hM hF (spanDiv hM hF hL ι₁ ι₂)

theorem divAction_spanDiv (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    (hL : IsFunctionField Ω L) [IsDomain (M ⊗[Ω] F)] (ι₁ : M →ₐ[Ω] L) (ι₂ : F →ₐ[Ω] L)
    (A : Divisor Ω M) :
    divAction hM hF (spanDiv hM hF hL ι₁ ι₂) A = spanDivisorHom hM hF hL ι₁ ι₂ A := by
  rw [spanDiv, map_zsmul, AddMonoidHom.zsmul_apply, divAction_ofPoint_nonConst, specDivPrime_def,
    ← spanDivisorHom_comp_tower hM hF _ hL _ _ (spanEmbed hM hF hL ι₁ ι₂),
    spanEmbed_leftHom, spanEmbed_rightHom]

theorem toPicZeroHom_spanCorr (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    (hL : IsFunctionField Ω L) [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)]
    (ι₁ : M →ₐ[Ω] L) (ι₂ : F →ₐ[Ω] L) :
    toPicZeroHom hM hF (spanCorr hM hF hL ι₁ ι₂) = spanPicZeroHom hM hF hL ι₁ ι₂ :=
  picZero_hom_ext fun A hdeg ↦ by
    rw [spanCorr, toPicZeroHom_mkDivCorr, coe_divToPicZeroHom_mk hM hF _ A hdeg,
      coe_spanPicZeroHom_mk hM hF hL ι₁ ι₂ A hdeg, divAction_spanDiv]

theorem swapNonConstPlace_spanPlace (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    (hL : IsFunctionField Ω L) [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)]
    (ι₁ : M →ₐ[Ω] L) (ι₂ : F →ₐ[Ω] L) :
    swapNonConstPlace hM hF (spanPlace hM hF hL ι₁ ι₂) = spanPlace hF hM hL ι₂ ι₁ := by
  let _ : IsDedekindDomain (M ⊗[Ω] F) := isDedekindDomain_tensorProduct hF
  let _ : IsDedekindDomain (F ⊗[Ω] M) := isDedekindDomain_tensorProduct hM
  apply (nonConstPlaceEquivPrime hM).injective; apply IsDedekindDomain.HeightOneSpectrum.ext
  let eComm : (M ⊗[Ω] F) ≃+* (F ⊗[Ω] M) := (Algebra.TensorProduct.comm Ω M F).toRingEquiv
  have hL_eq : (nonConstPlaceEquivPrime hM
      (swapNonConstPlace hM hF (spanPlace hM hF hL ι₁ ι₂))).asIdeal =
      (spanPrime hM hF hL ι₁ ι₂).asIdeal.map eComm.toRingHom := by
    rw [nonConstPlaceEquivPrime_swapNonConstPlace, nonConstPlaceEquivPrime_spanPlace]
  have hR_eq : (nonConstPlaceEquivPrime hM (spanPlace hF hM hL ι₂ ι₁)).asIdeal =
      (spanPrime hF hM hL ι₂ ι₁).asIdeal := by dsimp only [spanPlace]; rw [Equiv.apply_symm_apply]
  rw [hL_eq, hR_eq]
  let φ₁ := Algebra.TensorProduct.lift ι₁ ι₂ (fun _ _ ↦ Commute.all _ _)
  let φ₂ := Algebra.TensorProduct.lift ι₂ ι₁ (fun _ _ ↦ Commute.all _ _)
  have hcomp : ∀ x : M ⊗[Ω] F, φ₂ (eComm x) = φ₁ x := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul m y => change ι₂ y * ι₁ m = ι₁ m * ι₂ y; exact mul_comm _ _
    | add _ _ hx hy => simp [map_add, hx, hy]
  ext z; rw [Ideal.mem_map_iff_of_surjective eComm.toRingHom eComm.surjective]
  exact ⟨fun ⟨x, hx, hxz⟩ ↦ by rw [← hxz]; change φ₂ (eComm x) = 0; rw [hcomp x]; exact hx,
    fun hz ↦ ⟨eComm.symm z, by
      change φ₁ (eComm.symm z) = 0; rw [← hcomp (eComm.symm z), eComm.apply_symm_apply]; exact hz,
      eComm.apply_symm_apply z⟩⟩

theorem transposeDiv_spanDiv (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    (hL : IsFunctionField Ω L) [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)]
    (ι₁ : M →ₐ[Ω] L) (ι₂ : F →ₐ[Ω] L) :
    transposeDiv hM hF (spanDiv hM hF hL ι₁ ι₂) = spanDiv hF hM hL ι₂ ι₁ := by
  rw [spanDiv, spanDiv, map_zsmul, transposeDiv_ofPoint_nonConst, swapNonConstPlace_spanPlace]
  congr 1
  have h1 : ∀ (K₁ K₂ : Type u) [Field K₁] [Field K₂] [Algebra Ω K₁] [Algebra Ω K₂]
      (h₁ : IsFunctionField Ω K₁) (h₂ : IsFunctionField Ω K₂) [IsDomain (K₁ ⊗[Ω] K₂)]
      (j₁ : K₁ →ₐ[Ω] L) (j₂ : K₂ →ₐ[Ω] L),
      (spanEmbed h₁ h₂ hL j₁ j₂).fieldRange = j₁.fieldRange ⊔ j₂.fieldRange := by
    intro K₁ K₂ _ _ _ _ h₁ h₂ _ j₁ j₂
    let _ : IsDedekindDomain (K₁ ⊗[Ω] K₂) := isDedekindDomain_tensorProduct h₂
    let v := spanPlace h₁ h₂ hL j₁ j₂
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rintro _ ⟨a, rfl⟩
      obtain ⟨q, rfl⟩ := (v.1.quotientRingEquivResidueField v.2).surjective a
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective q
      change spanEmbed h₁ h₂ hL j₁ j₂
        (v.1.quotientRingEquivResidueField v.2 (Ideal.Quotient.mk _ u)) ∈ _
      rw [spanEmbed_apply_mk]
      induction u using TensorProduct.inductionOn with
      | tmul x y =>
        rw [Algebra.TensorProduct.lift_tmul]
        exact mul_mem
          ((le_sup_left : j₁.fieldRange ≤ j₁.fieldRange ⊔ j₂.fieldRange) ⟨x, rfl⟩)
          ((le_sup_right : j₂.fieldRange ≤ j₁.fieldRange ⊔ j₂.fieldRange) ⟨y, rfl⟩)
      | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
    · rintro _ ⟨x, rfl⟩; exact ⟨PrimeCorrField.leftHom v x,
        AlgHom.congr_fun (spanEmbed_leftHom h₁ h₂ hL j₁ j₂) x⟩
    · rintro _ ⟨y, rfl⟩; exact ⟨PrimeCorrField.rightHom v y,
        AlgHom.congr_fun (spanEmbed_rightHom h₁ h₂ hL j₁ j₂) y⟩
  have hfin : ∀ (E : Type u) [Field E] [Algebra Ω E] (π : E →ₐ[Ω] L),
      algFinrank π = Module.finrank π.fieldRange L := fun E _ _ π ↦ by
    let _ := π.toRingHom.toAlgebra
    exact Algebra.finrank_eq_of_equiv_equiv (AlgEquiv.ofInjectiveField π).toRingEquiv
      (RingEquiv.refl L) (RingHom.ext fun _ ↦ rfl)
  rw [hfin _ (spanEmbed hM hF hL ι₁ ι₂), hfin _ (spanEmbed hF hM hL ι₂ ι₁),
    h1 M F hM hF ι₁ ι₂, h1 F M hF hM ι₂ ι₁, sup_comm]

@[simp]
theorem transpose_spanCorr (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    (hL : IsFunctionField Ω L) [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)]
    (ι₁ : M →ₐ[Ω] L) (ι₂ : F →ₐ[Ω] L) :
    transpose hM hF (spanCorr hM hF hL ι₁ ι₂) = spanCorr hF hM hL ι₂ ι₁ := by
  rw [spanCorr, spanCorr, transpose_mkDivCorr, transposeDiv_spanDiv]

theorem spanCorr_comp_tower {L' : Type u} [Field L'] [Algebra Ω L']
    (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F) (hL : IsFunctionField Ω L)
    (hL' : IsFunctionField Ω L') [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)]
    (ι₁ : M →ₐ[Ω] L) (ι₂ : F →ₐ[Ω] L) (π : L →ₐ[Ω] L') :
    spanCorr hM hF hL' (π.comp ι₁) (π.comp ι₂) =
      (algFinrank π : ℤ) • spanCorr hM hF hL ι₁ ι₂ := by
  apply toPicZeroHom_injective hM hF; refine picZero_hom_ext fun A hdeg ↦ ?_
  rw [map_zsmul, toPicZeroHom_spanCorr, toPicZeroHom_spanCorr]
  change (spanPicZeroHom hM hF hL' (π.comp ι₁) (π.comp ι₂) _ : (Place.orderSystem hF).ClassGroup) =
    (algFinrank π : ℤ) • (spanPicZeroHom hM hF hL ι₁ ι₂ _ : (Place.orderSystem hF).ClassGroup)
  rw [coe_spanPicZeroHom_mk hM hF hL' _ _ A hdeg, coe_spanPicZeroHom_mk hM hF hL _ _ A hdeg,
    spanDivisorHom_comp_tower hM hF hL hL' ι₁ ι₂ π A, map_zsmul]

theorem spanCorr_of_algEquiv {L' : Type u} [Field L'] [Algebra Ω L']
    (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F) (hL : IsFunctionField Ω L)
    (hL' : IsFunctionField Ω L') [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)]
    (ι₁ : M →ₐ[Ω] L) (ι₂ : F →ₐ[Ω] L) (e : L ≃ₐ[Ω] L') :
    spanCorr hM hF hL' (e.toAlgHom.comp ι₁) (e.toAlgHom.comp ι₂) = spanCorr hM hF hL ι₁ ι₂ := by
  rw [spanCorr_comp_tower hM hF hL hL' ι₁ ι₂ e.toAlgHom, show algFinrank e.toAlgHom = 1 by
    let _ := e.toAlgHom.toRingHom.toAlgebra
    exact (Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl L) e.symm.toRingEquiv
      (RingHom.ext fun r ↦ by change r = e.symm (e r); rw [e.symm_apply_apply])).trans
        (Module.finrank_self L), Nat.cast_one, one_zsmul]

@[simp]
theorem spanCorr_primeCorrField (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] (v : NonConstPlace Ω M F) :
    spanCorr hM hF (PrimeCorrField.isFunctionField v hM hF)
      (PrimeCorrField.leftHom v) (PrimeCorrField.rightHom v) =
      mkDivCorr hM hF (WeilDivisor.ofPoint v.1) := by
  apply toPicZeroHom_injective hM hF; refine picZero_hom_ext fun A hdeg ↦ ?_
  rw [toPicZeroHom_spanCorr, toPicZeroHom_mkDivCorr, coe_spanPicZeroHom_mk _ _ _ _ _ A hdeg,
    coe_divToPicZeroHom_mk _ _ _ A hdeg, divAction_ofPoint_nonConst, specDivPrime_def]

end SpanCorr

/-! ### 3. Correspondence Composition and `Ring (DivCorr hF)` -/

section Composition

variable {Ω M F₁ F₂ : Type u} [Field Ω] [IsAlgClosed Ω] [Field M] [Field F₁] [Field F₂]
  [Algebra Ω M] [Algebra Ω F₁] [Algebra Ω F₂]

/-- Composition of a prime correspondence `u : NonConstPlace Ω F₁ F₂` with any divisor. -/
@[expose] noncomputable def compDivPrime (_hM : IsFunctionField Ω M) (hF₁ : IsFunctionField Ω F₁)
    (hF₂ : IsFunctionField Ω F₂) [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)]
    [IsDomain (F₁ ⊗[Ω] F₂)] (u : NonConstPlace Ω F₁ F₂) :
    Divisor M (DoubleField Ω M F₁) →+ Divisor M (DoubleField Ω M F₂) :=
  let hEu := PrimeCorrField.isFunctionField u hF₁ hF₂
  have _ : IsDomain (M ⊗[Ω] PrimeCorrField u) := isDomain_tensorProduct_of_isAlgClosed (K := M) hEu
  (algNormDiv (isFunctionField_doubleField (K := M) hF₂)
    (isFunctionField_doubleField (K := M) hEu)
    (doubleMapRight (M := M) (PrimeCorrField.rightHom u))).comp
    (algConormDiv (isFunctionField_doubleField (K := M) hF₁)
      (isFunctionField_doubleField (K := M) hEu)
      (doubleMapRight (M := M) (PrimeCorrField.leftHom u)))

theorem compDivPrime_apply (hM : IsFunctionField Ω M) (hF₁ : IsFunctionField Ω F₁)
    (hF₂ : IsFunctionField Ω F₂) [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)]
    [IsDomain (F₁ ⊗[Ω] F₂)] (u : NonConstPlace Ω F₁ F₂) (D : Divisor M (DoubleField Ω M F₁)) :
    let hEu := PrimeCorrField.isFunctionField u hF₁ hF₂
    have _ : IsDomain (M ⊗[Ω] PrimeCorrField u) :=
      isDomain_tensorProduct_of_isAlgClosed (K := M) hEu
    compDivPrime hM hF₁ hF₂ u D =
      algNormDiv (isFunctionField_doubleField (K := M) hF₂)
        (isFunctionField_doubleField (K := M) hEu)
        (doubleMapRight (M := M) (PrimeCorrField.rightHom u))
        (algConormDiv (isFunctionField_doubleField (K := M) hF₁)
          (isFunctionField_doubleField (K := M) hEu)
          (doubleMapRight (M := M) (PrimeCorrField.leftHom u)) D) := rfl

theorem specDiv_compDivPrime (hM : IsFunctionField Ω M) (hF₁ : IsFunctionField Ω F₁)
    (hF₂ : IsFunctionField Ω F₂) [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)]
    [IsDomain (F₁ ⊗[Ω] M)] [IsDomain (F₁ ⊗[Ω] F₂)] (u : NonConstPlace Ω F₁ F₂)
    (P : Place Ω M) (D : Divisor M (DoubleField Ω M F₁)) :
    specDiv hM hF₂ P (compDivPrime hM hF₁ hF₂ u D) =
      specDivPrime hF₁ hF₂ u (specDiv hM hF₁ P D) := by
  let hEu := PrimeCorrField.isFunctionField u hF₁ hF₂
  have _ : IsDomain (M ⊗[Ω] PrimeCorrField u) := isDomain_tensorProduct_of_isAlgClosed (K := M) hEu
  have _ : IsDomain (PrimeCorrField u ⊗[Ω] M) := isDomain_tensorProduct_of_isAlgClosed (K := _) hM
  rw [compDivPrime, AddMonoidHom.comp_apply, ← specDiv_norm_doubleMapRight hM hF₂ hEu P,
    ← specDiv_conorm_doubleMapRight hM hF₁ hEu P]; rfl

theorem divAction_compDivPrime (hM : IsFunctionField Ω M) (hF₁ : IsFunctionField Ω F₁)
    (hF₂ : IsFunctionField Ω F₂) [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)]
    [IsDomain (F₁ ⊗[Ω] M)] [IsDomain (F₁ ⊗[Ω] F₂)] (u : NonConstPlace Ω F₁ F₂)
    (D : Divisor M (DoubleField Ω M F₁)) (A : Divisor Ω M) :
    divAction hM hF₂ (compDivPrime hM hF₁ hF₂ u D) A =
      specDivPrime hF₁ hF₂ u (divAction hM hF₁ D A) := by
  induction A using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | single P n => rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, map_zsmul,
      divAction_ofPoint, divAction_ofPoint, specDiv_compDivPrime]

/-- Composition of two divisors `D₁` (`F₁ → F₂`) and `D₂` (`M → F₁`). -/
@[expose] noncomputable def compDiv (hM : IsFunctionField Ω M) (hF₁ : IsFunctionField Ω F₁)
    (hF₂ : IsFunctionField Ω F₂) [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)]
    [IsDomain (F₁ ⊗[Ω] F₂)] :
    Divisor F₁ (DoubleField Ω F₁ F₂) →+
      (Divisor M (DoubleField Ω M F₁) →+ Divisor M (DoubleField Ω M F₂)) := by
  classical
  exact Finsupp.liftAddHom fun u : Place F₁ (DoubleField Ω F₁ F₂) ↦
    if hu : u ∈ Set.range (constPlace F₁ hF₂) then 0
    else { toFun := fun n ↦ n • compDivPrime hM hF₁ hF₂ ⟨u, (mem_nonConstPlace_iff hF₂ u).mpr hu⟩
           map_zero' := zero_zsmul _, map_add' := fun _ _ ↦ add_zsmul _ _ _ }

@[simp]
theorem compDiv_ofPoint_nonConst (hM : IsFunctionField Ω M) (hF₁ : IsFunctionField Ω F₁)
    (hF₂ : IsFunctionField Ω F₂) [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)]
    [IsDomain (F₁ ⊗[Ω] F₂)] (u : NonConstPlace Ω F₁ F₂) (D : Divisor M (DoubleField Ω M F₁)) :
    compDiv hM hF₁ hF₂ (WeilDivisor.ofPoint u.1) D = compDivPrime hM hF₁ hF₂ u D := by
  classical
  rw [← one_zsmul (WeilDivisor.ofPoint u.1), ← WeilDivisor.single_eq_zsmul_ofPoint, compDiv,
    Finsupp.liftAddHom_apply_single, dite_eq_right ((mem_nonConstPlace_iff hF₂ u.1).mp u.2)]
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_zsmul]

@[simp]
theorem compDiv_ofPoint_constPlace (hM : IsFunctionField Ω M) (hF₁ : IsFunctionField Ω F₁)
    (hF₂ : IsFunctionField Ω F₂) [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)]
    [IsDomain (F₁ ⊗[Ω] F₂)] (Q : Place Ω F₂) (D : Divisor M (DoubleField Ω M F₁)) :
    compDiv hM hF₁ hF₂ (WeilDivisor.ofPoint (constPlace F₁ hF₂ Q)) D = 0 := by
  classical
  rw [← one_zsmul (WeilDivisor.ofPoint _), ← WeilDivisor.single_eq_zsmul_ofPoint, compDiv,
    Finsupp.liftAddHom_apply_single, dite_eq_left ⟨Q, rfl⟩]; rfl

theorem divToPicZeroHom_compDiv (hM : IsFunctionField Ω M) (hF₁ : IsFunctionField Ω F₁)
    (hF₂ : IsFunctionField Ω F₂) [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)]
    [IsDomain (F₁ ⊗[Ω] M)] [IsDomain (F₁ ⊗[Ω] F₂)]
    (D₁ : Divisor F₁ (DoubleField Ω F₁ F₂)) (D₂ : Divisor M (DoubleField Ω M F₁)) :
    divToPicZeroHom hM hF₂ (compDiv hM hF₁ hF₂ D₁ D₂) =
      (divToPicZeroHom hF₁ hF₂ D₁).comp (divToPicZeroHom hM hF₁ D₂) := by
  refine picZero_hom_ext fun A hdeg ↦ ?_
  have hdeg2 : Divisor.degree (divAction hM hF₁ D₂ A) = 0 := by
    rw [degree_divAction, hdeg, mul_zero]
  have hmid : divToPicZeroHom hM hF₁ D₂ ⟨(Place.orderSystem hM).divisorClass A, by
      rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hdeg]⟩ =
      ⟨(Place.orderSystem hF₁).divisorClass (divAction hM hF₁ D₂ A), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hdeg2]⟩ :=
    Subtype.ext (coe_divToPicZeroHom_mk hM hF₁ D₂ A hdeg)
  rw [coe_divToPicZeroHom_mk hM hF₂ _ A hdeg, AddMonoidHom.comp_apply, hmid,
    coe_divToPicZeroHom_mk hF₁ hF₂ _ _ hdeg2]
  induction D₁ using Finsupp.induction_linear with
  | zero => simp
  | add X Y hX hY => simp only [map_add, AddMonoidHom.add_apply] at hX hY ⊢; rw [hX, hY]
  | single u n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, AddMonoidHom.zsmul_apply, map_zsmul,
      AddMonoidHom.zsmul_apply, map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply, map_zsmul]
    congr 1
    by_cases hu : u ∈ Set.range (constPlace F₁ hF₂)
    · rcases hu with ⟨Q, rfl⟩
      rw [compDiv_ofPoint_constPlace, map_zero, AddMonoidHom.zero_apply, ← constConorm_ofPoint,
        divAction_constConorm, hdeg2, zero_zsmul]
    · let unc : NonConstPlace Ω F₁ F₂ := ⟨u, (mem_nonConstPlace_iff hF₂ u).mpr hu⟩
      change (Place.orderSystem hF₂).divisorClass (divAction hM hF₂
        (compDiv hM hF₁ hF₂ (WeilDivisor.ofPoint unc.1) D₂) A) =
        (Place.orderSystem hF₂).divisorClass
          (divAction hF₁ hF₂ (WeilDivisor.ofPoint unc.1) (divAction hM hF₁ D₂ A))
      rw [compDiv_ofPoint_nonConst, divAction_compDivPrime, divAction_ofPoint_nonConst]

private noncomputable def compCorrLeft (hM : IsFunctionField Ω M) (hF₁ : IsFunctionField Ω F₁)
    (hF₂ : IsFunctionField Ω F₂) [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)]
    [IsDomain (F₁ ⊗[Ω] M)] [IsDomain (F₁ ⊗[Ω] F₂)] [IsDomain (F₂ ⊗[Ω] M)]
    (D₁ : Divisor F₁ (DoubleField Ω F₁ F₂)) : DivCorrHom hM hF₁ →+ DivCorrHom hM hF₂ :=
  QuotientAddGroup.lift (trivialDivSubgroup hM hF₁)
    ((mkDivCorr hM hF₂).comp (compDiv hM hF₁ hF₂ D₁)) fun D₂ hD₂ ↦ by
      apply toPicZeroHom_injective hM hF₂
      rw [map_zero, AddMonoidHom.comp_apply, toPicZeroHom_mkDivCorr, divToPicZeroHom_compDiv,
        divToPicZeroHom_eq_zero_of_mem_trivial hM hF₁ hD₂, AddMonoidHom.comp_zero]

/-- Bilinear composition of correspondence classes. -/
noncomputable def compCorr (hM : IsFunctionField Ω M) (hF₁ : IsFunctionField Ω F₁)
    (hF₂ : IsFunctionField Ω F₂) [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)]
    [IsDomain (F₁ ⊗[Ω] M)] [IsDomain (F₁ ⊗[Ω] F₂)] [IsDomain (F₂ ⊗[Ω] M)] [IsDomain (F₂ ⊗[Ω] F₁)] :
    DivCorrHom hF₁ hF₂ →+ (DivCorrHom hM hF₁ →+ DivCorrHom hM hF₂) :=
  QuotientAddGroup.lift (trivialDivSubgroup hF₁ hF₂)
    { toFun := compCorrLeft hM hF₁ hF₂
      map_zero' := AddMonoidHom.ext fun η ↦ by
        obtain ⟨D₂, rfl⟩ := mkDivCorr_surjective hM hF₁ η
        change mkDivCorr hM hF₂ (compDiv hM hF₁ hF₂ 0 D₂) = 0; simp
      map_add' := fun A B ↦ AddMonoidHom.ext fun η ↦ by
        obtain ⟨D₂, rfl⟩ := mkDivCorr_surjective hM hF₁ η
        change mkDivCorr hM hF₂ (compDiv hM hF₁ hF₂ (A + B) D₂) =
          mkDivCorr hM hF₂ (compDiv hM hF₁ hF₂ A D₂) + mkDivCorr hM hF₂ (compDiv hM hF₁ hF₂ B D₂)
        simp } fun D₁ hD₁ ↦ by
    rw [AddMonoidHom.mem_ker]; refine AddMonoidHom.ext fun η ↦ ?_
    obtain ⟨D₂, rfl⟩ := mkDivCorr_surjective hM hF₁ η; apply toPicZeroHom_injective hM hF₂
    change toPicZeroHom hM hF₂ (mkDivCorr hM hF₂ (compDiv hM hF₁ hF₂ D₁ D₂)) =
      toPicZeroHom hM hF₂ 0
    rw [map_zero, toPicZeroHom_mkDivCorr, divToPicZeroHom_compDiv,
      divToPicZeroHom_eq_zero_of_mem_trivial hF₁ hF₂ hD₁, AddMonoidHom.zero_comp]

@[simp]
theorem compCorr_mkDivCorr (hM : IsFunctionField Ω M) (hF₁ : IsFunctionField Ω F₁)
    (hF₂ : IsFunctionField Ω F₂) [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)]
    [IsDomain (F₁ ⊗[Ω] M)] [IsDomain (F₁ ⊗[Ω] F₂)] [IsDomain (F₂ ⊗[Ω] M)] [IsDomain (F₂ ⊗[Ω] F₁)]
    (D₁ : Divisor F₁ (DoubleField Ω F₁ F₂)) (D₂ : Divisor M (DoubleField Ω M F₁)) :
    compCorr hM hF₁ hF₂ (mkDivCorr hF₁ hF₂ D₁) (mkDivCorr hM hF₁ D₂) =
      mkDivCorr hM hF₂ (compDiv hM hF₁ hF₂ D₁ D₂) := by
  have h1 : compCorr hM hF₁ hF₂ (mkDivCorr hF₁ hF₂ D₁) = compCorrLeft hM hF₁ hF₂ D₁ :=
    QuotientAddGroup.lift_mk' _ _ D₁
  rw [h1]
  exact QuotientAddGroup.lift_mk' _ _ D₂

@[simp]
theorem toPicZeroHom_compCorr (hM : IsFunctionField Ω M) (hF₁ : IsFunctionField Ω F₁)
    (hF₂ : IsFunctionField Ω F₂) [IsDomain (M ⊗[Ω] F₁)] [IsDomain (M ⊗[Ω] F₂)]
    [IsDomain (F₁ ⊗[Ω] M)] [IsDomain (F₁ ⊗[Ω] F₂)] [IsDomain (F₂ ⊗[Ω] M)] [IsDomain (F₂ ⊗[Ω] F₁)]
    (ξ : DivCorrHom hF₁ hF₂) (η : DivCorrHom hM hF₁) :
    toPicZeroHom hM hF₂ (compCorr hM hF₁ hF₂ ξ η) =
      (toPicZeroHom hF₁ hF₂ ξ).comp (toPicZeroHom hM hF₁ η) := by
  obtain ⟨D₁, rfl⟩ := mkDivCorr_surjective hF₁ hF₂ ξ
  obtain ⟨D₂, rfl⟩ := mkDivCorr_surjective hM hF₁ η
  rw [compCorr_mkDivCorr, toPicZeroHom_mkDivCorr, toPicZeroHom_mkDivCorr, toPicZeroHom_mkDivCorr,
    divToPicZeroHom_compDiv]

/-- Identity correspondence class `idCorr hF = spanCorr hF hF hF id id`. -/
@[expose] noncomputable def idCorr (hF : IsFunctionField Ω F₁) [IsDomain (F₁ ⊗[Ω] F₁)] :
    DivCorr hF := spanCorr hF hF hF (AlgHom.id Ω F₁) (AlgHom.id Ω F₁)

@[simp]
theorem toPicZeroHom_idCorr (hF : IsFunctionField Ω F₁) [IsDomain (F₁ ⊗[Ω] F₁)] :
    toPicZeroHom hF hF (idCorr hF) = AddMonoidHom.id (PicZero hF) := by
  rw [idCorr, toPicZeroHom_spanCorr]; refine picZero_hom_ext fun A hdeg ↦ ?_
  rw [coe_spanPicZeroHom_mk hF hF hF _ _ A hdeg, spanDivisorHom_apply, algNormDiv_id]
  change (Place.orderSystem hF).divisorClass (Divisor.conorm Ω F₁ A) = _
  rw [Divisor.conorm_self]; rfl

noncomputable instance instRingDivCorr (hF : IsFunctionField Ω F₁) [IsDomain (F₁ ⊗[Ω] F₁)] :
    Ring (DivCorr hF) where
  mul ξ η := compCorr hF hF hF ξ η
  one := idCorr hF
  mul_assoc ξ η ζ := toPicZeroHom_injective hF hF <| by
    change toPicZeroHom hF hF (compCorr hF hF hF (compCorr hF hF hF ξ η) ζ) =
      toPicZeroHom hF hF (compCorr hF hF hF ξ (compCorr hF hF hF η ζ))
    simp [AddMonoidHom.comp_assoc]
  zero_mul ξ := by change compCorr hF hF hF 0 ξ = 0; rw [map_zero, AddMonoidHom.zero_apply]
  mul_zero ξ := map_zero (compCorr hF hF hF ξ)
  one_mul ξ := toPicZeroHom_injective hF hF <| by
    change toPicZeroHom hF hF (compCorr hF hF hF (idCorr hF) ξ) = _
    rw [toPicZeroHom_compCorr, toPicZeroHom_idCorr, AddMonoidHom.id_comp]
  mul_one ξ := toPicZeroHom_injective hF hF <| by
    change toPicZeroHom hF hF (compCorr hF hF hF ξ (idCorr hF)) = _
    rw [toPicZeroHom_compCorr, toPicZeroHom_idCorr, AddMonoidHom.comp_id]
  left_distrib ξ η ζ := map_add (compCorr hF hF hF ξ) η ζ
  right_distrib ξ η ζ := by
    change compCorr hF hF hF (ξ + η) ζ = compCorr hF hF hF ξ ζ + compCorr hF hF hF η ζ
    rw [map_add, AddMonoidHom.add_apply]

/-- Faithful ring homomorphism `DivCorr hF →+* AddMonoid.End (PicZero hF)`. -/
@[expose] noncomputable def toPicZeroRingHom (hF : IsFunctionField Ω F₁) [IsDomain (F₁ ⊗[Ω] F₁)] :
    DivCorr hF →+* AddMonoid.End (PicZero hF) where
  toAddMonoidHom := toPicZeroHom hF hF
  map_one' := toPicZeroHom_idCorr hF
  map_mul' ξ η := toPicZeroHom_compCorr hF hF hF ξ η

theorem toPicZeroRingHom_injective (hF : IsFunctionField Ω F₁) [IsDomain (F₁ ⊗[Ω] F₁)] :
    Function.Injective (toPicZeroRingHom hF) := toPicZeroHom_injective hF hF

end Composition

end PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity
