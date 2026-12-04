module

public import PaperLib.RingTheory.Valuation.FundamentalInequality
public import PaperLib.RingTheory.Valuation.ResidueSubfield
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Valuation.RamificationGroup

import PaperLib.RingTheory.Henselian.Valuation
import PaperLib.RingTheory.Henselization.Valuation
import PaperLib.RingTheory.Valuation.GaloisDefect
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.RingTheory.Henselian
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.Valuation.LocalSubring
import TauCeti.RingTheory.Valuation.RamificationGroup
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Decomposition Residue Fields, Full-Inertia Uniqueness, and Prime-Radical Generation

This module develops residue-field theory for decomposition subfields, full-inertia extensions,
and prime-degree radical extensions:

1. **Finite-Galois decomposition residue field & full-inertia uniqueness (`ValuationSubring`,
   `AddValuation`)**: for a finite Galois extension `N / F` and valuation subring `BN` of `N`
   over `A` in `F`, the residue field of `BN ∩ Kd` on the decomposition fixed field `Kd`
   identifies bijectively with `ResidueField A`
   (`residueField_fixedField_decompositionSubgroup_bijective`,
   `residueIntermediateField_fixedField_decompositionSubgroup`). Moreover, when a finite
   extension `L / K` achieves full residue degree `f(B / A) = [L : K]`, `B` is the unique
   extension of `A` to `L`, `e(B / A) = 1`, and the value group does not grow
   (`subsingleton_extensions_of_residueDegree_eq_finrank`,
   `extensionCount_eq_one_of_residueDegree_eq_finrank`,
   `ramificationIndex_eq_one_of_residueDegree_eq_finrank`,
   `exists_valuation_algebraMap_eq_of_residueDegree_eq_finrank`,
   `unique_extension_of_residueDegree_eq_finrank`, `eq_of_residueDegree_eq_finrank`,
   `AddValuation.exists_algebraMap_eq_of_residueDegree_eq_finrank`,
   `AddValuation.valuationSubring_eq_of_residueDegree_eq_finrank`).
2. **Prime-radical residue generation**: if `[K : L]` is prime `p`, `K = L(y)` with `y ^ p = a`
   a `B_L`-unit, `(p : ResidueField B_L) ≠ 0`, and `f(B / B_L) = p`, then `y ∈ B`, the residue
   of `a` has no `p`-th root in `ResidueField B_L`, and the residue of `y` generates
   `ResidueField B` over `ResidueField B_L` (`not_exists_pow_residue_of_prime_finrank`,
   `residueField_adjoin_root_eq_top`), with ambient-lattice and additive-valuation corollaries
   (`residueIntermediateField_adjoin_root_eq`,
   `AddValuation.residueIntermediateField_adjoin_root_eq`).

## Main declarations

* `ValuationSubring.residueField_fixedField_decompositionSubgroup_bijective`,
  `ValuationSubring.residueIntermediateField_fixedField_decompositionSubgroup`,
  `ValuationSubring.toSubring_eq_integralClosure_of_subsingleton_extensions`,
  `ValuationSubring.unique_extension_of_residueDegree_eq_finrank`,
  `ValuationSubring.eq_of_residueDegree_eq_finrank`,
  `AddValuation.exists_algebraMap_eq_of_residueDegree_eq_finrank`,
  `AddValuation.valuationSubring_eq_of_residueDegree_eq_finrank`.
* `ValuationSubring.mem_of_pow_eq_algebraMap_mem`,
  `ValuationSubring.valuation_eq_one_of_pow_eq`,
  `ValuationSubring.not_exists_pow_residue_of_prime_finrank`,
  `ValuationSubring.residueField_adjoin_root_eq_top`,
  `ValuationSubring.residueIntermediateField_adjoin_root_eq`,
  `AddValuation.residueIntermediateField_adjoin_root_eq`,
  `ValuationSubring.inertia_witness_ratFiveValuationSubring_adjoinRoot_two`.
-/

public section

open IsLocalRing Polynomial
open scoped IntermediateField

namespace ValuationSubring

/-! ### 1. Decomposition Residue Field Bijectivity and Unique Full-Inertia Extensions -/

section Helpers

private noncomputable def ringEquivOfEq {K : Type*} [Field K] {A₁ A₂ : ValuationSubring K}
    (h : A₁ = A₂) : A₁ ≃+* A₂ :=
  { toFun := fun x ↦ ⟨x.1, h ▸ x.2⟩, invFun := fun y ↦ ⟨y.1, h.symm ▸ y.2⟩
    left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl
    map_mul' := fun _ _ ↦ Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }

private noncomputable def subtypeRingEquiv {R S₁ S₂ : Type*} [CommRing R] [SetLike S₁ R]
    [SetLike S₂ R] [SubringClass S₁ R] [SubringClass S₂ R] {U : S₁} {V : S₂}
    (hUV : ∀ x, x ∈ U ↔ x ∈ V) : U ≃+* V :=
  { toFun := fun x ↦ ⟨x.1, (hUV x.1).mp x.2⟩, invFun := fun x ↦ ⟨x.1, (hUV x.1).mpr x.2⟩
    left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl
    map_mul' := fun _ _ ↦ Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }

private theorem finiteDimensional_of_equiv_equiv {F₁ F₂ K₁ K₂ : Type*} [Field F₁] [Field F₂]
    [Field K₁] [Field K₂] [Algebra F₁ K₁] [Algebra F₂ K₂] (e₁ : F₁ ≃+* F₂) (e₂ : K₁ ≃+* K₂)
    (h : (algebraMap F₂ K₂).comp e₁.toRingHom = e₂.toRingHom.comp (algebraMap F₁ K₁))
    [FiniteDimensional F₁ K₁] : FiniteDimensional F₂ K₂ := by
  classical
  let b := Module.finBasis F₁ K₁
  let s : Finset K₂ := Finset.univ.image (fun i ↦ e₂ (b i))
  have hspan : Submodule.span F₂ (s : Set K₂) = ⊤ := by
    rw [← top_le_iff]; intro y _
    have hy := congrArg e₂ (b.sum_repr (e₂.symm y)).symm
    rw [e₂.apply_symm_apply, map_sum] at hy; rw [hy]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hsm :
        e₂ (b.repr (e₂.symm y) i • b i) = e₁ (b.repr (e₂.symm y) i) • e₂ (b i) := by
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]
      exact congrArg (· * e₂ (b i)) (RingHom.ext_iff.mp h (b.repr (e₂.symm y) i)).symm
    rw [hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  exact ⟨hspan ▸ Submodule.fg_span s.finite_toSet⟩

private noncomputable def residueAlgHomEquivBase {F K N : Type*} [Field F] [Field K] [Field N]
    [Algebra F K] [Algebra F N] (φ : K →ₐ[F] N) (B : ValuationSubring K)
    (BN : ValuationSubring N) (hBN : BN.comap φ.toRingHom = B) :
    ResidueField (B.comap (algebraMap F K)) ≃+* ↥(BN.residueSubfield (algebraMap F N)) :=
  have hAN : BN.comap (algebraMap F N) = B.comap (algebraMap F K) := by
    rw [← φ.comp_algebraMap, ← comap_comap]; exact congrArg (·.comap (algebraMap F K)) hBN
  (ResidueField.mapEquiv (ringEquivOfEq hAN.symm)).trans
    (BN.residueFieldEquivResidueSubfield (algebraMap F N))

private noncomputable def residueAlgHomEquivTop {F K N : Type*} [Field F] [Field K] [Field N]
    [Algebra F K] [Algebra F N] (φ : K →ₐ[F] N) (B : ValuationSubring K)
    (BN : ValuationSubring N) (hBN : BN.comap φ.toRingHom = B) :
    ResidueField B ≃+* ↥(BN.residueIntermediateField φ.fieldRange) :=
  let e : K ≃ₐ[F] φ.fieldRange := AlgEquiv.ofInjectiveField φ
  let eB : B ≃+* BN.comap φ.fieldRange.val.toRingHom :=
    { toFun := fun x ↦ ⟨e x.1, mem_comap.mpr
        ((mem_comap (f := φ.toRingHom) (x := x.1)).mp (hBN.symm ▸ x.2))⟩
      invFun := fun y ↦ ⟨e.symm y.1, hBN ▸ mem_comap.mpr (by
        have heq : φ (e.symm y.1) = y.1.1 := congrArg Subtype.val (e.apply_symm_apply y.1)
        change φ.toRingHom (e.symm y.1) ∈ BN; exact heq ▸ mem_comap.mp y.2)⟩
      left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul e _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _) }
  (ResidueField.mapEquiv eB).trans
    ((BN.residueFieldEquivResidueSubfield φ.fieldRange.val.toRingHom).trans
      (subtypeRingEquiv fun _ ↦ Iff.rfl))

private theorem residueAlgHomEquiv_comm {F K N : Type*} [Field F] [Field K] [Field N]
    [Algebra F K] [Algebra F N] (φ : K →ₐ[F] N) (B : ValuationSubring K)
    (BN : ValuationSubring N) (hBN : BN.comap φ.toRingHom = B) :
    (algebraMap ↥(BN.residueSubfield (algebraMap F N))
      ↥(BN.residueIntermediateField φ.fieldRange)).comp
        (residueAlgHomEquivBase φ B BN hBN).toRingHom =
      (residueAlgHomEquivTop φ B BN hBN).toRingHom.comp
        (algebraMap (ResidueField (B.comap (algebraMap F K))) (ResidueField B)) := by
  apply RingHom.ext; intro r; obtain ⟨a, rfl⟩ := residue_surjective r; apply Subtype.ext
  change BN.residueEmbed (algebraMap F N) (residue _ _) =
    BN.residueEmbed φ.fieldRange.val.toRingHom (residue _ _)
  rw [residueEmbed_residue, residueEmbed_residue]
  have ha_mem : algebraMap F N a.1 ∈ BN := by
    rw [← φ.commutes a.1]; change φ.toRingHom (algebraMap F K a.1) ∈ BN
    rw [← mem_comap, hBN]; exact mem_comap.mp a.2
  exact congrArg (residue BN) (Subtype.ext (φ.commutes a.1).symm :
    (⟨algebraMap F N a.1, ha_mem⟩ : BN) =
      ⟨φ.fieldRange.val.toRingHom ((AlgEquiv.ofInjectiveField φ) (algebraMap F K a.1)),
        mem_comap.mp (by change φ (algebraMap F K a.1) ∈ BN; rw [φ.commutes]; exact ha_mem)⟩)

private theorem residue_algHom_finrank_eq {F K N : Type*} [Field F] [Field K] [Field N]
    [Algebra F K] [Algebra F N] (φ : K →ₐ[F] N) (B : ValuationSubring K)
    (BN : ValuationSubring N) (hBN : BN.comap φ.toRingHom = B) :
    Module.finrank (ResidueField (B.comap (algebraMap F K))) (ResidueField B) =
      Module.finrank ↥(BN.residueSubfield (algebraMap F N))
        ↥(BN.residueIntermediateField φ.fieldRange) :=
  Algebra.finrank_eq_of_equiv_equiv (residueAlgHomEquivBase φ B BN hBN)
    (residueAlgHomEquivTop φ B BN hBN) (residueAlgHomEquiv_comm φ B BN hBN)

private theorem residue_intermediateField_finiteDimensional {F N : Type*} [Field F] [Field N]
    [Algebra F N] (BN : ValuationSubring N) (M : IntermediateField F N)
    [FiniteDimensional F M] :
    FiniteDimensional ↥(BN.residueSubfield (algebraMap F N))
      ↥(BN.residueIntermediateField M) := by
  let BM := BN.comap M.val.toRingHom
  let BF := BM.comap (algebraMap F M)
  have hBF : BF = BN.comap (algebraMap F N) := by dsimp only [BF, BM]; rw [comap_comap]; rfl
  let e₁ := (ResidueField.mapEquiv (ringEquivOfEq hBF)).trans
    (BN.residueFieldEquivResidueSubfield (algebraMap F N))
  let e₂ : ResidueField BM ≃+* ↥(BN.residueIntermediateField M) :=
    (BN.residueFieldEquivResidueSubfield M.val.toRingHom).trans (subtypeRingEquiv fun _ ↦ Iff.rfl)
  have hcomm : (algebraMap ↥(BN.residueSubfield (algebraMap F N))
      ↥(BN.residueIntermediateField M)).comp e₁.toRingHom =
      e₂.toRingHom.comp (algebraMap (ResidueField BF) (ResidueField BM)) := by
    apply RingHom.ext; intro r; obtain ⟨a, rfl⟩ := residue_surjective r; apply Subtype.ext
    change BN.residueEmbed (algebraMap F N) (residue _ _) =
      BN.residueEmbed M.val.toRingHom (residue _ _)
    rw [residueEmbed_residue, residueEmbed_residue]; rfl
  have := BF.finiteDimensional_residueField BM
  exact finiteDimensional_of_equiv_equiv e₁ e₂ hcomm

private theorem residue_relfinrank_eq_finrank_residueField {k Ω : Type*} [Field k] [Field Ω]
    [Algebra k Ω] (B : ValuationSubring Ω) {E₁ E₂ : IntermediateField k Ω} (h : E₁ ≤ E₂) :
    let _ : Algebra E₁ E₂ := (IntermediateField.inclusion h).toRingHom.toAlgebra
    let B₂ : ValuationSubring E₂ := B.comap E₂.val.toRingHom
    let B₁ : ValuationSubring E₁ := B₂.comap (algebraMap E₁ E₂)
    IntermediateField.relfinrank (B.residueIntermediateField E₁) (B.residueIntermediateField E₂) =
      Module.finrank (ResidueField B₁) (ResidueField B₂) := by
  let ι : E₁ →+* E₂ := (IntermediateField.inclusion h).toRingHom
  let _ : Algebra E₁ E₂ := ι.toAlgebra
  let B₂ : ValuationSubring E₂ := B.comap E₂.val.toRingHom
  let B₁ : ValuationSubring E₁ := B₂.comap (algebraMap E₁ E₂)
  have hB₁ : B₁ = B.comap E₁.val.toRingHom := by
    ext x; change (E₂.val (ι x) ∈ B) ↔ E₁.val x ∈ B; rfl
  let e_base : ResidueField B₁ ≃+* ↥(B.residueIntermediateField E₁) :=
    (ResidueField.mapEquiv (ringEquivOfEq hB₁)).trans
      (B.residueFieldEquivResidueSubfield E₁.val.toRingHom)
  let e_top : ResidueField B₂ ≃+*
      ↥(IntermediateField.extendScalars (B.residueIntermediateField_mono h)) :=
    (B.residueFieldEquivResidueSubfield E₂.val.toRingHom).trans (subtypeRingEquiv fun _ ↦ Iff.rfl)
  have hcomm : (algebraMap ↥(B.residueIntermediateField E₁)
      ↥(IntermediateField.extendScalars (B.residueIntermediateField_mono h))).comp
        e_base.toRingHom =
      e_top.toRingHom.comp (algebraMap (ResidueField B₁) (ResidueField B₂)) := by
    apply RingHom.ext; intro r; obtain ⟨a, rfl⟩ := residue_surjective r; apply Subtype.ext
    change B.residueEmbed E₁.val.toRingHom (residue (B.comap E₁.val.toRingHom)
        ⟨a.1, by rw [← hB₁]; exact a.2⟩) =
      B.residueEmbed E₂.val.toRingHom (residue B₂ (algebraMap B₁ B₂ a))
    rw [residueEmbed_residue, residueEmbed_residue]; rfl
  rw [IntermediateField.relfinrank_eq_finrank_of_le (B.residueIntermediateField_mono h),
    ← Algebra.finrank_eq_of_equiv_equiv e_base e_top hcomm]

end Helpers

section DecompositionResidue

/-- In a finite Galois extension `N / F` with `BN` lying over `A`, the canonical residue-field map
from `ResidueField A` to `ResidueField (BN.comap Kd.val.toRingHom)` on the decomposition fixed
field `Kd = IntermediateField.fixedField (BN.decompositionSubgroup F)` is bijective. -/
theorem residueField_fixedField_decompositionSubgroup_bijective {F N : Type*} [Field F] [Field N]
    [Algebra F N] [FiniteDimensional F N] [IsGalois F N] (A : ValuationSubring F)
    (BN : ValuationSubring N) (hBN : BN.comap (algebraMap F N) = A) :
    let Kd := IntermediateField.fixedField (BN.decompositionSubgroup F)
    let BKd := BN.comap Kd.val.toRingHom
    have hBKd : BKd.comap (algebraMap F Kd) = A := by rw [comap_comap]; exact hBN
    have : IsLocalHom ((algebraMap F Kd).restrict A BKd fun _ hx ↦ mem_comap.mp (hBKd ▸ hx)) :=
      ValuationSubring.isLocalHom_restrict BKd (algebraMap F Kd) hBKd.symm
    Function.Bijective (IsLocalRing.ResidueField.map
      ((algebraMap F Kd).restrict A BKd fun _ hx ↦ mem_comap.mp (hBKd ▸ hx))) := by
  intro Kd BKd hBKd _
  refine ⟨RingHom.injective _, fun r ↦ ?_⟩
  obtain ⟨⟨x, hxBKd⟩, rfl⟩ := residue_surjective r
  by_cases hx_max : (⟨x, hxBKd⟩ : BKd) ∈ maximalIdeal BKd
  · exact ⟨0, by rw [map_zero, (residue_eq_zero_iff _).mpr hx_max]⟩
  have hxBN_val : BN.valuation (x : N) = 1 := by
    rw [← coe_mem_nonunits_iff, mem_nonunits_iff_or, not_or] at hx_max
    refine le_antisymm ((BN.valuation_le_one_iff _).mpr (mem_comap.mp hxBKd)) ?_
    have hinv_le : BN.valuation (x : N)⁻¹ ≤ 1 :=
      (BN.valuation_le_one_iff _).mpr (mem_comap.mp (not_not.mp hx_max.2))
    rwa [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr (BN.valuation.ne_zero_iff.mpr
      (fun h0 ↦ hx_max.1 (Subtype.ext h0))))] at hinv_le
  obtain ⟨a, ha_lt⟩ :=
    exists_valuation_sub_lt_one_of_mem_fixedField_decompositionSubgroup A BN hBN (xKd := x)
      hxBN_val
  have ha_BN : algebraMap F N a ∈ BN := by
    rw [show algebraMap F N a = (algebraMap F N a - x) + x by ring]
    exact BN.add_mem _ _ (BN.nonunits_subset ((BN.mem_nonunits_iff).mpr ha_lt))
      (mem_comap.mp hxBKd)
  refine ⟨residue A ⟨a, hBN ▸ ha_BN⟩, ?_⟩
  rw [ResidueField.map_residue, ← sub_eq_zero, ← RingHom.map_sub, residue_eq_zero_iff,
    ← coe_mem_nonunits_iff]
  change (algebraMap F Kd a - x : Kd) ∈ BKd.nonunits
  rw [mem_nonunits_comap, mem_nonunits_iff]; simpa using ha_lt

/-- In a finite Galois extension `N / F`, the ambient residue intermediate field of the
decomposition fixed field `IntermediateField.fixedField (BN.decompositionSubgroup F)` is `⊥`. -/
theorem residueIntermediateField_fixedField_decompositionSubgroup {F N : Type*} [Field F]
    [Field N] [Algebra F N] [FiniteDimensional F N] [IsGalois F N] (BN : ValuationSubring N) :
    BN.residueIntermediateField (IntermediateField.fixedField (BN.decompositionSubgroup F)) =
      ⊥ := by
  refine le_antisymm ?_ bot_le
  let A := BN.comap (algebraMap F N)
  let Kd := IntermediateField.fixedField (BN.decompositionSubgroup F)
  let BKd := BN.comap Kd.val.toRingHom
  have hBKd : BKd.comap (algebraMap F Kd) = A := by rw [comap_comap]; rfl
  have : IsLocalHom ((algebraMap F Kd).restrict A BKd fun _ hx ↦ mem_comap.mp (hBKd ▸ hx)) :=
    ValuationSubring.isLocalHom_restrict BKd (algebraMap F Kd) hBKd.symm
  have hbij := residueField_fixedField_decompositionSubgroup_bijective A BN rfl
  intro r hr
  obtain ⟨x, hx, rfl⟩ := (BN.mem_residueIntermediateField_iff Kd).mp hr
  obtain ⟨u, hu⟩ := hbij.2 (residue BKd ⟨x, hx⟩); obtain ⟨a, rfl⟩ := residue_surjective u
  rw [ResidueField.map_residue] at hu
  have h1 := congrArg (BN.residueEmbed Kd.val.toRingHom) hu
  rw [residueEmbed_residue, residueEmbed_residue] at h1
  have h_eq : residue BN ⟨x, hx⟩ = residue BN ⟨algebraMap F N a.1, mem_comap.mp a.2⟩ :=
    h1.symm
  rw [h_eq]
  exact IntermediateField.mem_bot.mpr ⟨⟨residue BN ⟨algebraMap F N a.1, mem_comap.mp a.2⟩,
    BN.residue_mem_residueSubfield (algebraMap F N) (mem_comap.mp a.2)⟩, rfl⟩

/-- When `A` has a unique extension `B` in an extension `L / K`, the underlying subring of `B`
coincides with the integral closure of `A` in `L`. -/
theorem toSubring_eq_integralClosure_of_subsingleton_extensions {K L : Type*} [Field K] [Field L]
    [Algebra K L] {A : ValuationSubring K}
    (hsub : Subsingleton (A.extensions L)) {B : ValuationSubring L}
    (hAB : B.comap (algebraMap K L) = A) : B.toSubring = (integralClosure A L).toSubring := by
  refine le_antisymm (fun x hxB ↦ ?_) (fun x hx ↦ ?_)
  · by_contra hxnot
    let S := integralClosure A L
    have : IsIntegrallyClosedIn S.toSubring L := inferInstanceAs (IsIntegrallyClosedIn S L)
    have : Algebra.IsIntegral A S :=
      ⟨fun s ↦ (isIntegral_algebraMap_iff (A := S) (B := L)).mp s.2⟩
    let eS : S ≃+* S.toSubring := subtypeRingEquiv fun _ ↦ Iff.rfl
    let J : Ideal S.toSubring := (maximalIdeal A).map (eS.toRingHom.comp (algebraMap A S))
    have hJ_jac : J ≤ Ring.jacobson S.toSubring := by
      have hmaxA : maximalIdeal A ≤ Ideal.jacobson ⊥ := by
        rw [Ideal.jacobson_bot, ringJacobson_eq_maximalIdeal]
      have hJS : (maximalIdeal A).map (algebraMap A S) ≤ Ring.jacobson S :=
        Ideal.jacobson_bot (R := S) ▸ Ideal.map_le_jacobson_of_isIntegral bot_le hmaxA
      rw [show J = ((maximalIdeal A).map (algebraMap A S)).map eS.toRingHom by rw [Ideal.map_map]]
      intro y hy
      obtain ⟨m, hm, hmy⟩ :=
        (Ideal.mem_map_iff_of_surjective eS.toRingHom eS.surjective).mp hy
      rw [← hmy, Ring.mem_jacobson_iff]; intro t
      have heq : eS (m * eS.symm t + 1) = eS m * t + 1 := Subtype.ext rfl
      exact heq ▸ ((Ring.mem_jacobson_iff.mp (hJS hm)) (eS.symm t)).map eS.toRingHom
    have hsup : Algebra.denIdeal L x ⊔ J ≠ ⊤ := fun htop ↦ by
      rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at htop
      obtain ⟨d, hd, j, hj, hdj⟩ := htop
      have hd_unit : IsUnit d := by
        rw [eq_sub_of_add_eq hdj]
        simpa [sub_eq_add_neg, add_comm] using (Ring.mem_jacobson_iff.mp (hJ_jac hj)) (-1)
      have h1_mem : (1 : S.toSubring) ∈ Algebra.denIdeal L x :=
        (Ideal.eq_top_iff_one _).mp (Ideal.eq_top_of_isUnit_mem _ hd hd_unit)
      obtain ⟨t, ht⟩ := (Algebra.mem_denIdeal_iff L).mp h1_mem
      have hxt : x = t := by
        simpa [Algebra.algebraMap_ofSubsemiring_apply] using ht
      exact hxnot (hxt ▸ t.2)
    obtain ⟨V, hSV, hxV, hJV⟩ := Subring.exists_le_valuationSubring_notMem_valuation_lt_one
      S.toSubring hsup
    have hVA : V.comap (algebraMap K L) = A :=
      (eq_of_le_of_nonunits_le (fun a ha ↦ mem_comap.mpr (hSV (S.algebraMap_mem ⟨a, ha⟩)))
        fun a ha ↦ by
          rw [mem_nonunits_comap, mem_nonunits_iff]
          exact hJV _ (Ideal.mem_map_of_mem _
            ((@coe_mem_nonunits_iff K _ A ⟨a, A.nonunits_subset ha⟩).mp ha))).symm
    have hVB : V = B := congrArg Subtype.val
      (hsub.elim ⟨V, mem_extensions_iff.mpr hVA⟩ ⟨B, mem_extensions_iff.mpr hAB⟩)
    exact hxV (hVB ▸ hxB)
  · rw [Subalgebra.mem_toSubring, mem_integralClosure_iff] at hx
    have hcl : IsIntegrallyClosedIn B.toSubring L := inferInstanceAs (IsIntegrallyClosedIn B L)
    obtain ⟨p, hp_mon, hp_eval⟩ := hx
    refine Subring.isIntegrallyClosedIn_iff.mp hcl
      ⟨p.map ((algebraMap K L).comp A.subtype |>.codRestrict B.toSubring
        fun y ↦ mem_comap.mp (hAB ▸ y.2)), hp_mon.map _, ?_⟩
    rw [eval₂_map]; exact hp_eval

/-- **Unique extension at full residue degree.** If `L / K` is finite and
`A.residueDegree B = Module.finrank K L`, then `B` is the unique valuation subring of `L`
extending `A`, `A.extensionCount L = 1`, `A.ramificationIndex B = 1`, and every unit of `L` has
the same `B`-valuation as the image of a unit of `K`. -/
theorem unique_extension_of_residueDegree_eq_finrank {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (A : ValuationSubring K) (B : ValuationSubring L)
    [A.valuation.HasExtension B.valuation] (hf : A.residueDegree B = Module.finrank K L) :
    Subsingleton (A.extensions L) ∧ A.extensionCount L = 1 ∧ A.ramificationIndex B = 1 ∧
      ∀ x : Lˣ, ∃ c : Kˣ, B.valuation (algebraMap K L (c : K)) = B.valuation (x : L) := by
  classical
  have hB_mem : B ∈ A.extensions L := (A.hasExtension_valuation_iff B).mp inferInstance
  have hsub : Subsingleton (A.extensions L) := by
    refine ⟨fun ⟨V₁, hV₁⟩ ⟨V₂, hV₂⟩ ↦ Subtype.ext ?_⟩
    let S := (A.finite_extensions (L := L)).toFinset
    have hsum : ∑ W ∈ S, W.ramificationIndexOver K * W.residueDegreeOver K ≤
        Module.finrank K L := A.toFinset_sum_ramificationIndex_mul_residueDegree_le_finrank
    have hmem_S : ∀ {V : ValuationSubring L}, V ∈ A.extensions L → V ∈ S := fun hV ↦
      (A.finite_extensions (L := L)).mem_toFinset.mpr hV
    have hterm_ge : ∀ {V : ValuationSubring L}, V ∈ A.extensions L →
        1 ≤ V.ramificationIndexOver K * V.residueDegreeOver K := fun {V} hV ↦ by
      have : A.valuation.HasExtension V.valuation := (A.hasExtension_valuation_iff V).mpr hV
      rw [← A.ramificationIndex_eq_ramificationIndexOver V,
        ← A.residueDegree_eq_residueDegreeOver V]
      exact Nat.succ_le_of_lt (Nat.mul_pos (A.ramificationIndex_pos V) (A.residueDegree_pos V))
    have hB_ge : Module.finrank K L ≤ B.ramificationIndexOver K * B.residueDegreeOver K := by
      rw [← A.ramificationIndex_eq_ramificationIndexOver B,
        ← A.residueDegree_eq_residueDegreeOver B, hf]
      exact Nat.le_mul_of_pos_left _ (A.ramificationIndex_pos B)
    have h_eq_B : ∀ V ∈ A.extensions L, V = B := fun V hV ↦ by
      by_contra hne
      have hsub2 : ({V, B} : Finset (ValuationSubring L)) ⊆ S := by
        intro W hW
        rcases Finset.mem_insert.mp hW with rfl | hWB
        · exact hmem_S hV
        · rw [Finset.mem_singleton.mp hWB]; exact hmem_S hB_mem
      have hsum2 : (V.ramificationIndexOver K * V.residueDegreeOver K) +
          (B.ramificationIndexOver K * B.residueDegreeOver K) ≤
          ∑ W ∈ S, W.ramificationIndexOver K * W.residueDegreeOver K := by
        rw [← Finset.sum_pair (f := fun W : ValuationSubring L ↦
          W.ramificationIndexOver K * W.residueDegreeOver K) hne]
        exact Finset.sum_le_sum_of_subset hsub2
      have h1V := hterm_ge hV
      omega
    exact (h_eq_B V₁ hV₁).trans (h_eq_B V₂ hV₂).symm
  have hcount : A.extensionCount L = 1 := A.extensionCount_eq_one_of_subsingleton hsub
  have he1 : A.ramificationIndex B = 1 := by
    have hmul := A.ramificationIndex_mul_residueDegree_le_finrank B; rw [hf] at hmul
    have hfin_pos : 0 < Module.finrank K L := Module.finrank_pos
    exact le_antisymm (by nlinarith) (A.one_le_ramificationIndex B)
  refine ⟨hsub, hcount, he1, fun x ↦ ?_⟩
  have htop : B.valueGroupSubgroup K = ⊤ := (A.ramificationIndex_eq_one_iff B).mp he1
  let g : B.ValueGroupˣ := Units.mk0 (B.valuation (x : L)) (B.valuation.ne_zero_iff.mpr x.ne_zero)
  obtain ⟨c, hc0, hce⟩ := (B.mem_valueGroupSubgroup_iff).mp (htop ▸ Subgroup.mem_top g)
  exact ⟨Units.mk0 c hc0, hce⟩

/-- Uniqueness of full-inertia extensions: if `L / K` is finite and `B₁, B₂ : ValuationSubring L`
both extend `A : ValuationSubring K` (`[A.valuation.HasExtension B₁.valuation]` and
`B₂.comap (algebraMap K L) = A`) with `A.residueDegree B₁ = Module.finrank K L`, then
`B₁ = B₂`. -/
theorem eq_of_residueDegree_eq_finrank {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (A : ValuationSubring K) (B₁ B₂ : ValuationSubring L)
    [A.valuation.HasExtension B₁.valuation] (hB₂ : B₂.comap (algebraMap K L) = A)
    (hf : A.residueDegree B₁ = Module.finrank K L) : B₁ = B₂ :=
  have hsub := (A.unique_extension_of_residueDegree_eq_finrank B₁ hf).1
  have hB₁ : B₁ ∈ A.extensions L := (A.hasExtension_valuation_iff B₁).mp inferInstance
  congrArg Subtype.val (hsub.elim ⟨B₁, hB₁⟩ ⟨B₂, mem_extensions_iff.mpr hB₂⟩)

end DecompositionResidue

end ValuationSubring

namespace AddValuation

section FullInertiaValueGroup

/-- Additive companion to `ValuationSubring.unique_extension_of_residueDegree_eq_finrank`: if
`f(w / v) = [L : K]` in a finite extension `L / K`, every unit `x : Lˣ` has the same `w`-value as
the image of some unit `c : Kˣ`. -/
theorem exists_algebraMap_eq_of_residueDegree_eq_finrank {K L Γ : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (w : AddValuation L (WithTop Γ))
    (hf : (w.valuationSubring.comap (algebraMap K L)).residueDegree w.valuationSubring =
      Module.finrank K L) (x : Lˣ) :
    ∃ c : Kˣ, w (algebraMap K L (c : K)) = w (x : L) := by
  let A := w.valuationSubring.comap (algebraMap K L)
  obtain ⟨c, hc⟩ := (A.unique_extension_of_residueDegree_eq_finrank w.valuationSubring hf).2.2.2 x
  refine ⟨c, ?_⟩
  have hequiv : w.toValuation.IsEquiv w.valuationSubring.valuation :=
    w.valuationSubring_toValuation ▸ Valuation.isEquiv_valuation_valuationSubring w.toValuation
  have hle₁ := (hequiv (algebraMap K L c) x).mpr hc.le
  have hle₂ := (hequiv x (algebraMap K L c)).mpr hc.symm.le
  rw [AddValuation.toValuation_apply, AddValuation.toValuation_apply, Multiplicative.ofAdd_le,
    OrderDual.toDual_le_toDual] at hle₁ hle₂
  exact le_antisymm hle₂ hle₁

/-- Additive companion to `ValuationSubring.eq_of_residueDegree_eq_finrank`: if `L / K` is finite
and two additive valuations `w₁, w₂` on `L` share the same restriction on `K` while `w₁` achieves
full residue degree `[L : K]`, then `w₁` and `w₂` have the same valuation subring. -/
theorem valuationSubring_eq_of_residueDegree_eq_finrank {K L Γ₁ Γ₂ : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [AddCommGroup Γ₁] [LinearOrder Γ₁]
    [IsOrderedAddMonoid Γ₁] [AddCommGroup Γ₂] [LinearOrder Γ₂] [IsOrderedAddMonoid Γ₂]
    (w₁ : AddValuation L (WithTop Γ₁)) (w₂ : AddValuation L (WithTop Γ₂))
    (hcomap : w₁.valuationSubring.comap (algebraMap K L) =
      w₂.valuationSubring.comap (algebraMap K L))
    (hf : (w₁.valuationSubring.comap (algebraMap K L)).residueDegree w₁.valuationSubring =
      Module.finrank K L) :
    w₁.valuationSubring = w₂.valuationSubring :=
  ValuationSubring.eq_of_residueDegree_eq_finrank
    (w₁.valuationSubring.comap (algebraMap K L)) w₁.valuationSubring w₂.valuationSubring
    hcomap.symm hf

end FullInertiaValueGroup

end AddValuation

/-! ### 2. Prime-Radical Residue Generation -/

namespace ValuationSubring

section PrimeRadical

/-- If `y ^ n = algebraMap L K a` with `n ≠ 0` and `a ∈ B.comap (algebraMap L K)`, then
`y ∈ B`. -/
theorem mem_of_pow_eq_algebraMap_mem {L K : Type*} [Field L] [Field K] [Algebra L K]
    {B : ValuationSubring K} {n : ℕ} (hn : n ≠ 0) {y : K} {a : L}
    (hy : y ^ n = algebraMap L K a) (ha : a ∈ B.comap (algebraMap L K)) : y ∈ B := by
  rw [← B.valuation_le_one_iff]; by_contra! hgt
  have hpow : 1 < B.valuation (y ^ n) := by rw [map_pow]; exact one_lt_pow₀ hgt hn
  exact (hy ▸ hpow).not_ge ((B.valuation_le_one_iff _).mpr (mem_comap.mp ha))

/-- If `y ^ n = a` with `n ≠ 0` and `B.valuation a = 1`, then `B.valuation y = 1`. -/
theorem valuation_eq_one_of_pow_eq {K : Type*} [Field K] {B : ValuationSubring K} {n : ℕ}
    (hn : n ≠ 0) {y a : K} (hy : y ^ n = a) (ha : B.valuation a = 1) : B.valuation y = 1 := by
  rcases lt_trichotomy (B.valuation y) 1 with hlt | heq | hgt
  · exact absurd ha (by rw [← hy, map_pow]; exact (pow_lt_one₀ zero_le hlt hn).ne)
  · exact heq
  · exact absurd ha (by rw [← hy, map_pow]; exact (one_lt_pow₀ hgt hn).ne')

private theorem finrank_prime_of_adjoin_pow_of_residueDegree {L K : Type*} [Field L] [Field K]
    [Algebra L K] {p : ℕ} (hp : p.Prime) {y : K} {a : L} (hy : y ^ p = algebraMap L K a)
    (hK : L⟮y⟯ = ⊤) (B : ValuationSubring K)
    (hres_deg : (B.comap (algebraMap L K)).residueDegree B = p) :
    FiniteDimensional L K ∧ Module.finrank L K = p := by
  have hint : IsIntegral L y := ⟨X ^ p - C a, monic_X_pow_sub_C a hp.ne_zero, by simp [hy]⟩
  have _ : FiniteDimensional L L⟮y⟯ := IntermediateField.adjoin.finiteDimensional hint
  have hfd : FiniteDimensional L K :=
    ((IntermediateField.topEquiv (F := L) (E := K)).symm.trans
      (IntermediateField.equivOfEq hK.symm)).symm.toLinearEquiv.finiteDimensional
  have hle_p : Module.finrank L K ≤ p := by
    rw [← IntermediateField.finrank_top' (F := L) (E := K), ← hK,
      IntermediateField.adjoin.finrank hint]
    refine (natDegree_le_of_dvd (minpoly.dvd L y (by simp [hy] : aeval y (X ^ p - C a) = 0))
      (X_pow_sub_C_ne_zero hp.pos a)).trans_eq (natDegree_X_pow_sub_C a)
  have hmul := (B.comap (algebraMap L K)).ramificationIndex_mul_residueDegree_le_finrank B
  rw [hres_deg] at hmul
  have he1 := (B.comap (algebraMap L K)).one_le_ramificationIndex B
  exact ⟨hfd, le_antisymm hle_p (by nlinarith)⟩

private theorem isSeparable_of_adjoin_pow_of_residueChar {L K : Type*} [Field L] [Field K]
    [Algebra L K] {p : ℕ} {y : K} {a : L} (hy : y ^ p = algebraMap L K a)
    (hK : L⟮y⟯ = ⊤) (ha0 : a ≠ 0) (B : ValuationSubring K)
    (hchar : (p : ResidueField (B.comap (algebraMap L K))) ≠ 0) :
    Algebra.IsSeparable L K := by
  let B_L := B.comap (algebraMap L K)
  have hpL : (p : L) ≠ 0 := fun hp0 ↦ hchar <| by
    have hpBL : (p : B_L) = 0 := Subtype.ext (by simpa using hp0)
    rw [← map_natCast (residue B_L), hpBL, map_zero]
  have hsep_y : IsSeparable L y := (separable_X_pow_sub_C a hpL ha0).of_dvd
    (minpoly.dvd L y (by simp [hy] : aeval y (X ^ p - C a) = 0))
  have _ : Algebra.IsSeparable L L⟮y⟯ :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable L K).mpr hsep_y
  exact AlgEquiv.Algebra.isSeparable ((IntermediateField.equivOfEq hK).trans
    IntermediateField.topEquiv)

private theorem exists_comap_eq_of_algHom {L K N : Type*} [Field L] [Field K] [Field N]
    [Algebra L K] [Algebra L N] [FiniteDimensional L N] (φ : K →ₐ[L] N)
    (B : ValuationSubring K) : ∃ BN : ValuationSubring N, BN.comap φ.toRingHom = B := by
  let _ : Algebra K N := φ.toRingHom.toAlgebra
  have _ : IsScalarTower L K N := IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have _ : FiniteDimensional K N := FiniteDimensional.right L K N
  exact B.exists_comap_eq (L := N)

private theorem prime_le_relfinrank_sup_fixedField {L K N : Type*} [Field L] [Field K] [Field N]
    [Algebra L K] [Algebra L N] [FiniteDimensional L N] [IsGalois L N]
    (φ : K →ₐ[L] N) (B : ValuationSubring K) (BN : ValuationSubring N)
    (hBN : BN.comap φ.toRingHom = B) (p : ℕ)
    (hres_deg : (B.comap (algebraMap L K)).residueDegree B = p) :
    let Kd := IntermediateField.fixedField (BN.decompositionSubgroup L)
    p ≤ IntermediateField.relfinrank Kd (φ.fieldRange ⊔ Kd) := by
  intro Kd
  let KN : IntermediateField L N := φ.fieldRange
  let M : IntermediateField L N := KN ⊔ Kd
  have hKN_deg : p = Module.finrank ↥(BN.residueSubfield (algebraMap L N))
      ↥(BN.residueIntermediateField KN) := by
    rw [residueDegree_def] at hres_deg
    exact hres_deg.symm.trans (residue_algHom_finrank_eq φ B BN hBN)
  have _ := residue_intermediateField_finiteDimensional BN M
  have hmono_fin : Module.finrank ↥(BN.residueSubfield (algebraMap L N))
        ↥(BN.residueIntermediateField KN) ≤
      Module.finrank ↥(BN.residueSubfield (algebraMap L N))
        ↥(BN.residueIntermediateField M) :=
    Submodule.finrank_mono (show (BN.residueIntermediateField KN).toSubalgebra.toSubmodule ≤
      (BN.residueIntermediateField M).toSubalgebra.toSubmodule from
        BN.residueIntermediateField_mono le_sup_left)
  have hfin_rel : Module.finrank ↥(BN.residueSubfield (algebraMap L N))
        ↥(BN.residueIntermediateField M) =
      IntermediateField.relfinrank (BN.residueIntermediateField Kd)
        (BN.residueIntermediateField M) := by
    rw [residueIntermediateField_fixedField_decompositionSubgroup (F := L) BN,
      IntermediateField.relfinrank_bot_left]
  rw [IntermediateField.relfinrank_eq_finrank_of_le (le_sup_right : Kd ≤ M)]
  exact (hKN_deg.trans_le hmono_fin).trans
    (hfin_rel.trans_le (BN.residue_relfinrank_le le_sup_right))

private theorem relfinrank_sup_lt_prime {L K N : Type*} [Field L] [Field K] [Field N]
    [Algebra L K] [Algebra L N] (φ : K →ₐ[L] N) (Kd : IntermediateField L N)
    {p : ℕ} (hp : p.Prime) {y : K} {a : L} (hy : y ^ p = algebraMap L K a) (ha0 : a ≠ 0)
    (hK : L⟮y⟯ = ⊤) {z' : Kd} (hz'_pow : (z' : N) ^ p = algebraMap L N a) :
    IntermediateField.relfinrank Kd (φ.fieldRange ⊔ Kd) < p := by
  let KN : IntermediateField L N := φ.fieldRange
  let M : IntermediateField L N := KN ⊔ Kd
  have hz'_ne : (z' : N) ≠ 0 := fun h0 ↦ ha0 <| (algebraMap L N).injective <| by
    rw [map_zero, ← hz'_pow, h0, zero_pow hp.ne_zero]
  have hM_ext : IntermediateField.extendScalars (le_sup_right : Kd ≤ M) = Kd⟮φ y⟯ := by
    apply le_antisymm
    · intro x hx
      let S' : IntermediateField L N := (Kd⟮φ y⟯).restrictScalars L
      have hKN_S' : KN ≤ S' := by
        let T : IntermediateField L K :=
          { toSubalgebra := S'.toSubalgebra.comap φ
            inv_mem' := fun {w} hw ↦ by change φ w⁻¹ ∈ S'; rw [map_inv₀]; exact S'.inv_mem hw }
        have hLT : L⟮y⟯ ≤ T := IntermediateField.adjoin_simple_le_iff.mpr
          (IntermediateField.mem_adjoin_simple_self Kd (φ y))
        rw [hK] at hLT; rintro u ⟨w, rfl⟩; exact hLT IntermediateField.mem_top
      exact (sup_le hKN_S' (fun w hw ↦ IntermediateField.algebraMap_mem Kd⟮φ y⟯ ⟨w, hw⟩) :
        M ≤ S') hx
    · exact IntermediateField.adjoin_simple_le_iff.mpr ((le_sup_left : KN ≤ M) ⟨y, rfl⟩)
  let ζ : N := φ y / (z' : N)
  have hM_ζ : IntermediateField.extendScalars (le_sup_right : Kd ≤ M) = Kd⟮ζ⟯ := by
    rw [hM_ext, show ζ = φ y * algebraMap Kd N (z'⁻¹) by simp [ζ, div_eq_mul_inv],
      IntermediateField.adjoin_simple_mul_algebraMap (φ y) z'⁻¹
        (inv_ne_zero fun h0 ↦ hz'_ne (congrArg Subtype.val h0))]
  have hζ_pow : ζ ^ p = 1 := by
    have hy_pow : (φ y) ^ p = algebraMap L N a := by rw [← map_pow, hy, φ.commutes]
    rw [div_pow, hy_pow, hz'_pow, div_self ((map_ne_zero (algebraMap L N)).mpr ha0)]
  have hζ_int : IsIntegral Kd ζ := ⟨X ^ p - C 1, monic_X_pow_sub_C 1 hp.ne_zero, by simp [hζ_pow]⟩
  have hfin_M : IntermediateField.relfinrank Kd M = (minpoly Kd ζ).natDegree := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le (le_sup_right : Kd ≤ M)]
    exact (IntermediateField.equivOfEq hM_ζ).toLinearEquiv.finrank_eq.trans
      (IntermediateField.adjoin.finrank hζ_int)
  rw [show φ.fieldRange ⊔ Kd = M from rfl, hfin_M]
  have hprod0 : (ζ - 1) * (∑ i ∈ Finset.range p, ζ ^ i) = 0 := by
    rw [mul_geom_sum, hζ_pow, sub_self]
  rcases mul_eq_zero.mp hprod0 with hζ1 | hsum0
  · rw [show ζ = 1 from sub_eq_zero.mp hζ1, ← map_one (algebraMap Kd N),
      minpoly.eq_X_sub_C, natDegree_X_sub_C]
    exact hp.one_lt
  · let Φ : Kd[X] := ∑ i ∈ Finset.range p, X ^ i
    have hΦ_mul : Φ * (X - C (1 : Kd)) = X ^ p - C (1 : Kd) := by
      simpa [Φ] using geom_sum_mul (X : Kd[X]) p
    have hΦ_ne : Φ ≠ 0 := fun h0 ↦ (X_pow_sub_C_ne_zero hp.pos (1 : Kd)) (by
      rw [← hΦ_mul, h0, zero_mul])
    have hΦ_deg : Φ.natDegree + 1 = p := by
      have hnd := congrArg Polynomial.natDegree hΦ_mul
      rwa [natDegree_mul hΦ_ne (X_sub_C_ne_zero 1), natDegree_X_sub_C,
        natDegree_X_pow_sub_C] at hnd
    have hle_deg := natDegree_le_of_dvd
      (minpoly.dvd Kd ζ (by simpa [Φ, map_sum, map_pow] using hsum0)) hΦ_ne
    omega

/-- In a degree-`p` radical extension `K = L(y)` (`y ^ p = a`) with `a` a `B_L`-unit,
`(p : ResidueField B_L) ≠ 0`, and `f(B / B_L) = p`, the residue of `a` has no `p`-th root in
`ResidueField B_L`. -/
theorem not_exists_pow_residue_of_prime_finrank {L K : Type*} [Field L] [Field K] [Algebra L K]
    {p : ℕ} (hp : p.Prime) {y : K} {a : L} (hy : y ^ p = algebraMap L K a) (hK : L⟮y⟯ = ⊤)
    (B : ValuationSubring K) (ha : a ∈ B.comap (algebraMap L K))
    (hu : IsUnit (⟨a, ha⟩ : B.comap (algebraMap L K)))
    (hchar : (p : ResidueField (B.comap (algebraMap L K))) ≠ 0)
    (hres_deg : (B.comap (algebraMap L K)).residueDegree B = p) :
    ∀ r : ResidueField (B.comap (algebraMap L K)),
      r ^ p ≠ residue (B.comap (algebraMap L K)) ⟨a, ha⟩ := by
  classical
  rintro r hr
  let B_L := B.comap (algebraMap L K)
  have ha0 : a ≠ 0 := fun h0 ↦
    not_isUnit_zero ((show (⟨a, ha⟩ : B_L) = 0 from Subtype.ext h0) ▸ hu)
  obtain ⟨hfd, hfin⟩ := finrank_prime_of_adjoin_pow_of_residueDegree hp hy hK B hres_deg
  have _ : Algebra.IsSeparable L K := isSeparable_of_adjoin_pow_of_residueChar hy hK ha0 B hchar
  let Lh := B_L.henselizationField
  let Bh := B_L.henselizationSubring
  let φ_L_Bh : B_L →+* Bh := (algebraMap L Lh).restrict B_L Bh
    fun _ hx ↦ B_L.algebraMap_mem_henselizationSubring_iff.mpr hx
  let a_h : Bh := φ_L_Bh ⟨a, ha⟩
  let f_h : Bh[X] := X ^ p - C a_h
  let φ_res : ResidueField B_L →+* ResidueField Bh := ResidueField.map φ_L_Bh
  let r₀ : ResidueField Bh := φ_res r
  have haeval : aeval r₀ f_h = 0 := by
    rw [aeval_sub, aeval_X_pow, aeval_C, ResidueField.algebraMap_eq,
      show r₀ ^ p = φ_res (residue B_L ⟨a, ha⟩) by dsimp only [r₀]; rw [← map_pow, hr],
      sub_eq_zero]
    dsimp only [φ_res]; rw [ResidueField.map_residue]
  have haeval_der : aeval r₀ (derivative f_h) ≠ 0 := by
    have hp_res : residue Bh (p : Bh) = φ_res (p : ResidueField B_L) := by
      dsimp only [φ_res]
      rw [← map_natCast (residue B_L), ResidueField.map_residue, map_natCast φ_L_Bh]
    rw [show derivative f_h = C (p : Bh) * X ^ (p - 1) by
        simp [f_h, derivative_sub, derivative_X_pow, derivative_C],
      aeval_mul, aeval_C, aeval_X_pow, ResidueField.algebraMap_eq, hp_res]
    refine mul_ne_zero ((map_ne_zero_iff φ_res φ_res.injective).mpr hchar)
      (pow_ne_zero _ fun hr0 ↦ ?_)
    have hpow0 : r₀ ^ p = 0 := by rw [hr0, zero_pow hp.ne_zero]
    rw [← map_pow, hr] at hpow0
    exact (residue_ne_zero_iff_isUnit _).mpr hu ((map_eq_zero_iff φ_res φ_res.injective).mp hpow0)
  have hHens :=
    ((HenselianLocalRing.TFAE Bh).out 1 2).mp (henselianLocalRing_henselizationSubring B_L)
  obtain ⟨zBh, hz_root, -⟩ :=
    hHens f_h (monic_X_pow_sub_C a_h hp.ne_zero) r₀ haeval haeval_der
  have hz_pow_Lh : (zBh : Lh) ^ p = algebraMap L Lh a := by
    have hsub : zBh ^ p = a_h := sub_eq_zero.mp (by simpa [f_h, IsRoot.def] using hz_root)
    simpa [a_h, φ_L_Bh] using congrArg (fun u : Bh ↦ (u : Lh)) hsub
  let z : SeparableClosure L := ((zBh : Lh) : SeparableClosure L)
  have hz_pow : z ^ p = algebraMap L (SeparableClosure L) a := by
    change Lh.val ((zBh : Lh) ^ p) = Lh.val (algebraMap L Lh a); rw [hz_pow_Lh]
  let ι : K →ₐ[L] SeparableClosure L := IsSepClosed.lift
  let N : FiniteGaloisIntermediateField L (SeparableClosure L) :=
    FiniteGaloisIntermediateField.adjoin L ({ι y, z} : Set (SeparableClosure L))
  have hy_N : ι y ∈ N.toIntermediateField :=
    FiniteGaloisIntermediateField.subset_adjoin L _ (Set.mem_insert _ _)
  have hz_N : z ∈ N.toIntermediateField :=
    FiniteGaloisIntermediateField.subset_adjoin L _ (Set.mem_insert_of_mem _ rfl)
  have hι_mem_N : ∀ x : K, ι x ∈ N.toIntermediateField := fun x ↦ by
    let S : IntermediateField L K :=
      { toSubalgebra := N.toIntermediateField.toSubalgebra.comap ι
        inv_mem' := fun {w} hw ↦ by
          change ι w⁻¹ ∈ N.toIntermediateField
          rw [map_inv₀]; exact N.toIntermediateField.inv_mem hw }
    have htop_S : L⟮y⟯ ≤ S := IntermediateField.adjoin_simple_le_iff.mpr hy_N
    rw [hK] at htop_S; exact htop_S IntermediateField.mem_top
  let ιN : K →ₐ[L] N :=
    { toFun := fun x ↦ ⟨ι x, hι_mem_N x⟩, map_one' := Subtype.ext (map_one ι)
      map_mul' := fun u v ↦ Subtype.ext (map_mul ι u v)
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun u v ↦ Subtype.ext (map_add ι u v)
      commutes' := fun c ↦ Subtype.ext (ι.commutes c) }
  obtain ⟨BN, hBN_K⟩ := exists_comap_eq_of_algHom ιN B
  have hBN_L : BN.comap (algebraMap L N) = B_L := by
    ext x; rw [mem_comap, ← ιN.commutes x]
    exact SetLike.ext_iff.mp hBN_K (algebraMap L K x)
  obtain ⟨B_sep, hB_sep_comap, hLh_eq, -⟩ := exists_sepClosure_henselization_spec B_L
  let BN' : ValuationSubring N := B_sep.comap N.toIntermediateField.val.toRingHom
  have hBN'_L : BN'.comap (algebraMap L N) = B_L := by
    rw [comap_comap]; exact hB_sep_comap
  obtain ⟨σ, hσ⟩ := exists_algEquiv_comap_eq (hBN_L.trans hBN'_L.symm)
  let zN : N := ⟨z, hz_N⟩
  have hzN_fixed : zN ∈ IntermediateField.fixedField (BN'.decompositionSubgroup L) :=
    (IntermediateField.mem_fixedField_iff _ _).mpr fun σ₀ hσ₀ ↦ by
      obtain ⟨τ, hτD, hτN⟩ := exists_lift_decompositionSubgroup_of_finiteGalois B_sep N hσ₀
      refine Subtype.ext ?_
      have hz_fixed : z ∈ IntermediateField.fixedField (B_sep.decompositionSubgroup L) := by
        rw [← hLh_eq]; exact zBh.1.2
      exact (by rw [← hτN, AlgEquiv.restrictNormalHom_apply] :
        (σ₀ zN : SeparableClosure L) = τ z).trans
        ((IntermediateField.mem_fixedField_iff _ _).mp hz_fixed τ hτD)
  let Kd : IntermediateField L N := IntermediateField.fixedField (BN.decompositionSubgroup L)
  have hz'_Kd : σ⁻¹ zN ∈ Kd := (IntermediateField.mem_fixedField_iff _ _).mpr fun δ hδ ↦ by
    have hconj : σ * δ * σ⁻¹ ∈ BN'.decompositionSubgroup L := by
      rw [mem_decompositionSubgroup_iff]; intro w
      have hσ_mem : ∀ u : N, σ u ∈ BN' ↔ u ∈ BN := fun u ↦ SetLike.ext_iff.mp hσ u
      change σ (δ (σ⁻¹ w)) ∈ BN' ↔ w ∈ BN'
      rw [hσ_mem, (mem_decompositionSubgroup_iff BN δ).mp hδ (σ⁻¹ w), ← hσ_mem,
        ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    have hact := (IntermediateField.mem_fixedField_iff _ _).mp hzN_fixed (σ * δ * σ⁻¹) hconj
    change δ (σ⁻¹ zN) = σ⁻¹ zN; apply σ.injective
    calc σ (δ (σ⁻¹ zN)) = (σ * δ * σ⁻¹) zN := rfl
      _ = zN := hact
      _ = (σ * σ⁻¹) zN := by rw [mul_inv_cancel, AlgEquiv.one_apply]
      _ = σ (σ⁻¹ zN) := rfl
  let z' : Kd := ⟨σ⁻¹ zN, hz'_Kd⟩
  have hz'_pow : (z' : N) ^ p = algebraMap L N a := by
    change (σ⁻¹ zN) ^ p = algebraMap L N a
    rw [← map_pow, ← (σ⁻¹).commutes a]
    exact congrArg (⇑σ⁻¹) (Subtype.ext (by simpa [zN] using hz_pow))
  exact ((prime_le_relfinrank_sup_fixedField ιN B BN hBN_K p hres_deg).trans_lt
    (relfinrank_sup_lt_prime ιN Kd hp hy ha0 hK hz'_pow)).false

/-- In a degree-`p` radical extension `K = L(y)` (`y ^ p = a`) with `a` a `B_L`-unit,
`(p : ResidueField B_L) ≠ 0`, and `f(B / B_L) = p`, the residue of `y` generates `ResidueField B`
over `ResidueField B_L`. -/
theorem residueField_adjoin_root_eq_top {L K : Type*} [Field L] [Field K] [Algebra L K]
    {p : ℕ} (hp : p.Prime) {y : K} {a : L} (hy : y ^ p = algebraMap L K a) (hK : L⟮y⟯ = ⊤)
    (B : ValuationSubring K) (ha : a ∈ B.comap (algebraMap L K))
    (hu : IsUnit (⟨a, ha⟩ : B.comap (algebraMap L K)))
    (hchar : (p : ResidueField (B.comap (algebraMap L K))) ≠ 0)
    (hres_deg : (B.comap (algebraMap L K)).residueDegree B = p) :
    IntermediateField.adjoin (ResidueField (B.comap (algebraMap L K)))
      ({residue B ⟨y, mem_of_pow_eq_algebraMap_mem hp.ne_zero hy ha⟩} :
        Set (ResidueField B)) = ⊤ := by
  let B_L := B.comap (algebraMap L K)
  let hyB := mem_of_pow_eq_algebraMap_mem hp.ne_zero hy ha
  let ybar : ResidueField B := residue B ⟨y, hyB⟩
  have _ : IsSimpleOrder (IntermediateField (ResidueField B_L) (ResidueField B)) :=
    IntermediateField.isSimpleOrder_of_finrank_prime _ _ (by
      rw [← residueDegree_def]
      change (B.comap (algebraMap L K)).residueDegree B = p at hres_deg
      rw [hres_deg]; exact hp)
  rcases eq_bot_or_eq_top (IntermediateField.adjoin (ResidueField B_L)
      ({ybar} : Set (ResidueField B))) with hbot | htop
  · exfalso
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp
      (hbot ▸ IntermediateField.mem_adjoin_simple_self (ResidueField B_L) ybar)
    have hrp : algebraMap (ResidueField B_L) (ResidueField B) (r ^ p) =
        algebraMap (ResidueField B_L) (ResidueField B) (residue B_L ⟨a, ha⟩) := by
      rw [map_pow, hr, (map_pow (residue B) ⟨y, hyB⟩ p).symm,
        (Subtype.ext hy : (⟨y, hyB⟩ : B) ^ p = algebraMap B_L B ⟨a, ha⟩),
        ResidueField.algebraMap_residue]
    exact not_exists_pow_residue_of_prime_finrank hp hy hK B ha hu hchar hres_deg r
      ((algebraMap (ResidueField B_L) (ResidueField B)).injective hrp)
  · exact htop

/-- Ambient-lattice prime-radical residue generation: if `K = L(y)` inside `Ω / k` with
`y ^ p = a` (`a ∈ L`, `B.valuation a = 1`), `(p : ResidueField B) ≠ 0`, and
`[Kv : Lv] = p`, then `Kv = Lv(residue B y)` inside `ResidueField B`. -/
theorem residueIntermediateField_adjoin_root_eq {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (B : ValuationSubring Ω) {L K : IntermediateField k Ω} {p : ℕ} (hp : p.Prime)
    {y : Ω} {a : L} (hy : y ^ p = (a : Ω)) (hK : L⟮y⟯.restrictScalars k = K)
    (ha : B.valuation (a : Ω) = 1) (hchar : (p : ResidueField B) ≠ 0)
    (hres_deg : IntermediateField.relfinrank (B.residueIntermediateField L)
      (B.residueIntermediateField K) = p) :
    (IntermediateField.adjoin ↥(B.residueIntermediateField L)
      ({residue B ⟨y, (B.valuation_le_one_iff y).mp
        (valuation_eq_one_of_pow_eq hp.ne_zero hy ha).le⟩} :
        Set (ResidueField B))).restrictScalars ↥(B.residueSubfield (algebraMap k Ω)) =
      B.residueIntermediateField K := by
  have hLK : L ≤ K := fun x hx ↦ hK ▸ IntermediateField.algebraMap_mem L⟮y⟯ ⟨x, hx⟩
  let hyB : y ∈ B := (B.valuation_le_one_iff y).mp
    (valuation_eq_one_of_pow_eq hp.ne_zero hy ha).le
  have hyK : y ∈ K := hK ▸ IntermediateField.mem_adjoin_simple_self L y
  let _ : Algebra L K := (IntermediateField.inclusion hLK).toRingHom.toAlgebra
  let yK : K := ⟨y, hyK⟩
  have hyK_pow : yK ^ p = algebraMap L K a := Subtype.ext hy
  have hLK_top : L⟮yK⟯ = ⊤ := by
    refine le_antisymm _root_.le_top fun ⟨x, hx⟩ _ ↦ ?_
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff L x).mp
      (show x ∈ L⟮y⟯ from by change x ∈ L⟮y⟯.restrictScalars k; rw [hK]; exact hx)
    have haev : ∀ P : L[X], (aeval yK P : Ω) = aeval y P := fun P ↦ by
      change K.val.toRingHom (eval₂ (algebraMap L K) yK P) = eval₂ (algebraMap L Ω) y P
      rw [Polynomial.hom_eval₂]; rfl
    refine (IntermediateField.mem_adjoin_simple_iff L ⟨x, hx⟩).mpr ⟨r, s, Subtype.ext ?_⟩
    change x = (aeval yK r / aeval yK s : Ω); rw [haev r, haev s]; exact hrs
  let B_K : ValuationSubring K := B.comap K.val.toRingHom
  let B_L : ValuationSubring L := B_K.comap (algebraMap L K)
  have haL : a ∈ B_L := mem_comap.mpr (mem_comap.mpr (by
    change (K.val (algebraMap L K a)) ∈ B; exact (B.valuation_le_one_iff _).mp ha.le))
  have ha_unit : IsUnit (⟨a, haL⟩ : B_L) := by
    have ha_inv_mem : a⁻¹ ∈ B_L := mem_comap.mpr (mem_comap.mpr (by
      change (K.val (algebraMap L K a⁻¹)) ∈ B; rw [← B.valuation_le_one_iff]
      change B.valuation ((a : Ω)⁻¹) ≤ 1; rw [map_inv₀, ha, inv_one]))
    exact isUnit_iff_exists_inv.mpr ⟨⟨a⁻¹, ha_inv_mem⟩, Subtype.ext (mul_inv_cancel₀ fun h0 ↦ by
      have h1 := ha
      rw [show (a : Ω) = 0 from congrArg (fun u : L ↦ (u : Ω)) h0, map_zero] at h1
      exact zero_ne_one h1)⟩
  have hcharL : (p : ResidueField B_L) ≠ 0 := fun hp0 ↦ hchar <| by
    have h1 : B.residueEmbed K.val.toRingHom
        (algebraMap (ResidueField B_L) (ResidueField B_K) (p : ResidueField B_L)) =
        (p : ResidueField B) := by simp only [map_natCast]
    rw [hp0, map_zero, map_zero] at h1; exact h1.symm
  have hdeg_LK : B_L.residueDegree B_K = p := by
    rw [residueDegree_def, ← residue_relfinrank_eq_finrank_residueField B hLK]; exact hres_deg
  have htop_K := residueField_adjoin_root_eq_top hp hyK_pow hLK_top B_K haL ha_unit hcharL hdeg_LK
  let Sadj : IntermediateField ↥(B.residueIntermediateField L) (ResidueField B) :=
    IntermediateField.adjoin ↥(B.residueIntermediateField L)
      ({residue B ⟨y, hyB⟩} : Set (ResidueField B))
  refine le_antisymm ?_ ?_
  · exact fun _ hr ↦ (IntermediateField.adjoin_simple_le_iff.mpr
      ((B.mem_residueIntermediateField_iff K).mpr ⟨yK, hyB, rfl⟩) :
        Sadj ≤ IntermediateField.extendScalars (B.residueIntermediateField_mono hLK)) hr
  · intro r hr
    obtain ⟨xK, hxK_B, rfl⟩ := (B.mem_residueIntermediateField_iff K).mp hr
    obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_simple_iff (ResidueField B_L)
      (residue B_K ⟨xK, hxK_B⟩)).mp (htop_K ▸ IntermediateField.mem_top)
    have hmap : ∀ (R : (ResidueField B_L)[X]),
        B.residueEmbed K.val.toRingHom
          (aeval (residue B_K ⟨yK, mem_of_pow_eq_algebraMap_mem hp.ne_zero hyK_pow haL⟩) R) ∈
          Sadj := fun R ↦ by
      induction R using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add]; exact Sadj.add_mem hp₁ hp₂
      | monomial n c =>
        rw [aeval_monomial, map_mul, map_pow]
        have hc_mem : B.residueEmbed K.val.toRingHom
            (algebraMap (ResidueField B_L) (ResidueField B_K) c) ∈
            B.residueIntermediateField L := by
          obtain ⟨⟨u, hu⟩, rfl⟩ := residue_surjective c
          rw [ResidueField.algebraMap_residue, residueEmbed_residue]
          exact (B.mem_residueIntermediateField_iff L).mpr ⟨u, hu, rfl⟩
        have hy_emb : B.residueEmbed K.val.toRingHom
            (residue B_K ⟨yK, mem_of_pow_eq_algebraMap_mem hp.ne_zero hyK_pow haL⟩) =
            residue B ⟨y, hyB⟩ := by rw [residueEmbed_residue]; rfl
        rw [hy_emb]
        exact Sadj.mul_mem (IntermediateField.algebraMap_mem Sadj ⟨_, hc_mem⟩)
          (pow_mem (IntermediateField.mem_adjoin_simple_self
            ↥(B.residueIntermediateField L) (residue B ⟨y, hyB⟩)) n)
    have hdiv := congrArg (B.residueEmbed K.val.toRingHom) hPQ
    rw [residueEmbed_residue, map_div₀] at hdiv
    change _ ∈ Sadj; rw [show residue B ⟨xK.1, hxK_B⟩ = _ from hdiv]
    exact Sadj.div_mem (hmap P) (hmap Q)

end PrimeRadical

end ValuationSubring

namespace AddValuation

section PrimeRadical

/-- Additive valuation companion to `ValuationSubring.residueIntermediateField_adjoin_root_eq`. -/
theorem residueIntermediateField_adjoin_root_eq {k Ω Γ : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] (w : AddValuation Ω (WithTop Γ))
    {L K : IntermediateField k Ω} {p : ℕ} (hp : p.Prime) {y : Ω} {a : L}
    (hy : y ^ p = (a : Ω)) (hK : L⟮y⟯.restrictScalars k = K) (ha : w (a : Ω) = 0)
    (hchar : (p : w.ResidueField) ≠ 0)
    (hres_deg : IntermediateField.relfinrank (w.residueIntermediateField L)
      (w.residueIntermediateField K) = p) :
    ∃ hyB : y ∈ w.valuationSubring,
      (IntermediateField.adjoin ↥(w.residueIntermediateField L)
        ({residue w.valuationSubring ⟨y, hyB⟩} : Set w.ResidueField)).restrictScalars
          ↥(w.residueSubfield (algebraMap k Ω)) = w.residueIntermediateField K := by
  have hequiv : w.toValuation.IsEquiv w.valuationSubring.valuation :=
    w.valuationSubring_toValuation ▸ Valuation.isEquiv_valuation_valuationSubring w.toValuation
  have ha1 : w.valuationSubring.valuation (a : Ω) = 1 := by
    have h1 : w.toValuation (a : Ω) = w.toValuation 1 := by
      rw [AddValuation.toValuation_apply, AddValuation.toValuation_apply, ha, w.map_one]
    exact le_antisymm
      ((hequiv _ 1).mp h1.le |>.trans_eq w.valuationSubring.valuation.map_one)
      (w.valuationSubring.valuation.map_one.symm.trans_le ((hequiv 1 _).mp h1.symm.le))
  have hyB : y ∈ w.valuationSubring := (w.valuationSubring.valuation_le_one_iff y).mp
    (ValuationSubring.valuation_eq_one_of_pow_eq hp.ne_zero hy ha1).le
  exact ⟨hyB, ValuationSubring.residueIntermediateField_adjoin_root_eq
    w.valuationSubring hp hy hK ha1 hchar hres_deg⟩

end PrimeRadical

end AddValuation

/-! ### 3. Concrete Non-Vacuity Witness over `ℚ` -/

namespace ValuationSubring

section Witnesses

private theorem irreducible_X_sq_sub_two_rat : Irreducible (X ^ 2 - C 2 : ℚ[X]) := by
  have hmon : (X ^ 2 - C 2 : ℚ[X]).Monic := monic_X_pow_sub_C 2 (by decide)
  have hdeg : (X ^ 2 - C 2 : ℚ[X]).natDegree = 2 := natDegree_X_pow_sub_C (n := 2) (a := (2 : ℚ))
  rw [Monic.irreducible_iff_natDegree' hmon]
  refine ⟨fun h1 ↦ by
      have := congrArg Polynomial.natDegree h1; rw [hdeg, natDegree_one] at this; omega,
    fun p q _ hq hpq hmem ↦ ?_⟩
  rw [hdeg, Finset.mem_Ioc] at hmem
  have hq1 : q.natDegree = 1 := by omega
  have hq_eq : q = X + C (q.coeff 0) := by
    have h1 := eq_X_add_C_of_natDegree_le_one hq1.le
    rwa [← hq1, hq.coeff_natDegree, map_one, one_mul] at h1
  have hroot : (q.coeff 0) ^ 2 = 2 := by
    simpa [eval_sub, eval_pow, sub_eq_zero] using
      (show (X ^ 2 - C 2 : ℚ[X]).eval (-q.coeff 0) = 0 by rw [← hpq, hq_eq]; simp)
  set r : ℚ := q.coeff 0
  have hnum : r.num ^ 2 = 2 * (r.den : ℤ) ^ 2 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    calc (r.num : ℚ) ^ 2 = (r * r.den) ^ 2 := by rw [Rat.mul_den_eq_num]
      _ = r ^ 2 * r.den ^ 2 := by ring
      _ = 2 * r.den ^ 2 := by rw [hroot]
  have h2_dvd_sq : (2 : ℤ) ∣ r.num ^ 2 := ⟨(r.den : ℤ) ^ 2, hnum⟩
  have h2_prime : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  obtain ⟨k, hk⟩ := h2_prime.dvd_of_dvd_pow h2_dvd_sq
  have hden_eq : (r.den : ℤ) ^ 2 = 2 * k ^ 2 := by
    have : (2 * k) ^ 2 = 2 * (r.den : ℤ) ^ 2 := hk ▸ hnum; linarith
  have h2_dvd_den : (2 : ℤ) ∣ (r.den : ℤ) := h2_prime.dvd_of_dvd_pow ⟨k ^ 2, hden_eq⟩
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
    (Int.natCast_dvd.mp ⟨k, hk⟩) (Int.natCast_dvd_natCast.mp h2_dvd_den) r.reduced

private theorem not_pow_sq_two_residue_ratFive :
    ∀ r : ResidueField ratFiveValuationSubring,
      r ^ 2 ≠ residue ratFiveValuationSubring
        ⟨2, mem_ratFiveValuationSubring_iff.mpr (by decide)⟩ := by
  intro r hr
  obtain ⟨⟨q, hq⟩, rfl⟩ := residue_surjective r
  rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
    maximalIdeal_ratFiveValuationSubring, Ideal.mem_span_singleton] at hr
  obtain ⟨⟨k, hk⟩, hdiff⟩ := hr
  have hq_eq : q ^ 2 - 2 = 5 * k := congrArg Subtype.val hdiff
  have hqden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hkden : (k.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.den_nz
  have hint_eq : (q.num ^ 2 - 2 * (q.den : ℤ) ^ 2) * (k.den : ℤ) =
      5 * k.num * (q.den : ℤ) ^ 2 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    calc ((q.num : ℚ) ^ 2 - 2 * (q.den : ℚ) ^ 2) * (k.den : ℚ)
        = (q ^ 2 - 2) * (q.den : ℚ) ^ 2 * (k.den : ℚ) := by
            rw [← Rat.mul_den_eq_num q]; ring
      _ = (5 * k) * (q.den : ℚ) ^ 2 * (k.den : ℚ) := by rw [hq_eq]
      _ = 5 * (k.num : ℚ) * (q.den : ℚ) ^ 2 := by rw [← Rat.mul_den_eq_num k]; ring
  have h5_dvd : (5 : ℤ) ∣ (q.num ^ 2 - 2 * (q.den : ℤ) ^ 2) * (k.den : ℤ) :=
    ⟨k.num * (q.den : ℤ) ^ 2, by linarith⟩
  have h5p : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)
  have h5_not_k : ¬ (5 : ℤ) ∣ (k.den : ℤ) := fun hd ↦
    (mem_ratFiveValuationSubring_iff.mp hk) (Int.natCast_dvd_natCast.mp hd)
  obtain ⟨m, hm⟩ := (h5p.dvd_or_dvd h5_dvd).resolve_right h5_not_k
  have hz : ((q.num : ZMod 5) ^ 2 - 2 * ((q.den : ℕ) : ZMod 5) ^ 2) = 0 := by
    have h1 : (((q.num ^ 2 - 2 * (q.den : ℤ) ^ 2 : ℤ) : ZMod 5)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr ⟨m, hm⟩
    push_cast at h1; exact h1
  have hqden5 : ((q.den : ℕ) : ZMod 5) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact mem_ratFiveValuationSubring_iff.mp hq
  have hnone : ∀ a b : ZMod 5, b ≠ 0 → a ^ 2 - 2 * b ^ 2 ≠ 0 := by decide
  exact hnone (q.num : ZMod 5) ((q.den : ℕ) : ZMod 5) hqden5 hz

/-- Non-trivial full-inertia and prime-radical witness over `ℚ`: in `L = ℚ(√2)` over
`ratFiveValuationSubring` (`ℤ_{(5)}`), an extension `B` of `ratFiveValuationSubring` exists, and
every such `B` has `f(B / ℤ_{(5)}) = 2 = [L : ℚ]`, `e = 1`, `extensionCount L = 1`, coincides
with the integral closure of `ℤ_{(5)}` in `L`, and has `ResidueField B` generated over
`ResidueField ℤ_{(5)}` by the residue of `√2`. -/
theorem inertia_witness_ratFiveValuationSubring_adjoinRoot_two :
    ∃ h_irr : Irreducible (X ^ 2 - C 2 : ℚ[X]),
      let _ : Fact (Irreducible (X ^ 2 - C 2 : ℚ[X])) := ⟨h_irr⟩
      let L := AdjoinRoot (X ^ 2 - C 2 : ℚ[X])
      let O := ratFiveValuationSubring
      (∃ B : ValuationSubring L, B.comap (algebraMap ℚ L) = O) ∧
      ∀ (B : ValuationSubring L) [O.valuation.HasExtension B.valuation],
        O.extensionCount L = 1 ∧
        O.ramificationIndex B = 1 ∧
        O.residueDegree B = 2 ∧
        Subsingleton (O.extensions L) ∧
        B.toSubring = (integralClosure O L).toSubring ∧
        (∀ r : ResidueField O,
          r ^ 2 ≠ residue O ⟨2, mem_ratFiveValuationSubring_iff.mpr (by decide)⟩) ∧
        ∃ hyB : AdjoinRoot.root (X ^ 2 - C 2 : ℚ[X]) ∈ B,
          IntermediateField.adjoin (ResidueField O)
            ({residue B ⟨AdjoinRoot.root (X ^ 2 - C 2 : ℚ[X]), hyB⟩} :
              Set (ResidueField B)) = ⊤ := by
  refine ⟨irreducible_X_sq_sub_two_rat, ?_⟩
  let _ : Fact (Irreducible (X ^ 2 - C 2 : ℚ[X])) := ⟨irreducible_X_sq_sub_two_rat⟩
  let L := AdjoinRoot (X ^ 2 - C 2 : ℚ[X])
  let O := ratFiveValuationSubring
  have hfd : FiniteDimensional ℚ L :=
    (AdjoinRoot.powerBasis irreducible_X_sq_sub_two_rat.ne_zero).finite
  have hfin : Module.finrank ℚ L = 2 := by
    rw [(AdjoinRoot.powerBasis irreducible_X_sq_sub_two_rat.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim]; compute_degree!
  refine ⟨O.exists_comap_eq, fun B _ ↦ ?_⟩
  let y : L := AdjoinRoot.root (X ^ 2 - C 2 : ℚ[X])
  have hy2 : y ^ 2 = algebraMap ℚ L 2 := sub_eq_zero.mp <| by
    have h0 := AdjoinRoot.eval₂_root (X ^ 2 - C 2 : ℚ[X])
    simpa [y, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] using h0
  have hAB : B.comap (algebraMap ℚ L) = O :=
    mem_extensions_iff.mp ((O.hasExtension_valuation_iff B).mp inferInstance)
  have h2O : (2 : ℚ) ∈ O := mem_ratFiveValuationSubring_iff.mpr (by decide)
  have h2B : (2 : ℚ) ∈ B.comap (algebraMap ℚ L) := hAB.symm ▸ h2O
  have hyB : y ∈ B := mem_of_pow_eq_algebraMap_mem (by decide) hy2 h2B
  have _ : FiniteDimensional (ResidueField O) (ResidueField B) :=
    O.finiteDimensional_residueField B
  have hres_ne1 : O.residueDegree B ≠ 1 := by
    intro hf1
    have hsurj : Function.Surjective (algebraMap (ResidueField O) (ResidueField B)) :=
      (O.residueDegree_eq_one_iff_surjective B).mp hf1
    obtain ⟨r, hr⟩ := hsurj (residue B ⟨y, hyB⟩)
    have hrp : algebraMap (ResidueField O) (ResidueField B) (r ^ 2) =
        algebraMap (ResidueField O) (ResidueField B) (residue O ⟨2, h2O⟩) := by
      have hy_alg : (⟨y, hyB⟩ : B) ^ 2 = algebraMap O B ⟨2, h2O⟩ := Subtype.ext hy2
      rw [map_pow, hr, ← map_pow (residue B), hy_alg, ResidueField.algebraMap_residue]
    exact not_pow_sq_two_residue_ratFive r
      ((algebraMap (ResidueField O) (ResidueField B)).injective hrp)
  have hle : O.residueDegree B ≤ 2 := by
    have hmul := O.ramificationIndex_mul_residueDegree_le_finrank B
    have he := O.one_le_ramificationIndex B
    rw [hfin] at hmul; nlinarith
  have hf2 : O.residueDegree B = 2 := by
    have hpos := O.one_le_residueDegree B; omega
  have hf_rank : O.residueDegree B = Module.finrank ℚ L := hf2.trans hfin.symm
  obtain ⟨hsub, hcount, he1, _⟩ := O.unique_extension_of_residueDegree_eq_finrank B hf_rank
  have hint_cl := toSubring_eq_integralClosure_of_subsingleton_extensions hsub hAB
  have hadjO : IntermediateField.adjoin (ResidueField O)
      ({residue B ⟨y, hyB⟩} : Set (ResidueField B)) = ⊤ := by
    have _ : IsSimpleOrder (IntermediateField (ResidueField O) (ResidueField B)) :=
      IntermediateField.isSimpleOrder_of_finrank_prime _ _
        (by rw [← residueDegree_def, hf2]; exact Nat.prime_two)
    rcases eq_bot_or_eq_top (IntermediateField.adjoin (ResidueField O)
        ({residue B ⟨y, hyB⟩} : Set (ResidueField B))) with hbot | htop
    · exfalso
      obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp
        (hbot ▸ IntermediateField.mem_adjoin_simple_self (ResidueField O) (residue B ⟨y, hyB⟩))
      have hrp : algebraMap (ResidueField O) (ResidueField B) (r ^ 2) =
          algebraMap (ResidueField O) (ResidueField B) (residue O ⟨2, h2O⟩) := by
        have hy_alg : (⟨y, hyB⟩ : B) ^ 2 = algebraMap O B ⟨2, h2O⟩ := Subtype.ext hy2
        rw [map_pow, hr, ← map_pow (residue B), hy_alg, ResidueField.algebraMap_residue]
      exact not_pow_sq_two_residue_ratFive r
        ((algebraMap (ResidueField O) (ResidueField B)).injective hrp)
    · exact htop
  exact ⟨hcount, he1, hf2, hsub, hint_cl, not_pow_sq_two_residue_ratFive, hyB, hadjO⟩

end Witnesses

end ValuationSubring
