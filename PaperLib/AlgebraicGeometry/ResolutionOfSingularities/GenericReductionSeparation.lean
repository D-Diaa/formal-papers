/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.FieldModelTransfer
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SkodaMultiplier
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.ReesFlatness
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.LogResolutionFormula
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.LogDiscrepancyBound
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Hironaka
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.DivisorBaseChange
import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Comparison
import PaperLib.AlgebraicGeometry.Divisor.VarietyDivisor.CanonicalDivisor
import PaperLib.AlgebraicGeometry.MinimalModelProgram.CrepantModification
import PaperLib.AlgebraicGeometry.Cohomology.AlgebraSpreading
import PaperLib.Meta.Megatheorem
import TauCeti.RingTheory.Spectrum.Prime.GenericFreeness

/-!
# Uniform Generic Separation of Distinct Multiplier Ideals on Fibers

This module proves that for an integral model `(M, I_A)` of a nonzero ideal sheaf `I ≠ ⊥` on a
smooth algebraic variety `X` over a characteristic-zero field `K` (over a finitely generated
`ℤ`-subalgebra `A ⊆ K`), there exists a single nonzero element `a : A` such that whenever
`X.multiplierIdeal K I α ≠ X.multiplierIdeal K I β` (`0 ≤ α, β`), their generic reductions
`M.genericReduction (X.multiplierIdeal K I α) t` and
`M.genericReduction (X.multiplierIdeal K I β) t` remain distinct at every point
`t ∈ PrimeSpectrum.basicOpen a`.

## Proof Architecture

1. **Prime-Divisor Primary Property** (`primeDivisorIdeal_pow_map_mem_and_primary`):
   On a fixed log resolution `f : Y ⟶ X` of `(X, I)`, every multiplier ideal is a finite
   intersection of pushforwards `(Y.primeDivisorIdeal (y i) ^ d_i).map f`. For an affine open
   `W` of `X`, multiplication by a section outside the prime ideal of `f (y i)` reflects
   membership in `((Y.primeDivisorIdeal (y i) ^ d_i).map f).ideal W`.
2. **Uniform Separation over `FractionRing A`**
   (`exists_basicOpen_genericReduction_ne_of_isFractionRing`):
   Combining Skoda's theorem (`exists_skoda_bound_of_isSmoothVarietyOver`), Rees-algebra uniform
   flatness (`exists_basicOpen_flat_quot_pow_mul`), saturation transfer
   (`flat_baseChange_quot_of_le_of_map_eq_fractionRing`), and fixed-support Nakayama nonvanishing
   (`nontrivial_tensor_of_annihilator_le_prime`), we obtain a single nonzero `a : A` separating all
   distinct multiplier ideals simultaneously on `PrimeSpectrum.basicOpen a`.
3. **General Field Transfer** (`exists_basicOpen_genericReduction_ne`):
   Transfers from `FractionRing A` to arbitrary characteristic-zero fields `K` via
   `exists_fractionRing_model_transfer`.

## References

* N. Hara and K.-I. Yoshida, *A generalization of tight closure and multiplier ideals*, Trans.
  Amer. Math. Soc. **355** (2003), no. 8, 3143–3174, DOI `10.1090/S0002-9947-03-03285-9`,
  §6.1 and Theorem 6.8(2).
* R. Lazarsfeld, *Positivity in Algebraic Geometry. II*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3), vol. 49, Springer-Verlag, Berlin, 2004, ISBN `978-3-540-22534-8`,
  DOI `10.1007/978-3-642-18810-7`, §9.2 and §9.6.
-/

public section

namespace PaperLib.AlgebraicGeometry.ResolutionOfSingularities

open _root_.AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

/-! ### 1. Prime-Divisor Primary Lemma -/

section PrimeDivisorPrimary

private lemma primeDivisorIdeal_pow_isEffectiveCartier {Z : Scheme.{u}}
    [IsRegular Z] (z : CodimensionOnePoint Z) (m : ℕ) :
    (Z.primeDivisorIdeal z ^ m).IsEffectiveCartier := by
  let D : Scheme.IdealSheafData.effectiveCartierSubmonoid Z :=
    ⟨Z.primeDivisorIdeal z, Scheme.IdealSheafData.mem_effectiveCartierSubmonoid_iff.mpr
      (primeDivisorIdeal_isEffectiveCartier z)⟩
  exact Scheme.IdealSheafData.mem_effectiveCartierSubmonoid_iff.mp
    (by simpa only [Scheme.IdealSheafData.coe_pow_effectiveCartierSubmonoid] using (D ^ m).2)

private lemma primeDivisorIdeal_pow_toWeilDivisor {Z : Scheme.{u}} [IsIntegral Z]
    [IsNoetherian Z] [IsRegular Z] (z : CodimensionOnePoint Z) (m : ℕ) :
    (primeDivisorIdeal_pow_isEffectiveCartier z m).toCartierDivisor.toWeilDivisor =
      m • WeilDivisor.ofPoint z := by
  have hC : (primeDivisorIdeal_pow_isEffectiveCartier z m).toCartierDivisor =
      m • (primeDivisorIdeal_isEffectiveCartier z).toCartierDivisor := by
    induction m with
    | zero =>
      simp only [zero_smul]
      exact (Scheme.IdealSheafData.IsEffectiveCartier.toCartierDivisor_congr _
        (Scheme.IdealSheafData.isEffectiveCartier_top Z) (pow_zero _)).trans
        Scheme.IdealSheafData.toCartierDivisor_top
    | succ k ih =>
      rw [add_smul, one_smul, ← ih]
      exact (Scheme.IdealSheafData.IsEffectiveCartier.toCartierDivisor_congr _
        (TauCeti.isEffectiveCartier_mul (primeDivisorIdeal_pow_isEffectiveCartier z k)
          (primeDivisorIdeal_isEffectiveCartier z)) (pow_succ _ k)).trans
        (Scheme.IdealSheafData.toCartierDivisor_mul _ _)
  rw [hC, ← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_nsmul,
    Scheme.CartierDivisor.toWeilDivisorHom_apply,
    primeDivisorIdeal_toCartierDivisor_toWeilDivisor]

/-- Characterization of sections of `(Y.primeDivisorIdeal y ^ d).map f` over an affine open `W` of
`X`, showing both that the ideal is `⊤` when `f y ∉ W` and that multiplication by a section
outside the prime ideal of `f y` reflects membership. -/
private lemma primeDivisorIdeal_pow_map_mem_and_primary {X Y : Scheme.{u}}
    [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y] [IsRegular Y]
    (f : Y ⟶ X) [QuasiCompact f] (y : CodimensionOnePoint Y) (d : ℕ)
    (W : X.affineOpens) :
    (f y.1 ∉ W.1 → ((Y.primeDivisorIdeal y ^ d).map f).ideal W = ⊤) ∧
    (∀ (hyW : f y.1 ∈ W.1) (u s : Γ(X, W.1)),
      u ∉ (W.2.primeIdealOf ⟨f y.1, hyW⟩).asIdeal →
      u * s ∈ ((Y.primeDivisorIdeal y ^ d).map f).ideal W →
      s ∈ ((Y.primeDivisorIdeal y ^ d).map f).ideal W) := by
  have hmem_Y : ∀ (V : Y.affineOpens) (t : Γ(Y, V.1)),
      t ∈ (Y.primeDivisorIdeal y ^ d).ideal V ↔
        ∀ (hyV : y.1 ∈ V.1),
          let _ : Nonempty V.1 := ⟨⟨y.1, hyV⟩⟩
          t = 0 ∨ (d : ℤ) ≤ Y.ord (Y.germToFunctionField V.1 t) y.1 := fun V t ↦ by
    have hEC := primeDivisorIdeal_pow_isEffectiveCartier y d
    have hEy := hEC.isEffective_toCartierDivisor
    rw [← hEC.idealSheaf_isEffective_toCartierDivisor, hEy.mem_idealSheaf_ideal_iff,
      Scheme.CartierDivisor.sections_eq_toWeilDivisor_of_isNormalScheme,
      SchemeWeilDivisor.mem_sections]
    have hneg : (-hEC.toCartierDivisor).toWeilDivisor = -(d • WeilDivisor.ofPoint y) := by
      rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_neg,
        Scheme.CartierDivisor.toWeilDivisorHom_apply, primeDivisorIdeal_pow_toWeilDivisor]
    rw [hneg]
    constructor
    · intro h hyV
      have _ : Nonempty V.1 := ⟨⟨y.1, hyV⟩⟩
      rcases h y hyV with h0 | hle
      · rw [Scheme.rationalFunctionsEquiv_toRationalFunctions_app] at h0
        left; exact (map_eq_zero_iff _ (Y.germToFunctionField_injective V.1)).mp h0
      · rw [Scheme.rationalFunctionsEquiv_toRationalFunctions_app] at hle
        right
        simpa [WeilDivisor.coeff_neg, WeilDivisor.coeff_nsmul, WeilDivisor.coeff_ofPoint_self]
          using hle
    · intro h z hzV
      have _ : Nonempty V.1 := ⟨⟨z.1, hzV⟩⟩
      rw [Scheme.rationalFunctionsEquiv_toRationalFunctions_app]
      by_cases ht0 : t = 0
      · left; rw [ht0, map_zero]
      right
      by_cases hzy : z = y
      · subst hzy
        simpa [WeilDivisor.coeff_neg, WeilDivisor.coeff_nsmul, WeilDivisor.coeff_ofPoint_self]
          using (h hzV).resolve_left ht0
      · simp only [WeilDivisor.coeff_neg, WeilDivisor.coeff_nsmul,
          WeilDivisor.coeff_ofPoint_of_ne hzy, mul_zero, neg_zero]
        rw [← Y.algebraMap_germ_eq_germToFunctionField hzV t]
        exact Scheme.ord_algebraMap_stalk_nonneg z.2 specializes_rfl _
  have hmem_map : ∀ (s : Γ(X, W.1)),
      s ∈ ((Y.primeDivisorIdeal y ^ d).map f).ideal W ↔
        ∀ (V : Y.affineOpens) (hVW : V.1 ≤ f ⁻¹ᵁ W.1),
          f.appLE W.1 V.1 hVW s ∈ (Y.primeDivisorIdeal y ^ d).ideal V := fun s ↦ by
    let J := Y.primeDivisorIdeal y ^ d
    constructor
    · intro hs V hVW
      have hcm := Scheme.IdealSheafData.comap_map_le J f V
      rw [Scheme.IdealSheafData.ideal_comap_of_le _ f W V hVW] at hcm
      exact hcm (Ideal.mem_map_of_mem (f.appLE W.1 V.1 hVW).hom hs)
    · intro h
      change s ∈ (J.subschemeι ≫ f).ker.ideal W
      rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
      apply J.subscheme.IsSheaf.section_ext
      intro z hz
      have hfz : f (J.subschemeι z) ∈ W.1 := hz
      obtain ⟨_, ⟨V, hV, rfl⟩, hzV, hVW⟩ :=
        Y.isBasis_affineOpens.exists_subset_of_mem_open hfz (f ⁻¹ᵁ W.1).isOpen
      have hVW' : V ≤ f ⁻¹ᵁ W.1 := hVW
      have hle : J.subschemeι ⁻¹ᵁ V ≤ (J.subschemeι ≫ f) ⁻¹ᵁ W.1 :=
        fun _ hw ↦ hVW' hw
      refine ⟨J.subschemeι ⁻¹ᵁ V, hle, hzV, ?_⟩
      rw [map_zero]
      have hmemV : (f.appLE W.1 V hVW').hom s ∈ J.ideal ⟨V, hV⟩ := h ⟨V, hV⟩ hVW'
      rw [← J.ker_subschemeι, Scheme.Hom.ker_apply, RingHom.mem_ker] at hmemV
      have hcomp : ((J.subschemeι ≫ f).app W.1 ≫
          J.subscheme.presheaf.map (homOfLE hle).op) =
          f.appLE W.1 V hVW' ≫ J.subschemeι.app V := by
        rw [← Scheme.Hom.appLE_eq_app (f := J.subschemeι) (U := V),
          Scheme.Hom.appLE_comp_appLE J.subschemeι f W.1 V
            (J.subschemeι ⁻¹ᵁ V) hVW' le_rfl]
        rfl
      calc (J.subscheme.presheaf.map (homOfLE hle).op)
            (((J.subschemeι ≫ f).app W.1) s)
        _ = (J.subschemeι.app V) ((f.appLE W.1 V hVW) s) :=
            ConcreteCategory.congr_hom hcomp s
        _ = 0 := hmemV
  constructor
  · intro hnotW
    rw [eq_top_iff]
    intro s _
    rw [hmem_map]
    intro V hVW
    rw [hmem_Y]
    intro hyV
    exact absurd (hVW hyV) hnotW
  · intro hyW u s hu hus
    rw [hmem_map] at hus ⊢
    intro V hVW
    rw [hmem_Y]
    intro hyV
    have _ : Nonempty V.1 := ⟨⟨y.1, hyV⟩⟩
    have _ : Nonempty W.1 := ⟨⟨f y.1, hyW⟩⟩
    have husV := (hmem_Y V (f.appLE W.1 V.1 hVW (u * s))).mp (hus V hVW) hyV
    by_cases hs0 : f.appLE W.1 V.1 hVW s = 0
    · left; exact hs0
    right
    have hu_unit_X : IsUnit (X.presheaf.germ W.1 (f y.1) hyW u) :=
      (X.mem_basicOpen' u ⟨f y.1, hyW⟩).mp
        ((W.2.mem_basicOpen_iff_notMem_primeIdealOf ⟨f y.1, hyW⟩ u).mpr hu)
    have hu_unit_Y : IsUnit (Y.presheaf.germ V.1 y.1 hyV (f.appLE W.1 V.1 hVW u)) := by
      have hcomm : f.appLE W.1 V.1 hVW ≫ Y.presheaf.germ V.1 y.1 hyV =
          X.presheaf.germ W.1 (f y.1) hyW ≫ f.stalkMap y.1 := by
        simp only [Scheme.Hom.appLE, Category.assoc, Y.presheaf.germ_res']
        exact (Scheme.Hom.germ_stalkMap f W.1 y.1 hyW).symm
      have hcomm_u := ConcreteCategory.congr_hom hcomm u
      change Y.presheaf.germ V.1 y.1 hyV (f.appLE W.1 V.1 hVW u) =
        (f.stalkMap y.1).hom (X.presheaf.germ W.1 (f y.1) hyW u) at hcomm_u
      rw [hcomm_u]
      exact hu_unit_X.map (f.stalkMap y.1).hom
    have huV_ne : f.appLE W.1 V.1 hVW u ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hu_unit_Y
      exact not_isUnit_zero hu_unit_Y
    have hgu_ne : Y.germToFunctionField V.1 (f.appLE W.1 V.1 hVW u) ≠ 0 :=
      (map_ne_zero_iff _ (Y.germToFunctionField_injective V.1)).mpr huV_ne
    have hgs_ne : Y.germToFunctionField V.1 (f.appLE W.1 V.1 hVW s) ≠ 0 :=
      (map_ne_zero_iff _ (Y.germToFunctionField_injective V.1)).mpr hs0
    have hord_u : Y.ord (Y.germToFunctionField V.1 (f.appLE W.1 V.1 hVW u)) y.1 = 0 := by
      rw [← Y.algebraMap_germ_eq_germToFunctionField hyV,
        Scheme.ord_algebraMap_stalk_eq_zero_iff y.2 specializes_rfl hu_unit_Y.ne_zero]
      simp [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hu_unit_Y]
    have hus_ne : f.appLE W.1 V.1 hVW (u * s) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero huV_ne hs0
    have hord_us := husV.resolve_left hus_ne
    rw [map_mul, map_mul, Y.ord_mul hgu_ne hgs_ne, hord_u, zero_add] at hord_us
    exact hord_us

end PrimeDivisorPrimary

/-! ### 2. Main Uniform Separation Theorems -/

section MainSeparation

/-- Comap along a ring equivalence preserves ideal products. -/
private lemma ideal_comap_mul_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) (B₁ B₂ : Ideal S) :
    B₁.comap e.toRingHom * B₂.comap e.toRingHom = (B₁ * B₂).comap e.toRingHom := by
  have hmap : ∀ B : Ideal S, B.comap e.toRingHom = B.map e.symm.toRingHom := fun B ↦ by
    ext z
    rw [Ideal.mem_comap]
    constructor
    · intro hz
      simpa [e.symm_apply_apply] using Ideal.mem_map_of_mem e.symm.toRingHom hz
    · intro hz
      have h2 := Ideal.mem_map_of_mem e.toRingHom hz
      rw [Ideal.map_map, e.toRingHom_comp_symm_toRingHom, Ideal.map_id] at h2
      exact h2
  rw [hmap B₁, hmap B₂, hmap (B₁ * B₂), Ideal.map_mul]

/-- Comap along a ring equivalence preserves ideal powers. -/
private lemma ideal_comap_pow_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) (B : Ideal S) (k : ℕ) :
    (B.comap e.toRingHom) ^ k = (B ^ k).comap e.toRingHom := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ih, ideal_comap_mul_ringEquiv]

/-- Fixed-support generic nonvanishing on a model affine chart `U`: for any point `x ∈ X`, there
exists a nonzero `a : A` such that whenever `x ∈ M.toModel ⁻¹ᵁ U`, the fiber quotient
`κ(t) ⊗[A] (Γ(M.model, U) ⧸ 𝔭_x)` is nontrivial for all `t ∈ basicOpen a`. -/
private lemma exists_basicOpen_support_nontrivial {K : Type u} [Field K]
    {A : Subalgebra ℤ K} [IsNoetherianRing A] [IsFractionRing A K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (M : X.ModelOver K A)
    [IsAffineHom M.toModel] (U : M.model.affineOpens) (x : X) :
    ∃ a : A, a ≠ 0 ∧
      ∀ (hxW : x ∈ M.toModel ⁻¹ᵁ U.1) (t : PrimeSpectrum A),
        t ∈ PrimeSpectrum.basicOpen a →
        let _ : Algebra A Γ(M.model, U.1) :=
          ((Scheme.ΓSpecIso (.of A)).inv ≫
            M.proj.appLE ⊤ U.1 (M.proj.preimage_top ▸ le_top)).hom.toAlgebra
        let W : X.affineOpens := ⟨M.toModel ⁻¹ᵁ U.1, IsAffineHom.isAffine_preimage U.1 U.2⟩
        let 𝔭 : Ideal Γ(M.model, U.1) :=
          Ideal.comap (M.toModel.app U.1).hom (W.2.primeIdealOf ⟨x, hxW⟩).asIdeal
        let _ : t.asIdeal.IsPrime := t.isPrime
        Nontrivial (t.asIdeal.ResidueField ⊗[A] (Γ(M.model, U.1) ⧸ 𝔭)) := by
  classical
  by_cases hxW : x ∈ M.toModel ⁻¹ᵁ U.1
  · let _ : Algebra A Γ(M.model, U.1) :=
      ((Scheme.ΓSpecIso (.of A)).inv ≫
        M.proj.appLE ⊤ U.1 (M.proj.preimage_top ▸ le_top)).hom.toAlgebra
    have _ : Algebra.FiniteType A Γ(M.model, U.1) :=
      Scheme.Hom.finiteType_ΓSpecIso_inv_comp_appLE M.proj U.2
    let R_A := Γ(M.model, U.1)
    let W : X.affineOpens := ⟨M.toModel ⁻¹ᵁ U.1, IsAffineHom.isAffine_preimage U.1 U.2⟩
    let P_x : Ideal Γ(X, W.1) := (W.2.primeIdealOf ⟨x, hxW⟩).asIdeal
    let 𝔭 : Ideal R_A := Ideal.comap (M.toModel.app U.1).hom P_x
    let Q_p := R_A ⧸ 𝔭
    have _ : Module.Finite R_A Q_p :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ R_A 𝔭).toLinearMap
        Ideal.Quotient.mk_surjective
    obtain ⟨eK, heK⟩ := pullbackAffineOpenTensorEquiv M.isPullback_toModel U
    let incK : R_A →+* K ⊗[A] R_A :=
      (Algebra.TensorProduct.includeRight (R := A) (A := K) (B := R_A)).toRingHom
    have hhomK : (M.toModel.app U.1).hom = eK.toRingHom.comp incK := by
      ext d; exact (heK d).symm
    have hKp_nt : Nontrivial (K ⊗[A] Q_p) := by
      let _ : Algebra A (Γ(X, W.1) ⧸ P_x) :=
        (((Ideal.Quotient.mk P_x).comp (M.toModel.app U.1).hom).comp
          (algebraMap A R_A)).toAlgebra
      let incL : K →+* K ⊗[A] R_A :=
        (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := K) (B := R_A)).toRingHom
      let f_K : K →ₐ[A] (Γ(X, W.1) ⧸ P_x) :=
        { toRingHom := (Ideal.Quotient.mk P_x).comp (eK.toRingHom.comp incL)
          commutes' := fun a ↦ by
            change Ideal.Quotient.mk P_x (eK ((algebraMap A K a) ⊗ₜ[A] (1 : R_A))) =
              Ideal.Quotient.mk P_x ((M.toModel.app U.1).hom (algebraMap A R_A a))
            congr 1
            rw [hhomK, RingHom.comp_apply]
            change eK ((algebraMap A K a) ⊗ₜ[A] (1 : R_A)) =
              eK ((1 : K) ⊗ₜ[A] algebraMap A R_A a)
            congr 1
            rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
              ← Algebra.algebraMap_eq_smul_one] }
      let f_p : Q_p →ₐ[A] (Γ(X, W.1) ⧸ P_x) :=
        Ideal.Quotient.liftₐ 𝔭
          { toRingHom := (Ideal.Quotient.mk P_x).comp (M.toModel.app U.1).hom
            commutes' := fun _ ↦ rfl }
          fun r hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hr
      let φ_nt : (K ⊗[A] Q_p) →ₐ[A] (Γ(X, W.1) ⧸ P_x) :=
        Algebra.TensorProduct.productMap f_K f_p
      have _ : Nontrivial (Γ(X, W.1) ⧸ P_x) :=
        Ideal.Quotient.nontrivial_iff.mpr (W.2.primeIdealOf ⟨x, hxW⟩).isPrime.ne_top
      exact ⟨⟨1, 0, fun h10 ↦ one_ne_zero (α := Γ(X, W.1) ⧸ P_x)
        (by simpa [map_one, map_zero] using congrArg φ_nt h10)⟩⟩
    have hbot : (⊥ : Ideal A) ∈ minimalPrimes A :=
      ⟨⟨Ideal.isPrime_bot, le_rfl⟩, fun _ _ _ ↦ bot_le⟩
    have hnhds := Module.freeLocus_mem_nhds_of_mem_minimalPrimes (A := A) (B := R_A) Q_p hbot
    rw [PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff] at hnhds
    obtain ⟨_, ⟨a, rfl⟩, ha_bot, ha_sub⟩ := hnhds
    have ha_ne : a ≠ 0 := by
      have h1 : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈
          PrimeSpectrum.basicOpen a := ha_bot
      rw [PrimeSpectrum.mem_basicOpen] at h1
      exact fun h0 ↦ h1 (h0 ▸ Submodule.zero_mem _)
    refine ⟨a, ha_ne, fun _ t hta ↦ ?_⟩
    let _ : t.asIdeal.IsPrime := t.isPrime
    let κ : Type u := t.asIdeal.ResidueField
    let A_t := Localization.AtPrime t.asIdeal
    have hAt_free : Module.Free A_t (A_t ⊗[A] Q_p) :=
      (Module.mem_freeLocus_iff_tensor t A_t).mp (ha_sub hta)
    have hAtK_unit : ∀ u : t.asIdeal.primeCompl, IsUnit (algebraMap A K u) := fun u ↦ by
      refine IsUnit.mk0 _ fun h0 ↦ u.2 ?_
      have hu0 : (u : A) = 0 := (IsFractionRing.injective A K) (h0.trans (map_zero _).symm)
      exact hu0 ▸ t.asIdeal.zero_mem
    let _ : Algebra A_t K :=
      (IsLocalization.lift (M := t.asIdeal.primeCompl) hAtK_unit).toAlgebra
    have _ : IsScalarTower A A_t K :=
      IsScalarTower.of_algebraMap_eq fun s ↦ (IsLocalization.lift_eq hAtK_unit s).symm
    exact nontrivial_residue_of_free_of_fractionRing (A := A) (K := K) (A_t := A_t) (κ := κ)
      (M := Q_p) hKp_nt hAt_free
  · exact ⟨1, one_ne_zero, fun h _ _ ↦ absurd h hxW⟩

/-- Flatness transfer to the scheme-theoretic closure ideal `L₁ = (J₁.map M.toModel).ideal U`
from a Skoda factorization `J₁ = I ^ n * J₀` and Rees flatness of `L₀ = I_A^n * (J₀.map)`. -/
private lemma flat_closure_quot_of_skoda_fac {K : Type u} [Field K]
    {A : Subalgebra ℤ K} [IsFractionRing A K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (M : X.ModelOver K A) [IsAffineHom M.toModel]
    {I : X.IdealSheafData} {I_A : M.model.IdealSheafData} (hmod : M.IsIdealModel I I_A)
    (U : M.model.affineOpens) {J₁ J₀ : X.IdealSheafData} {n : ℕ}
    (hJ₁_fac : J₁ = I ^ n * J₀) (t : PrimeSpectrum A)
    (hL₀_flat :
      let _ : Algebra A Γ(M.model, U.1) :=
        ((Scheme.ΓSpecIso (.of A)).inv ≫
          M.proj.appLE ⊤ U.1 (M.proj.preimage_top ▸ le_top)).hom.toAlgebra
      Module.Flat (Localization.AtPrime t.asIdeal)
        (Localization.AtPrime t.asIdeal ⊗[A]
          (Γ(M.model, U.1) ⧸ (I_A.ideal U ^ n * (J₀.map M.toModel).ideal U)))) :
    let _ : Algebra A Γ(M.model, U.1) :=
      ((Scheme.ΓSpecIso (.of A)).inv ≫
        M.proj.appLE ⊤ U.1 (M.proj.preimage_top ▸ le_top)).hom.toAlgebra
    Module.Flat (Localization.AtPrime t.asIdeal)
      (Localization.AtPrime t.asIdeal ⊗[A]
        (Γ(M.model, U.1) ⧸ (J₁.map M.toModel).ideal U)) := by
  classical
  let W_U : X.Opens := M.toModel ⁻¹ᵁ U.1
  have hW_aff : IsAffineOpen W_U := IsAffineHom.isAffine_preimage U.1 U.2
  let W : X.affineOpens := ⟨W_U, hW_aff⟩
  let _ : Algebra A Γ(M.model, U.1) :=
    ((Scheme.ΓSpecIso (.of A)).inv ≫
      M.proj.appLE ⊤ U.1 (M.proj.preimage_top ▸ le_top)).hom.toAlgebra
  let R_A := Γ(M.model, U.1)
  let L₁ : Ideal R_A := (J₁.map M.toModel).ideal U
  have hL₁_eq : L₁ = Ideal.comap (M.toModel.app U.1).hom (J₁.ideal W) := by
    have _ : QuasiCompact M.toModel := inferInstance
    exact J₁.ideal_map M.toModel U hW_aff
  obtain ⟨eK, heK⟩ := pullbackAffineOpenTensorEquiv M.isPullback_toModel U
  let incK : R_A →+* K ⊗[A] R_A :=
    (Algebra.TensorProduct.includeRight (R := A) (A := K) (B := R_A)).toRingHom
  have hhomK : (M.toModel.app U.1).hom = eK.toRingHom.comp incK := by
    ext z; exact (heK z).symm
  have hL₁_map : L₁.map incK = (J₁.ideal W).comap eK.toRingHom := by
    rw [hL₁_eq, hhomK, ← Ideal.comap_comap]
    exact ideal_map_comap_eq_self_of_isFractionRing (A := A) (K := K)
      ((J₁.ideal W).comap eK.toRingHom)
  let L₀ : Ideal R_A := I_A.ideal U ^ n * (J₀.map M.toModel).ideal U
  have hL₀_le_L₁ : L₀ ≤ L₁ := by
    have hpow_le : I_A ^ n * J₀.map M.toModel ≤ (I ^ n * J₀).map M.toModel := by
      rw [Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.comap_mul,
        Scheme.IdealSheafData.comap_pow, hmod]
      exact fun V ↦ by
        rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_mul,
          Pi.mul_apply, Pi.mul_apply]
        exact Ideal.mul_mono_right ((Scheme.IdealSheafData.comap_map_le _ _) V)
    have hU_le := hpow_le U
    rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Scheme.IdealSheafData.ideal_pow,
      Pi.pow_apply] at hU_le
    simpa only [L₀, L₁, hJ₁_fac] using hU_le
  have hL₀_map : L₀.map incK = L₁.map incK := by
    have hI_map : (I_A.ideal U).map incK = (I.ideal W).comap eK.toRingHom := by
      have hcomap : (I_A.ideal U).map (M.toModel.app U.1).hom = I.ideal W := by
        have h := congrArg (fun S : X.IdealSheafData ↦ S.ideal W) hmod
        rw [Scheme.IdealSheafData.ideal_comap_of_le I_A M.toModel U W le_rfl,
          Scheme.Hom.appLE_eq_app] at h
        exact h
      rw [hhomK, ← Ideal.map_map] at hcomap
      ext z
      rw [Ideal.mem_comap, ← hcomap]
      constructor
      · intro hz; exact Ideal.mem_map_of_mem eK.toRingHom hz
      · intro hz
        have h1 := Ideal.mem_map_of_mem eK.symm.toRingHom hz
        rw [Ideal.map_map, eK.symm_toRingHom_comp_toRingHom, Ideal.map_id] at h1
        simpa using h1
    have hJ₀_map : ((J₀.map M.toModel).ideal U).map incK =
        (J₀.ideal W).comap eK.toRingHom := by
      have _ : QuasiCompact M.toModel := inferInstance
      rw [J₀.ideal_map M.toModel U hW_aff, hhomK, ← Ideal.comap_comap]
      exact ideal_map_comap_eq_self_of_isFractionRing (A := A) (K := K)
        ((J₀.ideal W).comap eK.toRingHom)
    rw [hL₁_map]
    dsimp only [L₀]
    rw [Ideal.map_mul, Ideal.map_pow, hI_map, hJ₀_map,
      ideal_comap_pow_ringEquiv eK, ideal_comap_mul_ringEquiv eK]
    congr 1
    have hfacW := congrArg (fun S : X.IdealSheafData ↦ S.ideal W) hJ₁_fac
    rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Scheme.IdealSheafData.ideal_pow,
      Pi.pow_apply] at hfacW
    exact hfacW.symm
  exact flat_baseChange_quot_of_le_of_map_eq_fractionRing hL₀_le_L₁ hL₀_map t hL₀_flat

/-- If the base-changed model ideals fail `L₁ ⊗ κ ≤ L₂ ⊗ κ` on an affine chart `U`, then
`¬ M.genericReduction J₁ t ≤ M.genericReduction J₂ t`. -/
private lemma not_le_genericReduction_of_not_map_le_tensor {K : Type u} [Field K]
    {A : Subalgebra ℤ K} {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (M : X.ModelOver K A) (U : M.model.affineOpens) {J₁ J₂ : X.IdealSheafData}
    (t : Spec (.of A))
    (hnot_map :
      let _ : Algebra A Γ(M.model, U.1) :=
        ((Scheme.ΓSpecIso (.of A)).inv ≫
          M.proj.appLE ⊤ U.1 (M.proj.preimage_top ▸ le_top)).hom.toAlgebra
      let _ : t.asIdeal.IsPrime := t.isPrime
      ¬ ((J₁.map M.toModel).ideal U).map
          (Algebra.TensorProduct.includeRight (R := A)
            (A := t.asIdeal.ResidueField) (B := Γ(M.model, U.1))).toRingHom ≤
        ((J₂.map M.toModel).ideal U).map
          (Algebra.TensorProduct.includeRight (R := A)
            (A := t.asIdeal.ResidueField) (B := Γ(M.model, U.1))).toRingHom) :
    ¬ M.genericReduction J₁ t ≤ M.genericReduction J₂ t := by
  let _ : Algebra A Γ(M.model, U.1) :=
    ((Scheme.ΓSpecIso (.of A)).inv ≫
      M.proj.appLE ⊤ U.1 (M.proj.preimage_top ▸ le_top)).hom.toAlgebra
  let _ : t.asIdeal.IsPrime := t.isPrime
  let κ : Type u := t.asIdeal.ResidueField
  let R_A := Γ(M.model, U.1)
  let L₁ : Ideal R_A := (J₁.map M.toModel).ideal U
  let L₂ : Ideal R_A := (J₂.map M.toModel).ideal U
  intro hle_fib
  have _ : IsAffineHom (M.proj.fiberι t) := isAffineHom_fiberι M t
  have hUt_aff : IsAffineOpen (M.proj.fiberι t ⁻¹ᵁ U.1) :=
    IsAffineHom.isAffine_preimage U.1 U.2
  let U_t : (M.fiber t).affineOpens := ⟨M.proj.fiberι t ⁻¹ᵁ U.1, hUt_aff⟩
  obtain ⟨et, het⟩ :=
    pullbackAffineOpenTensorEquiv (B := κ) (isPullback_fiber_residueField M t) U
  have hhomt : ((M.proj.fiberι t).app U.1).hom =
      et.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := A) (A := κ) (B := R_A)).toRingHom := by
    ext z; exact (het z).symm
  have hle_U : (M.genericReduction J₁ t).ideal U_t ≤ (M.genericReduction J₂ t).ideal U_t :=
    hle_fib U_t
  rw [Scheme.ModelOver.genericReduction_def, Scheme.ModelOver.genericReduction_def,
    Scheme.IdealSheafData.ideal_comap_of_le (J₁.map M.toModel) (M.proj.fiberι t) U U_t le_rfl,
    Scheme.IdealSheafData.ideal_comap_of_le (J₂.map M.toModel) (M.proj.fiberι t) U U_t le_rfl,
    Scheme.Hom.appLE_eq_app, hhomt, ← Ideal.map_map, ← Ideal.map_map] at hle_U
  apply hnot_map
  intro x hx
  have hx' : et x ∈ (L₂.map
      (Algebra.TensorProduct.includeRight (R := A) (A := κ) (B := R_A)).toRingHom).map
      et.toRingHom :=
    hle_U (Ideal.mem_map_of_mem et.toRingHom hx)
  have hmem := Ideal.mem_map_of_mem et.symm.toRingHom hx'
  rw [Ideal.map_map, et.symm_toRingHom_comp_toRingHom, Ideal.map_id] at hmem
  simpa using hmem

/-- Nontriviality of the fiber-tensored quotient `κ(t) ⊗[A] (L₁ / L₂)` on an affine chart `U`
witnessed by a prime divisor `y i` from the primary decomposition of `J₂`. -/
private lemma exists_witness_submod_nontrivial {K : Type u} [Field K]
    {A : Subalgebra ℤ K} [IsNoetherianRing A] [IsFractionRing A K]
    {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral Y]
    [IsNormalScheme Y] [IsNoetherian Y] [IsRegular Y]
    (M : X.ModelOver K A) [IsAffineHom M.toModel]
    (f : Y ⟶ X) [QuasiCompact f]
    (U : M.model.affineOpens) {J₁ J₂ : X.IdealSheafData}
    (hJU_not : ¬ J₁.ideal ⟨M.toModel ⁻¹ᵁ U.1, IsAffineHom.isAffine_preimage U.1 U.2⟩ ≤
      J₂.ideal ⟨M.toModel ⁻¹ᵁ U.1, IsAffineHom.isAffine_preimage U.1 U.2⟩)
    {m : ℕ} (y : Fin m → CodimensionOnePoint Y) (d : Fin m → ℕ)
    (hJ₂_eq_sheaf : J₂ = ⨅ i : Fin m, (Y.primeDivisorIdeal (y i) ^ d i).map f)
    (t : Spec (.of A))
    (hsupp : ∀ (i : Fin m) (hyW : f (y i).1 ∈ M.toModel ⁻¹ᵁ U.1),
      let _ : Algebra A Γ(M.model, U.1) :=
        ((Scheme.ΓSpecIso (.of A)).inv ≫
          M.proj.appLE ⊤ U.1 (M.proj.preimage_top ▸ le_top)).hom.toAlgebra
      let W : X.affineOpens := ⟨M.toModel ⁻¹ᵁ U.1, IsAffineHom.isAffine_preimage U.1 U.2⟩
      let 𝔭 : Ideal Γ(M.model, U.1) :=
        Ideal.comap (M.toModel.app U.1).hom (W.2.primeIdealOf ⟨f (y i).1, hyW⟩).asIdeal
      let _ : t.asIdeal.IsPrime := t.isPrime
      Nontrivial (t.asIdeal.ResidueField ⊗[A] (Γ(M.model, U.1) ⧸ 𝔭))) :
    let _ : Algebra A Γ(M.model, U.1) :=
      ((Scheme.ΓSpecIso (.of A)).inv ≫
        M.proj.appLE ⊤ U.1 (M.proj.preimage_top ▸ le_top)).hom.toAlgebra
    let _ : t.asIdeal.IsPrime := t.isPrime
    Nontrivial (t.asIdeal.ResidueField ⊗[A]
      Submodule.map ((J₂.map M.toModel).ideal U).mkQ ((J₁.map M.toModel).ideal U)) := by
  classical
  let W_U : X.Opens := M.toModel ⁻¹ᵁ U.1
  have hW_aff : IsAffineOpen W_U := IsAffineHom.isAffine_preimage U.1 U.2
  let W : X.affineOpens := ⟨W_U, hW_aff⟩
  let _ : Algebra A Γ(M.model, U.1) :=
    ((Scheme.ΓSpecIso (.of A)).inv ≫
      M.proj.appLE ⊤ U.1 (M.proj.preimage_top ▸ le_top)).hom.toAlgebra
  have _ : Algebra.FiniteType A Γ(M.model, U.1) :=
    Scheme.Hom.finiteType_ΓSpecIso_inv_comp_appLE M.proj U.2
  have _ : IsNoetherianRing Γ(M.model, U.1) :=
    Algebra.FiniteType.isNoetherianRing A Γ(M.model, U.1)
  let R_A := Γ(M.model, U.1)
  let L₁ : Ideal R_A := (J₁.map M.toModel).ideal U
  let L₂ : Ideal R_A := (J₂.map M.toModel).ideal U
  have hL₁_eq : L₁ = Ideal.comap (M.toModel.app U.1).hom (J₁.ideal W) := by
    have _ : QuasiCompact M.toModel := inferInstance
    exact J₁.ideal_map M.toModel U hW_aff
  have hL₂_eq : L₂ = Ideal.comap (M.toModel.app U.1).hom (J₂.ideal W) := by
    have _ : QuasiCompact M.toModel := inferInstance
    exact J₂.ideal_map M.toModel U hW_aff
  obtain ⟨eK, heK⟩ := pullbackAffineOpenTensorEquiv M.isPullback_toModel U
  let incK : R_A →+* K ⊗[A] R_A :=
    (Algebra.TensorProduct.includeRight (R := A) (A := K) (B := R_A)).toRingHom
  have hhomK : (M.toModel.app U.1).hom = eK.toRingHom.comp incK := by
    ext z; exact (heK z).symm
  have hL₁_map : L₁.map incK = (J₁.ideal W).comap eK.toRingHom := by
    rw [hL₁_eq, hhomK, ← Ideal.comap_comap]
    exact ideal_map_comap_eq_self_of_isFractionRing (A := A) (K := K)
      ((J₁.ideal W).comap eK.toRingHom)
  let _ : t.asIdeal.IsPrime := t.isPrime
  let κ : Type u := t.asIdeal.ResidueField
  have hJ₂_eq : J₂.ideal W =
      ⨅ i : Fin m, ((Y.primeDivisorIdeal (y i) ^ d i).map f).ideal W := by
    have h := congrArg (fun S : X.IdealSheafData ↦ S.ideal W) hJ₂_eq_sheaf
    simpa using h
  have hex_i : ∃ i : Fin m,
      ¬ J₁.ideal W ≤ ((Y.primeDivisorIdeal (y i) ^ d i).map f).ideal W := by
    by_contra hall
    push Not at hall
    apply hJU_not
    rw [hJ₂_eq]
    exact le_iInf hall
  obtain ⟨i, hi_not⟩ := hex_i
  have hprim := primeDivisorIdeal_pow_map_mem_and_primary f (y i) (d i) W
  have hyW : f (y i).1 ∈ W_U := by
    by_contra hnotW
    exact hi_not (by rw [hprim.1 hnotW]; exact le_top)
  let P_i : Ideal Γ(X, W.1) := (W.2.primeIdealOf ⟨f (y i).1, hyW⟩).asIdeal
  let 𝔭_i : Ideal R_A := Ideal.comap (M.toModel.app U.1).hom P_i
  have hex_r₀ : ∃ r₀ ∈ L₁,
      (M.toModel.app U.1).hom r₀ ∉ ((Y.primeDivisorIdeal (y i) ^ d i).map f).ideal W := by
    by_contra hall
    push Not at hall
    apply hi_not
    have hL₁_map_hom : L₁.map (M.toModel.app U.1).hom = J₁.ideal W := by
      rw [hhomK, ← Ideal.map_map, hL₁_map]
      refine le_antisymm Ideal.map_comap_le fun z hz ↦ ?_
      have h1 : eK.symm z ∈ (J₁.ideal W).comap eK.toRingHom := by
        rw [Ideal.mem_comap]; simpa using hz
      simpa using Ideal.mem_map_of_mem eK.toRingHom h1
    rw [← hL₁_map_hom]
    exact Ideal.map_le_iff_le_comap.mpr fun r hr ↦ hall r hr
  obtain ⟨r₀, hr₀_mem, hr₀_not⟩ := hex_r₀
  let N : Submodule R_A (R_A ⧸ L₂) := Submodule.map L₂.mkQ L₁
  have _ : Module.Finite R_A N := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian N)
  let n₀ : N := ⟨L₂.mkQ r₀, Submodule.mem_map_of_mem hr₀_mem⟩
  have hann : ∀ u : R_A, u • n₀ = 0 → u ∈ 𝔭_i := by
    intro u hu
    have hu_mem : u * r₀ ∈ L₂ := by
      have hval := congrArg Subtype.val hu
      change u • Ideal.Quotient.mk L₂ r₀ = 0 at hval
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa [Algebra.smul_def] using hval
    have hprod_Q : (M.toModel.app U.1).hom u * (M.toModel.app U.1).hom r₀ ∈
        ((Y.primeDivisorIdeal (y i) ^ d i).map f).ideal W := by
      rw [← map_mul]
      have hJ₂_mem : (M.toModel.app U.1).hom (u * r₀) ∈ J₂.ideal W := by
        rw [hL₂_eq] at hu_mem; exact hu_mem
      rw [hJ₂_eq] at hJ₂_mem
      exact (Submodule.mem_iInf _).mp hJ₂_mem i
    by_contra hu_not
    exact hr₀_not (hprim.2 hyW _ _ hu_not hprod_Q)
  exact nontrivial_tensor_of_annihilator_le_prime (A := A) (R := R_A) (κ := κ) (N := N)
    n₀ hann (hsupp i hyW)

/-- Chartwise non-containment of generic reductions: on a model affine chart `U` where
`¬ J₁(W) ≤ J₂(W)`, combining flatness of `A_t ⊗[A] (R_A ⧸ L₁)` (Skoda + Rees flatness)
with Nakayama nonvanishing at a witnessing prime divisor `y i` shows
`¬ M.genericReduction J₁ t ≤ M.genericReduction J₂ t`. -/
private lemma not_le_genericReduction_on_chart {K : Type u} [Field K]
    {A : Subalgebra ℤ K} [IsNoetherianRing A] [IsFractionRing A K]
    {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral Y]
    [IsNormalScheme Y] [IsNoetherian Y] [IsRegular Y]
    (M : X.ModelOver K A) [IsAffineHom M.toModel]
    (f : Y ⟶ X) [QuasiCompact f]
    {I : X.IdealSheafData} {I_A : M.model.IdealSheafData} (hmod : M.IsIdealModel I I_A)
    (U : M.model.affineOpens) {J₁ J₂ J₀ : X.IdealSheafData} {n : ℕ}
    (hJ_le : J₂ ≤ J₁) (hJ₁_fac : J₁ = I ^ n * J₀)
    (hJU_not : ¬ J₁.ideal ⟨M.toModel ⁻¹ᵁ U.1, IsAffineHom.isAffine_preimage U.1 U.2⟩ ≤
      J₂.ideal ⟨M.toModel ⁻¹ᵁ U.1, IsAffineHom.isAffine_preimage U.1 U.2⟩)
    {m : ℕ} (y : Fin m → CodimensionOnePoint Y) (d : Fin m → ℕ)
    (hJ₂_eq_sheaf : J₂ = ⨅ i : Fin m, (Y.primeDivisorIdeal (y i) ^ d i).map f)
    (t : Spec (.of A))
    (hL₀_flat :
      let _ : Algebra A Γ(M.model, U.1) :=
        ((Scheme.ΓSpecIso (.of A)).inv ≫
          M.proj.appLE ⊤ U.1 (M.proj.preimage_top ▸ le_top)).hom.toAlgebra
      let _ : t.asIdeal.IsPrime := t.isPrime
      Module.Flat (Localization.AtPrime t.asIdeal)
        (Localization.AtPrime t.asIdeal ⊗[A]
          (Γ(M.model, U.1) ⧸ (I_A.ideal U ^ n * (J₀.map M.toModel).ideal U))))
    (hsupp : ∀ (i : Fin m) (hyW : f (y i).1 ∈ M.toModel ⁻¹ᵁ U.1),
      let _ : Algebra A Γ(M.model, U.1) :=
        ((Scheme.ΓSpecIso (.of A)).inv ≫
          M.proj.appLE ⊤ U.1 (M.proj.preimage_top ▸ le_top)).hom.toAlgebra
      let W : X.affineOpens := ⟨M.toModel ⁻¹ᵁ U.1, IsAffineHom.isAffine_preimage U.1 U.2⟩
      let 𝔭 : Ideal Γ(M.model, U.1) :=
        Ideal.comap (M.toModel.app U.1).hom (W.2.primeIdealOf ⟨f (y i).1, hyW⟩).asIdeal
      let _ : t.asIdeal.IsPrime := t.isPrime
      Nontrivial (t.asIdeal.ResidueField ⊗[A] (Γ(M.model, U.1) ⧸ 𝔭))) :
    ¬ M.genericReduction J₁ t ≤ M.genericReduction J₂ t := by
  let _ : Algebra A Γ(M.model, U.1) :=
    ((Scheme.ΓSpecIso (.of A)).inv ≫
      M.proj.appLE ⊤ U.1 (M.proj.preimage_top ▸ le_top)).hom.toAlgebra
  let _ : t.asIdeal.IsPrime := t.isPrime
  have _ : Module.Flat A (Localization.AtPrime t.asIdeal) :=
    IsLocalization.flat (Localization.AtPrime t.asIdeal) t.asIdeal.primeCompl
  have hL₂_le_L₁ : (J₂.map M.toModel).ideal U ≤ (J₁.map M.toModel).ideal U :=
    Scheme.IdealSheafData.map_mono M.toModel hJ_le U
  have hL₁_flat := flat_closure_quot_of_skoda_fac M hmod U hJ₁_fac t hL₀_flat
  have hκN_nt := exists_witness_submod_nontrivial M f U hJU_not y d hJ₂_eq_sheaf t hsupp
  have hnot_map := not_map_le_map_tensor_of_flat_quotient
    (A := A) (A_t := Localization.AtPrime t.asIdeal) (κ := t.asIdeal.ResidueField)
    (R := Γ(M.model, U.1)) hL₂_le_L₁ hL₁_flat hκN_nt
  exact not_le_genericReduction_of_not_map_le_tensor M U t hnot_map

/-- **Uniform generic separation of distinct multiplier ideals over `FractionRing A`**:
assuming `[IsFractionRing A K]` and large-characteristic equality of test ideals and reduced
multiplier ideals on `M`, there is a single nonzero `a : A` such that whenever
`X.multiplierIdeal K I α ≠ X.multiplierIdeal K I β` (`0 ≤ α, β`), their generic reductions
remain distinct at every point `t ∈ PrimeSpectrum.basicOpen a`. -/
@[megatheorem_corollary]
theorem exists_basicOpen_genericReduction_ne_of_isFractionRing (K : Type u) [Field K]
    [CharZero K] {A : Subalgebra ℤ K} (hA : A.FG) [IsFractionRing A K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [X.IsSmoothVarietyOver K] (M : X.ModelOver K A) {I : X.IdealSheafData} (hI_bot : I ≠ ⊥)
    {I_A : M.model.IdealSheafData} (hmod : M.IsIdealModel I I_A)
    (heq : ∃ a : A, a ≠ 0 ∧ ∀ α : ℝ, 0 ≤ α →
      ∃ N : ℕ, ∀ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) →
        t ∈ PrimeSpectrum.basicOpen a → N < Scheme.specResidueChar t →
          (M.fiber t).testIdeal (Scheme.specResidueChar t) (M.fiberIdeal I_A t) α =
            M.genericReduction (X.multiplierIdeal K I α) t) :
    ∃ a : A, a ≠ 0 ∧ ∀ α β : ℝ, 0 ≤ α → 0 ≤ β →
      X.multiplierIdeal K I α ≠ X.multiplierIdeal K I β →
        ∀ t : Spec (.of A), t ∈ PrimeSpectrum.basicOpen a →
          M.genericReduction (X.multiplierIdeal K I α) t ≠
            M.genericReduction (X.multiplierIdeal K I β) t := by
  classical
  have _ : IsNoetherianRing A := AlgebraicGeometry.isNoetherianRing_of_fg hA
  have _ : IsAffineHom M.toModel := isAffineHom_toModel M
  -- Step 1: Obtain a single log resolution `f : Y ⟶ X` of `(X, I)` with finite divisor formula
  obtain ⟨Y, _, f, _, _, E, _, _, _, hB_nc, hE_supp⟩ :=
    hironaka_logResolution K X I (dense_support_compl_of_ne_bot_of_isIntegral hI_bot)
  have _ : IsIntegral Y := IsDesingularization.isIntegral_source f
  have _ : Smooth (Y ↘ Spec (.of K)) := hB_nc.smooth_over
  have _ : IsRegular Y := hB_nc.isRegular
  have _ : IsProper f := inferInstance
  have _ : IsDominant f := inferInstance
  have hcomp_over : (Y ↘ Spec (.of K)) = f ≫ (X ↘ Spec (.of K)) :=
    (CategoryTheory.comp_over f (Spec (.of K))).symm
  have _ : IsSeparated (Y ↘ Spec (.of K)) := by rw [hcomp_over]; infer_instance
  have _ : QuasiCompact (Y ↘ Spec (.of K)) := by rw [hcomp_over]; infer_instance
  have _ : LocallyOfFiniteType (Y ↘ Spec (.of K)) := by rw [hcomp_over]; infer_instance
  have _ : Scheme.IsVarietyOver K (X := Y) := ⟨inferInstance⟩
  have _ : Y.IsSmoothVarietyOver K := ⟨⟩
  have ⟨_, _⟩ := Scheme.isNormalScheme_and_isNoetherian_of_isSmoothVarietyOver K Y
  have hIf_ec : (I.comap f).IsEffectiveCartier :=
    IsPrincipalization.isEffectiveCartier_comap (I := I) (f := f)
  let W_I : SchemeWeilDivisor Y := hIf_ec.toCartierDivisor.toWeilDivisor
  let S_div : Finset (CodimensionOnePoint Y) := W_I.support
  let m : ℕ := S_div.card
  let e_S : Fin m ≃ S_div := S_div.equivFin.symm
  let y : Fin m → CodimensionOnePoint Y := fun i ↦ (e_S i).1
  have hWI_eff : 0 ≤ W_I :=
    (Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_of_isNormalScheme _).mp
      hIf_ec.isEffective_toCartierDivisor
  let r : Fin m → ℕ := fun i ↦ (WeilDivisor.coeff W_I (y i)).toNat
  obtain ⟨K_X₀, hKX₀⟩ :=
    PaperLib.AlgebraicGeometry.Divisor.exists_isCanonicalDivisor_of_smooth K (X := X)
  obtain ⟨K_Y₀, hcomp_f₀⟩ := exists_isCompatibleCanonicalDivisor_of_perfectField f hKX₀
  have hlp_X₀ :=
    PaperLib.AlgebraicGeometry.Divisor.isLocallyPrincipal_of_isCanonicalDivisor_of_smooth
      K (X := X) hKX₀
  have hRC_X₀ : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_X₀ + 0) := by
    rw [← SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hlp_X₀, add_zero]
    exact SchemeRealWeilDivisor.isRCartier_toRealWeilDivisor_toWeilDivisor _
  have hlp_Y₀ :=
    PaperLib.AlgebraicGeometry.Divisor.isLocallyPrincipal_of_isCanonicalDivisor_of_smooth
      K (X := Y) hcomp_f₀.2.1
  let C_rel₀ := hlp_Y₀.cartierDivisorOfIsNormalScheme -
    Scheme.CartierDivisor.pullback f hlp_X₀.cartierDivisorOfIsNormalScheme
  have hdisc₀ : ∀ e : CodimensionOnePoint Y,
      1 + (WeilDivisor.coeff C_rel₀.toWeilDivisor e : ℝ) =
        SchemeWeilDivisor.logDiscrepancy f K_X₀ 0 hRC_X₀ K_Y₀ e := fun e ↦ by
    have hCX₀ := SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hlp_X₀
    have hCY₀ := SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hlp_Y₀
    have hpb : SchemeRealWeilDivisor.pullbackRCartier f (WeilDivisor.toRealWeilDivisor K_X₀ + 0)
        hRC_X₀ = WeilDivisor.toRealWeilDivisor
          (Scheme.CartierDivisor.pullback f
            hlp_X₀.cartierDivisorOfIsNormalScheme).toWeilDivisor := by
      rw [SchemeRealWeilDivisor.pullbackRCartier_eq_of_eq f hRC_X₀
        (C := (1 : ℝ) ⊗ₜ[ℤ] hlp_X₀.cartierDivisorOfIsNormalScheme) (by simp [hCX₀]),
        Scheme.RealCartierDivisor.pullback_tmul,
        Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, one_smul]
    have hweil : C_rel₀.toWeilDivisor =
        K_Y₀ - (Scheme.CartierDivisor.pullback f
          hlp_X₀.cartierDivisorOfIsNormalScheme).toWeilDivisor := by
      dsimp only [C_rel₀]; rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_sub,
        Scheme.CartierDivisor.toWeilDivisorHom_apply, Scheme.CartierDivisor.toWeilDivisorHom_apply,
        hCY₀]
    rw [SchemeWeilDivisor.logDiscrepancy_def, Finsupp.coe_sub, Pi.sub_apply, hpb, hweil]
    simp only [WeilDivisor.toRealWeilDivisor_apply, WeilDivisor.coeff_sub, Int.cast_sub]; rfl
  let A_disc : Fin m → ℕ := fun i ↦ 1 + (WeilDivisor.coeff C_rel₀.toWeilDivisor (y i)).toNat
  have hA_eq : ∀ i : Fin m, (A_disc i : ℝ) =
      SchemeWeilDivisor.logDiscrepancy f K_X₀ 0 hRC_X₀ K_Y₀ (y i) := fun i ↦ by
    have h1 := one_le_logDiscrepancy_of_smooth f hcomp_f₀ hRC_X₀ (y i)
    rw [← hdisc₀ (y i)] at h1
    have hnn : 0 ≤ WeilDivisor.coeff C_rel₀.toWeilDivisor (y i) := by
      exact_mod_cast
        (by linarith : (0 : ℝ) ≤ (WeilDivisor.coeff C_rel₀.toWeilDivisor (y i) : ℝ))
    have htoR : ((WeilDivisor.coeff C_rel₀.toWeilDivisor (y i)).toNat : ℝ) =
        (WeilDivisor.coeff C_rel₀.toWeilDivisor (y i) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    rw [← hdisc₀ (y i)]; dsimp only [A_disc]; push_cast; rw [htoR]
  have hform : ∀ c : ℝ, 0 ≤ c →
      X.multiplierIdeal K I c =
        ⨅ i : Fin m, (Y.primeDivisorIdeal (y i) ^
          (⌊c * (r i : ℝ) + 1 - (A_disc i : ℝ)⌋).toNat).map f := by
    intro c hc
    rw [multiplierIdeal_eq_of_logResolution_data K f hE_supp.symm.subset hB_nc hIf_ec
      hRC_X₀ hcomp_f₀ hc]
    refine le_antisymm (le_iInf fun i ↦ ?_) (le_iInf fun z ↦ ?_)
    · refine (iInf_le _ (e_S i)).trans_eq ?_
      rw [hA_eq i]
    · refine (iInf_le _ (e_S.symm z)).trans_eq ?_
      have hyz : y (e_S.symm z) = z.1 := by simp [y]
      have hrz : r (e_S.symm z) = (WeilDivisor.coeff W_I z.1).toNat := by simp [r, hyz]
      rw [hA_eq (e_S.symm z), hyz, hrz]
  -- Step 2: Skoda finite-basis factorization `𝒥(X, I^α) = I ^ n * J` (`J ∈ 𝒥`)
  obtain ⟨s, hs, hskoda⟩ := multiplierIdeal_skoda_of_isFractionRing K hA M hmod heq
  obtain ⟨𝒥, h𝒥⟩ := exists_finset_multiplierIdeal_eq_pow_mul hform hs hskoda
  -- Step 3: Choose a finite affine open cover `𝒰` of `M.model`
  obtain ⟨𝒰, h𝒰⟩ := model_affineOpen_finite_cover M
  -- Step 4: Uniform flatness locus `a_flat` over `(U, J) ∈ 𝒰 × 𝒥`
  have hflat_pair : ∀ (U : M.model.affineOpens) (J : X.IdealSheafData),
      ∃ a : A, a ≠ 0 ∧ ∀ (n : ℕ) (t : PrimeSpectrum A),
        t ∈ PrimeSpectrum.basicOpen a →
        let _ : Algebra A Γ(M.model, U.1) :=
          ((Scheme.ΓSpecIso (.of A)).inv ≫
            M.proj.appLE ⊤ U.1 (M.proj.preimage_top ▸ le_top)).hom.toAlgebra
        Module.Flat (Localization.AtPrime t.asIdeal)
          (Localization.AtPrime t.asIdeal ⊗[A]
            (Γ(M.model, U.1) ⧸ (I_A.ideal U ^ n * (J.map M.toModel).ideal U))) := by
    intro U J
    let _ : Algebra A Γ(M.model, U.1) :=
      ((Scheme.ΓSpecIso (.of A)).inv ≫
        M.proj.appLE ⊤ U.1 (M.proj.preimage_top ▸ le_top)).hom.toAlgebra
    have _ : Algebra.FiniteType A Γ(M.model, U.1) :=
      Scheme.Hom.finiteType_ΓSpecIso_inv_comp_appLE M.proj U.2
    exact exists_basicOpen_flat_quot_pow_mul (A := A) (I_A.ideal U) ((J.map M.toModel).ideal U)
  choose a_fl ha_fl_ne ha_fl using hflat_pair
  let a_flat : A := ∏ p ∈ 𝒰 ×ˢ 𝒥, a_fl p.1 p.2
  have ha_flat_ne : a_flat ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ ↦ ha_fl_ne p.1 p.2
  -- Step 5: Fixed-support nonvanishing locus `a_supp` over `(U, i) ∈ 𝒰 × Fin m`
  have hsupp_pair : ∀ (U : M.model.affineOpens) (i : Fin m),
      ∃ a : A, a ≠ 0 ∧
        ∀ (hyW : f (y i).1 ∈ M.toModel ⁻¹ᵁ U.1) (t : PrimeSpectrum A),
          t ∈ PrimeSpectrum.basicOpen a →
          let _ : Algebra A Γ(M.model, U.1) :=
            ((Scheme.ΓSpecIso (.of A)).inv ≫
              M.proj.appLE ⊤ U.1 (M.proj.preimage_top ▸ le_top)).hom.toAlgebra
          let W : X.affineOpens :=
            ⟨M.toModel ⁻¹ᵁ U.1, IsAffineHom.isAffine_preimage U.1 U.2⟩
          let 𝔭 : Ideal Γ(M.model, U.1) :=
            Ideal.comap (M.toModel.app U.1).hom (W.2.primeIdealOf ⟨f (y i).1, hyW⟩).asIdeal
          let _ : t.asIdeal.IsPrime := t.isPrime
          Nontrivial (t.asIdeal.ResidueField ⊗[A] (Γ(M.model, U.1) ⧸ 𝔭)) :=
    fun U i ↦ exists_basicOpen_support_nontrivial M U (f (y i).1)
  choose a_sp ha_sp_ne ha_sp using hsupp_pair
  let a_supp : A := ∏ p ∈ 𝒰 ×ˢ (Finset.univ : Finset (Fin m)), a_sp p.1 p.2
  have ha_supp_ne : a_supp ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ ↦ ha_sp_ne p.1 p.2
  -- Step 6: Combine `a_flat` and `a_supp` into a single nonzero `a : A`
  refine ⟨a_flat * a_supp, mul_ne_zero ha_flat_ne ha_supp_ne,
    fun α β hα hβ hne t hta ↦ ?_⟩
  rw [PrimeSpectrum.basicOpen_mul] at hta
  -- Reduce to the ordered case `¬ J₁ ≤ J₂` with `J₂ ≤ J₁`
  suffices hord : ∀ (γ₁ γ₂ : ℝ), 0 ≤ γ₁ → 0 ≤ γ₂ →
      X.multiplierIdeal K I γ₂ ≤ X.multiplierIdeal K I γ₁ →
      ¬ X.multiplierIdeal K I γ₁ ≤ X.multiplierIdeal K I γ₂ →
        ¬ M.genericReduction (X.multiplierIdeal K I γ₁) t ≤
          M.genericReduction (X.multiplierIdeal K I γ₂) t by
    rcases le_total α β with hαβ | hβα
    · have hle : X.multiplierIdeal K I β ≤ X.multiplierIdeal K I α :=
        X.multiplierIdeal_anti K I hαβ
      have hnot : ¬ X.multiplierIdeal K I α ≤ X.multiplierIdeal K I β :=
        fun h ↦ hne (le_antisymm h hle)
      intro heq_t
      exact hord α β hα hβ hle hnot (le_of_eq heq_t)
    · have hle : X.multiplierIdeal K I α ≤ X.multiplierIdeal K I β :=
        X.multiplierIdeal_anti K I hβα
      have hnot : ¬ X.multiplierIdeal K I β ≤ X.multiplierIdeal K I α :=
        fun h ↦ hne (le_antisymm hle h)
      intro heq_t
      exact hord β α hβ hα hle hnot (le_of_eq heq_t.symm)
  intro γ₁ γ₂ hγ₁ hγ₂ hJ_le hJ_not
  let J₁ := X.multiplierIdeal K I γ₁
  let J₂ := X.multiplierIdeal K I γ₂
  -- Pick `U ∈ 𝒰` where `¬ J₁.ideal W_U ≤ J₂.ideal W_U`
  have hex_U : ∃ U ∈ 𝒰,
      ¬ J₁.ideal ⟨M.toModel ⁻¹ᵁ U.1, IsAffineHom.isAffine_preimage U.1 U.2⟩ ≤
        J₂.ideal ⟨M.toModel ⁻¹ᵁ U.1, IsAffineHom.isAffine_preimage U.1 U.2⟩ := by
    by_contra hall
    push Not at hall
    apply hJ_not
    refine Scheme.IdealSheafData.le_of_iSup_eq_top
      (fun U : { U // U ∈ 𝒰 } ↦
        ⟨M.toModel ⁻¹ᵁ U.1.1, IsAffineHom.isAffine_preimage U.1.1 U.1.2⟩) ?_
      fun U ↦ hall U.1 U.2
    have hsup : (⨆ U : { U // U ∈ 𝒰 }, M.toModel ⁻¹ᵁ U.1.1) =
        M.toModel ⁻¹ᵁ (⨆ U ∈ 𝒰, U.1) := by
      rw [Scheme.Hom.preimage_iSup]
      simp_rw [Scheme.Hom.preimage_iSup]
      refine le_antisymm ?_ ?_
      · exact iSup_le fun U ↦ le_iSup₂_of_le U.1 U.2 le_rfl
      · exact iSup₂_le fun U hU ↦
          le_iSup (fun V : { V // V ∈ 𝒰 } ↦ M.toModel ⁻¹ᵁ V.1.1) ⟨U, hU⟩
    change (⨆ U : { U // U ∈ 𝒰 }, M.toModel ⁻¹ᵁ U.1.1) = ⊤
    rw [hsup, h𝒰, Scheme.Hom.preimage_top]
  obtain ⟨U, hU_mem, hJU_not⟩ := hex_U
  obtain ⟨n, J₀, hJ₀_mem, hJ₁_fac⟩ := h𝒥 γ₁ hγ₁
  have hta_fl : t ∈ PrimeSpectrum.basicOpen (a_fl U J₀) := by
    have hmem_prod : (U, J₀) ∈ 𝒰 ×ˢ 𝒥 := Finset.mem_product.mpr ⟨hU_mem, hJ₀_mem⟩
    have hdiv : a_fl U J₀ ∣ a_flat :=
      Finset.dvd_prod_of_mem (fun p : M.model.affineOpens × X.IdealSheafData ↦ a_fl p.1 p.2)
        hmem_prod
    obtain ⟨c, hc⟩ := hdiv
    have h1 := hta.1
    rw [hc, PrimeSpectrum.basicOpen_mul] at h1
    exact h1.1
  have hta_sp : ∀ i : Fin m, t ∈ PrimeSpectrum.basicOpen (a_sp U i) := fun i ↦ by
    have hmem_prod : (U, i) ∈ 𝒰 ×ˢ (Finset.univ : Finset (Fin m)) :=
      Finset.mem_product.mpr ⟨hU_mem, Finset.mem_univ i⟩
    have hdiv : a_sp U i ∣ a_supp :=
      Finset.dvd_prod_of_mem (fun p : M.model.affineOpens × Fin m ↦ a_sp p.1 p.2) hmem_prod
    obtain ⟨c, hc⟩ := hdiv
    have h1 := hta.2
    rw [hc, PrimeSpectrum.basicOpen_mul] at h1
    exact h1.1
  exact not_le_genericReduction_on_chart M f hmod U hJ_le hJ₁_fac hJU_not y
    (fun i ↦ (⌊γ₂ * (r i : ℝ) + 1 - (A_disc i : ℝ)⌋).toNat) (hform γ₂ hγ₂) t
    (ha_fl U J₀ n t hta_fl) (fun i hyW ↦ ha_sp U i hyW t (hta_sp i))

/-- **Uniform generic separation of distinct multiplier ideals over an arbitrary field of
characteristic zero**: transfers `exists_basicOpen_genericReduction_ne_of_isFractionRing` from
`FractionRing A` to `K` via `exists_fractionRing_model_transfer`. -/
@[megatheorem_corollary]
theorem exists_basicOpen_genericReduction_ne (K : Type u) [Field K] [CharZero K]
    {A : Subalgebra ℤ K} (hA : A.FG) {X : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X]
    [IsNormalScheme X] [IsNoetherian X] [X.IsSmoothVarietyOver K] (M : X.ModelOver K A)
    {I : X.IdealSheafData} (hI_bot : I ≠ ⊥) {I_A : M.model.IdealSheafData}
    (hmod : M.IsIdealModel I I_A)
    (h_heq : ∀ (F : Type u) [Field F] [CharZero F] {A_F : Subalgebra ℤ F} (_ : A_F.FG)
      {X_F : Scheme.{u}} [X_F.Over (Spec (.of F))] [IsIntegral X_F] [IsNormalScheme X_F]
      [IsNoetherian X_F] [X_F.IsSmoothVarietyOver F] (M_F : X_F.ModelOver F A_F)
      {I_F : X_F.IdealSheafData} (_ : I_F ≠ ⊥) {I_AF : M_F.model.IdealSheafData}
      (_ : M_F.IsIdealModel I_F I_AF),
      ∃ a : A_F, a ≠ 0 ∧ ∀ α : ℝ, 0 ≤ α →
        ∃ N : ℕ, ∀ t : Spec (.of A_F), IsClosed ({t} : Set (Spec (.of A_F))) →
          t ∈ PrimeSpectrum.basicOpen a → N < Scheme.specResidueChar t →
            (M_F.fiber t).testIdeal (Scheme.specResidueChar t) (M_F.fiberIdeal I_AF t) α =
              M_F.genericReduction (X_F.multiplierIdeal F I_F α) t) :
    ∃ a : A, a ≠ 0 ∧ ∀ α β : ℝ, 0 ≤ α → 0 ≤ β →
      X.multiplierIdeal K I α ≠ X.multiplierIdeal K I β →
        ∃ N : ℕ, ∀ t : Spec (.of A), IsClosed ({t} : Set (Spec (.of A))) →
          t ∈ PrimeSpectrum.basicOpen a → N < Scheme.specResidueChar t →
            M.genericReduction (X.multiplierIdeal K I α) t ≠
              M.genericReduction (X.multiplierIdeal K I β) t := by
  obtain ⟨F, _, _, A_F, eA, hAF_fg, hAF_frac, X_F, _, _, _, _, _, M_F, I_F, hIF_ne, I_AF,
    hmod_F, hpt, hmult, hgen⟩ := exists_fractionRing_model_transfer K hA M hI_bot hmod
  let eSpec : Spec (.of A) ⟶ Spec (.of A_F) := Spec.map (CommRingCat.ofHom eA.symm.toRingHom)
  obtain ⟨a_F, haF_ne, haF_sep⟩ :=
    exists_basicOpen_genericReduction_ne_of_isFractionRing F hAF_fg M_F hIF_ne hmod_F
      (h_heq F hAF_fg M_F hIF_ne hmod_F)
  refine ⟨eA.symm a_F, fun h0 ↦ haF_ne (eA.symm.injective (h0.trans (map_zero _).symm)),
    fun α β hα hβ hne ↦ ⟨0, fun t _ hta _ ↦ ?_⟩⟩
  exact hgen α β hα hβ t
    (haF_sep α β hα hβ (hmult α β hα hβ hne) (eSpec t) ((hpt t).2.1 a_F hta))

end MainSeparation

end PaperLib.AlgebraicGeometry.ResolutionOfSingularities
