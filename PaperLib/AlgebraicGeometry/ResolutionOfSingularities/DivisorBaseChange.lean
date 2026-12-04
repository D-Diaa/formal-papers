/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.MultiplierBaseChange

import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import PaperLib.AlgebraicGeometry.Cohomology.DifferentialsBaseChange
import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano
import PaperLib.AlgebraicGeometry.Descent.MorphismProperties
import PaperLib.AlgebraicGeometry.Divisor.Pullback.Cartier
import PaperLib.AlgebraicGeometry.Divisor.VarietyDivisor.CanonicalDivisor
import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Comparison
import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Comparison
import PaperLib.AlgebraicGeometry.MinimalModelProgram.BirationalRoof
import PaperLib.RingTheory.RegularLocalRing.UniqueFactorization
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.Normal
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Cartier.Inverse
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import TauCeti.RingTheory.Localization.Reduced
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Field Base Change of Normal Crossings Divisors, Canonical Divisors, and Cartier Orders

This module develops the unconditional geometric base-change infrastructure along field extensions
`F ↪ K`: normal crossings divisor base change, canonical divisor base change, explicit Weil-divisor
coefficients of pulled-back Cartier divisors over a perfect field, compatibility of canonical
divisors under base change, and realization of finite prime-divisor infima as effective Cartier
ideal sheaves.

## Main results

- `isNormalCrossings_comap_fieldBaseChange`: base change of algebraic normal crossings divisors
  along `Spec K ⟶ Spec F`.
- `coeff_toWeilDivisor_pullback_fieldBaseChange`: explicit Weil-divisor coefficients of a
  pulled-back Cartier divisor along `Spec K ⟶ Spec F`.
- `isCompatibleCanonicalDivisor_pullback_fieldBaseChange`: preservation of compatible canonical
  divisors under base change along `Spec K ⟶ Spec F`.
- `iInf_primeDivisorIdeal_pow_eq_idealSheaf`: realization of a finite infimum of prime-divisor
  powers as an effective Cartier ideal sheaf.

## References

- Robert Lazarsfeld, *Positivity in Algebraic Geometry. II*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3), vol. 49, Springer-Verlag, Berlin, 2004, ISBN `978-3-540-22534-8`, §9.2–§9.3.
-/

public section

universe u

namespace PaperLib.AlgebraicGeometry.ResolutionOfSingularities

open _root_.AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry TauCeti.SmoothPair
open scoped TensorProduct

/-! ### 1. Normal Crossings Base Change Along Field Extensions -/

section NormalCrossingsBaseChange

/-- Base change of an `AlgebraicChart` over `F` to `K ⊗[F] R` along a field extension `F ↪ K`. -/
noncomputable def algebraicChartBaseChange {F K : Type u} [Field F] [Field K] [Algebra F K]
    {R : Type u} [CommRing R] [Algebra F R] {I : Ideal R}
    (c : AlgebraicChart F (algebraMap F R) I) :
    AlgebraicChart K (Algebra.TensorProduct.includeLeftRingHom (R := F) (A := K) (B := R))
      (I.map (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := R)).toRingHom) := by
  let P_F := MvPolynomial (Fin c.n) F
  let P_K := MvPolynomial (Fin c.n) K
  let e_P : K ⊗[F] P_F ≃ₐ[K] P_K := MvPolynomial.algebraTensorAlgEquiv F K
  let φ : P_F →ₐ[F] R :=
    { c.coord with
      commutes' := fun a ↦ c.coord_C a }
  let coord_K : P_K →+* K ⊗[F] R :=
    (Algebra.TensorProduct.map (AlgHom.id F K) φ).toRingHom.comp e_P.symm.toRingHom
  have hC : coord_K.comp MvPolynomial.C =
      Algebra.TensorProduct.includeLeftRingHom (R := F) (A := K) (B := R) := by
    ext a
    change (Algebra.TensorProduct.map (AlgHom.id F K) φ) (e_P.symm (MvPolynomial.C a)) =
      a ⊗ₜ[F] (1 : R)
    have h1 : e_P.symm (MvPolynomial.C a) = a ⊗ₜ[F] (1 : P_F) := by
      apply e_P.injective
      rw [e_P.apply_symm_apply, MvPolynomial.algebraTensorAlgEquiv_tmul, map_one,
        MvPolynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one]
    rw [h1, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
  have het : coord_K.Etale := by
    let _ : Algebra P_F R := c.coord.toAlgebra
    let _ : Algebra P_F P_K := (MvPolynomial.map (algebraMap F K)).toAlgebra
    have _ : Algebra.Etale P_F R := (RingHom.etale_algebraMap (R := P_F) (S := R)).mp c.etale
    have _ : Algebra.Etale P_K (P_K ⊗[P_F] R) := Algebra.Etale.baseChange P_F R P_K
    have hcomp_map : coord_K.comp (MvPolynomial.map (algebraMap F K)) =
        (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := R)).toRingHom.comp c.coord := by
      ext a
      · rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C]
        rw [show coord_K (MvPolynomial.C (algebraMap F K a)) = (algebraMap F K a) ⊗ₜ[F] (1 : R)
          from RingHom.congr_fun hC (algebraMap F K a)]
        change (algebraMap F K a) ⊗ₜ[F] (1 : R) = (1 : K) ⊗ₜ[F] c.coord (MvPolynomial.C a)
        rw [c.coord_C, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
          ← Algebra.algebraMap_eq_smul_one]
      · rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_X]
        change (Algebra.TensorProduct.map (AlgHom.id F K) φ)
            (e_P.symm (MvPolynomial.X a)) = (1 : K) ⊗ₜ[F] c.coord (MvPolynomial.X a)
        rw [MvPolynomial.algebraTensorAlgEquiv_symm_X, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply]
        rfl
    let _ : Algebra P_F (K ⊗[F] R) :=
      ((Algebra.TensorProduct.includeRight (R := F) (A := K) (B := R)).toRingHom.comp
        c.coord).toAlgebra
    let coord_K_alg : P_K →ₐ[P_F] (K ⊗[F] R) :=
      { coord_K with
        commutes' := fun p ↦ RingHom.congr_fun hcomp_map p }
    let incR_alg : R →ₐ[P_F] (K ⊗[F] R) :=
      { (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := R)).toRingHom with
        commutes' := fun _ ↦ rfl }
    let fwd : P_K ⊗[P_F] R →ₐ[P_F] K ⊗[F] R :=
      Algebra.TensorProduct.productMap coord_K_alg incR_alg
    let _ : Algebra F (P_K ⊗[P_F] R) :=
      ((Algebra.TensorProduct.includeLeftRingHom (R := P_F) (A := P_K) (B := R)).comp
        (MvPolynomial.C.comp (algebraMap F K))).toAlgebra
    let bwd_K : K →ₐ[F] P_K ⊗[P_F] R :=
      { (Algebra.TensorProduct.includeLeftRingHom (R := P_F) (A := P_K) (B := R)).comp
          MvPolynomial.C with
        commutes' := fun _ ↦ rfl }
    let bwd_R : R →ₐ[F] P_K ⊗[P_F] R :=
      { (Algebra.TensorProduct.includeRight (R := P_F) (A := P_K) (B := R)).toRingHom with
        commutes' := fun a ↦ by
          change (1 : P_K) ⊗ₜ[P_F] (algebraMap F R a) =
            (MvPolynomial.C (algebraMap F K a)) ⊗ₜ[P_F] (1 : R)
          rw [← c.coord_C a]
          have h1 : (1 : P_K) ⊗ₜ[P_F] c.coord (MvPolynomial.C a) =
              ((MvPolynomial.C a : P_F) • (1 : P_K)) ⊗ₜ[P_F] (1 : R) := by
            rw [TensorProduct.smul_tmul]
            congr 1
            change c.coord (MvPolynomial.C a) = c.coord (MvPolynomial.C a) * 1
            rw [mul_one]
          rw [h1]
          congr 1
          change (MvPolynomial.map (algebraMap F K)) (MvPolynomial.C a) * 1 =
            MvPolynomial.C (algebraMap F K a)
          rw [MvPolynomial.map_C, mul_one] }
    let bwd : K ⊗[F] R →ₐ[F] P_K ⊗[P_F] R :=
      Algebra.TensorProduct.productMap bwd_K bwd_R
    have hfb : ∀ z : K ⊗[F] R, fwd (bwd z) = z := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => simp [map_add, hx, hy]
      | tmul k r =>
        have hb : bwd (k ⊗ₜ[F] r) = (MvPolynomial.C k ⊗ₜ[P_F] (1 : R)) * ((1 : P_K) ⊗ₜ[P_F] r) :=
          Algebra.TensorProduct.productMap_apply_tmul bwd_K bwd_R k r
        rw [hb, map_mul]
        have h1 : fwd (MvPolynomial.C k ⊗ₜ[P_F] (1 : R)) = k ⊗ₜ[F] (1 : R) := by
          rw [Algebra.TensorProduct.productMap_apply_tmul]
          change coord_K (MvPolynomial.C k) * ((1 : K) ⊗ₜ[F] (1 : R)) = k ⊗ₜ[F] (1 : R)
          rw [show coord_K (MvPolynomial.C k) = k ⊗ₜ[F] (1 : R) from RingHom.congr_fun hC k,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one]
        have h2 : fwd ((1 : P_K) ⊗ₜ[P_F] r) = (1 : K) ⊗ₜ[F] r := by
          rw [Algebra.TensorProduct.productMap_apply_tmul]
          change coord_K 1 * ((1 : K) ⊗ₜ[F] r) = (1 : K) ⊗ₜ[F] r
          rw [map_one, one_mul]
        rw [h1, h2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hbf : ∀ z : P_K ⊗[P_F] R, bwd (fwd z) = z := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => simp [map_add, hx, hy]
      | tmul p r =>
        have hp : bwd (coord_K_alg p) = p ⊗ₜ[P_F] (1 : R) := by
          induction p using MvPolynomial.induction_on with
          | C k =>
            change bwd (coord_K (MvPolynomial.C k)) = MvPolynomial.C k ⊗ₜ[P_F] (1 : R)
            rw [show coord_K (MvPolynomial.C k) = k ⊗ₜ[F] (1 : R) from RingHom.congr_fun hC k,
              Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
            rfl
          | add p₁ p₂ h₁ h₂ =>
            rw [map_add, map_add, h₁, h₂, TensorProduct.add_tmul]
          | mul_X p₁ i h₁ =>
            rw [map_mul, map_mul, h₁]
            have hXi : bwd (coord_K_alg (MvPolynomial.X i)) = MvPolynomial.X i ⊗ₜ[P_F] (1 : R) := by
              change bwd (coord_K (MvPolynomial.X i)) = MvPolynomial.X i ⊗ₜ[P_F] (1 : R)
              have hX1 : coord_K (MvPolynomial.X i) = (1 : K) ⊗ₜ[F] c.coord (MvPolynomial.X i) := by
                change (Algebra.TensorProduct.map (AlgHom.id F K) φ)
                    (e_P.symm (MvPolynomial.X i)) = (1 : K) ⊗ₜ[F] c.coord (MvPolynomial.X i)
                rw [MvPolynomial.algebraTensorAlgEquiv_symm_X, Algebra.TensorProduct.map_tmul,
                  AlgHom.id_apply]
                rfl
              rw [hX1, Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
              change (1 : P_K) ⊗ₜ[P_F] (c.coord (MvPolynomial.X i)) =
                MvPolynomial.X i ⊗ₜ[P_F] (1 : R)
              have hsmul : (1 : P_K) ⊗ₜ[P_F] c.coord (MvPolynomial.X i) =
                  ((MvPolynomial.X i : P_F) • (1 : P_K)) ⊗ₜ[P_F] (1 : R) := by
                rw [TensorProduct.smul_tmul]
                congr 1
                change c.coord (MvPolynomial.X i) = c.coord (MvPolynomial.X i) * 1
                rw [mul_one]
              rw [hsmul]
              congr 1
              change MvPolynomial.map (algebraMap F K) (MvPolynomial.X i) * 1 = MvPolynomial.X i
              rw [MvPolynomial.map_X, mul_one]
            rw [hXi, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        have hr : bwd (incR_alg r) = (1 : P_K) ⊗ₜ[P_F] r := by
          change bwd ((1 : K) ⊗ₜ[F] r) = (1 : P_K) ⊗ₜ[P_F] r
          rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
          rfl
        rw [Algebra.TensorProduct.productMap_apply_tmul, map_mul, hp, hr,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    let e_ring : P_K ⊗[P_F] R ≃+* K ⊗[F] R :=
      { fwd.toRingHom with
        invFun := bwd
        left_inv := hbf
        right_inv := hfb }
    have hfac : coord_K = e_ring.toRingHom.comp
        (Algebra.TensorProduct.includeLeftRingHom (R := P_F) (A := P_K) (B := R)) := by
      refine RingHom.ext fun p ↦ ?_
      change coord_K p = fwd (p ⊗ₜ[P_F] (1 : R))
      rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
      rfl
    rw [hfac]
    exact (RingHom.Etale.of_bijective e_ring.bijective).comp
      ((RingHom.etale_algebraMap (R := P_K) (S := P_K ⊗[P_F] R)).mpr inferInstance)
  have hideal :
      I.map (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := R)).toRingHom =
        Ideal.span {coord_K (∏ i : Fin c.r, MvPolynomial.X (Fin.castLE c.le i))} := by
    have hc : I = Ideal.span {c.coord (∏ i : Fin c.r, MvPolynomial.X (Fin.castLE c.le i))} :=
      c.ideal_eq
    rw [show I.map (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := R)).toRingHom =
        (Ideal.span {c.coord (∏ i : Fin c.r, MvPolynomial.X (Fin.castLE c.le i))}).map
          (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := R)).toRingHom from
        congrArg _ hc,
      Ideal.map_span, Set.image_singleton]
    congr 1
    rw [Set.singleton_eq_singleton_iff]
    change (1 : K) ⊗ₜ[F] c.coord (∏ i : Fin c.r, MvPolynomial.X (Fin.castLE c.le i)) =
      coord_K (∏ i : Fin c.r, MvPolynomial.X (Fin.castLE c.le i))
    rw [map_prod, map_prod]
    trans ∏ i : Fin c.r, ((1 : K) ⊗ₜ[F] c.coord (MvPolynomial.X (Fin.castLE c.le i)))
    · symm
      induction (Finset.univ : Finset (Fin c.r)) using Finset.cons_induction with
      | empty => simp; rfl
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons, ih, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      change (1 : K) ⊗ₜ[F] c.coord (MvPolynomial.X (Fin.castLE c.le i)) =
        (Algebra.TensorProduct.map (AlgHom.id F K) φ)
          (e_P.symm (MvPolynomial.X (Fin.castLE c.le i)))
      rw [MvPolynomial.algebraTensorAlgEquiv_symm_X, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply]
      rfl
  exact ⟨c.n, c.r, c.le, coord_K, hC, het, hideal⟩

/-- Algebraic normal crossings divisors are preserved under base change along any field extension
`Spec (.of K) ⟶ Spec (.of F)`. -/
theorem isNormalCrossings_comap_fieldBaseChange {F K : Type u} [Field F] [Field K] [Algebra F K]
    {X_F X : Scheme.{u}} [X_F.Over (Spec (.of F))] [X.Over (Spec (.of K))]
    (π : X ⟶ X_F)
    (H : IsPullback π (X ↘ Spec (.of K)) (X_F ↘ Spec (.of F))
      (Spec.map (CommRingCat.ofHom (algebraMap F K))))
    {D : X_F.IdealSheafData} (hD : D.IsNormalCrossings F) :
    (D.comap π).IsNormalCrossings K := by
  have _ : IsAffineHom π := MorphismProperty.of_isPullback H.flip inferInstance
  rw [Scheme.IdealSheafData.isNormalCrossings_iff] at hD ⊢
  intro x
  obtain ⟨U, hxU, ⟨c⟩⟩ := hD (π x)
  have hpre_aff : IsAffineOpen (π ⁻¹ᵁ U.1) := IsAffineHom.isAffine_preimage U.1 U.2
  let U_K : X.affineOpens := ⟨π ⁻¹ᵁ U.1, hpre_aff⟩
  let _ : Algebra F Γ(X_F, U.1) :=
    ((Scheme.ΓSpecIso (.of F)).inv ≫ (X_F ↘ Spec (.of F)).appLE ⊤ U.1 le_top).hom.toAlgebra
  obtain ⟨e, he_R, he_K⟩ := pullbackAffineOpenTensorEquiv₂ H U
  let cK := algebraicChartBaseChange (K := K) c
  have hid : (D.comap π).ideal U_K =
      (Ideal.map (Algebra.TensorProduct.includeRight (R := F) (A := K)
        (B := Γ(X_F, U.1))).toRingHom (D.ideal U)).map e.toRingHom := by
    rw [Scheme.IdealSheafData.ideal_comap_of_le D π U U_K le_rfl, Scheme.Hom.appLE_eq_app,
      Ideal.map_map]
    congr 1
    ext r
    exact (he_R r).symm
  have hσ : e.toRingHom.comp
      (Algebra.TensorProduct.includeLeftRingHom (R := F) (A := K) (B := Γ(X_F, U.1))) =
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U_K.1 le_top).hom := by
    ext k
    exact he_K k
  refine ⟨U_K, hxU, ⟨hσ ▸ cK.map e.toRingHom (RingHom.Etale.of_bijective e.bijective) hid.symm⟩⟩

/-- If `J.radical` is a normal crossings divisor over `F`, then taking radicals commutes with
pullback along `Spec K ⟶ Spec F`. -/
theorem radical_comap_eq_comap_radical_of_isNormalCrossings {F K : Type u} [Field F] [Field K]
    [Algebra F K] {X_F X : Scheme.{u}} [X_F.Over (Spec (.of F))] [X.Over (Spec (.of K))]
    (π : X ⟶ X_F)
    (H : IsPullback π (X ↘ Spec (.of K)) (X_F ↘ Spec (.of F))
      (Spec.map (CommRingCat.ofHom (algebraMap F K))))
    {J : X_F.IdealSheafData} (hJ : J.radical.IsNormalCrossings F) :
    (J.comap π).radical = J.radical.comap π := by
  have _ : IsAffineHom π := MorphismProperty.of_isPullback H.flip inferInstance
  have hncK : (J.radical.comap π).IsNormalCrossings K :=
    isNormalCrossings_comap_fieldBaseChange π H hJ
  refine le_antisymm ?_ ?_
  · calc (J.comap π).radical
        ≤ (J.radical.comap π).radical := by
          intro U
          rw [Scheme.IdealSheafData.radical_ideal, Scheme.IdealSheafData.radical_ideal]
          exact Ideal.radical_mono (Scheme.IdealSheafData.comap_mono π J.le_radical U)
      _ = J.radical.comap π := hncK.radical_eq
  · rw [← Scheme.IdealSheafData.le_map_iff_comap_le]
    intro U r hr
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom]
    have hpre_aff : IsAffineOpen (π ⁻¹ᵁ U.1) := IsAffineHom.isAffine_preimage U.1 U.2
    let U_K : X.affineOpens := ⟨π ⁻¹ᵁ U.1, hpre_aff⟩
    have hr_rad : r ∈ (J.ideal U).radical := by
      rwa [Scheme.IdealSheafData.radical_ideal] at hr
    obtain ⟨n, hn⟩ := hr_rad
    have hpow : ((π.app U.1).hom r) ^ n ∈ (J.comap π).ideal U_K := by
      rw [← map_pow, Scheme.IdealSheafData.ideal_comap_of_le J π U U_K le_rfl,
        Scheme.Hom.appLE_eq_app]
      exact Ideal.mem_map_of_mem _ hn
    change (π.app U.1).hom r ∈ (J.comap π).radical.ideal U_K
    rw [Scheme.IdealSheafData.radical_ideal]
    exact ⟨n, hpow⟩

end NormalCrossingsBaseChange

/-! ### 2. Canonical Divisors and Cartier Pullback Orders Under Field Base Change -/

section CartierDivisorBaseChange

/-- Base change of canonical sheaves `π^* ω_{X_F / F} ≅ ω_{X / K}` along `Spec K ⟶ Spec F`. -/
noncomputable def pullbackCanonicalSheafIsoFieldBaseChange {F K : Type u} [Field F] [Field K]
    [Algebra F K] {X_F X : Scheme.{u}} [X_F.Over (Spec (.of F))] [X.Over (Spec (.of K))]
    [Smooth (X_F ↘ Spec (.of F))] [Smooth (X ↘ Spec (.of K))]
    (π : X ⟶ X_F)
    (H : IsPullback π (X ↘ Spec (.of K)) (X_F ↘ Spec (.of F))
      (Spec.map (CommRingCat.ofHom (algebraMap F K)))) :
    (InvertibleSheaf.pullback π).obj (canonicalSheaf F X_F) ≅ canonicalSheaf K X := by
  let eΩ : (FiniteLocallyFreeSheaf.pullback π).obj
      (FiniteLocallyFreeSheaf.relativeDifferentials F X_F) ≅
      FiniteLocallyFreeSheaf.relativeDifferentials K X :=
    ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree X)
      (eqToIso ((FiniteLocallyFreeSheaf.pullback_obj_obj π _).trans
          (congrArg _ (FiniteLocallyFreeSheaf.relativeDifferentials_obj F X_F))) ≪≫
        AlgebraicGeometry.Cohomology.DifferentialsBaseChange.pullbackRelativeDifferentialsIso
          F K π H ≪≫
        eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj K X).symm)
  exact FiniteLocallyFreeSheaf.pullbackDetIso π
      (FiniteLocallyFreeSheaf.relativeDifferentials F X_F) ≪≫
    eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj _).symm ≪≫
    (FiniteLocallyFreeSheaf.determinantCore X).mapIso (Core.isoMk eΩ) ≪≫
    eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj _)

/-- Pullback of a canonical Cartier divisor along a field base change `π : X ⟶ X_F` is a
canonical divisor on `X / K`. -/
theorem isCanonicalDivisor_pullback_fieldBaseChange {F K : Type u} [Field F] [Field K]
    [Algebra F K] {X_F X : Scheme.{u}} [X_F.Over (Spec (.of F))] [X.Over (Spec (.of K))]
    [IsIntegral X_F] [IsNormalScheme X_F] [IsNoetherian X_F]
    [LocallyOfFiniteType (X_F ↘ Spec (.of F))] [Smooth (X_F ↘ Spec (.of F))]
    [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [Smooth (X ↘ Spec (.of K))]
    (π : X ⟶ X_F) [IsDominant π]
    (H : IsPullback π (X ↘ Spec (.of K)) (X_F ↘ Spec (.of F))
      (Spec.map (CommRingCat.ofHom (algebraMap F K))))
    (C_F : Scheme.CartierDivisor X_F)
    (hC : C_F.toWeilDivisor.IsCanonicalDivisor F) :
    (Scheme.CartierDivisor.pullback π C_F).toWeilDivisor.IsCanonicalDivisor K := by
  rw [SchemeWeilDivisor.isCanonicalDivisor_iff_of_smooth] at hC ⊢
  obtain ⟨eF⟩ := hC
  let eC : C_F.sheaf ≅ (canonicalSheaf F X_F).obj :=
    C_F.sheafIsoToWeilDivisorOfIsNormalScheme ≪≫ eF
  refine ⟨(Scheme.CartierDivisor.pullback π C_F).sheafIsoToWeilDivisorOfIsNormalScheme.symm ≪≫
    (Scheme.CartierDivisor.pullbackSheafIso π C_F).symm ≪≫
    (Scheme.Modules.pullback π).mapIso eC ≪≫
    eqToIso (InvertibleSheaf.pullback_obj_obj π (canonicalSheaf F X_F)).symm ≪≫
    (SheafOfModules.isInvertible X).ι.mapIso
      (pullbackCanonicalSheafIsoFieldBaseChange π H)⟩

/-- Pure-algebra ramification-index-one lemma over a perfect field `F`: if `Q` is a height-1 prime
of `K ⊗[F] R` lying over a height-1 prime `p` of a Noetherian `F`-algebra `R`, then `p` generates
the maximal ideal of `(K ⊗[F] R)_Q`. -/
private lemma maximalIdeal_eq_map_of_height_one_tensor {F K : Type u} [Field F] [PerfectField F]
    [Field K] [Algebra F K] {R : Type u} [CommRing R] [Algebra F R] [IsNoetherianRing R]
    [IsNoetherianRing (K ⊗[F] R)]
    (p : Ideal R) [p.IsPrime] (hp : p.height = 1)
    (Q : Ideal (K ⊗[F] R)) [Q.IsPrime] (hQ : Q.height = 1)
    (hlies : Q.comap (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := R)).toRingHom =
      p) :
    let inc : R →+* K ⊗[F] R :=
      (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := R)).toRingHom
    (p.map inc).map (algebraMap (K ⊗[F] R) (Localization.AtPrime Q)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime Q) := by
  intro inc
  let _ : Algebra R (K ⊗[F] R) := inc.toAlgebra
  have _ : Module.Flat R (K ⊗[F] R) := by
    have _ : Module.Flat F K := Module.Flat.of_free
    let e : (K ⊗[F] R) ≃ₗ[R] (R ⊗[F] K) :=
      { (Algebra.TensorProduct.comm F K R).toLinearEquiv with
        map_smul' := fun r x ↦ by
          induction x using TensorProduct.inductionOn with
          | add a b ha hb =>
            change (Algebra.TensorProduct.comm F K R) (r • (a + b)) =
              r • (Algebra.TensorProduct.comm F K R) (a + b)
            rw [smul_add, map_add, map_add, smul_add]
            exact congrArg₂ (· + ·) ha hb
          | tmul k r' =>
            change (Algebra.TensorProduct.comm F K R) (((1 : K) ⊗ₜ[F] r) * (k ⊗ₜ[F] r')) =
              r • (r' ⊗ₜ[F] k)
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.TensorProduct.comm_tmul,
              TensorProduct.smul_tmul', smul_eq_mul] }
    exact Module.Flat.of_linearEquiv e
  have _ : Algebra.HasGoingDown R (K ⊗[F] R) := Algebra.HasGoingDown.of_flat
  have _ : Q.LiesOver p := ⟨hlies.symm⟩
  let qbar : Ideal ((K ⊗[F] R) ⧸ p.map inc) := Q.map (Ideal.Quotient.mk (p.map inc))
  have hpleQ : p.map inc ≤ Q := Ideal.map_le_iff_le_comap.mpr hlies.ge
  have _ : qbar.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rwa [Ideal.mk_ker])
  have hht := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p Q
  rw [hQ, hp] at hht
  have hqbar_ht : qbar.height = 0 := by
    have h1 : (1 : ℕ∞) = 1 + qbar.height := hht
    by_cases htop : qbar.height = ⊤
    · rw [htop] at h1; simp at h1
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
      rw [← hn] at h1 ⊢
      have hn' : (1 : ℕ) = 1 + n :=
        Nat.cast_injective (R := ℕ∞) (by push_cast; exact h1)
      have hn0 : n = 0 := by omega
      rw [hn0]; rfl
  have hmin : qbar ∈ minimalPrimes ((K ⊗[F] R) ⧸ p.map inc) :=
    Ideal.height_eq_zero_iff.mp hqbar_ht
  have hred : IsReduced ((K ⊗[F] R) ⧸ p.map inc) := by
    let φ : K ⊗[F] R →ₐ[F] K ⊗[F] (R ⧸ p) :=
      Algebra.TensorProduct.map (AlgHom.id F K) (Ideal.Quotient.mkₐ F p)
    have hker_le : p.map inc ≤ RingHom.ker φ.toRingHom := by
      refine Ideal.map_le_iff_le_comap.mpr fun r hr ↦ ?_
      change φ (1 ⊗ₜ[F] r) = 0
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr hr, TensorProduct.tmul_zero]
    let fwd : (K ⊗[F] R) ⧸ p.map inc →+* K ⊗[F] (R ⧸ p) :=
      Ideal.Quotient.lift (p.map inc) φ.toRingHom fun x hx ↦ hker_le hx
    let _ : Algebra F ((K ⊗[F] R) ⧸ p.map inc) :=
      ((Ideal.Quotient.mk (p.map inc)).comp
        ((Algebra.TensorProduct.includeLeftRingHom (R := F) (A := K) (B := R)).comp
          (algebraMap F K))).toAlgebra
    let bwd_K : K →ₐ[F] (K ⊗[F] R) ⧸ p.map inc :=
      { (Ideal.Quotient.mk (p.map inc)).comp
          (Algebra.TensorProduct.includeLeftRingHom (R := F) (A := K) (B := R)) with
        commutes' := fun _ ↦ rfl }
    let bwd_R_hom : R ⧸ p →+* (K ⊗[F] R) ⧸ p.map inc :=
      Ideal.Quotient.lift p ((Ideal.Quotient.mk (p.map inc)).comp inc) fun r hr ↦ by
        simp only [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem inc hr
    let bwd_R : R ⧸ p →ₐ[F] (K ⊗[F] R) ⧸ p.map inc :=
      { bwd_R_hom with
        commutes' := fun a ↦ by
          change Ideal.Quotient.mk (p.map inc) ((1 : K) ⊗ₜ[F] algebraMap F R a) =
            Ideal.Quotient.mk (p.map inc) (algebraMap F K a ⊗ₜ[F] (1 : R))
          congr 1
          rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
            ← Algebra.algebraMap_eq_smul_one] }
    let bwd : K ⊗[F] (R ⧸ p) →+* (K ⊗[F] R) ⧸ p.map inc :=
      (Algebra.TensorProduct.productMap bwd_K bwd_R).toRingHom
    have hbf : ∀ x : (K ⊗[F] R) ⧸ p.map inc, bwd (fwd x) = x := fun x ↦ by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
      change bwd (φ z) = Ideal.Quotient.mk (p.map inc) z
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => simp [map_add, ha, hb]
      | tmul k r =>
        change (Algebra.TensorProduct.productMap bwd_K bwd_R)
            (k ⊗ₜ[F] Ideal.Quotient.mk p r) = Ideal.Quotient.mk (p.map inc) (k ⊗ₜ[F] r)
        rw [Algebra.TensorProduct.productMap_apply_tmul]
        change Ideal.Quotient.mk (p.map inc) (k ⊗ₜ[F] (1 : R)) *
            Ideal.Quotient.mk (p.map inc) ((1 : K) ⊗ₜ[F] r) =
          Ideal.Quotient.mk (p.map inc) (k ⊗ₜ[F] r)
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have _ : IsReduced (R ⧸ p) := inferInstance
    have _ : IsReduced (K ⊗[F] (R ⧸ p)) :=
      TauCeti.instIsReducedTensorProductOfPerfectField F K (R ⧸ p)
    exact isReduced_of_injective fwd (Function.LeftInverse.injective hbf)
  refine le_antisymm ?_ ?_
  · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q (Localization.AtPrime Q)]
    exact Ideal.map_mono hpleQ
  · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q (Localization.AtPrime Q),
      Ideal.map_le_iff_le_comap]
    intro x hx
    let T := (K ⊗[F] R) ⧸ p.map inc
    let L := Localization.AtPrime qbar
    have hredL : IsReduced L := IsLocalization.isReduced qbar.primeCompl L
    have hnil : algebraMap T L (Ideal.Quotient.mk (p.map inc) x) ∈ nilradical L := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      intro P' hP'
      have _ : P'.IsPrime := hP'
      have hsub : P'.comap (algebraMap T L) ≤ qbar := by
        intro t ht
        by_contra htq
        have hu : IsUnit (algebraMap T L t) :=
          IsLocalization.map_units L ⟨t, Ideal.mem_primeCompl_iff.mpr htq⟩
        exact hP'.ne_top (Ideal.eq_top_of_isUnit_mem P' ht hu)
      have hcomap_eq : P'.comap (algebraMap T L) = qbar :=
        le_antisymm hsub (hmin.2 ⟨hP'.comap _, bot_le⟩ hsub)
      have hx_qbar : Ideal.Quotient.mk (p.map inc) x ∈ qbar := Ideal.mem_map_of_mem _ hx
      rw [← hcomap_eq] at hx_qbar
      exact hx_qbar
    have hzeroL : algebraMap T L (Ideal.Quotient.mk (p.map inc) x) = 0 :=
      IsReduced.eq_zero _ (mem_nilradical.mp hnil)
    obtain ⟨⟨s, hs⟩, hsx⟩ := (IsLocalization.map_eq_zero_iff qbar.primeCompl L _).mp hzeroL
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective s
    have htQ : t ∉ Q := fun htQ ↦ hs (Ideal.mem_map_of_mem _ htQ)
    have htx : t * x ∈ p.map inc := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
      exact hsx
    have hu : IsUnit (algebraMap (K ⊗[F] R) (Localization.AtPrime Q) t) :=
      IsLocalization.map_units (Localization.AtPrime Q) ⟨t, Ideal.mem_primeCompl_iff.mpr htQ⟩
    obtain ⟨u, hu_eq⟩ := hu
    change algebraMap (K ⊗[F] R) (Localization.AtPrime Q) x ∈
      (p.map inc).map (algebraMap (K ⊗[F] R) (Localization.AtPrime Q))
    have hmul_eq : algebraMap (K ⊗[F] R) (Localization.AtPrime Q) x =
        (u⁻¹ : (Localization.AtPrime Q)ˣ) •
          algebraMap (K ⊗[F] R) (Localization.AtPrime Q) (t * x) := by
      rw [map_mul, ← hu_eq, Units.smul_def, smul_eq_mul, ← mul_assoc, Units.inv_mul, one_mul]
    rw [hmul_eq]
    exact Submodule.smul_mem _ _ (Ideal.mem_map_of_mem _ htx)

/-- Explicit Weil-divisor coefficients of a Cartier divisor pulled back along a field extension
`π_Y : Y_K ⟶ Y_F` over a perfect field `F`: for every codimension-one point `y_K : Y_K`,
either `coheight (π_Y y_K) = 0` and the pulled-back coefficient is `0`, or
`coheight (π_Y y_K) = 1` and the pulled-back coefficient equals the coefficient at `π_Y y_K`. -/
theorem coeff_toWeilDivisor_pullback_fieldBaseChange {F K : Type u} [Field F] [PerfectField F]
    [Field K] [Algebra F K] {Y_F Y_K : Scheme.{u}} [Y_F.Over (Spec (.of F))]
    [Y_K.Over (Spec (.of K))] [IsIntegral Y_F] [IsNormalScheme Y_F] [IsNoetherian Y_F]
    [IsIntegral Y_K] [IsNoetherian Y_K]
    (π_Y : Y_K ⟶ Y_F) [IsDominant π_Y]
    (H : IsPullback π_Y (Y_K ↘ Spec (.of K)) (Y_F ↘ Spec (.of F))
      (Spec.map (CommRingCat.ofHom (algebraMap F K))))
    (C_F : Scheme.CartierDivisor Y_F) (y_K : CodimensionOnePoint Y_K) :
    (Order.coheight (π_Y y_K.1) = 0 ∧
        WeilDivisor.coeff (Scheme.CartierDivisor.pullback π_Y C_F).toWeilDivisor y_K = 0) ∨
      ∃ hy_F : Order.coheight (π_Y y_K.1) = 1,
        WeilDivisor.coeff (Scheme.CartierDivisor.pullback π_Y C_F).toWeilDivisor y_K =
          WeilDivisor.coeff C_F.toWeilDivisor ⟨π_Y y_K.1, hy_F⟩ := by
  have _ : IsAffineHom π_Y := MorphismProperty.of_isPullback H.flip inferInstance
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hyFU₀, -⟩ :=
    Y_F.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (π_Y y_K.1)) isOpen_univ
  let U : Y_F.affineOpens := ⟨U₀, hU₀⟩
  have hpre_aff : IsAffineOpen (π_Y ⁻¹ᵁ U.1) := IsAffineHom.isAffine_preimage U.1 U.2
  let U_K : Y_K.affineOpens := ⟨π_Y ⁻¹ᵁ U.1, hpre_aff⟩
  let R := Γ(Y_F, U.1)
  let S := Γ(Y_K, U_K.1)
  let _ : Algebra F R :=
    ((Scheme.ΓSpecIso (.of F)).inv ≫ (Y_F ↘ Spec (.of F)).appLE ⊤ U.1 le_top).hom.toAlgebra
  obtain ⟨e, he_R, -⟩ := pullbackAffineOpenTensorEquiv₂ H U
  let inc : R →+* K ⊗[F] R :=
    (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := R)).toRingHom
  have happ_eq : (π_Y.app U.1).hom = e.toRingHom.comp inc := by ext r; exact (he_R r).symm
  let P_spec : Spec S := hpre_aff.primeIdealOf ⟨y_K.1, hyFU₀⟩
  let p_spec : Spec R := hU₀.primeIdealOf ⟨π_Y y_K.1, hyFU₀⟩
  have _ : IsOpenImmersion hpre_aff.fromSpec := by
    rw [← hpre_aff.isoSpec_inv_ι]; infer_instance
  have _ : IsOpenImmersion hU₀.fromSpec := by
    rw [← hU₀.isoSpec_inv_ι]; infer_instance
  have hP_ht : P_spec.asIdeal.height = 1 := by
    rw [idealHeight_eq_coheight S P_spec]
    exact ((coheight_eq_of_isOpenImmersion hpre_aff.fromSpec).symm.trans
      (congrArg Order.coheight (hpre_aff.fromSpec_primeIdealOf ⟨y_K.1, hyFU₀⟩))).trans y_K.2
  have hp_ht_eq : p_spec.asIdeal.height = Order.coheight (π_Y y_K.1) := by
    rw [idealHeight_eq_coheight R p_spec]
    exact (coheight_eq_of_isOpenImmersion hU₀.fromSpec).symm.trans
      (congrArg Order.coheight (hU₀.fromSpec_primeIdealOf ⟨π_Y y_K.1, hyFU₀⟩))
  let Q : Ideal (K ⊗[F] R) := P_spec.asIdeal.comap e.toRingHom
  have _ : Q.IsPrime := P_spec.isPrime.comap e.toRingHom
  have hQ_ht : Q.height = 1 := by
    rw [← hP_ht]
    exact e.height_comap P_spec.asIdeal
  have hQ_under : Q.comap inc = p_spec.asIdeal := by
    rw [Ideal.comap_comap, ← happ_eq, ← π_Y.appLE_eq_app]
    exact congrArg PrimeSpectrum.asIdeal
      (IsAffineOpen.comap_primeIdealOf_appLE U.1 hU₀ U_K.1 hpre_aff le_rfl hyFU₀)
  have _ : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian U
  have _ : IsNoetherianRing S := IsLocallyNoetherian.component_noetherian U_K
  have _ : IsNoetherianRing (K ⊗[F] R) := isNoetherianRing_of_ringEquiv S e.symm
  let _ : Algebra R (K ⊗[F] R) := inc.toAlgebra
  have _ : Module.Flat R (K ⊗[F] R) := by
    have _ : Module.Flat F K := Module.Flat.of_free
    let eR : (K ⊗[F] R) ≃ₗ[R] (R ⊗[F] K) :=
      { (Algebra.TensorProduct.comm F K R).toLinearEquiv with
        map_smul' := fun r x ↦ by
          induction x using TensorProduct.inductionOn with
          | add a b ha hb =>
            change (Algebra.TensorProduct.comm F K R) (r • (a + b)) =
              r • (Algebra.TensorProduct.comm F K R) (a + b)
            rw [smul_add, map_add, map_add, smul_add]
            exact congrArg₂ (· + ·) ha hb
          | tmul k r' =>
            change (Algebra.TensorProduct.comm F K R) (((1 : K) ⊗ₜ[F] r) * (k ⊗ₜ[F] r')) =
              r • (r' ⊗ₜ[F] k)
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.TensorProduct.comm_tmul,
              TensorProduct.smul_tmul', smul_eq_mul] }
    exact Module.Flat.of_linearEquiv eR
  have _ : Algebra.HasGoingDown R (K ⊗[F] R) := Algebra.HasGoingDown.of_flat
  have _ : Q.LiesOver p_spec.asIdeal := ⟨hQ_under.symm⟩
  have hht_add := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p_spec.asIdeal Q
  rw [hQ_ht] at hht_add
  have hp_le : p_spec.asIdeal.height ≤ 1 := by
    rw [hht_add]; exact le_self_add
  have hp_cases : p_spec.asIdeal.height = 0 ∨ p_spec.asIdeal.height = 1 := by
    by_cases htop : p_spec.asIdeal.height = ⊤
    · rw [htop] at hp_le; simp at hp_le
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
      rw [← hn] at hp_le ⊢
      have hn' : n ≤ 1 := ENat.natCast_le_natCast.mp hp_le
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn' with rfl | rfl
      · left; rfl
      · right; rfl
  rcases hp_cases with hp0 | hp1
  · left
    have hco0 : Order.coheight (π_Y y_K.1) = 0 := hp_ht_eq.symm.trans hp0
    refine ⟨hco0, ?_⟩
    obtain ⟨g, hg⟩ := C_F.exists_isLocalEquationAt (π_Y y_K.1)
    obtain ⟨V, hπV, hVg⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp hg
    have _ : Nonempty V := ⟨⟨π_Y y_K.1, hπV⟩⟩
    let S_bad : Set Y_F := ⋃ z ∈ (Scheme.principalCartierDivisor Y_F g).toWeilDivisor.support,
      closure ({(z : Y_F)} : Set Y_F)
    have hS_closed : IsClosed S_bad :=
      Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun _ _ ↦ isClosed_closure
    let V' : Y_F.Opens := V ⊓ ⟨S_badᶜ, hS_closed.isOpen_compl⟩
    have hπV' : π_Y y_K.1 ∈ V' := by
      refine ⟨hπV, ?_⟩
      intro hS
      obtain ⟨_, ⟨z, rfl⟩, ⟨_, ⟨_, rfl⟩, hmem⟩⟩ := hS
      have hle : (π_Y y_K.1) ≤ (z : Y_F) := by
        let _ := specializationOrder Y_F
        exact specializes_iff_mem_closure.mpr hmem
      have hco_le : Order.coheight (z : Y_F) ≤ Order.coheight (π_Y y_K.1) := by
        let _ := specializationOrder Y_F
        exact Order.coheight_anti hle
      rw [z.2, hco0] at hco_le
      exact absurd hco_le (by decide)
    have _ : Nonempty V' := ⟨⟨π_Y y_K.1, hπV'⟩⟩
    have hV'_le : V' ≤ V := inf_le_left
    have hC_V' : C_F |_ V' = Scheme.rationalUnitClass Y_F V' (Additive.ofMul 1) := by
      have h1 : C_F |_ V' = Scheme.rationalUnitClass Y_F V' (Additive.ofMul g) := by
        rw [← TopCat.Presheaf.restrict_restrict hV'_le le_top, ← hVg,
          Scheme.rationalUnitClass_restrict Y_F hV'_le]
      rw [h1]
      have hpc_coeff : ∀ z : CodimensionOnePoint Y_F,
          WeilDivisor.coeff (Scheme.principalCartierDivisor Y_F g).toWeilDivisor z =
            Y_F.ord (g : Y_F.functionField) z.1 := fun z ↦
        Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord (Scheme.principalCartierDivisor Y_F g)
          z (Opens.mem_top z.1) g (Scheme.principalCartierDivisor_restrict Y_F g ⊤).symm
      have hg_ord : ∀ z : CodimensionOnePoint Y_F, (z : Y_F) ∈ V' →
          0 ≤ Y_F.ord (g : Y_F.functionField) z.1 := by
        intro z hz
        by_contra hlt
        have hnz :
            WeilDivisor.coeff (Scheme.principalCartierDivisor Y_F g).toWeilDivisor z ≠ 0 := by
          rw [hpc_coeff z]
          exact ne_of_lt (not_le.mp hlt)
        exact hz.2 (Set.mem_biUnion (Finsupp.mem_support_iff.mpr hnz) (subset_closure rfl))
      have hginv_ord : ∀ z : CodimensionOnePoint Y_F, (z : Y_F) ∈ V' →
          0 ≤ Y_F.ord ((g⁻¹ : Y_F.functionFieldˣ) : Y_F.functionField) z.1 := by
        intro z hz
        have hord_inv :
            Y_F.ord (g⁻¹ : Y_F.functionField) z.1 = -Y_F.ord (g : Y_F.functionField) z.1 :=
          Y_F.ord_inv z.1 (g : Y_F.functionField)
        rw [Units.val_inv_eq_inv_val, hord_inv]
        by_contra hlt
        have hnz :
            WeilDivisor.coeff (Scheme.principalCartierDivisor Y_F g).toWeilDivisor z ≠ 0 := by
          rw [hpc_coeff z]
          omega
        exact hz.2 (Set.mem_biUnion (Finsupp.mem_support_iff.mpr hnz) (subset_closure rfl))
      obtain ⟨a, ha⟩ :=
        Scheme.exists_germToFunctionField_eq_of_ord_nonneg_of_isNormalScheme_hartogs hg_ord
      obtain ⟨b, hb⟩ :=
        Scheme.exists_germToFunctionField_eq_of_ord_nonneg_of_isNormalScheme_hartogs hginv_ord
      have hab : a * b = 1 := by
        apply Y_F.germToFunctionField_injective V'
        rw [map_mul, map_one, ha, hb, Units.val_inv_eq_inv_val, mul_inv_cancel₀ g.ne_zero]
      let u : Γ(Y_F, V')ˣ := Units.mkOfMulEqOne a b hab
      have hu : Units.map (Y_F.germToFunctionField V').hom u = g := Units.ext ha
      rw [← hu, Scheme.rationalUnitClass_germToFunctionField_eq_zero Y_F V' u,
        show Additive.ofMul (1 : Y_F.functionFieldˣ) = 0 from rfl, map_zero]
    have hpb_V' := Scheme.CartierDivisor.pullback_restrict_of_restrict_eq_rationalUnitClass
      π_Y C_F V' (Additive.ofMul 1) hC_V'
    have _ : Nonempty (π_Y ⁻¹ᵁ V') := ⟨⟨y_K.1, hπV'⟩⟩
    rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ y_K hπV'
      (Units.map π_Y.functionFieldMap.hom.toMonoidHom 1) hpb_V'.symm]
    simp [Y_K.ord_one]
  · right
    have hy_F : Order.coheight (π_Y y_K.1) = 1 := hp_ht_eq.symm.trans hp1
    refine ⟨hy_F, ?_⟩
    let yF : CodimensionOnePoint Y_F := ⟨π_Y y_K.1, hy_F⟩
    obtain ⟨g, hg⟩ := C_F.exists_isLocalEquationAt yF.1
    obtain ⟨V, hyFV, hVg⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp hg
    have _ : Nonempty V := ⟨⟨yF.1, hyFV⟩⟩
    have _ : Nonempty (π_Y ⁻¹ᵁ V) := ⟨⟨y_K.1, hyFV⟩⟩
    have hpb_V := Scheme.CartierDivisor.pullback_restrict_rationalUnitClass π_Y hVg
    rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ y_K hyFV _ hpb_V,
      Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ yF hyFV _ hVg]
    simp only [Units.coe_map]
    have _ : IsDiscreteValuationRing (Y_F.presheaf.stalk yF.1) :=
      IsNormalScheme.isDiscreteValuationRing_stalk yF.1 yF.2
    obtain ⟨ϖ, hϖ_irr⟩ := IsDiscreteValuationRing.exists_irreducible (Y_F.presheaf.stalk yF.1)
    have hϖ_max : IsLocalRing.maximalIdeal (Y_F.presheaf.stalk yF.1) = Ideal.span {ϖ} :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ_irr
    obtain ⟨n, u, hgu'⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
      (K := Y_F.functionField) hϖ_irr g.ne_zero
    have hgu : algebraMap (Y_F.presheaf.stalk yF.1) Y_F.functionField u *
        algebraMap (Y_F.presheaf.stalk yF.1) Y_F.functionField ϖ ^ n = (g : Y_F.functionField) := by
      rw [hgu', Units.smul_def, Algebra.smul_def]
    have hϖ_ne : ϖ ≠ 0 := hϖ_irr.ne_zero
    have hϖ_alg_ne : algebraMap (Y_F.presheaf.stalk yF.1) Y_F.functionField ϖ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hϖ_ne
    have hu_alg_ne : algebraMap (Y_F.presheaf.stalk yF.1) Y_F.functionField u ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr u.ne_zero
    have hord_F_u :
        Y_F.ord (algebraMap (Y_F.presheaf.stalk yF.1) Y_F.functionField u) yF.1 = 0 := by
      rw [Scheme.ord_algebraMap_stalk_eq_zero_iff yF.2 specializes_rfl u.ne_zero]
      simp [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    have hord_F_ϖ :
        Y_F.ord (algebraMap (Y_F.presheaf.stalk yF.1) Y_F.functionField ϖ) yF.1 = 1 := by
      refine Scheme.ord_algebraMap_stalk_eq_one yF.2 specializes_rfl ?_
      simpa using hϖ_max
    have hord_F : Y_F.ord (g : Y_F.functionField) yF.1 = n := by
      rw [← hgu, Y_F.ord_mul hu_alg_ne (zpow_ne_zero n hϖ_alg_ne), hord_F_u, zero_add,
        Y_F.ord_zpow, hord_F_ϖ, mul_one]
    have hstalk_map_max :
        (IsLocalRing.maximalIdeal (Y_F.presheaf.stalk yF.1)).map (π_Y.stalkMap y_K.1).hom =
          IsLocalRing.maximalIdeal (Y_K.presheaf.stalk y_K.1) := by
      let _ : Algebra R (Y_F.presheaf.stalk yF.1) :=
        (Y_F.presheaf.germ U.1 yF.1 hyFU₀).hom.toAlgebra
      let _ : Algebra S (Y_K.presheaf.stalk y_K.1) :=
        (Y_K.presheaf.germ U_K.1 y_K.1 hyFU₀).hom.toAlgebra
      have _ : IsLocalization.AtPrime (Y_F.presheaf.stalk yF.1) p_spec.asIdeal :=
        IsAffineOpen.isLocalization_stalk hU₀ ⟨yF.1, hyFU₀⟩
      have _ : IsLocalization.AtPrime (Y_K.presheaf.stalk y_K.1) P_spec.asIdeal :=
        hpre_aff.isLocalization_stalk ⟨y_K.1, hyFU₀⟩
      have hmap_sub : Submonoid.map e.toMonoidHom Q.primeCompl = P_spec.asIdeal.primeCompl := by
        ext z
        simp only [Submonoid.mem_map]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hz
          refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
          change e.symm z ∉ Q
          intro hmem
          rw [Ideal.mem_comap] at hmem
          change e (e.symm z) ∈ P_spec.asIdeal at hmem
          rw [e.apply_symm_apply] at hmem
          exact hz hmem
      let eQ : Localization.AtPrime Q ≃+* Y_K.presheaf.stalk y_K.1 :=
        IsLocalization.ringEquivOfRingEquiv (M := Q.primeCompl) (T := P_spec.asIdeal.primeCompl)
          (Localization.AtPrime Q) (Y_K.presheaf.stalk y_K.1) e hmap_sub
      have hmaxQ := maximalIdeal_eq_map_of_height_one_tensor (F := F) (K := K)
        p_spec.asIdeal hp1 Q hQ_ht hQ_under
      have hcomm_stalk : ∀ r : R,
          (π_Y.stalkMap y_K.1).hom (Y_F.presheaf.germ U.1 yF.1 hyFU₀ r) =
            Y_K.presheaf.germ U_K.1 y_K.1 hyFU₀ ((π_Y.app U.1).hom r) := fun r ↦
        ConcreteCategory.congr_hom (π_Y.germ_stalkMap U.1 y_K.1 hyFU₀) r
      refine le_antisymm ?_ ?_
      · refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
        rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        exact (IsLocalRing.mem_maximalIdeal x).mp hx (IsLocalHom.map_nonunit _ hu)
      · have hgen_S : (p_spec.asIdeal.map (π_Y.app U.1).hom).map
            (Y_K.presheaf.germ U_K.1 y_K.1 hyFU₀).hom =
            IsLocalRing.maximalIdeal (Y_K.presheaf.stalk y_K.1) := by
          have h1 : (p_spec.asIdeal.map inc).map
              (eQ.toRingHom.comp (algebraMap (K ⊗[F] R) (Localization.AtPrime Q))) =
              IsLocalRing.maximalIdeal (Y_K.presheaf.stalk y_K.1) := by
            rw [← Ideal.map_map, hmaxQ]
            refine le_antisymm ?_ ?_
            · refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
              rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
              intro hu
              exact (IsLocalRing.mem_maximalIdeal x).mp hx
                (by simpa using hu.map eQ.symm.toRingHom)
            · intro y hy
              rw [← eQ.apply_symm_apply y]
              refine Ideal.mem_map_of_mem eQ.toRingHom ?_
              rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
              intro hu
              exact (IsLocalRing.mem_maximalIdeal y).mp hy
                (by simpa using hu.map eQ.toRingHom)
          have h2 : (eQ.toRingHom.comp (algebraMap (K ⊗[F] R) (Localization.AtPrime Q))).comp inc =
              (Y_K.presheaf.germ U_K.1 y_K.1 hyFU₀).hom.comp (π_Y.app U.1).hom := by
            ext r
            rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, happ_eq,
              RingHom.comp_apply]
            exact IsLocalization.ringEquivOfRingEquiv_eq hmap_sub (inc r)
          rw [Ideal.map_map, ← h2, ← Ideal.map_map]
          exact h1
        rw [← hgen_S, Ideal.map_map, Ideal.map_le_iff_le_comap]
        intro r hr
        rw [Ideal.mem_comap, RingHom.comp_apply, ← hcomm_stalk r]
        refine Ideal.mem_map_of_mem _ ?_
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p_spec.asIdeal (Y_F.presheaf.stalk yF.1)]
        exact Ideal.mem_map_of_mem _ hr
    have hϖK_max : IsLocalRing.maximalIdeal (Y_K.presheaf.stalk y_K.1) =
        Ideal.span {(π_Y.stalkMap y_K.1).hom ϖ} := by
      rw [← hstalk_map_max, hϖ_max, Ideal.map_span, Set.image_singleton]
    have hff_stalk : ∀ b : Y_F.presheaf.stalk yF.1,
        π_Y.functionFieldMap.hom (algebraMap (Y_F.presheaf.stalk yF.1) Y_F.functionField b) =
          algebraMap (Y_K.presheaf.stalk y_K.1) Y_K.functionField ((π_Y.stalkMap y_K.1).hom b) := by
      intro b
      exact Scheme.Hom.functionFieldMap_algebraMap_stalk π_Y y_K.1 b
    have hϖK_ne : (π_Y.stalkMap y_K.1).hom ϖ ≠ 0 := by
      intro h0
      have h1 := hff_stalk ϖ
      rw [h0, map_zero] at h1
      exact hϖ_alg_ne ((map_eq_zero_iff _ π_Y.functionFieldMap.hom.injective).mp h1)
    have hϖK_alg_ne :
        algebraMap (Y_K.presheaf.stalk y_K.1) Y_K.functionField ((π_Y.stalkMap y_K.1).hom ϖ) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hϖK_ne
    let uK : (Y_K.presheaf.stalk y_K.1)ˣ := Units.map (π_Y.stalkMap y_K.1).hom.toMonoidHom u
    have huK_alg_ne :
        algebraMap (Y_K.presheaf.stalk y_K.1) Y_K.functionField uK ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr uK.ne_zero
    have hord_K_u :
        Y_K.ord (algebraMap (Y_K.presheaf.stalk y_K.1) Y_K.functionField uK) y_K.1 = 0 := by
      rw [Scheme.ord_algebraMap_stalk_eq_zero_iff y_K.2 specializes_rfl uK.ne_zero]
      simp [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    have hord_K_ϖ :
        Y_K.ord (algebraMap (Y_K.presheaf.stalk y_K.1) Y_K.functionField
          ((π_Y.stalkMap y_K.1).hom ϖ)) y_K.1 = 1 := by
      refine Scheme.ord_algebraMap_stalk_eq_one y_K.2 specializes_rfl ?_
      simpa using hϖK_max
    change Y_K.ord (π_Y.functionFieldMap.hom (g : Y_F.functionField)) y_K.1 =
      Y_F.ord (g : Y_F.functionField) yF.1
    rw [hord_F, ← hgu, map_mul, map_zpow₀, hff_stalk u, hff_stalk ϖ]
    change Y_K.ord (algebraMap (Y_K.presheaf.stalk y_K.1) Y_K.functionField uK *
      (algebraMap (Y_K.presheaf.stalk y_K.1) Y_K.functionField ((π_Y.stalkMap y_K.1).hom ϖ)) ^ n)
        y_K.1 = n
    rw [Y_K.ord_mul huK_alg_ne (zpow_ne_zero n hϖK_alg_ne), hord_K_u, zero_add,
      Y_K.ord_zpow, hord_K_ϖ, mul_one]

/-- Compatibility of canonical divisors is preserved under base change along a field extension
`Spec K ⟶ Spec F` over a perfect field `F`. -/
theorem isCompatibleCanonicalDivisor_pullback_fieldBaseChange {F K : Type u} [Field F]
    [PerfectField F] [Field K] [Algebra F K]
    {X_F Y_F X Y_K : Scheme.{u}}
    [Scheme.Over X_F (Spec (.of F))] [Scheme.Over Y_F (Spec (.of F))]
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y_K (Spec (.of K))]
    [IsIntegral X_F] [IsNormalScheme X_F] [IsNoetherian X_F]
    [LocallyOfFiniteType (X_F ↘ Spec (.of F))] [Smooth (X_F ↘ Spec (.of F))]
    [IsIntegral Y_F] [IsNormalScheme Y_F] [IsNoetherian Y_F]
    [LocallyOfFiniteType (Y_F ↘ Spec (.of F))] [Smooth (Y_F ↘ Spec (.of F))]
    [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [Smooth (X ↘ Spec (.of K))]
    [IsIntegral Y_K] [IsNormalScheme Y_K] [IsNoetherian Y_K]
    [LocallyOfFiniteType (Y_K ↘ Spec (.of K))] [Smooth (Y_K ↘ Spec (.of K))]
    (f_F : Y_F ⟶ X_F) [f_F.IsOver (Spec (.of F))] [IsModification f_F]
    (π : X ⟶ X_F) [IsDominant π]
    (HX : IsPullback π (X ↘ Spec (.of K)) (X_F ↘ Spec (.of F))
      (Spec.map (CommRingCat.ofHom (algebraMap F K))))
    (π_Y : Y_K ⟶ Y_F) [IsDominant π_Y]
    (f_K : Y_K ⟶ X) [f_K.IsOver (Spec (.of K))]
    (HY : IsPullback π_Y f_K f_F π)
    (C_XF : Scheme.CartierDivisor X_F) (C_YF : Scheme.CartierDivisor Y_F)
    (hcomp_F : SchemeWeilDivisor.IsCompatibleCanonicalDivisor F f_F
      C_XF.toWeilDivisor C_YF.toWeilDivisor) :
    SchemeWeilDivisor.IsCompatibleCanonicalDivisor K f_K
      (Scheme.CartierDivisor.pullback π C_XF).toWeilDivisor
      (Scheme.CartierDivisor.pullback π_Y C_YF).toWeilDivisor := by
  have HY_spec : IsPullback π_Y (Y_K ↘ Spec (.of K)) (Y_F ↘ Spec (.of F))
      (Spec.map (CommRingCat.ofHom (algebraMap F K))) := by
    have h1 := HY.paste_vert HX
    rwa [comp_over f_K, comp_over f_F] at h1
  refine ⟨isCanonicalDivisor_pullback_fieldBaseChange π HX C_XF hcomp_F.1,
    isCanonicalDivisor_pullback_fieldBaseChange π_Y HY_spec C_YF hcomp_F.2.1, fun y_K hy_K ↦ ?_⟩
  have hfx_max : y_K.1 ∈ f_K ⁻¹ᵁ f_K.maxIsoOpen := by
    by_contra hnot
    exact hy_K hnot
  have _ : IsIso (f_K ∣_ f_K.maxIsoOpen) := f_K.isIso_morphismRestrict_maxIsoOpen
  have hx_co : Order.coheight (f_K y_K.1) = 1 := by
    let e := asIso (f_K ∣_ f_K.maxIsoOpen)
    let p : (f_K ⁻¹ᵁ f_K.maxIsoOpen).toScheme := ⟨y_K.1, hfx_max⟩
    have h1 : Order.coheight p = 1 :=
      (coheight_eq_of_isOpenImmersion (f_K ⁻¹ᵁ f_K.maxIsoOpen).ι (x := p)).symm.trans y_K.2
    have h2 : Order.coheight (e.hom p) = 1 :=
      (coheight_eq_of_isOpenImmersion e.hom (x := p)).trans h1
    have h3 : f_K.maxIsoOpen.ι (e.hom p) = f_K y_K.1 :=
      congrArg (fun g : (f_K ⁻¹ᵁ f_K.maxIsoOpen).toScheme ⟶ X ↦ g p)
        (morphismRestrict_ι f_K f_K.maxIsoOpen)
    rw [← h3]
    exact (coheight_eq_of_isOpenImmersion f_K.maxIsoOpen.ι (x := e.hom p)).trans h2
  let x_K : CodimensionOnePoint X := ⟨f_K y_K.1, hx_co⟩
  refine ⟨x_K, rfl, ?_⟩
  have hcomm_pt : f_F (π_Y y_K.1) = π x_K.1 := by
    change (π_Y ≫ f_F) y_K.1 = (f_K ≫ π) y_K.1
    rw [HY.w]
  rcases coeff_toWeilDivisor_pullback_fieldBaseChange π HX C_XF x_K with
    ⟨hxF0, hxF_coeff⟩ | ⟨hxF1, hxF_coeff⟩
  · rcases coeff_toWeilDivisor_pullback_fieldBaseChange π_Y HY_spec C_YF y_K with
      ⟨-, hyF_coeff⟩ | ⟨hyF1, -⟩
    · exact hyF_coeff.trans hxF_coeff.symm
    · exfalso
      have hmaxF : π_Y y_K.1 ∈ f_F ⁻¹ᵁ f_F.maxIsoOpen := by
        change f_F (π_Y y_K.1) ∈ f_F.maxIsoOpen
        rw [hcomm_pt]
        have hgen : π x_K.1 = genericPoint X_F := by
          let _ := specializationOrder X_F
          have hmax : IsMax (π x_K.1) := Order.coheight_eq_zero.mp hxF0
          have hle : π x_K.1 ≤ genericPoint X_F :=
            (genericPoint_spec X_F).specializes (Set.mem_univ (π x_K.1))
          exact le_antisymm hle (hmax hle)
        rw [hgen]
        obtain ⟨U, hUd, -, hUiso⟩ := IsModification.exists_isIso_morphismRestrict (f := f_F)
        exact (f_F.le_maxIsoOpen_iff.mpr hUiso)
          (((genericPoint_spec X_F).mem_open_set_iff U.isOpen).mpr (by simpa using hUd.nonempty))
      have _ : IsIso (f_F ∣_ f_F.maxIsoOpen) := f_F.isIso_morphismRestrict_maxIsoOpen
      have hco_eq : Order.coheight (f_F (π_Y y_K.1)) = Order.coheight (π_Y y_K.1) := by
        let e := asIso (f_F ∣_ f_F.maxIsoOpen)
        let p : (f_F ⁻¹ᵁ f_F.maxIsoOpen).toScheme := ⟨π_Y y_K.1, hmaxF⟩
        have h3 : f_F.maxIsoOpen.ι (e.hom p) = f_F (π_Y y_K.1) :=
          congrArg (fun g : (f_F ⁻¹ᵁ f_F.maxIsoOpen).toScheme ⟶ X_F ↦ g p)
            (morphismRestrict_ι f_F f_F.maxIsoOpen)
        rw [← h3, coheight_eq_of_isOpenImmersion f_F.maxIsoOpen.ι (x := e.hom p),
          coheight_eq_of_isOpenImmersion e.hom (x := p),
          ← coheight_eq_of_isOpenImmersion (f_F ⁻¹ᵁ f_F.maxIsoOpen).ι (x := p)]
        rfl
      rw [hcomm_pt, hxF0, hyF1] at hco_eq
      exact absurd hco_eq (by decide)
  · let x_F : CodimensionOnePoint X_F := ⟨π x_K.1, hxF1⟩
    have hxF_max : (x_F : X_F) ∈ f_F.maxIsoOpen :=
      mem_maxIsoOpen_of_coheight_eq_one f_F x_F
    have hfyF_max : π_Y y_K.1 ∈ f_F ⁻¹ᵁ f_F.maxIsoOpen :=
      show f_F (π_Y y_K.1) ∈ f_F.maxIsoOpen from hcomm_pt.symm ▸ hxF_max
    have _ : IsIso (f_F ∣_ f_F.maxIsoOpen) := f_F.isIso_morphismRestrict_maxIsoOpen
    have hyF1 : Order.coheight (π_Y y_K.1) = 1 := by
      let e := asIso (f_F ∣_ f_F.maxIsoOpen)
      let p : (f_F ⁻¹ᵁ f_F.maxIsoOpen).toScheme := ⟨π_Y y_K.1, hfyF_max⟩
      have h3 : f_F.maxIsoOpen.ι (e.hom p) = f_F (π_Y y_K.1) :=
        congrArg (fun g : (f_F ⁻¹ᵁ f_F.maxIsoOpen).toScheme ⟶ X_F ↦ g p)
          (morphismRestrict_ι f_F f_F.maxIsoOpen)
      have hco_eq : Order.coheight (f_F (π_Y y_K.1)) = Order.coheight (π_Y y_K.1) := by
        rw [← h3, coheight_eq_of_isOpenImmersion f_F.maxIsoOpen.ι (x := e.hom p),
          coheight_eq_of_isOpenImmersion e.hom (x := p),
          ← coheight_eq_of_isOpenImmersion (f_F ⁻¹ᵁ f_F.maxIsoOpen).ι (x := p)]
        rfl
      rw [← hco_eq, hcomm_pt]
      exact hxF1
    rcases coeff_toWeilDivisor_pullback_fieldBaseChange π_Y HY_spec C_YF y_K with
      ⟨hyF0, -⟩ | ⟨hyF1', hyF_coeff⟩
    · exact absurd (hyF0.symm.trans hyF1) (by decide)
    · have hyF_nexc : (π_Y y_K.1) ∉ f_F.exceptionalLocus := fun hex ↦ hex hfyF_max
      obtain ⟨x_F', hxF'_eq, hcoeff_eq⟩ := hcomp_F.2.2 ⟨π_Y y_K.1, hyF1'⟩ hyF_nexc
      have hxF'_is : x_F' = x_F := Subtype.ext (hxF'_eq.symm.trans hcomm_pt)
      change WeilDivisor.coeff (Scheme.CartierDivisor.pullback π_Y C_YF).toWeilDivisor y_K =
        WeilDivisor.coeff (Scheme.CartierDivisor.pullback π C_XF).toWeilDivisor x_K
      rw [hyF_coeff, hxF_coeff]
      change (C_YF.toWeilDivisor : CodimensionOnePoint Y_F → ℤ) ⟨π_Y y_K.1, hyF1'⟩ =
        (C_XF.toWeilDivisor : CodimensionOnePoint X_F → ℤ) x_F
      rw [hcoeff_eq, hxF'_is]

end CartierDivisorBaseChange

/-! ### 3. Finite Prime-Divisor Infima as Effective Cartier Ideal Sheaves -/

section PrimeDivisorInfimum

/-- On a regular scheme `Z`, every prime divisor ideal sheaf is effective Cartier. -/
theorem primeDivisorIdeal_isEffectiveCartier {Z : Scheme.{u}}
    [IsRegular Z] (z : CodimensionOnePoint Z) : (Z.primeDivisorIdeal z).IsEffectiveCartier := by
  have _ := IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular Z
  rw [Scheme.primeDivisorIdeal_def]
  exact Scheme.IdealSheafData.isEffectiveCartier_vanishingIdeal_closure_singleton z.2

/-- The Weil divisor associated to a prime divisor ideal sheaf on a regular integral Noetherian
scheme is `WeilDivisor.ofPoint z`. -/
theorem primeDivisorIdeal_toCartierDivisor_toWeilDivisor {Z : Scheme.{u}} [IsIntegral Z]
    [IsNoetherian Z] [IsRegular Z] (z : CodimensionOnePoint Z) :
    (primeDivisorIdeal_isEffectiveCartier z).toCartierDivisor.toWeilDivisor =
      WeilDivisor.ofPoint z := by
  have hEC := primeDivisorIdeal_isEffectiveCartier z
  ext y
  obtain ⟨U, hyU, a, -, hUa⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff _).mp hEC y.1
  have _ : Nonempty U.1 := ⟨⟨y.1, hyU⟩⟩
  rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ y hyU _
    (hEC.toCartierDivisor_restrict_of_ideal_eq_span U hUa).symm]
  simp only [Units.val_mk0, ← Z.algebraMap_germ_eq_germToFunctionField hyU a]
  have hygerm0 : Z.presheaf.germ U.1 y.1 hyU a ≠ 0 :=
    (map_ne_zero_iff _ (germ_injective_of_isIntegral Z y.1 hyU)).mpr
      (hEC.ne_zero_of_ideal_eq_span hUa)
  have hmap := congrArg (Ideal.map (Z.presheaf.germ U.1 y.1 hyU).hom) hUa
  rw [Ideal.map_span, Set.image_singleton, Scheme.primeDivisorIdeal_def] at hmap
  by_cases hyz : y = z
  · subst hyz
    rw [WeilDivisor.coeff_ofPoint_self]
    rw [Scheme.IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_of_specializes
      hyU specializes_rfl] at hmap
    exact Scheme.ord_algebraMap_stalk_eq_one y.2 specializes_rfl hmap
  · rw [WeilDivisor.coeff_ofPoint_of_ne hyz]
    rw [Scheme.IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_of_not_specializes
      hyU (fun hsp ↦ hyz (CodimensionOnePoint.eq_of_specializes hsp).symm)] at hmap
    rw [Scheme.ord_algebraMap_stalk_eq_zero_iff y.2 specializes_rfl hygerm0, Ideal.mem_comap,
      TopCat.Presheaf.stalkSpecializes_refl, CommRingCat.hom_id, RingHom.id_apply,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact Ideal.span_singleton_eq_top.mp hmap.symm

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

/-- On a regular integral normal Noetherian scheme `Y`, the finite infimum of powers of distinct
prime-divisor ideal sheaves equals the ideal sheaf of the corresponding effective Cartier divisor
sum. -/
theorem iInf_primeDivisorIdeal_pow_eq_idealSheaf {Y : Scheme.{u}} [IsIntegral Y]
    [IsNormalScheme Y] [IsNoetherian Y] [IsRegular Y]
    (S : Finset (CodimensionOnePoint Y)) (m : CodimensionOnePoint Y → ℕ) :
    let D : Scheme.CartierDivisor Y :=
      ∑ y ∈ S, m y • (primeDivisorIdeal_isEffectiveCartier y).toCartierDivisor
    have hD : D.IsEffective := by
      rw [Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_of_isNormalScheme]
      intro z
      change (0 : ℤ) ≤ D.toWeilDivisor z
      rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_sum, Finsupp.coe_finsetSum,
        Finset.sum_apply]
      refine Finset.sum_nonneg fun y _ ↦ ?_
      rw [map_nsmul, Scheme.CartierDivisor.toWeilDivisorHom_apply,
        primeDivisorIdeal_toCartierDivisor_toWeilDivisor]
      simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (by
        change (0 : ℤ) ≤ WeilDivisor.coeff (WeilDivisor.ofPoint y) z
        by_cases hyz : z = y
        · subst hyz; simp [WeilDivisor.coeff_ofPoint_self]
        · simp [WeilDivisor.coeff_ofPoint_of_ne hyz])
    (⨅ y : S, Y.primeDivisorIdeal y.1 ^ m y.1) = hD.idealSheaf := by
  classical
  intro D hD
  have hD_weil : D.toWeilDivisor = ∑ y ∈ S, m y • WeilDivisor.ofPoint y := by
    rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_nsmul, Scheme.CartierDivisor.toWeilDivisorHom_apply,
      primeDivisorIdeal_toCartierDivisor_toWeilDivisor]
  have hD_coeff : ∀ z : CodimensionOnePoint Y,
      WeilDivisor.coeff D.toWeilDivisor z = if z ∈ S then (m z : ℤ) else 0 := fun z ↦ by
    rw [hD_weil]
    change (∑ y ∈ S, m y • WeilDivisor.ofPoint y) z = if z ∈ S then (m z : ℤ) else 0
    rw [Finsupp.coe_finsetSum, Finset.sum_apply]
    have hterm : ∀ y ∈ S, (m y • WeilDivisor.ofPoint y) z =
        if y = z then (m z : ℤ) else 0 := fun y _ ↦ by
      simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul]
      change (m y : ℤ) * WeilDivisor.coeff (WeilDivisor.ofPoint y) z = _
      by_cases hyz : y = z
      · subst hyz; simp [WeilDivisor.coeff_ofPoint_self]
      · simp [hyz, WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hyz)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have hmem_single : ∀ (y : CodimensionOnePoint Y) (V : Y.affineOpens) (t : Γ(Y, V.1)),
      t ∈ (Y.primeDivisorIdeal y ^ m y).ideal V ↔
        ∀ (hyV : y.1 ∈ V.1),
          let _ : Nonempty V.1 := ⟨⟨y.1, hyV⟩⟩
          t = 0 ∨ (m y : ℤ) ≤ Y.ord (Y.germToFunctionField V.1 t) y.1 := fun y V t ↦ by
    have hEC := primeDivisorIdeal_pow_isEffectiveCartier y (m y)
    have hEy := hEC.isEffective_toCartierDivisor
    rw [← hEC.idealSheaf_isEffective_toCartierDivisor, hEy.mem_idealSheaf_ideal_iff,
      Scheme.CartierDivisor.sections_eq_toWeilDivisor_of_isNormalScheme,
      SchemeWeilDivisor.mem_sections]
    have hneg : (-hEC.toCartierDivisor).toWeilDivisor = -(m y • WeilDivisor.ofPoint y) := by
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
  refine le_antisymm ?_ ?_
  · intro V t ht
    rw [hD.mem_idealSheaf_ideal_iff,
      Scheme.CartierDivisor.sections_eq_toWeilDivisor_of_isNormalScheme,
      SchemeWeilDivisor.mem_sections]
    intro z hzV
    have _ : Nonempty V.1 := ⟨⟨z.1, hzV⟩⟩
    rw [Scheme.rationalFunctionsEquiv_toRationalFunctions_app]
    have hneg : (-D).toWeilDivisor = -D.toWeilDivisor := by
      rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_neg,
        Scheme.CartierDivisor.toWeilDivisorHom_apply]
    rw [hneg]
    by_cases ht0 : t = 0
    · left; rw [ht0, map_zero]
    right
    change -(WeilDivisor.coeff (-D.toWeilDivisor) z) ≤ Y.ord (Y.germToFunctionField V.1 t) z.1
    rw [WeilDivisor.coeff_neg, neg_neg, hD_coeff z]
    split_ifs with hzS
    · have hle_z : (⨅ y : S, Y.primeDivisorIdeal y.1 ^ m y.1) ≤ Y.primeDivisorIdeal z ^ m z :=
        iInf_le (fun y : S ↦ Y.primeDivisorIdeal y.1 ^ m y.1) ⟨z, hzS⟩
      exact ((hmem_single z V t).mp (hle_z V ht) hzV).resolve_left ht0
    · rw [← Y.algebraMap_germ_eq_germToFunctionField hzV t]
      exact Scheme.ord_algebraMap_stalk_nonneg z.2 specializes_rfl _
  · refine le_iInf fun y ↦ ?_
    intro V t ht
    rw [hD.mem_idealSheaf_ideal_iff,
      Scheme.CartierDivisor.sections_eq_toWeilDivisor_of_isNormalScheme,
      SchemeWeilDivisor.mem_sections] at ht
    rw [hmem_single y.1 V t]
    intro hyV
    have _ : Nonempty V.1 := ⟨⟨y.1, hyV⟩⟩
    rcases ht y.1 hyV with h0 | hle
    · rw [Scheme.rationalFunctionsEquiv_toRationalFunctions_app] at h0
      left; exact (map_eq_zero_iff _ (Y.germToFunctionField_injective V.1)).mp h0
    · rw [Scheme.rationalFunctionsEquiv_toRationalFunctions_app] at hle
      have hneg : (-D).toWeilDivisor = -D.toWeilDivisor := by
        rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_neg,
          Scheme.CartierDivisor.toWeilDivisorHom_apply]
      rw [hneg] at hle
      change -(WeilDivisor.coeff (-D.toWeilDivisor) y.1) ≤ _ at hle
      rw [WeilDivisor.coeff_neg, neg_neg, hD_coeff y.1] at hle
      simp only [y.2, ↓reduceIte] at hle
      exact Or.inr hle

/-- Scheme-theoretic ideal-sheaf pushforward preserves arbitrary infima (right adjoint to
`comap`). -/
theorem map_iInf_idealSheaf {Y X : Scheme.{u}} (f : Y ⟶ X) {ι : Type*}
    (J : ι → Y.IdealSheafData) :
    (⨅ i, J i).map f = ⨅ i, (J i).map f := by
  refine le_antisymm (le_iInf fun i ↦ Scheme.IdealSheafData.map_mono f (iInf_le J i)) ?_
  rw [Scheme.IdealSheafData.le_map_iff_comap_le]
  exact le_iInf fun i ↦ Scheme.IdealSheafData.le_map_iff_comap_le.mp (iInf_le _ i)

end PrimeDivisorInfimum

end PaperLib.AlgebraicGeometry.ResolutionOfSingularities
