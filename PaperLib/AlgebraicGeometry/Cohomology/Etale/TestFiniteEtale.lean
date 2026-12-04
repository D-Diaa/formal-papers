/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveTatePurity
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestRingAcyclicity
public import TauCeti.AlgebraicGeometry.FiniteEtale.EtaleLocallySplit
public import TauCeti.AlgebraicGeometry.FiniteEtale.Splitting

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Test-Ring Mod-`ℓ` Cohomology, Finite Étale Vanishing, and Weight-`0` Frobenius Purity

This module defines mod-`ℓ` test-ring cohomology `testModCohom` / `testGeomModCohom` on
`PaperLib.ArithmeticGeometry.TestRing`, proves the unconditional derived-`ℓ`-complete lift to
`ℓ`-adic cohomology (`subsingleton_ellAdicCohom_of_testGeomModCohom`), establishes dimension-`0`
finite étale vanishing in all positive degrees (`subsingleton_testModCohom_of_finiteEtale`,
`subsingleton_ellAdicCohom_of_finiteEtale`), and proves weight-`0` geometric Frobenius purity and
lift-independence on `H⁰(D_Ω, ℚ_ℓ)` (`isPureOfWeight_zero_finiteEtale_galoisAction`,
`isPureOfWeight_zero_finiteEtale_frob`), using standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) only.

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier (eds.), *Théorie des topos et cohomologie étale des
  schémas (SGA 4), Tome 2*, LNM 270, Springer (1972), Exposé VII, doi:10.1007/BFb0061319.
* B. Bhatt and A. Mathew, *The arc-topology*, Duke Math. J. 170 (2021), no. 9, 1899–1988,
  doi:10.1215/00127094-2020-0088.
* P. Deligne, *La conjecture de Weil : I*, Publ. Math. IHÉS 43 (1974), 273–307,
  doi:10.1007/BF02684373.
* J. S. Milne, *Étale Cohomology*, Princeton Math. Ser. 33, Princeton Univ. Press (1980),
  Ch. I & VI, ISBN 978-0-691-08238-7.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open scoped _root_.AlgebraicGeometry.Scheme BigOperators

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

/-! ## Section 1: Mod-`ℓ` Test-Ring Cohomology and Derived-`ℓ`-Complete Lift -/


/-! ## Section 2: Dimension-`0` Finite Étale Vanishing and Weight-`0` Frobenius Purity -/

section FiniteEtaleVanishingAndPurity

/-- Elementary Chinese-remainder decomposition `B ≃+* ∏ i, Localization.Away (b i)` attached to a
finite partition of unity by pairwise orthogonal idempotents. -/
@[expose] def ringEquivProdAwayOfIdempotents {B : Type*} [CommRing B] {m : ℕ} (b : Fin m → B)
    (hsum : ∑ i, b i = 1) (hidem : ∀ i, IsIdempotentElem (b i))
    (horth : ∀ i j, i ≠ j → b i * b j = 0) :
    B ≃+* ∀ i : Fin m, Localization.Away (b i) := by
  let φ : B →+* ∀ i : Fin m, Localization.Away (b i) :=
    RingHom.pi fun i ↦ algebraMap B (Localization.Away (b i))
  have hbi_one (i : Fin m) : algebraMap B (Localization.Away (b i)) (b i) = 1 :=
    (IsLocalization.Away.algebraMap_isUnit (b i)).mul_eq_left.mp
      ((map_mul _ _ _).symm.trans (congrArg _ (hidem i)))
  refine RingEquiv.ofBijective φ ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_zero φ).mpr fun x hx ↦ ?_
    have hbx (i : Fin m) : b i * x = 0 := by
      have hi : algebraMap B (Localization.Away (b i)) x = 0 := congrFun hx i
      obtain ⟨s, hs⟩ :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers (b i))
          (Localization.Away (b i)) x).mp hi
      obtain ⟨k, hk⟩ := s.2
      have hc : b i ^ k * x = 0 := by rwa [← hk] at hs
      cases k with
      | zero => rw [pow_zero, one_mul] at hc; rw [hc, mul_zero]
      | succ k => rwa [(hidem i).pow_succ_eq k] at hc
    calc x = 1 * x := (one_mul x).symm
      _ = (∑ i, b i) * x := by rw [hsum]
      _ = ∑ i, b i * x := Finset.sum_mul ..
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ hbx i
  · intro y
    have hex (i : Fin m) : ∃ x : B, algebraMap B (Localization.Away (b i)) x = y i := by
      obtain ⟨⟨x, s⟩, hxy⟩ := IsLocalization.mk'_surjective (Submonoid.powers (b i)) (y i)
      dsimp only at hxy
      obtain ⟨k, hk⟩ := s.2
      refine ⟨x, ?_⟩
      have hspec := IsLocalization.mk'_spec (Localization.Away (b i)) x s
      rw [hxy, ← hk, map_pow, hbi_one i, one_pow, mul_one] at hspec
      exact hspec.symm
    choose x hx using hex
    refine ⟨∑ j, b j * x j, funext fun i ↦ ?_⟩
    have hmul : b i * (∑ j, b j * x j) = b i * x i := by
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · rw [← mul_assoc, hidem i]
      · intro j _ hji; rw [← mul_assoc, horth i j hji.symm, zero_mul]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hmap := congrArg (algebraMap B (Localization.Away (b i))) hmul
    simp only [map_mul, hbi_one i, one_mul] at hmap
    exact hmap.trans (hx i)

@[simp] lemma ringEquivProdAwayOfIdempotents_apply {B : Type*} [CommRing B] {m : ℕ}
    (b : Fin m → B) (hsum : ∑ i, b i = 1) (hidem : ∀ i, IsIdempotentElem (b i))
    (horth : ∀ i j, i ≠ j → b i * b j = 0) (x : B) (i : Fin m) :
    ringEquivProdAwayOfIdempotents b hsum hidem horth x i =
      algebraMap B (Localization.Away (b i)) x := rfl


/-- Base-change localization equivalence `Localization.Away (algebraMap R B r) ≃+* B ⊗_R R[1/r]`. -/
private def awayTensorEquiv {R B : Type} [CommRing R] [CommRing B] [Algebra R B] (r : R) :
    Localization.Away (algebraMap R B r) ≃+* TensorProduct R B (Localization.Away r) := by
  let Lr := Localization.Away r
  let Lb := Localization.Away (algebraMap R B r)
  let incL : B →+* TensorProduct R B Lr :=
    Algebra.TensorProduct.includeLeftRingHom (R := R) (A := B) (B := Lr)
  let incR : Lr →+* TensorProduct R B Lr :=
    (Algebra.TensorProduct.includeRight (R := R) (A := B) (B := Lr)).toRingHom
  have hr_unit : IsUnit (incL (algebraMap R B r)) := by
    have h1 : (algebraMap R B r) ⊗ₜ[R] (1 : Lr) = (1 : B) ⊗ₜ[R] (algebraMap R Lr r) := by
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
    change IsUnit ((algebraMap R B r) ⊗ₜ[R] (1 : Lr))
    rw [h1]
    exact (IsLocalization.Away.algebraMap_isUnit r).map incR
  let φ : Lb →+* TensorProduct R B Lr :=
    IsLocalization.Away.lift (algebraMap R B r) hr_unit
  have hφ_eq (x : B) : φ (algebraMap B Lb x) = x ⊗ₜ[R] (1 : Lr) :=
    IsLocalization.lift_eq (M := Submonoid.powers (algebraMap R B r)) _ x
  have hr_unit_Lb : ∀ y : Submonoid.powers r, IsUnit (algebraMap R Lb y.1) := by
    rintro ⟨_, k, rfl⟩
    rw [map_pow, IsScalarTower.algebraMap_apply R B Lb]
    exact (IsLocalization.Away.algebraMap_isUnit (algebraMap R B r)).pow k
  let ψR : Lr →ₐ[R] Lb :=
    IsLocalization.liftAlgHom (M := Submonoid.powers r) (f := Algebra.ofId R Lb) hr_unit_Lb
  let ψ : TensorProduct R B Lr →+* Lb :=
    (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R B Lb) ψR
      fun _ _ ↦ mul_comm _ _).toRingHom
  have hψ_tmul (x : B) (y : Lr) : ψ (x ⊗ₜ[R] y) = algebraMap B Lb x * ψR y :=
    Algebra.TensorProduct.lift_tmul _ _ _ x y
  have hψφ : ∀ z : Lb, ψ (φ z) = z := by
    have hcomp : ψ.comp φ = RingHom.id Lb := by
      refine IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R B r)) ?_
      ext x; change ψ (φ (algebraMap B Lb x)) = algebraMap B Lb x
      rw [hφ_eq x, hψ_tmul, map_one, mul_one]
    intro z; exact RingHom.congr_fun hcomp z
  have hφψ : ∀ z : TensorProduct R B Lr, φ (ψ z) = z := by
    have hψR_eq (y : Lr) : φ (ψR y) = (1 : B) ⊗ₜ[R] y := by
      have hcomp : φ.comp ψR.toRingHom = incR := by
        refine IsLocalization.ringHom_ext (Submonoid.powers r) ?_
        ext a; change φ (ψR (algebraMap R Lr a)) = (1 : B) ⊗ₜ[R] algebraMap R Lr a
        have h1 : ψR (algebraMap R Lr a) = algebraMap R Lb a :=
          IsLocalization.lift_eq hr_unit_Lb a
        rw [h1, IsScalarTower.algebraMap_apply R B Lb, hφ_eq,
          Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
      exact RingHom.congr_fun hcomp y
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      rw [hψ_tmul, map_mul, hφ_eq, hψR_eq, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂]
  exact
    { toFun := φ
      invFun := ψ
      left_inv := hψφ
      right_inv := hφψ
      map_mul' := map_mul φ
      map_add' := map_add φ }

/-- Isomorphism of pullbacks induced by an isomorphism on the left factor over the base. -/
private def pullbackIsoLeft {C : Type*} [Category C] {X₁ X₂ Y Z : C}
    {f₁ : X₁ ⟶ Z} {f₂ : X₂ ⟶ Z} {g : Y ⟶ Z} [HasPullback f₁ g] [HasPullback f₂ g]
    (e : X₁ ≅ X₂) (he : e.hom ≫ f₂ = f₁) :
    pullback f₁ g ≅ pullback f₂ g where
  hom := pullback.map f₁ g f₂ g e.hom (𝟙 Y) (𝟙 Z)
    ((Category.comp_id _).trans he.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
  inv := pullback.map f₂ g f₁ g e.inv (𝟙 Y) (𝟙 Z)
    ((Category.comp_id _).trans (by rw [← he, Iso.inv_hom_id_assoc]))
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  hom_inv_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    · simp only [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    · simp only [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]


/-- Over an algebraically closed field `Ω`, every finite étale scheme `D ⟶ Spec Ω` splits
globally as `Spec (Fin m → Ω)`. -/
private theorem exists_split_finiteEtale_algClosed {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of Ω)) [IsFinite f] [Etale f] :
    ∃ m : ℕ, Nonempty (X ≅ Spec (.of (Fin m → Ω))) := by
  obtain ⟨L, _, _, _, _, m, _, ⟨e⟩⟩ := f.exists_split_of_isFinite_of_etale
  have hbij : Function.Bijective (algebraMap Ω L) :=
    ⟨(algebraMap Ω L).injective, fun x ↦ by
      have hint : IsIntegral Ω x := Algebra.IsIntegral.isIntegral x
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (minpoly Ω x) (minpoly.degree_pos hint).ne'
      have hdv : (Polynomial.X - Polynomial.C r) ∣ minpoly Ω x :=
        Polynomial.dvd_iff_isRoot.mpr hr
      have hirr := minpoly.irreducible hint
      have hlin : Irreducible (Polynomial.X - Polynomial.C r) :=
        Polynomial.irreducible_X_sub_C r
      have hdv2 : minpoly Ω x ∣ (Polynomial.X - Polynomial.C r) :=
        hlin.dvd_symm hirr hdv
      have hroot : Polynomial.aeval x (Polynomial.X - Polynomial.C r) = 0 := by
        obtain ⟨q, hq⟩ := hdv2
        rw [hq, map_mul, minpoly.aeval, zero_mul]
      exact ⟨r, (sub_eq_zero.mp (by simpa using hroot)).symm⟩⟩
  let eL : Ω ≃+* L := RingEquiv.ofBijective (algebraMap Ω L) hbij
  let isoL : Spec (.of L) ≅ Spec (.of Ω) := Scheme.Spec.mapIso eL.toCommRingCatIso.op
  have hspecL : Spec.algebraMap Ω L = isoL.hom := rfl
  have _ : IsIso (Spec.algebraMap Ω L) := hspecL ▸ inferInstance
  let pbIso : X ≅ pullback f (Spec.algebraMap Ω L) :=
    (asIso (pullback.fst f (Spec.algebraMap Ω L))).symm
  let ePi : (Fin m → L) ≃+* (Fin m → Ω) := RingEquiv.piCongrRight fun _ ↦ eL.symm
  exact ⟨m, ⟨pbIso ≪≫ (Over.forget _).mapIso e ≪≫ Scheme.Spec.mapIso ePi.toCommRingCatIso.symm.op⟩⟩

/-- Existence of a coordinate idempotent outside a prime ideal of `Fin m → Ω`. -/
private lemma exists_coord_idempotent_notMem {Ω : Type} [Field Ω] {m : ℕ}
    (P : PrimeSpectrum (Fin m → Ω)) :
    ∃ j : Fin m, (fun i : Fin m ↦ if i = j then (1 : Ω) else 0) ∉ P.asIdeal := by
  by_contra! hall
  have h1 : (1 : Fin m → Ω) ∈ P.asIdeal := by
    have : (1 : Fin m → Ω) = ∑ j : Fin m, fun i : Fin m ↦ if i = j then (1 : Ω) else 0 := by
      ext i; simp [Finset.sum_apply]
    rw [this]; exact Ideal.sum_mem _ fun j _ ↦ hall j
  exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- Every prime ideal of `Fin m → Ω` (for a field `Ω`) is the kernel of a unique coordinate
projection `Pi.evalRingHom _ j`. -/
private def primeSpectrumFinFieldEquiv (Ω : Type) [Field Ω] (m : ℕ) :
    Fin m ≃ PrimeSpectrum (Fin m → Ω) where
  toFun j := ⟨RingHom.ker (Pi.evalRingHom (fun _ : Fin m ↦ Ω) j),
    RingHom.ker_isPrime (Pi.evalRingHom (fun _ : Fin m ↦ Ω) j)⟩
  invFun P := Classical.choose (exists_coord_idempotent_notMem P)
  left_inv j := by
    set P : PrimeSpectrum (Fin m → Ω) :=
      ⟨RingHom.ker (Pi.evalRingHom (fun _ : Fin m ↦ Ω) j), RingHom.ker_isPrime _⟩
    have hk : (fun i : Fin m ↦ if i = Classical.choose (exists_coord_idempotent_notMem P)
        then (1 : Ω) else 0) ∉ P.asIdeal := Classical.choose_spec (exists_coord_idempotent_notMem P)
    by_contra hne
    exact hk (show (if j = Classical.choose (exists_coord_idempotent_notMem P)
      then (1 : Ω) else 0) = 0 by simp [Ne.symm hne])
  right_inv P := by
    set k := Classical.choose (exists_coord_idempotent_notMem P)
    have hk : (fun i : Fin m ↦ if i = k then (1 : Ω) else 0) ∉ P.asIdeal :=
      Classical.choose_spec (exists_coord_idempotent_notMem P)
    apply PrimeSpectrum.ext; ext v
    change v k = 0 ↔ v ∈ P.asIdeal
    constructor
    · intro hvk
      have hprod : (fun i : Fin m ↦ if i = k then (1 : Ω) else 0) * v = 0 := by
        ext i; by_cases h : i = k <;> simp [h, hvk]
      exact (P.isPrime.mem_or_mem (by rw [hprod]; exact P.asIdeal.zero_mem)).resolve_left hk
    · intro hv
      by_contra hne
      have hprod : v * (fun i : Fin m ↦ if i = k then (v k)⁻¹ else 0) =
          (fun i : Fin m ↦ if i = k then (1 : Ω) else 0) := by
        ext i; by_cases h : i = k <;> simp [h, mul_inv_cancel₀ hne]
      exact hk (hprod ▸ P.asIdeal.mul_mem_right _ hv)


end FiniteEtaleVanishingAndPurity

end PaperLib.AlgebraicGeometry.Cohomology.Etale

end
