module

public import PaperLib.RingTheory.DedekindDomain.ClassGroup.Picard

import PaperLib.AlgebraicGeometry.AffineSpace.PolynomialPicard.Content
import Mathlib.RingTheory.DedekindDomain.PID
import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed

/-!
# Algebraic `𝔸^I`-Homotopy Invariance of Ideal Class Groups

Using fractional-content Dedekind–Mertens stabilization and Gauss–Prague pairwise coefficient
integrality (`PaperLib.AlgebraicGeometry.AffineSpace.PolynomialPicard.Content`), we prove
algebraic `𝔸^I`-homotopy invariance of `ClassGroup` over any integrally closed integral domain `R`
for both univariate polynomial rings `R[X]` and multivariate polynomial rings `MvPolynomial I R`
with arbitrary (finite or infinite) index type `I`.

## Main declarations

* `ClassGroup.extendedHom_polynomial_injective`, `ClassGroup.extendedHom_polynomial_surjective`,
  `ClassGroup.extendedHom_polynomial_bijective`, `ClassGroup.polynomialMulEquiv`
* `ClassGroup.extendedHom_mvPolynomial_injective`, `ClassGroup.extendedHom_mvPolynomial_surjective`,
  `ClassGroup.extendedHom_mvPolynomial_bijective`, `ClassGroup.mvPolynomialMulEquiv`
-/

public section

open scoped Polynomial nonZeroDivisors

private lemma pic_retract_leftInverse {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (ev : A →+* R) (hev : ev.comp (algebraMap R A) = RingHom.id R) :
    Function.LeftInverse (CommRing.Pic.mapRingHom ev) (CommRing.Pic.mapAlgebra R A) := fun m ↦ by
  rw [← CommRing.Pic.mapRingHom_algebraMap, CommRing.Pic.mapRingHom_mapRingHom, hev,
    CommRing.Pic.mapRingHom_id_apply]

private lemma classGroup_retract_leftInverse {R A : Type*} [CommRing R] [IsDomain R]
    [CommRing A] [IsDomain A] [Algebra R A] [Module.IsTorsionFree R A]
    (ev : A →+* R) (hev : ev.comp (algebraMap R A) = RingHom.id R) :
    Function.LeftInverse
      ((ClassGroup.equivPic R).symm.toMonoidHom.comp
        ((CommRing.Pic.mapRingHom ev).comp (ClassGroup.equivPic A).toMonoidHom))
      (ClassGroup.extendedHom R A) := fun c ↦ by
  dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [← PaperLib.ClassGroup.mapAlgebra_equivPic, pic_retract_leftInverse ev hev,
    MulEquiv.symm_apply_apply]

namespace ClassGroup

private lemma fractionalIdeal_finset_sum_le {R K ι : Type*} [CommRing R] [Field K] [Algebra R K]
    (s : Finset ι) (F : ι → FractionalIdeal R⁰ K) (M : FractionalIdeal R⁰ K)
    (h : ∀ i ∈ s, F i ≤ M) : ∑ i ∈ s, F i ≤ M := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, ← FractionalIdeal.sup_eq_add]
    exact sup_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma fractionalIdeal_le_finset_sum {R K ι : Type*} [CommRing R] [Field K] [Algebra R K]
    {s : Finset ι} {i : ι} (hi : i ∈ s) (F : ι → FractionalIdeal R⁰ K) :
    F i ≤ ∑ j ∈ s, F j := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hi (Finset.notMem_empty i)
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ le_self_add) fun h ↦ (ih h).trans le_add_self

private lemma exists_fin_sum_mul_eq_of_mem_mul {A L : Type*} [CommSemiring A] [CommSemiring L]
    [Algebra A L] {P Q : Submodule A L} {z : L} (hz : z ∈ P * Q) :
    ∃ (n : ℕ) (u v : Fin n → L), (∀ i, u i ∈ P) ∧ (∀ i, v i ∈ Q) ∧ ∑ i, u i * v i = z := by
  refine Submodule.mul_induction_on hz
    (fun p hp q hq ↦ ⟨1, fun _ ↦ p, fun _ ↦ q, fun _ ↦ hp, fun _ ↦ hq, Fin.sum_univ_one _⟩) ?_
  rintro x y ⟨n₁, u₁, v₁, hu₁, hv₁, rfl⟩ ⟨n₂, u₂, v₂, hu₂, hv₂, rfl⟩
  refine ⟨n₁ + n₂, Fin.addCases u₁ u₂, Fin.addCases v₁ v₂,
    fun i ↦ Fin.addCases (motive := fun i ↦ Fin.addCases u₁ u₂ i ∈ P)
      (fun j ↦ by simp [hu₁ j]) (fun j ↦ by simp [hu₂ j]) i,
    fun i ↦ Fin.addCases (motive := fun i ↦ Fin.addCases v₁ v₂ i ∈ Q)
      (fun j ↦ by simp [hv₁ j]) (fun j ↦ by simp [hv₂ j]) i, by rw [Fin.sum_univ_add]; simp⟩

private lemma map_eq_of_ringHom_eq {A B : Type*} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] {f₁ f₂ : A →+* B} (hf : f₁ = f₂) (hf₁ : Function.Injective f₁)
    (hf₂ : Function.Injective f₂) (c : ClassGroup A) :
    ClassGroup.map f₁ hf₁ c = ClassGroup.map f₂ hf₂ c := by subst hf; rfl

private lemma fractionalContent_mul_le_one_of_eq_map (R : Type*) {K : Type*} [CommRing R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] {f g : K[X]} {p : R[X]}
    (hfg : f * g = p.map (algebraMap R K)) :
    f.fractionalContent R * g.fractionalContent R ≤ 1 := by
  have hint_fg : ∀ k : ℕ, IsIntegral R ((f * g).coeff k) := fun k ↦ by
    rw [hfg, Polynomial.coeff_map]; exact isIntegral_algebraMap
  rw [← FractionalIdeal.coeToSubmodule_le_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul,
    FractionalIdeal.coeToSubmodule_one,
    Polynomial.coe_fractionalContent, Polynomial.coe_fractionalContent,
    Polynomial.coeffSubmodule_def, Polynomial.coeffSubmodule_def,
    Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  obtain ⟨ka, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp (Finset.mem_coe.mp ha)
  obtain ⟨kb, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp (Finset.mem_coe.mp hb)
  rw [SetLike.mem_coe, Submodule.mem_one]
  exact IsIntegrallyClosed.isIntegral_iff.mp
    (Polynomial.isIntegral_coeff_mul_of_isIntegral_coeff hint_fg ka kb)

section Univariate

variable (R : Type*) [CommRing R] [IsDomain R]

/-- Over any integral domain `R`, fractional-ideal extension `ClassGroup.extendedHom R R[X]` along
`R ↪ R[X]` is injective. -/
theorem extendedHom_polynomial_injective :
    Function.Injective (ClassGroup.extendedHom R R[X]) :=
  (classGroup_retract_leftInverse (Polynomial.evalRingHom (0 : R)) (by ext r; simp)).injective

section IntegrallyClosed

variable [IsIntegrallyClosed R]

attribute [local instance] Polynomial.algebra in
/-- Over any integrally closed domain `R`, `ClassGroup.extendedHom R R[X]` is surjective. -/
theorem extendedHom_polynomial_surjective :
    Function.Surjective (ClassGroup.extendedHom R R[X]) := by
  intro c; let K := FractionRing R; let L := FractionRing R[X]
  have hloc : IsLocalization (Submonoid.map Polynomial.C R⁰) K[X] := Polynomial.isLocalization R⁰ K
  have hunit : ∀ y : Submonoid.map Polynomial.C R⁰, IsUnit (algebraMap R[X] L y.1) := by
    rintro ⟨_, ⟨r, hr, rfl⟩⟩; exact IsLocalization.map_units L ⟨Polynomial.C r,
      mem_nonZeroDivisors_of_ne_zero
        (Polynomial.C_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hr))⟩
  let φ : K[X] →+* L := IsLocalization.lift hunit
  let _ : Algebra K[X] L := φ.toAlgebra
  have hφ_eq : ∀ p : R[X], φ (algebraMap R[X] K[X] p) = algebraMap R[X] L p :=
    IsLocalization.lift_eq hunit
  have : IsScalarTower R[X] K[X] L := IsScalarTower.of_algebraMap_eq fun p ↦ (hφ_eq p).symm
  have : IsFractionRing K[X] L := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (Submonoid.map Polynomial.C R⁰) K[X] L
  obtain ⟨ℐ₀, rfl⟩ := PaperLib.ClassGroup.mk_surjective L c
  have hsub_RX_KX : R[X]⁰ ≤ K[X]⁰.comap (algebraMap R[X] K[X]) :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (IsFractionRing.injective R K))
  have hmap_RX_KX_id : IsLocalization.map L (algebraMap R[X] K[X]) hsub_RX_KX = RingHom.id L := by
    apply IsLocalization.ringHom_ext R[X]⁰; refine RingHom.ext fun p ↦ ?_
    simp only [RingHom.comp_apply, IsLocalization.map_eq, RingHom.id_apply]; exact hφ_eq p
  let ℐ_K : (FractionalIdeal K[X]⁰ L)ˣ :=
    Units.map (FractionalIdeal.extendedHom L K[X]).toMonoidHom ℐ₀
  have hprin_K : ℐ_K ∈ (ClassGroup.mk (R := K[X]) L).ker :=
    MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
  rw [PaperLib.ClassGroup.ker_mk L] at hprin_K
  obtain ⟨h, hh⟩ := hprin_K
  let ℐ : (FractionalIdeal R[X]⁰ L)ˣ := toPrincipalIdeal R[X] L h⁻¹ * ℐ₀
  have hmk_ℐ : ClassGroup.mk L ℐ = ClassGroup.mk L ℐ₀ := by
    have h1 : ClassGroup.mk (R := R[X]) L (toPrincipalIdeal R[X] L h⁻¹) = 1 :=
      MonoidHom.mem_ker.mp ((PaperLib.ClassGroup.ker_mk (R := R[X]) L).symm ▸ ⟨h⁻¹, rfl⟩)
    rw [map_mul, h1, one_mul]
  have hext_hinv : Units.map (FractionalIdeal.extendedHom L K[X]).toMonoidHom
      (toPrincipalIdeal R[X] L h⁻¹) = toPrincipalIdeal K[X] L h⁻¹ := by
    ext x; simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      coe_toPrincipalIdeal, FractionalIdeal.extendedHom, FractionalIdeal.extendedHom'_apply,
      FractionalIdeal.extended_spanSingleton, hmap_RX_KX_id, RingHom.id_apply]
  have hℐ_ext_unit : Units.map (FractionalIdeal.extendedHom L K[X]).toMonoidHom ℐ = 1 := by
    rw [map_mul, hext_hinv, show Units.map _ ℐ₀ = ℐ_K from rfl, ← hh, ← map_mul,
      inv_mul_cancel, map_one]
  have hle_ext : ∀ M : FractionalIdeal R[X]⁰ L,
      FractionalIdeal.extendedHom L K[X] M = 1 → ∀ x ∈ M, ∃ f : K[X], φ f = x := fun M hM x hx ↦
    (FractionalIdeal.mem_one_iff K[X]⁰).mp (hM ▸ (FractionalIdeal.mem_extended_iff L _ M x).mpr
      (Submodule.subset_span ⟨x, hx, by rw [hmap_RX_KX_id, RingHom.id_apply]⟩))
  have h1_mem : (1 : L) ∈ (ℐ.1 : Submodule R[X] L) * ((ℐ⁻¹).1 : Submodule R[X] L) := by
    rw [← FractionalIdeal.coeToSubmodule_mul, Units.mul_inv, FractionalIdeal.coeToSubmodule_one]
    exact Submodule.one_le.mp le_rfl
  obtain ⟨n, u, v, hu, hv, huv_one⟩ := exists_fin_sum_mul_eq_of_mem_mul h1_mem
  classical
  have hℐinv_ext : FractionalIdeal.extendedHom L K[X] (ℐ⁻¹).1 = 1 :=
    congr_arg Units.val (show Units.map (FractionalIdeal.extendedHom L K[X]).toMonoidHom ℐ⁻¹ = 1 by
      rw [map_inv, hℐ_ext_unit, inv_one])
  choose f hf using fun i : Fin n ↦ hle_ext ℐ.1 (congr_arg Units.val hℐ_ext_unit) (u i) (hu i)
  choose g hg using fun j : Fin n ↦ hle_ext (ℐ⁻¹).1 hℐinv_ext (v j) (hv j)
  let J : FractionalIdeal R⁰ K := ∑ i : Fin n, (f i).fractionalContent R
  let J' : FractionalIdeal R⁰ K := ∑ j : Fin n, (g j).fractionalContent R
  have hJJ'_le_one : J * J' ≤ 1 := by
    dsimp only [J, J']; rw [Finset.sum_mul]
    refine fractionalIdeal_finset_sum_le Finset.univ _ 1 fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine fractionalIdeal_finset_sum_le Finset.univ _ 1 fun j _ ↦ ?_
    have hxy_mem : φ (f i * g j) ∈ (1 : FractionalIdeal R[X]⁰ L) := by
      rw [map_mul, hf i, hg j, ← Units.mul_inv ℐ]
      exact FractionalIdeal.mul_mem_mul (hu i) (hv j)
    obtain ⟨p, hp⟩ := (FractionalIdeal.mem_one_iff R[X]⁰).mp hxy_mem
    exact fractionalContent_mul_le_one_of_eq_map R
      (IsFractionRing.injective K[X] L ((hφ_eq p).trans hp).symm)
  have hsub_R_RX : R⁰ ≤ R[X]⁰.comap (algebraMap R R[X]) :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (FaithfulSMul.algebraMap_injective R R[X])
  have hmap_K_L : ∀ z : K,
      IsLocalization.map L (algebraMap R R[X]) hsub_R_RX z = φ (Polynomial.C z) := by
    have heq : IsLocalization.map L (algebraMap R R[X]) hsub_R_RX = φ.comp Polynomial.C := by
      apply IsLocalization.ringHom_ext R⁰; refine RingHom.ext fun r ↦ ?_
      simp only [RingHom.comp_apply, IsLocalization.map_eq]
      change algebraMap R[X] L (Polynomial.C r) = φ (Polynomial.C (algebraMap R K r))
      rw [← hφ_eq (Polynomial.C r)]; congr 1; ext m; simp
    exact RingHom.congr_fun heq
  have hpoly_mem_ext : ∀ (q : K[X]) (M : FractionalIdeal R⁰ K),
      q.fractionalContent R ≤ M → φ q ∈ FractionalIdeal.extendedHom L R[X] M := fun q M hqM ↦ by
    rw [FractionalIdeal.extendedHom, FractionalIdeal.extendedHom'_apply,
      FractionalIdeal.mem_extended_iff, ← q.sum_monomial_eq, Polynomial.sum_def, map_sum]
    refine sum_mem fun m _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    have hX : φ Polynomial.X = algebraMap R[X] L Polynomial.X := by
      rw [← hφ_eq Polynomial.X]; congr 1; simp
    rw [hX, ← map_pow, mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ (Polynomial.X ^ m)
      (Submodule.subset_span
        ⟨q.coeff m, hqM (q.coeff_mem_fractionalContent m), hmap_K_L (q.coeff m)⟩)
  have hu_mem : ∀ i, u i ∈ FractionalIdeal.extendedHom L R[X] J := fun i ↦ by
    rw [← hf i]; exact hpoly_mem_ext (f i) J
      (fractionalIdeal_le_finset_sum (Finset.mem_univ i) fun k ↦ (f k).fractionalContent R)
  have hv_mem : ∀ j, v j ∈ FractionalIdeal.extendedHom L R[X] J' := fun j ↦ by
    rw [← hg j]; exact hpoly_mem_ext (g j) J'
      (fractionalIdeal_le_finset_sum (Finset.mem_univ j) fun k ↦ (g k).fractionalContent R)
  have hℐ_le_Jext : ℐ.1 ≤ FractionalIdeal.extendedHom L R[X] J := by
    have h1_le : (1 : FractionalIdeal R[X]⁰ L) ≤
        FractionalIdeal.extendedHom L R[X] J * (ℐ⁻¹).1 := by
      rw [← FractionalIdeal.coeToSubmodule_le_coeToSubmodule, FractionalIdeal.coeToSubmodule_one,
        Submodule.one_le, ← huv_one]
      exact sum_mem fun i _ ↦ FractionalIdeal.mul_mem_mul (hu_mem i) (hv i)
    calc ℐ.1 = 1 * ℐ.1 := (one_mul _).symm
      _ ≤ (FractionalIdeal.extendedHom L R[X] J * (ℐ⁻¹).1) * ℐ.1 := mul_le_mul_left h1_le _
      _ = FractionalIdeal.extendedHom L R[X] J := by rw [mul_assoc, Units.inv_mul, mul_one]
  have hℐinv_le_J'ext : (ℐ⁻¹).1 ≤ FractionalIdeal.extendedHom L R[X] J' := by
    have h1_le : (1 : FractionalIdeal R[X]⁰ L) ≤
        ℐ.1 * FractionalIdeal.extendedHom L R[X] J' := by
      rw [← FractionalIdeal.coeToSubmodule_le_coeToSubmodule, FractionalIdeal.coeToSubmodule_one,
        Submodule.one_le, ← huv_one]
      exact sum_mem fun i _ ↦ FractionalIdeal.mul_mem_mul (hu i) (hv_mem i)
    calc (ℐ⁻¹).1 = (ℐ⁻¹).1 * 1 := (mul_one _).symm
      _ ≤ (ℐ⁻¹).1 * (ℐ.1 * FractionalIdeal.extendedHom L R[X] J') := mul_le_mul_right h1_le _
      _ = FractionalIdeal.extendedHom L R[X] J' := by rw [← mul_assoc, Units.inv_mul, one_mul]
  have hJJ'_ext_eq_one : FractionalIdeal.extendedHom L R[X] (J * J') = 1 :=
    le_antisymm (FractionalIdeal.extended_le_one_of_le_one L _ (J * J') hJJ'_le_one) <| by
      rw [map_mul, ← Units.mul_inv ℐ]
      exact mul_le_mul hℐ_le_Jext hℐinv_le_J'ext zero_le zero_le
  have hJJ'_eq_one : J * J' = 1 := by
    obtain ⟨I₀, hI₀⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hJJ'_le_one
    rw [← hI₀] at hJJ'_ext_eq_one ⊢
    rw [FractionalIdeal.extendedHom_coeIdeal_eq_map, FractionalIdeal.coeIdeal_eq_one,
      Ideal.one_eq_top, Ideal.eq_top_iff_one] at hJJ'_ext_eq_one
    have heval : (1 : R) ∈ (I₀.map (algebraMap R R[X])).map (Polynomial.evalRingHom 0) := by
      rw [← RingHom.map_one (Polynomial.evalRingHom (0 : R))]
      exact Ideal.mem_map_of_mem _ hJJ'_ext_eq_one
    have hid : (Polynomial.evalRingHom (0 : R)).comp (algebraMap R R[X]) = RingHom.id R := by
      ext r; simp
    rw [Ideal.map_map, hid, Ideal.map_id] at heval
    rwa [FractionalIdeal.coeIdeal_eq_one, Ideal.one_eq_top, Ideal.eq_top_iff_one]
  let J_unit : (FractionalIdeal R⁰ K)ˣ := Units.mkOfMulEqOne J J' hJJ'_eq_one
  have hJext_eq_ℐ : Units.map (FractionalIdeal.extendedHom L R[X]).toMonoidHom J_unit = ℐ := by
    apply Units.ext; change FractionalIdeal.extendedHom L R[X] J = ℐ.1
    refine le_antisymm ?_ hℐ_le_Jext
    calc FractionalIdeal.extendedHom L R[X] J
        = FractionalIdeal.extendedHom L R[X] J * (ℐ.1 * (ℐ⁻¹).1) := by rw [Units.mul_inv, mul_one]
      _ ≤ FractionalIdeal.extendedHom L R[X] J *
            (ℐ.1 * FractionalIdeal.extendedHom L R[X] J') :=
          mul_le_mul_right (mul_le_mul_right hℐinv_le_J'ext _) _
      _ = ℐ.1 * FractionalIdeal.extendedHom L R[X] (J * J') := by
          rw [map_mul, ← mul_assoc, mul_comm _ ℐ.1, mul_assoc]
      _ = ℐ.1 := by rw [hJJ'_eq_one, map_one, mul_one]
  exact ⟨ClassGroup.mk K J_unit, by rw [ClassGroup.extendedHom_mk, hJext_eq_ℐ, hmk_ℐ]⟩

/-- Over any integrally closed domain `R`, fractional-ideal extension along `R ↪ R[X]` is
bijective on ideal class groups. -/
theorem extendedHom_polynomial_bijective :
    Function.Bijective (ClassGroup.extendedHom R R[X]) :=
  ⟨extendedHom_polynomial_injective R, extendedHom_polynomial_surjective R⟩

/-- Canonical multiplicative group isomorphism `ClassGroup R ≃* ClassGroup R[X]` over an integrally
closed integral domain `R`. -/
noncomputable def polynomialMulEquiv : ClassGroup R ≃* ClassGroup R[X] where
  toFun := ClassGroup.extendedHom R R[X]
  invFun := (ClassGroup.equivPic R).symm.toMonoidHom.comp
    ((CommRing.Pic.mapRingHom (Polynomial.evalRingHom (0 : R))).comp
      (ClassGroup.equivPic R[X]).toMonoidHom)
  left_inv := classGroup_retract_leftInverse (Polynomial.evalRingHom (0 : R)) (by ext r; simp)
  right_inv := (classGroup_retract_leftInverse (Polynomial.evalRingHom (0 : R))
    (by ext r; simp)).rightInverse_of_surjective (extendedHom_polynomial_surjective R)
  map_mul' := map_mul (ClassGroup.extendedHom R R[X])

theorem polynomialMulEquiv_def :
    (polynomialMulEquiv R).toMonoidHom = ClassGroup.extendedHom R R[X] := by rfl

@[simp, grind =] theorem polynomialMulEquiv_apply (c : ClassGroup R) :
    polynomialMulEquiv R c = ClassGroup.extendedHom R R[X] c := by rfl

/-- Explicit evaluation formula for `(ClassGroup.polynomialMulEquiv R).symm`. -/
theorem polynomialMulEquiv_symm_apply (c : ClassGroup R[X]) :
    (polynomialMulEquiv R).symm c =
      (ClassGroup.equivPic R).symm
        (CommRing.Pic.mapRingHom (Polynomial.evalRingHom (0 : R))
          (ClassGroup.equivPic R[X] c)) := by rfl

@[simp] theorem polynomialMulEquiv_symm_extendedHom (c : ClassGroup R) :
    (polynomialMulEquiv R).symm (ClassGroup.extendedHom R R[X] c) = c :=
  (polynomialMulEquiv R).symm_apply_apply c

end IntegrallyClosed

end Univariate

section Multivariate

private lemma extendedHom_mvPolynomial_bijective_of_finite (I R : Type*) [Finite I]
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] :
    Function.Bijective (ClassGroup.extendedHom R (MvPolynomial I R)) := by
  induction I using Finite.induction_empty_option with
  | @of_equiv α β e ih =>
    let g := (MvPolynomial.renameEquiv R e).toRingEquiv
    have hfg : (g : MvPolynomial α R →+* MvPolynomial β R).comp
        (algebraMap R (MvPolynomial α R)) = algebraMap R (MvPolynomial β R) :=
      RingHom.ext fun r ↦ MvPolynomial.rename_C e r
    have hcomp : (ClassGroup.extendedHom R (MvPolynomial β R) : ClassGroup R → _) =
        ClassGroup.mulEquiv g ∘ ClassGroup.extendedHom R (MvPolynomial α R) := funext fun c ↦ by
      rw [Function.comp_apply, ClassGroup.mulEquiv_apply, PaperLib.ClassGroup.extendedHom_eq_map,
        PaperLib.ClassGroup.extendedHom_eq_map, ClassGroup.map_map]
      exact map_eq_of_ringHom_eq hfg.symm _ _ c
    exact hcomp ▸ (ClassGroup.mulEquiv g).bijective.comp ih
  | h_empty =>
    let g := (MvPolynomial.isEmptyRingEquiv R PEmpty).symm
    have hfg : (g : R →+* MvPolynomial PEmpty R) = algebraMap R (MvPolynomial PEmpty R) :=
      RingHom.ext fun r ↦ MvPolynomial.isEmptyRingEquiv_symm_apply (R := R) PEmpty r
    have hcomp : (ClassGroup.extendedHom R (MvPolynomial PEmpty R) : ClassGroup R → _) =
        ClassGroup.mulEquiv g := funext fun c ↦ by
      rw [ClassGroup.mulEquiv_apply, PaperLib.ClassGroup.extendedHom_eq_map]
      exact map_eq_of_ringHom_eq hfg.symm _ _ c
    exact hcomp ▸ (ClassGroup.mulEquiv g).bijective
  | @h_option α _ ih =>
    let g := (MvPolynomial.optionEquivLeft R α).symm.toRingEquiv
    have hfg : ((g : (MvPolynomial α R)[X] →+* MvPolynomial (Option α) R).comp
        (algebraMap (MvPolynomial α R) (MvPolynomial α R)[X])).comp
        (algebraMap R (MvPolynomial α R)) = algebraMap R (MvPolynomial (Option α) R) :=
      RingHom.ext fun r ↦ MvPolynomial.optionEquivLeft_symm_C_C (R := R) (S₁ := α) r
    have hcomp : (ClassGroup.extendedHom R (MvPolynomial (Option α) R) : ClassGroup R → _) =
        ClassGroup.mulEquiv g ∘
          ClassGroup.extendedHom (MvPolynomial α R) (MvPolynomial α R)[X] ∘
            ClassGroup.extendedHom R (MvPolynomial α R) := funext fun c ↦ by
      rw [Function.comp_apply, Function.comp_apply, ClassGroup.mulEquiv_apply,
        PaperLib.ClassGroup.extendedHom_eq_map, PaperLib.ClassGroup.extendedHom_eq_map,
        PaperLib.ClassGroup.extendedHom_eq_map, ClassGroup.map_map, ClassGroup.map_map]
      exact map_eq_of_ringHom_eq hfg.symm _ _ c
    exact hcomp ▸ (ClassGroup.mulEquiv g).bijective.comp
      ((extendedHom_polynomial_bijective (MvPolynomial α R)).comp ih)

variable (I R : Type*) [CommRing R] [IsDomain R]

/-- Over any integral domain `R` and arbitrary index type `I`,
`ClassGroup.extendedHom R (MvPolynomial I R)` is injective. -/
theorem extendedHom_mvPolynomial_injective :
    Function.Injective (ClassGroup.extendedHom R (MvPolynomial I R)) :=
  (classGroup_retract_leftInverse
    (MvPolynomial.constantCoeff : MvPolynomial I R →+* R) (by ext r; simp)).injective

section IntegrallyClosed

variable [IsIntegrallyClosed R]

/-- Over any integrally closed domain `R` and arbitrary (not necessarily finite) index type `I`,
`ClassGroup.extendedHom R (MvPolynomial I R)` is surjective. -/
theorem extendedHom_mvPolynomial_surjective :
    Function.Surjective (ClassGroup.extendedHom R (MvPolynomial I R)) := by
  intro c; classical
  let A := MvPolynomial I R; let L := FractionRing A
  obtain ⟨ℐ, rfl⟩ := PaperLib.ClassGroup.mk_surjective L c
  have h1_mem : (1 : L) ∈ (ℐ.1 : Submodule A L) * ((ℐ⁻¹).1 : Submodule A L) := by
    rw [← FractionalIdeal.coeToSubmodule_mul, Units.mul_inv, FractionalIdeal.coeToSubmodule_one]
    exact Submodule.one_le.mp le_rfl
  obtain ⟨n, u, v, hu, hv, huv_one⟩ := exists_fin_sum_mul_eq_of_mem_mul h1_mem
  have hex_u : ∀ i : Fin n, ∃ (p : A) (q : A⁰), IsLocalization.mk' L p q = u i := fun i ↦ by
    obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.mk'_surjective A⁰ (u i); exact ⟨p, q, hpq⟩
  have hex_v : ∀ j : Fin n, ∃ (p : A) (q : A⁰), IsLocalization.mk' L p q = v j := fun j ↦ by
    obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.mk'_surjective A⁰ (v j); exact ⟨p, q, hpq⟩
  choose pu qu hpu using hex_u; choose pv qv hpv using hex_v
  choose w hw using fun i j : Fin n ↦ (FractionalIdeal.mem_one_iff A⁰).mp
    (Units.mul_inv ℐ ▸ FractionalIdeal.mul_mem_mul (hu i) (hv j))
  let I₀ : Finset I :=
    (Finset.univ.biUnion fun i ↦ (pu i).vars ∪ (qu i).1.vars) ∪
    (Finset.univ.biUnion fun j ↦ (pv j).vars ∪ (qv j).1.vars) ∪
    (Finset.univ.biUnion fun ij : Fin n × Fin n ↦ (w ij.1 ij.2).vars)
  let A₀ := MvPolynomial I₀ R; let L₀ := FractionRing A₀
  let ι : A₀ →+* A := (MvPolynomial.rename (Subtype.val : I₀ → I)).toRingHom
  have hι_inj : Function.Injective ι := MvPolynomial.rename_injective _ Subtype.val_injective
  have hlift : ∀ p : A, p.vars ⊆ I₀ → ∃ p₀ : A₀, ι p₀ = p := fun p hp ↦
    MvPolynomial.exists_rename_eq_of_vars_subset_range p (Subtype.val : I₀ → I)
      Subtype.val_injective (by simpa [Subtype.range_coe] using Finset.coe_subset.mpr hp)
  choose pu₀ hpu₀ using fun i ↦ hlift (pu i) fun x hx ↦ Finset.mem_union_left _
    (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_left _ hx⟩))
  choose qu₀ hqu₀ using fun i ↦ hlift (qu i).1 fun x hx ↦ Finset.mem_union_left _
    (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_right _ hx⟩))
  choose pv₀ hpv₀ using fun j ↦ hlift (pv j) fun x hx ↦ Finset.mem_union_left _
    (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_left _ hx⟩))
  choose qv₀ hqv₀ using fun j ↦ hlift (qv j).1 fun x hx ↦ Finset.mem_union_left _
    (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_right _ hx⟩))
  choose w₀ hw₀ using fun i j ↦ hlift (w i j) fun x hx ↦ Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ (i, j), hx⟩)
  have hqu₀_mem : ∀ i, qu₀ i ∈ A₀⁰ := fun i ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦
    (mem_nonZeroDivisors_iff_ne_zero.mp (qu i).2) (by rw [← hqu₀ i, h0, map_zero])
  have hqv₀_mem : ∀ j, qv₀ j ∈ A₀⁰ := fun j ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦
    (mem_nonZeroDivisors_iff_ne_zero.mp (qv j).2) (by rw [← hqv₀ j, h0, map_zero])
  let u₀ : Fin n → L₀ := fun i ↦ IsLocalization.mk' L₀ (pu₀ i) ⟨qu₀ i, hqu₀_mem i⟩
  let v₀ : Fin n → L₀ := fun j ↦ IsLocalization.mk' L₀ (pv₀ j) ⟨qv₀ j, hqv₀_mem j⟩
  have hsub₀ : A₀⁰ ≤ A⁰.comap ι :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective ι hι_inj
  let ψ : L₀ →+* L := IsLocalization.map L ι hsub₀
  have hψ_u : ∀ i, ψ (u₀ i) = u i := fun i ↦ by
    simp only [ψ, u₀, IsLocalization.map_mk', hpu₀ i]
    rw [show (⟨ι (qu₀ i), hsub₀ (hqu₀_mem i)⟩ : A⁰) = qu i from Subtype.ext (hqu₀ i), hpu i]
  have hψ_v : ∀ j, ψ (v₀ j) = v j := fun j ↦ by
    simp only [ψ, v₀, IsLocalization.map_mk', hpv₀ j]
    rw [show (⟨ι (qv₀ j), hsub₀ (hqv₀_mem j)⟩ : A⁰) = qv j from Subtype.ext (hqv₀ j), hpv j]
  have hu₀v₀_sum : ∑ i, u₀ i * v₀ i = 1 :=
    ψ.injective (by simp [map_sum, map_mul, hψ_u, hψ_v, huv_one])
  have hu₀v₀_mem : ∀ i j, u₀ i * v₀ j = algebraMap A₀ L₀ (w₀ i j) := fun i j ↦
    ψ.injective (by rw [map_mul, hψ_u, hψ_v, ← hw i j, ← hw₀ i j, IsLocalization.map_eq])
  let I_fin : FractionalIdeal A₀⁰ L₀ := FractionalIdeal.spanFinset A₀ Finset.univ u₀
  let J_fin : FractionalIdeal A₀⁰ L₀ := FractionalIdeal.spanFinset A₀ Finset.univ v₀
  have hIJ_fin : I_fin * J_fin = 1 := by
    refine le_antisymm ?_ ?_
    · rw [← FractionalIdeal.coeToSubmodule_le_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul,
      FractionalIdeal.coeToSubmodule_one,
        FractionalIdeal.coeToSubmodule_spanFinset, FractionalIdeal.coeToSubmodule_spanFinset,
        Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, -, rfl⟩, _, ⟨j, -, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_one]; exact ⟨w₀ i j, (hu₀v₀_mem i j).symm⟩
    · rw [← FractionalIdeal.coeToSubmodule_le_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul,
      FractionalIdeal.coeToSubmodule_one,
        Submodule.one_le, ← hu₀v₀_sum]
      refine sum_mem fun i _ ↦ Submodule.mul_mem_mul ?_ ?_
      · rw [FractionalIdeal.coeToSubmodule_spanFinset]
        exact Submodule.subset_span ⟨i, Finset.mem_coe.mpr (Finset.mem_univ i), rfl⟩
      · rw [FractionalIdeal.coeToSubmodule_spanFinset]
        exact Submodule.subset_span ⟨i, Finset.mem_coe.mpr (Finset.mem_univ i), rfl⟩
  let U₀ : (FractionalIdeal A₀⁰ L₀)ˣ := Units.mkOfMulEqOne I_fin J_fin hIJ_fin
  have hext_span_le : ∀ (g₀ : Fin n → L₀) (M : FractionalIdeal A⁰ L),
      (∀ i, ψ (g₀ i) ∈ M) →
      FractionalIdeal.extended L hsub₀ (FractionalIdeal.spanFinset A₀ Finset.univ g₀) ≤ M := by
    intro g₀ M hg₀
    rw [← FractionalIdeal.coeToSubmodule_le_coeToSubmodule,
      FractionalIdeal.coeToSubmodule_extended_eq_span,
      Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ Submodule.span A₀ (g₀ '' (Finset.univ : Finset (Fin n))) := hx
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact (M : Submodule A L).zero_mem)
      (fun y z _ _ hy hz ↦ by rw [map_add]; exact add_mem hy hz)
      (fun a₀ y _ hy ↦ by
        rw [Algebra.smul_def, map_mul, IsLocalization.map_eq, ← Algebra.smul_def]
        exact Submodule.smul_mem _ (ι a₀) hy) hx'
    rintro _ ⟨i, -, rfl⟩; exact hg₀ i
  have hext_U₀ : Units.map (FractionalIdeal.extendedHom' L hsub₀).toMonoidHom U₀ = ℐ := by
    apply Units.ext; change FractionalIdeal.extended L hsub₀ I_fin = ℐ.1
    have hle := hext_span_le u₀ ℐ.1 fun i ↦ by rw [hψ_u i]; exact hu i
    have hle_inv := hext_span_le v₀ (ℐ⁻¹).1 fun j ↦ by rw [hψ_v j]; exact hv j
    refine le_antisymm hle ?_
    calc ℐ.1
        = ℐ.1 * FractionalIdeal.extended L hsub₀ (I_fin * J_fin) := by
          rw [hIJ_fin, FractionalIdeal.extended_one, mul_one]
      _ = FractionalIdeal.extended L hsub₀ I_fin *
            (ℐ.1 * FractionalIdeal.extended L hsub₀ J_fin) := by
          rw [FractionalIdeal.extended_mul, ← mul_assoc, mul_comm ℐ.1, mul_assoc]
      _ ≤ FractionalIdeal.extended L hsub₀ I_fin * (ℐ.1 * (ℐ⁻¹).1) :=
          mul_le_mul_right (mul_le_mul_right hle_inv _) _
      _ = FractionalIdeal.extended L hsub₀ I_fin := by rw [Units.mul_inv, mul_one]
  obtain ⟨c₀, hc₀⟩ :=
    (extendedHom_mvPolynomial_bijective_of_finite I₀ R).2 (ClassGroup.mk L₀ U₀)
  refine ⟨c₀, ?_⟩
  have hfg : ι.comp (algebraMap R A₀) = algebraMap R A :=
    RingHom.ext fun r ↦ MvPolynomial.rename_C Subtype.val r
  have hmap_comp : ClassGroup.extendedHom R A c₀ =
      ClassGroup.map ι hι_inj (ClassGroup.extendedHom R A₀ c₀) := by
    rw [PaperLib.ClassGroup.extendedHom_eq_map, PaperLib.ClassGroup.extendedHom_eq_map,
      ClassGroup.map_map]
    exact map_eq_of_ringHom_eq hfg.symm _ _ c₀
  have hmap_U₀ : ClassGroup.map ι hι_inj (ClassGroup.mk L₀ U₀) = ClassGroup.mk L ℐ := by
    let _ : Algebra A₀ A := ι.toAlgebra
    have : FaithfulSMul A₀ A :=
      (faithfulSMul_iff_algebraMap_injective A₀ A).mpr (by rwa [RingHom.algebraMap_toAlgebra])
    have heq : ClassGroup.map ι hι_inj (ClassGroup.mk L₀ U₀) =
        ClassGroup.extendedHom A₀ A (ClassGroup.mk L₀ U₀) := by
      rw [PaperLib.ClassGroup.extendedHom_eq_map]; exact map_eq_of_ringHom_eq rfl _ _ _
    rw [heq, ClassGroup.extendedHom_mk, show FractionalIdeal.extendedHom L A =
      FractionalIdeal.extendedHom' L hsub₀ from rfl, hext_U₀]
  rw [hmap_comp, hc₀, hmap_U₀]

/-- Over any integrally closed domain `R` and arbitrary (finite or infinite) index type `I`,
`ClassGroup.extendedHom R (MvPolynomial I R)` is bijective. -/
theorem extendedHom_mvPolynomial_bijective :
    Function.Bijective (ClassGroup.extendedHom R (MvPolynomial I R)) :=
  ⟨extendedHom_mvPolynomial_injective I R, extendedHom_mvPolynomial_surjective I R⟩

/-- Canonical multiplicative group isomorphism
`ClassGroup R ≃* ClassGroup (MvPolynomial I R)` over an integrally closed domain `R` for any index
type `I`. -/
noncomputable def mvPolynomialMulEquiv : ClassGroup R ≃* ClassGroup (MvPolynomial I R) where
  toFun := ClassGroup.extendedHom R (MvPolynomial I R)
  invFun := (ClassGroup.equivPic R).symm.toMonoidHom.comp
    ((CommRing.Pic.mapRingHom (MvPolynomial.constantCoeff : MvPolynomial I R →+* R)).comp
      (ClassGroup.equivPic (MvPolynomial I R)).toMonoidHom)
  left_inv := classGroup_retract_leftInverse
    (MvPolynomial.constantCoeff : MvPolynomial I R →+* R) (by ext r; simp)
  right_inv := (classGroup_retract_leftInverse
    (MvPolynomial.constantCoeff : MvPolynomial I R →+* R) (by ext r; simp))
      |>.rightInverse_of_surjective (extendedHom_mvPolynomial_surjective I R)
  map_mul' := map_mul (ClassGroup.extendedHom R (MvPolynomial I R))

theorem mvPolynomialMulEquiv_def :
    (mvPolynomialMulEquiv I R).toMonoidHom = ClassGroup.extendedHom R (MvPolynomial I R) := by rfl

@[simp, grind =] theorem mvPolynomialMulEquiv_apply (c : ClassGroup R) :
    mvPolynomialMulEquiv I R c = ClassGroup.extendedHom R (MvPolynomial I R) c := by rfl

/-- Explicit evaluation formula for `(ClassGroup.mvPolynomialMulEquiv I R).symm`. -/
theorem mvPolynomialMulEquiv_symm_apply (c : ClassGroup (MvPolynomial I R)) :
    (mvPolynomialMulEquiv I R).symm c =
      (ClassGroup.equivPic R).symm
        (CommRing.Pic.mapRingHom (MvPolynomial.constantCoeff : MvPolynomial I R →+* R)
          (ClassGroup.equivPic (MvPolynomial I R) c)) := by rfl

@[simp] theorem mvPolynomialMulEquiv_symm_extendedHom (c : ClassGroup R) :
    (mvPolynomialMulEquiv I R).symm (ClassGroup.extendedHom R (MvPolynomial I R) c) = c :=
  (mvPolynomialMulEquiv I R).symm_apply_apply c

end IntegrallyClosed

end Multivariate

end ClassGroup

end
