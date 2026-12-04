module

public import Mathlib.FieldTheory.Galois.Basic
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.SimCurveBase

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.HeckeCorrRepresentation
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.SimCurveBase
import Mathlib.FieldTheory.Fixed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Submodule

/-!
# Algebraic Hecke Function Field `E = K(Y₁(M; q))^{(ZMod q)ˣ}` and First Degeneracy Map

This module constructs the algebraic Hecke correspondence function field
`yOneHeckeField k M q := K(Y₁(M; q))^{(ZMod q)ˣ}` over any field `k` in which `M` and `q` are
invertible (assuming `Y1Ring k M` and `yOneSimCoordRing k M q` are integral domains), together with
the first degeneracy map `heckeFirstMap` and the descended `(ZMod M)ˣ`-diamond automorphism
`yOneHeckeDiamondAut`, under standard Lean axioms:

1. **Forgetful field embedding**: proves injectivity of `yOneSimForgetCoordHom`, lifts it to
   `yOneSimForgetFieldHom : Y1Field k M →ₐ[k] yOneSimFuncField k M q`, and proves
   `finiteDimensional_yOneSimFuncField`.
2. **Galois fixed field `yOneHeckeField`**: lifts the `(ZMod q)ˣ`-deck action to
   `yOneSimFuncField k M q`, forms the fixed field `yOneHeckeField k M q`, proves
   `isGalois_yOneHeckeField`, and characterizes `Gal(K(Y₁(M; q)) / E)` via
   `exists_yOneSimDeckFuncAut_eq_of_gal`.
3. **First degeneracy map and diamond action**: constructs
   `heckeFirstMap : Y1Field k M →ₐ[k] yOneHeckeField k M q`, proves
   `finiteDimensional_heckeFirstMap`, `isFunctionField_yOneHeckeField`,
   `isIntegrallyClosedIn_yOneHeckeField`, and descends the `(ZMod M)ˣ`-diamond automorphism to
   `yOneHeckeDiamondAut` intertwining `heckeFirstMap` with `yOneDiamondAlgAut`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  **108**, Princeton University Press (1985), Ch. 2–4.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics
  **228**, Springer (2005), Ch. 5–7.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonObj MonoidalCategory Opposite
open PaperLib.GaloisRepresentation.ModularNewform.HeckeCorrRepresentation
open PaperLib.GaloisRepresentation.ModularNewform.SimCurveBase
open TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

namespace PaperLib.GaloisRepresentation.ModularNewform.SimCurveField

/-! ### 1. Function Fields, `(ZMod q)ˣ`-Fixed Field, and First Degeneracy Map -/

/-- Lift of a `k`-algebra automorphism of a domain to its fraction field. -/
noncomputable def fractionRingAlgEquiv {k A : Type*} [CommRing k] [CommRing A] [IsDomain A]
    [Algebra k A] (e : A ≃ₐ[k] A) : FractionRing A ≃ₐ[k] FractionRing A :=
  AlgEquiv.ofRingEquiv (f := fractionRingRingEquiv e.toRingEquiv) fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k A (FractionRing A), fractionRingRingEquiv_algebraMap]
    exact congrArg (algebraMap A (FractionRing A)) (e.commutes c)

@[simp]
theorem fractionRingAlgEquiv_algebraMap {k A : Type*} [CommRing k] [CommRing A] [IsDomain A]
    [Algebra k A] (e : A ≃ₐ[k] A) (a : A) :
    fractionRingAlgEquiv e (algebraMap A (FractionRing A) a) =
      algebraMap A (FractionRing A) (e a) :=
  fractionRingRingEquiv_algebraMap e.toRingEquiv a

/-- Function field `FractionRing (yOneSimCoordRing k M q)` of `Y₁(M; q)_k`. -/
noncomputable abbrev yOneSimFuncField (k : Type) [CommRing k] (M q : ℕ) [NeZero M] : Type _ :=
  FractionRing (yOneSimCoordRing k M q)

/-- Over a field `k` with `IsUnit (M : k)` and `IsUnit (q : k)`, if `Y1Ring k M` is a domain then
the forgetful homomorphism `yOneSimForgetCoordHom k M q` is injective. -/
theorem yOneSimForgetCoordHom_injective (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k)) [IsDomain (Y1Ring k M)] :
    Function.Injective (yOneSimForgetCoordHom k M q) := by
  have hM' := natCast_residueField_ne_zero_of_isUnit hMk
  have hq' := natCast_residueField_ne_zero_of_isUnit hqk
  have : IsAffine (EllObj.yOne (Spec (.of k)) M).base := EllObj.isAffine_yOne_base _ M hM'
  have : IsAffine (yOneSimObj (Spec (.of k)) M q).base := isAffine_yOneSim_base _ M q hM'
  have : Surjective (yOneSimForget (Spec (.of k)) M q).base :=
    surjective_yOneSimForget_base _ M q hq'
  let f : Y1Ring k M →+* yOneSimCoordRing k M q := (yOneSimForgetCoordHom k M q).toRingHom
  have heq : (yOneSimObj (Spec (.of k)) M q).base.isoSpec.inv ≫
      (yOneSimForget (Spec (.of k)) M q).base ≫
        (EllObj.yOne (Spec (.of k)) M).base.isoSpec.hom =
      Spec.map (CommRingCat.ofHom f) := by
    rw [Iso.inv_comp_eq]
    exact Scheme.toSpecΓ_naturality (yOneSimForget (Spec (.of k)) M q).base
  have hsurj_comp : Surjective (Spec.map (CommRingCat.ofHom f)) := by
    rw [← heq]; infer_instance
  rw [injective_iff_map_eq_zero]
  intro a ha
  let botPt : PrimeSpectrum (Y1Ring k M) := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨P, hP⟩ := hsurj_comp.surj botPt
  have hcomap : Ideal.comap f P.asIdeal = ⊥ := congrArg PrimeSpectrum.asIdeal hP
  have hmem : a ∈ (⊥ : Ideal (Y1Ring k M)) := by
    rw [← hcomap, Ideal.mem_comap]
    change (yOneSimForgetCoordHom k M q) a ∈ P.asIdeal
    rw [ha]
    exact P.asIdeal.zero_mem
  exact hmem

/-- The forgetful field embedding `Y1Field k M →ₐ[k] yOneSimFuncField k M q`. -/
noncomputable def yOneSimForgetFieldHom (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)] :
    Y1Field k M →ₐ[k] yOneSimFuncField k M q :=
  IsFractionRing.liftAlgHom
    (g := (IsScalarTower.toAlgHom k (yOneSimCoordRing k M q) (yOneSimFuncField k M q)).comp
      (yOneSimForgetCoordHom k M q))
    ((IsFractionRing.injective (yOneSimCoordRing k M q) (yOneSimFuncField k M q)).comp
      (yOneSimForgetCoordHom_injective k M q hMk hqk))

@[simp]
theorem yOneSimForgetFieldHom_algebraMap (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)] (a : Y1Ring k M) :
    yOneSimForgetFieldHom k M q hMk hqk (algebraMap (Y1Ring k M) (Y1Field k M) a) =
      algebraMap (yOneSimCoordRing k M q) (yOneSimFuncField k M q)
        (yOneSimForgetCoordHom k M q a) := by
  dsimp only [yOneSimForgetFieldHom, IsFractionRing.liftAlgHom]
  exact IsFractionRing.lift_algebraMap
    (g := ((IsScalarTower.toAlgHom k (yOneSimCoordRing k M q) (yOneSimFuncField k M q)).comp
      (yOneSimForgetCoordHom k M q)).toRingHom)
    ((IsFractionRing.injective (yOneSimCoordRing k M q) (yOneSimFuncField k M q)).comp
      (yOneSimForgetCoordHom_injective k M q hMk hqk)) a

/-- Generic helper: if `f : A →+* B` is an injective finite ring homomorphism between integral
domains, then `FractionRing B` is finite-dimensional over the image of `FractionRing A`. -/
private theorem finiteDimensional_fractionRing_of_finite {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] (f : A →+* B) (hf_inj : Function.Injective f) (hf_fin : f.Finite) :
    let φ : FractionRing A →+* FractionRing B :=
      IsFractionRing.lift (g := (algebraMap B (FractionRing B)).comp f)
        ((IsFractionRing.injective B (FractionRing B)).comp hf_inj)
    FiniteDimensional φ.fieldRange (FractionRing B) := by
  classical
  intro φ
  let : Algebra A B := f.toAlgebra
  have : Module.Finite A B := hf_fin
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := B)
  let M₀ : Submodule φ.fieldRange (FractionRing B) :=
    Submodule.span φ.fieldRange (algebraMap B (FractionRing B) '' (s : Set B))
  have hspan_B : ∀ b : B, algebraMap B (FractionRing B) b ∈ M₀ := by
    intro b
    have hb : b ∈ Submodule.span A (s : Set B) := hs.symm ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
      rw [map_add]; exact Submodule.add_mem _ hx hy) (fun a x _ hx ↦ ?_) hb
    · intro x hx
      exact Submodule.subset_span ⟨x, hx, rfl⟩
    · have hsmul : algebraMap B (FractionRing B) (a • x) =
          (⟨φ (algebraMap A (FractionRing A) a), ⟨algebraMap A (FractionRing A) a, rfl⟩⟩ :
            φ.fieldRange) • algebraMap B (FractionRing B) x := by
        change algebraMap B (FractionRing B) (f a * x) =
          φ (algebraMap A (FractionRing A) a) * algebraMap B (FractionRing B) x
        rw [map_mul]
        congr 1
        exact (IsFractionRing.lift_algebraMap
          (g := (algebraMap B (FractionRing B)).comp f)
          ((IsFractionRing.injective B (FractionRing B)).comp hf_inj) a).symm
      rw [hsmul]
      exact Submodule.smul_mem _ _ hx
  have hM₀_fg : M₀.FG := ⟨s.image (algebraMap B (FractionRing B)), by simp [M₀]⟩
  have hM₀_mul : ∀ x ∈ M₀, ∀ y ∈ M₀, x * y ∈ M₀ := by
    intro x hx y hy
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [add_mul]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu) hx
    rintro _ ⟨b₁, -, rfl⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [mul_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu) hy
    rintro _ ⟨b₂, -, rfl⟩
    rw [← map_mul]
    exact hspan_B (b₁ * b₂)
  let A₀ : Subalgebra φ.fieldRange (FractionRing B) :=
    { carrier := M₀
      add_mem' := fun hx hy ↦ M₀.add_mem hx hy
      zero_mem' := M₀.zero_mem
      one_mem' := map_one (algebraMap B (FractionRing B)) ▸ hspan_B 1
      mul_mem' := fun hx hy ↦ hM₀_mul _ hx _ hy
      algebraMap_mem' := fun c ↦ by
        have h1 : (1 : FractionRing B) ∈ M₀ := map_one (algebraMap B (FractionRing B)) ▸ hspan_B 1
        simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem M₀ c h1 }
  have : FiniteDimensional φ.fieldRange A₀ := Module.Finite.iff_fg.mpr hM₀_fg
  have : Algebra.IsIntegral φ.fieldRange A₀ := Algebra.IsIntegral.of_finite φ.fieldRange A₀
  have hinv : ∀ x ∈ A₀, x⁻¹ ∈ A₀ := fun x hx ↦ by
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero]; exact M₀.zero_mem
    · have hint : IsIntegral φ.fieldRange (⟨x, hx⟩ : A₀) := Algebra.IsIntegral.isIntegral _
      have hintK : IsIntegral φ.fieldRange x := hint.map A₀.val
      have hmin := minpoly.aeval φ.fieldRange x
      let p := minpoly φ.fieldRange x
      have hp_const : p.coeff 0 ≠ 0 := by
        intro h0
        have hirr := minpoly.irreducible hintK
        obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0
        rcases hirr.isUnit_or_isUnit hq with hu | hu
        · exact Polynomial.not_isUnit_X hu
        · have hpx : Polynomial.aeval x (Polynomial.X * q) = 0 := hq ▸ hmin
          rw [map_mul, Polynomial.aeval_X] at hpx
          exact (hu.map (Polynomial.aeval x)).ne_zero ((mul_eq_zero.mp hpx).resolve_left hx0)
      let r : Polynomial φ.fieldRange := p.divX
      have hp_eq : p = Polynomial.X * r + Polynomial.C (p.coeff 0) := by
        ext n
        cases n with
        | zero => simp [r]
        | succ n => simp [r]
      have hr_mem : Polynomial.aeval x r ∈ A₀ := by
        simpa [Polynomial.aeval_algHom_apply] using (Polynomial.aeval (⟨x, hx⟩ : A₀) r).2
      have hrel : x * Polynomial.aeval x r =
          -(algebraMap φ.fieldRange (FractionRing B) (p.coeff 0)) := by
        have := congrArg (Polynomial.aeval x) hp_eq
        rw [hmin, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at this
        linear_combination -this
      have hinv_eq : x⁻¹ = (-(p.coeff 0)⁻¹) • Polynomial.aeval x r := by
        have hc0 : algebraMap φ.fieldRange (FractionRing B) (p.coeff 0) ≠ 0 :=
          (map_ne_zero _).mpr hp_const
        apply mul_left_cancel₀ hx0
        rw [mul_inv_cancel₀ hx0, mul_smul_comm, hrel, Algebra.smul_def, map_neg, map_inv₀]
        field_simp [hc0]
      rw [hinv_eq]
      exact A₀.smul_mem hr_mem _
  have htop : M₀ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    rw [div_eq_mul_inv]
    exact A₀.mul_mem (hspan_B a) (hinv _ (hspan_B b))
  have : Module.Finite φ.fieldRange (⊤ : Submodule φ.fieldRange (FractionRing B)) :=
    htop ▸ Module.Finite.iff_fg.mpr hM₀_fg
  exact Module.Finite.equiv
    (Submodule.topEquiv : (⊤ : Submodule φ.fieldRange (FractionRing B)) ≃ₗ[φ.fieldRange]
      FractionRing B)

/-- `yOneSimFuncField k M q` is finite-dimensional over the image of `Y1Field k M`. -/
theorem finiteDimensional_yOneSimFuncField (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)] :
    FiniteDimensional (yOneSimForgetFieldHom k M q hMk hqk).fieldRange
      (yOneSimFuncField k M q) :=
  finiteDimensional_fractionRing_of_finite (yOneSimForgetCoordHom k M q).toRingHom
    (yOneSimForgetCoordHom_injective k M q hMk hqk) (finite_yOneSimForgetCoordHom k M q hMk)

/-- The `(ZMod q)ˣ`-deck automorphism on `yOneSimFuncField k M q`. -/
noncomputable def yOneSimDeckFuncAut (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : IsUnit (q : k)) [IsDomain (yOneSimCoordRing k M q)] (c : (ZMod q)ˣ) :
    yOneSimFuncField k M q ≃ₐ[k] yOneSimFuncField k M q :=
  fractionRingAlgEquiv (yOneSimDeckCoordAut k M q h4 hq c)

@[simp]
theorem yOneSimDeckFuncAut_algebraMap (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : IsUnit (q : k)) [IsDomain (yOneSimCoordRing k M q)] (c : (ZMod q)ˣ)
    (b : yOneSimCoordRing k M q) :
    yOneSimDeckFuncAut k M q h4 hq c (algebraMap _ (yOneSimFuncField k M q) b) =
      algebraMap _ (yOneSimFuncField k M q) (yOneSimDeckCoordAut k M q h4 hq c b) :=
  fractionRingAlgEquiv_algebraMap _ b

@[simp]
theorem yOneSimDeckFuncAut_one (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : IsUnit (q : k)) [IsDomain (yOneSimCoordRing k M q)] :
    yOneSimDeckFuncAut k M q h4 hq 1 = 1 := by
  ext x
  change fractionRingRingEquiv (yOneSimDeckCoordAut k M q h4 hq 1).toRingEquiv x = x
  rw [yOneSimDeckCoordAut_one]; exact congrArg (fun f : _ ≃+* _ ↦ f x) fractionRingRingEquiv_refl

theorem yOneSimDeckFuncAut_mul (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : IsUnit (q : k)) [IsDomain (yOneSimCoordRing k M q)] (c₁ c₂ : (ZMod q)ˣ) :
    yOneSimDeckFuncAut k M q h4 hq (c₁ * c₂) =
      yOneSimDeckFuncAut k M q h4 hq c₁ * yOneSimDeckFuncAut k M q h4 hq c₂ := by
  apply AlgEquiv.ext
  intro x
  have hring : (yOneSimDeckFuncAut k M q h4 hq (c₁ * c₂)).toRingHom =
      ((yOneSimDeckFuncAut k M q h4 hq c₁).toRingHom.comp
        (yOneSimDeckFuncAut k M q h4 hq c₂).toRingHom) := by
    refine IsFractionRing.ringHom_ext (A := yOneSimCoordRing k M q) fun b ↦ ?_
    simp [yOneSimDeckCoordAut_mul]
  exact RingHom.congr_fun hring x

/-- Group homomorphism `(ZMod q)ˣ →* (yOneSimFuncField k M q ≃ₐ[k] yOneSimFuncField k M q)`. -/
noncomputable def yOneSimDeckHom (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : IsUnit (q : k)) [IsDomain (yOneSimCoordRing k M q)] :
    (ZMod q)ˣ →* (yOneSimFuncField k M q ≃ₐ[k] yOneSimFuncField k M q) where
  toFun := yOneSimDeckFuncAut k M q h4 hq
  map_one' := yOneSimDeckFuncAut_one k M q h4 hq
  map_mul' := yOneSimDeckFuncAut_mul k M q h4 hq

/-- The finite subgroup of `Aut_k(yOneSimFuncField k M q)` generated by `(ZMod q)ˣ`-deck
automorphisms. -/
noncomputable def yOneSimDeckSubgroup (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : IsUnit (q : k)) [IsDomain (yOneSimCoordRing k M q)] :
    Subgroup (yOneSimFuncField k M q ≃ₐ[k] yOneSimFuncField k M q) :=
  (yOneSimDeckHom k M q h4 hq).range

instance finite_yOneSimDeckSubgroup (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : IsUnit (q : k)) [IsDomain (yOneSimCoordRing k M q)] :
    Finite (yOneSimDeckSubgroup k M q h4 hq) :=
  Set.finite_range _

/-- **The algebraic Hecke correspondence function field `E = K(Y₁(M; q))^{(ZMod q)ˣ}`** over `k`. -/
noncomputable def yOneHeckeField (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : IsUnit (q : k)) [IsDomain (yOneSimCoordRing k M q)] :
    IntermediateField k (yOneSimFuncField k M q) :=
  IntermediateField.fixedField (yOneSimDeckSubgroup k M q h4 hq)

theorem mem_yOneHeckeField_iff (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : IsUnit (q : k)) [IsDomain (yOneSimCoordRing k M q)]
    (x : yOneSimFuncField k M q) :
    x ∈ yOneHeckeField k M q h4 hq ↔
      ∀ c : (ZMod q)ˣ, yOneSimDeckFuncAut k M q h4 hq c x = x := by
  simp only [yOneHeckeField, IntermediateField.mem_fixedField_iff, yOneSimDeckSubgroup,
    MonoidHom.mem_range, yOneSimDeckHom, MonoidHom.coe_mk, OneHom.coe_mk]
  exact ⟨fun h c ↦ h _ ⟨c, rfl⟩, fun h _ ⟨c, hc⟩ ↦ hc ▸ h c⟩

/-- `yOneSimFuncField k M q` is a Galois extension of `yOneHeckeField k M q`. -/
theorem isGalois_yOneHeckeField (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : IsUnit (q : k)) [IsDomain (yOneSimCoordRing k M q)] :
    IsGalois (yOneHeckeField k M q h4 hq) (yOneSimFuncField k M q) := by
  have : Finite (yOneSimDeckSubgroup k M q h4 hq) := finite_yOneSimDeckSubgroup k M q h4 hq
  exact IsGalois.of_fixed_field (yOneSimFuncField k M q) (yOneSimDeckSubgroup k M q h4 hq)

/-- Every automorphism of `yOneSimFuncField k M q` over `yOneHeckeField k M q` is given by some
`(ZMod q)ˣ`-deck automorphism `yOneSimDeckFuncAut`. -/
theorem exists_yOneSimDeckFuncAut_eq_of_gal (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hq : IsUnit (q : k)) [IsDomain (yOneSimCoordRing k M q)]
    (σ : yOneSimFuncField k M q ≃ₐ[yOneHeckeField k M q h4 hq] yOneSimFuncField k M q) :
    ∃ c : (ZMod q)ˣ, ∀ x, σ x = yOneSimDeckFuncAut k M q h4 hq c x := by
  have : Finite (yOneSimDeckSubgroup k M q h4 hq) := finite_yOneSimDeckSubgroup k M q h4 hq
  obtain ⟨⟨τ, c, rfl⟩, hτ⟩ :=
    FixedPoints.toAlgAut_surjective (yOneSimDeckSubgroup k M q h4 hq) (yOneSimFuncField k M q) σ
  exact ⟨c, fun x ↦ (AlgEquiv.congr_fun hτ x).symm⟩

/-- `yOneSimDeckFuncAut` fixes every element in the image of `Y1Field k M`. -/
theorem yOneSimDeckFuncAut_forget (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    (c : (ZMod q)ˣ) (x : Y1Field k M) :
    yOneSimDeckFuncAut k M q h4 hqk c (yOneSimForgetFieldHom k M q hMk hqk x) =
      yOneSimForgetFieldHom k M q hMk hqk x := by
  have hring : ((yOneSimDeckFuncAut k M q h4 hqk c).toRingHom.comp
      (yOneSimForgetFieldHom k M q hMk hqk).toRingHom) =
      (yOneSimForgetFieldHom k M q hMk hqk).toRingHom := by
    refine IsFractionRing.ringHom_ext (A := Y1Ring k M) fun a ↦ ?_
    simp [yOneSimDeckCoordAut_forget]
  exact RingHom.congr_fun hring x

/-- **First degeneracy map `ι₁ : Y1Field k M →ₐ[k] yOneHeckeField k M q`**. -/
noncomputable def heckeFirstMap (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)] :
    Y1Field k M →ₐ[k] yOneHeckeField k M q h4 hqk :=
  (yOneSimForgetFieldHom k M q hMk hqk).codRestrict
    (yOneHeckeField k M q h4 hqk).toSubalgebra fun x ↦
      (mem_yOneHeckeField_iff k M q h4 hqk _).mpr fun c ↦
        yOneSimDeckFuncAut_forget k M q h4 hMk hqk c x

@[simp]
theorem coe_heckeFirstMap (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)] (x : Y1Field k M) :
    (heckeFirstMap k M q h4 hMk hqk x : yOneSimFuncField k M q) =
      yOneSimForgetFieldHom k M q hMk hqk x := by
  rfl

/-- Generic helper: if `φ : F →ₐ[k] K` factors through an intermediate field `E ≤ K` as
`ι : F →ₐ[k] E` and `FiniteDimensional φ.fieldRange K`, then `FiniteDimensional ι.fieldRange E`. -/
private theorem finiteDimensional_codRestrict_fieldRange {k F K : Type*} [Field k] [Field F]
    [Field K] [Algebra k F] [Algebra k K] (φ : F →ₐ[k] K) (E : IntermediateField k K)
    (j : F →ₐ[k] E) (hj : ∀ x, (j x : K) = φ x) [FiniteDimensional φ.fieldRange K] :
    FiniteDimensional j.fieldRange E := by
  let : Algebra j.fieldRange K := (E.val.toRingHom.comp j.fieldRange.subtype).toAlgebra
  let inc : E →ₗ[j.fieldRange] K :=
    { toFun := Subtype.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eRange : j.fieldRange ≃+* φ.fieldRange :=
    { toFun := fun x ↦ ⟨x.1.1, by
        obtain ⟨y, hy⟩ := x.2; exact ⟨y, (hj y).symm.trans (congrArg Subtype.val hy)⟩⟩
      invFun := fun x ↦ ⟨⟨x.1, by obtain ⟨y, hy⟩ := x.2; exact hy ▸ (hj y ▸ (j y).2)⟩, by
        obtain ⟨y, hy⟩ := x.2; exact ⟨y, Subtype.ext ((hj y).trans hy)⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have : Module.Finite j.fieldRange K := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := φ.fieldRange) (M := K)
    refine ⟨⟨s, ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ Submodule.span φ.fieldRange (s : Set K) := hs.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (fun x hx ↦ Submodule.subset_span hx)
      (Submodule.zero_mem _) (fun _ _ _ _ hx hy ↦ Submodule.add_mem _ hx hy)
      (fun (c : φ.fieldRange) x _ hx ↦ ?_) hz
    have hsmul : c • x = (eRange.symm c : j.fieldRange) • x := rfl
    rw [hsmul]
    exact Submodule.smul_mem (Submodule.span j.fieldRange (s : Set K)) (eRange.symm c) hx
  exact Module.Finite.of_injective inc Subtype.val_injective

/-- `yOneHeckeField k M q` is finite-dimensional over `(heckeFirstMap ...).fieldRange`. -/
theorem finiteDimensional_heckeFirstMap (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)] :
    FiniteDimensional (heckeFirstMap k M q h4 hMk hqk).fieldRange
      (yOneHeckeField k M q h4 hqk) := by
  have : FiniteDimensional (yOneSimForgetFieldHom k M q hMk hqk).fieldRange
      (yOneSimFuncField k M q) :=
    finiteDimensional_yOneSimFuncField k M q hMk hqk
  exact finiteDimensional_codRestrict_fieldRange (yOneSimForgetFieldHom k M q hMk hqk)
    (yOneHeckeField k M q h4 hqk) (heckeFirstMap k M q h4 hMk hqk) fun _ ↦ rfl

/-- `yOneHeckeField k M q` is a one-variable algebraic function field over `k` whenever
`Y1Field k M` is. -/
theorem isFunctionField_yOneHeckeField (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)]
    (hF : IsFunctionField k (Y1Field k M)) :
    IsFunctionField k (yOneHeckeField k M q h4 hqk) := by
  let E := yOneHeckeField k M q h4 hqk
  let ι₁ := heckeFirstMap k M q h4 hMk hqk
  let : Algebra (Y1Field k M) E := ι₁.toRingHom.toAlgebra
  have : IsScalarTower k (Y1Field k M) E := IsScalarTower.of_algebraMap_eq' ι₁.comp_algebraMap.symm
  have : FiniteDimensional ι₁.fieldRange E :=
    finiteDimensional_heckeFirstMap k M q h4 hMk hqk
  have : FiniteDimensional (Y1Field k M) E :=
    ι₁.finiteDimensional_of_fieldRange (fun _ ↦ rfl)
  exact hF.finite_extension

/-- If `k` is integrally closed in `yOneSimFuncField k M q`, then `k` is integrally closed in
`yOneHeckeField k M q`. -/
theorem isIntegrallyClosedIn_yOneHeckeField (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hqk : IsUnit (q : k)) [IsDomain (yOneSimCoordRing k M q)]
    (hex : IsIntegrallyClosedIn k (yOneSimFuncField k M q)) :
    IsIntegrallyClosedIn k (yOneHeckeField k M q h4 hqk) := by
  rw [isIntegrallyClosedIn_iff] at hex ⊢
  refine ⟨(algebraMap k _).injective, fun {x} hx ↦ ?_⟩
  have hx' : IsIntegral k (x : yOneSimFuncField k M q) :=
    hx.map (yOneHeckeField k M q h4 hqk).val
  obtain ⟨c, hc⟩ := hex.2 hx'
  exact ⟨c, Subtype.ext hc⟩

/-- The `(ZMod M)ˣ`-diamond automorphism on `yOneSimFuncField k M q`. -/
noncomputable def yOneSimDiamondFuncAut (k : Type) [Field k] (M q : ℕ) [NeZero M]
    (h4 : 4 ≤ M) [IsDomain (yOneSimCoordRing k M q)] (u : (ZMod M)ˣ) :
    yOneSimFuncField k M q ≃ₐ[k] yOneSimFuncField k M q :=
  fractionRingAlgEquiv (yOneSimDiamondCoordAut k M q h4 u)

@[simp]
theorem yOneSimDiamondFuncAut_algebraMap (k : Type) [Field k] (M q : ℕ) [NeZero M]
    (h4 : 4 ≤ M) [IsDomain (yOneSimCoordRing k M q)] (u : (ZMod M)ˣ)
    (b : yOneSimCoordRing k M q) :
    yOneSimDiamondFuncAut k M q h4 u (algebraMap _ (yOneSimFuncField k M q) b) =
      algebraMap _ (yOneSimFuncField k M q) (yOneSimDiamondCoordAut k M q h4 u b) :=
  fractionRingAlgEquiv_algebraMap _ b

theorem yOneSimDiamondFuncAut_comm_deck (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hqk : IsUnit (q : k)) [IsDomain (yOneSimCoordRing k M q)]
    (u : (ZMod M)ˣ) (c : (ZMod q)ˣ) (x : yOneSimFuncField k M q) :
    yOneSimDiamondFuncAut k M q h4 u (yOneSimDeckFuncAut k M q h4 hqk c x) =
      yOneSimDeckFuncAut k M q h4 hqk c (yOneSimDiamondFuncAut k M q h4 u x) := by
  have hring : ((yOneSimDiamondFuncAut k M q h4 u).toRingHom.comp
      (yOneSimDeckFuncAut k M q h4 hqk c).toRingHom) =
      ((yOneSimDeckFuncAut k M q h4 hqk c).toRingHom.comp
        (yOneSimDiamondFuncAut k M q h4 u).toRingHom) := by
    refine IsFractionRing.ringHom_ext (A := yOneSimCoordRing k M q) fun b ↦ ?_
    simp [yOneSimDiamondCoordAut_comm_deck]
  exact RingHom.congr_fun hring x

theorem yOneSimDiamondFuncAut_mem_heckeField (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hqk : IsUnit (q : k)) [IsDomain (yOneSimCoordRing k M q)]
    (u : (ZMod M)ˣ) {x : yOneSimFuncField k M q} (hx : x ∈ yOneHeckeField k M q h4 hqk) :
    yOneSimDiamondFuncAut k M q h4 u x ∈ yOneHeckeField k M q h4 hqk := by
  rw [mem_yOneHeckeField_iff] at hx ⊢
  intro c
  rw [← yOneSimDiamondFuncAut_comm_deck, hx c]

/-- The `(ZMod M)ˣ`-diamond automorphism restricted to `yOneHeckeField k M q`. -/
noncomputable def yOneHeckeDiamondAut (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hqk : IsUnit (q : k)) [IsDomain (yOneSimCoordRing k M q)] (u : (ZMod M)ˣ) :
    yOneHeckeField k M q h4 hqk ≃ₐ[k] yOneHeckeField k M q h4 hqk :=
  { toFun := fun x ↦ ⟨yOneSimDiamondFuncAut k M q h4 u x.1,
      yOneSimDiamondFuncAut_mem_heckeField k M q h4 hqk u x.2⟩
    invFun := fun x ↦ ⟨(yOneSimDiamondFuncAut k M q h4 u).symm x.1, by
      rw [mem_yOneHeckeField_iff]
      intro c
      apply (yOneSimDiamondFuncAut k M q h4 u).injective
      rw [yOneSimDiamondFuncAut_comm_deck, AlgEquiv.apply_symm_apply,
        (mem_yOneHeckeField_iff k M q h4 hqk _).mp x.2 c]⟩
    left_inv := fun x ↦ Subtype.ext ((yOneSimDiamondFuncAut k M q h4 u).symm_apply_apply x.1)
    right_inv := fun x ↦ Subtype.ext ((yOneSimDiamondFuncAut k M q h4 u).apply_symm_apply x.1)
    map_mul' := fun _ _ ↦ Subtype.ext (map_mul (yOneSimDiamondFuncAut k M q h4 u) _ _)
    map_add' := fun _ _ ↦ Subtype.ext (map_add (yOneSimDiamondFuncAut k M q h4 u) _ _)
    commutes' := fun r ↦ Subtype.ext ((yOneSimDiamondFuncAut k M q h4 u).commutes r) }

@[simp]
theorem coe_yOneHeckeDiamondAut (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hqk : IsUnit (q : k)) [IsDomain (yOneSimCoordRing k M q)] (u : (ZMod M)ˣ)
    (x : yOneHeckeField k M q h4 hqk) :
    (yOneHeckeDiamondAut k M q h4 hqk u x : yOneSimFuncField k M q) =
      yOneSimDiamondFuncAut k M q h4 u x.1 := by
  rfl

/-- `yOneHeckeDiamondAut` intertwines `heckeFirstMap` with `yOneDiamondAlgAut`. -/
theorem yOneHeckeDiamondAut_comp_heckeFirstMap (k : Type) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain (Y1Ring k M)] [IsDomain (yOneSimCoordRing k M q)] (u : (ZMod M)ˣ) :
    (yOneHeckeDiamondAut k M q h4 hqk u).toAlgHom.comp (heckeFirstMap k M q h4 hMk hqk) =
      (heckeFirstMap k M q h4 hMk hqk).comp (yOneDiamondAlgAut k M h4 u).toAlgHom := by
  apply AlgHom.ext
  intro x
  apply Subtype.ext
  have hring : ((yOneSimDiamondFuncAut k M q h4 u).toRingHom.comp
      (yOneSimForgetFieldHom k M q hMk hqk).toRingHom) =
      ((yOneSimForgetFieldHom k M q hMk hqk).toRingHom.comp
        (yOneDiamondAlgAut k M h4 u).toRingHom) := by
    refine IsFractionRing.ringHom_ext (A := Y1Ring k M) fun a ↦ ?_
    change yOneSimDiamondFuncAut k M q h4 u
        (yOneSimForgetFieldHom k M q hMk hqk (algebraMap (Y1Ring k M) (Y1Field k M) a)) =
      yOneSimForgetFieldHom k M q hMk hqk
        (yOneDiamondAlgAut k M h4 u (algebraMap (Y1Ring k M) (Y1Field k M) a))
    rw [yOneSimForgetFieldHom_algebraMap, yOneSimDiamondFuncAut_algebraMap,
      yOneDiamondAlgAut_algebraMap, yOneSimForgetFieldHom_algebraMap,
      yOneSimDiamondCoordAut_forget]
  exact RingHom.congr_fun hring x

end PaperLib.GaloisRepresentation.ModularNewform.SimCurveField
