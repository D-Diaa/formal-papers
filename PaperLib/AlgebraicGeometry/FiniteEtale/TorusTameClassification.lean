module

public import PaperLib.AlgebraicGeometry.FiniteEtale.RatFuncDescent

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Unramified.Field
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.RingTheory.Etale.Idempotent
import TauCeti.RingTheory.Etale.IntegralClosure
import TauCeti.RingTheory.Etale.Normal
import TauCeti.RingTheory.Smooth.IntegralClosure
import TauCeti.RingTheory.Unramified.Field

/-!
# Unconditional Classification of Tame Finite Étale Coverings and Local Systems on Split Tori

Over an algebraically closed field `K`, every nonempty curve-tested tame finite étale covering of
the `n`-dimensional split torus `𝔾ₘⁿ = Spec K[T₁±¹, …, Tₙ±¹]` is dominated by a tame multi-power
Kummer isogeny `[e] : 𝔾ₘⁿ ⟶ 𝔾ₘⁿ` (`∀ i, IsTameIndex (ringChar K) (e i)`), and consequently every
tame étale local system on `𝔾ₘⁿ` is trivialized by a tame multi-power (and hence uniform-power)
Kummer isogeny.

## Proof structure (standard Lean axioms, zero extra axioms)

1. **Base-change evaluation at `U = 1`** (`isTameFiniteEtaleCover_of_laurentMap`):
   evaluating `U ↦ 1` on `LaurentPolynomial A` yields `A[U, U⁻¹] ⊗_{R[U, U⁻¹]} R ≃ₐ[R] A`, so if
   `Spec A[U, U⁻¹] ⟶ Spec R[U, U⁻¹]` is a surjective curve-tested tame finite étale covering, then
   so is `Spec A ⟶ Spec R`.
2. **Inductive classification on `𝔾ₘⁿ`**
   (`exists_torusMultiPowIsogeny_lift_of_isTameFiniteEtaleCover`):
   - `n = 0`: over `[IsAlgClosed K]`, `splitTorusRing K 0 ≃ₐ[K] K` has no nontrivial finite
     separable extensions, yielding a section directly.
   - `n = m + 1`: identify `splitTorusRing K (m + 1) ≃ₐ[K] LaurentPolynomial (splitTorusRing K m)`.
     Extract a normal finite étale domain component `B₀`, base-change to `Ω[T, T⁻¹]` where
     `Ω = AlgebraicClosure (FractionRing R_m)`, invoke the 1D classification
     `exists_laurentPow_lift_of_isTameFiniteEtaleCover` to obtain a tame exponent `e_last` and
     `B₀ →ₐ Ω[U, U⁻¹]` sending `T ↦ U^{e_last}`, form the base change
     `B₁ = R_m[U, U⁻¹] ⊗_{R_m[T, T⁻¹]} B₀`, cut out the clopen normal domain component
     `B₂ ⊆ Ω[U, U⁻¹]`, descend its function field `F₂ = RatFunc L₀` via
     `exists_constant_subextension_of_separable_ratFunc`, split `B₂ ≃ₐ A₂[U, U⁻¹]` via
     `coeff_mem_of_laurentToRatFunc_mem_ratFunc` and `isIntegral_coeff_of_isIntegral_laurent`,
     apply the induction hypothesis to `Spec A₂ ⟶ Spec R_m`, and lift back to `Spec R_{m+1} ⟶ Y`.
3. **Sheaf-level corollary** (`exists_torusMultiPow_trivial_of_isTameLocalSystem`): every tame
   étale local system on `splitTorusScheme K n` (`[IsAlgClosed K]`) is trivialized by some tame
   multi-power Kummer isogeny `torusMultiPowIsogeny K e`.

## Main results

* `AlgebraicGeometry.FiniteEtale.exists_torusMultiPowIsogeny_lift_of_isTameFiniteEtaleCover`
* `AlgebraicGeometry.FiniteEtale.exists_torusMultiPow_trivial_of_isTameLocalSystem`
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial
open scoped LaurentPolynomial TensorProduct

universe u v w u'

namespace AlgebraicGeometry.FiniteEtale

section HigherDimClassification

/-- Helper: given opaque rings `LR, LA, R', A'` with `eLR : LR ≃+* R[T, T⁻¹]`,
`eLA : LA ≃+* A[T, T⁻¹]`, `eR : R' ≃+* R`, `eA : A' ≃+* A`, evaluating `T ↦ 1` yields a ring
isomorphism `LA ⊗[LR] R' ≃+* A'`, transferring curve-tested tame finite étaleness and surjectivity
from `Spec LA ⟶ Spec LR` to `Spec A' ⟶ Spec R'`. -/
private theorem isTameFiniteEtaleCover_of_laurentMap_aux
    {R A LR LA R' : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing LR] [CommRing LA] [CommRing R']
    [Algebra LR LA] [Algebra LR R']
    (eLR : LR ≃+* LaurentPolynomial R) (eLA : LA ≃+* LaurentPolynomial A) (eR : R' ≃+* R)
    (hLA : ∀ p, eLA (algebraMap LR LA p) = laurentMapRingHom (algebraMap R A) (eLR p))
    (hR' : ∀ p, eR (algebraMap LR R' p) = TauCeti.laurentEval (R := R) (1 : Rˣ) (eLR p))
    (htame : IsTameFiniteEtaleCover (Spec.map (CommRingCat.ofHom (algebraMap LR LA))))
    (hsurj : Surjective (Spec.map (CommRingCat.ofHom (algebraMap LR LA)))) :
    IsTameFiniteEtaleCover (Spec.map (CommRingCat.ofHom (algebraMap R A))) ∧
      Surjective (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
  let evR : LaurentPolynomial R →ₐ[R] R := TauCeti.laurentEval (R := R) (1 : Rˣ)
  let evA : LaurentPolynomial A →ₐ[A] A := TauCeti.laurentEval (R := A) (1 : Aˣ)
  have hT_R : ∀ n : ℤ, evR (LaurentPolynomial.T n) = 1 := fun n ↦ by
    change TauCeti.laurentEval (1 : Rˣ) (LaurentPolynomial.T n) = 1
    simp [TauCeti.laurentEval_T]
  have hT_A : ∀ n : ℤ, evA (LaurentPolynomial.T n) = 1 := fun n ↦ by
    change TauCeti.laurentEval (1 : Aˣ) (LaurentPolynomial.T n) = 1
    simp [TauCeti.laurentEval_T]
  have hC_R : ∀ r : R, evR (LaurentPolynomial.C r) = r := fun r ↦ by
    change TauCeti.laurentEval (1 : Rˣ) (LaurentPolynomial.C r) = r
    simp
  have hC_A : ∀ a : A, evA (LaurentPolynomial.C a) = a := fun a ↦ by
    change TauCeti.laurentEval (1 : Aˣ) (LaurentPolynomial.C a) = a
    simp
  have hev_comm : evA.toRingHom.comp (laurentMapRingHom (algebraMap R A)) =
      (algebraMap R A).comp evR.toRingHom := by
    apply RingHom.ext
    intro p
    induction p using LaurentPolynomial.induction_on' with
    | add x y ihx ihy => simp only [RingHom.comp_apply, map_add] at ihx ihy ⊢; rw [ihx, ihy]
    | C_mul_T n r =>
      simp only [RingHom.comp_apply, map_mul, laurentMapRingHom_C, laurentMapRingHom_T]
      change evA (LaurentPolynomial.C (algebraMap R A r)) * evA (LaurentPolynomial.T n) =
        algebraMap R A (evR (LaurentPolynomial.C r)) * algebraMap R A (evR (LaurentPolynomial.T n))
      rw [hC_A, hC_R, hT_A n, hT_R n, map_one, mul_one]
  let _ : Algebra LR A := ((algebraMap R A).comp (eR.toRingHom.comp (algebraMap LR R'))).toAlgebra
  let evA_L : LA →ₐ[LR] A :=
    { evA.toRingHom.comp eLA.toRingHom with
      commutes' := fun p ↦ by
        change evA (eLA (algebraMap LR LA p)) = algebraMap R A (eR (algebraMap LR R' p))
        rw [hLA p, hR' p]
        exact RingHom.congr_fun hev_comm (eLR p) }
  let algRA_L : R' →ₐ[LR] A :=
    { (algebraMap R A).comp eR.toRingHom with
      commutes' := fun _ ↦ rfl }
  let toA_L : LA ⊗[LR] R' →ₐ[LR] A :=
    Algebra.TensorProduct.lift evA_L algRA_L (fun _ _ ↦ mul_comm _ _)
  let fromA : A →+* LA ⊗[LR] R' :=
    { toFun := fun a ↦ eLA.symm (LaurentPolynomial.C a) ⊗ₜ[LR] 1
      map_one' := by rw [map_one, map_one]; rfl
      map_mul' := fun a b ↦ by
        rw [map_mul, map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      map_zero' := by rw [map_zero, map_zero, TensorProduct.zero_tmul]
      map_add' := fun a b ↦ by rw [map_add, map_add, TensorProduct.add_tmul] }
  have hfromA_comm : ∀ r : R',
      fromA (algebraMap R A (eR r)) = (1 : LA) ⊗ₜ[LR] r := fun r ↦ by
    change eLA.symm (LaurentPolynomial.C (algebraMap R A (eR r))) ⊗ₜ[LR] (1 : R') = _
    have h1 : eLA.symm (LaurentPolynomial.C (algebraMap R A (eR r))) =
        algebraMap LR LA (eLR.symm (LaurentPolynomial.C (eR r))) := by
      apply eLA.injective
      rw [eLA.apply_symm_apply, hLA, eLR.apply_symm_apply, laurentMapRingHom_C]
    rw [h1, ← mul_one (algebraMap LR LA _), ← Algebra.smul_def, TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]
    congr 1
    apply eR.injective
    rw [hR', eLR.apply_symm_apply]
    exact hC_R (eR r)
  let eTensor : (LA ⊗[LR] R') ≃+* A :=
    { toA_L.toRingHom with
      invFun := fromA
      left_inv := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | add x y ihx ihy =>
          change fromA (toA_L (x + y)) = x + y
          rw [map_add, map_add]; exact congrArg₂ (· + ·) ihx ihy
        | tmul p r =>
          have hto : toA_L (p ⊗ₜ[LR] r) = evA (eLA p) * algebraMap R A (eR r) := by
            simp [toA_L, evA_L, algRA_L]
          change fromA (toA_L (p ⊗ₜ[LR] r)) = p ⊗ₜ[LR] r
          rw [hto]
          have hT_eq : ∀ n : ℤ,
              eLA.symm (LaurentPolynomial.T n) ⊗ₜ[LR] (1 : R') = 1 ⊗ₜ[LR] (1 : R') := fun n ↦ by
            have h1 : eLA.symm (LaurentPolynomial.T n) =
                algebraMap LR LA (eLR.symm (LaurentPolynomial.T n)) := by
              apply eLA.injective
              rw [eLA.apply_symm_apply, hLA, eLR.apply_symm_apply, laurentMapRingHom_T]
            rw [h1, ← mul_one (algebraMap LR LA _), ← Algebra.smul_def, TensorProduct.smul_tmul,
              Algebra.smul_def, mul_one]
            congr 1
            apply eR.injective
            rw [hR', eLR.apply_symm_apply, map_one]
            exact hT_R n
          have hp_eq : ∀ q : LaurentPolynomial A,
              eLA.symm (LaurentPolynomial.C (evA q)) ⊗ₜ[LR] (1 : R') =
                eLA.symm q ⊗ₜ[LR] (1 : R') := fun q ↦ by
            induction q using LaurentPolynomial.induction_on' with
            | add x y ihx ihy =>
              rw [map_add, map_add, map_add, map_add, TensorProduct.add_tmul,
                TensorProduct.add_tmul, ihx, ihy]
            | C_mul_T n a =>
              rw [map_mul, hC_A, hT_A n, mul_one, map_mul]
              have h2 : (eLA.symm (LaurentPolynomial.C a) * eLA.symm (LaurentPolynomial.T n)) ⊗ₜ[LR]
                  (1 : R') =
                  (eLA.symm (LaurentPolynomial.C a) ⊗ₜ[LR] (1 : R')) *
                  (eLA.symm (LaurentPolynomial.T n) ⊗ₜ[LR] (1 : R')) := by
                rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
              rw [h2, hT_eq n, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one]
          calc fromA (evA (eLA p) * algebraMap R A (eR r))
              = fromA (evA (eLA p)) * fromA (algebraMap R A (eR r)) := map_mul fromA _ _
            _ = (eLA.symm (eLA p) ⊗ₜ[LR] (1 : R')) * ((1 : LA) ⊗ₜ[LR] r) := by
                  rw [hfromA_comm r]; exact congrArg (· * _) (hp_eq (eLA p))
            _ = p ⊗ₜ[LR] r := by
                  rw [eLA.symm_apply_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      right_inv := fun a ↦ by
        change toA_L (eLA.symm (LaurentPolynomial.C a) ⊗ₜ[LR] 1) = a
        simp [toA_L, evA_L, algRA_L, eLA.apply_symm_apply, hC_A] }
  let f := Spec.map (CommRingCat.ofHom (algebraMap LR LA))
  let g := Spec.map (CommRingCat.ofHom (algebraMap LR R'))
  have hpb_tame : IsTameFiniteEtaleCover (Limits.pullback.snd f g) := htame.baseChange g
  have : Surjective (Limits.pullback.snd f g) := inferInstance
  let pbIso : Limits.pullback f g ≅ Spec (.of (LA ⊗[LR] R')) := pullbackSpecIso LR LA R'
  let eR_spec : Spec (.of R) ≅ Spec (.of R') := Scheme.Spec.mapIso eR.toCommRingCatIso.op
  let eSpec : Spec (.of A) ≅ Limits.pullback f g :=
    Scheme.Spec.mapIso eTensor.toCommRingCatIso.op ≪≫ pbIso.symm
  have hcomp : eSpec.hom ≫ Limits.pullback.snd f g ≫ eR_spec.inv =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
    simp only [eSpec, Iso.trans_hom, Category.assoc, pbIso, Iso.symm_hom]
    rw [← Category.assoc (pullbackSpecIso LR LA R').inv, pullbackSpecIso_inv_snd]
    have h1 : (Scheme.Spec.mapIso eTensor.toCommRingCatIso.op).hom =
        Spec.map (CommRingCat.ofHom eTensor.toRingHom) := rfl
    have h2 : eR_spec.inv = Spec.map (CommRingCat.ofHom eR.symm.toRingHom) := rfl
    rw [h1, h2, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change toA_L (1 ⊗ₜ[LR] eR.symm r) = algebraMap R A r
    simp [toA_L, evA_L, algRA_L, eR.apply_symm_apply]
  have hpb_tame_R : IsTameFiniteEtaleCover (Limits.pullback.snd f g ≫ eR_spec.inv) := by
    have hpb' := hpb_tame.baseChange eR_spec.hom
    let isoPB : Limits.pullback f g ≅ Limits.pullback (Limits.pullback.snd f g) eR_spec.hom :=
      { hom := Limits.pullback.lift (𝟙 _) (Limits.pullback.snd f g ≫ eR_spec.inv) (by simp)
        inv := Limits.pullback.fst _ _
        hom_inv_id := Limits.pullback.lift_fst _ _ _
        inv_hom_id := Limits.pullback.hom_ext (by simp) (by
          simp only [Category.assoc, Limits.pullback.lift_snd, Category.id_comp]
          rw [← Category.assoc, Limits.pullback.condition, Category.assoc, eR_spec.hom_inv_id,
            Category.comp_id]) }
    have h1 : isoPB.hom ≫ Limits.pullback.snd _ _ = Limits.pullback.snd f g ≫ eR_spec.inv :=
      Limits.pullback.lift_snd _ _ _
    rw [← h1]
    exact (isTameFiniteEtaleCover_comp_iso_iff isoPB _).mpr hpb'
  rw [← hcomp]
  exact ⟨(isTameFiniteEtaleCover_comp_iso_iff eSpec _).mpr hpb_tame_R, inferInstance⟩

/-- Helper: evaluating `U ↦ 1` on `LaurentPolynomial A` gives `A[U, U⁻¹] ⊗_{R[U, U⁻¹]} R ≃ₐ[R] A`,
so if `Spec A[U, U⁻¹] ⟶ Spec R[U, U⁻¹]` is a surjective tame finite étale covering, then
`Spec A ⟶ Spec R` is also a surjective tame finite étale covering. -/
private theorem isTameFiniteEtaleCover_of_laurentMap {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A]
    (htame : IsTameFiniteEtaleCover
      (Spec.map (CommRingCat.ofHom (laurentMapRingHom (algebraMap R A)))))
    (hsurj : Surjective
      (Spec.map (CommRingCat.ofHom (laurentMapRingHom (algebraMap R A))))) :
    IsTameFiniteEtaleCover (Spec.map (CommRingCat.ofHom (algebraMap R A))) ∧
      Surjective (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
  @isTameFiniteEtaleCover_of_laurentMap_aux R A (LaurentPolynomial R) (LaurentPolynomial A) R _ _ _
    _ _ _ (laurentMapRingHom (algebraMap R A)).toAlgebra
    (TauCeti.laurentEval (R := R) (1 : Rˣ)).toRingHom.toAlgebra
    (RingEquiv.refl _) (RingEquiv.refl _) (RingEquiv.refl _)
    (fun _ ↦ rfl) (fun _ ↦ rfl) htame hsurj

/-- Helper: `RatFunc (FractionRing Rm)` is a fraction field of `LaurentPolynomial Rm`. -/
private theorem isFractionRing_laurent_ratFunc {Rm : Type u} [CommRing Rm] [IsDomain Rm] :
    let Em := FractionRing Rm
    let _ : Algebra (LaurentPolynomial Rm) (RatFunc Em) :=
      ((laurentToRatFunc Em).toRingHom.comp (laurentMapRingHom (algebraMap Rm Em))).toAlgebra
    IsFractionRing (LaurentPolynomial Rm) (RatFunc Em) := by
  classical
  intro Em
  let _ : Algebra (LaurentPolynomial Em) (RatFunc Em) := (laurentToRatFunc Em).toRingHom.toAlgebra
  have : IsFractionRing (LaurentPolynomial Em) (RatFunc Em) := isFractionRing_laurentToRatFunc Em
  let toRatEm : LaurentPolynomial Rm →+* RatFunc Em :=
    (laurentToRatFunc Em).toRingHom.comp (laurentMapRingHom (algebraMap Rm Em))
  let _ : Algebra (LaurentPolynomial Rm) (RatFunc Em) := toRatEm.toAlgebra
  have htoRatEm_inj : Function.Injective toRatEm :=
    (IsFractionRing.injective (LaurentPolynomial Em) (RatFunc Em)).comp
      (laurentMapRingHom_injective (IsFractionRing.injective Rm Em))
  have : IsDomain (LaurentPolynomial Rm) := isDomain_laurentPolynomial
  refine ⟨fun x ↦ ?_, fun z ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · exact isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff toRatEm htoRatEm_inj).mpr (nonZeroDivisors.ne_zero x.2))
  · obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial Em) z
    have hclear : ∀ f : Polynomial Em, ∃ (c : nonZeroDivisors Rm) (f' : Polynomial Rm),
        algebraMap Rm Em c.1 • f = f'.map (algebraMap Rm Em) := fun f ↦ by
      have hc : ∀ k : ℕ, ∃ (a : Rm) (b : nonZeroDivisors Rm),
          algebraMap Rm Em b.1 * f.coeff k = algebraMap Rm Em a := fun k ↦ by
        obtain ⟨a, b, hb, hdiv⟩ := IsFractionRing.div_surjective (A := Rm) (f.coeff k)
        refine ⟨a, ⟨b, hb⟩, ?_⟩
        have hb_ne : algebraMap Rm Em b ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective Rm Em)).mpr (nonZeroDivisors.ne_zero hb)
        rw [← hdiv, mul_div_cancel₀ _ hb_ne]
      choose a b hab using hc
      let c : nonZeroDivisors Rm := ∏ k ∈ f.support, b k
      let f' : Polynomial Rm := ∑ k ∈ f.support,
        Polynomial.monomial k ((∏ j ∈ f.support.erase k, (b j : Rm)) * a k)
      refine ⟨c, f', ?_⟩
      ext k
      rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_map, smul_eq_mul]
      change algebraMap Rm Em c.1 * f.coeff k = algebraMap Rm Em ((Polynomial.lcoeff Rm k) f')
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
        Finset.sum_ite_eq', Polynomial.mem_support_iff]
      split_ifs with h0
      · rw [map_mul, map_prod]
        have hprod : algebraMap Rm Em c.1 =
            (∏ j ∈ f.support.erase k, algebraMap Rm Em (b j).1) *
              algebraMap Rm Em (b k).1 := by
          have h1 := Finset.mul_prod_erase f.support (fun j ↦ (b j : Rm))
            (Polynomial.mem_support_iff.mpr h0)
          have hc_val : (c : Rm) = ∏ j ∈ f.support, (b j : Rm) := by
            simp [c]
          rw [hc_val, ← h1, map_mul, map_prod, mul_comm]
        rw [hprod, mul_assoc, hab k]
      · push Not at h0; rw [h0, mul_zero, map_zero]
    obtain ⟨c₁, p', hp'⟩ := hclear p
    obtain ⟨c₂, q', hq'⟩ := hclear q
    let num : LaurentPolynomial Rm := (Polynomial.C c₂.1 * p').toLaurent
    let den : LaurentPolynomial Rm := (Polynomial.C c₁.1 * q').toLaurent
    have hden_ne : den ≠ 0 := by
      intro h0
      have h1 := Polynomial.toLaurent_injective (h0.trans (map_zero _).symm)
      have hq'_ne : q' ≠ 0 := by
        intro hq0
        rw [hq0, Polynomial.map_zero] at hq'
        have hc2_ne : algebraMap Rm Em c₂.1 ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective Rm Em)).mpr (nonZeroDivisors.ne_zero c₂.2)
        exact (nonZeroDivisors.ne_zero hq) ((smul_eq_zero.mp hq').resolve_left hc2_ne)
      have hC_ne : (Polynomial.C c₁.1 : Polynomial Rm) ≠ 0 :=
        Polynomial.C_ne_zero.mpr (nonZeroDivisors.ne_zero c₁.2)
      exact (mul_ne_zero hC_ne hq'_ne) h1
    refine ⟨(num, ⟨den, mem_nonZeroDivisors_of_ne_zero hden_ne⟩), ?_⟩
    change algebraMap (Polynomial Em) (RatFunc Em) p /
        algebraMap (Polynomial Em) (RatFunc Em) q * toRatEm den = toRatEm num
    have hto : ∀ r : Polynomial Rm, toRatEm r.toLaurent =
        algebraMap (Polynomial Em) (RatFunc Em) (r.map (algebraMap Rm Em)) := fun r ↦ by
      change laurentToRatFunc Em (laurentMapRingHom (algebraMap Rm Em) r.toLaurent) = _
      rw [laurentMapRingHom_toLaurent, laurentToRatFunc_toLaurent]
    rw [hto, hto, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
      ← hp', ← hq']
    have hq_alg_ne : algebraMap (Polynomial Em) (RatFunc Em) q ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Em) (RatFunc Em))).mpr
        (nonZeroDivisors.ne_zero hq)
    simp only [Polynomial.smul_eq_C_mul, map_mul]
    field_simp [hq_alg_ne]
  · exact ⟨1, by simp [htoRatEm_inj hxy]⟩

/-- Helper: every finite-dimensional subalgebra of a field over a field is closed under inverses. -/
private lemma inv_mem_of_finite_subalgebra {E F : Type*} [Field E] [Field F] [Algebra E F]
    (S : Subalgebra E F) [Module.Finite E S] {x : F} (hx : x ∈ S) : x⁻¹ ∈ S := by
  by_cases hx0 : x = 0
  · rw [hx0, inv_zero]; exact zero_mem S
  · have hfield : IsField S :=
      isField_of_isIntegral_of_isField' (R := E) (S := S) (Field.toIsField E)
    have hne : (⟨x, hx⟩ : S) ≠ 0 := fun h ↦ hx0 (congrArg Subtype.val h)
    obtain ⟨y, hy⟩ := hfield.mul_inv_cancel hne
    have hyval : x * (y : F) = 1 := congrArg Subtype.val hy
    have heq : (y : F) = x⁻¹ := by
      have := congrArg (x⁻¹ * ·) hyval
      simpa [← mul_assoc, inv_mul_cancel₀ hx0] using this
    rw [← heq]
    exact y.2

/-- Helper: given `RU ≃+* Rm[U, U⁻¹]`, a finite separable intermediate field
`F₂ = RatFunc L₀ ⊆ RatFunc Ω` (`Ω = AlgebraicClosure (FractionRing Rm)`), and the integral closure
`B₂ = integralClosure RU F₂` contained inside `Ω[U, U⁻¹]`, we obtain a ring isomorphism
`LaurentPolynomial (integralClosure Rm L₀) ≃ₐ[RU] B₂`. -/
private noncomputable def laurentEquivIntegralClosure
    {Rm RU : Type u} [CommRing Rm] [IsDomain Rm] [CommRing RU]
    (eRU : RU ≃+* LaurentPolynomial Rm)
    [Algebra (RatFunc (FractionRing Rm)) (RatFunc (AlgebraicClosure (FractionRing Rm)))]
    (F₂ : IntermediateField (RatFunc (FractionRing Rm))
      (RatFunc (AlgebraicClosure (FractionRing Rm))))
    [Algebra RU F₂]
    (L₀ : IntermediateField (FractionRing Rm) (AlgebraicClosure (FractionRing Rm)))
    (hF₂_eq_L₀ : (F₂ : Set (RatFunc (AlgebraicClosure (FractionRing Rm)))) =
      Set.range (ratFuncMapRingHom L₀.val.toRingHom))
    (hRU_F₂ : ∀ r : RU, (algebraMap RU F₂ r : RatFunc (AlgebraicClosure (FractionRing Rm))) =
      ratFuncMapRingHom (algebraMap (FractionRing Rm) (AlgebraicClosure (FractionRing Rm)))
        (laurentToRatFunc (FractionRing Rm)
          (laurentMapRingHom (algebraMap Rm (FractionRing Rm)) (eRU r))))
    (hB₂_in_laurent : ∀ b : integralClosure RU F₂,
      ∃ g : LaurentPolynomial (AlgebraicClosure (FractionRing Rm)),
        laurentToRatFunc (AlgebraicClosure (FractionRing Rm)) g =
          (b.1 : RatFunc (AlgebraicClosure (FractionRing Rm)))) :
    let Em := FractionRing Rm
    let _ : Algebra Rm L₀ := ((algebraMap Em L₀).comp (algebraMap Rm Em)).toAlgebra
    let A₂ := integralClosure Rm L₀
    let _ : Algebra RU (LaurentPolynomial A₂) :=
      ((laurentMapRingHom (algebraMap Rm A₂)).comp eRU.toRingHom).toAlgebra
    LaurentPolynomial A₂ ≃ₐ[RU] integralClosure RU F₂ := by
  classical
  let Em := FractionRing Rm
  let Ω := AlgebraicClosure Em
  let toΩ : Rm →+* Ω := (algebraMap Em Ω).comp (algebraMap Rm Em)
  have htoΩ_eq : toΩ = algebraMap Rm Ω := by
    apply RingHom.ext; intro r; exact (IsScalarTower.algebraMap_apply Rm Em Ω r).symm
  let _ : Algebra (LaurentPolynomial Ω) (RatFunc Ω) := (laurentToRatFunc Ω).toRingHom.toAlgebra
  have : IsFractionRing (LaurentPolynomial Ω) (RatFunc Ω) := isFractionRing_laurentToRatFunc Ω
  let _ : Algebra Rm L₀ := ((algebraMap Em L₀).comp (algebraMap Rm Em)).toAlgebra
  have : IsScalarTower Rm Em L₀ := .of_algebraMap_eq fun _ ↦ rfl
  let A₂ := integralClosure Rm L₀
  let B₂ := integralClosure RU F₂
  let _ : Algebra RU (LaurentPolynomial A₂) :=
    ((laurentMapRingHom (algebraMap Rm A₂)).comp eRU.toRingHom).toAlgebra
  let toΩ_A₂ : A₂ →+* Ω := L₀.val.toRingHom.comp (Subalgebra.val A₂).toRingHom
  let toB₂_fun : LaurentPolynomial A₂ →+* RatFunc Ω :=
    (laurentToRatFunc Ω).toRingHom.comp (laurentMapRingHom toΩ_A₂)
  have hmem : ∀ p : LaurentPolynomial A₂, toB₂_fun p ∈ (F₂ : Set (RatFunc Ω)) := fun p ↦ by
    rw [hF₂_eq_L₀]
    refine ⟨laurentToRatFunc L₀ (laurentMapRingHom (Subalgebra.val A₂).toRingHom p), ?_⟩
    change ratFuncMapRingHom L₀.val.toRingHom
      (laurentToRatFunc L₀ (laurentMapRingHom (Subalgebra.val A₂).toRingHom p)) =
      laurentToRatFunc Ω (laurentMapRingHom toΩ_A₂ p)
    rw [ratFuncMapRingHom_laurent, laurentMapRingHom_comp_apply]
  have hint : ∀ p : LaurentPolynomial A₂, _root_.IsIntegral RU (⟨toB₂_fun p, hmem p⟩ : F₂) := by
    intro p
    induction p using LaurentPolynomial.induction_on' with
    | add x y ihx ihy =>
      have hadd : (⟨toB₂_fun (x + y), hmem (x + y)⟩ : F₂) =
          ⟨toB₂_fun x, hmem x⟩ + ⟨toB₂_fun y, hmem y⟩ := Subtype.ext (map_add toB₂_fun x y)
      rw [hadd]; exact ihx.add ihy
    | C_mul_T k a =>
      have hmul : (⟨toB₂_fun (LaurentPolynomial.C a * LaurentPolynomial.T k), hmem _⟩ : F₂) =
          ⟨toB₂_fun (LaurentPolynomial.C a), hmem _⟩ *
          algebraMap RU F₂ (eRU.symm (LaurentPolynomial.T k)) := by
        apply Subtype.ext
        change toB₂_fun (LaurentPolynomial.C a * LaurentPolynomial.T k) =
          toB₂_fun (LaurentPolynomial.C a) *
          (algebraMap RU F₂ (eRU.symm (LaurentPolynomial.T k)) : RatFunc Ω)
        rw [hRU_F₂, map_mul, eRU.apply_symm_apply, ratFuncMapRingHom_laurent,
          laurentMapRingHom_T, laurentMapRingHom_T]
        congr 1
        change laurentToRatFunc Ω (laurentMapRingHom toΩ_A₂ (LaurentPolynomial.T k)) = _
        rw [laurentMapRingHom_T]
      rw [hmul]
      refine IsIntegral.mul ?_ isIntegral_algebraMap
      obtain ⟨P, hPmon, hPeval⟩ := a.2
      let RmToRU : Rm →+* RU := eRU.symm.toRingHom.comp LaurentPolynomial.C
      refine ⟨P.map RmToRU, hPmon.map _, ?_⟩
      apply Subtype.ext
      rw [show (0 : F₂).1 = 0 from rfl]
      have hC : F₂.val.toRingHom ⟨toB₂_fun (LaurentPolynomial.C a), hmem (LaurentPolynomial.C a)⟩ =
          RatFunc.C (a.1 : Ω) := by
        change laurentToRatFunc Ω (laurentMapRingHom toΩ_A₂ (LaurentPolynomial.C a)) = _
        rw [laurentMapRingHom_C, ← Polynomial.toLaurent_C, laurentToRatFunc_toLaurent]; rfl
      rw [Polynomial.eval₂_map]
      have hhom := Polynomial.hom_eval₂ P (algebraMap Rm L₀)
        ((RatFunc.C : Ω →+* RatFunc Ω).comp L₀.val.toRingHom) a.1
      have hpe : Polynomial.eval₂ (algebraMap Rm L₀) a.1 P = 0 := hPeval
      rw [hpe, map_zero] at hhom
      have heq_f : (F₂.val.toRingHom.comp ((algebraMap RU F₂).comp RmToRU)) =
          ((RatFunc.C : Ω →+* RatFunc Ω).comp L₀.val.toRingHom).comp (algebraMap Rm L₀) := by
        ext r
        change (algebraMap RU F₂ (eRU.symm (LaurentPolynomial.C r)) : RatFunc Ω) =
          RatFunc.C (toΩ r)
        rw [hRU_F₂, eRU.apply_symm_apply, ratFuncMapRingHom_laurent, laurentMapRingHom_comp_apply]
        change laurentToRatFunc Ω (laurentMapRingHom toΩ (LaurentPolynomial.C r)) = _
        rw [laurentMapRingHom_C, ← Polynomial.toLaurent_C, laurentToRatFunc_toLaurent]; rfl
      have h2 := Polynomial.hom_eval₂ P ((algebraMap RU F₂).comp RmToRU)
        F₂.val.toRingHom ⟨toB₂_fun (LaurentPolynomial.C a), hmem (LaurentPolynomial.C a)⟩
      rw [heq_f, hC] at h2
      exact h2.trans hhom.symm
  let toB₂ : LaurentPolynomial A₂ →ₐ[RU] B₂ :=
    { toFun := fun p ↦ ⟨⟨toB₂_fun p, hmem p⟩, hint p⟩
      map_one' := Subtype.ext (Subtype.ext (map_one toB₂_fun))
      map_mul' := fun x y ↦ Subtype.ext (Subtype.ext (map_mul toB₂_fun x y))
      map_zero' := Subtype.ext (Subtype.ext (map_zero toB₂_fun))
      map_add' := fun x y ↦ Subtype.ext (Subtype.ext (map_add toB₂_fun x y))
      commutes' := fun r ↦ Subtype.ext (Subtype.ext (by
        change laurentToRatFunc Ω (laurentMapRingHom toΩ_A₂
            (laurentMapRingHom (algebraMap Rm A₂) (eRU r))) =
          (algebraMap RU F₂ r : RatFunc Ω)
        rw [hRU_F₂, ratFuncMapRingHom_laurent, laurentMapRingHom_comp_apply,
          laurentMapRingHom_comp_apply]
        rfl)) }
  have htoB₂_bij : Function.Bijective toB₂ := by
    refine ⟨fun x y hxy ↦ ?_, fun b ↦ ?_⟩
    · have h1 : toB₂_fun x = toB₂_fun y := congrArg (fun z : B₂ ↦ (z.1 : RatFunc Ω)) hxy
      have hinj1 : Function.Injective (laurentToRatFunc Ω) :=
        IsFractionRing.injective (LaurentPolynomial Ω) (RatFunc Ω)
      have hinj2 : Function.Injective toΩ_A₂ := L₀.val.injective.comp Subtype.val_injective
      exact laurentMapRingHom_injective hinj2 (hinj1 h1)
    · obtain ⟨g, hg⟩ := hB₂_in_laurent b
      have hb_range : (b.1 : RatFunc Ω) ∈ Set.range (ratFuncMapRingHom L₀.val.toRingHom) := by
        rw [← hF₂_eq_L₀]; exact b.1.2
      have hg_L₀ : ∀ k : ℤ, g.coeff k ∈ L₀ := fun k ↦
        coeff_mem_of_laurentToRatFunc_mem_ratFunc L₀ g (by rw [hg]; exact hb_range) k
      have hg_int : let _ : Algebra (LaurentPolynomial Rm) (LaurentPolynomial Ω) :=
          (laurentMapRingHom (algebraMap Rm Ω)).toAlgebra
          _root_.IsIntegral (LaurentPolynomial Rm) g := by
        obtain ⟨P, hPmon, hPeval⟩ := b.2
        let _ : Algebra (LaurentPolynomial Rm) (LaurentPolynomial Ω) :=
          (laurentMapRingHom (algebraMap Rm Ω)).toAlgebra
        refine ⟨P.map eRU.toRingHom, hPmon.map _, ?_⟩
        apply IsFractionRing.injective (LaurentPolynomial Ω) (RatFunc Ω)
        rw [map_zero, Polynomial.eval₂_map]
        have hhom := Polynomial.hom_eval₂ P
          ((algebraMap (LaurentPolynomial Rm) (LaurentPolynomial Ω)).comp eRU.toRingHom)
          (laurentToRatFunc Ω).toRingHom g
        have hcomp : ((laurentToRatFunc Ω).toRingHom.comp
            ((algebraMap (LaurentPolynomial Rm) (LaurentPolynomial Ω)).comp eRU.toRingHom)) =
            F₂.val.toRingHom.comp (algebraMap RU F₂) := by
          ext r
          change laurentToRatFunc Ω (laurentMapRingHom (algebraMap Rm Ω) (eRU r)) =
            (algebraMap RU F₂ r : RatFunc Ω)
          rw [hRU_F₂, ← htoΩ_eq, ratFuncMapRingHom_laurent, laurentMapRingHom_comp_apply]
        have hg' : (laurentToRatFunc Ω).toRingHom g = b.1.1 := hg
        rw [hcomp, hg'] at hhom
        have h2 := Polynomial.hom_eval₂ P (algebraMap RU F₂) F₂.val.toRingHom b.1
        rw [hPeval, map_zero] at h2
        exact hhom.trans h2.symm
      have hg_A₂ : ∀ k : ℤ, _root_.IsIntegral Rm (⟨g.coeff k, hg_L₀ k⟩ : L₀) := fun k ↦ by
        obtain ⟨P, hPmon, hPeval⟩ := isIntegral_coeff_of_isIntegral_laurent g hg_int k
        refine ⟨P, hPmon, ?_⟩
        apply L₀.val.injective
        rw [map_zero]
        have hhom := Polynomial.hom_eval₂ P (algebraMap Rm L₀) L₀.val.toRingHom
          ⟨g.coeff k, hg_L₀ k⟩
        have heq_map : L₀.val.toRingHom.comp (algebraMap Rm L₀) = algebraMap Rm Ω := by
          ext r
          change (algebraMap Em Ω) (algebraMap Rm Em r) = algebraMap Rm Ω r
          exact (IsScalarTower.algebraMap_apply Rm Em Ω r).symm
        rw [heq_map] at hhom
        exact hhom.trans hPeval
      let coeffA₂ : ℤ → A₂ := fun j ↦ ⟨⟨g.coeff j, hg_L₀ j⟩, hg_A₂ j⟩
      let p : LaurentPolynomial A₂ :=
        ∑ k ∈ (AddMonoidAlgebra.coeffEquiv g).support, AddMonoidAlgebra.single k (coeffA₂ k)
      refine ⟨p, Subtype.ext (Subtype.ext ?_)⟩
      change laurentToRatFunc Ω (laurentMapRingHom toΩ_A₂ p) = b.1.1
      rw [← hg]
      congr 1
      ext k
      rw [laurentMapRingHom_coeff]
      have hsum_coeff : ∀ s : Finset ℤ,
          (∑ j ∈ s, AddMonoidAlgebra.single j (coeffA₂ j)).coeff k =
            if k ∈ s then coeffA₂ k else 0 := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
            AddMonoidAlgebra.coeff_single]
          by_cases hka : a = k
          · subst hka; simp [ha]
          · simp [Ne.symm hka]
      change toΩ_A₂ ((∑ j ∈ (AddMonoidAlgebra.coeffEquiv g).support,
        AddMonoidAlgebra.single j (coeffA₂ j)).coeff k) = g.coeff k
      rw [hsum_coeff]
      split_ifs with hk
      · rfl
      · rw [map_zero]
        have hk0 : (AddMonoidAlgebra.coeffEquiv g) k = 0 :=
          Finsupp.notMem_support_iff.mp hk
        exact hk0.symm
  exact AlgEquiv.ofBijective toB₂ htoB₂_bij

/-- Helper for the inductive step: given a finite étale `B₀` over `R_m[T, T⁻¹]` whose base change
to `Ω[T, T⁻¹]` admits a section `φΩ` over a tame power map `powRm : R_m[T, T⁻¹] → R_m[U, U⁻¹]`,
we take the base change along an opaque copy `RU ≃+* R_m[U, U⁻¹]` (avoiding any
`Algebra (LaurentPolynomial Rm) (LaurentPolynomial Rm)` typeclass diamond), cut out the clopen
normal domain component `B₂ ⊆ Ω[U, U⁻¹]`, descend its function field via
`exists_constant_subextension_of_separable_ratFunc`, and split `B₂ ≃ₐ A₂[U, U⁻¹]` for a surjective
curve-tested tame finite étale covering `Spec A₂ ⟶ Spec R_m` lifting to `Spec B₀`. -/
private theorem exists_split_base_cover_of_laurent_pow_section
    {Rm B₀ RU : Type u} [CommRing Rm] [IsDomain Rm] [IsIntegrallyClosed Rm]
    [CommRing B₀] [Algebra (LaurentPolynomial Rm) B₀]
    [Module.Finite (LaurentPolynomial Rm) B₀] [Algebra.Etale (LaurentPolynomial Rm) B₀]
    [CommRing RU] [Algebra (LaurentPolynomial Rm) RU]
    (eRU : RU ≃+* LaurentPolynomial Rm)
    (powRm : LaurentPolynomial Rm →+* LaurentPolynomial Rm)
    (heRU_alg : ∀ p, eRU (algebraMap (LaurentPolynomial Rm) RU p) = powRm p)
    (hB₀_tame : IsTameFiniteEtaleCover
      (Spec.map (CommRingCat.ofHom (algebraMap (LaurentPolynomial Rm) B₀))))
    (φΩ : B₀ →+* LaurentPolynomial (AlgebraicClosure (FractionRing Rm)))
    (hφΩ_comm : φΩ.comp (algebraMap (LaurentPolynomial Rm) B₀) =
      (laurentMapRingHom ((algebraMap (FractionRing Rm) (AlgebraicClosure (FractionRing Rm))).comp
        (algebraMap Rm (FractionRing Rm)))).comp powRm) :
    ∃ (A₂ : Type u) (_ : CommRing A₂) (_ : Algebra Rm A₂),
      IsTameFiniteEtaleCover (Spec.map (CommRingCat.ofHom (algebraMap Rm A₂))) ∧
      Surjective (Spec.map (CommRingCat.ofHom (algebraMap Rm A₂))) ∧
      ∃ (lift : Spec (.of (LaurentPolynomial A₂)) ⟶ Spec (.of B₀)),
        lift ≫ Spec.map (CommRingCat.ofHom (algebraMap (LaurentPolynomial Rm) B₀)) =
          Spec.map (CommRingCat.ofHom ((laurentMapRingHom (algebraMap Rm A₂)).comp powRm)) := by
  classical
  let Em := FractionRing Rm
  let Ω := AlgebraicClosure Em
  let toΩ : Rm →+* Ω := (algebraMap Em Ω).comp (algebraMap Rm Em)
  let baseToΩ : LaurentPolynomial Rm →+* LaurentPolynomial Ω := laurentMapRingHom toΩ
  have : IsDomain (LaurentPolynomial Rm) := isDomain_laurentPolynomial
  have : IsIntegrallyClosed (LaurentPolynomial Rm) := isIntegrallyClosed_laurentPolynomial
  have : IsDomain RU := eRU.toMulEquiv.isDomain (LaurentPolynomial Rm)
  -- `RU ⊗[LaurentPolynomial Rm] B₀` has zero diamond since `RU` is an opaque type parameter.
  let B₁ := RU ⊗[LaurentPolynomial Rm] B₀
  let fB₀ : Spec (.of B₀) ⟶ Spec (.of (LaurentPolynomial Rm)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (LaurentPolynomial Rm) B₀))
  let fRU : Spec (.of RU) ⟶ Spec (.of (LaurentPolynomial Rm)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (LaurentPolynomial Rm) RU))
  let pbIso₁ : Limits.pullback fB₀ fRU ≅ Spec (.of B₁) :=
    (Limits.pullbackSymmetry fB₀ fRU) ≪≫ pullbackSpecIso (LaurentPolynomial Rm) RU B₀
  have hpb₁_fst : pbIso₁.inv ≫ Limits.pullback.snd fB₀ fRU =
      Spec.map (CommRingCat.ofHom (algebraMap RU B₁)) := by
    simp only [pbIso₁, Iso.trans_inv, Category.assoc, pullbackSymmetry_inv_comp_snd]
    dsimp only [fRU, fB₀]
    rw [pullbackSpecIso_inv_fst]
  have hB₁_tame : IsTameFiniteEtaleCover (Spec.map (CommRingCat.ofHom (algebraMap RU B₁))) := by
    rw [← hpb₁_fst]
    exact (isTameFiniteEtaleCover_comp_iso_iff pbIso₁.symm _).mpr (hB₀_tame.baseChange fRU)
  -- Map `B₁ →ₐ[RU] LaurentPolynomial Ω` and lift to `RatFunc Em ⊗[RU] B₁ →ₐ RatFunc Ω`.
  let baseToΩ_RU : RU →+* LaurentPolynomial Ω := baseToΩ.comp eRU.toRingHom
  let _ : Algebra RU (LaurentPolynomial Ω) := baseToΩ_RU.toAlgebra
  let _ : Algebra (LaurentPolynomial Rm) (LaurentPolynomial Ω) :=
    (baseToΩ.comp powRm).toAlgebra
  have : IsScalarTower (LaurentPolynomial Rm) RU (LaurentPolynomial Ω) :=
    .of_algebraMap_eq fun p ↦ by
      change baseToΩ (powRm p) = baseToΩ (eRU (algebraMap (LaurentPolynomial Rm) RU p))
      rw [heRU_alg p]
  let ψ_left : RU →ₐ[LaurentPolynomial Rm] LaurentPolynomial Ω :=
    { toRingHom := baseToΩ_RU
      commutes' := fun p ↦ by
        change baseToΩ (eRU (algebraMap (LaurentPolynomial Rm) RU p)) = baseToΩ (powRm p)
        rw [heRU_alg p] }
  let ψ_right : B₀ →ₐ[LaurentPolynomial Rm] LaurentPolynomial Ω :=
    { φΩ with
      commutes' := fun p ↦ RingHom.congr_fun hφΩ_comm p }
  let ψ_base : B₁ →ₐ[LaurentPolynomial Rm] LaurentPolynomial Ω :=
    Algebra.TensorProduct.lift ψ_left ψ_right (fun _ _ ↦ Commute.all _ _)
  let ψ : B₁ →ₐ[RU] LaurentPolynomial Ω :=
    { ψ_base.toRingHom with
      commutes' := fun r ↦ by
        have htmul := Algebra.TensorProduct.lift_tmul ψ_left ψ_right
          (fun _ _ ↦ Commute.all _ _) r (1 : B₀)
        change ψ_base (r ⊗ₜ[LaurentPolynomial Rm] 1) = baseToΩ_RU r
        change Algebra.TensorProduct.lift ψ_left ψ_right (fun _ _ ↦ Commute.all _ _)
          (r ⊗ₜ[LaurentPolynomial Rm] 1) = ψ_left r
        rw [htmul, map_one, mul_one] }
  let toRatEm_L : LaurentPolynomial Rm →+* RatFunc Em :=
    (laurentToRatFunc Em).toRingHom.comp (laurentMapRingHom (algebraMap Rm Em))
  let toRatEm : RU →+* RatFunc Em := toRatEm_L.comp eRU.toRingHom
  let _ : Algebra (LaurentPolynomial Em) (RatFunc Em) := (laurentToRatFunc Em).toRingHom.toAlgebra
  have : IsFractionRing (LaurentPolynomial Em) (RatFunc Em) := isFractionRing_laurentToRatFunc Em
  have htoRatEm_L_inj : Function.Injective toRatEm_L :=
    (IsFractionRing.injective (LaurentPolynomial Em) (RatFunc Em)).comp
      (laurentMapRingHom_injective (IsFractionRing.injective Rm Em))
  have htoRatEm_inj : Function.Injective toRatEm := htoRatEm_L_inj.comp eRU.injective
  let _ : Algebra RU (RatFunc Em) := toRatEm.toAlgebra
  have hfrac_RU : IsFractionRing RU (RatFunc Em) := by
    refine ⟨fun x ↦ isUnit_iff_ne_zero.mpr
        ((map_ne_zero_iff toRatEm htoRatEm_inj).mpr (nonZeroDivisors.ne_zero x.2)),
      fun z ↦ ?_, fun {x y} hxy ↦ ⟨1, by simp [htoRatEm_inj hxy]⟩⟩
    let _ : Algebra (LaurentPolynomial Rm) (RatFunc Em) := toRatEm_L.toAlgebra
    have : IsFractionRing (LaurentPolynomial Rm) (RatFunc Em) :=
      isFractionRing_laurent_ratFunc (Rm := Rm)
    obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (LaurentPolynomial Rm)) z
    refine ⟨⟨eRU.symm a, ⟨eRU.symm b, mem_nonZeroDivisors_of_ne_zero (fun h0 ↦
      nonZeroDivisors.ne_zero hb (eRU.symm.injective (h0.trans (map_zero _).symm)))⟩⟩, ?_⟩
    change z * toRatEm_L (eRU (eRU.symm b)) = toRatEm_L (eRU (eRU.symm a))
    rw [eRU.apply_symm_apply, eRU.apply_symm_apply]
    exact hab
  have hIC_RU_in : IsIntegrallyClosedIn RU (RatFunc Em) := by
    rw [isIntegrallyClosedIn_iff]
    refine ⟨htoRatEm_inj, fun {x} hx ↦ ?_⟩
    let _ : Algebra (LaurentPolynomial Rm) (RatFunc Em) := toRatEm_L.toAlgebra
    have hfrac_L : IsFractionRing (LaurentPolynomial Rm) (RatFunc Em) :=
      isFractionRing_laurent_ratFunc (Rm := Rm)
    have hIC_L : IsIntegrallyClosedIn (LaurentPolynomial Rm) (RatFunc Em) :=
      (isIntegrallyClosed_iff_isIntegrallyClosedIn (RatFunc Em)).mp ‹_›
    have hx_L : _root_.IsIntegral (LaurentPolynomial Rm) x := by
      obtain ⟨P, hPmon, hPeval⟩ := hx
      refine ⟨P.map eRU.toRingHom, hPmon.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hPeval
    obtain ⟨r, hr⟩ := (isIntegrallyClosedIn_iff.mp hIC_L).2 hx_L
    refine ⟨eRU.symm r, ?_⟩
    change toRatEm_L (eRU (eRU.symm r)) = x
    rw [eRU.apply_symm_apply]
    exact hr
  let _ : Algebra (LaurentPolynomial Ω) (RatFunc Ω) := (laurentToRatFunc Ω).toRingHom.toAlgebra
  have : IsFractionRing (LaurentPolynomial Ω) (RatFunc Ω) := isFractionRing_laurentToRatFunc Ω
  let _ : Algebra (RatFunc Em) (RatFunc Ω) := (ratFuncMapRingHom (algebraMap Em Ω)).toAlgebra
  let _ : Algebra RU (RatFunc Ω) := ((laurentToRatFunc Ω).toRingHom.comp baseToΩ_RU).toAlgebra
  have : IsScalarTower RU (RatFunc Em) (RatFunc Ω) := .of_algebraMap_eq fun r ↦ by
    change laurentToRatFunc Ω (laurentMapRingHom toΩ (eRU r)) =
      ratFuncMapRingHom (algebraMap Em Ω)
        (laurentToRatFunc Em (laurentMapRingHom (algebraMap Rm Em) (eRU r)))
    rw [ratFuncMapRingHom_laurent, laurentMapRingHom_comp_apply]
  let ψ_RF : B₁ →ₐ[RU] RatFunc Ω :=
    { (laurentToRatFunc Ω).toRingHom.comp ψ.toRingHom with
      commutes' := fun r ↦ by
        change laurentToRatFunc Ω (ψ (algebraMap RU B₁ r)) = laurentToRatFunc Ω (baseToΩ_RU r)
        rw [ψ.commutes]; rfl }
  let χ : RatFunc Em ⊗[RU] B₁ →ₐ[RatFunc Em] RatFunc Ω :=
    Algebra.TensorProduct.lift (Algebra.ofId (RatFunc Em) (RatFunc Ω)) ψ_RF
      (fun _ _ ↦ mul_comm _ _)
  have hχ_range_fin : Module.Finite (RatFunc Em) χ.range :=
    Module.Finite.of_surjective χ.rangeRestrict.toLinearMap χ.rangeRestrict_surjective
  let F₂ : IntermediateField (RatFunc Em) (RatFunc Ω) :=
    { χ.range with
      inv_mem' := fun {x} hx ↦ inv_mem_of_finite_subalgebra χ.range hx }
  have hχ_surj : Function.Surjective (χ.codRestrict F₂.toSubalgebra fun z ↦ ⟨z, rfl⟩) := by
    rintro ⟨_, ⟨z, rfl⟩⟩; exact ⟨z, rfl⟩
  let χ₂ : RatFunc Em ⊗[RU] B₁ →ₐ[RatFunc Em] F₂ :=
    χ.codRestrict F₂.toSubalgebra fun z ↦ ⟨z, rfl⟩
  have hF₂_fd : FiniteDimensional (RatFunc Em) F₂ :=
    Module.Finite.of_surjective χ₂.toLinearMap hχ_surj
  have : Algebra.FormallyEtale (RatFunc Em) (RatFunc Em ⊗[RU] B₁) := inferInstance
  have : Algebra.EssFiniteType (RatFunc Em) (RatFunc Em ⊗[RU] B₁) := inferInstance
  have hF₂_sep : Algebra.IsSeparable (RatFunc Em) F₂ := by
    have : Algebra.FormallyUnramified (RatFunc Em) F₂ :=
      Algebra.FormallyUnramified.of_surjective χ₂ hχ_surj
    exact (Algebra.FormallyUnramified.iff_isSeparable (RatFunc Em) F₂).mp ‹_›
  -- `B₂ := integralClosure RU F₂` is a clopen idempotent factor of `B₁`, hence
  -- `Spec B₂ ⟶ Spec RU` is a surjective tame finite étale covering AND `B₂ ⊆ Ω[U, U⁻¹]`.
  let _ : Algebra RU F₂ :=
    ((algebraMap (RatFunc Em) F₂).comp (algebraMap RU (RatFunc Em))).toAlgebra
  have : IsScalarTower RU (RatFunc Em) F₂ := .of_algebraMap_eq fun _ ↦ rfl
  let B₂ := integralClosure RU F₂
  have hB₂_et : Algebra.Etale RU B₂ := AlgHom.etale_integralClosure_of_surjective χ₂ hχ_surj
  let ψ_B₁ : B₁ →ₐ[RU] F₂ := (χ₂.restrictScalars RU).comp Algebra.TensorProduct.includeRight
  have hB₂_eq_range : B₂ = ψ_B₁.range :=
    AlgHom.integralClosure_eq_range_of_surjective χ₂ hχ_surj
  let qB₁ : B₁ →ₐ[RU] B₂ :=
    (Subalgebra.equivOfEq _ _ hB₂_eq_range.symm).toAlgHom.comp ψ_B₁.rangeRestrict
  have hqB₁_surj : Function.Surjective qB₁ :=
    (Subalgebra.equivOfEq _ _ hB₂_eq_range.symm).surjective.comp ψ_B₁.rangeRestrict_surjective
  have hB₂_fin : Module.Finite RU B₂ := Module.Finite.of_surjective qB₁.toLinearMap hqB₁_surj
  have hB₂_in_laurent : ∀ b : B₂, ∃ g : LaurentPolynomial Ω,
      laurentToRatFunc Ω g = (b.1 : RatFunc Ω) := fun b ↦ by
    obtain ⟨y, hy⟩ := hqB₁_surj b
    refine ⟨ψ y, ?_⟩
    have h1 : (qB₁ y : F₂).1 = χ (1 ⊗ₜ[RU] y) := rfl
    rw [hy] at h1
    rw [h1]
    change laurentToRatFunc Ω (ψ y) = algebraMap (RatFunc Em) (RatFunc Ω) 1 * ψ_RF y
    rw [map_one, one_mul]; rfl
  -- Constant-field descent `F₂ = RatFunc L₀` (`L₀ / Em` finite separable inside `Ω`).
  obtain ⟨L₀, hL₀_fd, hL₀_sep, hF₂_eq_L₀⟩ :=
    exists_constant_subextension_of_separable_ratFunc Em F₂ hF₂_fd hF₂_sep
  let _ : Algebra Rm L₀ := ((algebraMap Em L₀).comp (algebraMap Rm Em)).toAlgebra
  have : IsScalarTower Rm Em L₀ := .of_algebraMap_eq fun _ ↦ rfl
  let A₂ := integralClosure Rm L₀
  let _ : Algebra RU (LaurentPolynomial A₂) :=
    ((laurentMapRingHom (algebraMap Rm A₂)).comp eRU.toRingHom).toAlgebra
  let eB₂ : LaurentPolynomial A₂ ≃ₐ[RU] B₂ :=
    laurentEquivIntegralClosure eRU F₂ L₀ hF₂_eq_L₀ (fun _ ↦ rfl) hB₂_in_laurent
  -- Show `Spec B₂ ⟶ Spec RU` is tame finite étale and surjective.
  have hB₂_tame_surj :
      IsTameFiniteEtaleCover (Spec.map (CommRingCat.ofHom (algebraMap RU B₂))) ∧
      Surjective (Spec.map (CommRingCat.ofHom (algebraMap RU B₂))) := by
    have hker_idem : ∃ e : B₁, IsIdempotentElem e ∧ RingHom.ker qB₁.toRingHom = Ideal.span {e} := by
      have hinj : Function.Injective
          (Algebra.TensorProduct.includeRight : B₁ →ₐ[RU] RatFunc Em ⊗[RU] B₁) :=
        Algebra.TensorProduct.includeRight_injective (isIntegrallyClosedIn_iff.mp hIC_RU_in).1
      obtain ⟨e₀, he₀, hker⟩ :=
        IsSemisimpleRing.ideal_eq_span_idempotent (RingHom.ker χ₂)
      have heint : _root_.IsIntegral RU (1 - e₀) :=
        ⟨Polynomial.X ^ 2 - Polynomial.X,
          Polynomial.monic_X_pow_sub (Polynomial.degree_X_le.trans_lt (by norm_num)),
          by simp [pow_two, he₀.one_sub.eq]⟩
      obtain ⟨e, he⟩ := heint.exists_includeRight_eq
      have he' : IsIdempotentElem e :=
        isIdempotentElem_iff.mpr <| hinj <| by rw [map_mul, he, he₀.one_sub.eq]
      have h1e : Algebra.TensorProduct.includeRight (1 - e) = e₀ := by
        rw [map_sub, he, map_one, sub_sub_cancel]
      refine ⟨1 - e, he'.one_sub, ?_⟩
      ext x
      have hmem_iff : x ∈ RingHom.ker qB₁.toRingHom ↔ x ∈ RingHom.ker ψ_B₁.toRingHom := by
        simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, qB₁,
          AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Subalgebra.equivOfEq_apply, Subtype.ext_iff,
          ZeroMemClass.coe_zero]
        rfl
      rw [hmem_iff, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      change (χ₂.restrictScalars RU) (Algebra.TensorProduct.includeRight x) = 0 ↔
        x ∈ Ideal.span {1 - e}
      rw [AlgHom.restrictScalars_apply, ← RingHom.mem_ker, hker,
        Ideal.mem_span_singleton', Ideal.mem_span_singleton']
      constructor
      · rintro ⟨w, hw⟩
        refine ⟨x, hinj ?_⟩
        rw [map_mul, h1e, ← hw, mul_assoc, he₀.eq]
      · rintro ⟨w, rfl⟩
        exact ⟨Algebra.TensorProduct.includeRight w, by rw [← h1e, map_mul]⟩
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom qB₁.toRingHom)) :=
      (isOpenImmersion_SpecMap_iff_of_surjective (CommRingCat.ofHom qB₁.toRingHom) hqB₁_surj).mpr
        hker_idem
    have : IsFinite (Spec.map (CommRingCat.ofHom qB₁.toRingHom)) := by
      rw [IsFinite.SpecMap_iff]
      exact RingHom.Finite.of_surjective qB₁.toRingHom hqB₁_surj
    have hcomp_q : Spec.map (CommRingCat.ofHom qB₁.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap RU B₁)) =
        Spec.map (CommRingCat.ofHom (algebraMap RU B₂)) := by
      rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext
      intro r; exact qB₁.commutes r
    have htame₂ : IsTameFiniteEtaleCover (Spec.map (CommRingCat.ofHom (algebraMap RU B₂))) := by
      rw [← hcomp_q]
      exact isTameFiniteEtaleCover_comp_of_isOpenImmersion _ hB₁_tame
    have hsurj₂ : Surjective (Spec.map (CommRingCat.ofHom (algebraMap RU B₂))) := by
      have hinj : Function.Injective (algebraMap RU B₂) := fun a b hab ↦ by
        have h1 : algebraMap (RatFunc Em) F₂ (algebraMap RU (RatFunc Em) a) =
            algebraMap (RatFunc Em) F₂ (algebraMap RU (RatFunc Em) b) := by
          rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
          exact congrArg Subtype.val hab
        exact htoRatEm_inj ((algebraMap (RatFunc Em) F₂).injective h1)
      have : FaithfulSMul RU B₂ := (faithfulSMul_iff_algebraMap_injective RU B₂).mpr hinj
      exact ⟨Algebra.IsIntegral.comap_surjective RU B₂⟩
    exact ⟨htame₂, hsurj₂⟩
  let eB₂_spec : Spec (.of (LaurentPolynomial A₂)) ≅ Spec (.of B₂) :=
    Scheme.Spec.mapIso eB₂.symm.toRingEquiv.toCommRingCatIso.op
  let eRU_spec : Spec (.of (LaurentPolynomial Rm)) ≅ Spec (.of RU) :=
    Scheme.Spec.mapIso eRU.toCommRingCatIso.op
  have heB₂_comp : eB₂_spec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap RU B₂)) ≫ eRU_spec.inv =
      Spec.map (CommRingCat.ofHom (laurentMapRingHom (algebraMap Rm A₂))) := by
    have h1 : eB₂_spec.hom = Spec.map (CommRingCat.ofHom eB₂.symm.toRingHom) := rfl
    have h2 : eRU_spec.inv = Spec.map (CommRingCat.ofHom eRU.symm.toRingHom) := rfl
    rw [h1, h2, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext
    intro p
    have hcomm := eB₂.symm.commutes (eRU.symm p)
    change eB₂.symm (algebraMap RU B₂ (eRU.symm p)) =
      laurentMapRingHom (algebraMap Rm A₂) (eRU (eRU.symm p)) at hcomm
    rw [eRU.apply_symm_apply] at hcomm
    exact hcomm
  have hB₂_tame_L : IsTameFiniteEtaleCover
      (Spec.map (CommRingCat.ofHom (algebraMap RU B₂)) ≫ eRU_spec.inv) := by
    have hpb := hB₂_tame_surj.1.baseChange eRU_spec.hom
    let isoB₂ : Spec (.of B₂) ≅
        Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap RU B₂))) eRU_spec.hom :=
      { hom := Limits.pullback.lift (𝟙 _)
          (Spec.map (CommRingCat.ofHom (algebraMap RU B₂)) ≫ eRU_spec.inv) (by simp)
        inv := Limits.pullback.fst _ _
        hom_inv_id := Limits.pullback.lift_fst _ _ _
        inv_hom_id := Limits.pullback.hom_ext (by simp) (by
          simp only [Category.assoc, Limits.pullback.lift_snd, Category.id_comp]
          rw [← Category.assoc, Limits.pullback.condition, Category.assoc, eRU_spec.hom_inv_id,
            Category.comp_id]) }
    have h1 : isoB₂.hom ≫ Limits.pullback.snd _ _ =
        Spec.map (CommRingCat.ofHom (algebraMap RU B₂)) ≫ eRU_spec.inv :=
      Limits.pullback.lift_snd _ _ _
    rw [← h1]
    exact (isTameFiniteEtaleCover_comp_iso_iff isoB₂ _).mpr hpb
  have hLA₂_tame : IsTameFiniteEtaleCover
      (Spec.map (CommRingCat.ofHom (laurentMapRingHom (algebraMap Rm A₂)))) := by
    rw [← heB₂_comp]
    exact (isTameFiniteEtaleCover_comp_iso_iff eB₂_spec _).mpr hB₂_tame_L
  have hLA₂_surj : Surjective
      (Spec.map (CommRingCat.ofHom (laurentMapRingHom (algebraMap Rm A₂)))) := by
    rw [← heB₂_comp]
    have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap RU B₂))) := hB₂_tame_surj.2
    infer_instance
  obtain ⟨hA₂_tame, hA₂_surj⟩ := isTameFiniteEtaleCover_of_laurentMap hLA₂_tame hLA₂_surj
  let lift : Spec (.of (LaurentPolynomial A₂)) ⟶ Spec (.of B₀) :=
    eB₂_spec.hom ≫ Spec.map (CommRingCat.ofHom qB₁.toRingHom) ≫
      pbIso₁.inv ≫ Limits.pullback.fst fB₀ fRU
  refine ⟨A₂, inferInstance, inferInstance, hA₂_tame, hA₂_surj, lift, ?_⟩
  have h1 : lift ≫ fB₀ =
      eB₂_spec.hom ≫ Spec.map (CommRingCat.ofHom qB₁.toRingHom) ≫
        pbIso₁.inv ≫ Limits.pullback.snd fB₀ fRU ≫ fRU := by
    simp only [lift, Category.assoc, Limits.pullback.condition]
  rw [h1, ← Category.assoc pbIso₁.inv, hpb₁_fst]
  have h2 : Spec.map (CommRingCat.ofHom qB₁.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap RU B₁)) =
      Spec.map (CommRingCat.ofHom (algebraMap RU B₂)) := by
    rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext
    intro r; exact qB₁.commutes r
  have h3 : eB₂_spec.hom = Spec.map (CommRingCat.ofHom eB₂.symm.toRingHom) := rfl
  rw [← Category.assoc (Spec.map (CommRingCat.ofHom qB₁.toRingHom)), h2, h3,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  change eB₂.symm (algebraMap RU B₂ (algebraMap (LaurentPolynomial Rm) RU p)) =
    laurentMapRingHom (algebraMap Rm A₂) (powRm p)
  rw [eB₂.symm.commutes]
  change laurentMapRingHom (algebraMap Rm A₂) (eRU (algebraMap (LaurentPolynomial Rm) RU p)) = _
  rw [heRU_alg p]

/-- **Unconditional classification of tame finite étale coverings of `𝔾ₘⁿ`**: over an algebraically
closed field `K`, every nonempty surjective curve-tested tame finite étale covering
`f : Y ⟶ splitTorusScheme K n` admits a tame multi-power Kummer isogeny
`torusMultiPowIsogeny K e : splitTorusScheme K n ⟶ splitTorusScheme K n`
(`∀ i, IsTameIndex (ringChar K) (e i)`) and a morphism `s : splitTorusScheme K n ⟶ Y` such that
`s ≫ f = torusMultiPowIsogeny K e`. -/
theorem exists_torusMultiPowIsogeny_lift_of_isTameFiniteEtaleCover (K : Type u) [Field K]
    [IsAlgClosed K] : ∀ (n : ℕ) {Y : Scheme.{u}} {f : Y ⟶ splitTorusScheme K n}
      (_ : IsTameFiniteEtaleCover f) [Surjective f],
      ∃ (e : Fin n → ℕ) (_ : ∀ i, IsTameIndex (ringChar K) (e i))
        (s : splitTorusScheme K n ⟶ Y),
        s ≫ f = torusMultiPowIsogeny K e
  | 0, Y, f, hf, hsurj => by
    let e0 : splitTorusRing K 0 ≃ₐ[K] K := splitTorusRingZeroEquiv K
    let eSpec : Spec (.of K) ≅ splitTorusScheme K 0 :=
      Scheme.Spec.mapIso e0.toRingEquiv.toCommRingCatIso.op
    let fK : Y ⟶ Spec (.of K) := f ≫ eSpec.inv
    have hfK_tame : IsTameFiniteEtaleCover fK := by
      have : IsTameFiniteEtaleCover (Limits.pullback.snd f eSpec.hom) := hf.baseChange eSpec.hom
      let isoY : Y ≅ Limits.pullback f eSpec.hom :=
        { hom := Limits.pullback.lift (𝟙 Y) fK (by simp [fK])
          inv := Limits.pullback.fst f eSpec.hom
          hom_inv_id := Limits.pullback.lift_fst _ _ _
          inv_hom_id := Limits.pullback.hom_ext (by simp) (by
            simp only [Category.assoc, Limits.pullback.lift_snd, Category.id_comp, fK]
            rw [← Category.assoc, Limits.pullback.condition, Category.assoc, eSpec.hom_inv_id,
              Category.comp_id]) }
      have h1 : isoY.hom ≫ Limits.pullback.snd f eSpec.hom = fK := Limits.pullback.lift_snd _ _ _
      rw [← h1]
      exact (isTameFiniteEtaleCover_comp_iso_iff isoY _).mpr this
    have : Surjective fK := inferInstance
    obtain ⟨F, _, _, _, _, hfd, _, _, _, ι, hι_eq, _, _⟩ :=
      exists_normal_domain_factor_of_isTameFiniteEtaleCover hfK_tame
    have hK_bij : Function.Bijective (algebraMap K F) := by
      have : Algebra.IsIntegral K F := by
        let eFrac : K ≃ₐ[K] FractionRing K :=
          AlgEquiv.ofBijective (Algebra.ofId K (FractionRing K))
            ⟨IsFractionRing.injective K (FractionRing K), fun x ↦ by
              obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := K) x
              exact ⟨a / b, by simp⟩⟩
        have : FiniteDimensional K (FractionRing K) :=
          Module.Finite.of_surjective eFrac.toLinearMap eFrac.surjective
        have : FiniteDimensional K F := Module.Finite.trans (FractionRing K) F
        exact Algebra.IsIntegral.of_finite K F
      exact IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := F)
    have hIC_bij : Function.Bijective (algebraMap K (integralClosure K F)) := by
      refine ⟨fun a b hab ↦ hK_bij.1 (congrArg Subtype.val hab), fun ⟨y, _⟩ ↦ ?_⟩
      obtain ⟨c, rfl⟩ := hK_bij.2 y
      exact ⟨c, rfl⟩
    let eIC : K ≃+* integralClosure K F := RingEquiv.ofBijective _ hIC_bij
    let s : splitTorusScheme K 0 ⟶ Y :=
      eSpec.inv ≫ Spec.map (CommRingCat.ofHom eIC.symm.toRingHom) ≫ ι
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, s, ?_⟩
    have hs_fK : s ≫ fK = eSpec.inv := by
      simp only [s, Category.assoc, hι_eq, ← Spec.map_comp]
      have hid : CommRingCat.ofHom (algebraMap K (integralClosure K F)) ≫
          CommRingCat.ofHom eIC.symm.toRingHom = 𝟙 (CommRingCat.of K) := by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro c
        exact eIC.symm_apply_apply c
      rw [hid, Spec.map_id, Category.comp_id]
    have hsf : s ≫ f = 𝟙 (splitTorusScheme K 0) := by
      have h1 := congrArg (· ≫ eSpec.hom) hs_fK
      simp only [fK, Category.assoc, eSpec.inv_hom_id, Category.comp_id] at h1
      exact h1
    rw [hsf, torusMultiPowIsogeny_def]
    have h1 : torusMultiPowAlgHom K (Fin.elim0 : Fin 0 → ℕ) = AlgHom.id K (splitTorusRing K 0) :=
      splitTorusAlgHom_ext fun i ↦ Fin.elim0 i
    rw [h1]
    exact (Spec.map_id _).symm
  | m + 1, Y, f, hf, hsurj => by
    classical
    let Rm := splitTorusRing K m
    let eSucc : splitTorusRing K (m + 1) ≃ₐ[K] LaurentPolynomial Rm :=
      splitTorusRingSuccEquivLaurent K m
    have : IsDomain Rm := isDomain_splitTorusRing (R := K) m
    have : IsIntegrallyClosed Rm := isIntegrallyClosed_splitTorusRing (R := K) m
    have : IsDomain (LaurentPolynomial Rm) := isDomain_laurentPolynomial
    have : IsIntegrallyClosed (LaurentPolynomial Rm) := isIntegrallyClosed_laurentPolynomial
    let eSpec : Spec (.of (LaurentPolynomial Rm)) ≅ splitTorusScheme K (m + 1) :=
      Scheme.Spec.mapIso eSucc.toRingEquiv.toCommRingCatIso.op
    let fL : Y ⟶ Spec (.of (LaurentPolynomial Rm)) := f ≫ eSpec.inv
    have hfL_tame : IsTameFiniteEtaleCover fL := by
      have : IsTameFiniteEtaleCover (Limits.pullback.snd f eSpec.hom) := hf.baseChange eSpec.hom
      let isoY : Y ≅ Limits.pullback f eSpec.hom :=
        { hom := Limits.pullback.lift (𝟙 Y) fL (by simp [fL])
          inv := Limits.pullback.fst f eSpec.hom
          hom_inv_id := Limits.pullback.lift_fst _ _ _
          inv_hom_id := Limits.pullback.hom_ext (by simp) (by
            simp only [Category.assoc, Limits.pullback.lift_snd, Category.id_comp, fL]
            rw [← Category.assoc, Limits.pullback.condition, Category.assoc, eSpec.hom_inv_id,
              Category.comp_id]) }
      have h1 : isoY.hom ≫ Limits.pullback.snd f eSpec.hom = fL := Limits.pullback.lift_snd _ _ _
      rw [← h1]
      exact (isTameFiniteEtaleCover_comp_iso_iff isoY _).mpr this
    have : Surjective fL := inferInstance
    -- Step A: Extract a normal finite étale domain component `B₀ = integralClosure R_m[T, T⁻¹] F`.
    obtain ⟨F, _, _, _, _, _, _, hB₀_fin, hB₀_et, ι₀, hι₀_eq, hB₀_tame, hB₀_surj⟩ :=
      exists_normal_domain_factor_of_isTameFiniteEtaleCover hfL_tame
    let B₀ := integralClosure (LaurentPolynomial Rm) F
    -- Step B: Base-change `Spec B₀ ⟶ Spec R_m[T, T⁻¹]` to `Ω[T, T⁻¹]` where
    -- `Ω := AlgebraicClosure (FractionRing Rm)`.
    let Em := FractionRing Rm
    let Ω := AlgebraicClosure Em
    let toΩ : Rm →+* Ω := (algebraMap Em Ω).comp (algebraMap Rm Em)
    have htoΩ_inj : Function.Injective toΩ :=
      (algebraMap Em Ω).injective.comp (IsFractionRing.injective Rm Em)
    have htoΩ_eq : toΩ = algebraMap Rm Ω := by
      apply RingHom.ext
      intro r
      exact (IsScalarTower.algebraMap_apply Rm Em Ω r).symm
    let _ : Algebra K Ω := (toΩ.comp (algebraMap K Rm)).toAlgebra
    have hchar_eq : ringChar Ω = ringChar K := (Algebra.ringChar_eq K Ω).symm
    let baseToΩ : LaurentPolynomial Rm →+* LaurentPolynomial Ω := laurentMapRingHom toΩ
    let fΩ_base : Spec (.of (LaurentPolynomial Ω)) ⟶ Spec (.of (LaurentPolynomial Rm)) :=
      Spec.map (CommRingCat.ofHom baseToΩ)
    let fB₀ : Spec (.of B₀) ⟶ Spec (.of (LaurentPolynomial Rm)) :=
      Spec.map (CommRingCat.ofHom (algebraMap (LaurentPolynomial Rm) B₀))
    have hpbΩ_tame : IsTameFiniteEtaleCover (Limits.pullback.snd fB₀ fΩ_base) :=
      hB₀_tame.baseChange fΩ_base
    have : Surjective (Limits.pullback.snd fB₀ fΩ_base) := inferInstance
    obtain ⟨e_last, he_last_Ω, sΩ, hsΩ⟩ :=
      exists_laurentPow_lift_of_isTameFiniteEtaleCover Ω hpbΩ_tame
    have he_last : IsTameIndex (ringChar K) e_last := hchar_eq ▸ he_last_Ω
    let sΩ_B₀ : Spec (.of (LaurentPolynomial Ω)) ⟶ Spec (.of B₀) :=
      sΩ ≫ Limits.pullback.fst fB₀ fΩ_base
    let φΩ : B₀ →+* LaurentPolynomial Ω :=
      ((Scheme.ΓSpecIso (.of B₀)).inv ≫ sΩ_B₀.appTop ≫
        (Scheme.ΓSpecIso (.of (LaurentPolynomial Ω))).hom).hom
    let uT_Ω : (LaurentPolynomial Ω)ˣ :=
      Units.mkOfMulEqOne (LaurentPolynomial.T (e_last : ℤ)) (LaurentPolynomial.T (-(e_last : ℤ)))
        (by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero])
    let powΩ : LaurentPolynomial Ω →ₐ[Ω] LaurentPolynomial Ω := TauCeti.laurentEval (R := Ω) uT_Ω
    have hφΩ_comm : φΩ.comp (algebraMap (LaurentPolynomial Rm) B₀) =
        powΩ.toRingHom.comp baseToΩ := by
      have hspec : sΩ_B₀ ≫ fB₀ = Spec.map (CommRingCat.ofHom powΩ.toRingHom) ≫ fΩ_base := by
        rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hsΩ]
      have hspec' : Spec.map (CommRingCat.ofHom (φΩ.comp (algebraMap (LaurentPolynomial Rm) B₀))) =
          Spec.map (CommRingCat.ofHom (powΩ.toRingHom.comp baseToΩ)) := by
        have hΓ : Spec.map (CommRingCat.ofHom φΩ) = sΩ_B₀ := by
          have h1 : Spec.map (CommRingCat.ofHom φΩ) =
              Spec.map ((Scheme.ΓSpecIso (.of B₀)).inv ≫ sΩ_B₀.appTop ≫
                (Scheme.ΓSpecIso (.of (LaurentPolynomial Ω))).hom) := rfl
          rw [h1, Spec.map_comp, Spec.map_comp]
          have hnat := Scheme.isoSpec_hom_naturality sΩ_B₀
          rw [Scheme.isoSpec_Spec_hom, Scheme.isoSpec_Spec_hom] at hnat
          rw [hnat, Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]
        rw [CommRingCat.ofHom_comp, Spec.map_comp, hΓ, CommRingCat.ofHom_comp, Spec.map_comp]
        exact hspec
      have happ := Scheme.Spec.map_injective hspec'
      have happ' := Quiver.Hom.op_inj happ
      exact congrArg CommRingCat.Hom.hom happ'
    -- Step C: Base-change `B₀` along `powRm : R_m[T, T⁻¹] → R_m[U, U⁻¹]` (`T ↦ U^{e_last}`).
    let uT_Rm : (LaurentPolynomial Rm)ˣ :=
      Units.mkOfMulEqOne (LaurentPolynomial.T (e_last : ℤ)) (LaurentPolynomial.T (-(e_last : ℤ)))
        (by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero])
    let powRm : LaurentPolynomial Rm →ₐ[Rm] LaurentPolynomial Rm :=
      TauCeti.laurentEval (R := Rm) uT_Rm
    have hpow_T : ∀ {S : Type u} [CommRing S] (k : ℤ),
        TauCeti.laurentEval (R := S)
          (Units.mkOfMulEqOne (LaurentPolynomial.T (e_last : ℤ) : LaurentPolynomial S)
            (LaurentPolynomial.T (-(e_last : ℤ)) : LaurentPolynomial S)
            (by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]))
          (LaurentPolynomial.T k) = LaurentPolynomial.T (k * (e_last : ℤ)) := by
      intro S _ k
      rw [TauCeti.laurentEval_T]
      induction k using Int.induction_on with
      | zero => simp
      | succ j ih =>
        rw [zpow_add_one, Units.val_mul, ih]
        change LaurentPolynomial.T ((j : ℤ) * (e_last : ℤ)) *
          LaurentPolynomial.T (e_last : ℤ) = _
        rw [← LaurentPolynomial.T_add]; congr 1; ring
      | pred j ih =>
        rw [zpow_sub_one, Units.val_mul, ih]
        change LaurentPolynomial.T (-(j : ℤ) * (e_last : ℤ)) *
          LaurentPolynomial.T (-(e_last : ℤ)) = _
        rw [← LaurentPolynomial.T_add]; congr 1; ring
    have hpow_compat : baseToΩ.comp powRm.toRingHom = powΩ.toRingHom.comp baseToΩ := by
      apply RingHom.ext
      intro p
      induction p using LaurentPolynomial.induction_on' with
      | add x y ihx ihy => simp only [RingHom.comp_apply, map_add] at ihx ihy ⊢; rw [ihx, ihy]
      | C_mul_T k r =>
        simp only [RingHom.comp_apply, map_mul]
        rw [laurentMapRingHom_C, laurentMapRingHom_T]
        change baseToΩ (powRm (LaurentPolynomial.C r)) * baseToΩ (powRm (LaurentPolynomial.T k)) =
          powΩ (LaurentPolynomial.C (toΩ r)) * powΩ (LaurentPolynomial.T k)
        have hC1 : powRm (LaurentPolynomial.C r) = LaurentPolynomial.C r := by
          change TauCeti.laurentEval uT_Rm (LaurentPolynomial.C r) = _
          simp
        have hC2 : powΩ (LaurentPolynomial.C (toΩ r)) = LaurentPolynomial.C (toΩ r) := by
          change TauCeti.laurentEval uT_Ω (LaurentPolynomial.C (toΩ r)) = _
          simp
        rw [hC1, hC2, hpow_T (S := Rm) k, hpow_T (S := Ω) k,
          laurentMapRingHom_C, laurentMapRingHom_T]
    -- Steps C–F via helper with opaque `RU` (instantiated with `powRm.toRingHom.toAlgebra`).
    obtain ⟨A₂, _, _, hA₂_tame, hA₂_surj, s_lift, hs_lift⟩ :=
      @exists_split_base_cover_of_laurent_pow_section Rm B₀ (LaurentPolynomial Rm) _ _ _ _ _ _ _
        _ powRm.toRingHom.toAlgebra (RingEquiv.refl _) powRm.toRingHom (fun _ ↦ rfl) hB₀_tame φΩ
        (hφΩ_comm.trans hpow_compat.symm)
    -- Step G: Apply the induction hypothesis to `Spec A₂ ⟶ Spec Rm = splitTorusScheme K m`.
    obtain ⟨e', he', s', hs'⟩ :=
      exists_torusMultiPowIsogeny_lift_of_isTameFiniteEtaleCover K m hA₂_tame
    let α : A₂ →+* Rm :=
      ((Scheme.ΓSpecIso (.of A₂)).inv ≫ s'.appTop ≫ (Scheme.ΓSpecIso (.of Rm)).hom).hom
    have hα_spec : Spec.map (CommRingCat.ofHom α) = s' := by
      have h1 : Spec.map (CommRingCat.ofHom α) =
          Spec.map ((Scheme.ΓSpecIso (.of A₂)).inv ≫ s'.appTop ≫
            (Scheme.ΓSpecIso (.of Rm)).hom) := rfl
      rw [h1, Spec.map_comp, Spec.map_comp]
      have hnat := Scheme.isoSpec_hom_naturality s'
      rw [Scheme.isoSpec_Spec_hom, Scheme.isoSpec_Spec_hom] at hnat
      rw [hnat, Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]
    have hα_comp : α.comp (algebraMap Rm A₂) = (torusMultiPowAlgHom K e').toRingHom := by
      have hspec : Spec.map (CommRingCat.ofHom (α.comp (algebraMap Rm A₂))) =
          Spec.map (CommRingCat.ofHom (torusMultiPowAlgHom K e').toRingHom) := by
        rw [CommRingCat.ofHom_comp, Spec.map_comp, hα_spec, hs', torusMultiPowIsogeny_def]
      exact congrArg CommRingCat.Hom.hom (Quiver.Hom.op_inj (Scheme.Spec.map_injective hspec))
    -- Step H: Lift `α` to `LaurentPolynomial A₂ →+* LaurentPolynomial Rm` and compose back to `Y`.
    let e_all : Fin (m + 1) → ℕ := Fin.snoc e' e_last
    have he_all : ∀ i : Fin (m + 1), IsTameIndex (ringChar K) (e_all i) :=
      Fin.lastCases (by simpa [e_all] using he_last) (fun j ↦ by simpa [e_all] using he' j)
    let s_LA₂ : Spec (.of (LaurentPolynomial Rm)) ⟶ Spec (.of (LaurentPolynomial A₂)) :=
      Spec.map (CommRingCat.ofHom (laurentMapRingHom α))
    let s_B₀ : Spec (.of (LaurentPolynomial Rm)) ⟶ Spec (.of B₀) :=
      s_LA₂ ≫ s_lift
    let s_final : splitTorusScheme K (m + 1) ⟶ Y :=
      eSpec.inv ≫ s_B₀ ≫ ι₀
    refine ⟨e_all, he_all, s_final, ?_⟩
    have hs_L : s_B₀ ≫ fB₀ = Spec.map (CommRingCat.ofHom
        ((laurentMapRingHom (torusMultiPowAlgHom K e').toRingHom).comp powRm.toRingHom)) := by
      rw [Category.assoc, hs_lift, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro p
      change laurentMapRingHom α (laurentMapRingHom (algebraMap Rm A₂) (powRm p)) =
        laurentMapRingHom (torusMultiPowAlgHom K e').toRingHom (powRm p)
      rw [laurentMapRingHom_comp_apply, hα_comp]
    have hsf_eSpec : s_final ≫ f ≫ eSpec.inv =
        eSpec.inv ≫ Spec.map (CommRingCat.ofHom
          ((laurentMapRingHom (torusMultiPowAlgHom K e').toRingHom).comp powRm.toRingHom)) := by
      change (eSpec.inv ≫ s_B₀ ≫ ι₀) ≫ fL = _
      rw [Category.assoc, Category.assoc, hι₀_eq, hs_L]
    have hsf : s_final ≫ f = eSpec.inv ≫ Spec.map (CommRingCat.ofHom
        ((laurentMapRingHom (torusMultiPowAlgHom K e').toRingHom).comp powRm.toRingHom)) ≫
        eSpec.hom := by
      have := congrArg (· ≫ eSpec.hom) hsf_eSpec
      simpa only [Category.assoc, eSpec.inv_hom_id, Category.comp_id] using this
    rw [hsf, torusMultiPowIsogeny_def]
    have heSpec_hom : eSpec.hom = Spec.map (CommRingCat.ofHom eSucc.toRingHom) := rfl
    have heSpec_inv : eSpec.inv = Spec.map (CommRingCat.ofHom eSucc.symm.toRingHom) := rfl
    rw [heSpec_hom, heSpec_inv, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    let mapPow : LaurentPolynomial Rm →ₐ[K] LaurentPolynomial Rm :=
      { (laurentMapRingHom (torusMultiPowAlgHom K e').toRingHom).comp powRm.toRingHom with
        commutes' := fun c ↦ by
          change laurentMapRingHom (torusMultiPowAlgHom K e').toRingHom
            (powRm (LaurentPolynomial.C (algebraMap K Rm c))) =
            LaurentPolynomial.C (algebraMap K Rm c)
          have hC : powRm (LaurentPolynomial.C (algebraMap K Rm c)) =
              LaurentPolynomial.C (algebraMap K Rm c) := powRm.commutes _
          rw [hC, laurentMapRingHom_C]
          congr 1
          exact (torusMultiPowAlgHom K e').commutes c }
    have hAlgEq : (eSucc.symm.toAlgHom.comp mapPow).comp eSucc.toAlgHom =
        torusMultiPowAlgHom K e_all := by
      refine splitTorusAlgHom_ext (k := K) fun i ↦ ?_
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [AlgHom.comp_apply]
        change eSucc.symm (laurentMapRingHom (torusMultiPowAlgHom K e').toRingHom
            (powRm (splitTorusRingSuccEquivLaurent K m (torusCoordUnit K (Fin.last m))))) = _
        rw [splitTorusRingSuccEquivLaurent_last]
        have hT_pow : powRm (LaurentPolynomial.T 1) = LaurentPolynomial.T (e_last : ℤ) := by
          change TauCeti.laurentEval uT_Rm (LaurentPolynomial.T 1) = _
          exact TauCeti.laurentEval_T_one uT_Rm
        rw [hT_pow, laurentMapRingHom_T]
        have hT_zpow : (LaurentPolynomial.T (e_last : ℤ) : LaurentPolynomial Rm) =
            (LaurentPolynomial.T 1 : LaurentPolynomial Rm) ^ e_last := by
          rw [LaurentPolynomial.T_pow, mul_one]
        rw [hT_zpow, map_pow, ← splitTorusRingSuccEquivLaurent_last K m, AlgEquiv.symm_apply_apply,
          coe_torusCoordUnit, torusMultiPowAlgHom_single]
        simp [e_all]
      · simp only [AlgHom.comp_apply]
        change eSucc.symm (laurentMapRingHom (torusMultiPowAlgHom K e').toRingHom
            (powRm (splitTorusRingSuccEquivLaurent K m (torusCoordUnit K j.castSucc)))) = _
        rw [splitTorusRingSuccEquivLaurent_castSucc]
        have hC_pow : powRm (LaurentPolynomial.C
            ((torusCoordUnit K j : (splitTorusRing K m)ˣ) : splitTorusRing K m)) =
            LaurentPolynomial.C (torusCoordUnit K j : splitTorusRing K m) := powRm.commutes _
        rw [hC_pow, laurentMapRingHom_C]
        have hcoord_pow : (torusMultiPowAlgHom K e').toRingHom
            (torusCoordUnit K j : splitTorusRing K m) =
            (torusCoordUnit K j : splitTorusRing K m) ^ (e' j) := by
          change torusMultiPowAlgHom K e' (torusCoordUnit K j : splitTorusRing K m) = _
          rw [coe_torusCoordUnit, torusMultiPowAlgHom_single]
        rw [hcoord_pow, map_pow, map_pow, ← splitTorusRingSuccEquivLaurent_castSucc K m j,
          AlgEquiv.symm_apply_apply, coe_torusCoordUnit, torusMultiPowAlgHom_single]
        simp [e_all]
    apply RingHom.ext
    intro x
    exact AlgHom.congr_fun hAlgEq x

/-- **Sheaf-level unconditional tame-to-Kummer trivialization on `𝔾ₘⁿ`**: over an algebraically
closed field `K`, every tame étale local system `L` on `splitTorusScheme K n` is trivialized by
pullback along some tame multi-power Kummer isogeny `torusMultiPowIsogeny K e`. -/
theorem exists_torusMultiPow_trivial_of_isTameLocalSystem (K : Type u) [Field K] [IsAlgClosed K]
    {n : ℕ} {A : Type u'} [Category.{w} A] [HasLimitsOfSize.{u, u} A] [HasColimitsOfSize.{u, u} A]
    [∀ S : Scheme.{u}, HasWeakSheafify S.smallEtaleTopology A]
    {L : Sheaf (splitTorusScheme K n).smallEtaleTopology A} (hL : IsTameLocalSystem L) :
    ∃ e : Fin n → ℕ, (∀ i, IsTameIndex (ringChar K) (e i)) ∧
      (((torusMultiPowIsogeny K e).smallEtalePullback A).obj L).IsConstant
        (splitTorusScheme K n).smallEtaleTopology := by
  obtain ⟨Y, f, hf_tame, hf_surj, hconst⟩ := (isTameLocalSystem_iff L).mp hL
  obtain ⟨e, he, s, hsf⟩ := exists_torusMultiPowIsogeny_lift_of_isTameFiniteEtaleCover K n hf_tame
  refine ⟨e, he, ?_⟩
  rw [← hsf]
  exact @Sheaf.isConstant_congr _ _ _ _ _ _ _ _
    ((smallEtalePullbackCompIso A s f).app L).symm
    (isConstant_smallEtalePullback s hconst)

end HigherDimClassification

end AlgebraicGeometry.FiniteEtale
