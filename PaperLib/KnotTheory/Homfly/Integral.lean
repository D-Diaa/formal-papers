module

public import PaperLib.KnotTheory.Braid.BraidIndex
public import PaperLib.KnotTheory.Braid.HomflySkein

import TauCeti.KnotTheory.Markov.Skein

/-!
# Coefficient Functoriality, Integral Lift, and Universal Base Change of HOMFLY-PT

Coefficientwise ring homomorphisms and ring equivalences on two-variable Laurent polynomials
`(R[z, z⁻¹])[a, a⁻¹]`, the universal unknot factor `(a - a⁻¹) z⁻¹` and its regularity over arbitrary
commutative rings, existence and uniqueness of the integral reduced and unreduced HOMFLY-PT
polynomials over `ℤ`, universal commutative-ring HOMFLY-PT invariants via scalar extension from `ℤ`,
characteristic-free agreement with the field-level HOMFLY-PT polynomials, field-extension invariance
and characteristic comparison of extremal HOMFLY $a$-exponents and $a$-spread, universal
nonvanishing over nontrivial commutative rings, and descent to `TauCeti.MarkovQuotient` together
with the disjoint-union multiplicative homomorphism `MarkovQuotient.ringHomflyMulHom`.

## Main declarations

- `TauCeti.KnotTheory.homflyMapRingHom`, `TauCeti.KnotTheory.homflyMapRingEquiv`: coefficientwise
  ring homomorphisms and ring equivalences on `LaurentPolynomial (LaurentPolynomial R)`.
- `TauCeti.KnotTheory.ringHomflyUnknot`, `TauCeti.KnotTheory.intHomflyUnknot`,
  `TauCeti.KnotTheory.isRegular_ringHomflyUnknot`, `TauCeti.KnotTheory.isRegular_intHomflyUnknot`.
- `TauCeti.MarkovBraid.intReducedHomfly`, `TauCeti.MarkovBraid.intHomfly`,
  `TauCeti.MarkovBraid.eq_intReducedHomfly_of_skein`, `TauCeti.MarkovBraid.eq_intHomfly_of_skein`.
- `TauCeti.MarkovBraid.ringReducedHomfly`, `TauCeti.MarkovBraid.ringHomfly`,
  `TauCeti.MarkovBraid.ringReducedHomfly_eq_reducedHomfly`,
  `TauCeti.MarkovBraid.ringHomfly_eq_homfly`, `TauCeti.MarkovBraid.homflyMapRingHom_reducedHomfly`,
  `TauCeti.MarkovBraid.homflyMapRingHom_homfly`,
  `TauCeti.MarkovBraid.homflyMinExp_rat_le`, `TauCeti.MarkovBraid.homflyMaxExp_le_rat`,
  `TauCeti.MarkovBraid.homflySpread_le_rat`,
  `TauCeti.MarkovBraid.ringReducedHomfly_ne_zero`, `TauCeti.MarkovBraid.ringHomfly_ne_zero`.
- `TauCeti.MarkovQuotient.intReducedHomfly`, `TauCeti.MarkovQuotient.intHomfly`,
  `TauCeti.MarkovQuotient.ringReducedHomfly`, `TauCeti.MarkovQuotient.ringHomfly`,
  `TauCeti.MarkovQuotient.reducedHomfly`, `TauCeti.MarkovQuotient.homfly`,
  `TauCeti.MarkovQuotient.ringHomflyMulHom`.
-/

public noncomputable section

open scoped LaurentPolynomial

namespace TauCeti

/-! ### 1. Coefficient functoriality on two-variable Laurent polynomials -/

namespace KnotTheory

open LaurentPolynomial PaperLib.KnotTheory

section Semiring

variable {R S U : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring U]

/-- Coefficientwise ring homomorphism on `(R[z, z⁻¹])[a, a⁻¹]` induced by `f : R →+* S`, fixing
both `a = T 1` and `z = C (T 1)`. -/
def homflyMapRingHom (f : R →+* S) : R[T;T⁻¹][T;T⁻¹] →+* S[T;T⁻¹][T;T⁻¹] :=
  AddMonoidAlgebra.mapRingHom ℤ (AddMonoidAlgebra.mapRingHom ℤ f)

/-- Defining equation for `TauCeti.KnotTheory.homflyMapRingHom`. -/
theorem homflyMapRingHom_def (f : R →+* S) :
    homflyMapRingHom f = AddMonoidAlgebra.mapRingHom ℤ (AddMonoidAlgebra.mapRingHom ℤ f) := (rfl)

/-- Coefficientwise action of `homflyMapRingHom f` on bi-indexed Laurent coefficients. -/
@[simp, grind =] theorem coeff_homflyMapRingHom (f : R →+* S) (P : R[T;T⁻¹][T;T⁻¹]) (j k : ℤ) :
    ((homflyMapRingHom f P).coeff j).coeff k = f ((P.coeff j).coeff k) := by simp [homflyMapRingHom]

/-- `homflyMapRingHom f` fixes the outer Laurent monomial `T j`. -/
@[simp, grind =] theorem homflyMapRingHom_T (f : R →+* S) (j : ℤ) :
    homflyMapRingHom f (T j) = T j := by
  rw [T, homflyMapRingHom_def, AddMonoidAlgebra.mapRingHom_single, map_one, T]

/-- Action of `homflyMapRingHom f` on an outer constant `C p`. -/
theorem homflyMapRingHom_C (f : R →+* S) (p : LaurentPolynomial R) :
    homflyMapRingHom f (C p) = C (AddMonoidAlgebra.mapRingHom ℤ f p) := by
  rw [← single_eq_C, homflyMapRingHom_def, AddMonoidAlgebra.mapRingHom_single, single_eq_C]

/-- `homflyMapRingHom f` fixes the inner Laurent monomial `C (T k)`. -/
@[simp, grind =] theorem homflyMapRingHom_C_T (f : R →+* S) (k : ℤ) :
    homflyMapRingHom f (C (T k)) = C (T k) := by
  rw [homflyMapRingHom_C, T, AddMonoidAlgebra.mapRingHom_single, map_one, T]

/-- `homflyMapRingHom` sends the identity ring homomorphism to the identity. -/
@[simp, grind =] theorem homflyMapRingHom_id :
    homflyMapRingHom (RingHom.id R) = RingHom.id (R[T;T⁻¹][T;T⁻¹]) := by simp [homflyMapRingHom]

/-- Functoriality of `homflyMapRingHom` under composition of ring homomorphisms. -/
@[simp, grind =] theorem homflyMapRingHom_comp (g : S →+* U) (f : R →+* S) :
    (homflyMapRingHom g).comp (homflyMapRingHom f) = homflyMapRingHom (g.comp f) := by
  simp [homflyMapRingHom]

/-- Pointwise composition law for `homflyMapRingHom`. -/
@[simp, grind =] theorem homflyMapRingHom_homflyMapRingHom (g : S →+* U) (f : R →+* S)
    (P : R[T;T⁻¹][T;T⁻¹]) :
    homflyMapRingHom g (homflyMapRingHom f P) = homflyMapRingHom (g.comp f) P := by
  rw [← RingHom.comp_apply, homflyMapRingHom_comp]

/-- Coefficientwise ring equivalence on `(R[z, z⁻¹])[a, a⁻¹]` induced by `e : R ≃+* S`. -/
def homflyMapRingEquiv (e : R ≃+* S) : R[T;T⁻¹][T;T⁻¹] ≃+* S[T;T⁻¹][T;T⁻¹] :=
  AddMonoidAlgebra.mapRingEquiv ℤ (AddMonoidAlgebra.mapRingEquiv ℤ e)

/-- Defining equation for `TauCeti.KnotTheory.homflyMapRingEquiv`. -/
theorem homflyMapRingEquiv_def (e : R ≃+* S) : homflyMapRingEquiv e =
      AddMonoidAlgebra.mapRingEquiv ℤ (AddMonoidAlgebra.mapRingEquiv ℤ e) := (rfl)

/-- Evaluation of `homflyMapRingEquiv e` reduces to `homflyMapRingHom e.toRingHom`. -/
@[simp, grind =] theorem homflyMapRingEquiv_apply (e : R ≃+* S) (P : R[T;T⁻¹][T;T⁻¹]) :
    homflyMapRingEquiv e P = homflyMapRingHom e.toRingHom P := by ext j k; simp [homflyMapRingEquiv]

/-- Inverse of `homflyMapRingEquiv e` is `homflyMapRingEquiv e.symm`. -/
@[simp, grind =] theorem homflyMapRingEquiv_symm (e : R ≃+* S) :
    (homflyMapRingEquiv e).symm = homflyMapRingEquiv e.symm := (rfl)

/-- `homflyMapRingEquiv` sends `RingEquiv.refl R` to the identity equivalence. -/
@[simp, grind =] theorem homflyMapRingEquiv_refl : homflyMapRingEquiv (RingEquiv.refl R) =
      RingEquiv.refl (LaurentPolynomial (LaurentPolynomial R)) := by ext P j k; simp

/-- `homflyMapRingEquiv` respects composition of ring equivalences. -/
@[simp, grind =] theorem homflyMapRingEquiv_trans (e₁ : R ≃+* S) (e₂ : S ≃+* U) :
    homflyMapRingEquiv (e₁.trans e₂) =
      (homflyMapRingEquiv e₁).trans (homflyMapRingEquiv e₂) := by ext P j k; simp

/-- If `f : R →+* S` is injective, then `homflyMapRingHom f` is injective. -/
theorem homflyMapRingHom_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (homflyMapRingHom f) :=
  AddMonoidAlgebra.map_injective _ (AddMonoidAlgebra.map_injective _ hf)

private theorem coeff_C_C_zero {A : Type*} [CommSemiring A] (a : A) :
    ((C (C a) : A[T;T⁻¹][T;T⁻¹]).coeff 0).coeff 0 = a := by
  rw [show (C (C a) : A[T;T⁻¹][T;T⁻¹]) = AddMonoidAlgebra.single 0 (C a) from
    (single_eq_C (C a)).symm, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    show (C a : A[T;T⁻¹]) = AddMonoidAlgebra.single 0 a from (single_eq_C a).symm,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

/-- `homflyMapRingHom f` is injective if and only if `f` is injective. -/
@[simp] theorem homflyMapRingHom_injective_iff {f : R →+* S} :
    Function.Injective (homflyMapRingHom f) ↔ Function.Injective f := by
  refine ⟨fun h r₁ r₂ hr ↦ ?_, homflyMapRingHom_injective⟩
  have hC : homflyMapRingHom f (C (C r₁)) = homflyMapRingHom f (C (C r₂)) := by
    have hmap (r : R) : homflyMapRingHom f (C (C r)) = C (C (f r)) := by
      rw [homflyMapRingHom_C, ← single_eq_C r, AddMonoidAlgebra.mapRingHom_single, single_eq_C]
    rw [hmap, hmap, hr]
  simpa only [coeff_C_C_zero] using congrArg (fun P : R[T;T⁻¹][T;T⁻¹] ↦ (P.coeff 0).coeff 0) (h hC)

/-- If `f : R →+* S` is surjective, then `homflyMapRingHom f` is surjective. -/
theorem homflyMapRingHom_surjective {f : R →+* S} (hf : Function.Surjective f) :
    Function.Surjective (homflyMapRingHom f) :=
  AddMonoidAlgebra.map_surjective _ (AddMonoidAlgebra.map_surjective _ hf)

/-- `homflyMapRingHom f` is surjective if and only if `f` is surjective. -/
@[simp] theorem homflyMapRingHom_surjective_iff {f : R →+* S} :
    Function.Surjective (homflyMapRingHom f) ↔ Function.Surjective f := by
  refine ⟨fun h s ↦ ?_, homflyMapRingHom_surjective⟩
  obtain ⟨P, hP⟩ := h (C (C s)); refine ⟨(P.coeff 0).coeff 0, ?_⟩
  simpa only [coeff_homflyMapRingHom, coeff_C_C_zero] using
    congrArg (fun Q : S[T;T⁻¹][T;T⁻¹] ↦ (Q.coeff 0).coeff 0) hP

/-- Intertwining of `homflyMapRingHom` with iterated Laurent evaluation `eval₂ (eval₂ g u) a`. -/
@[simp, grind =] theorem eval₂_homflyMapRingHom {A : Type*} [CommSemiring A] (g : S →+* A)
    (u a : Aˣ) (f : R →+* S) (P : R[T;T⁻¹][T;T⁻¹]) :
    eval₂ (eval₂ g u) a (homflyMapRingHom f P) = eval₂ (eval₂ (g.comp f) u) a P := by
  have hinner : (eval₂ g u).comp (AddMonoidAlgebra.mapRingHom ℤ f) = eval₂ (g.comp f) u :=
    RingHom.ext fun p ↦ eval₂_mapRingHom g u f p
  rw [homflyMapRingHom_def, eval₂_mapRingHom, hinner]

end Semiring

section CommRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `homflyMapRingHom` commutes with the total-degree parity involution `homflyParityEquiv`. -/
@[simp, grind =] theorem homflyMapRingHom_homflyParityEquiv (f : R →+* S) (P : R[T;T⁻¹][T;T⁻¹]) :
    homflyMapRingHom f (homflyParityEquiv R P) = homflyParityEquiv S (homflyMapRingHom f P) := by
  ext j k; rw [coeff_homflyMapRingHom, coeff_homflyParityEquiv, coeff_homflyParityEquiv, map_mul,
    map_pow, map_neg, map_one, coeff_homflyMapRingHom]

/-- `homflyMapRingHom` commutes with the mirror involution `homflyMirrorEquiv`. -/
@[simp, grind =] theorem homflyMapRingHom_homflyMirrorEquiv (f : R →+* S) (P : R[T;T⁻¹][T;T⁻¹]) :
    homflyMapRingHom f (homflyMirrorEquiv R P) = homflyMirrorEquiv S (homflyMapRingHom f P) := by
  ext j k; rw [coeff_homflyMapRingHom, coeff_homflyMirrorEquiv, coeff_homflyMirrorEquiv, map_mul,
    map_pow, map_neg, map_one, coeff_homflyMapRingHom]

/-- Over a nontrivial commutative ring `R`, `homflyMapRingHom (Int.castRingHom R)` separates `T 1`
and `T (-1)`. -/
theorem homflyMapRingHom_T_one_ne_T_neg_one [Nontrivial R] :
    homflyMapRingHom (Int.castRingHom R) (T 1) ≠ homflyMapRingHom (Int.castRingHom R) (T (-1)) := by
  rw [homflyMapRingHom_T, homflyMapRingHom_T]; intro h
  have hc := congrArg (fun P : LaurentPolynomial (LaurentPolynomial R) ↦ (P.coeff 1).coeff 0) h
  rw [T_apply, T_apply] at hc; simp at hc

end CommRing

/-! ### 2. Universal unknot factor and unconditional regularity -/

section UnknotFactor

private theorem isRegular_T_one_sub_T_neg_one (A : Type*) [CommRing A] :
    IsRegular ((T 1 - T (-1) : A[T;T⁻¹])) := by
  have hleft : IsLeftRegular ((T 1 - T (-1) : A[T;T⁻¹])) := fun P Q hPQ ↦ by
    suffices h0 : P - Q = 0 from sub_eq_zero.mp h0
    have hmul : (T 1 - T (-1)) * (P - Q) = 0 := by rw [mul_sub, sub_eq_zero]; exact hPQ
    by_contra hne
    have hsupp : (P - Q).coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun hc ↦
      hne (AddMonoidAlgebra.coeff_inj.mp (by simpa using hc))
    let m := (P - Q).coeff.support.max' hsupp
    have hm_ne : (P - Q).coeff m ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsupp)
    have hm2 : (P - Q).coeff (m + 2) = 0 := by
      by_contra h2; have hle := Finset.le_max' _ (m + 2) (Finsupp.mem_support_iff.mpr h2); omega
    have hc := congrArg (fun X : A[T;T⁻¹] ↦ X.coeff (m + 1)) hmul
    rw [sub_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_T_mul,
      coeff_T_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, add_sub_cancel_right,
      show m + 1 - (-1) = m + 2 by omega, hm2, sub_zero] at hc
    exact hm_ne hc
  exact ⟨hleft, hleft.right_of_commute fun Q ↦ Commute.all _ Q⟩

private theorem isUnit_C_T_neg_one (R : Type*) [CommRing R] :
    IsUnit (C (T (-1)) : LaurentPolynomial (LaurentPolynomial R)) :=
  isUnit_iff_exists_inv.mpr ⟨C (T 1), by rw [← map_mul, ← T_add, neg_add_cancel, T_zero, map_one]⟩

/-- The universal HOMFLY-PT unknot factor `(a - a⁻¹) z⁻¹` over any commutative ring `R`. -/
def ringHomflyUnknot (R : Type*) [CommRing R] : R[T;T⁻¹][T;T⁻¹] := (T 1 - T (-1)) * C (T (-1))

/-- Defining equation for `TauCeti.KnotTheory.ringHomflyUnknot`. -/
theorem ringHomflyUnknot_def (R : Type*) [CommRing R] :
    ringHomflyUnknot R = (T 1 - T (-1)) * C (T (-1)) := (rfl)

/-- The integral HOMFLY-PT unknot factor `(a - a⁻¹) z⁻¹` in `(ℤ[z, z⁻¹])[a, a⁻¹]`. -/
def intHomflyUnknot : ℤ[T;T⁻¹][T;T⁻¹] := ringHomflyUnknot ℤ

/-- Defining equation for `TauCeti.KnotTheory.intHomflyUnknot`. -/
theorem intHomflyUnknot_def : intHomflyUnknot = ringHomflyUnknot ℤ := (rfl)

/-- Coefficientwise base change preserves the universal unknot factor. -/
@[simp, grind =] theorem homflyMapRingHom_ringHomflyUnknot {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : homflyMapRingHom f (ringHomflyUnknot R) = ringHomflyUnknot S := by
  rw [ringHomflyUnknot_def, ringHomflyUnknot_def, map_mul, map_sub, homflyMapRingHom_T,
    homflyMapRingHom_T, homflyMapRingHom_C_T]

/-- Base change along `f : ℤ →+* R` maps `intHomflyUnknot` to `ringHomflyUnknot R`. -/
@[simp, grind =] theorem homflyMapRingHom_intHomflyUnknot {R : Type*} [CommRing R] (f : ℤ →+* R) :
    homflyMapRingHom f intHomflyUnknot = ringHomflyUnknot R := homflyMapRingHom_ringHomflyUnknot f

/-- Over any field `K`, `ringHomflyUnknot K` agrees with `TauCeti.KnotTheory.homflyUnknot K`. -/
@[simp, grind =] theorem ringHomflyUnknot_eq_homflyUnknot (K : Type*) [Field K] :
    ringHomflyUnknot K = homflyUnknot K := by rw [ringHomflyUnknot_def, homflyUnknot_def]

/-- `ringHomflyUnknot R` is fixed by the total-degree parity involution `homflyParityEquiv R`. -/
@[simp, grind =] theorem homflyParityEquiv_ringHomflyUnknot (R : Type*) [CommRing R] :
    homflyParityEquiv R (ringHomflyUnknot R) = ringHomflyUnknot R := by
  rw [ringHomflyUnknot_def, map_mul, map_sub, homflyParityEquiv_T, homflyParityEquiv_T,
    homflyParityEquiv_C_T]; norm_num; ring

/-- `intHomflyUnknot` is fixed by `homflyParityEquiv ℤ`. -/
@[simp, grind =] theorem homflyParityEquiv_intHomflyUnknot :
    homflyParityEquiv ℤ intHomflyUnknot = intHomflyUnknot := homflyParityEquiv_ringHomflyUnknot ℤ

/-- `ringHomflyUnknot R` is fixed by the HOMFLY mirror involution `homflyMirrorEquiv R`. -/
@[simp, grind =] theorem homflyMirrorEquiv_ringHomflyUnknot (R : Type*) [CommRing R] :
    homflyMirrorEquiv R (ringHomflyUnknot R) = ringHomflyUnknot R := by
  rw [ringHomflyUnknot_def, map_mul, map_sub, homflyMirrorEquiv_T, homflyMirrorEquiv_T,
    homflyMirrorEquiv_C_T]; norm_num; ring

/-- `intHomflyUnknot` is fixed by `homflyMirrorEquiv ℤ`. -/
@[simp, grind =] theorem homflyMirrorEquiv_intHomflyUnknot :
    homflyMirrorEquiv ℤ intHomflyUnknot = intHomflyUnknot := homflyMirrorEquiv_ringHomflyUnknot ℤ

/-- **Unconditional regularity of the universal unknot factor**: over **every** commutative ring
`R`, `ringHomflyUnknot R` is a regular element of `LaurentPolynomial (LaurentPolynomial R)`. -/
theorem isRegular_ringHomflyUnknot (R : Type*) [CommRing R] : IsRegular (ringHomflyUnknot R) := by
  rw [ringHomflyUnknot_def]
  exact (isRegular_T_one_sub_T_neg_one (LaurentPolynomial R)).mul (isUnit_C_T_neg_one R).isRegular

/-- `intHomflyUnknot` is a regular element of `LaurentPolynomial (LaurentPolynomial ℤ)`. -/
theorem isRegular_intHomflyUnknot : IsRegular intHomflyUnknot := isRegular_ringHomflyUnknot ℤ

/-- Over any nontrivial commutative ring `R`, `ringHomflyUnknot R` is nonzero. -/
@[simp] theorem ringHomflyUnknot_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ringHomflyUnknot R ≠ 0 := fun h ↦ by
  have hc := congrArg (fun P : LaurentPolynomial (LaurentPolynomial R) ↦ (P.coeff 1).coeff (-1)) h
  rw [ringHomflyUnknot_def, sub_mul, mul_comm (T 1), mul_comm (T (-1)), AddMonoidAlgebra.coeff_sub,
    Finsupp.sub_apply, coeff_C_mul, coeff_C_mul, T_apply, T_apply, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at hc; simp [T_apply] at hc

/-- `ringHomflyUnknot R` is nonzero if and only if `R` is nontrivial. -/
theorem ringHomflyUnknot_ne_zero_iff (R : Type*) [CommRing R] :
    ringHomflyUnknot R ≠ 0 ↔ Nontrivial R :=
  ⟨fun h ↦ (subsingleton_or_nontrivial R).resolve_left fun hsub ↦
      h (by ext j k; exact @Subsingleton.elim R hsub _ _),
    fun hR ↦ @ringHomflyUnknot_ne_zero R _ hR⟩

/-- `intHomflyUnknot` is nonzero. -/
@[simp] theorem intHomflyUnknot_ne_zero : intHomflyUnknot ≠ 0 := ringHomflyUnknot_ne_zero ℤ

end UnknotFactor

end KnotTheory

/-! ### 3. Integral HOMFLY-PT polynomial over `ℤ` -/

namespace MarkovBraid

open BraidGroup KnotTheory LaurentPolynomial MonoidAlgebra PaperLib.KnotTheory PaperLib.MarkovBraid

private def intLiftMap (n : ℕ) : (ℤ[T;T⁻¹])[BraidGroup (n + 1)] →+ ℚ[T;T⁻¹][T;T⁻¹] :=
  MonoidAlgebra.liftNC (C.comp (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ))).toAddMonoidHom
    fun g : BraidGroup (n + 1) ↦
      T (PaperLib.BraidGroup.writhe g) * MarkovBraid.reducedHomfly ℚ ⟨n, g⟩

private theorem intLiftMap_single (n : ℕ) (g : BraidGroup (n + 1)) (r : LaurentPolynomial ℤ) :
    intLiftMap n (single g r) = C (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) r) *
      (T (PaperLib.BraidGroup.writhe g) * MarkovBraid.reducedHomfly ℚ ⟨n, g⟩) := by
  simp [intLiftMap, liftNC_single]

private theorem intLiftMap_smul (n : ℕ) (r : LaurentPolynomial ℤ)
    (x : (LaurentPolynomial ℤ)[BraidGroup (n + 1)]) :
    intLiftMap n (r • x) =
      C (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) r) * intLiftMap n x := by
  induction x using MonoidAlgebra.induction_on generalizing r with
  | of g =>
    rw [of_apply, smul_single', intLiftMap_single, intLiftMap_single, map_mul, map_mul, mul_assoc]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, mul_add]
  | smul s x hx => rw [smul_smul, hx, hx, map_mul, map_mul, mul_assoc]

private def intRealizable (n : ℕ) : Submodule (ℤ[T;T⁻¹]) ((ℤ[T;T⁻¹])[BraidGroup (n + 1)]) where
  carrier := {x | intLiftMap n x ∈ Set.range (homflyMapRingHom (Int.castRingHom ℚ))}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by rintro x y ⟨P, hP⟩ ⟨Q, hQ⟩; exact ⟨P + Q, by rw [map_add, map_add, hP, hQ]⟩
  smul_mem' := by
    rintro r x ⟨P, hP⟩; exact ⟨C r * P, by rw [intLiftMap_smul, ← hP, map_mul, homflyMapRingHom_C]⟩

private theorem T_writhe_mul_reducedHomfly_rat_mem_range : ∀ (n : ℕ) (g : BraidGroup (n + 1)),
      T (PaperLib.BraidGroup.writhe g) * MarkovBraid.reducedHomfly ℚ ⟨n, g⟩ ∈
        Set.range (homflyMapRingHom (Int.castRingHom ℚ))
  | 0, g => by
    rw [BraidGroup.eq_one_of_le_one le_rfl g, PaperLib.BraidGroup.writhe_one, T_zero, one_mul,
      MarkovBraid.reducedHomfly_one, pow_zero]
    exact ⟨1, map_one _⟩
  | n + 1, g => by
    suffices h : BraidGroup.strandSpan (LaurentPolynomial ℤ) n ⊔
        BraidGroup.heckeSkein (LaurentPolynomial ℤ) (T 1) (n + 2) ≤ intRealizable (n + 1) by
      rw [BraidGroup.strandSpan_sup_heckeSkein_eq_top] at h
      have hg : intLiftMap (n + 1) (single g (1 : LaurentPolynomial ℤ)) ∈
          Set.range (homflyMapRingHom (Int.castRingHom ℚ)) := h Submodule.mem_top
      rwa [intLiftMap_single, map_one, map_one, one_mul] at hg
    refine sup_le ((BraidGroup.strandSpan_le_iff _).mpr ⟨fun d ↦ ?_, fun d e ↦ ?_⟩)
      ((BraidGroup.heckeSkein_le_iff _ _).mpr fun b c i ↦ ?_)
    · obtain ⟨P, hP⟩ := T_writhe_mul_reducedHomfly_rat_mem_range n d
      refine ⟨intHomflyUnknot * P, ?_⟩; change _ = intLiftMap (n + 1) _
      rw [intLiftMap_single, map_one, map_one, one_mul, PaperLib.BraidGroup.writhe_strandIncl,
        MarkovBraid.reducedHomfly_strandIncl, mul_left_comm, ← hP, map_mul,
        homflyMapRingHom_intHomflyUnknot, ringHomflyUnknot_eq_homflyUnknot]
    · obtain ⟨P, hP⟩ := T_writhe_mul_reducedHomfly_rat_mem_range n (e * d)
      refine ⟨T 1 * P, ?_⟩; change _ = intLiftMap (n + 1) _
      rw [intLiftMap_single, map_one, map_one, one_mul]
      have hmeq : MarkovEquiv
          ⟨n + 1, strandIncl d * sigma (n := n + 2) (Fin.last n) * strandIncl e⟩ ⟨n, e * d⟩ := by
        simpa using markovEquiv_strandIncl_mul_sigma_last_zpow_mul_strandIncl d e 1
      have hw : PaperLib.BraidGroup.writhe
          (strandIncl d * sigma (n := n + 2) (Fin.last n) * strandIncl e) =
          1 + PaperLib.BraidGroup.writhe (e * d) := by
        simp only [PaperLib.BraidGroup.writhe_mul, PaperLib.BraidGroup.writhe_strandIncl,
          PaperLib.BraidGroup.writhe_sigma]
        ring
      rw [hmeq.reducedHomfly_eq ℚ, hw, T_add, mul_assoc, ← hP, map_mul, homflyMapRingHom_T]
    · refine ⟨0, ?_⟩; change _ = intLiftMap (n + 1) _
      rw [map_zero, BraidGroup.heckeRelator_def, map_sub, map_sub, intLiftMap_single,
        intLiftMap_single, intLiftMap_single, map_one, map_one, one_mul, one_mul]
      have hCT : AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (T 1) = T 1 := by
        rw [T, AddMonoidAlgebra.mapRingHom_single, map_one, T]
      have hwp : PaperLib.BraidGroup.writhe (b * sigma (n := n + 2) i * c) =
          PaperLib.BraidGroup.writhe (b * c) + 1 := by
        simp only [PaperLib.BraidGroup.writhe_mul, PaperLib.BraidGroup.writhe_sigma]; ring
      have hwn : PaperLib.BraidGroup.writhe (b * (sigma (n := n + 2) i)⁻¹ * c) =
          PaperLib.BraidGroup.writhe (b * c) + (-1) := by
        simp only [PaperLib.BraidGroup.writhe_mul, PaperLib.BraidGroup.writhe_inv,
          PaperLib.BraidGroup.writhe_sigma]; ring
      rw [hCT, hwp, hwn, T_add, T_add]
      linear_combination
        -T (PaperLib.BraidGroup.writhe (b * c)) * MarkovBraid.reducedHomfly_skein ℚ b c i

/-- **Existence of an integral lift of the reduced HOMFLY-PT polynomial**: for every Markov braid
`β`, `β.reducedHomfly ℚ` lies in the image of `homflyMapRingHom (Int.castRingHom ℚ)`. -/
theorem exists_homflyMapRingHom_eq_reducedHomfly_rat (β : MarkovBraid) :
    ∃ P : LaurentPolynomial (LaurentPolynomial ℤ),
      homflyMapRingHom (Int.castRingHom ℚ) P = β.reducedHomfly ℚ := by
  rcases β with ⟨n, g⟩; obtain ⟨Q, hQ⟩ := T_writhe_mul_reducedHomfly_rat_mem_range n g
  refine ⟨T (-PaperLib.BraidGroup.writhe g) * Q, ?_⟩
  rw [map_mul, homflyMapRingHom_T, hQ, ← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul]

/-- The **integral reduced HOMFLY-PT polynomial** $P_{\mathbb{Z}}(\beta) \in
(\mathbb{Z}[z, z^{-1}])[a, a^{-1}]$, uniquely characterized by mapping to `β.reducedHomfly ℚ`
under `homflyMapRingHom (Int.castRingHom ℚ)`. -/
def intReducedHomfly (β : MarkovBraid) : ℤ[T;T⁻¹][T;T⁻¹] :=
  (exists_homflyMapRingHom_eq_reducedHomfly_rat β).choose

/-- Defining equation for `TauCeti.MarkovBraid.intReducedHomfly`. -/
theorem intReducedHomfly_def (β : MarkovBraid) :
    β.intReducedHomfly = (exists_homflyMapRingHom_eq_reducedHomfly_rat β).choose := (rfl)

/-- The **integral unreduced HOMFLY-PT polynomial** $\widetilde{P}_{\mathbb{Z}}(\beta) =
\delta_{\mathrm{H}}(\mathbb{Z}) \cdot P_{\mathbb{Z}}(\beta)$. -/
def intHomfly (β : MarkovBraid) : ℤ[T;T⁻¹][T;T⁻¹] := intHomflyUnknot * β.intReducedHomfly

/-- Defining equation for `TauCeti.MarkovBraid.intHomfly`. -/
theorem intHomfly_def (β : MarkovBraid) :
    β.intHomfly = intHomflyUnknot * β.intReducedHomfly := (rfl)

/-- Extending scalars from `ℤ` to `ℚ` sends `β.intReducedHomfly` to `β.reducedHomfly ℚ`. -/
@[grind =] theorem homflyMapRingHom_intReducedHomfly_rat (β : MarkovBraid) :
    homflyMapRingHom (Int.castRingHom ℚ) β.intReducedHomfly = β.reducedHomfly ℚ :=
  (exists_homflyMapRingHom_eq_reducedHomfly_rat β).choose_spec

/-- Extending scalars from `ℤ` to `ℚ` sends `β.intHomfly` to `β.homfly ℚ`. -/
@[grind =] theorem homflyMapRingHom_intHomfly_rat (β : MarkovBraid) :
    homflyMapRingHom (Int.castRingHom ℚ) β.intHomfly = β.homfly ℚ := by
  rw [intHomfly_def, map_mul, homflyMapRingHom_intHomflyUnknot, ringHomflyUnknot_eq_homflyUnknot,
    homflyMapRingHom_intReducedHomfly_rat, homflyUnknot_mul_reducedHomfly]

/-- `β.intReducedHomfly = P` iff the rational base change of `P` equals `β.reducedHomfly ℚ`. -/
theorem intReducedHomfly_eq_iff_rat {β : MarkovBraid} {P : ℤ[T;T⁻¹][T;T⁻¹]} :
    β.intReducedHomfly = P ↔ homflyMapRingHom (Int.castRingHom ℚ) P = β.reducedHomfly ℚ := by
  rw [← homflyMapRingHom_intReducedHomfly_rat β,
    (homflyMapRingHom_injective Int.cast_injective).eq_iff, eq_comm]

/-- `β.intHomfly = P` iff the rational base change of `P` equals `β.homfly ℚ`. -/
theorem intHomfly_eq_iff_rat {β : MarkovBraid} {P : ℤ[T;T⁻¹][T;T⁻¹]} :
    β.intHomfly = P ↔ homflyMapRingHom (Int.castRingHom ℚ) P = β.homfly ℚ := by
  rw [← homflyMapRingHom_intHomfly_rat β,
    (homflyMapRingHom_injective Int.cast_injective).eq_iff, eq_comm]

/-- Multiplying `β.intReducedHomfly` by `intHomflyUnknot` yields `β.intHomfly`. -/
@[simp, grind =] theorem intHomflyUnknot_mul_intReducedHomfly (β : MarkovBraid) :
    intHomflyUnknot * β.intReducedHomfly = β.intHomfly := (rfl)

/-- `β.intReducedHomfly = P` if and only if `intHomflyUnknot * P = β.intHomfly`. -/
theorem intReducedHomfly_eq_iff {β : MarkovBraid} {P : ℤ[T;T⁻¹][T;T⁻¹]} :
    β.intReducedHomfly = P ↔ intHomflyUnknot * P = β.intHomfly := by
  rw [← intHomflyUnknot_mul_intReducedHomfly β, isRegular_intHomflyUnknot.left.eq_iff, eq_comm]

end MarkovBraid

/-- Markov-equivalent braids have the same integral reduced HOMFLY-PT polynomial. -/
theorem MarkovEquiv.intReducedHomfly_eq {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    β.intReducedHomfly = γ.intReducedHomfly := by
  rw [MarkovBraid.intReducedHomfly_eq_iff_rat, MarkovBraid.homflyMapRingHom_intReducedHomfly_rat,
    h.reducedHomfly_eq ℚ]

/-- Markov-equivalent braids have the same integral unreduced HOMFLY-PT polynomial. -/
theorem MarkovEquiv.intHomfly_eq {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    β.intHomfly = γ.intHomfly := by
  rw [MarkovBraid.intHomfly_def, MarkovBraid.intHomfly_def, h.intReducedHomfly_eq]

namespace MarkovBraid

open BraidGroup KnotTheory LaurentPolynomial PaperLib.KnotTheory PaperLib.MarkovBraid

/-- Integral reduced HOMFLY-PT polynomial of the `(n + 1)`-component trivial braid `⟨n, 1⟩`. -/
@[simp] theorem intReducedHomfly_one (n : ℕ) : intReducedHomfly ⟨n, 1⟩ = intHomflyUnknot ^ n := by
  rw [intReducedHomfly_eq_iff_rat, map_pow, homflyMapRingHom_intHomflyUnknot,
    ringHomflyUnknot_eq_homflyUnknot, reducedHomfly_one]

/-- Integral unreduced HOMFLY-PT polynomial of the `(n + 1)`-component trivial braid `⟨n, 1⟩`. -/
@[simp] theorem intHomfly_one (n : ℕ) : intHomfly ⟨n, 1⟩ = intHomflyUnknot ^ (n + 1) := by
  rw [intHomfly_def, intReducedHomfly_one, pow_succ']

/-- Integral reduced HOMFLY-PT polynomial of any one-strand braid is `1`. -/
@[simp] theorem intReducedHomfly_one_strand (b : BraidGroup 1) : intReducedHomfly ⟨0, b⟩ = 1 := by
  rw [BraidGroup.eq_one_of_le_one le_rfl b, intReducedHomfly_one, pow_zero]

/-- Integral unreduced HOMFLY-PT polynomial of any one-strand braid is `intHomflyUnknot`. -/
@[simp] theorem intHomfly_one_strand (b : BraidGroup 1) : intHomfly ⟨0, b⟩ = intHomflyUnknot := by
  rw [BraidGroup.eq_one_of_le_one le_rfl b, intHomfly_one, pow_one]

/-- Integral reduced HOMFLY-PT polynomial of the two-strand single crossing `sigma 0` is `1`. -/
@[simp] theorem intReducedHomfly_sigma : intReducedHomfly ⟨1, BraidGroup.sigma (n := 2) 0⟩ = 1 := by
  rw [intReducedHomfly_eq_iff_rat, map_one, reducedHomfly_sigma]

/-- **Integral HOMFLY-PT skein relation** for `intReducedHomfly`. -/
theorem intReducedHomfly_skein {n : ℕ} (b c : BraidGroup (n + 1)) (i : Fin n) :
    T 1 * intReducedHomfly ⟨n, b * BraidGroup.sigma (n := n + 1) i * c⟩ -
        T (-1) * intReducedHomfly ⟨n, b * (BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩ =
      C (T 1) * intReducedHomfly ⟨n, b * c⟩ := by
  apply homflyMapRingHom_injective (f := Int.castRingHom ℚ) Int.cast_injective
  simpa only [map_sub, map_mul, homflyMapRingHom_T, homflyMapRingHom_C_T,
    homflyMapRingHom_intReducedHomfly_rat] using reducedHomfly_skein ℚ b c i

/-- **Integral HOMFLY-PT skein relation** for `intHomfly`. -/
theorem intHomfly_skein {n : ℕ} (b c : BraidGroup (n + 1)) (i : Fin n) :
    T 1 * intHomfly ⟨n, b * BraidGroup.sigma (n := n + 1) i * c⟩ -
        T (-1) * intHomfly ⟨n, b * (BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩ =
      C (T 1) * intHomfly ⟨n, b * c⟩ := by
  simp only [intHomfly_def]; linear_combination intHomflyUnknot * intReducedHomfly_skein b c i

/-- Strand inclusion multiplies `intReducedHomfly` by `intHomflyUnknot`. -/
@[simp] theorem intReducedHomfly_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    intReducedHomfly ⟨n + 1, BraidGroup.strandIncl b⟩ =
      intHomflyUnknot * intReducedHomfly ⟨n, b⟩ := by
  rw [intReducedHomfly_eq_iff_rat, map_mul, homflyMapRingHom_intHomflyUnknot,
    ringHomflyUnknot_eq_homflyUnknot, homflyMapRingHom_intReducedHomfly_rat,
    reducedHomfly_strandIncl]

/-- Strand inclusion multiplies `intHomfly` by `intHomflyUnknot`. -/
@[simp] theorem intHomfly_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    intHomfly ⟨n + 1, BraidGroup.strandIncl b⟩ = intHomflyUnknot * intHomfly ⟨n, b⟩ := by
  rw [intHomfly_def, intReducedHomfly_strandIncl, ← intHomfly_def]

/-- **Closed-braid skein uniqueness for `intReducedHomfly`** over `ℤ`. -/
theorem eq_intReducedHomfly_of_skein {F : MarkovBraid → ℤ[T;T⁻¹][T;T⁻¹]}
    (hF : ∀ β γ, MarkovEquiv β γ → F β = F γ)
    (hFs : ∀ n (c : BraidGroup (n + 1)) (i : Fin n),
      T 1 * F ⟨n, sigma (n := n + 1) i * c⟩ -
          T (-1) * F ⟨n, (sigma (n := n + 1) i)⁻¹ * c⟩ = C (T 1) * F ⟨n, c⟩)
    (hFι : ∀ n (b : BraidGroup (n + 1)), F ⟨n + 1, strandIncl b⟩ = intHomflyUnknot * F ⟨n, b⟩)
    (h₁ : F ⟨0, 1⟩ = 1) : F = intReducedHomfly :=
  eq_of_skein (genericUnit (LaurentPolynomial ℤ)) (C (T 1)) intHomflyUnknot hF
    (fun _ _ h ↦ h.intReducedHomfly_eq)
    (fun n c i ↦ by simpa only [smul_eq_mul, genericUnit_val, genericUnit_inv] using hFs n c i)
    (fun n c i ↦ by
      simpa only [smul_eq_mul, genericUnit_val, genericUnit_inv, one_mul] using
        intReducedHomfly_skein 1 c i)
    (fun n b ↦ by simpa only [smul_eq_mul] using hFι n b)
    (fun n b ↦ by simpa only [smul_eq_mul] using intReducedHomfly_strandIncl b) (h₁.trans (by simp))

/-- **Closed-braid skein uniqueness for `intHomfly`** over `ℤ`. -/
theorem eq_intHomfly_of_skein {F : MarkovBraid → LaurentPolynomial (LaurentPolynomial ℤ)}
    (hF : ∀ β γ, MarkovEquiv β γ → F β = F γ)
    (hFs : ∀ n (c : BraidGroup (n + 1)) (i : Fin n),
      T 1 * F ⟨n, sigma (n := n + 1) i * c⟩ -
          T (-1) * F ⟨n, (sigma (n := n + 1) i)⁻¹ * c⟩ = C (T 1) * F ⟨n, c⟩)
    (hFι : ∀ n (b : BraidGroup (n + 1)), F ⟨n + 1, strandIncl b⟩ = intHomflyUnknot * F ⟨n, b⟩)
    (h₁ : F ⟨0, 1⟩ = intHomflyUnknot) : F = intHomfly :=
  eq_of_skein (genericUnit (LaurentPolynomial ℤ)) (C (T 1)) intHomflyUnknot hF
    (fun _ _ h ↦ h.intHomfly_eq)
    (fun n c i ↦ by simpa only [smul_eq_mul, genericUnit_val, genericUnit_inv] using hFs n c i)
    (fun n c i ↦ by
      simpa only [smul_eq_mul, genericUnit_val, genericUnit_inv, one_mul] using
        intHomfly_skein 1 c i)
    (fun n b ↦ by simpa only [smul_eq_mul] using hFι n b)
    (fun n b ↦ by simpa only [smul_eq_mul] using intHomfly_strandIncl b) (h₁.trans (by simp))

/-- Nonvanishing of `intReducedHomfly` for every Markov braid. -/
theorem intReducedHomfly_ne_zero (β : MarkovBraid) : β.intReducedHomfly ≠ 0 := fun h ↦
  reducedHomfly_ne_zero ℚ β (by rw [← homflyMapRingHom_intReducedHomfly_rat, h, map_zero])

/-- Nonvanishing of `intHomfly` for every Markov braid. -/
theorem intHomfly_ne_zero (β : MarkovBraid) : β.intHomfly ≠ 0 := fun h ↦
  homfly_ne_zero ℚ β (by rw [← homflyMapRingHom_intHomfly_rat, h, map_zero])

/-- Total-degree parity invariance of `intReducedHomfly`. -/
@[simp] theorem homflyParityEquiv_intReducedHomfly (β : MarkovBraid) :
    homflyParityEquiv ℤ β.intReducedHomfly = β.intReducedHomfly := by
  apply homflyMapRingHom_injective (f := Int.castRingHom ℚ) Int.cast_injective
  rw [homflyMapRingHom_homflyParityEquiv, homflyMapRingHom_intReducedHomfly_rat,
    homflyParityEquiv_reducedHomfly]

/-- Total-degree parity invariance of `intHomfly`. -/
@[simp] theorem homflyParityEquiv_intHomfly (β : MarkovBraid) :
    homflyParityEquiv ℤ β.intHomfly = β.intHomfly := by
  rw [intHomfly_def, map_mul, homflyParityEquiv_intHomflyUnknot, homflyParityEquiv_intReducedHomfly]

/-- Mirror law for `intReducedHomfly`. -/
@[simp] theorem intReducedHomfly_mirror (β : MarkovBraid) :
    β.mirror.intReducedHomfly = homflyMirrorEquiv ℤ β.intReducedHomfly := by
  rw [intReducedHomfly_eq_iff_rat, homflyMapRingHom_homflyMirrorEquiv,
    homflyMapRingHom_intReducedHomfly_rat, reducedHomfly_mirror]

/-- Mirror law for `intHomfly`. -/
@[simp] theorem intHomfly_mirror (β : MarkovBraid) :
    β.mirror.intHomfly = homflyMirrorEquiv ℤ β.intHomfly := by
  rw [intHomfly_def, intHomfly_def, intReducedHomfly_mirror, map_mul,
    homflyMirrorEquiv_intHomflyUnknot]

/-- For an amphicheiral Markov braid, `intReducedHomfly` is fixed by `homflyMirrorEquiv ℤ`. -/
theorem IsAmphicheiral.homflyMirrorEquiv_intReducedHomfly {β : MarkovBraid}
    (h : β.IsAmphicheiral) : homflyMirrorEquiv ℤ β.intReducedHomfly = β.intReducedHomfly := by
  rw [← intReducedHomfly_mirror, ((isAmphicheiral_iff β).mp h).symm.intReducedHomfly_eq]

/-- Orientation-reversal invariance of `intReducedHomfly`. -/
@[simp] theorem intReducedHomfly_reverse (β : MarkovBraid) :
    β.reverse.intReducedHomfly = β.intReducedHomfly := by
  rw [intReducedHomfly_eq_iff_rat, homflyMapRingHom_intReducedHomfly_rat, reducedHomfly_reverse]

/-- Orientation-reversal invariance of `intHomfly`. -/
@[simp] theorem intHomfly_reverse (β : MarkovBraid) : β.reverse.intHomfly = β.intHomfly := by
  rw [intHomfly_def, intHomfly_def, intReducedHomfly_reverse]

/-- Connected-sum multiplicativity of `intReducedHomfly`. -/
@[simp] theorem intReducedHomfly_connectedSum (β₁ β₂ : MarkovBraid) :
    (β₁.connectedSum β₂).intReducedHomfly = β₁.intReducedHomfly * β₂.intReducedHomfly := by
  rw [intReducedHomfly_eq_iff_rat, map_mul, homflyMapRingHom_intReducedHomfly_rat,
    homflyMapRingHom_intReducedHomfly_rat, reducedHomfly_connectedSum]

/-- Connected-sum formula for `intHomfly`. -/
theorem intHomfly_connectedSum (β₁ β₂ : MarkovBraid) :
    (β₁.connectedSum β₂).intHomfly = β₁.intHomfly * β₂.intReducedHomfly := by
  rw [intHomfly_def, intReducedHomfly_connectedSum, ← mul_assoc, ← intHomfly_def]

/-- Disjoint-union formula for `intReducedHomfly`. -/
@[simp] theorem intReducedHomfly_disjointUnion (β₁ β₂ : MarkovBraid) :
    (β₁.disjointUnion β₂).intReducedHomfly =
      intHomflyUnknot * β₁.intReducedHomfly * β₂.intReducedHomfly := by
  rw [intReducedHomfly_eq_iff_rat, map_mul, map_mul, homflyMapRingHom_intHomflyUnknot,
    ringHomflyUnknot_eq_homflyUnknot, homflyMapRingHom_intReducedHomfly_rat,
    homflyMapRingHom_intReducedHomfly_rat, reducedHomfly_disjointUnion]

/-- Disjoint-union multiplicativity of `intHomfly`. -/
@[simp] theorem intHomfly_disjointUnion (β₁ β₂ : MarkovBraid) :
    (β₁.disjointUnion β₂).intHomfly = β₁.intHomfly * β₂.intHomfly := by
  rw [intHomfly_def, intReducedHomfly_disjointUnion, intHomfly_def, intHomfly_def]; ring

/-- Integral reduced HOMFLY-PT polynomial of the positive Hopf link `twoStrand 2`. -/
@[simp] theorem intReducedHomfly_twoStrand_two :
    (twoStrand 2).intReducedHomfly = T (-1) * C (T 1) + T (-2) * intHomflyUnknot := by
  rw [intReducedHomfly_eq_iff_rat, twoStrand_def,
    show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, reducedHomfly_sigma_pow_two]
  simp only [map_add, map_mul, homflyMapRingHom_T, homflyMapRingHom_C_T,
    homflyMapRingHom_intHomflyUnknot, ringHomflyUnknot_eq_homflyUnknot]; rfl

/-- Integral reduced HOMFLY-PT polynomial of the right-handed trefoil `twoStrand 3`. -/
@[simp] theorem intReducedHomfly_twoStrand_three :
    (twoStrand 3).intReducedHomfly = T (-2) * C (T 2) + 2 * T (-2) - T (-4) := by
  rw [intReducedHomfly_eq_iff_rat, reducedHomfly_twoStrand_three]
  simp only [map_sub, map_add, map_mul, map_ofNat, homflyMapRingHom_T, homflyMapRingHom_C_T]

/-- Integral reduced HOMFLY-PT polynomial of the left-handed trefoil `twoStrand (-3)`. -/
@[simp] theorem intReducedHomfly_twoStrand_neg_three :
    (twoStrand (-3)).intReducedHomfly = T 2 * C (T 2) + 2 * T 2 - T 4 := by
  rw [intReducedHomfly_eq_iff_rat, reducedHomfly_twoStrand_neg_three]
  simp only [map_sub, map_add, map_mul, map_ofNat, homflyMapRingHom_T, homflyMapRingHom_C_T]

/-- Integral reduced HOMFLY-PT polynomial of `figureEightBraid`. -/
@[simp] theorem intReducedHomfly_figureEightBraid :
    figureEightBraid.intReducedHomfly = T 2 + T (-2) - C (T 2) - 1 := by
  rw [intReducedHomfly_eq_iff_rat, reducedHomfly_figureEightBraid]
  simp only [map_sub, map_add, map_one, homflyMapRingHom_T, homflyMapRingHom_C_T]

end MarkovBraid

/-! ### 4. Universal ring HOMFLY-PT, characteristic-free field bridge, and quotient descent -/

namespace MarkovBraid

open BraidGroup KnotTheory LaurentPolynomial

/-- The **universal reduced HOMFLY-PT polynomial** $P_R(\beta)$ over any commutative ring $R$,
defined by scalar extension from `ℤ` along `Int.castRingHom R`. -/
def ringReducedHomfly (R : Type*) [CommRing R] (β : MarkovBraid) :
    LaurentPolynomial (LaurentPolynomial R) :=
  homflyMapRingHom (Int.castRingHom R) β.intReducedHomfly

/-- Defining equation for `TauCeti.MarkovBraid.ringReducedHomfly`. -/
theorem ringReducedHomfly_def (R : Type*) [CommRing R] (β : MarkovBraid) :
    β.ringReducedHomfly R = homflyMapRingHom (Int.castRingHom R) β.intReducedHomfly := (rfl)

/-- The **universal unreduced HOMFLY-PT polynomial** $\widetilde{P}_R(\beta)$ over any commutative
ring $R$, defined by scalar extension from `ℤ` along `Int.castRingHom R`. -/
def ringHomfly (R : Type*) [CommRing R] (β : MarkovBraid) : R[T;T⁻¹][T;T⁻¹] :=
  homflyMapRingHom (Int.castRingHom R) β.intHomfly

/-- Defining equation for `TauCeti.MarkovBraid.ringHomfly`. -/
theorem ringHomfly_def (R : Type*) [CommRing R] (β : MarkovBraid) :
    β.ringHomfly R = homflyMapRingHom (Int.castRingHom R) β.intHomfly := (rfl)

/-- Over `ℤ`, `ringReducedHomfly ℤ` recovers `intReducedHomfly`. -/
@[simp, grind =] theorem ringReducedHomfly_int (β : MarkovBraid) :
    β.ringReducedHomfly ℤ = β.intReducedHomfly := by
  rw [ringReducedHomfly_def, RingHom.ext_int (Int.castRingHom ℤ) (RingHom.id ℤ),
    homflyMapRingHom_id]; rfl

/-- Over `ℤ`, `ringHomfly ℤ` recovers `intHomfly`. -/
@[simp, grind =] theorem ringHomfly_int (β : MarkovBraid) : β.ringHomfly ℤ = β.intHomfly := by
  rw [ringHomfly_def, RingHom.ext_int (Int.castRingHom ℤ) (RingHom.id ℤ), homflyMapRingHom_id]; rfl

/-- Multiplying `β.ringReducedHomfly R` by `ringHomflyUnknot R` yields `β.ringHomfly R`. -/
@[simp, grind =] theorem ringHomflyUnknot_mul_ringReducedHomfly (R : Type*) [CommRing R]
    (β : MarkovBraid) : ringHomflyUnknot R * β.ringReducedHomfly R = β.ringHomfly R := by
  rw [ringReducedHomfly_def, ringHomfly_def, ← homflyMapRingHom_intHomflyUnknot (Int.castRingHom R),
    ← map_mul, intHomflyUnknot_mul_intReducedHomfly]

/-- Over **every** commutative ring `R`, `β.ringReducedHomfly R = P` if and only if
`ringHomflyUnknot R * P = β.ringHomfly R`. -/
theorem ringReducedHomfly_eq_iff {R : Type*} [CommRing R] {β : MarkovBraid}
    {P : LaurentPolynomial (LaurentPolynomial R)} :
    β.ringReducedHomfly R = P ↔ ringHomflyUnknot R * P = β.ringHomfly R := by
  rw [← ringHomflyUnknot_mul_ringReducedHomfly R β, (isRegular_ringHomflyUnknot R).left.eq_iff,
    eq_comm]

/-- Functoriality of `ringReducedHomfly` along any ring homomorphism `f : R →+* S`. -/
@[simp, grind =] theorem homflyMapRingHom_ringReducedHomfly {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (β : MarkovBraid) :
    homflyMapRingHom f (β.ringReducedHomfly R) = β.ringReducedHomfly S := by
  rw [ringReducedHomfly_def, ringReducedHomfly_def, homflyMapRingHom_homflyMapRingHom,
    RingHom.ext_int (f.comp (Int.castRingHom R)) (Int.castRingHom S)]

/-- Functoriality of `ringHomfly` along any ring homomorphism `f : R →+* S`. -/
@[simp, grind =] theorem homflyMapRingHom_ringHomfly {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (β : MarkovBraid) :
    homflyMapRingHom f (β.ringHomfly R) = β.ringHomfly S := by
  rw [ringHomfly_def, ringHomfly_def, homflyMapRingHom_homflyMapRingHom,
    RingHom.ext_int (f.comp (Int.castRingHom R)) (Int.castRingHom S)]

end MarkovBraid

/-- Markov invariance of `ringReducedHomfly R`. -/
theorem MarkovEquiv.ringReducedHomfly_eq (R : Type*) [CommRing R] {β γ : MarkovBraid}
    (h : MarkovEquiv β γ) : β.ringReducedHomfly R = γ.ringReducedHomfly R := by
  rw [MarkovBraid.ringReducedHomfly_def, MarkovBraid.ringReducedHomfly_def, h.intReducedHomfly_eq]

/-- Markov invariance of `ringHomfly R`. -/
theorem MarkovEquiv.ringHomfly_eq (R : Type*) [CommRing R] {β γ : MarkovBraid}
    (h : MarkovEquiv β γ) : β.ringHomfly R = γ.ringHomfly R := by
  rw [MarkovBraid.ringHomfly_def, MarkovBraid.ringHomfly_def, h.intHomfly_eq]

namespace MarkovBraid

open BraidGroup KnotTheory LaurentPolynomial PaperLib.KnotTheory PaperLib.MarkovBraid

/-- Oriented HOMFLY-PT skein relation for `ringReducedHomfly R` over any commutative ring `R`. -/
theorem ringReducedHomfly_skein (R : Type*) [CommRing R] {n : ℕ} (b c : BraidGroup (n + 1))
    (i : Fin n) :
    T 1 * ringReducedHomfly R ⟨n, b * BraidGroup.sigma (n := n + 1) i * c⟩ -
        T (-1) * ringReducedHomfly R ⟨n, b * (BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩ =
      C (T 1) * ringReducedHomfly R ⟨n, b * c⟩ := by
  simpa only [ringReducedHomfly_def, map_sub, map_mul, homflyMapRingHom_T, homflyMapRingHom_C_T]
    using congrArg (homflyMapRingHom (Int.castRingHom R)) (intReducedHomfly_skein b c i)

/-- Oriented HOMFLY-PT skein relation for `ringHomfly R` over any commutative ring `R`. -/
theorem ringHomfly_skein (R : Type*) [CommRing R] {n : ℕ} (b c : BraidGroup (n + 1)) (i : Fin n) :
    T 1 * ringHomfly R ⟨n, b * BraidGroup.sigma (n := n + 1) i * c⟩ -
        T (-1) * ringHomfly R ⟨n, b * (BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩ =
      C (T 1) * ringHomfly R ⟨n, b * c⟩ := by
  simpa only [ringHomfly_def, map_sub, map_mul, homflyMapRingHom_T, homflyMapRingHom_C_T]
    using congrArg (homflyMapRingHom (Int.castRingHom R)) (intHomfly_skein b c i)

/-- Reduced universal HOMFLY-PT polynomial of the `(n + 1)`-component trivial braid `⟨n, 1⟩`. -/
@[simp] theorem ringReducedHomfly_one (R : Type*) [CommRing R] (n : ℕ) :
    ringReducedHomfly R ⟨n, 1⟩ = ringHomflyUnknot R ^ n := by
  rw [ringReducedHomfly_def, intReducedHomfly_one, map_pow, homflyMapRingHom_intHomflyUnknot]

/-- Unreduced universal HOMFLY-PT polynomial of the `(n + 1)`-component trivial braid `⟨n, 1⟩`. -/
@[simp] theorem ringHomfly_one (R : Type*) [CommRing R] (n : ℕ) :
    ringHomfly R ⟨n, 1⟩ = ringHomflyUnknot R ^ (n + 1) := by
  rw [ringHomfly_def, intHomfly_one, map_pow, homflyMapRingHom_intHomflyUnknot]

/-- Reduced universal HOMFLY-PT polynomial of any one-strand braid is `1`. -/
@[simp] theorem ringReducedHomfly_one_strand (R : Type*) [CommRing R] (b : BraidGroup 1) :
    ringReducedHomfly R ⟨0, b⟩ = 1 := by
  rw [BraidGroup.eq_one_of_le_one le_rfl b, ringReducedHomfly_one, pow_zero]

/-- Unreduced universal HOMFLY-PT polynomial of any one-strand braid is `ringHomflyUnknot R`. -/
@[simp] theorem ringHomfly_one_strand (R : Type*) [CommRing R] (b : BraidGroup 1) :
    ringHomfly R ⟨0, b⟩ = ringHomflyUnknot R := by
  rw [BraidGroup.eq_one_of_le_one le_rfl b, ringHomfly_one, pow_one]

/-- Strand inclusion multiplies `ringReducedHomfly R` by `ringHomflyUnknot R`. -/
@[simp] theorem ringReducedHomfly_strandIncl (R : Type*) [CommRing R] {n : ℕ}
    (b : BraidGroup (n + 1)) : ringReducedHomfly R ⟨n + 1, BraidGroup.strandIncl b⟩ =
      ringHomflyUnknot R * ringReducedHomfly R ⟨n, b⟩ := by
  rw [ringReducedHomfly_def, intReducedHomfly_strandIncl, map_mul, homflyMapRingHom_intHomflyUnknot,
    ← ringReducedHomfly_def]

/-- Strand inclusion multiplies `ringHomfly R` by `ringHomflyUnknot R`. -/
@[simp] theorem ringHomfly_strandIncl (R : Type*) [CommRing R] {n : ℕ} (b : BraidGroup (n + 1)) :
    ringHomfly R ⟨n + 1, BraidGroup.strandIncl b⟩ = ringHomflyUnknot R * ringHomfly R ⟨n, b⟩ := by
  rw [ringHomfly_def, intHomfly_strandIncl, map_mul, homflyMapRingHom_intHomflyUnknot,
    ← ringHomfly_def]

/-- Total-degree parity invariance of `ringReducedHomfly R`. -/
@[simp] theorem homflyParityEquiv_ringReducedHomfly (R : Type*) [CommRing R] (β : MarkovBraid) :
    homflyParityEquiv R (β.ringReducedHomfly R) = β.ringReducedHomfly R := by
  rw [ringReducedHomfly_def, ← homflyMapRingHom_homflyParityEquiv,
    homflyParityEquiv_intReducedHomfly]

/-- Total-degree parity invariance of `ringHomfly R`. -/
@[simp] theorem homflyParityEquiv_ringHomfly (R : Type*) [CommRing R] (β : MarkovBraid) :
    homflyParityEquiv R (β.ringHomfly R) = β.ringHomfly R := by
  rw [ringHomfly_def, ← homflyMapRingHom_homflyParityEquiv, homflyParityEquiv_intHomfly]

/-- Mirror law for `ringReducedHomfly R`. -/
@[simp] theorem ringReducedHomfly_mirror (R : Type*) [CommRing R] (β : MarkovBraid) :
    β.mirror.ringReducedHomfly R = homflyMirrorEquiv R (β.ringReducedHomfly R) := by
  rw [ringReducedHomfly_def, ringReducedHomfly_def, intReducedHomfly_mirror,
    homflyMapRingHom_homflyMirrorEquiv]

/-- Mirror law for `ringHomfly R`. -/
@[simp] theorem ringHomfly_mirror (R : Type*) [CommRing R] (β : MarkovBraid) :
    β.mirror.ringHomfly R = homflyMirrorEquiv R (β.ringHomfly R) := by
  rw [ringHomfly_def, ringHomfly_def, intHomfly_mirror, homflyMapRingHom_homflyMirrorEquiv]

/-- Orientation-reversal invariance of `ringReducedHomfly R`. -/
@[simp] theorem ringReducedHomfly_reverse (R : Type*) [CommRing R] (β : MarkovBraid) :
    β.reverse.ringReducedHomfly R = β.ringReducedHomfly R := by
  rw [ringReducedHomfly_def, ringReducedHomfly_def, intReducedHomfly_reverse]

/-- Orientation-reversal invariance of `ringHomfly R`. -/
@[simp] theorem ringHomfly_reverse (R : Type*) [CommRing R] (β : MarkovBraid) :
    β.reverse.ringHomfly R = β.ringHomfly R := by
  rw [ringHomfly_def, ringHomfly_def, intHomfly_reverse]

/-- Connected-sum multiplicativity of `ringReducedHomfly R`. -/
@[simp] theorem ringReducedHomfly_connectedSum (R : Type*) [CommRing R] (β₁ β₂ : MarkovBraid) :
    (β₁.connectedSum β₂).ringReducedHomfly R = β₁.ringReducedHomfly R * β₂.ringReducedHomfly R := by
  rw [ringReducedHomfly_def, intReducedHomfly_connectedSum, map_mul, ← ringReducedHomfly_def,
    ← ringReducedHomfly_def]

/-- Connected-sum formula for `ringHomfly R`. -/
theorem ringHomfly_connectedSum (R : Type*) [CommRing R] (β₁ β₂ : MarkovBraid) :
    (β₁.connectedSum β₂).ringHomfly R = β₁.ringHomfly R * β₂.ringReducedHomfly R := by
  rw [ringHomfly_def, intHomfly_connectedSum, map_mul, ← ringHomfly_def, ← ringReducedHomfly_def]

/-- Disjoint-union formula for `ringReducedHomfly R`. -/
@[simp] theorem ringReducedHomfly_disjointUnion (R : Type*) [CommRing R] (β₁ β₂ : MarkovBraid) :
    (β₁.disjointUnion β₂).ringReducedHomfly R =
      ringHomflyUnknot R * β₁.ringReducedHomfly R * β₂.ringReducedHomfly R := by
  rw [ringReducedHomfly_def, intReducedHomfly_disjointUnion, map_mul, map_mul,
    homflyMapRingHom_intHomflyUnknot, ← ringReducedHomfly_def, ← ringReducedHomfly_def]

/-- Disjoint-union multiplicativity of `ringHomfly R`. -/
@[simp] theorem ringHomfly_disjointUnion (R : Type*) [CommRing R] (β₁ β₂ : MarkovBraid) :
    (β₁.disjointUnion β₂).ringHomfly R = β₁.ringHomfly R * β₂.ringHomfly R := by
  rw [ringHomfly_def, intHomfly_disjointUnion, map_mul, ← ringHomfly_def, ← ringHomfly_def]

/-- **Closed-braid skein uniqueness for `ringReducedHomfly R`** over any commutative ring `R`. -/
theorem eq_ringReducedHomfly_of_skein {R : Type*} [CommRing R]
    {F : MarkovBraid → LaurentPolynomial (LaurentPolynomial R)}
    (hF : ∀ β γ, MarkovEquiv β γ → F β = F γ)
    (hFs : ∀ n (c : BraidGroup (n + 1)) (i : Fin n),
      T 1 * F ⟨n, sigma (n := n + 1) i * c⟩ -
          T (-1) * F ⟨n, (sigma (n := n + 1) i)⁻¹ * c⟩ = C (T 1) * F ⟨n, c⟩)
    (hFι : ∀ n (b : BraidGroup (n + 1)), F ⟨n + 1, strandIncl b⟩ = ringHomflyUnknot R * F ⟨n, b⟩)
    (h₁ : F ⟨0, 1⟩ = 1) : F = fun β ↦ β.ringReducedHomfly R :=
  eq_of_skein (genericUnit (LaurentPolynomial R)) (C (T 1)) (ringHomflyUnknot R) hF
    (fun _ _ h ↦ h.ringReducedHomfly_eq R)
    (fun n c i ↦ by simpa only [smul_eq_mul, genericUnit_val, genericUnit_inv] using hFs n c i)
    (fun n c i ↦ by
      simpa only [smul_eq_mul, genericUnit_val, genericUnit_inv, one_mul] using
        ringReducedHomfly_skein R 1 c i)
    (fun n b ↦ by simpa only [smul_eq_mul] using hFι n b)
    (fun n b ↦ by simpa only [smul_eq_mul] using ringReducedHomfly_strandIncl R b)
    (h₁.trans (by simp))

/-- **Closed-braid skein uniqueness for `ringHomfly R`** over any commutative ring `R`. -/
theorem eq_ringHomfly_of_skein {R : Type*} [CommRing R]
    {F : MarkovBraid → LaurentPolynomial (LaurentPolynomial R)}
    (hF : ∀ β γ, MarkovEquiv β γ → F β = F γ)
    (hFs : ∀ n (c : BraidGroup (n + 1)) (i : Fin n),
      T 1 * F ⟨n, sigma (n := n + 1) i * c⟩ -
          T (-1) * F ⟨n, (sigma (n := n + 1) i)⁻¹ * c⟩ = C (T 1) * F ⟨n, c⟩)
    (hFι : ∀ n (b : BraidGroup (n + 1)), F ⟨n + 1, strandIncl b⟩ = ringHomflyUnknot R * F ⟨n, b⟩)
    (h₁ : F ⟨0, 1⟩ = ringHomflyUnknot R) : F = fun β ↦ β.ringHomfly R :=
  eq_of_skein (genericUnit (LaurentPolynomial R)) (C (T 1)) (ringHomflyUnknot R) hF
    (fun _ _ h ↦ h.ringHomfly_eq R)
    (fun n c i ↦ by simpa only [smul_eq_mul, genericUnit_val, genericUnit_inv] using hFs n c i)
    (fun n c i ↦ by
      simpa only [smul_eq_mul, genericUnit_val, genericUnit_inv, one_mul] using
        ringHomfly_skein R 1 c i)
    (fun n b ↦ by simpa only [smul_eq_mul] using hFι n b)
    (fun n b ↦ by simpa only [smul_eq_mul] using ringHomfly_strandIncl R b)
    (h₁.trans (by simp))

/-- **Characteristic-free field bridge for reduced HOMFLY-PT**: over **every** field `K` (in any
characteristic), `β.ringReducedHomfly K` equals `β.reducedHomfly K`. -/
@[simp, grind =] theorem ringReducedHomfly_eq_reducedHomfly (K : Type*) [Field K]
    (β : MarkovBraid) : β.ringReducedHomfly K = β.reducedHomfly K :=
  congrFun (eq_reducedHomfly_of_skein (K := K) (F := fun γ ↦ γ.ringReducedHomfly K)
    (fun _ _ h ↦ h.ringReducedHomfly_eq K)
    (fun n c i ↦ by simpa only [one_mul] using ringReducedHomfly_skein K 1 c i)
    (fun n b ↦ by rw [ringReducedHomfly_strandIncl, ringHomflyUnknot_eq_homflyUnknot]) (by simp)) β

/-- **Characteristic-free field bridge for unreduced HOMFLY-PT**: over **every** field `K` (in any
characteristic), `β.ringHomfly K` equals `β.homfly K`. -/
@[simp, grind =] theorem ringHomfly_eq_homfly (K : Type*) [Field K] (β : MarkovBraid) :
    β.ringHomfly K = β.homfly K := by
  rw [← ringHomflyUnknot_mul_ringReducedHomfly, ringHomflyUnknot_eq_homflyUnknot,
    ringReducedHomfly_eq_reducedHomfly, homflyUnknot_mul_reducedHomfly]

/-- Reducing `β.intReducedHomfly` into any field `K` recovers `β.reducedHomfly K`. -/
@[simp, grind =] theorem homflyMapRingHom_intReducedHomfly (K : Type*) [Field K] (β : MarkovBraid) :
    homflyMapRingHom (Int.castRingHom K) β.intReducedHomfly = β.reducedHomfly K :=
  ringReducedHomfly_eq_reducedHomfly K β

/-- Reducing `β.intHomfly` into any field `K` recovers `β.homfly K`. -/
@[simp, grind =] theorem homflyMapRingHom_intHomfly (K : Type*) [Field K] (β : MarkovBraid) :
    homflyMapRingHom (Int.castRingHom K) β.intHomfly = β.homfly K := ringHomfly_eq_homfly K β

/-- Functoriality of `reducedHomfly` along any field homomorphism `φ : K →+* L`. -/
@[simp, grind =] theorem homflyMapRingHom_reducedHomfly {K L : Type*} [Field K] [Field L]
    (φ : K →+* L) (β : MarkovBraid) :
    homflyMapRingHom φ (β.reducedHomfly K) = β.reducedHomfly L := by
  rw [← ringReducedHomfly_eq_reducedHomfly K, homflyMapRingHom_ringReducedHomfly,
    ringReducedHomfly_eq_reducedHomfly]

/-- Functoriality of `homfly` along any field homomorphism `φ : K →+* L`. -/
@[simp, grind =] theorem homflyMapRingHom_homfly {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (β : MarkovBraid) : homflyMapRingHom φ (β.homfly K) = β.homfly L := by
  rw [← ringHomfly_eq_homfly K, homflyMapRingHom_ringHomfly, ringHomfly_eq_homfly]

private theorem coeff_homflyMapRingHom_eq_zero_iff_of_injective {R S : Type*} [CommSemiring R]
    [CommSemiring S] {f : R →+* S} (hf : Function.Injective f) (P : R[T;T⁻¹][T;T⁻¹]) (j : ℤ) :
    (homflyMapRingHom f P).coeff j = 0 ↔ P.coeff j = 0 :=
  ⟨fun h ↦ by
    ext k; apply hf
    simpa [coeff_homflyMapRingHom] using congrArg (fun p : LaurentPolynomial S ↦ p.coeff k) h,
   fun h ↦ by ext k; simp [coeff_homflyMapRingHom, h]⟩

/-- Field homomorphisms preserve the $a$-support of `reducedHomfly`. -/
theorem support_coeff_reducedHomfly_eq {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (β : MarkovBraid) : (β.reducedHomfly K).coeff.support = (β.reducedHomfly L).coeff.support := by
  ext j; simp only [Finsupp.mem_support_iff, ne_eq, ← homflyMapRingHom_reducedHomfly φ β,
    coeff_homflyMapRingHom_eq_zero_iff_of_injective φ.injective]

/-- Over any commutative ring `R`, the $a$-support of `ringReducedHomfly R` is contained in that of
`intReducedHomfly`. -/
theorem support_coeff_ringReducedHomfly_subset_int (R : Type*) [CommRing R] (β : MarkovBraid) :
    (β.ringReducedHomfly R).coeff.support ⊆ β.intReducedHomfly.coeff.support := fun j hj ↦ by
  rw [Finsupp.mem_support_iff] at hj ⊢; intro h0; apply hj; rw [ringReducedHomfly_def]; ext k
  rw [coeff_homflyMapRingHom, h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, map_zero,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

/-- Over any field `K`, the $a$-support of `reducedHomfly K` is contained in that of
`intReducedHomfly`. -/
theorem support_coeff_reducedHomfly_subset_int (K : Type*) [Field K] (β : MarkovBraid) :
    (β.reducedHomfly K).coeff.support ⊆ β.intReducedHomfly.coeff.support := by
  rw [← β.ringReducedHomfly_eq_reducedHomfly K]
  exact β.support_coeff_ringReducedHomfly_subset_int K

/-- Over every characteristic-zero field `K`, `β.reducedHomfly K` has the exact same $a$-support as
`β.intReducedHomfly`. -/
@[simp] theorem support_coeff_reducedHomfly_eq_int (K : Type*) [Field K] [CharZero K]
    (β : MarkovBraid) : (β.reducedHomfly K).coeff.support = β.intReducedHomfly.coeff.support := by
  rw [← support_coeff_reducedHomfly_eq (Rat.castHom K) β]
  ext j; simp only [Finsupp.mem_support_iff, ne_eq, ← homflyMapRingHom_intReducedHomfly_rat β,
    coeff_homflyMapRingHom_eq_zero_iff_of_injective (f := Int.castRingHom ℚ) Int.cast_injective]

/-- Field homomorphisms preserve the minimum HOMFLY $a$-exponent `homflyMinExp`. -/
theorem homflyMinExp_eq_of_ringHom {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (β : MarkovBraid) : homflyMinExp K β = homflyMinExp L β := by
  simp only [homflyMinExp_def, support_coeff_reducedHomfly_eq φ β]

/-- Field homomorphisms preserve the maximum HOMFLY $a$-exponent `homflyMaxExp`. -/
theorem homflyMaxExp_eq_of_ringHom {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (β : MarkovBraid) : homflyMaxExp K β = homflyMaxExp L β := by
  simp only [homflyMaxExp_def, support_coeff_reducedHomfly_eq φ β]

/-- Field homomorphisms preserve the HOMFLY $a$-spread `homflySpread`. -/
theorem homflySpread_eq_of_ringHom {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (β : MarkovBraid) : homflySpread K β = homflySpread L β := by
  rw [homflySpread_def, homflySpread_def, homflyMaxExp_eq_of_ringHom φ,
    homflyMinExp_eq_of_ringHom φ]

/-- Over every characteristic-zero field `K`, `homflyMinExp K β` agrees with `homflyMinExp ℚ β`. -/
@[simp] theorem homflyMinExp_eq_rat (K : Type*) [Field K] [CharZero K] (β : MarkovBraid) :
    homflyMinExp K β = homflyMinExp ℚ β := (β.homflyMinExp_eq_of_ringHom (Rat.castHom K)).symm

/-- Over every characteristic-zero field `K`, `homflyMaxExp K β` agrees with `homflyMaxExp ℚ β`. -/
@[simp] theorem homflyMaxExp_eq_rat (K : Type*) [Field K] [CharZero K] (β : MarkovBraid) :
    homflyMaxExp K β = homflyMaxExp ℚ β := (β.homflyMaxExp_eq_of_ringHom (Rat.castHom K)).symm

/-- Over every characteristic-zero field `K`, `homflySpread K β` agrees with `homflySpread ℚ β`. -/
@[simp] theorem homflySpread_eq_rat (K : Type*) [Field K] [CharZero K] (β : MarkovBraid) :
    homflySpread K β = homflySpread ℚ β := (β.homflySpread_eq_of_ringHom (Rat.castHom K)).symm

private theorem coeff_reducedHomfly_rat_ne_zero_of_ne_zero (K : Type*) [Field K]
    {β : MarkovBraid} {j : ℤ} (hj : (β.reducedHomfly K).coeff j ≠ 0) :
    (β.reducedHomfly ℚ).coeff j ≠ 0 := by
  have hint : β.intReducedHomfly.coeff j ≠ 0 := fun h0 ↦ hj (by
    rw [← homflyMapRingHom_intReducedHomfly K β]; ext k
    rw [coeff_homflyMapRingHom, h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, map_zero,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply])
  rwa [← homflyMapRingHom_intReducedHomfly_rat β, ne_eq,
    coeff_homflyMapRingHom_eq_zero_iff_of_injective Int.cast_injective]

/-- **Characteristic comparison for `homflyMinExp`**: for every field `K`,
`homflyMinExp ℚ β ≤ homflyMinExp K β`. -/
theorem homflyMinExp_rat_le (K : Type*) [Field K] (β : MarkovBraid) :
    homflyMinExp ℚ β ≤ homflyMinExp K β :=
  homflyMinExp_le_of_coeff_ne_zero
    (coeff_reducedHomfly_rat_ne_zero_of_ne_zero K (coeff_reducedHomfly_homflyMinExp_ne_zero K β))

/-- **Characteristic comparison for `homflyMaxExp`**: for every field `K`,
`homflyMaxExp K β ≤ homflyMaxExp ℚ β`. -/
theorem homflyMaxExp_le_rat (K : Type*) [Field K] (β : MarkovBraid) :
    homflyMaxExp K β ≤ homflyMaxExp ℚ β :=
  le_homflyMaxExp_of_coeff_ne_zero
    (coeff_reducedHomfly_rat_ne_zero_of_ne_zero K (coeff_reducedHomfly_homflyMaxExp_ne_zero K β))

/-- **Characteristic comparison for `homflySpread`**: for every field `K`,
`homflySpread K β ≤ homflySpread ℚ β`. -/
theorem homflySpread_le_rat (K : Type*) [Field K] (β : MarkovBraid) :
    homflySpread K β ≤ homflySpread ℚ β := by
  have hmin := β.homflyMinExp_rat_le K; have hmax := β.homflyMaxExp_le_rat K
  exact Int.ofNat_le.mp (by rw [natCast_homflySpread, natCast_homflySpread]; omega)

/-- **Universal nonvanishing of `ringReducedHomfly`** over every nontrivial commutative ring `R`. -/
theorem ringReducedHomfly_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (β : MarkovBraid) :
    β.ringReducedHomfly R ≠ 0 := by
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal R; let _ := Ideal.Quotient.field 𝔪; intro h0
  have hmap := congrArg (homflyMapRingHom (Ideal.Quotient.mk 𝔪)) h0
  rw [homflyMapRingHom_ringReducedHomfly, ringReducedHomfly_eq_reducedHomfly, map_zero] at hmap
  exact reducedHomfly_ne_zero (R ⧸ 𝔪) β hmap

/-- **Universal nonvanishing of `ringHomfly`** over every nontrivial commutative ring `R`. -/
theorem ringHomfly_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (β : MarkovBraid) :
    β.ringHomfly R ≠ 0 := by
  rw [← ringHomflyUnknot_mul_ringReducedHomfly]; exact fun h0 ↦ β.ringReducedHomfly_ne_zero R
    ((isRegular_ringHomflyUnknot R).left (h0.trans (mul_zero _).symm))

end MarkovBraid

namespace MarkovQuotient

open KnotTheory LaurentPolynomial PaperLib PaperLib.KnotTheory PaperLib.MarkovQuotient

/-- The integral reduced HOMFLY-PT polynomial descended to `MarkovQuotient`. -/
def intReducedHomfly (x : MarkovQuotient) : ℤ[T;T⁻¹][T;T⁻¹] :=
  Quotient.liftOn x MarkovBraid.intReducedHomfly fun _ _ h ↦ h.intReducedHomfly_eq

/-- Defining equation for `TauCeti.MarkovQuotient.intReducedHomfly`. -/
theorem intReducedHomfly_def (x : MarkovQuotient) : intReducedHomfly x =
      Quotient.liftOn x MarkovBraid.intReducedHomfly fun _ _ h ↦ h.intReducedHomfly_eq := (rfl)

/-- Evaluating `MarkovQuotient.intReducedHomfly` on a representative `toMarkovQuotient β`. -/
@[simp, grind =] theorem intReducedHomfly_toMarkovQuotient (β : MarkovBraid) :
    intReducedHomfly (PaperLib.MarkovBraid.toMarkovQuotient β) = β.intReducedHomfly := (rfl)

/-- The integral unreduced HOMFLY-PT polynomial descended to `MarkovQuotient`. -/
def intHomfly (x : MarkovQuotient) : ℤ[T;T⁻¹][T;T⁻¹] :=
  Quotient.liftOn x MarkovBraid.intHomfly fun _ _ h ↦ h.intHomfly_eq

/-- Defining equation for `TauCeti.MarkovQuotient.intHomfly`. -/
theorem intHomfly_def (x : MarkovQuotient) :
    intHomfly x = Quotient.liftOn x MarkovBraid.intHomfly fun _ _ h ↦ h.intHomfly_eq := (rfl)

/-- Evaluating `MarkovQuotient.intHomfly` on a representative `toMarkovQuotient β`. -/
@[simp, grind =] theorem intHomfly_toMarkovQuotient (β : MarkovBraid) :
    intHomfly (PaperLib.MarkovBraid.toMarkovQuotient β) = β.intHomfly := (rfl)

/-- The universal reduced HOMFLY-PT polynomial over `R` descended to `MarkovQuotient`. -/
def ringReducedHomfly (R : Type*) [CommRing R] (x : MarkovQuotient) :
    LaurentPolynomial (LaurentPolynomial R) :=
  Quotient.liftOn x (fun β ↦ β.ringReducedHomfly R) fun _ _ h ↦ h.ringReducedHomfly_eq R

/-- Defining equation for `TauCeti.MarkovQuotient.ringReducedHomfly`. -/
theorem ringReducedHomfly_def (R : Type*) [CommRing R] (x : MarkovQuotient) :
    ringReducedHomfly R x =
    Quotient.liftOn x (fun β ↦ β.ringReducedHomfly R) fun _ _ h ↦ h.ringReducedHomfly_eq R := (rfl)

/-- Evaluating `MarkovQuotient.ringReducedHomfly R` on a representative `toMarkovQuotient β`. -/
@[simp, grind =] theorem ringReducedHomfly_toMarkovQuotient (R : Type*) [CommRing R]
    (β : MarkovBraid) :
    ringReducedHomfly R (PaperLib.MarkovBraid.toMarkovQuotient β) = β.ringReducedHomfly R := (rfl)

/-- The universal unreduced HOMFLY-PT polynomial over `R` descended to `MarkovQuotient`. -/
def ringHomfly (R : Type*) [CommRing R] (x : MarkovQuotient) :
    LaurentPolynomial (LaurentPolynomial R) :=
  Quotient.liftOn x (fun β ↦ β.ringHomfly R) fun _ _ h ↦ h.ringHomfly_eq R

/-- Defining equation for `TauCeti.MarkovQuotient.ringHomfly`. -/
theorem ringHomfly_def (R : Type*) [CommRing R] (x : MarkovQuotient) : ringHomfly R x =
      Quotient.liftOn x (fun β ↦ β.ringHomfly R) fun _ _ h ↦ h.ringHomfly_eq R := (rfl)

/-- Evaluating `MarkovQuotient.ringHomfly R` on a representative `toMarkovQuotient β`. -/
@[simp, grind =] theorem ringHomfly_toMarkovQuotient (R : Type*) [CommRing R] (β : MarkovBraid) :
    ringHomfly R (PaperLib.MarkovBraid.toMarkovQuotient β) = β.ringHomfly R := (rfl)

/-- The field-level reduced HOMFLY-PT polynomial descended to `MarkovQuotient`. -/
def reducedHomfly (K : Type*) [Field K] (x : MarkovQuotient) :
    LaurentPolynomial (LaurentPolynomial K) :=
  Quotient.liftOn x (fun β ↦ β.reducedHomfly K) fun _ _ h ↦ h.reducedHomfly_eq K

/-- Defining equation for `TauCeti.MarkovQuotient.reducedHomfly`. -/
theorem reducedHomfly_def (K : Type*) [Field K] (x : MarkovQuotient) : reducedHomfly K x =
      Quotient.liftOn x (fun β ↦ β.reducedHomfly K) fun _ _ h ↦ h.reducedHomfly_eq K := (rfl)

/-- Evaluating `MarkovQuotient.reducedHomfly K` on a representative `toMarkovQuotient β`. -/
@[simp, grind =] theorem reducedHomfly_toMarkovQuotient (K : Type*) [Field K] (β : MarkovBraid) :
    reducedHomfly K (PaperLib.MarkovBraid.toMarkovQuotient β) = β.reducedHomfly K := (rfl)

/-- The field-level unreduced HOMFLY-PT polynomial descended to `MarkovQuotient`. -/
def homfly (K : Type*) [Field K] (x : MarkovQuotient) :
    LaurentPolynomial (LaurentPolynomial K) :=
  Quotient.liftOn x (fun β ↦ β.homfly K) fun _ _ h ↦ h.homfly_eq K

/-- Defining equation for `TauCeti.MarkovQuotient.homfly`. -/
theorem homfly_def (K : Type*) [Field K] (x : MarkovQuotient) :
    homfly K x = Quotient.liftOn x (fun β ↦ β.homfly K) fun _ _ h ↦ h.homfly_eq K := (rfl)

/-- Evaluating `MarkovQuotient.homfly K` on a representative `toMarkovQuotient β`. -/
@[simp, grind =] theorem homfly_toMarkovQuotient (K : Type*) [Field K] (β : MarkovBraid) :
    homfly K (PaperLib.MarkovBraid.toMarkovQuotient β) = β.homfly K := (rfl)

/-- Over any field `K`, `MarkovQuotient.ringReducedHomfly K` agrees with `reducedHomfly K`. -/
@[simp] theorem ringReducedHomfly_eq_reducedHomfly (K : Type*) [Field K] (x : MarkovQuotient) :
    ringReducedHomfly K x = reducedHomfly K x :=
  Quotient.inductionOn x fun β ↦ β.ringReducedHomfly_eq_reducedHomfly K

/-- Over any field `K`, `MarkovQuotient.ringHomfly K` agrees with `homfly K`. -/
@[simp] theorem ringHomfly_eq_homfly (K : Type*) [Field K] (x : MarkovQuotient) :
    ringHomfly K x = homfly K x := Quotient.inductionOn x fun β ↦ β.ringHomfly_eq_homfly K

/-- Multiplicativity of `MarkovQuotient.ringHomfly R` under disjoint-union multiplication. -/
@[simp] theorem ringHomfly_mul (R : Type*) [CommRing R] (x y : MarkovQuotient) :
    ringHomfly R (x * y) = ringHomfly R x * ringHomfly R y :=
  Quotient.inductionOn₂ x y fun β₁ β₂ ↦ by
    change ringHomfly R
      (PaperLib.MarkovBraid.toMarkovQuotient β₁ * PaperLib.MarkovBraid.toMarkovQuotient β₂) =
      ringHomfly R (PaperLib.MarkovBraid.toMarkovQuotient β₁) *
        ringHomfly R (PaperLib.MarkovBraid.toMarkovQuotient β₂)
    rw [mul_toMarkovQuotient, ringHomfly_toMarkovQuotient, ringHomfly_toMarkovQuotient,
      ringHomfly_toMarkovQuotient, MarkovBraid.ringHomfly_disjointUnion]

/-- The unreduced HOMFLY-PT polynomial over `R`, bundled as a multiplicative semigroup homomorphism
`MarkovQuotient →ₙ* LaurentPolynomial (LaurentPolynomial R)`. -/
def ringHomflyMulHom (R : Type*) [CommRing R] : MarkovQuotient →ₙ* R[T;T⁻¹][T;T⁻¹] where
  toFun x := ringHomfly R x
  map_mul' := ringHomfly_mul R

/-- Defining equation for `TauCeti.MarkovQuotient.ringHomflyMulHom`. -/
theorem ringHomflyMulHom_def (R : Type*) [CommRing R] :
    ringHomflyMulHom R = { toFun := fun x ↦ ringHomfly R x, map_mul' := ringHomfly_mul R } := (rfl)

/-- Evaluation of `MarkovQuotient.ringHomflyMulHom R`. -/
@[simp, grind =] theorem ringHomflyMulHom_apply (R : Type*) [CommRing R] (x : MarkovQuotient) :
    ringHomflyMulHom R x = ringHomfly R x := (rfl)

/-- Mirror compatibility of `MarkovQuotient.ringReducedHomfly`. -/
@[simp] theorem ringReducedHomfly_mirror (R : Type*) [CommRing R] (x : MarkovQuotient) :
    ringReducedHomfly R x.mirror = homflyMirrorEquiv R (ringReducedHomfly R x) :=
  Quotient.inductionOn x fun β ↦ by
    change ringReducedHomfly R (mirror (PaperLib.MarkovBraid.toMarkovQuotient β)) =
      homflyMirrorEquiv R (ringReducedHomfly R (PaperLib.MarkovBraid.toMarkovQuotient β))
    rw [mirror_toMarkovQuotient, ringReducedHomfly_toMarkovQuotient,
      ringReducedHomfly_toMarkovQuotient, MarkovBraid.ringReducedHomfly_mirror]

/-- Orientation-reversal invariance of `MarkovQuotient.ringReducedHomfly`. -/
@[simp] theorem ringReducedHomfly_reverse (R : Type*) [CommRing R] (x : MarkovQuotient) :
    ringReducedHomfly R x.reverse = ringReducedHomfly R x :=
  Quotient.inductionOn x fun β ↦ by
    change ringReducedHomfly R (reverse (PaperLib.MarkovBraid.toMarkovQuotient β)) =
      ringReducedHomfly R (PaperLib.MarkovBraid.toMarkovQuotient β)
    rw [reverse_toMarkovQuotient, ringReducedHomfly_toMarkovQuotient,
      ringReducedHomfly_toMarkovQuotient, MarkovBraid.ringReducedHomfly_reverse]

end MarkovQuotient

end TauCeti
