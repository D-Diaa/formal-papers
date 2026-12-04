/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjTraceMap

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-!
# General Smooth Projective `d`-Fold Étale Poincaré Duality, Weight Duality, and Sharpness

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module extends
`SchemePoincareDuality ℓ Y d` from `{Spec, ℙ¹, (ℙ¹)², ℙᵈ}` to general smooth projective and proper
`d`-folds over `Spec R`, directly discharges `PY` / `PZ` in `TestWeakLefschetz`, proves
non-circular *Weil I* weight duality without invoking Hard Lefschetz, and provides concrete
`0`-binder ground witnesses together with genuine drop-one sharpness refutations:

* **Unconditional Künneth product, iterated power, and projective-list Poincaré duality**:
  `prodPoincareDuality`, `smoothProdPoincareDuality`, `instSmoothFiberPowOver`,
  `fiberPowPoincareDuality`, `prodProjSpacePoincareDuality`, `projSpaceListProdPoincareDuality`,
  `projSpaceListProdPoincareDuality_nil`, and `prodPoincareDuality_betti`.
* **Projective-bundle (Leray--Hirsch), branched/unramified finite quotient, and curve duality**:
  `lerayHirschBundlePoincareDuality` (proved unconditionally via a maximum-index triangular pairing
  argument requiring zero Chern relations), `finiteQuotientPoincareDuality`, and
  `curveOfH1ZeroPoincareDuality`.
* **Non-circular *Weil I* weight duality (without Hard Lefschetz)**:
  `poincare_isPureWeightEnd_of_complementary`, `poincare_isPureWeightEnd_iff`,
  `poincare_upperHalf_purity_of_lowerHalf`, `poincare_vanish_isPureWeightEnd`,
  `poincare_allDegrees_purity_of_le_half`, `poincare_lowerBound_of_upperBound`,
  `poincare_isPureWeightEnd_of_bounded_pair`, and `poincare_middle_isPureWeightEnd_of_bounded`.
* **Direct `TestWeakLefschetz` discharge without Hard Lefschetz**:
  `weakLefschetz_nonMiddle_purity_noHardLefschetz`, `projSpace_weakLefschetz_discharge`, and
  `prodProjSpace_weakLefschetz_discharge`.
* **Concrete `0`-binder ground witnesses (`zInvTwo` and `ZMod 3`)**:
  `ground_proj2xProj1_poincare_zInvTwo`, `ground_proj2xProj2_poincare_zInvTwo`,
  `ground_projSpaceListProd_sixfold_zInvTwo`, `ground_proj2xProj1_weightDuality_zInvTwo`, and
  `ground_charThree_smoothProj_cohom`.
* **Drop-one sharpness refutations**:
  `affineLine_ellAdicCohom_subsingleton_of_ge_two`, `sharpness_nonProper_affineLine_zInvTwo`,
  `sharpness_nonSmooth_fatPoint`, `sharpness_nonSmooth_nodalCurve`, `sharpness_ellEqChar_two`,
  `sharpness_wrongDimension_projSpace`, `twoPointsOver`, `twoPointsOver_hom`,
  `instIsFiniteTwoPointsOver`, `instSmoothTwoPointsOver`, and
  `sharpness_disconnected_twoPoints_and_twoProjLines`.

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *Théorie des topos et cohomologie étale des
  schémas (SGA 4), Tome 3*, Lecture Notes in Mathematics **305**, Springer, 1973, Exposé XVIII,
  MR0354654, Zbl 0245.00002.
* P. Deligne, *La conjecture de Weil : I*, Publ. Math. IHÉS **43** (1974), 273--307, §§1--4,
  MR0340258, Zbl 0287.14001.
* J. S. Milne, *Étale Cohomology*, Princeton Mathematical Series **33**, Princeton University
  Press, 1980, Ch. VI §§5--11, MR0559531, Zbl 0433.14012.
-/

public section
noncomputable section

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct DirectSum
open PaperLib
open _root_.AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators

/-! ## Section 1: Unconditional Künneth Product, Fiber-Power, and Projective-List Duality -/


/-! ## Section 2: Projective-Bundle (Leray--Hirsch), Finite Quotient, and Curve Duality -/

section BundleQuotientAndCurveDuality


private lemma pi_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] (f : ∀ i, M i) :
    f = ∑ k : ι, Pi.single k (f k) := funext fun j ↦ by
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · exact (Pi.single_eq_same j (f j)).symm
  · intro k _ hkj; exact Pi.single_eq_of_ne (Ne.symm hkj) (f k)
  · intro h; exact (h (Finset.mem_univ j)).elim


end BundleQuotientAndCurveDuality

/-! ## Section 3: Non-Circular *Weil I* Weight Duality (Without Hard Lefschetz) -/


/-! ## Section 4: Direct `TestWeakLefschetz` Discharge Without Hard Lefschetz -/


/-! ## Section 5: Concrete `0`-Binder Ground Witnesses (`zInvTwo` and `ZMod 3`) -/


/-! ## Section 6: Drop-One Sharpness Refutations -/

section SharpnessRefutations


private lemma not_smooth_of_stalk_zeroDiv {A : Type} [CommRing A] [Algebra ℚ A] (d : ℕ)
    (m : Ideal A) [m.IsPrime] {x y : A}
    (hxy : algebraMap A (Localization.AtPrime m) x * algebraMap A (Localization.AtPrime m) y = 0)
    (hx : algebraMap A (Localization.AtPrime m) x ≠ 0)
    (hy : algebraMap A (Localization.AtPrime m) y ≠ 0) :
    ¬ SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap ℚ A))) := fun hsm ↦ by
  let ptA : Spec (.of A) := ⟨m, inferInstance⟩
  have _ : Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℚ A))) :=
    SmoothOfRelativeDimension.smooth d _
  have _ : IsRegularLocalRing ((Spec (.of A)).presheaf.stalk ptA) :=
    isRegularLocalRing_stalk_of_smooth (Spec.map (CommRingCat.ofHom (algebraMap ℚ A))) ptA
  have _ : IsRegularLocalRing (Localization.AtPrime m) :=
    IsRegularLocalRing.of_ringEquiv (Spec.stalkIso (.of A) ptA).commRingCatIsoToRingEquiv
  have _ : IsDomain (Localization.AtPrime m) := TauCeti.IsRegularLocalRing.isDomain
  exact (mul_eq_zero.mp hxy).elim hx hy

/-- **Drop-one sharpness (proper non-smooth fat point `Spec (ℚ[X] / (X^2)) ⟶ Spec ℚ`)**:
properness holds (`IsFinite`), yet `SmoothOfRelativeDimension 0` fails because the local stalk is
non-reduced (hence not a domain, hence not a regular local ring). -/
theorem sharpness_nonSmooth_fatPoint :
    let A := Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}
    let f : Spec (.of A) ⟶ Spec (.of ℚ) := Spec.map (CommRingCat.ofHom (algebraMap ℚ A))
    IsProper f ∧ ¬ SmoothOfRelativeDimension 0 f := by
  intro A f
  have _ : IsFinite f := (IsFinite.SpecMap_iff _).mpr <| by
    rw [CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
    let g : (Fin 2 → ℚ) →ₗ[ℚ] A :=
      { toFun := fun v ↦ v 0 • (1 : A) + v 1 • Ideal.Quotient.mk _ Polynomial.X
        map_add' := fun u v ↦ by simp only [Pi.add_apply, add_smul]; abel
        map_smul' := fun c v ↦ by simp only [Pi.smul_apply, smul_eq_mul, smul_add, mul_smul]; rfl }
    refine Module.Finite.of_surjective g fun a ↦ ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨fun i ↦ if i = 0 then p.coeff 0 else p.coeff 1, ?_⟩
    have hmod : p - (Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X) ∈
        Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2} :=
      Ideal.mem_span_singleton.mpr ⟨p.divX.divX, by
        have h1 := Polynomial.X_mul_divX_add p; have h2 := Polynomial.X_mul_divX_add p.divX
        have hcoeff : p.divX.coeff 0 = p.coeff 1 := Polynomial.coeff_divX
        linear_combination h1.symm + Polynomial.X * h2.symm +
          Polynomial.X * congrArg Polynomial.C hcoeff⟩
    have hq := (Ideal.Quotient.eq (I := Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2})).mpr hmod
    have hsm (c : ℚ) (x : A) : c • x = algebraMap ℚ A c * x := Algebra.smul_def c x
    change p.coeff 0 • (1 : A) + p.coeff 1 • Ideal.Quotient.mk _ Polynomial.X = _
    rw [hq, map_add, map_mul, hsm, hsm, mul_one]; rfl
  refine ⟨inferInstance, ?_⟩
  let ev0 : A →+* ℚ := Ideal.Quotient.lift _ (Polynomial.evalRingHom (0 : ℚ)) fun _ hp ↦ by
    obtain ⟨_, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp
  let m0 : Ideal A := RingHom.ker ev0
  have _ : m0.IsPrime := (RingHom.ker_isMaximal_of_surjective ev0 fun c ↦
    ⟨Ideal.Quotient.mk _ (Polynomial.C c), Polynomial.eval_C⟩).isPrime
  let xbar : A := Ideal.Quotient.mk _ Polynomial.X
  have hxne : algebraMap A (Localization.AtPrime m0) xbar ≠ 0 := fun h0 ↦ by
    obtain ⟨⟨s, hs⟩, hsx⟩ := (IsLocalization.map_eq_zero_iff m0.primeCompl _ _).mp h0
    obtain ⟨S, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨T, hT⟩ : (Polynomial.X : Polynomial ℚ) ^ 2 ∣ S * Polynomial.X := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
      simpa [xbar, map_mul] using hsx
    have hc1 := congrArg (fun P : Polynomial ℚ ↦ P.coeff 1) hT
    rw [Polynomial.coeff_mul_X, sq, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]
      at hc1
    exact hs (by
      change Polynomial.eval 0 S = 0; rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hc1)
  have hsq : xbar * xbar = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr <| by
    change Polynomial.X * Polynomial.X ∈ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}
    rw [← sq]; exact Ideal.mem_span_singleton_self _
  exact not_smooth_of_stalk_zeroDiv 0 m0 (by rw [← map_mul, hsq, map_zero]) hxne hxne

/-- **Drop-one sharpness (non-smooth nodal affine curve `Spec (ℚ[X, Y] / (X · Y)) ⟶ Spec ℚ`)**:
fails `SmoothOfRelativeDimension 1` because the stalk at `(0, 0)` has nontrivial zero divisors. -/
theorem sharpness_nonSmooth_nodalCurve :
    let A := MvPolynomial (Fin 2) ℚ ⧸
      Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)}
    let f : Spec (.of A) ⟶ Spec (.of ℚ) := Spec.map (CommRingCat.ofHom (algebraMap ℚ A))
    ¬ SmoothOfRelativeDimension 1 f := by
  intro A _
  let ev0 : A →+* ℚ := Ideal.Quotient.lift _ (MvPolynomial.eval (fun _ ↦ (0 : ℚ))) fun _ hp ↦ by
    obtain ⟨_, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp
  let m0 : Ideal A := RingHom.ker ev0
  have _ : m0.IsPrime := (RingHom.ker_isMaximal_of_surjective ev0 fun c ↦
    ⟨Ideal.Quotient.mk _ (MvPolynomial.C c), MvPolynomial.eval_C c⟩).isPrime
  have hne : ∀ k : Fin 2,
      algebraMap A (Localization.AtPrime m0) (Ideal.Quotient.mk _ (MvPolynomial.X k)) ≠ 0 := by
    intro k h0
    obtain ⟨⟨s, hs⟩, hsk⟩ := (IsLocalization.map_eq_zero_iff m0.primeCompl _ _).mp h0
    obtain ⟨S, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨T, hT⟩ : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ∣
        S * MvPolynomial.X k := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
      simpa [map_mul] using hsk
    have hzero (j : Fin 2) (hT' : S * MvPolynomial.X k = MvPolynomial.X k * MvPolynomial.X j * T) :
        False := by
      have hXk := congrArg (fun P : MvPolynomial (Fin 2) ℚ ↦ P.coeff (Finsupp.single k 1)) hT'
      have hLHS : (S * MvPolynomial.X k).coeff (Finsupp.single k 1) = S.coeff 0 := by
        rw [mul_comm, MvPolynomial.coeff_X_mul']; simp
      have hRHS : ((MvPolynomial.X k * MvPolynomial.X j) * T).coeff (Finsupp.single k 1) = 0 := by
        rw [mul_assoc, MvPolynomial.coeff_X_mul']; simp [MvPolynomial.coeff_X_mul']
      rw [hLHS, hRHS] at hXk
      exact hs (by change MvPolynomial.eval 0 S = 0; rw [MvPolynomial.eval_zero]; exact hXk)
    fin_cases k
    · exact hzero 1 hT
    · exact hzero 0 (by rwa [mul_comm (MvPolynomial.X 0) (MvPolynomial.X 1)] at hT)
  exact not_smooth_of_stalk_zeroDiv 1 m0 (by
    rw [← map_mul, show (Ideal.Quotient.mk _ (MvPolynomial.X 0) : A) *
        Ideal.Quotient.mk _ (MvPolynomial.X 1) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero])
    (hne 0) (hne 1)


/-- The disconnected two-point scheme `Spec (R × R) ⟶ Spec R` over `Spec R`. -/
@[expose] def twoPointsOver (R : CommRingCat.{0}) : Over (Spec R) :=
  Over.mk (Spec.map (CommRingCat.ofHom (RingHom.prod (RingHom.id R) (RingHom.id R))))

/-- Structural morphism of `twoPointsOver R`. -/
@[simp] theorem twoPointsOver_hom (R : CommRingCat.{0}) :
    (twoPointsOver R).hom =
      Spec.map (CommRingCat.ofHom (RingHom.prod (RingHom.id R) (RingHom.id R))) := rfl

/-- Finiteness (hence properness) of `twoPointsOver R` over `Spec R`. -/
@[expose] instance instIsFiniteTwoPointsOver (R : CommRingCat.{0}) :
    IsFinite (twoPointsOver R).hom := by
  change IsFinite (Spec.map (CommRingCat.ofHom (RingHom.prod (RingHom.id R) (RingHom.id R))))
  rw [IsFinite.SpecMap_iff]
  let _ : Algebra R (R × R) := (RingHom.prod (RingHom.id R) (RingHom.id R)).toAlgebra
  change Module.Finite R (R × R)
  let f : (Fin 2 → R) →ₗ[R] R × R :=
    { toFun := fun v ↦ (v 0, v 1), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.of_surjective f fun ⟨a, b⟩ ↦ ⟨fun i ↦ if i = 0 then a else b, rfl⟩

/-- Relative smoothness of dimension `0` for `twoPointsOver R` over `Spec R`. -/
@[expose] instance instSmoothTwoPointsOver (R : CommRingCat.{0}) :
    SmoothOfRelativeDimension 0 (twoPointsOver R).hom := by
  let e : Fin 2 → R × R := fun i ↦ if i = 0 then (1, 0) else (0, 1)
  let locMap (i : Fin 2) : Spec (.of (Localization.Away (e i))) ⟶ Spec (.of (R × R)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (R × R) (Localization.Away (e i))))
  have _ (i : Fin 2) : IsOpenImmersion (locMap i) := IsOpenImmersion.of_isLocalization (e i)
  have hcov (x : Spec (.of (R × R))) : ∃ i y, locMap i y = x := by
    have hex : ∃ i : Fin 2, e i ∉ x.asIdeal := by
      by_contra hall; push Not at hall
      have hsum : (1 : R × R) ∈ x.asIdeal := by
        rw [show (1 : R × R) = e 0 + e 1 from Prod.ext (add_zero 1).symm (zero_add 1).symm]
        exact x.asIdeal.add_mem (hall 0) (hall 1)
      exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hsum isUnit_one)
    obtain ⟨i, hi⟩ := hex
    obtain ⟨y, hy⟩ : x ∈ Set.range
        (PrimeSpectrum.comap (algebraMap (R × R) (Localization.Away (e i)))) :=
      (PrimeSpectrum.localization_away_comap_range (Localization.Away (e i)) (e i)).symm ▸ hi
    exact ⟨i, y, hy⟩
  let 𝒰 : (Spec (.of (R × R))).OpenCover :=
    Scheme.Cover.mkOfCovers (Fin 2) (fun i ↦ Spec (.of (Localization.Away (e i)))) locMap hcov
  have hstep (c : R × R) (p : (R × R) →+* R) (hp_c : p c = 1) (hp_alg : ∀ r : R, p (r, r) = r)
      (hs_c : ∀ x : R × R, c * (p x, p x) = c * x) :
      SmoothOfRelativeDimension 0
        (Spec.map (CommRingCat.ofHom (algebraMap (R × R) (Localization.Away c))) ≫
          Spec.map (CommRingCat.ofHom (RingHom.prod (RingHom.id R) (RingHom.id R)))) := by
    let f : Localization.Away c →+* R := IsLocalization.Away.lift c (g := p) (hp_c ▸ isUnit_one)
    let g : R →+* Localization.Away c :=
      (algebraMap (R × R) (Localization.Away c)).comp (RingHom.prod (RingHom.id R) (RingHom.id R))
    have hfg : CommRingCat.ofHom g ≫ CommRingCat.ofHom f = 𝟙 R :=
      CommRingCat.hom_ext (RingHom.ext fun r ↦ by
        change f (algebraMap (R × R) (Localization.Away c) (r, r)) = r
        rw [IsLocalization.Away.lift_eq]; exact hp_alg r)
    have hgf : CommRingCat.ofHom f ≫ CommRingCat.ofHom g =
        𝟙 (CommRingCat.of (Localization.Away c)) :=
      CommRingCat.hom_ext (IsLocalization.ringHom_ext (Submonoid.powers c) (RingHom.ext fun x ↦ by
        let al := algebraMap (R × R) (Localization.Away c)
        change al (f (al x), f (al x)) = al x
        rw [IsLocalization.Away.lift_eq]
        exact (IsLocalization.eq_iff_exists (Submonoid.powers c) _).mpr
          ⟨⟨c, 1, pow_one c⟩, hs_c x⟩))
    have _ : IsIso (CommRingCat.ofHom g) := ⟨⟨CommRingCat.ofHom f, hfg, hgf⟩⟩
    rw [← Spec.map_comp]
    change SmoothOfRelativeDimension 0 (Spec.map (CommRingCat.ofHom g))
    infer_instance
  have _ : ∀ i : 𝒰.I₀, IsAffine (𝒰.X i) := fun _ ↦ inferInstanceAs (IsAffine (Spec _))
  refine HasRingHomProperty.of_source_openCover (P := @SmoothOfRelativeDimension 0) 𝒰 fun i ↦ ?_
  refine (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension 0)).mp ?_
  have hfin : ∀ j : Fin 2, SmoothOfRelativeDimension 0 (locMap j ≫ (twoPointsOver R).hom) := by
    intro j; fin_cases j
    · exact hstep (1, 0) (RingHom.fst R R) rfl (fun _ ↦ rfl) (fun ⟨_, _⟩ ↦ by ext <;> simp)
    · exact hstep (0, 1) (RingHom.snd R R) rfl (fun _ ↦ rfl) (fun ⟨_, _⟩ ↦ by ext <;> simp)
  exact hfin i

private lemma idempotent_indicator_isLocallyConstant (ℓ : ℕ) [Fact ℓ.Prime] {B : Type*}
    [CommRing B] {a : B} (ha : a * a = a) :
    IsLocallyConstant (fun P : PrimeSpectrum B ↦
      @ite _ (a ∈ P.asIdeal) (Classical.propDecidable _) (0 : ZMod ℓ) 1) := by
  have _ : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have _ : Nontrivial (ZMod ℓ) := ZMod.nontrivial_iff.mpr (Fact.out : ℓ.Prime).ne_one
  have h01 : (0 : ZMod ℓ) ≠ 1 := zero_ne_one
  have hcomp : {P : PrimeSpectrum B | a ∈ P.asIdeal} =
      (PrimeSpectrum.basicOpen (1 - a) : Set (PrimeSpectrum B)) := by
    ext P; simp only [Set.mem_ofPred_eq]
    refine ⟨fun hm h1a ↦ P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
      (by rw [← add_sub_cancel a 1]; exact P.asIdeal.add_mem hm h1a) isUnit_one), fun h1a ↦
      (P.isPrime.mem_or_mem (by rw [mul_sub, mul_one, ha, sub_self]; exact P.asIdeal.zero_mem))
        |>.resolve_right h1a⟩
  refine IsLocallyConstant.iff_isOpen_fiber.mpr fun r ↦ ?_
  by_cases hr0 : r = 0
  · subst hr0; convert (PrimeSpectrum.basicOpen (1 - a)).isOpen; rw [← hcomp]
    ext P; by_cases h : a ∈ P.asIdeal <;> simp [h, h01.symm]
  · by_cases hr1 : r = 1
    · subst hr1; convert (PrimeSpectrum.basicOpen a).isOpen
      ext P; by_cases h : a ∈ P.asIdeal <;> simp [h, h01]
    · convert isOpen_empty; ext P; by_cases h : a ∈ P.asIdeal <;>
        simp [h, Ne.symm hr0, Ne.symm hr1]

private def idempotentInd {B : Type*} [CommRing B] {a : B} (ha : a * a = a) :
    LocallyConstant (PrimeSpectrum B) (ZMod 2) :=
  ⟨fun P ↦ @ite _ (a ∈ P.asIdeal) (Classical.propDecidable _) 0 1,
    idempotent_indicator_isLocallyConstant 2 ha⟩

private lemma idempotentInd_eq {B : Type*} [CommRing B] {a b : B}
    (ha : a * a = a) (hb : b * b = b) (h : a = b) : idempotentInd ha = idempotentInd hb := by
  subst h; rfl


end SharpnessRefutations

end PaperLib.AlgebraicGeometry.Cohomology.Etale
end
