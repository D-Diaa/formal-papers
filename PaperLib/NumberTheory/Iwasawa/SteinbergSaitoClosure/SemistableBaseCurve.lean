/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.HeckeCorrespondences

import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.Gluing.Pushout
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.Smooth.Regular

/-!
# Normal Proper Integral Modular Curve $X_0(p; L)$ Over $\mathbb{Z}[1/L]$ and $\mathbb{Z}_p$

Proved unconditionally under standard Lean axioms (`[propext, Classical.choice, Quot.sound]` only,
zero stubs or external axioms), for **all primes $p \ge 2$ (including $p = 2, 3$)** and **all
levels $L \ge 4$ coprime to $p$**, this module constructs the normal proper integral modular curve
$X_0(p; L)$ over $\mathrm{Spec}\,\mathbb{Z}[1/L]$ and its $\mathbb{Z}_p$-integral model
$X_0(p; L)_{\mathbb{Z}_p}$ as the Borel-stabilizer quotient of the $p$-torsion Hecke splitting
cover `xOneHeckeSplitScheme L p h4`:

1. **Base Change $\mathbb{Z}[1/L] \to \mathbb{Z}_p$ and Borel Stabilizer $B(H_0)$**:
   `awayLevelToPadicInt`, `defaultHeckeCycSubgroup`, `x01BorelStab`,
   `mem_x01BorelStab_of_fix_subgroup`.
2. **Glued Normal Proper Integral Curve $X_0(p; L)$ Over $\mathbb{Z}[1/L]$ and $\mathbb{Z}_p$**:
   `X01Fin`, `X01Inf`, `x01GlueEquiv`, `xZeroOneScheme`, `xZeroOneForgetProj`,
   `xOneHeckeSplitToX01`, `x01FinHeckeRingHom`, `isFinite_xZeroOneForgetProjScheme`,
   `isProper_xZeroOneScheme`, `xZeroOnePadicScheme`, `isProper_xZeroOnePadicScheme`.
3. **Characteristic-Zero Smoothness and Étale Charting**:
   `smoothOfRelativeDimension_xZeroOneScheme_rat` and `isCharted_xZeroOneScheme`.

## References

* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, LNM **349** (1973),
  143--316, MR0337993.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Ann. Math. Studies **108**,
  Princeton Univ. Press, 1985, MR0772569.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Polynomial Submodule TauCeti TauCeti.AlgebraicGeometry
open TensorProduct
open PaperLib
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
open scoped TensorProduct

namespace PaperLib.NumberTheory.Iwasawa.SteinbergSaitoClosure

/-! ### 1. Integral Modular Curve $X_0(p; L)$ Over $\mathbb{Z}[1/L]$ and $\mathbb{Z}_p$ -/

section XZeroOneIntegralModel
/-- Canonical localization ring homomorphism $\mathbb{Z}[1/L] \to \mathbb{Z}_p$ for any prime
$p \nmid L$ (`Nat.Coprime L p`). -/
@[expose] def awayLevelToPadicInt (L p : ℕ) [Fact p.Prime] (hcop : Nat.Coprime L p) :
    AwayLevel L →+* ℤ_[p] :=
  IsLocalization.Away.lift (L : ℤ) (g := algebraMap ℤ ℤ_[p]) <| by
    have hu : IsUnit (L : ℤ_[p]) :=
      PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hcop.symm)
    simpa [Int.cast_natCast] using hu
/-- `awayLevelToPadicInt` restricts to `algebraMap ℤ ℤ_[p]` on integers. -/
theorem awayLevelToPadicInt_algebraMap (L p : ℕ) [Fact p.Prime]
    (hcop : Nat.Coprime L p) (n : ℤ) :
    awayLevelToPadicInt L p hcop (algebraMap ℤ (AwayLevel L) n) = algebraMap ℤ ℤ_[p] n :=
  IsLocalization.Away.lift_eq (L : ℤ) _ n
/-- `awayLevelToPadicInt` is compatible with the rational inclusion
$\mathbb{Z}[1/L] \hookrightarrow \mathbb{Q} \hookrightarrow \mathbb{Q}_p$. -/
theorem algebraMap_padicInt_comp_awayLevelToPadicInt (L p : ℕ) [NeZero L] [Fact p.Prime]
    (hcop : Nat.Coprime L p) :
    (algebraMap ℤ_[p] ℚ_[p]).comp (awayLevelToPadicInt L p hcop) =
      (algebraMap ℚ ℚ_[p]).comp (localizationAwayIntToRat L) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (L : ℤ)); ext n
  change algebraMap ℤ_[p] ℚ_[p] (awayLevelToPadicInt L p hcop (algebraMap ℤ (AwayLevel L) n)) =
    algebraMap ℚ ℚ_[p] (localizationAwayIntToRat L (algebraMap ℤ (AwayLevel L) n))
  rw [eq_intCast, map_intCast, map_intCast, map_intCast, map_intCast]
/-- Canonical choice of an order-$p$ cyclic subgroup $H_0 \in \mathrm{HeckeCycSubgroups}\,L\,p\,h_4$
(guaranteed nonempty because $|\mathrm{HeckeCycSubgroups}\,L\,p\,h_4| = p + 1 \ge 3$). -/
@[expose] def defaultHeckeCycSubgroup (L p : ℕ) [NeZero L] (h4 : 4 ≤ L) (hp : p.Prime) :
    HeckeCycSubgroups L p h4 :=
  Classical.choice (Nat.card_pos_iff.mp (by rw [natCard_heckeCycSubgroups L p h4 hp]; omega)).1
private lemma isNoetherianRing_y1CoordRing_away (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    IsNoetherianRing (Y1CoordRing (AwayLevel L) L) := by
  have _ : IsNoetherianRing (AwayLevel L) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (L : ℤ)) (AwayLevel L) inferInstance
  let _ : Algebra (AwayLevel L)[X] (Y1CoordRing (AwayLevel L) L) :=
    (y1JAlgHom (AwayLevel L) L).toRingHom.toAlgebra
  have _ : Module.Finite (AwayLevel L)[X] (Y1CoordRing (AwayLevel L) L) :=
    RingHom.finite_algebraMap.mp (ringHomFinite_y1JAlgHom_away L h4)
  exact isNoetherian_of_tower (AwayLevel L)[X]
    (isNoetherian_of_isNoetherianRing_of_finite (AwayLevel L)[X] (Y1CoordRing (AwayLevel L) L))
private lemma isNoetherianRing_y1Inf (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    IsNoetherianRing (Y1Inf L h4) := by
  have _ : IsNoetherianRing (AwayLevel L) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (L : ℤ)) (AwayLevel L) inferInstance
  exact isNoetherian_of_tower (AwayLevel L)[X]
    (isNoetherian_of_isNoetherianRing_of_finite (AwayLevel L)[X] (Y1Inf L h4))
private lemma injective_locAway_lift_comp {A W K : Type*} [CommRing A] [CommRing W] [Field K]
    (iAW : A →+* W) (hiAW : Function.Injective iAW) (sA : A) (sW : W) (hs : iAW sA = sW)
    (iW : W →+* K) (hiW : Function.Injective iW)
    (iLoc : Localization.Away sW →+* K)
    (hiLoc : ∀ w, iLoc (algebraMap W _ w) = iW w)
    (lift : Localization.Away sA →+* Localization.Away sW)
    (hlift : ∀ a, lift (algebraMap A _ a) = algebraMap W _ (iAW a)) :
    Function.Injective (iLoc.comp lift) := by
  intro u₁ u₂ heq
  obtain ⟨⟨a₁, ⟨_, m₁, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers sA) u₁
  obtain ⟨⟨a₂, ⟨_, m₂, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers sA) u₂
  let p₁ : Submonoid.powers sA := ⟨sA ^ m₁, m₁, rfl⟩
  let p₂ : Submonoid.powers sA := ⟨sA ^ m₂, m₂, rfl⟩
  have hval (a : A) (m : ℕ) : iLoc (lift (IsLocalization.mk' (M := Submonoid.powers sA)
      (Localization.Away sA) a ⟨sA ^ m, m, rfl⟩)) * iW sW ^ m = iW (iAW a) := by
    have h1 := congrArg (iLoc.comp lift) (IsLocalization.mk'_spec (M := Submonoid.powers sA)
      (Localization.Away sA) a ⟨sA ^ m, m, rfl⟩)
    simpa only [RingHom.comp_apply, map_mul, map_pow, hlift, hiLoc, hs] using h1
  have hcross : iW (iAW a₁) * iW sW ^ m₂ = iW (iAW a₂) * iW sW ^ m₁ := by
    rw [RingHom.comp_apply, RingHom.comp_apply] at heq
    rw [← hval a₁ m₁, ← hval a₂ m₂, heq]; ring
  have heqA : sA ^ m₂ * a₁ = sA ^ m₁ * a₂ :=
    hiAW (hiW (by simpa only [map_mul, map_pow, hs, mul_comm] using hcross))
  exact IsLocalization.mk'_eq_iff_eq.mpr (by
    simpa only [p₁, p₂, map_mul, map_pow] using congrArg (algebraMap A (Localization.Away sA)) heqA)
private lemma locAway_fixed_mem_range {B W K : Type*} [CommRing W] [Field K]
    (sW : W) (iW : W →+* K) (hiW : Function.Injective iW)
    (iLoc : Localization.Away sW →+* K) (hiLoc_inj : Function.Injective iLoc)
    (hiLoc : ∀ w, iLoc (algebraMap W _ w) = iW w) (actW : B → W → W) (actK : B → K ≃+* K)
    (hact : ∀ σ w, iW (actW σ w) = actK σ (iW w)) (hs_fix : ∀ σ, actW σ sW = sW)
    (A : Subring W) (hA : ∀ w, w ∈ A ↔ ∀ σ, actW σ w = w) (sA : A) (hsA : sA.1 = sW)
    (lift : Localization.Away sA →+* Localization.Away sW)
    (hlift : ∀ a : A, lift (algebraMap A _ a) = algebraMap W _ a.1)
    (vW : Localization.Away sW) (hv_fix : ∀ σ, actK σ (iLoc vW) = iLoc vW) :
    ∃ vA : Localization.Away sA, lift vA = vW := by
  obtain ⟨⟨b, ⟨_, m, rfl⟩⟩, hb⟩ := IsLocalization.mk'_surjective (Submonoid.powers sW) vW
  have hb_spec : iLoc vW * iW sW ^ m = iW b := by
    rw [← hb]; simpa only [map_mul, map_pow, hiLoc] using congrArg iLoc
      (IsLocalization.mk'_spec (M := Submonoid.powers sW) (Localization.Away sW) b ⟨sW ^ m, m, rfl⟩)
  have hb_mem : b ∈ A := (hA b).mpr fun σ ↦ hiW <| by
    rw [hact, ← hb_spec, map_mul, map_pow, hv_fix σ, ← hact σ sW, hs_fix σ]
  let pm : Submonoid.powers sA := ⟨sA ^ m, m, rfl⟩
  refine ⟨IsLocalization.mk' (M := Submonoid.powers sA) (Localization.Away sA) ⟨b, hb_mem⟩ pm,
    hiLoc_inj ?_⟩
  have hs_ne : iW sW ≠ 0 :=
    (hiLoc sW ▸ (IsLocalization.Away.algebraMap_isUnit sW).map iLoc).ne_zero
  apply mul_right_cancel₀ (pow_ne_zero m hs_ne)
  have h1 := congrArg (iLoc.comp lift)
    (IsLocalization.mk'_spec (M := Submonoid.powers sA) (Localization.Away sA) ⟨b, hb_mem⟩ pm)
  simp only [RingHom.comp_apply, pm, map_mul, map_pow, hlift, hiLoc, hsA] at h1
  exact h1.trans hb_spec.symm
private lemma locAway_elem_fixed {B W K : Type*} [CommRing W] [Field K]
    (sW : W) (iW : W →+* K) (iLoc : Localization.Away sW →+* K)
    (hiLoc : ∀ w, iLoc (algebraMap W _ w) = iW w) (actW : B → W → W) (actK : B → K ≃+* K)
    (hact : ∀ σ w, iW (actW σ w) = actK σ (iW w)) (hs_fix : ∀ σ, actW σ sW = sW)
    (A : Subring W) (hA : ∀ a : A, ∀ σ, actW σ a.1 = a.1) (sA : A) (hsA : sA.1 = sW)
    (lift : Localization.Away sA →+* Localization.Away sW)
    (hlift : ∀ a : A, lift (algebraMap A _ a) = algebraMap W _ a.1)
    (u : Localization.Away sA) (σ : B) : actK σ (iLoc (lift u)) = iLoc (lift u) := by
  obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers sA) u
  have h1 := congrArg (iLoc.comp lift)
    (IsLocalization.mk'_spec (M := Submonoid.powers sA) (Localization.Away sA) a ⟨sA ^ m, m, rfl⟩)
  simp only [RingHom.comp_apply, map_mul, map_pow, hlift, hiLoc, hsA] at h1
  have hs_ne : iW sW ≠ 0 :=
    (hiLoc sW ▸ (IsLocalization.Away.algebraMap_isUnit sW).map iLoc).ne_zero
  have hsK : actK σ (iW sW) = iW sW := by rw [← hact σ sW, hs_fix σ]
  apply mul_right_cancel₀ (pow_ne_zero m hs_ne)
  let x := IsLocalization.mk' (M := Submonoid.powers sA) (Localization.Away sA) a ⟨sA ^ m, m, rfl⟩
  rw [show actK σ (iLoc (lift x)) * iW sW ^ m = actK σ (iLoc (lift x) * iW sW ^ m) by
      rw [map_mul, map_pow, hsK], h1, ← hact σ a.1, hA a σ, ← h1]
private theorem x01Chart_rat_smooth_and_dim_one (L : ℕ) [NeZero L]
    (K : Type) [Field K] [Algebra ℚ K] (A : Type) [CommRing A] [Algebra (AwayLevel L) A]
    (ι : A →+* K) (hι : Function.Injective ι)
    (hι_away : ∀ r : AwayLevel L,
      ι (algebraMap (AwayLevel L) A r) = algebraMap ℚ K (localizationAwayIntToRat L r))
    (fPoly : (AwayLevel L)[X] →+* K) (fRatPoly : ℚ[X] →+* K)
    (hf_compat : fRatPoly.comp (Polynomial.mapRingHom (localizationAwayIntToRat L)) = fPoly)
    (hA_char : ∀ z : K, z ∈ Set.range ι ↔
      (let _ : Algebra (AwayLevel L)[X] K := fPoly.toAlgebra; IsIntegral (AwayLevel L)[X] z))
    (hf_rat_inj : Function.Injective fRatPoly)
    (hfin_rat : let _ : Algebra (RatFunc ℚ) K := (IsFractionRing.lift hf_rat_inj).toAlgebra
      FiniteDimensional (RatFunc ℚ) K) :
    let _ : Algebra (AwayLevel L) ℚ := (localizationAwayIntToRat L).toAlgebra
    let _ : Algebra ℚ (TensorProduct (AwayLevel L) A ℚ) :=
      Algebra.TensorProduct.includeRight.toRingHom.toAlgebra
    Algebra.Smooth ℚ (TensorProduct (AwayLevel L) A ℚ) ∧
      ∀ (q : Ideal (TensorProduct (AwayLevel L) A ℚ)) (hq : q.IsMaximal),
        have : q.IsPrime := hq.isPrime; ringKrullDim (Localization.AtPrime q) = 1 := by
  let R := AwayLevel L; let _ : Algebra R ℚ := (localizationAwayIntToRat L).toAlgebra
  let _ : Algebra ℚ (TensorProduct R A ℚ) := Algebra.TensorProduct.includeRight.toRingHom.toAlgebra
  let _ : Algebra ℚ[X] K := fRatPoly.toAlgebra
  let _ : Algebra (RatFunc ℚ) K := (IsFractionRing.lift hf_rat_inj).toAlgebra
  have _ : IsScalarTower ℚ[X] (RatFunc ℚ) K :=
    IsScalarTower.of_algebraMap_eq fun q ↦ (IsFractionRing.lift_algebraMap _ _).symm
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have _ : CharZero (RatFunc ℚ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (RatFunc ℚ)).injective
  have _ : Algebra.IsSeparable (RatFunc ℚ) K := inferInstance; let D := integralClosure ℚ[X] K
  have _ : IsDedekindDomain D := IsIntegralClosure.isDedekindDomain ℚ[X] (RatFunc ℚ) K D
  have _ : Module.Finite ℚ[X] D := IsIntegralClosure.finite ℚ[X] (RatFunc ℚ) K D
  have hRatC (q : ℚ) : algebraMap ℚ K q = fRatPoly (Polynomial.C q) :=
    RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ K) (fRatPoly.comp Polynomial.C)) q
  have hι_mem (a : A) : ι a ∈ D := by
    let _ : Algebra R[X] K := fPoly.toAlgebra; obtain ⟨P, hPm, hPe⟩ := (hA_char (ι a)).mp ⟨a, rfl⟩
    refine ⟨P.map (Polynomial.mapRingHom (localizationAwayIntToRat L)), hPm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact (congrArg (fun g ↦ Polynomial.eval₂ g (ι a) P) hf_compat).trans hPe
  let _ : Algebra R D := ((algebraMap ℚ D).comp (localizationAwayIntToRat L)).toAlgebra
  let hAlgL : A →ₐ[R] D :=
    { toFun := fun a ↦ ⟨ι a, hι_mem a⟩, map_one' := Subtype.ext (map_one ι),
      map_mul' := fun a b ↦ Subtype.ext (map_mul ι a b), map_zero' := Subtype.ext (map_zero ι),
      map_add' := fun a b ↦ Subtype.ext (map_add ι a b),
      commutes' := fun r ↦ Subtype.ext (hι_away r) }
  let Φ₀ : TensorProduct R A ℚ →ₐ[R] D :=
    Algebra.TensorProduct.lift hAlgL { toRingHom := algebraMap ℚ D, commutes' := fun _ ↦ rfl }
      (fun _ _ ↦ Commute.all _ _)
  let Φ : TensorProduct R A ℚ →ₐ[ℚ] D :=
    { Φ₀.toRingHom with
      commutes' := fun q ↦ Subtype.ext (by
        change ι 1 * algebraMap ℚ K q = algebraMap ℚ K q; rw [map_one, one_mul]) }
  have hΦ_tmul (a : A) (q : ℚ) : (Φ (a ⊗ₜ[R] q) : K) = ι a * algebraMap ℚ K q := rfl
  have hΦ_inj : Function.Injective Φ := by
    have hrep (t : TensorProduct R A ℚ) : ∃ (a : A) (d : ℕ), d ≠ 0 ∧ t = a ⊗ₜ[R] (d : ℚ)⁻¹ := by
      induction t using TensorProduct.inductionOn with
      | tmul a q =>
        refine ⟨q.num • a, q.den, q.den_nz, ?_⟩
        have hsm : ((algebraMap ℤ R q.num : R) • a : A) = q.num • a := by
          rw [Algebra.smul_def, eq_intCast, map_intCast, zsmul_eq_mul]
        rw [← hsm, TensorProduct.smul_tmul, Algebra.smul_def,
          show algebraMap R ℚ (algebraMap ℤ R q.num) = (q.num : ℚ) by
            rw [eq_intCast, map_intCast]]
        congr 1; rw [← div_eq_mul_inv, Rat.num_div_den]
      | add x y hx hy =>
        obtain ⟨a₁, d₁, hd₁, rfl⟩ := hx; obtain ⟨a₂, d₂, hd₂, rfl⟩ := hy
        refine ⟨d₂ • a₁ + d₁ • a₂, d₁ * d₂, mul_ne_zero hd₁ hd₂, ?_⟩
        have hsm (n : ℕ) (b : A) : ((n : R) • b : A) = n • b := by
          rw [Algebra.smul_def, map_natCast, nsmul_eq_mul]
        rw [TensorProduct.add_tmul, ← hsm d₂ a₁, ← hsm d₁ a₂,
          TensorProduct.smul_tmul, TensorProduct.smul_tmul, Algebra.smul_def, Algebra.smul_def,
          map_natCast, map_natCast, Nat.cast_mul, mul_inv, mul_left_comm,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd₂), mul_one, ← mul_assoc,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd₁), one_mul]
    rw [injective_iff_map_eq_zero]; intro t ht
    obtain ⟨a, d, hd, rfl⟩ := hrep t
    have h0 : ι a * algebraMap ℚ K (d : ℚ)⁻¹ = 0 := by
      have := congrArg Subtype.val ht; rwa [hΦ_tmul, ZeroMemClass.coe_zero] at this
    have ha0 : a = 0 := hι (((mul_eq_zero.mp h0).resolve_right (by
      rw [map_inv₀, map_natCast]; exact inv_ne_zero (Nat.cast_ne_zero.mpr hd))).trans
      (map_zero ι).symm)
    rw [ha0, TensorProduct.zero_tmul]
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨z, P, hPm, hPe⟩
    have hcoeff (k : ℕ) : ∃ (d : ℕ) (q : R[X]), d ≠ 0 ∧
        (d : ℚ[X]) * P.coeff k = q.map (localizationAwayIntToRat L) :=
      Polynomial.induction_on' (P.coeff k)
        (fun _ _ ⟨d₁, q₁, hd₁, h₁⟩ ⟨d₂, q₂, hd₂, h₂⟩ ↦
          ⟨d₁ * d₂, (d₂ : R[X]) * q₁ + (d₁ : R[X]) * q₂, mul_ne_zero hd₁ hd₂, by
            simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_natCast, Nat.cast_mul]
            linear_combination (d₂ : ℚ[X]) * h₁ + (d₁ : ℚ[X]) * h₂⟩)
        (fun n c ↦ ⟨c.den, Polynomial.monomial n (algebraMap ℤ R c.num), c.den_nz, by
          rw [Polynomial.map_monomial,
            show localizationAwayIntToRat L (algebraMap ℤ R c.num) = (c.num : ℚ) by
              rw [eq_intCast, map_intCast],
            ← Polynomial.C_eq_natCast, Polynomial.C_mul_monomial, mul_comm, Rat.mul_den_eq_num]⟩)
    choose d q hd hq using hcoeff
    let D_nat : ℕ := ∏ k ∈ Finset.range P.natDegree, d k
    have hD : D_nat ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hd k
    have hDz : let _ : Algebra R[X] K := fPoly.toAlgebra; IsIntegral R[X] ((D_nat : K) * z) := by
      refine ⟨Polynomial.X ^ P.natDegree + ∑ k ∈ Finset.range P.natDegree,
          Polynomial.C (((D_nat ^ (P.natDegree - k) / d k : ℕ) : R[X]) * q k) * Polynomial.X ^ k,
        Polynomial.monic_X_pow_add (lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
          ((Finset.sup_lt_iff (WithBot.bot_lt_coe P.natDegree)).mpr fun k hk ↦
            calc Polynomial.degree (Polynomial.C _ * Polynomial.X ^ k)
                ≤ Polynomial.degree (Polynomial.C _) + Polynomial.degree (Polynomial.X ^ k) :=
                  Polynomial.degree_mul_le _ _
              _ ≤ 0 + k := add_le_add Polynomial.degree_C_le (by simp)
              _ < P.natDegree := by
                  rw [zero_add]; exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk))), ?_⟩
      have hmul := congrArg ((D_nat : K) ^ P.natDegree * ·) hPe
      rw [mul_zero, Polynomial.eval₂_eq_sum_range, Finset.mul_sum, Finset.sum_range_succ,
        hPm.coeff_natDegree, map_one, one_mul] at hmul
      rw [← hmul, ← Polynomial.coe_eval₂RingHom, map_add, map_pow, map_sum,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hklt := Finset.mem_range.mp hk
        have hd_dvd : d k ∣ D_nat ^ (P.natDegree - k) :=
          dvd_trans (Finset.dvd_prod_of_mem d hk) (dvd_pow_self D_nat (Nat.sub_ne_zero_of_lt hklt))
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, mul_pow]
        have hf_eq : fPoly (((D_nat ^ (P.natDegree - k) / d k : ℕ) : R[X]) * q k) =
            (D_nat : K) ^ (P.natDegree - k) * fRatPoly (P.coeff k) := by
          rw [← hf_compat, RingHom.comp_apply, map_mul, map_natCast, Polynomial.coe_mapRingHom,
            ← hq k]
          simp only [map_mul, map_natCast]
          rw [← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hd_dvd, Nat.cast_pow]
        change fPoly _ * ((D_nat : K) ^ k * z ^ k) =
          (D_nat : K) ^ P.natDegree * (fRatPoly (P.coeff k) * z ^ k)
        rw [hf_eq, show (D_nat : K) ^ (P.natDegree - k) * fRatPoly (P.coeff k) *
            ((D_nat : K) ^ k * z ^ k) =
            (D_nat : K) ^ (P.natDegree - k + k) * (fRatPoly (P.coeff k) * z ^ k) by
              rw [pow_add]; ring, Nat.sub_add_cancel hklt.le]
      · rw [mul_pow]
    obtain ⟨a, ha⟩ := (hA_char ((D_nat : K) * z)).mpr hDz
    refine ⟨a ⊗ₜ[R] (D_nat : ℚ)⁻¹, Subtype.ext ?_⟩
    rw [hΦ_tmul, ha, mul_assoc, mul_comm z, ← mul_assoc,
      show (D_nat : K) * algebraMap ℚ K (D_nat : ℚ)⁻¹ = 1 by
        rw [← map_natCast (algebraMap ℚ K), ← map_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hD), map_one], one_mul]
  let e : TensorProduct R A ℚ ≃ₐ[ℚ] D := AlgEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  have _ : IsRegularRing (TensorProduct R A ℚ) := IsRegularRing.of_ringEquiv e.toRingEquiv.symm
  have _ : Algebra.FiniteType ℚ (TensorProduct R A ℚ) := by
    have _ : IsScalarTower ℚ ℚ[X] D := IsScalarTower.of_algebraMap_eq fun q ↦ Subtype.ext (hRatC q)
    have _ : Algebra.FiniteType ℚ D := Algebra.FiniteType.trans (R := ℚ) (S := ℚ[X])
      inferInstance inferInstance
    exact Algebra.FiniteType.of_surjective e.symm.toAlgHom e.symm.surjective
  have _ : Algebra.FinitePresentation ℚ (TensorProduct R A ℚ) :=
    Algebra.FinitePresentation.of_finiteType.mp (inferInstance : Algebra.FiniteType ℚ _)
  have _ : Algebra.FormallySmooth ℚ (TensorProduct R A ℚ) :=
    formallySmooth_of_isRegularRing_of_perfectField
  refine ⟨⟨inferInstance, inferInstance⟩, fun q hq ↦ ?_⟩
  have := hq.isPrime; let qD : Ideal D := Ideal.map e.toRingHom q
  have hqD_max : qD.IsMaximal := Ideal.map_isMaximal_of_equiv e.toRingEquiv
  have := hqD_max.isPrime
  have hqD_ne : qD ≠ ⊥ := by
    intro hbot
    have hX_ne : algebraMap ℚ[X] D Polynomial.X ≠ 0 := fun h0 ↦
      Polynomial.X_ne_zero (hf_rat_inj ((congrArg Subtype.val h0).trans (map_zero fRatPoly).symm))
    have htop : Ideal.span {algebraMap ℚ[X] D Polynomial.X} = ⊤ := by
      by_contra hne
      exact hX_ne (Ideal.mem_bot.mp ((hbot ▸ hqD_max).eq_of_le hne bot_le ▸
        Ideal.mem_span_singleton_self _))
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp (htop.symm ▸ (Submodule.mem_top : (1 : D) ∈ ⊤))
    have hev : v.1 * fRatPoly Polynomial.X = 1 := congrArg Subtype.val hv
    obtain ⟨Q, hQm, hQe⟩ := v.2
    have hdeg_pos : 0 < Q.natDegree := by
      by_contra h0; have hd0 : Q.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, ← hd0, hQm.coeff_natDegree, map_one,
        Polynomial.eval₂_one] at hQe; exact one_ne_zero hQe
    let g : ℚ[X] := -∑ k ∈ Finset.range Q.natDegree,
      Q.coeff k * Polynomial.X ^ (Q.natDegree - 1 - k)
    have hg : g * Polynomial.X = 1 := by
      apply hf_rat_inj; rw [map_mul, map_one]
      have hmul := congrArg (fRatPoly Polynomial.X ^ (Q.natDegree - 1) * ·) hQe
      rw [mul_zero, Polynomial.eval₂_eq_sum_range, Finset.mul_sum, Finset.sum_range_succ,
        hQm.coeff_natDegree, map_one, one_mul] at hmul
      have hlead : fRatPoly Polynomial.X ^ (Q.natDegree - 1) * v.1 ^ Q.natDegree = v.1 := by
        calc fRatPoly Polynomial.X ^ (Q.natDegree - 1) * v.1 ^ Q.natDegree
            = fRatPoly Polynomial.X ^ (Q.natDegree - 1) * (v.1 ^ (Q.natDegree - 1) * v.1) := by
              rw [← pow_succ, Nat.sub_add_cancel hdeg_pos]
          _ = (v.1 * fRatPoly Polynomial.X) ^ (Q.natDegree - 1) * v.1 := by rw [mul_pow]; ring
          _ = v.1 := by rw [hev, one_pow, one_mul]
      have hsum : ∑ k ∈ Finset.range Q.natDegree,
          fRatPoly Polynomial.X ^ (Q.natDegree - 1) * (algebraMap ℚ[X] K (Q.coeff k) * v.1 ^ k) =
          -fRatPoly g := by
        simp only [g, map_neg, neg_neg, map_sum, map_mul, map_pow]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hklt := Finset.mem_range.mp hk
        change fRatPoly Polynomial.X ^ (Q.natDegree - 1) * (fRatPoly (Q.coeff k) * v.1 ^ k) = _
        rw [show fRatPoly Polynomial.X ^ (Q.natDegree - 1) * (fRatPoly (Q.coeff k) * v.1 ^ k) =
            fRatPoly (Q.coeff k) * fRatPoly Polynomial.X ^ (Q.natDegree - 1 - k) *
              (v.1 * fRatPoly Polynomial.X) ^ k by
            rw [mul_pow]; ring_nf
            rw [← pow_add, show k + (Q.natDegree - 1 - k) = Q.natDegree - 1 by omega],
          hev, one_pow, mul_one]
      rw [hlead, hsum] at hmul
      rw [show fRatPoly g = v.1 by simpa using add_eq_zero_iff_eq_neg.mp hmul, hev]
    have hg_ne : g ≠ 0 := fun h0 ↦ by simp [h0] at hg
    have hdeg := congrArg Polynomial.natDegree hg
    rw [Polynomial.natDegree_mul hg_ne Polynomial.X_ne_zero, Polynomial.natDegree_X,
      Polynomial.natDegree_one] at hdeg; omega
  have _ : IsDiscreteValuationRing (Localization.AtPrime qD) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ hqD_ne _
  have hloc_eq : Localization.AtPrime q ≃+* Localization.AtPrime qD :=
    IsLocalization.ringEquivOfRingEquiv (M := q.primeCompl) (T := qD.primeCompl)
      (Localization.AtPrime q) (Localization.AtPrime qD) e.toRingEquiv (Submonoid.ext fun x ↦ by
        simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
        exact ⟨fun ⟨y, hy, hxy⟩ hx ↦ by
            obtain ⟨z, hz, hzy⟩ :=
              (Ideal.mem_map_iff_of_surjective _ e.toRingEquiv.surjective).mp (hxy ▸ hx)
            exact hy (e.toRingEquiv.injective hzy ▸ hz),
          fun hx ↦ ⟨e.symm x, fun hy ↦ hx ((Ideal.mem_map_iff_of_surjective _
            e.toRingEquiv.surjective).mpr ⟨e.symm x, hy, e.apply_symm_apply x⟩),
            e.apply_symm_apply x⟩⟩)
  exact (ringKrullDim_eq_of_ringEquiv hloc_eq).trans (IsDiscreteValuationRing.ringKrullDim_eq_one _)
private lemma finiteDimensional_of_ringHom_injective {F K L : Type*} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] (φ : K →+* L)
    (hφ : ∀ r : F, φ (algebraMap F K r) = algebraMap F L r)
    [FiniteDimensional F L] : FiniteDimensional F K :=
  Module.Finite.of_injective
    ({ toFun := φ, map_add' := map_add φ,
       map_smul' := fun r x ↦ by
         rw [Algebra.smul_def, RingHom.id_apply, Algebra.smul_def, map_mul, hφ] } : K →ₗ[F] L)
    φ.injective

end XZeroOneIntegralModel

end PaperLib.NumberTheory.Iwasawa.SteinbergSaitoClosure
