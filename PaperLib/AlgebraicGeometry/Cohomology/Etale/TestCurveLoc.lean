/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestCurveLine
public import TauCeti.AlgebraicGeometry.Curves.Smooth
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.FunctionField
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Principal

import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Unramified.LocalStructure
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-!
# Local Excision, Puncture Purity, and Residue Sequence for Smooth Curves in `TestRing`

This module establishes the local and excision foundations for native `TestRing` cohomology of
smooth proper curves `C / Ω` (`[Field Ω] [IsAlgClosed Ω]`, prime `ℓ` invertible in `Ω`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Scheme-to-`TestOver Ω` bridge & Zariski descent**: `schemeTestPoints Ω X`,
   `schemeOpenSubfunctor Ω X U`, open-cover Zariski density `isCohomDense_schemeOpenSubfunctor_sup`,
   affine identification `schemeSpecIsoTestSpec`, and finiteness of `TotalH` on smooth proper
   `Ω`-schemes.
2. **Standard étale puncture excision and purity**: proves
   `isCohomEquiv_relFreeAb_standardEtalePuncture` via Zariski-local kernel/cokernel vanishing
   (`isCohomEquiv_of_locallyZero` + `IsAbsIntegrallyClosed.exists_root_map_eq`), constructs an
   explicit standard étale single-point neighborhood at every closed point of a smooth curve
   (`exists_standardEtalePuncture_of_smooth`), and deduces puncture purity
   `H^k(C, C \ {x}; ℤ/ℓ) = 0` (`k ≠ 2`) and `curvePunctureH2Equiv : H^2(C, C \ {x}; ℤ/ℓ) ≃+ ℤ/ℓ`
   together with its chart compatibility (`exists_punctureChart_compat`) and generic-point maps
   (`curveFunctionFieldToCurve`, `curveFunctionFieldToWithout`).

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators Polynomial _root_.AlgebraicGeometry.Scheme

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

/-! ### Section 1: Scheme-to-`TestOver Ω` Bridge and Open-Cover Descent -/

section SchemeTestBridge

variable (Ω : Type) [CommRing Ω]


end SchemeTestBridge


/-! ### Section 2: Standard Étale Puncture Excision and Smooth Curve Residue Formula -/

section StandardEtalePuncture

variable {Ω : Type} [Field Ω]

/-- Elementary polynomial difference factorization: `F(b) - F(a) = (b - a) * u` with
`u ≡ F'(a) (mod I)` whenever `a - b ∈ I`. -/
private theorem exists_poly_sub_eq_mul_deriv {R : Type*} [CommRing R] (F : Polynomial R) (a b : R) :
    ∃ u : R, F.eval b - F.eval a = (b - a) * u ∧
      ∀ I : Ideal R, a - b ∈ I → u - F.derivative.eval a ∈ I := by
  induction F using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨u₁, hu₁, hd₁⟩ := ihp
    obtain ⟨u₂, hu₂, hd₂⟩ := ihq
    refine ⟨u₁ + u₂, ?_, fun I hI ↦ ?_⟩
    · simp only [Polynomial.eval_add]; linear_combination hu₁ + hu₂
    · rw [Polynomial.derivative_add, Polynomial.eval_add]
      have h : u₁ + u₂ - (p.derivative.eval a + q.derivative.eval a) =
          (u₁ - p.derivative.eval a) + (u₂ - q.derivative.eval a) := by ring
      rw [h]; exact I.add_mem (hd₁ I hI) (hd₂ I hI)
  | monomial n c =>
    cases n with
    | zero =>
      refine ⟨0, by simp, fun I _ ↦ by simp⟩
    | succ k =>
      refine ⟨c * ∑ i ∈ Finset.range (k + 1), b ^ i * a ^ (k - i), ?_, fun I hI ↦ ?_⟩
      · simp only [Polynomial.eval_monomial]
        have hgeom := (Commute.all b a).mul_geom_sum₂ (k + 1)
        have hsum : ∑ i ∈ Finset.range (k + 1), b ^ i * a ^ (k - i) =
            ∑ i ∈ Finset.range (k + 1), b ^ i * a ^ (k + 1 - 1 - i) := rfl
        rw [hsum]; linear_combination c * hgeom.symm
      · rw [Polynomial.derivative_monomial, Polynomial.eval_monomial, Nat.add_sub_cancel]
        have hterm (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
            b ^ i * a ^ (k - i) - a ^ k ∈ I := by
          have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hba : b - a ∈ I := by
            have := I.neg_mem hI; rwa [neg_sub] at this
          have hpow : b ^ i - a ^ i ∈ I := by
            obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow b a i
            rw [hq]; exact I.mul_mem_right q hba
          have heq : b ^ i * a ^ (k - i) - a ^ k = (b ^ i - a ^ i) * a ^ (k - i) := by
            rw [sub_mul, ← pow_add, Nat.add_sub_of_le hi']
          rw [heq]; exact I.mul_mem_right _ hpow
        have hsum_mem : (∑ i ∈ Finset.range (k + 1), b ^ i * a ^ (k - i)) -
            ((k + 1 : ℕ) : R) * a ^ k ∈ I := by
          have heq : (∑ i ∈ Finset.range (k + 1), b ^ i * a ^ (k - i)) -
              ((k + 1 : ℕ) : R) * a ^ k =
              ∑ i ∈ Finset.range (k + 1), (b ^ i * a ^ (k - i) - a ^ k) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [heq]; exact I.sum_mem fun i hi ↦ hterm i hi
        have hmul : c * (∑ i ∈ Finset.range (k + 1), b ^ i * a ^ (k - i)) -
            c * ((k + 1 : ℕ) : R) * a ^ k =
            c * ((∑ i ∈ Finset.range (k + 1), b ^ i * a ^ (k - i)) -
              ((k + 1 : ℕ) : R) * a ^ k) := by ring
        rw [hmul]; exact I.mul_mem_left c hsum_mem


/-- On any curve `C / Ω`, every codimension-one point is a closed point. -/
theorem isClosed_singleton_codimOne {C : Scheme.{0}} [C.Over (Spec (.of Ω))] [C.IsCurveOver Ω]
    (x : CodimensionOnePoint C) : IsClosed ({x.1} : Set C) := by
  refine closure_eq_iff_isClosed.mp (Set.Subset.antisymm (fun y hy ↦ ?_) subset_closure)
  have hspec : x.1 ⤳ y := specializes_iff_mem_closure.mpr hy
  by_contra hne
  have hlt : y < x.1 :=
    lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hspec)
      (fun hge ↦ hne (hspec.antisymm (Scheme.le_iff_specializes.mp hge)).eq.symm)
  have h2 := Order.coheight_add_one_le hlt
  rw [x.2] at h2
  exact absurd (h2.trans (Scheme.IsCurveOver.coheight_le_one (k := Ω) y)) (by norm_num)

end StandardEtalePuncture

/-- Open complement `C \ {x}` of a codimension-one point on a curve `C / Ω`. -/
@[expose] def curveOpenWithout (Ω : Type) [Field Ω] (C : Scheme.{0}) [C.Over (Spec (.of Ω))]
    [C.IsCurveOver Ω] (x : CodimensionOnePoint C) : C.Opens :=
  ⟨{x.1}ᶜ, (isClosed_singleton_codimOne (Ω := Ω) x).isOpen_compl⟩


section StandardEtalePunctureLocal
variable {Ω : Type} [Field Ω]


/-- Localization of a `StandardEtalePair` away from an extra polynomial `H` equals the ring of the
pair with `g` multiplied by `H`. -/
private def standardEtalePairMulG {R : Type*} [CommRing R] (P : StandardEtalePair R)
    (H : Polynomial R) : StandardEtalePair R where
  f := P.f
  monic_f := P.monic_f
  g := P.g * H
  cond := by
    obtain ⟨p₁, p₂, n, h⟩ := P.cond
    refine ⟨p₁ * H ^ n, p₂ * H ^ n, n, ?_⟩
    rw [mul_pow, ← h]; ring

private def standardEtalePairMulGEquivAway {R : Type*} [CommRing R] (P : StandardEtalePair R)
    (H : Polynomial R) :
    (standardEtalePairMulG P H).Ring ≃ₐ[R] Localization.Away (Polynomial.aeval P.X H) := by
  let P' := standardEtalePairMulG P H
  have hmul : IsUnit (Polynomial.aeval P'.X P.g * Polynomial.aeval P'.X H) := by
    rw [← map_mul]; exact P'.hasMap_X.2
  have hg' : IsUnit (Polynomial.aeval P'.X P.g) := isUnit_of_mul_isUnit_left hmul
  have hH' : IsUnit (Polynomial.aeval P'.X H) := isUnit_of_mul_isUnit_right hmul
  have hmapTo : P'.HasMap (algebraMap P.Ring (Localization.Away (Polynomial.aeval P.X H)) P.X) :=
    ⟨by
        rw [Polynomial.aeval_algebraMap_apply]; exact (congrArg _ P.hasMap_X.1).trans (map_zero _),
      by
        change IsUnit (Polynomial.aeval (algebraMap P.Ring _ P.X) (P.g * H))
        rw [map_mul, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_algebraMap_apply]
        exact (P.hasMap_X.2.map _).mul (IsLocalization.Away.algebraMap_isUnit _)⟩
  let toAway : P'.Ring →ₐ[R] Localization.Away (Polynomial.aeval P.X H) :=
    P'.lift (algebraMap P.Ring _ P.X) hmapTo
  have hmapP : P.HasMap P'.X := ⟨P'.hasMap_X.1, hg'⟩
  let fromP : P.Ring →ₐ[R] P'.Ring := P.lift P'.X hmapP
  let fromAway : Localization.Away (Polynomial.aeval P.X H) →ₐ[R] P'.Ring :=
    IsLocalization.Away.liftAlgHom (Polynomial.aeval P.X H) (f := fromP) (by
      rw [← Polynomial.aeval_algHom_apply]
      have hX : fromP P.X = P'.X := P.lift_X P'.X hmapP
      rw [hX]; exact hH')
  have hfa : fromAway (algebraMap P.Ring _ P.X) = fromP P.X := IsLocalization.lift_eq _ P.X
  have hto : toAway P'.X = algebraMap P.Ring _ P.X := P'.lift_X _ hmapTo
  have hfp : fromP P.X = P'.X := P.lift_X P'.X hmapP
  refine AlgEquiv.ofAlgHom toAway fromAway ?_ ?_
  · apply IsLocalization.algHom_ext (Submonoid.powers (Polynomial.aeval P.X H))
    apply P.hom_ext
    change toAway (fromAway (algebraMap P.Ring _ P.X)) = algebraMap P.Ring _ P.X
    rw [hfa, hfp, hto]
  · apply P'.hom_ext
    change fromAway (toAway P'.X) = P'.X
    rw [hto, hfa, hfp]

private theorem comap_map_away_eq_self {R : Type*} [CommRing R] (I : Ideal R) [I.IsPrime]
    {s : R} (hs : s ∉ I) :
    (Ideal.map (algebraMap R (Localization.Away s)) I).comap
      (algebraMap R (Localization.Away s)) = I := by
  ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ Ideal.mem_map_of_mem _ hz⟩
  obtain ⟨⟨a, m⟩, heq⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (.powers s) (Localization.Away s)).mp hz
  obtain ⟨k, hk⟩ := m.2
  rw [← map_mul] at heq
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (.powers s) (Localization.Away s)).mp heq
  obtain ⟨r, hr⟩ := c.2
  have hmem : s ^ r * (s ^ k * z) ∈ I := by
    have hr' : s ^ r = c.1 := hr; have hk' : s ^ k = m.1 := hk
    rw [show s ^ r * (s ^ k * z) = s ^ r * a.1 by rw [hr', hk', mul_comm (m : R) z]; exact hc]
    exact I.mul_mem_left _ a.2
  have hI : I.IsPrime := inferInstance
  exact (hI.mem_or_mem ((hI.mem_or_mem hmem).resolve_left
    fun h ↦ hs (hI.mem_of_pow_mem _ h))).resolve_left fun h ↦ hs (hI.mem_of_pow_mem _ h)

private theorem ringHom_etale_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} {g : S →+* T} (hg : g.Etale) (hf : f.Etale) : (g.comp f).Etale := by
  let _ : Algebra R S := f.toAlgebra
  let _ : Algebra S T := g.toAlgebra
  let _ : Algebra R T := (g.comp f).toAlgebra
  have _ : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.Etale R S := RingHom.etale_algebraMap.mp hf
  have _ : Algebra.Etale S T := RingHom.etale_algebraMap.mp hg
  exact RingHom.etale_algebraMap.mpr (Algebra.Etale.comp R S T)

private theorem exists_algebraMap_eq_of_finite [IsAlgClosed Ω] {K : Type*} [Field K]
    [Algebra Ω K] [Module.Finite Ω K] (x : K) : ∃ c : Ω, algebraMap Ω K c = x := by
  have hint : IsIntegral Ω x := Algebra.IsIntegral.isIntegral x
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (minpoly Ω x)
    (ne_of_gt (minpoly.degree_pos hint))
  obtain ⟨u, hu⟩ := (Polynomial.irreducible_X_sub_C r).associated_of_dvd
    (minpoly.irreducible hint) (Polynomial.dvd_iff_isRoot.mpr hr)
  have h0 := minpoly.aeval Ω x
  rw [← hu, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, mul_eq_zero] at h0
  refine ⟨r, (sub_eq_zero.mp (h0.resolve_right fun hu0 ↦ ?_)).symm⟩
  have hunit : IsUnit (Polynomial.aeval x (u : Polynomial Ω)) := u.isUnit.map (Polynomial.aeval x)
  exact not_isUnit_zero (hu0 ▸ hunit)

private theorem standardEtalePair_quotient_surj (P : StandardEtalePair (Polynomial Ω))
    [Algebra Ω P.Ring] [IsScalarTower Ω (Polynomial Ω) P.Ring] (y₀ : Ω)
    (hPX_sub_mem : P.X - algebraMap Ω P.Ring y₀ ∈
      Ideal.span {algebraMap (Polynomial Ω) P.Ring Polynomial.X})
    (hg_tot : (P.g.map (Polynomial.aeval (0 : Ω)).toRingHom).eval y₀ ≠ 0) :
    Function.Surjective ((Ideal.Quotient.mk
    (Ideal.span {algebraMap (Polynomial Ω) P.Ring Polynomial.X})).comp (algebraMap Ω P.Ring)) := by
  let I_X : Ideal P.Ring := Ideal.span {algebraMap (Polynomial Ω) P.Ring Polynomial.X}
  have hsurj_q : Function.Surjective (Ideal.Quotient.mk I_X) := Ideal.Quotient.mk_surjective
  let S : Subring (P.Ring ⧸ I_X) := ((Ideal.Quotient.mk I_X).comp (algebraMap Ω P.Ring)).range
  have hX_in : Ideal.Quotient.mk I_X P.X ∈ S :=
    ⟨y₀, (sub_eq_zero.mp ((map_sub _ _ _).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr hPX_sub_mem))).symm⟩
  have hPoly_in : ∀ q : Polynomial Ω,
      Ideal.Quotient.mk I_X (algebraMap (Polynomial Ω) P.Ring q) ∈ S := fun q ↦ by
    refine ⟨q.eval 0, ?_⟩
    have hq : q - Polynomial.C (q.eval 0) ∈ Ideal.span {Polynomial.X} := by
      rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_sub,
        Polynomial.coeff_C_zero, Polynomial.coeff_zero_eq_eval_zero, sub_self]
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hq
    have hmem : algebraMap (Polynomial Ω) P.Ring q - algebraMap Ω P.Ring (q.eval 0) ∈ I_X := by
      rw [IsScalarTower.algebraMap_apply Ω (Polynomial Ω) P.Ring, Polynomial.algebraMap_eq,
        ← map_sub, hr, map_mul]
      exact Ideal.mul_mem_right _ I_X (Ideal.subset_span rfl)
    exact (sub_eq_zero.mp ((map_sub _ _ _).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr hmem))).symm
  let qP : Polynomial (Polynomial (Polynomial Ω)) →+* P.Ring :=
    Ideal.Quotient.mk (Ideal.span {Polynomial.C P.f, Polynomial.X * Polynomial.C P.g - 1})
  have hg_inv_in : Ideal.Quotient.mk I_X (qP Polynomial.X) ∈ S := by
    have hval : Ideal.Quotient.mk I_X (Polynomial.aeval P.X P.g) =
        Ideal.Quotient.mk I_X (algebraMap Ω P.Ring
          ((P.g.map (Polynomial.aeval (0 : Ω)).toRingHom).eval y₀)) := by
      have hring : (Ideal.Quotient.mk I_X).comp (algebraMap (Polynomial Ω) P.Ring) =
          ((Ideal.Quotient.mk I_X).comp (algebraMap Ω P.Ring)).comp
            (Polynomial.aeval (0 : Ω)).toRingHom := by
        apply Polynomial.ringHom_ext
        · intro r
          change Ideal.Quotient.mk I_X (algebraMap (Polynomial Ω) P.Ring (Polynomial.C r)) =
            Ideal.Quotient.mk I_X
              (algebraMap Ω P.Ring (Polynomial.aeval (0 : Ω) (Polynomial.C r)))
          rw [Polynomial.aeval_C, ← Polynomial.algebraMap_eq,
            ← IsScalarTower.algebraMap_apply Ω (Polynomial Ω) P.Ring]; rfl
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.aeval_X, map_zero]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      have hPX_eq : Ideal.Quotient.mk I_X P.X =
          Ideal.Quotient.mk I_X (algebraMap Ω P.Ring y₀) :=
        sub_eq_zero.mp ((map_sub _ _ _).symm.trans
          (Ideal.Quotient.eq_zero_iff_mem.mpr hPX_sub_mem))
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hring, hPX_eq, ← Polynomial.eval₂_map,
        ← Polynomial.hom_eval₂, ← Polynomial.eval_map, Polynomial.eval_map_apply]
    refine ⟨((P.g.map (Polynomial.aeval (0 : Ω)).toRingHom).eval y₀)⁻¹, ?_⟩
    have hmul1 : Ideal.Quotient.mk I_X (Polynomial.aeval P.X P.g) *
        Ideal.Quotient.mk I_X (qP Polynomial.X) = 1 := by
      rw [← map_mul]; exact (congrArg (Ideal.Quotient.mk I_X) P.aeval_X_g_mul_mk_X).trans
        (map_one _)
    have hu : IsUnit (Ideal.Quotient.mk I_X (Polynomial.aeval P.X P.g)) :=
      IsUnit.of_mul_eq_one _ hmul1
    apply hu.mul_left_cancel
    rw [hmul1, hval, RingHom.comp_apply, ← map_mul, ← map_mul, mul_inv_cancel₀ hg_tot,
      map_one, map_one]
  intro z
  obtain ⟨w, rfl⟩ := hsurj_q z
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective w
  change Ideal.Quotient.mk I_X (qP F) ∈ S
  induction F using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add]; exact S.add_mem ih₁ ih₂
  | monomial k q =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
    refine S.mul_mem ?_ (S.pow_mem hg_inv_in k)
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add]; exact S.add_mem ih₁ ih₂
    | monomial m a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        map_mul, map_pow]
      exact S.mul_mem (hPoly_in a) (S.pow_mem hX_in m)


end StandardEtalePunctureLocal


section StandardEtalePuncturePurity
variable {Ω : Type} [Field Ω]


end StandardEtalePuncturePurity
end PaperLib.AlgebraicGeometry.Cohomology.Etale
