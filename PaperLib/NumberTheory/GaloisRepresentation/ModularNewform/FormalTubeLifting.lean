module

public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.Smooth.AdicCompletion
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.FormalLaurentField
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCorrBridge
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularDifferential
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.TateCuspMorphism
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.TateDifferentialPullback

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transcendental `CorrZero` Transfer and Smooth-Curve Hensel Residue-Disc Tube Lifting

This module re-exports `FormalLaurentField` and develops the transcendental constant-extension
`CorrZero` transfer and smooth-curve Hensel residue-disc lifting required for the
Coleman–Edixhoven weight-two obstruction under standard Lean axioms:

1. **Transcendental constant-extension transfer** (Section 1): lifts `Pic⁰` Frobenius relations
   over `FormalLaurentMod ℓ`, proves the Bézout `ℤ_{(ℓ)}`-denominator criterion for any
   `CoeffRingAtPrime f ℓ`-algebra `W` with `¬ IsUnit (ℓ : W)`, extends Kähler formal-chart
   pullbacks over `W`, and generalizes
   `ModularDifferential.coleman_edixhoven_weight_two_of_smooth_kaehler_and_castelnuovo_corrZero`
   from `eK : 𝔽̄_ℓ ≃ₐ K_mod` to `FormalLaurentMod ℓ` and `FormalLaurentCharZero L`
   (`coleman_edixhoven_weight_two_of_laurent_kaehler`).
2. **Smooth-curve Hensel residue-disc formal charts and tube lifting** (Section 2): over an
   `I`-adically complete ring `W`, lifts smooth `W ⧸ I`-points to constant `W`-points and unique
   formal neighborhood charts `ψ_P : A →ₐ[R] W⟦X⟧` (`exists_hensel_formal_chart_of_smooth`),
   proves unique residue-disc substitution factorization `φ_Q = (substAlgHom Δ) ∘ ψ_P` via
   `Algebra.FormallyUnramified.ext_of_iInf` (`exists_residue_disc_subst_of_smooth` and
   `exists_residue_disc_subst_of_prime_shift`), and derives the exact Kähler pullback formula
   (`kaehler_tube_pullback_of_residue_disc_point`).

## References

* R. F. Coleman and B. Edixhoven, *On the semi-simplicity of the `U_p`-operator on modular forms*,
  Math. Ann. **310** (1998), 119–127.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  **108**, Princeton Univ. Press (1985), Chs. 2 and 4.
* A. Grothendieck, *Éléments de géométrie algébrique (EGA IV₄)*, Publ. Math. IHÉS **32** (1967),
  §17.
-/

public section

open AlgebraicGeometry CategoryTheory HeckeRing.GL2 IsDedekindDomain
open Matrix.SpecialLinearGroup Polynomial PowerSeries TauCeti TauCeti.AlgebraicGeometry
  UpperHalfPlane
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.ModularDifferential
open PaperLib.GaloisRepresentation.ModularNewform.TateDifferentialPullback
open scoped BigOperators IntermediateField KaehlerDifferential LaurentSeries MatrixGroups
  ModularForm NumberField TensorProduct WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.FormalTubeLifting

universe u v

/-! ### 3. Transcendental Constant-Extension Transfer of `CorrZero` & Laurent Kähler Closure -/

section TranscendentalCorrZeroClosure

/-- Bundled perfect constant-field extension `K / k` for which `K ⊗[k] F` is a domain. -/
structure PerfectConstExtField (k : Type u) (F : Type v) [Field k] [Field F]
    [Algebra k F] where
  /-- The underlying constant-extension field `K`. -/
  K : Type v
  /-- Field instance on `K`. -/
  instField : Field K
  /-- Perfectness instance on `K`. -/
  instPerf : PerfectField K
  /-- `k`-algebra structure on `K`. -/
  instAlg : Algebra k K
  /-- Domain instance on the constant-extension tensor product `K ⊗[k] F`. -/
  instDom : IsDomain (K ⊗[k] F)

/-- Lift an endomorphism of `PicZero K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))` into
`ColemanEdixhovenSemisimplicity.CorrZero (ZMod ℓ) F_mod` supported on `K_mod`. -/
noncomputable def endToColemanCorrZero {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
    (K_mod : Type v) [Field K_mod] [PerfectField K_mod] [Algebra k K_mod]
    [IsDomain (K_mod ⊗[k] F)]
    (ξ : AddMonoid.End (PicZero K_mod (FractionRing (K_mod ⊗[k] F)))) :
    ColemanEdixhovenSemisimplicity.CorrZero k F where
  toEnd K iF iP iA iD := by
    classical
    let p₀ : PerfectConstExtField k F :=
      ⟨K_mod, inferInstance, inferInstance, inferInstance, inferInstance⟩
    let p : PerfectConstExtField k F := ⟨K, iF, iP, iA, iD⟩
    exact if h : p = p₀ then
      @Eq.rec (PerfectConstExtField k F) p₀
        (fun q _ ↦ AddMonoid.End (let _ := q.instField; let _ := q.instAlg; let _ := q.instDom
          PicZero q.K (FractionRing (q.K ⊗[k] F))))
        ξ p h.symm
    else 0

@[simp]
theorem endToColemanCorrZero_toEnd_self {k : Type u} {F : Type v} [Field k] [Field F]
    [Algebra k F] (K_mod : Type v) [Field K_mod] [PerfectField K_mod] [Algebra k K_mod]
    [IsDomain (K_mod ⊗[k] F)]
    (ξ : AddMonoid.End (PicZero K_mod (FractionRing (K_mod ⊗[k] F)))) :
    (endToColemanCorrZero K_mod ξ).toEnd K_mod = ξ := by
  classical
  dsimp only [endToColemanCorrZero]
  simp

private theorem eqRec_end_mul_eq {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
    {p₀ p : PerfectConstExtField k F} (h : p = p₀)
    (ξ : AddMonoid.End (let _ := p₀.instField; let _ := p₀.instAlg; let _ := p₀.instDom
      PicZero p₀.K (FractionRing (p₀.K ⊗[k] F))))
    (f : ∀ q : PerfectConstExtField k F,
      AddMonoid.End (let _ := q.instField; let _ := q.instAlg; let _ := q.instDom
        PicZero q.K (FractionRing (q.K ⊗[k] F))))
    (n : ℕ) (hrel : ξ * f p₀ = n • ξ) :
    (@Eq.rec (PerfectConstExtField k F) p₀
      (fun q _ ↦ AddMonoid.End (let _ := q.instField; let _ := q.instAlg; let _ := q.instDom
        PicZero q.K (FractionRing (q.K ⊗[k] F)))) ξ p h.symm) * f p =
    n • (@Eq.rec (PerfectConstExtField k F) p₀
      (fun q _ ↦ AddMonoid.End (let _ := q.instField; let _ := q.instAlg; let _ := q.instDom
        PicZero q.K (FractionRing (q.K ⊗[k] F)))) ξ p h.symm) := by
  subst h; exact hrel

/-- Any Frobenius power identity on `AddMonoid.End (PicZero K_mod (FractionRing (K_mod ⊗ F_mod)))`
transfers verbatim into `ColemanEdixhovenSemisimplicity.CorrZero (ZMod ℓ) F_mod`. -/
theorem endToColemanCorrZero_frobenius_rel {ℓ : ℕ} [Fact ℓ.Prime] {F_mod : Type v} [Field F_mod]
    [Algebra (ZMod ℓ) F_mod] (K_mod : Type v) [Field K_mod] [PerfectField K_mod]
    [Algebra (ZMod ℓ) K_mod] [IsDomain (K_mod ⊗[ZMod ℓ] F_mod)]
    (ξ : AddMonoid.End (PicZero K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod)))) (s : ℕ)
    (hrel : ξ * (frobeniusCorr ℓ F_mod ^ s).toEnd K_mod = (ℓ ^ (s / 2)) • ξ) :
    endToColemanCorrZero K_mod ξ * frobeniusCorr ℓ F_mod ^ s =
      (ℓ ^ (s / 2)) • endToColemanCorrZero K_mod ξ := by
  classical
  let p₀ : PerfectConstExtField (ZMod ℓ) F_mod :=
    ⟨K_mod, inferInstance, inferInstance, inferInstance, inferInstance⟩
  let fFrob : ∀ q : PerfectConstExtField (ZMod ℓ) F_mod,
      AddMonoid.End (let _ := q.instField; let _ := q.instAlg; let _ := q.instDom
        PicZero q.K (FractionRing (q.K ⊗[ZMod ℓ] F_mod))) :=
    fun q ↦ @ColemanEdixhovenSemisimplicity.CorrZero.toEnd (ZMod ℓ) F_mod _ _ _
      (frobeniusCorr ℓ F_mod ^ s) q.K q.instField q.instPerf q.instAlg q.instDom
  apply ColemanEdixhovenSemisimplicity.CorrZero.ext
  funext K iF iP iA iD
  let p : PerfectConstExtField (ZMod ℓ) F_mod := ⟨K, iF, iP, iA, iD⟩
  change (if h : p = p₀ then
      @Eq.rec (PerfectConstExtField (ZMod ℓ) F_mod) p₀
        (fun q _ ↦ AddMonoid.End (let _ := q.instField; let _ := q.instAlg; let _ := q.instDom
          PicZero q.K (FractionRing (q.K ⊗[ZMod ℓ] F_mod)))) ξ p h.symm
    else 0) * fFrob p =
    (ℓ ^ (s / 2)) • (if h : p = p₀ then
      @Eq.rec (PerfectConstExtField (ZMod ℓ) F_mod) p₀
        (fun q _ ↦ AddMonoid.End (let _ := q.instField; let _ := q.instAlg; let _ := q.instDom
          PicZero q.K (FractionRing (q.K ⊗[ZMod ℓ] F_mod)))) ξ p h.symm
    else 0)
  split_ifs with h
  · exact eqRec_end_mul_eq h ξ fFrob (ℓ ^ (s / 2)) hrel
  · simp

/-- **Bézout Denominator Criterion**: if `φ_W : W →+* L` is an injective ring homomorphism into a
characteristic-`0` field `L` and `ℓ` is a prime that is not a unit in `W`, then every rational
number landing in the image of `φ_W` belongs to `ℤ_{(ℓ)}`. -/
theorem exists_not_dvd_mul_eq_int_of_not_isUnit_prime {W L : Type*} [CommRing W] [Field L]
    [CharZero L] (φ_W : W →+* L) (hφ_inj : Function.Injective φ_W) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓ_nu : ¬ IsUnit (ℓ : W)) {q_val : ℚ} {w : W} (hq : algebraMap ℚ L q_val = φ_W w) :
    ∃ (z : ℤ) (u : ℕ), ¬ ℓ ∣ u ∧ (u : ℚ) * q_val = (z : ℚ) := by
  have hden0 : q_val.den ≠ 0 := q_val.den_nz
  set k : ℕ := q_val.den.factorization ℓ
  set u : ℕ := ordCompl[ℓ] q_val.den
  have hfac : ℓ ^ k * u = q_val.den := Nat.ordProj_mul_ordCompl_eq_self q_val.den ℓ
  have hu_ndvd : ¬ ℓ ∣ u := Nat.not_dvd_ordCompl hℓ hden0
  have hq_eq : (q_val.den : L) * φ_W w = (q_val.num : L) := by
    rw [← hq, ← map_natCast (algebraMap ℚ L), ← map_mul]
    have hmul : (q_val.den : ℚ) * q_val = (q_val.num : ℚ) := by
      rw [mul_comm]; exact Rat.mul_den_eq_num q_val
    rw [hmul, map_intCast]
  have hW_eq : (q_val.den : W) * w = (q_val.num : W) := by
    apply hφ_inj
    rw [map_mul, map_natCast, map_intCast, hq_eq]
  have hk0 : k = 0 := by
    by_contra hk_ne
    have hℓ_dvd_den : ℓ ∣ q_val.den := by
      rw [← hfac]
      exact dvd_mul_of_dvd_left (dvd_pow_self ℓ hk_ne) u
    have hcop_nat : Nat.Coprime ℓ q_val.num.natAbs :=
      (q_val.reduced.symm.coprime_dvd_left hℓ_dvd_den)
    have hcop_int : IsCoprime (ℓ : ℤ) q_val.num := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
      exact hcop_nat
    obtain ⟨a, b, hab⟩ := hcop_int
    have hℓ_dvd_num : (ℓ : W) ∣ (q_val.num : W) := by
      rw [← hW_eq, ← hfac, Nat.cast_mul, Nat.cast_pow]
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
      rw [hk', pow_succ']
      exact ⟨(ℓ : W) ^ k' * (u : W) * w, by ring⟩
    obtain ⟨c, hc⟩ := hℓ_dvd_num
    have h1 : (ℓ : W) * ((a : W) + (b : W) * c) = 1 := by
      have hcast := congrArg (Int.cast (R := W)) hab
      push_cast at hcast
      rw [hc] at hcast
      linear_combination hcast
    exact hℓ_nu (isUnit_iff_exists_inv.mpr ⟨(a : W) + (b : W) * c, h1⟩)
  have hden_eq_u : q_val.den = u := by rw [← hfac, hk0, pow_zero, one_mul]
  refine ⟨q_val.num, u, hu_ndvd, ?_⟩
  rw [← hden_eq_u, mul_comm]
  exact Rat.mul_den_eq_num q_val

/-- **Pullback of an Integral Kähler Differential Along a Formal `W`-Chart**: given an `R`-algebra
`A` and an `R`-algebra `W`, pulls `ω₀ ∈ Ω[A⁄R]` back to `h ∈ W⟦X⟧` along `ψ : A →ₐ[R] W⟦X⟧`. -/
noncomputable def kaehlerToPowerSeriesDerivOver {R A W : Type*} [CommRing R] [CommRing A]
    [CommRing W] [Algebra R A] [Algebra R W] (ψ : A →ₐ[R] W⟦X⟧) : Ω[A⁄R] →ₗ[R] W⟦X⟧ :=
  let _ : Algebra A W⟦X⟧ := ψ.toRingHom.toAlgebra
  let _ : IsScalarTower R A W⟦X⟧ :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := A) (A := W⟦X⟧) fun r ↦ (ψ.commutes r).symm
  let Dψ : Derivation R A W⟦X⟧ :=
    { toLinearMap :=
        { toFun := fun a ↦ d⁄dX (ψ a)
          map_add' := fun a b ↦ by rw [map_add, map_add]
          map_smul' := fun r a ↦ by
            simp only [RingHom.id_apply, Algebra.smul_def]
            rw [map_mul, ψ.commutes, PowerSeries.algebraMap_apply, Derivation.leibniz, smul_eq_mul,
              smul_eq_mul, PowerSeries.derivative_C, mul_zero, add_zero] }
      map_one_eq_zero' := by change d⁄dX (ψ 1) = 0; rw [map_one, PowerSeries.derivative_one]
      leibniz' := fun a b ↦ by
        change d⁄dX (ψ (a * b)) = a • d⁄dX (ψ b) + b • d⁄dX (ψ a)
        rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Algebra.smul_def,
          Algebra.smul_def]
        rfl }
  Dψ.liftKaehlerDifferential.restrictScalars R

@[simp]
theorem kaehlerToPowerSeriesDerivOver_D {R A W : Type*} [CommRing R] [CommRing A] [CommRing W]
    [Algebra R A] [Algebra R W] (ψ : A →ₐ[R] W⟦X⟧) (a : A) :
    kaehlerToPowerSeriesDerivOver ψ (KaehlerDifferential.D R A a) = d⁄dX (ψ a) := by
  let _ : Algebra A W⟦X⟧ := ψ.toRingHom.toAlgebra
  have : IsScalarTower R A W⟦X⟧ :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := A) (A := W⟦X⟧) fun r ↦ (ψ.commutes r).symm
  exact Derivation.liftKaehlerDifferential_comp_D _ a

@[simp]
theorem kaehlerToPowerSeriesDerivOver_smul {R A W : Type*} [CommRing R] [CommRing A] [CommRing W]
    [Algebra R A] [Algebra R W] (ψ : A →ₐ[R] W⟦X⟧) (a : A) (ω₀ : Ω[A⁄R]) :
    kaehlerToPowerSeriesDerivOver ψ (a • ω₀) = ψ a * kaehlerToPowerSeriesDerivOver ψ ω₀ := by
  let _ : Algebra A W⟦X⟧ := ψ.toRingHom.toAlgebra
  have : IsScalarTower R A W⟦X⟧ :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := A) (A := W⟦X⟧) fun r ↦ (ψ.commutes r).symm
  exact (Derivation.liftKaehlerDifferential _).map_smul a ω₀

/-- **Formal Chain Rule for `kaehlerToPowerSeriesDerivOver`**: composing `ψ : A →ₐ[R] W⟦X⟧` with
substitution `X ↦ g` (`HasSubst g`) pulls every `ω₀ ∈ Ω[A⁄R]` back by `h(g) · (d⁄dX g)`. -/
theorem kaehlerToPowerSeriesDerivOver_comp_subst {R A W : Type*} [CommRing R] [CommRing A]
    [CommRing W] [Algebra R A] [Algebra R W] (ψ : A →ₐ[R] W⟦X⟧) {g : W⟦X⟧}
    (hg : PowerSeries.HasSubst g) (ω₀ : Ω[A⁄R]) :
    kaehlerToPowerSeriesDerivOver (((PowerSeries.substAlgHom hg).restrictScalars R).comp ψ) ω₀ =
      (kaehlerToPowerSeriesDerivOver ψ ω₀).subst g * d⁄dX g := by
  have hmem : ω₀ ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨a, rfl⟩
    rw [kaehlerToPowerSeriesDerivOver_D, kaehlerToPowerSeriesDerivOver_D, AlgHom.comp_apply,
      AlgHom.restrictScalars_apply, PowerSeries.coe_substAlgHom hg, PowerSeries.derivative_subst hg]
  · rw [map_zero, map_zero, ← PowerSeries.coe_substAlgHom hg, map_zero, zero_mul]
  · intro x y _ _ hx hy
    rw [map_add, map_add, PowerSeries.subst_add hg, add_mul, hx, hy]
  · intro a x _ hx
    rw [kaehlerToPowerSeriesDerivOver_smul, kaehlerToPowerSeriesDerivOver_smul, AlgHom.comp_apply,
      AlgHom.restrictScalars_apply, PowerSeries.coe_substAlgHom hg, PowerSeries.subst_mul hg,
      hx, mul_assoc]

/-- Base-changed formal-chart evaluation `(K_f ⊗[R] Ω[A⁄R]) →ₗ[K_f] L⟦X⟧` along `ψ : A →ₐ[R] W⟦X⟧`
and a compatible ring homomorphism `φ_W : W →+* L`. -/
noncomputable def kaehlerBaseChangeToPowerSeriesDerivOver {R K_f A W L : Type*} [CommRing R]
    [Field K_f] [CommRing A] [CommRing W] [Field L] [Algebra R A] [Algebra R K_f] [Algebra R W]
    [Algebra K_f L] [Algebra R L] [IsScalarTower R K_f L]
    (φ_W : W →+* L) (hφ_R : ∀ r : R, φ_W (algebraMap R W r) = algebraMap R L r)
    (ψ : A →ₐ[R] W⟦X⟧) : (K_f ⊗[R] Ω[A⁄R]) →ₗ[K_f] L⟦X⟧ :=
  let mapWL : W⟦X⟧ →ₗ[R] L⟦X⟧ :=
    { toFun := PowerSeries.map φ_W
      map_add' := map_add _
      map_smul' := fun r P ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul,
          PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply, PowerSeries.map_C, hφ_R] }
  (mapWL.comp (kaehlerToPowerSeriesDerivOver ψ)).liftBaseChange K_f

@[simp]
theorem kaehlerBaseChangeToPowerSeriesDerivOver_tmul {R K_f A W L : Type*} [CommRing R]
    [Field K_f] [CommRing A] [CommRing W] [Field L] [Algebra R A] [Algebra R K_f] [Algebra R W]
    [Algebra K_f L] [Algebra R L] [IsScalarTower R K_f L]
    (φ_W : W →+* L) (hφ_R : ∀ r : R, φ_W (algebraMap R W r) = algebraMap R L r)
    (ψ : A →ₐ[R] W⟦X⟧) (c : K_f) (ω₀ : Ω[A⁄R]) :
    kaehlerBaseChangeToPowerSeriesDerivOver φ_W hφ_R ψ (c ⊗ₜ[R] ω₀) =
      c • PowerSeries.map φ_W (kaehlerToPowerSeriesDerivOver ψ ω₀) := by
  rw [kaehlerBaseChangeToPowerSeriesDerivOver, LinearMap.liftBaseChange_tmul]
  rfl

/-- **Formal Residue-Tube Pullback over Any `CoeffRingAtPrime f ℓ`-Algebra `W`**: given
`(ℓ : K_f) ^ B₀ • ω = 1 ⊗ₜ ω₀`, `ψ : A →ₐ[R] W⟦X⟧`, and `V : W⟦X⟧` with `constantCoeff V = 0`,
the pullback along `(substAlgHom (ℓ • V)) ∘ ψ` equals
`(map φ_W h).subst (map φ_W (ℓ • V)) * d⁄dX (map φ_W (ℓ • V))`. -/
theorem tube_pullback_of_smooth_model_kaehlerOver {R K_f A W L : Type*} [CommRing R] [Field K_f]
    [CommRing A] [CommRing W] [Field L] [Algebra R A] [Algebra R K_f] [Algebra R W]
    [Algebra K_f L] [Algebra R L] [IsScalarTower R K_f L]
    (φ_W : W →+* L) (hφ_R : ∀ r : R, φ_W (algebraMap R W r) = algebraMap R L r) (ℓ : ℕ)
    {ω : K_f ⊗[R] Ω[A⁄R]} {B₀ : ℕ} {ω₀ : Ω[A⁄R]} (hω₀ : (ℓ : K_f) ^ B₀ • ω = 1 ⊗ₜ[R] ω₀)
    (ψ : A →ₐ[R] W⟦X⟧) {V : W⟦X⟧} (hV : PowerSeries.constantCoeff V = 0) :
    have hsub : PowerSeries.HasSubst ((ℓ : W) • V) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hV])
    let h := kaehlerToPowerSeriesDerivOver ψ ω₀
    (ℓ : L) ^ B₀ • kaehlerBaseChangeToPowerSeriesDerivOver φ_W hφ_R
        (((PowerSeries.substAlgHom hsub).restrictScalars R).comp ψ) ω =
      (PowerSeries.map φ_W h).subst (PowerSeries.map φ_W ((ℓ : W) • V)) *
        d⁄dX (PowerSeries.map φ_W ((ℓ : W) • V)) := by
  have hsub : PowerSeries.HasSubst ((ℓ : W) • V) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hV])
  dsimp only
  have hsmul_eq : (ℓ : L) ^ B₀ • kaehlerBaseChangeToPowerSeriesDerivOver φ_W hφ_R
        (((PowerSeries.substAlgHom hsub).restrictScalars R).comp ψ) ω =
      kaehlerBaseChangeToPowerSeriesDerivOver φ_W hφ_R
        (((PowerSeries.substAlgHom hsub).restrictScalars R).comp ψ) ((ℓ : K_f) ^ B₀ • ω) := by
    let P₀ : L⟦X⟧ := kaehlerBaseChangeToPowerSeriesDerivOver φ_W hφ_R
      (((PowerSeries.substAlgHom hsub).restrictScalars R).comp ψ) ω
    rw [LinearMap.map_smul]
    change (ℓ : L) ^ B₀ • P₀ = (ℓ : K_f) ^ B₀ • P₀
    rw [show ((ℓ : K_f) ^ B₀ : K_f) = ((ℓ ^ B₀ : ℕ) : K_f) by simp,
      show ((ℓ : L) ^ B₀ : L) = ((ℓ ^ B₀ : ℕ) : L) by simp, Nat.cast_smul_eq_nsmul,
      Nat.cast_smul_eq_nsmul]
  rw [hsmul_eq, hω₀, kaehlerBaseChangeToPowerSeriesDerivOver_tmul, one_smul,
    kaehlerToPowerSeriesDerivOver_comp_subst ψ hsub ω₀, map_mul,
    show PowerSeries.map φ_W ((kaehlerToPowerSeriesDerivOver ψ ω₀).subst ((ℓ : W) • V)) =
      (PowerSeries.map φ_W (kaehlerToPowerSeriesDerivOver ψ ω₀)).subst
        (PowerSeries.map φ_W ((ℓ : W) • V)) from
      PowerSeries.map_subst hsub (kaehlerToPowerSeriesDerivOver ψ ω₀),
    powerSeries_map_derivative]

/-- **General Constant-Extension & Coefficient-Ring Coleman–Edixhoven Obstruction**: given ANY
perfect algebraically closed `ZMod ℓ`-field `K_mod`, ANY nonspecial divisor
`WeilDivisor.ofFinset S_K` of `Divisor.dim = 1`, ANY characteristic-`0` extension `K / L` with a
derivation `derK` and injective embedding `embL : L⟦X⟧ →+* K`, and ANY
`CoeffRingAtPrime f ℓ`-algebra `W` with injective `φ_W : W →+* L` and `¬ IsUnit (ℓ : W)`, a lifted
formal-chart tube pullback contradicts the degeneracy relation `a_ℓ(f)^2 = 4 χ(ℓ) ℓ`. -/
theorem coleman_edixhoven_weight_two_of_nonspecial_chart
    {N M ℓ : ℕ} [NeZero N] [NeZero M] [Fact ℓ.Prime] (hℓN : ¬ ℓ ∣ N) (hNM : N ∣ M)
    (f : HeckeRing.GL2.Newform N 2)
    {F_mod K_mod : Type} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    [Field K_mod] [PerfectField K_mod] [Algebra (ZMod ℓ) K_mod]
    [IsDomain (K_mod ⊗[ZMod ℓ] F_mod)]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod)
    (E₁_K : ColemanEdixhovenSemisimplicity.CorrZero (ZMod ℓ) F_mod)
    (hrel : E₁_K * frobeniusCorr ℓ F_mod ^ (4 * Nat.totient M) =
      (ℓ ^ (4 * Nat.totient M / 2)) • E₁_K)
    {Q_q Q_s Q_inf : Place K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))}
    (hQq : Q_q.degree = 1) (hQs : Q_s.degree = 1) (hQinf : Q_inf.degree = 1)
    (hshift : ∀ g : FractionRing (K_mod ⊗[ZMod ℓ] F_mod),
      g ∈ Q_q.integers ↔
        (coeffFrobeniusEquiv ℓ F_mod K_mod)^[4 * Nat.totient M] g ∈ Q_s.integers)
    (hinf : ∀ g : FractionRing (K_mod ⊗[ZMod ℓ] F_mod),
      g ∈ Q_inf.integers ↔ coeffFrobeniusEquiv ℓ F_mod K_mod g ∈ Q_inf.integers)
    {D_q_mod D_s_mod : Divisor K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))}
    (hdeg_qm : Divisor.degree D_q_mod = 0) (hdeg_sm : Divisor.degree D_s_mod = 0)
    (hDq_mod : picZeroMk D_q_mod hdeg_qm =
      E₁_K.toEnd K_mod
        (picZeroMk (WeilDivisor.ofPoint Q_q - WeilDivisor.ofPoint Q_inf) (by simp [hQq, hQinf])))
    (hDs_mod : picZeroMk D_s_mod hdeg_sm =
      E₁_K.toEnd K_mod
        (picZeroMk (WeilDivisor.ofPoint Q_s - WeilDivisor.ofPoint Q_inf) (by simp [hQs, hQinf])))
    {S_K : Finset (Place K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod)))}
    (hSK_dim : Divisor.dim (WeilDivisor.ofFinset S_K :
      Divisor K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))) = 1)
    {L K F₀ : Type} [Field L] [CharZero L] [Algebra (TauCeti.CoefficientField f) L]
    [Field K] [CharZero K] [IsAlgClosed K] [Algebra L K]
    [Field F₀] [Algebra L F₀] [IsDomain (K ⊗[L] F₀)]
    (hF₀ : IsFunctionField L F₀)
    (hFE₀ : IsFunctionField K (FractionRing (K ⊗[L] F₀)))
    (derK : Derivation L K K)
    (x_unif : Place K (FractionRing (K ⊗[L] F₀)) → F₀)
    (a_unif : Place K (FractionRing (K ⊗[L] F₀)) → K)
    (ht_unif : ∀ Q : Place K (FractionRing (K ⊗[L] F₀)),
      Q.ord (algebraMap (K ⊗[L] F₀) _ (1 ⊗ₜ[L] x_unif Q) -
        algebraMap K _ (a_unif Q)) = 1)
    (ω : ↥(weilDifferentialSpace K (FractionRing (K ⊗[L] F₀))))
    (hω_reg : (ω : Module.Dual K _) ∈
      weilDifferentialFiltration (0 : Divisor K (FractionRing (K ⊗[L] F₀))))
    (red : Divisor K (FractionRing (K ⊗[L] F₀)) →+
      Divisor K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod)))
    (hred_nonneg : ∀ C, 0 ≤ C → 0 ≤ red C)
    (hred_prin : ∀ u : (FractionRing (K ⊗[L] F₀))ˣ,
      ∃ u' : (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))ˣ,
        Divisor.principal (isFunctionField_fractionRing_tensorProduct hF_mod K_mod) u' =
          red (Divisor.principal hFE₀ u))
    (D_q_lift D_s_lift : Divisor K (FractionRing (K ⊗[L] F₀)))
    (hdeg_ql : Divisor.degree D_q_lift = 0) (hdeg_sl : Divisor.degree D_s_lift = 0)
    (hred_Dq : red D_q_lift = D_q_mod) (hred_Ds : red D_s_lift = D_s_mod)
    (embL : L⟦X⟧ →+* K) (hembL_inj : Function.Injective embL)
    {W A_mod : Type*} [CommRing W] [Algebra (CoeffRingAtPrime f ℓ) W]
    (φ_W : W →+* L) (hφ_inj : Function.Injective φ_W) (hℓ_nu : ¬ IsUnit (ℓ : W))
    (hφ_R : ∀ r : CoeffRingAtPrime f ℓ,
      φ_W (algebraMap (CoeffRingAtPrime f ℓ) W r) =
        algebraMap (TauCeti.CoefficientField f) L (coeffRingAtPrimeHom f ℓ r))
    [CommRing A_mod] [Algebra (CoeffRingAtPrime f ℓ) A_mod]
    (ω_alg : let _ : Algebra (CoeffRingAtPrime f ℓ) (TauCeti.CoefficientField f) :=
        (coeffRingAtPrimeHom f ℓ).toAlgebra
      TauCeti.CoefficientField f ⊗[CoeffRingAtPrime f ℓ] Ω[A_mod⁄CoeffRingAtPrime f ℓ])
    {N₁ e : ℕ} (hN₁ : 0 < N₁) (he : 1 ≤ e)
    (B_lift : Divisor K (FractionRing (K ⊗[L] F₀)))
    (hdeg_Bl : Divisor.degree B_lift = genus K (FractionRing (K ⊗[L] F₀)))
    (hB_const : ∀ Q ∈ B_lift.support, derK (a_unif Q) = 0)
    (hred_B : red B_lift = WeilDivisor.ofFinset S_K)
    (hchart : ∀ (A : Divisor K (FractionRing (K ⊗[L] F₀))),
      0 ≤ A → red A = WeilDivisor.ofFinset S_K → ∀ Q ∈ A.support,
        ∃ (ψ_Q : A_mod →ₐ[CoeffRingAtPrime f ℓ] W⟦X⟧)
          (V_Q : W⟦X⟧) (hV_Q : PowerSeries.constantCoeff V_Q = 0),
          let _ : Algebra (CoeffRingAtPrime f ℓ) (TauCeti.CoefficientField f) :=
            (coeffRingAtPrimeHom f ℓ).toAlgebra
          let _ : Algebra (CoeffRingAtPrime f ℓ) L :=
            ((algebraMap (TauCeti.CoefficientField f) L).comp
              (coeffRingAtPrimeHom f ℓ)).toAlgebra
          have : IsScalarTower (CoeffRingAtPrime f ℓ) (TauCeti.CoefficientField f) L :=
            IsScalarTower.of_algebraMap_eq (R := CoeffRingAtPrime f ℓ)
              (S := TauCeti.CoefficientField f) (A := L) fun _ ↦ rfl
          have hsub : PowerSeries.HasSubst ((ℓ : W) • V_Q) :=
            PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hV_Q])
          weilDiffLeadingCoeff hFE₀ isIntegrallyClosedIn_of_isAlgClosed
              (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE₀) (ht_unif Q) ω *
            derK (a_unif Q) =
          embL (kaehlerBaseChangeToPowerSeriesDerivOver φ_W hφ_R
            (((PowerSeries.substAlgHom hsub).restrictScalars (CoeffRingAtPrime f ℓ)).comp ψ_Q)
            ω_alg))
    (hcusp_q : horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω D_q_lift =
      embL ((N₁ : L) •
        ((PowerSeries.map φ_W (PowerSeries.mk fun k ↦
          algebraMap (CoeffRingAtPrime f ℓ) W
            (algebraMap (𝓞 (TauCeti.CoefficientField f)) (CoeffRingAtPrime f ℓ)
              (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1))))).subst
                (PowerSeries.X ^ e) *
          d⁄dX (PowerSeries.X ^ e))))
    (hcusp_s : horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω D_s_lift =
      embL ((N₁ : L) •
        ((PowerSeries.map φ_W (PowerSeries.mk fun k ↦
          algebraMap (CoeffRingAtPrime f ℓ) W
            (algebraMap (𝓞 (TauCeti.CoefficientField f)) (CoeffRingAtPrime f ℓ)
              (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1))))).subst
              ((PowerSeries.X ^ e) ^ (ℓ ^ (4 * Nat.totient M))) *
          d⁄dX ((PowerSeries.X ^ e) ^ (ℓ ^ (4 * Nat.totient M)))))) :
    (qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 ≠
      4 * (f.χ (ZMod.unitOfCoprime ℓ ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hℓN)) : ℂ) *
        (ℓ : ℂ) := by
  classical
  have hℓ : ℓ.Prime := Fact.out
  intro hdeg
  let _ : Algebra (CoeffRingAtPrime f ℓ) (TauCeti.CoefficientField f) :=
    (coeffRingAtPrimeHom f ℓ).toAlgebra
  let _ : Algebra (CoeffRingAtPrime f ℓ) L :=
    ((algebraMap (TauCeti.CoefficientField f) L).comp (coeffRingAtPrimeHom f ℓ)).toAlgebra
  have : IsScalarTower (CoeffRingAtPrime f ℓ) (TauCeti.CoefficientField f) L :=
    IsScalarTower.of_algebraMap_eq (R := CoeffRingAtPrime f ℓ)
      (S := TauCeti.CoefficientField f) (A := L) fun _ ↦ rfl
  set s := 4 * Nat.totient M
  obtain ⟨hs4, _⟩ := halfHeckeEigenvalue_pow_four_mul_totient f hℓ hℓN hdeg M hNM
  obtain ⟨B₀, ω₀, hω₀, -⟩ := exists_uniform_prime_denom_kaehler_of_smooth_model f ℓ ω_alg
  obtain ⟨hpic0, _, _⟩ := exists_principal_of_corrZero_frobenius_rel hF_mod K_mod
    E₁_K s hrel hQq hQs hQinf hshift hinf hdeg_qm hdeg_sm hDq_mod hDs_mod
  set D₀ : Divisor K (FractionRing (K ⊗[L] F₀)) := (ℓ ^ (s / 2)) • D_q_lift - D_s_lift
  have hdeg_D₀ : Divisor.degree D₀ = 0 := by
    dsimp only [D₀]
    rw [Divisor.degree_sub, ← natCast_zsmul, Divisor.degree_zsmul, hdeg_ql, hdeg_sl]; simp
  obtain ⟨A, H, hA_nonneg, hA_deg, hDBA⟩ :=
    exists_effective_divisor_and_principal_of_degree_zero hFE₀ hdeg_Bl hdeg_D₀
  have hred_D₀ : red D₀ = (ℓ ^ (s / 2)) • D_q_mod - D_s_mod := by
    dsimp only [D₀]; rw [map_sub, map_nsmul, hred_Dq, hred_Ds]
  have hred_D₀_deg : Divisor.degree (red D₀) = 0 := by
    rw [hred_D₀, Divisor.degree_sub, ← natCast_zsmul, Divisor.degree_zsmul, hdeg_qm, hdeg_sm]; simp
  have hred_D₀_zero : picZeroMk (red D₀) hred_D₀_deg = 0 := by
    rw [picZeroMk_eq_zero_iff (isFunctionField_fractionRing_tensorProduct hF_mod K_mod)] at hpic0 ⊢
    rwa [hred_D₀]
  have hred_A : red A = WeilDivisor.ofFinset S_K := by
    rw [← hred_B]
    exact eq_nonspecial_of_reduction_principal hFE₀
      (isFunctionField_fractionRing_tensorProduct hF_mod K_mod) red hred_nonneg
      hred_prin hA_nonneg (by rw [hred_B]; exact WeilDivisor.ofFinset_nonneg S_K)
      (by rw [hred_B]; exact hSK_dim) hDBA hred_D₀_deg hred_D₀_zero
  have hpair_eq :
      horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω D₀ =
        horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω A := by
    have h0 := horizontalDivisorPairing_principal hF₀ hFE₀ derK x_unif a_unif ht_unif ω hω_reg H
    rw [← hDBA, map_sub, map_add,
      horizontalDivisorPairing_eq_zero_of_derK_eq_zero hFE₀ derK x_unif a_unif ht_unif ω hB_const,
      add_zero, sub_eq_zero] at h0
    exact h0
  set r := genus K (FractionRing (K ⊗[L] F₀))
  have hcard_le : A.support.card ≤ r := card_support_le_genus_of_nonneg hFE₀ hA_nonneg hA_deg
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := A.support) (β := Fin r)
    (by rw [Fintype.card_coe, Fintype.card_fin]; exact hcard_le)
  have hchart_A := hchart A hA_nonneg hred_A
  let m_vec : Fin r → ℤ := fun i ↦
    if hi : ∃ Q : A.support, ι Q = i then A.coeff hi.choose.1 else 0
  let h_vec : Fin r → W⟦X⟧ := fun i ↦
    if hi : ∃ Q : A.support, ι Q = i then
      kaehlerToPowerSeriesDerivOver (hchart_A hi.choose.1 hi.choose.2).choose ω₀
    else 0
  let V_vec : Fin r → W⟦X⟧ := fun i ↦
    if hi : ∃ Q : A.support, ι Q = i then
      (hchart_A hi.choose.1 hi.choose.2).choose_spec.choose
    else 0
  have hV0 : ∀ i : Fin r, PowerSeries.constantCoeff (V_vec i) = 0 := fun i ↦ by
    dsimp only [V_vec]
    split_ifs with hi
    · exact (hchart_A hi.choose.1 hi.choose.2).choose_spec.choose_spec.1
    · exact map_zero _
  have hembL_scale : ∀ (P : L⟦X⟧), (ℓ : K) ^ B₀ * embL P = embL ((ℓ : L) ^ B₀ • P) := fun P ↦ by
    have hsmul : (ℓ : L) ^ B₀ • P = (ℓ ^ B₀ : ℕ) • P := by
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    rw [hsmul, map_nsmul, nsmul_eq_mul, Nat.cast_pow]
  let g_f : W⟦X⟧ := PowerSeries.mk fun k ↦
    algebraMap (CoeffRingAtPrime f ℓ) W
      (algebraMap (𝓞 (TauCeti.CoefficientField f)) (CoeffRingAtPrime f ℓ)
        (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1)))
  have hpull :
      ((ℓ : L) ^ B₀ * (N₁ : L)) •
          ((ℓ : L) ^ (s / 2) •
              ((PowerSeries.map φ_W g_f).subst (PowerSeries.X ^ e) * d⁄dX (PowerSeries.X ^ e)) -
            (PowerSeries.map φ_W g_f).subst ((PowerSeries.X ^ e) ^ (ℓ ^ s)) *
              d⁄dX ((PowerSeries.X ^ e) ^ (ℓ ^ s))) =
        ∑ i : Fin r, (m_vec i : L) •
          ((PowerSeries.map φ_W (h_vec i)).subst (PowerSeries.map φ_W ((ℓ : W) • V_vec i)) *
            d⁄dX (PowerSeries.map φ_W ((ℓ : W) • V_vec i))) := by
    apply hembL_inj
    have hLHS :
        embL (((ℓ : L) ^ B₀ * (N₁ : L)) •
            ((ℓ : L) ^ (s / 2) •
                ((PowerSeries.map φ_W g_f).subst (PowerSeries.X ^ e) * d⁄dX (PowerSeries.X ^ e)) -
              (PowerSeries.map φ_W g_f).subst ((PowerSeries.X ^ e) ^ (ℓ ^ s)) *
                d⁄dX ((PowerSeries.X ^ e) ^ (ℓ ^ s)))) =
          (ℓ : K) ^ B₀ * horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω D₀ := by
      have hsplit :
          (((ℓ : L) ^ B₀ * (N₁ : L)) •
              ((ℓ : L) ^ (s / 2) •
                  ((PowerSeries.map φ_W g_f).subst (PowerSeries.X ^ e) *
                    d⁄dX (PowerSeries.X ^ e)) -
                (PowerSeries.map φ_W g_f).subst ((PowerSeries.X ^ e) ^ (ℓ ^ s)) *
                  d⁄dX ((PowerSeries.X ^ e) ^ (ℓ ^ s))) : L⟦X⟧) =
            (ℓ ^ (s / 2) : ℕ) •
              ((ℓ : L) ^ B₀ • ((N₁ : L) •
                ((PowerSeries.map φ_W g_f).subst (PowerSeries.X ^ e) *
                  d⁄dX (PowerSeries.X ^ e)))) -
            ((ℓ : L) ^ B₀ • ((N₁ : L) •
              ((PowerSeries.map φ_W g_f).subst ((PowerSeries.X ^ e) ^ (ℓ ^ s)) *
                d⁄dX ((PowerSeries.X ^ e) ^ (ℓ ^ s))))) := by
        simp only [smul_sub, smul_smul, ← Nat.cast_smul_eq_nsmul L, Nat.cast_pow]
        congr 2; ring
      rw [hsplit, map_sub, map_nsmul, ← hembL_scale, ← hembL_scale, ← hcusp_q, ← hcusp_s]
      dsimp only [D₀]
      rw [map_sub, map_nsmul, mul_sub, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow]; ring
    have hRHS :
        embL (∑ i : Fin r, (m_vec i : L) •
            ((PowerSeries.map φ_W (h_vec i)).subst (PowerSeries.map φ_W ((ℓ : W) • V_vec i)) *
              d⁄dX (PowerSeries.map φ_W ((ℓ : W) • V_vec i)))) =
          (ℓ : K) ^ B₀ * horizontalDivisorPairing hFE₀ derK x_unif a_unif ht_unif ω A := by
      rw [map_sum, horizontalDivisorPairing_apply, Finset.mul_sum]
      have hsum_range :
          ∑ i : Fin r, embL ((m_vec i : L) •
              ((PowerSeries.map φ_W (h_vec i)).subst (PowerSeries.map φ_W ((ℓ : W) • V_vec i)) *
                d⁄dX (PowerSeries.map φ_W ((ℓ : W) • V_vec i)))) =
          ∑ i ∈ Finset.univ.image ι, embL ((m_vec i : L) •
              ((PowerSeries.map φ_W (h_vec i)).subst (PowerSeries.map φ_W ((ℓ : W) • V_vec i)) *
                d⁄dX (PowerSeries.map φ_W ((ℓ : W) • V_vec i)))) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        have hnot : ¬ ∃ Q : A.support, ι Q = i := by
          rintro ⟨Q, rfl⟩; exact hi (Finset.mem_image_of_mem ι (Finset.mem_univ Q))
        dsimp only [m_vec]; simp [hnot]
      rw [hsum_range, Finset.sum_image (fun _ _ _ _ h ↦ ι.injective h),
        ← Finset.sum_coe_sort A.support]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      have hexQ : ∃ Q' : A.support, ι Q' = ι Q := ⟨Q, rfl⟩
      have hch : hexQ.choose = Q := ι.injective hexQ.choose_spec
      have hmQ : m_vec (ι Q) = A.coeff Q.1 := by
        dsimp only [m_vec]; simp only [hexQ, ↓reduceDIte, hch]
      have hhQ : h_vec (ι Q) =
          kaehlerToPowerSeriesDerivOver (hchart_A Q.1 Q.2).choose ω₀ := by
        dsimp only [h_vec]; simp only [hexQ, ↓reduceDIte, hch]
      have hVQ : V_vec (ι Q) = (hchart_A Q.1 Q.2).choose_spec.choose := by
        dsimp only [V_vec]; simp only [hexQ, ↓reduceDIte, hch]
      have hval := (hchart_A Q.1 Q.2).choose_spec.choose_spec.2
      have htube := tube_pullback_of_smooth_model_kaehlerOver φ_W hφ_R ℓ hω₀
        (hchart_A Q.1 Q.2).choose (hchart_A Q.1 Q.2).choose_spec.choose_spec.1
      have hterm :
          embL ((PowerSeries.map φ_W (h_vec (ι Q))).subst
              (PowerSeries.map φ_W ((ℓ : W) • V_vec (ι Q))) *
            d⁄dX (PowerSeries.map φ_W ((ℓ : W) • V_vec (ι Q)))) =
          (ℓ : K) ^ B₀ *
            (weilDiffLeadingCoeff hFE₀ isIntegrallyClosedIn_of_isAlgClosed
              (Q.1.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE₀) (ht_unif Q.1) ω *
              derK (a_unif Q.1)) := by
        rw [hhQ, hVQ, ← htube, ← hembL_scale, ← hval]
      rw [hmQ, Int.cast_smul_eq_zsmul, map_zsmul, hterm, zsmul_eq_mul]; ring
    exact hLHS.trans ((congrArg ((ℓ : K) ^ B₀ * ·) hpair_eq).trans hRHS.symm)
  have hinv_W : ∀ q : ℕ, q.Prime → q ≠ ℓ → IsUnit (q : W) := fun q hq hqℓ ↦ by
    simpa only [map_natCast] using
      (isUnit_natCast_coeffRingAtPrime f ℓ hq hqℓ).map (algebraMap (CoeffRingAtPrime f ℓ) W)
  have hcoeff_If : ∀ k : ℕ, 1 ≤ k →
      PowerSeries.coeff k (formalPrimitiveOfHom φ_W g_f) =
        algebraMap (TauCeti.CoefficientField f) L (newformFormalIntegralCoeff f k) := fun k hk ↦ by
    have hk0 : k ≠ 0 := by omega
    rw [coeff_formalPrimitiveOfHom, newformFormalIntegralCoeff_of_pos f hk]
    simp only [hk0, ↓reduceIte, g_f, PowerSeries.coeff_mk, Nat.sub_add_cancel hk, hφ_R,
      coeffRingAtPrimeHom_algebraMap, Algebra.smul_def, div_eq_inv_mul, map_mul, map_inv₀,
      map_natCast]
  refine not_exists_bounded_prime_denom_telescopic hℓ hs4 hN₁ ⟨B₀, fun m hm ↦ ?_⟩
  obtain ⟨d, hd⟩ := bounded_prime_denom_of_principal_divisor_pullback φ_W hℓ hinv_W g_f he
    m_vec h_vec V_vec hV0 hpull (ℓ ^ (s * m))
  have hexp_sm : ℓ ^ (s * m) = ℓ ^ s * ℓ ^ (s * (m - 1)) := by
    rw [← pow_add]; congr 1
    cases m with | zero => omega | succ k => simp [Nat.mul_succ, add_comm]
  rw [hcoeff_If (ℓ ^ (s * m)) (Nat.one_le_pow _ _ hℓ.pos),
    show PowerSeries.coeff (ℓ ^ (s * m))
      (PowerSeries.expand (ℓ ^ s) (pow_ne_zero s hℓ.ne_zero) (formalPrimitiveOfHom φ_W g_f)) =
      algebraMap (TauCeti.CoefficientField f) L
        (newformFormalIntegralCoeff f (ℓ ^ (s * (m - 1)))) by
        rw [hexp_sm, PowerSeries.coeff_expand_mul]; exact hcoeff_If _ (Nat.one_le_pow _ _ hℓ.pos)]
    at hd
  have htele := congrArg (algebraMap (TauCeti.CoefficientField f) L)
    (telescopic_formalIntegralCoeff_eq f hℓ hℓN hdeg M hNM N₁ hm)
  simp only [map_mul, map_sub, map_pow, map_natCast, map_div₀] at htele
  have hq_map :
      algebraMap ℚ L ((ℓ : ℚ) ^ B₀ * (((N₁ * s : ℕ) : ℚ) / (ℓ : ℚ) ^ (s * (m - 1) / 2))) =
        φ_W ((ℓ : W) * d) := by
    rw [map_mul, map_pow, map_natCast, map_div₀, map_natCast, map_pow, map_natCast,
      ← htele, ← mul_assoc, hd]
  obtain ⟨z, u, hu_ndvd, hzu⟩ :=
    exists_not_dvd_mul_eq_int_of_not_isUnit_prime φ_W hφ_inj hℓ hℓ_nu hq_map
  exact ⟨z, u, hu_ndvd, by linear_combination hzu⟩

/-- **Transcendental Constant-Extension Coleman–Edixhoven Closure (`FormalLaurentMod` &
`FormalLaurentCharZero`)**: generalizes
`ModularDifferential.coleman_edixhoven_weight_two_of_smooth_kaehler_and_castelnuovo_corrZero` from
`eK : 𝔽̄_ℓ ≃ₐ K_mod` to `K_mod := FormalLaurentMod ℓ` (with `2g` constant `𝔽̄_ℓ`-places via
`exists_nonspecial_constExt_ofFinset`), `K := FormalLaurentCharZero L`,
`derK := formalLaurentCharZeroDeriv L`, and any `CoeffRingAtPrime f ℓ`-algebra `W` with injective
`φ_W : W →+* L` and `¬ IsUnit (ℓ : W)`. -/
theorem coleman_edixhoven_weight_two_of_laurent_kaehler
    {N M ℓ : ℕ} [NeZero N] [NeZero M] [Fact ℓ.Prime] (hℓN : ¬ ℓ ∣ N) (hNM : N ∣ M)
    (f : HeckeRing.GL2.Newform N 2)
    {F_mod : Type} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    [IsDomain (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod)]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod) (hex_mod : IsIntegrallyClosedIn (ZMod ℓ) F_mod)
    (E₁_K : ColemanEdixhovenSemisimplicity.CorrZero (ZMod ℓ) F_mod)
    (hrel : E₁_K * frobeniusCorr ℓ F_mod ^ (4 * Nat.totient M) =
      (ℓ ^ (4 * Nat.totient M / 2)) • E₁_K)
    {Q_q Q_s Q_inf : Place (FormalLaurentMod ℓ)
      (FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod))}
    (hQq : Q_q.degree = 1) (hQs : Q_s.degree = 1) (hQinf : Q_inf.degree = 1)
    (hshift : ∀ g : FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod),
      g ∈ Q_q.integers ↔
        (coeffFrobeniusEquiv ℓ F_mod (FormalLaurentMod ℓ))^[4 * Nat.totient M] g ∈ Q_s.integers)
    (hinf : ∀ g : FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod),
      g ∈ Q_inf.integers ↔
        coeffFrobeniusEquiv ℓ F_mod (FormalLaurentMod ℓ) g ∈ Q_inf.integers)
    {D_q_mod D_s_mod : Divisor (FormalLaurentMod ℓ)
      (FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod))}
    (hdeg_qm : Divisor.degree D_q_mod = 0) (hdeg_sm : Divisor.degree D_s_mod = 0)
    (hDq_mod : picZeroMk D_q_mod hdeg_qm =
      E₁_K.toEnd (FormalLaurentMod ℓ)
        (picZeroMk (WeilDivisor.ofPoint Q_q - WeilDivisor.ofPoint Q_inf) (by simp [hQq, hQinf])))
    (hDs_mod : picZeroMk D_s_mod hdeg_sm =
      E₁_K.toEnd (FormalLaurentMod ℓ)
        (picZeroMk (WeilDivisor.ofPoint Q_s - WeilDivisor.ofPoint Q_inf) (by simp [hQs, hQinf])))
    (badPts₀ : Finset (Place (AlgebraicClosure (ZMod ℓ))
      (GeomFunctionField (ZMod ℓ) F_mod hF_mod hex_mod)))
    {L F₀ : Type} [Field L] [CharZero L] [Algebra (TauCeti.CoefficientField f) L]
    [Field F₀] [Algebra L F₀] [IsDomain (FormalLaurentCharZero L ⊗[L] F₀)]
    (hF₀ : IsFunctionField L F₀)
    (hFE₀ : IsFunctionField (FormalLaurentCharZero L)
      (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)))
    (x_unif : Place (FormalLaurentCharZero L) (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)) → F₀)
    (a_unif : Place (FormalLaurentCharZero L) (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)) →
      FormalLaurentCharZero L)
    (ht_unif : ∀ Q : Place (FormalLaurentCharZero L)
      (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)),
      Q.ord (algebraMap (FormalLaurentCharZero L ⊗[L] F₀) _ (1 ⊗ₜ[L] x_unif Q) -
        algebraMap (FormalLaurentCharZero L) _ (a_unif Q)) = 1)
    (ω : ↥(weilDifferentialSpace (FormalLaurentCharZero L)
      (FractionRing (FormalLaurentCharZero L ⊗[L] F₀))))
    (hω_reg : (ω : Module.Dual (FormalLaurentCharZero L) _) ∈
      weilDifferentialFiltration (0 : Divisor (FormalLaurentCharZero L)
        (FractionRing (FormalLaurentCharZero L ⊗[L] F₀))))
    (red : Divisor (FormalLaurentCharZero L) (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)) →+
      Divisor (FormalLaurentMod ℓ) (FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod)))
    (hred_nonneg : ∀ C, 0 ≤ C → 0 ≤ red C)
    (hred_prin : ∀ u : (FractionRing (FormalLaurentCharZero L ⊗[L] F₀))ˣ,
      ∃ u' : (FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod))ˣ,
        Divisor.principal
          (isFunctionField_fractionRing_tensorProduct hF_mod (FormalLaurentMod ℓ)) u' =
          red (Divisor.principal hFE₀ u))
    (D_q_lift D_s_lift : Divisor (FormalLaurentCharZero L)
      (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)))
    (hdeg_ql : Divisor.degree D_q_lift = 0) (hdeg_sl : Divisor.degree D_s_lift = 0)
    (hred_Dq : red D_q_lift = D_q_mod) (hred_Ds : red D_s_lift = D_s_mod)
    {W A_mod : Type*} [CommRing W] [Algebra (CoeffRingAtPrime f ℓ) W]
    (φ_W : W →+* L) (hφ_inj : Function.Injective φ_W) (hℓ_nu : ¬ IsUnit (ℓ : W))
    (hφ_R : ∀ r : CoeffRingAtPrime f ℓ,
      φ_W (algebraMap (CoeffRingAtPrime f ℓ) W r) =
        algebraMap (TauCeti.CoefficientField f) L (coeffRingAtPrimeHom f ℓ r))
    [CommRing A_mod] [Algebra (CoeffRingAtPrime f ℓ) A_mod]
    (ω_alg : let _ : Algebra (CoeffRingAtPrime f ℓ) (TauCeti.CoefficientField f) :=
        (coeffRingAtPrimeHom f ℓ).toAlgebra
      TauCeti.CoefficientField f ⊗[CoeffRingAtPrime f ℓ] Ω[A_mod⁄CoeffRingAtPrime f ℓ])
    {N₁ e : ℕ} (hN₁ : 0 < N₁) (he : 1 ≤ e)
    (hlift_chart : ∀ (S₀ : Finset (Place (AlgebraicClosure (ZMod ℓ))
        (GeomFunctionField (ZMod ℓ) F_mod hF_mod hex_mod)))
      (S_K : Finset (Place (FormalLaurentMod ℓ)
        (FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod)))),
      Disjoint S₀ badPts₀ →
      (∀ Q, Q ∈ S_K ↔ ∃ P₀ ∈ S₀, geomPlaceToConstExt hF_mod hex_mod (FormalLaurentMod ℓ) P₀ = Q) →
      Divisor.dim (WeilDivisor.ofFinset S_K : Divisor (FormalLaurentMod ℓ)
        (FractionRing (FormalLaurentMod ℓ ⊗[ZMod ℓ] F_mod))) = 1 →
      ∃ B_lift : Divisor (FormalLaurentCharZero L)
          (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)),
        Divisor.degree B_lift =
          genus (FormalLaurentCharZero L) (FractionRing (FormalLaurentCharZero L ⊗[L] F₀)) ∧
        (∀ Q ∈ B_lift.support, formalLaurentCharZeroDeriv L (a_unif Q) = 0) ∧
        red B_lift = WeilDivisor.ofFinset S_K ∧
        ∀ (A : Divisor (FormalLaurentCharZero L)
            (FractionRing (FormalLaurentCharZero L ⊗[L] F₀))),
          0 ≤ A → red A = WeilDivisor.ofFinset S_K → ∀ Q ∈ A.support,
            ∃ (ψ_Q : A_mod →ₐ[CoeffRingAtPrime f ℓ] W⟦X⟧)
              (V_Q : W⟦X⟧) (hV_Q : PowerSeries.constantCoeff V_Q = 0),
              let _ : Algebra (CoeffRingAtPrime f ℓ) (TauCeti.CoefficientField f) :=
                (coeffRingAtPrimeHom f ℓ).toAlgebra
              let _ : Algebra (CoeffRingAtPrime f ℓ) L :=
                ((algebraMap (TauCeti.CoefficientField f) L).comp
                  (coeffRingAtPrimeHom f ℓ)).toAlgebra
              have : IsScalarTower (CoeffRingAtPrime f ℓ) (TauCeti.CoefficientField f) L :=
                IsScalarTower.of_algebraMap_eq (R := CoeffRingAtPrime f ℓ)
                  (S := TauCeti.CoefficientField f) (A := L) fun _ ↦ rfl
              have hsub : PowerSeries.HasSubst ((ℓ : W) • V_Q) :=
                PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hV_Q])
              weilDiffLeadingCoeff hFE₀ isIntegrallyClosedIn_of_isAlgClosed
                  (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE₀) (ht_unif Q) ω *
                formalLaurentCharZeroDeriv L (a_unif Q) =
              powerSeriesToFormalLaurentCharZero L
                (kaehlerBaseChangeToPowerSeriesDerivOver φ_W hφ_R
                  (((PowerSeries.substAlgHom hsub).restrictScalars (CoeffRingAtPrime f ℓ)).comp ψ_Q)
                  ω_alg))
    (hcusp_q : horizontalDivisorPairing hFE₀ (formalLaurentCharZeroDeriv L) x_unif a_unif ht_unif ω
        D_q_lift =
      powerSeriesToFormalLaurentCharZero L ((N₁ : L) •
        ((PowerSeries.map φ_W (PowerSeries.mk fun k ↦
          algebraMap (CoeffRingAtPrime f ℓ) W
            (algebraMap (𝓞 (TauCeti.CoefficientField f)) (CoeffRingAtPrime f ℓ)
              (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1))))).subst
                (PowerSeries.X ^ e) *
          d⁄dX (PowerSeries.X ^ e))))
    (hcusp_s : horizontalDivisorPairing hFE₀ (formalLaurentCharZeroDeriv L) x_unif a_unif ht_unif ω
        D_s_lift =
      powerSeriesToFormalLaurentCharZero L ((N₁ : L) •
        ((PowerSeries.map φ_W (PowerSeries.mk fun k ↦
          algebraMap (CoeffRingAtPrime f ℓ) W
            (algebraMap (𝓞 (TauCeti.CoefficientField f)) (CoeffRingAtPrime f ℓ)
              (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) (k + 1))))).subst
              ((PowerSeries.X ^ e) ^ (ℓ ^ (4 * Nat.totient M))) *
          d⁄dX ((PowerSeries.X ^ e) ^ (ℓ ^ (4 * Nat.totient M)))))) :
    (qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 ≠
      4 * (f.χ (ZMod.unitOfCoprime ℓ ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr hℓN)) : ℂ) *
        (ℓ : ℂ) :=
  (exists_nonspecial_constExt_ofFinset hF_mod hex_mod (FormalLaurentMod ℓ) badPts₀).elim
    fun S₀ hS₀ ↦ hS₀.elim fun S_K ⟨hS₀disj, hS₀_img, _, _, hSK_dim⟩ ↦
      (hlift_chart S₀ S_K hS₀disj hS₀_img hSK_dim).elim
        fun B_lift ⟨hdeg_Bl, hB_const, hred_B, hchart⟩ ↦
          coleman_edixhoven_weight_two_of_nonspecial_chart hℓN hNM f hF_mod E₁_K hrel hQq hQs
            hQinf hshift hinf hdeg_qm hdeg_sm hDq_mod hDs_mod hSK_dim hF₀ hFE₀
            (formalLaurentCharZeroDeriv L) x_unif a_unif ht_unif ω hω_reg red hred_nonneg
            hred_prin D_q_lift D_s_lift hdeg_ql hdeg_sl hred_Dq hred_Ds
            (powerSeriesToFormalLaurentCharZero L) (powerSeriesToFormalLaurentCharZero_injective L)
            φ_W hφ_inj hℓ_nu hφ_R ω_alg hN₁ he B_lift hdeg_Bl hB_const hred_B hchart hcusp_q
            hcusp_s

end TranscendentalCorrZeroClosure

/-! ### 4. Smooth-Curve Hensel Residue-Disc Formal Charts and Tube Lifting -/

section HenselFormalChartsAndTubeLifting

/-- In any formal power series ring `W⟦X⟧`, `⨅ n, (Ideal.span {X}) ^ n = ⊥`. -/
theorem iInf_pow_span_X_eq_bot (W : Type*) [CommRing W] :
    ⨅ n : ℕ, (Ideal.span {PowerSeries.X} : Ideal W⟦X⟧) ^ n = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Ideal.mem_iInf] at hf
  rw [Ideal.mem_bot]
  ext k
  have hmem : f ∈ Ideal.span {(PowerSeries.X : W⟦X⟧) ^ (k + 1)} := by
    rw [← Ideal.span_singleton_pow]; exact hf (k + 1)
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hmem
  rw [PowerSeries.coeff_X_pow_mul']
  simp

/-- Every element of `I.map PowerSeries.C` has all coefficients in `I`. -/
theorem coeff_mem_of_mem_map_C {W : Type*} [CommRing W] {I : Ideal W} {f : W⟦X⟧}
    (hf : f ∈ I.map (PowerSeries.C (R := W))) : ∀ k : ℕ, PowerSeries.coeff k f ∈ I := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨a, ha, rfl⟩ k
    rw [PowerSeries.coeff_C]
    split_ifs
    · exact ha
    · exact I.zero_mem
  · intro k; simp [I.zero_mem]
  · intro x y _ _ hx hy k
    rw [map_add]; exact I.add_mem (hx k) (hy k)
  · intro g x _ hx k
    rw [smul_eq_mul, PowerSeries.coeff_mul]
    exact I.sum_mem fun p _ ↦ I.mul_mem_left _ (hx p.2)

/-- If `⨅ n, I ^ n = ⊥` in `W`, then `⨅ n, (I.map C ⊔ Ideal.span {X}) ^ n = ⊥` in `W⟦X⟧`. -/
theorem iInf_pow_map_C_sup_span_X_eq_bot {W : Type*} [CommRing W] {I : Ideal W}
    (hI : ⨅ n : ℕ, I ^ n = ⊥) :
    ⨅ n : ℕ, (I.map (PowerSeries.C (R := W)) ⊔ Ideal.span {PowerSeries.X} : Ideal W⟦X⟧) ^ n =
      ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Ideal.mem_iInf] at hf
  rw [Ideal.mem_bot]
  ext k
  rw [map_zero, ← Ideal.mem_bot, ← hI, Ideal.mem_iInf]
  intro m
  have hle :
      (I.map (PowerSeries.C (R := W)) ⊔ Ideal.span {PowerSeries.X} : Ideal W⟦X⟧) ^ (k + m) ≤
        (I ^ m).map (PowerSeries.C (R := W)) ⊔ Ideal.span {(PowerSeries.X : W⟦X⟧) ^ (k + 1)} := by
    have hpow : ∀ n : ℕ,
        (I.map (PowerSeries.C (R := W)) ⊔ Ideal.span {PowerSeries.X} : Ideal W⟦X⟧) ^ n ≤
          ⨆ i ∈ Finset.range (n + 1),
            (I ^ i).map (PowerSeries.C (R := W)) *
              Ideal.span {(PowerSeries.X : W⟦X⟧) ^ (n - i)} := by
      intro n
      induction n with
      | zero =>
        simp only [pow_zero, Nat.zero_add, Finset.range_one, Finset.mem_singleton,
          iSup_iSup_eq_left, Nat.sub_zero, Ideal.span_singleton_one, Ideal.one_eq_top,
          Ideal.map_top, Ideal.top_mul, le_refl]
      | succ n ih =>
        rw [pow_succ, Ideal.mul_sup]
        refine sup_le ?_ ?_
        · refine (Ideal.mul_mono_left ih).trans ?_
          rw [Ideal.iSup_mul]
          refine iSup_le fun i ↦ ?_
          rw [Ideal.iSup_mul]
          refine iSup_le fun hi ↦ ?_
          have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hmem_succ : i + 1 ∈ Finset.range (n + 1 + 1) :=
            Finset.mem_range.mpr (by omega)
          refine le_trans ?_ (le_iSup₂ (f := fun j (_ : j ∈ Finset.range (n + 1 + 1)) ↦
            (I ^ j).map (PowerSeries.C (R := W)) *
              Ideal.span {(PowerSeries.X : W⟦X⟧) ^ (n + 1 - j)}) (i + 1) hmem_succ)
          rw [show n + 1 - (i + 1) = n - i by omega, pow_succ, Ideal.map_mul, mul_right_comm]
        · refine (Ideal.mul_mono_left ih).trans ?_
          rw [Ideal.iSup_mul]
          refine iSup_le fun i ↦ ?_
          rw [Ideal.iSup_mul]
          refine iSup_le fun hi ↦ ?_
          have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hmem_succ : i ∈ Finset.range (n + 1 + 1) := Finset.mem_range.mpr (by omega)
          refine le_trans ?_ (le_iSup₂ (f := fun j (_ : j ∈ Finset.range (n + 1 + 1)) ↦
            (I ^ j).map (PowerSeries.C (R := W)) *
              Ideal.span {(PowerSeries.X : W⟦X⟧) ^ (n + 1 - j)}) i hmem_succ)
          rw [mul_assoc, Ideal.span_singleton_mul_span_singleton, ← pow_succ,
            show n - i + 1 = n + 1 - i by omega]
    refine (hpow (k + m)).trans (iSup₂_le fun i hi ↦ ?_)
    have hi_le : i ≤ k + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases him : m ≤ i
    · refine le_sup_of_le_left (Ideal.mul_le_left.trans ?_)
      exact Ideal.map_mono (Ideal.pow_le_pow_right him)
    · refine le_sup_of_le_right (Ideal.mul_le_right.trans ?_)
      rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
      exact Ideal.pow_le_pow_right (by omega)
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (hle (hf (k + m)))
  rw [map_add]
  have hv0 : PowerSeries.coeff k v = 0 := by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hv
    rw [PowerSeries.coeff_X_pow_mul']
    simp
  rw [hv0, add_zero]
  exact coeff_mem_of_mem_map_C hu k

/-- **Hensel Point Lifting for Formally Smooth Algebras**: over an `I`-adically complete ring `W`,
every `W ⧸ I`-point `P : A →ₐ[R] W ⧸ I` of a formally smooth `R`-algebra `A` lifts to a `W`-point
`P_lift : A →ₐ[R] W`. -/
theorem exists_hensel_point_lift_of_formallySmooth {R A W : Type*} [CommRing R] [CommRing A]
    [CommRing W] [Algebra R A] [Algebra R W] [Algebra.FormallySmooth R A]
    (I : Ideal W) [IsAdicComplete I W] (P : A →ₐ[R] W ⧸ I) :
    ∃ P_lift : A →ₐ[R] W, (Ideal.Quotient.mkₐ R I).comp P_lift = P :=
  Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete P

/-- **Constant-Lift Derivative Vanishing**: if `ι : W →+* FormalLaurentCharZero L` lands in
elements algebraic over `L`, then every `W`-point `P_lift : A →ₐ[R] W` has vanishing horizontal
derivative `formalLaurentCharZeroDeriv L (ι (P_lift a)) = 0`. -/
theorem formalLaurentCharZeroDeriv_hensel_lift_eq_zero {R A W : Type*} {L : Type u}
    [CommRing R] [CommRing A] [CommRing W] [Field L] [CharZero L]
    [Algebra R A] [Algebra R W] (ι : W →+* FormalLaurentCharZero L)
    (hι_alg : ∀ w : W, IsAlgebraic L (ι w)) (P_lift : A →ₐ[R] W) (a : A) :
    formalLaurentCharZeroDeriv L (ι (P_lift a)) = 0 :=
  formalLaurentCharZeroDeriv_eq_zero_of_isAlgebraic (hι_alg (P_lift a))

private theorem isUnit_of_mk_eq_of_isAdicComplete {W : Type*} [CommRing W] (I : Ideal W)
    [IsAdicComplete I W] {a b : W} (hb : IsUnit b)
    (hmk : Ideal.Quotient.mk I a = Ideal.Quotient.mk I b) : IsUnit a := by
  obtain ⟨u, rfl⟩ := hb
  have hdiff : a - (u : W) ∈ I := Ideal.Quotient.eq.mp hmk
  have hmem : (↑u⁻¹ : W) * (a - (u : W)) ∈ Ring.jacobson W :=
    IsAdicComplete.le_jacobson I (I.mul_mem_left _ hdiff)
  have h1u : IsUnit ((↑u⁻¹ : W) * (a - (u : W)) * 1 + 1) :=
    Ring.mem_jacobson_iff.mp hmem 1
  have heq : a = (u : W) * ((↑u⁻¹ : W) * (a - (u : W)) * 1 + 1) := by
    rw [mul_one, mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]
  rw [heq]
  exact u.isUnit.mul h1u

/-- `R`-algebra isomorphism `W⟦X⟧ ⧸ Ideal.span {X} ≃ₐ[R] W` induced by `constantCoeff`. -/
noncomputable def powerSeriesQuotSpanXEquiv {R W : Type*} [CommRing R] [CommRing W] [Algebra R W] :
    (W⟦X⟧ ⧸ (Ideal.span {PowerSeries.X} : Ideal W⟦X⟧)) ≃ₐ[R] W := by
  let cHom : W⟦X⟧ →ₐ[R] W :=
    { PowerSeries.constantCoeff with
      commutes' := fun r ↦ by
        change PowerSeries.constantCoeff (PowerSeries.C (algebraMap R W r)) = algebraMap R W r
        exact PowerSeries.constantCoeff_C _ }
  have hker : RingHom.ker cHom.toRingHom = Ideal.span {PowerSeries.X} := by
    ext f
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  exact (Ideal.quotientEquivAlgOfEq R hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := cHom) PowerSeries.constantCoeff_surj)

@[simp]
theorem powerSeriesQuotSpanXEquiv_mk {R W : Type*} [CommRing R] [CommRing W] [Algebra R W]
    (f : W⟦X⟧) :
    powerSeriesQuotSpanXEquiv (R := R) (Ideal.Quotient.mk (Ideal.span {PowerSeries.X}) f) =
      PowerSeries.constantCoeff f := by rfl

/-- Canonical `R`-algebra lift `Localization.Away g →ₐ[R] B` of `φ : A →ₐ[R] B` sending `g` to a
unit. -/
noncomputable def awayLiftAlgHom {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (g : A) (φ : A →ₐ[R] B) (hg : IsUnit (φ g)) :
    Localization.Away g →ₐ[R] B where
  __ := IsLocalization.Away.lift (g := φ.toRingHom) g hg
  commutes' r := by
    change IsLocalization.Away.lift (g := φ.toRingHom) g hg
        (algebraMap R (Localization.Away g) r) = algebraMap R B r
    rw [IsScalarTower.algebraMap_apply R A (Localization.Away g), IsLocalization.Away.lift_eq]
    exact φ.commutes r

@[simp]
theorem awayLiftAlgHom_algebraMap {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (g : A) (φ : A →ₐ[R] B) (hg : IsUnit (φ g)) (a : A) :
    awayLiftAlgHom g φ hg (algebraMap A (Localization.Away g) a) = φ a := by
  exact IsLocalization.Away.lift_eq (g := φ.toRingHom) g hg a

private lemma isScalarTower_aeval {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (x : A) :
    let _ : Algebra R[X] A := (Polynomial.aeval x).toRingHom.toAlgebra
    IsScalarTower R R[X] A := by
  let _ : Algebra R[X] A := (Polynomial.aeval x).toRingHom.toAlgebra
  exact IsScalarTower.of_algebraMap_eq (R := R) (S := R[X]) (A := A) fun r ↦ by
    simp [RingHom.algebraMap_toAlgebra]

private theorem exists_formal_chart_of_lift {R A W : Type*} [CommRing R] [CommRing A]
    [CommRing W] [Algebra R A] [Algebra R W] (x g : A) (P_lift : A →ₐ[R] W)
    (hg_unit : IsUnit (P_lift g))
    (het : let _ : Algebra R[X] A := (Polynomial.aeval x).toRingHom.toAlgebra
      have : IsScalarTower R R[X] A :=
        IsScalarTower.of_algebraMap_eq (R := R) (S := R[X]) (A := A) fun r ↦ by
          simp [RingHom.algebraMap_toAlgebra]
      Algebra.FormallyEtale R[X] (Localization.Away g)) :
    ∃ ψ_P : A →ₐ[R] W⟦X⟧,
      IsUnit (ψ_P g) ∧
      ψ_P x = PowerSeries.C (P_lift x) + PowerSeries.X ∧
      ∀ a : A, PowerSeries.constantCoeff (ψ_P a) = P_lift a := by
  let _ : Algebra R[X] A := (Polynomial.aeval x).toRingHom.toAlgebra
  have : IsScalarTower R R[X] A := isScalarTower_aeval x
  have : Algebra.FormallyEtale R[X] (Localization.Away g) := het
  let Plift_g : Localization.Away g →ₐ[R] W := awayLiftAlgHom g P_lift hg_unit
  let _ : Algebra R[X] W⟦X⟧ :=
    (Polynomial.aeval (PowerSeries.C (P_lift x) + PowerSeries.X)).toRingHom.toAlgebra
  have : IsScalarTower R R[X] W⟦X⟧ :=
    isScalarTower_aeval (PowerSeries.C (P_lift x) + PowerSeries.X)
  let q_base : Localization.Away g →ₐ[R] W⟦X⟧ ⧸ (Ideal.span {PowerSeries.X} : Ideal W⟦X⟧) :=
    (powerSeriesQuotSpanXEquiv (R := R) (W := W)).symm.toAlgHom.comp Plift_g
  let q_poly : Localization.Away g →ₐ[R[X]] W⟦X⟧ ⧸ (Ideal.span {PowerSeries.X} : Ideal W⟦X⟧) :=
    { q_base with
      commutes' := fun p ↦ by
        change q_base (algebraMap R[X] (Localization.Away g) p) =
          algebraMap R[X] (W⟦X⟧ ⧸ (Ideal.span {PowerSeries.X} : Ideal W⟦X⟧)) p
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ =>
          rw [map_add, map_add, map_add, hp₁, hp₂]
        | monomial n r =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, map_pow, map_pow,
            map_pow]
          have hC : q_base (algebraMap R[X] (Localization.Away g) (Polynomial.C r)) =
              algebraMap R[X] (W⟦X⟧ ⧸ (Ideal.span {PowerSeries.X} : Ideal W⟦X⟧))
                (Polynomial.C r) := by
            rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply R R[X],
              ← IsScalarTower.algebraMap_apply R R[X], q_base.commutes]
          have hX : q_base (algebraMap R[X] (Localization.Away g) Polynomial.X) =
              algebraMap R[X] (W⟦X⟧ ⧸ (Ideal.span {PowerSeries.X} : Ideal W⟦X⟧)) Polynomial.X := by
            apply (powerSeriesQuotSpanXEquiv (R := R) (W := W)).injective
            rw [show q_base (algebraMap R[X] (Localization.Away g) Polynomial.X) =
                (powerSeriesQuotSpanXEquiv (R := R)).symm (P_lift x) by
                  dsimp only [q_base, Plift_g]
                  rw [IsScalarTower.algebraMap_apply R[X] A (Localization.Away g)]
                  simp [RingHom.algebraMap_toAlgebra]]
            rw [AlgEquiv.apply_symm_apply, IsScalarTower.algebraMap_apply R[X] W⟦X⟧
                (W⟦X⟧ ⧸ (Ideal.span {PowerSeries.X} : Ideal W⟦X⟧)),
              show algebraMap R[X] W⟦X⟧ Polynomial.X = PowerSeries.C (P_lift x) + PowerSeries.X by
                simp [RingHom.algebraMap_toAlgebra]]
            change P_lift x = powerSeriesQuotSpanXEquiv (R := R)
              (Ideal.Quotient.mk (Ideal.span {PowerSeries.X})
                (PowerSeries.C (P_lift x) + PowerSeries.X))
            rw [powerSeriesQuotSpanXEquiv_mk, map_add, PowerSeries.constantCoeff_C,
              PowerSeries.constantCoeff_X, add_zero]
          rw [hC, hX] }
  obtain ⟨ψ_g, hψ_g⟩ :=
    Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
      (I := (Ideal.span {PowerSeries.X} : Ideal W⟦X⟧)) q_poly
  let ψ_P : A →ₐ[R] W⟦X⟧ :=
    (ψ_g.restrictScalars R).comp (IsScalarTower.toAlgHom R A (Localization.Away g))
  have hψ_x : ψ_P x = PowerSeries.C (P_lift x) + PowerSeries.X := by
    have h1 := ψ_g.commutes Polynomial.X
    rw [IsScalarTower.algebraMap_apply R[X] A (Localization.Away g)] at h1
    simpa [ψ_P, RingHom.algebraMap_toAlgebra] using h1
  have hψ_const : ∀ a : A, PowerSeries.constantCoeff (ψ_P a) = P_lift a := fun a ↦ by
    have h1 := AlgHom.congr_fun hψ_g (algebraMap A (Localization.Away g) a)
    have h2 := congrArg (powerSeriesQuotSpanXEquiv (R := R) (W := W)) h1
    simpa [ψ_P, q_poly, q_base, Plift_g] using h2
  have hψ_unit : IsUnit (ψ_P g) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hψ_const g]
    exact hg_unit
  exact ⟨ψ_P, hψ_unit, hψ_x, hψ_const⟩

/-- **Smooth-Curve Hensel Formal Neighborhood Chart**: given an `R`-algebra `A`, a local étale
coordinate `x ∈ A` on `D(g)` (`[Algebra.FormallyEtale R[X] (Localization.Away g)]`), an
`I`-adically complete `R`-algebra `W`, and a `W ⧸ I`-point `P : A →ₐ[R] W ⧸ I` with
`IsUnit (P g)`, there exist a Hensel lift `P_lift : A →ₐ[R] W` and a formal chart
`ψ_P : A →ₐ[R] W⟦X⟧` sending `x ↦ C (P_lift x) + X` with `constantCoeff ∘ ψ_P = P_lift`. -/
theorem exists_hensel_formal_chart_of_smooth {R A W : Type*} [CommRing R] [CommRing A]
    [CommRing W] [Algebra R A] [Algebra R W] (I : Ideal W) [IsAdicComplete I W]
    (x g : A) (P : A →ₐ[R] W ⧸ I) (hgP : IsUnit (P g))
    (het : let _ : Algebra R[X] A := (Polynomial.aeval x).toRingHom.toAlgebra
      have : IsScalarTower R R[X] A :=
        IsScalarTower.of_algebraMap_eq (R := R) (S := R[X]) (A := A) fun r ↦ by
          simp [RingHom.algebraMap_toAlgebra]
      Algebra.FormallyEtale R[X] (Localization.Away g)) :
    ∃ (P_lift : A →ₐ[R] W) (ψ_P : A →ₐ[R] W⟦X⟧),
      (Ideal.Quotient.mkₐ R I).comp P_lift = P ∧
      IsUnit (P_lift g) ∧
      IsUnit (ψ_P g) ∧
      ψ_P x = PowerSeries.C (P_lift x) + PowerSeries.X ∧
      ∀ a : A, PowerSeries.constantCoeff (ψ_P a) = P_lift a := by
  let _ : Algebra R[X] A := (Polynomial.aeval x).toRingHom.toAlgebra
  have : IsScalarTower R R[X] A := isScalarTower_aeval x
  have : Algebra.FormallyEtale R[X] (Localization.Away g) := het
  have : Algebra.FormallySmooth R (Localization.Away g) :=
    Algebra.FormallySmooth.comp R R[X] (Localization.Away g)
  let Pg : Localization.Away g →ₐ[R] W ⧸ I := awayLiftAlgHom g P hgP
  obtain ⟨Plift_g, hPlift_g⟩ :=
    Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (I := I) Pg
  let P_lift : A →ₐ[R] W := Plift_g.comp (IsScalarTower.toAlgHom R A (Localization.Away g))
  have hP_lift_red : (Ideal.Quotient.mkₐ R I).comp P_lift = P := by
    ext a
    have h1 := AlgHom.congr_fun hPlift_g (algebraMap A (Localization.Away g) a)
    simpa [P_lift, Pg] using h1
  have hP_lift_unit : IsUnit (P_lift g) := by
    have hg_u : IsUnit (algebraMap A (Localization.Away g) g) :=
      IsLocalization.Away.algebraMap_isUnit g
    simpa [P_lift] using hg_u.map Plift_g
  obtain ⟨ψ_P, hψ_unit, hψ_x, hψ_const⟩ :=
    exists_formal_chart_of_lift x g P_lift hP_lift_unit het
  exact ⟨P_lift, ψ_P, hP_lift_red, hP_lift_unit, hψ_unit, hψ_x, hψ_const⟩

/-- **Unique Residue-Disc Substitution Factorization**: under the hypotheses of
`exists_hensel_formal_chart_of_smooth`, for any `W⟦X⟧`-point `φ_Q : A →ₐ[R] W⟦X⟧` reducing to
`P_lift` modulo `(I, X)` and satisfying `φ_Q x = C (P_lift x) + Δ` with `HasSubst Δ` and
`constantCoeff Δ ∈ I` (for instance `Δ = (ℓ : W) • V_Q` with `constantCoeff V_Q = 0`), formal
unramifiedness forces `φ_Q = (PowerSeries.substAlgHom hΔ).comp ψ_P`. -/
theorem exists_residue_disc_subst_of_smooth {R A W : Type*} [CommRing R] [CommRing A]
    [CommRing W] [Algebra R A] [Algebra R W] (I : Ideal W) [IsAdicComplete I W]
    (x g : A) (P_lift : A →ₐ[R] W) (hg_unit : IsUnit (P_lift g))
    (ψ_P : A →ₐ[R] W⟦X⟧) (hψ_x : ψ_P x = PowerSeries.C (P_lift x) + PowerSeries.X)
    (hψ_const : ∀ a : A, PowerSeries.constantCoeff (ψ_P a) = P_lift a)
    (het : let _ : Algebra R[X] A := (Polynomial.aeval x).toRingHom.toAlgebra
      have : IsScalarTower R R[X] A :=
        IsScalarTower.of_algebraMap_eq (R := R) (S := R[X]) (A := A) fun r ↦ by
          simp [RingHom.algebraMap_toAlgebra]
      Algebra.FormallyUnramified R[X] (Localization.Away g))
    (φ_Q : A →ₐ[R] W⟦X⟧)
    (hred_Q : ∀ a : A,
      Ideal.Quotient.mk I (PowerSeries.constantCoeff (φ_Q a)) = Ideal.Quotient.mk I (P_lift a))
    {Δ : W⟦X⟧} (hΔ : PowerSeries.HasSubst Δ) (hΔ_const : PowerSeries.constantCoeff Δ ∈ I)
    (hφ_x : φ_Q x = PowerSeries.C (P_lift x) + Δ) :
    φ_Q = ((PowerSeries.substAlgHom hΔ).restrictScalars R).comp ψ_P := by
  let _ : Algebra R[X] A := (Polynomial.aeval x).toRingHom.toAlgebra
  have : IsScalarTower R R[X] A :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := R[X]) (A := A) fun r ↦ by
      simp [RingHom.algebraMap_toAlgebra]
  have : Algebra.FormallyUnramified R[X] (Localization.Away g) := het
  -- `φ_Q g` and `ψ_P g` are units in `W⟦X⟧`.
  have hψ_unit : IsUnit (ψ_P g) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hψ_const g]; exact hg_unit
  have hφ_unit : IsUnit (φ_Q g) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    exact isUnit_of_mk_eq_of_isAdicComplete I hg_unit (hred_Q g)
  -- Lift `φ_Q` and `(substAlgHom hΔ) ∘ ψ_P` to `R[X]`-algebra homs on `Localization.Away g`.
  let _ : Algebra R[X] W⟦X⟧ :=
    (Polynomial.aeval (PowerSeries.C (P_lift x) + Δ)).toRingHom.toAlgebra
  have : IsScalarTower R R[X] W⟦X⟧ :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := R[X]) (A := W⟦X⟧) fun r ↦ by
      simp [RingHom.algebraMap_toAlgebra]
  let φ_g_R : Localization.Away g →ₐ[R] W⟦X⟧ := awayLiftAlgHom g φ_Q hφ_unit
  let sub_ψ_R : A →ₐ[R] W⟦X⟧ := ((PowerSeries.substAlgHom hΔ).restrictScalars R).comp ψ_P
  have hsub_ψ_unit : IsUnit (sub_ψ_R g) := hψ_unit.map (PowerSeries.substAlgHom hΔ)
  let sub_ψ_g_R : Localization.Away g →ₐ[R] W⟦X⟧ := awayLiftAlgHom g sub_ψ_R hsub_ψ_unit
  have hsub_ψ_x : sub_ψ_R x = PowerSeries.C (P_lift x) + Δ := by
    dsimp only [sub_ψ_R]
    rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, hψ_x, PowerSeries.coe_substAlgHom hΔ,
      PowerSeries.subst_add hΔ, PowerSeries.subst_C, PowerSeries.subst_X hΔ]
    rfl
  have hmk_poly : ∀ (F : Localization.Away g →ₐ[R] W⟦X⟧),
      F (algebraMap A (Localization.Away g) x) = PowerSeries.C (P_lift x) + Δ →
      ∀ p : R[X], F (algebraMap R[X] (Localization.Away g) p) = algebraMap R[X] W⟦X⟧ p := by
    intro F hFx p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, map_pow, map_pow,
        map_pow]
      have hC : F (algebraMap R[X] (Localization.Away g) (Polynomial.C r)) =
          algebraMap R[X] W⟦X⟧ (Polynomial.C r) := by
        rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply R R[X],
          ← IsScalarTower.algebraMap_apply R R[X], F.commutes]
      have hX : F (algebraMap R[X] (Localization.Away g) Polynomial.X) =
          algebraMap R[X] W⟦X⟧ Polynomial.X := by
        rw [IsScalarTower.algebraMap_apply R[X] A (Localization.Away g)]
        simpa [RingHom.algebraMap_toAlgebra] using hFx
      rw [hC, hX]
  let g₁ : Localization.Away g →ₐ[R[X]] W⟦X⟧ :=
    { φ_g_R with
      commutes' := hmk_poly φ_g_R (by simpa [φ_g_R] using hφ_x) }
  let g₂ : Localization.Away g →ₐ[R[X]] W⟦X⟧ :=
    { sub_ψ_g_R with
      commutes' := hmk_poly sub_ψ_g_R (by simpa [sub_ψ_g_R] using hsub_ψ_x) }
  -- Compare `g₁` and `g₂` modulo `J := I.map C ⊔ Ideal.span {X}`, where `⨅ n, J ^ n = ⊥`.
  let J : Ideal W⟦X⟧ := I.map (PowerSeries.C (R := W)) ⊔ Ideal.span {PowerSeries.X}
  have hI_inf : ⨅ n : ℕ, I ^ n = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    rw [Ideal.mem_iInf] at hw
    rw [Ideal.mem_bot]
    exact IsHausdorff.haus' (I := I) w fun n ↦ by
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
      exact hw n
  have hJ_inf : ⨅ n : ℕ, J ^ n = ⊥ := iInf_pow_map_C_sup_span_X_eq_bot hI_inf
  have hmodJ_iff : ∀ f₁ f₂ : W⟦X⟧,
      Ideal.Quotient.mk I (PowerSeries.constantCoeff f₁) =
        Ideal.Quotient.mk I (PowerSeries.constantCoeff f₂) →
      Ideal.Quotient.mk J f₁ = Ideal.Quotient.mk J f₂ := fun f₁ f₂ hcc ↦ by
    rw [Ideal.Quotient.eq]
    have h1 : f₁ - f₂ = PowerSeries.C (PowerSeries.constantCoeff (f₁ - f₂)) +
        PowerSeries.X * PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (f₁ - f₂) := by
      rw [add_comm]; exact (f₁ - f₂).eq_X_mul_shift_add_const
    rw [h1]
    refine Submodule.add_mem _ ?_ ?_
    · exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (by
        rw [map_sub]; exact Ideal.Quotient.eq.mp hcc))
    · exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨_, rfl⟩)
  have hsub_const_mod : ∀ f : W⟦X⟧,
      Ideal.Quotient.mk I (PowerSeries.constantCoeff (f.subst Δ)) =
        Ideal.Quotient.mk I (PowerSeries.constantCoeff f) := fun f ↦ by
    have hf_split : f = PowerSeries.C (PowerSeries.constantCoeff f) +
        PowerSeries.X * PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) f := by
      rw [add_comm]; exact f.eq_X_mul_shift_add_const
    conv_lhs => rw [hf_split, PowerSeries.subst_add hΔ, PowerSeries.subst_C,
      PowerSeries.subst_mul hΔ, PowerSeries.subst_X hΔ]
    change Ideal.Quotient.mk I
        (PowerSeries.constantCoeff (PowerSeries.C (PowerSeries.constantCoeff f) +
          Δ * (PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) f).subst Δ)) = _
    rw [map_add, PowerSeries.constantCoeff_C, map_mul, Ideal.Quotient.eq]
    simpa only [add_sub_cancel_left] using I.mul_mem_right _ hΔ_const
  have hagree : ∀ z : Localization.Away g,
      Ideal.Quotient.mk J (g₁ z) = Ideal.Quotient.mk J (g₂ z) := by
    have hring : (Ideal.Quotient.mk J).comp g₁.toRingHom =
        (Ideal.Quotient.mk J).comp g₂.toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers g)
      ext a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, g₁, g₂, φ_g_R,
        sub_ψ_g_R, awayLiftAlgHom_algebraMap]
      apply hmodJ_iff
      dsimp only [sub_ψ_R]
      rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, PowerSeries.coe_substAlgHom hΔ,
        hsub_const_mod, hψ_const a, hred_Q a]
    exact fun z ↦ RingHom.congr_fun hring z
  have hg_eq : g₁ = g₂ := Algebra.FormallyUnramified.ext_of_iInf J hJ_inf hagree
  refine AlgHom.ext fun a ↦ ?_
  have h1 := AlgHom.congr_fun hg_eq (algebraMap A (Localization.Away g) a)
  simpa [g₁, g₂, φ_g_R, sub_ψ_g_R, sub_ψ_R] using h1

/-- **Residue-Disc Factorization Centered at the Constant Part `Q₀ = constantCoeff ∘ φ_Q`**: for any
`W⟦X⟧`-point `φ_Q : A →ₐ[R] W⟦X⟧` reducing to `P_lift` mod `(I, X)` with
`φ_Q x = C (P_lift x) + (ℓ : W) • U_Q` (no vanishing assumption on `constantCoeff U_Q`), setting
`V_Q := U_Q - C (constantCoeff U_Q)` produces a formal chart `ψ_Q` centered at `constantCoeff ∘ φ_Q`
with `PowerSeries.constantCoeff V_Q = 0` and
`φ_Q = ((PowerSeries.substAlgHom hsub).restrictScalars R).comp ψ_Q`. -/
theorem exists_residue_disc_subst_of_prime_shift {R A W : Type*} [CommRing R] [CommRing A]
    [CommRing W] [Algebra R A] [Algebra R W] (I : Ideal W) [IsAdicComplete I W] (ℓ : ℕ)
    (x g : A) (P_lift : A →ₐ[R] W) (hg_unit : IsUnit (P_lift g))
    (het : let _ : Algebra R[X] A := (Polynomial.aeval x).toRingHom.toAlgebra
      have : IsScalarTower R R[X] A :=
        IsScalarTower.of_algebraMap_eq (R := R) (S := R[X]) (A := A) fun r ↦ by
          simp [RingHom.algebraMap_toAlgebra]
      Algebra.FormallyEtale R[X] (Localization.Away g))
    (φ_Q : A →ₐ[R] W⟦X⟧)
    (hred_Q : ∀ a : A,
      Ideal.Quotient.mk I (PowerSeries.constantCoeff (φ_Q a)) = Ideal.Quotient.mk I (P_lift a))
    (U_Q : W⟦X⟧) (hφ_x : φ_Q x = PowerSeries.C (P_lift x) + (ℓ : W) • U_Q) :
    ∃ (ψ_Q : A →ₐ[R] W⟦X⟧) (V_Q : W⟦X⟧) (hV_Q : PowerSeries.constantCoeff V_Q = 0),
      have hsub : PowerSeries.HasSubst ((ℓ : W) • V_Q) :=
        PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hV_Q])
      ψ_Q x = PowerSeries.C (PowerSeries.constantCoeff (φ_Q x)) + PowerSeries.X ∧
      (∀ a : A, PowerSeries.constantCoeff (ψ_Q a) = PowerSeries.constantCoeff (φ_Q a)) ∧
      φ_Q = ((PowerSeries.substAlgHom hsub).restrictScalars R).comp ψ_Q := by
  let cAlg : W⟦X⟧ →ₐ[R] W :=
    { PowerSeries.constantCoeff with
      commutes' := fun r ↦ PowerSeries.constantCoeff_C (algebraMap R W r) }
  let Q₀ : A →ₐ[R] W := cAlg.comp φ_Q
  have hQ₀_unit : IsUnit (Q₀ g) := isUnit_of_mk_eq_of_isAdicComplete I hg_unit (hred_Q g)
  obtain ⟨ψ_Q, _, hψ_x, hψ_const⟩ := exists_formal_chart_of_lift x g Q₀ hQ₀_unit het
  let V_Q : W⟦X⟧ := U_Q - PowerSeries.C (PowerSeries.constantCoeff U_Q)
  have hV_Q : PowerSeries.constantCoeff V_Q = 0 := by simp [V_Q]
  have hsub : PowerSeries.HasSubst ((ℓ : W) • V_Q) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hV_Q])
  have hφ_x' : φ_Q x = PowerSeries.C (Q₀ x) + (ℓ : W) • V_Q := by
    have hQ₀x : Q₀ x = P_lift x + (ℓ : W) * PowerSeries.constantCoeff U_Q := by
      change PowerSeries.constantCoeff (φ_Q x) = _
      rw [hφ_x, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_smul, smul_eq_mul]
    rw [hφ_x, hQ₀x, map_add, map_mul, smul_sub]
    have hCℓ : PowerSeries.C (ℓ : W) * PowerSeries.C (PowerSeries.constantCoeff U_Q) =
        (ℓ : W) • PowerSeries.C (PowerSeries.constantCoeff U_Q) := by
      simp [Algebra.smul_def]
    rw [hCℓ]; abel
  refine ⟨ψ_Q, V_Q, hV_Q, hψ_x, hψ_const, ?_⟩
  exact exists_residue_disc_subst_of_smooth I x g Q₀ hQ₀_unit ψ_Q hψ_x hψ_const
    (let _ : Algebra R[X] A := (Polynomial.aeval x).toRingHom.toAlgebra
      have : IsScalarTower R R[X] A := isScalarTower_aeval x
      have : Algebra.FormallyEtale R[X] (Localization.Away g) := het
      inferInstance)
    φ_Q (fun _ ↦ rfl) hsub (by simp [hV_Q, I.zero_mem]) hφ_x'

/-- **Local `dx`-Coordinate on an Étale Chart `D(g)`**: when `Localization.Away g` is formally
étale over `R[X]` via `x : A`, every integral Kähler differential `ω₀ ∈ Ω[A⁄R]` admits a unique
coordinate function `f_ω ∈ Localization.Away g` such that for EVERY `R`-algebra map
`φ : A →ₐ[R] W⟦X⟧` with `IsUnit (φ g)`,
`kaehlerToPowerSeriesDerivOver φ ω₀ = (awayLiftAlgHom g φ hφ_unit) f_ω * d⁄dX (φ x)`. -/
theorem exists_etale_coord_kaehlerToPowerSeriesDerivOver {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (x g : A)
    (het : let _ : Algebra R[X] A := (Polynomial.aeval x).toRingHom.toAlgebra
      have : IsScalarTower R R[X] A :=
        IsScalarTower.of_algebraMap_eq (R := R) (S := R[X]) (A := A) fun r ↦ by
          simp [RingHom.algebraMap_toAlgebra]
      Algebra.FormallyEtale R[X] (Localization.Away g))
    (ω₀ : Ω[A⁄R]) :
    ∃ f_ω : Localization.Away g,
      ∀ {W : Type*} [CommRing W] [Algebra R W] (φ : A →ₐ[R] W⟦X⟧) (hφ_unit : IsUnit (φ g)),
        kaehlerToPowerSeriesDerivOver φ ω₀ =
          awayLiftAlgHom g φ hφ_unit f_ω * d⁄dX (φ x) := by
  let _ : Algebra R[X] A := (Polynomial.aeval x).toRingHom.toAlgebra
  have : IsScalarTower R R[X] A := isScalarTower_aeval x
  have : Algebra.FormallyEtale R[X] (Localization.Away g) := het
  let Ag := Localization.Away g
  let e1 : Ag ⊗[R[X]] Ω[R[X]⁄R] ≃ₗ[R[X]] Ω[Ag⁄R] :=
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R R[X] Ag).restrictScalars R[X]
  let e2 : Ag ⊗[R[X]] Ω[R[X]⁄R] ≃ₗ[R[X]] Ag ⊗[R[X]] R[X] :=
    LinearEquiv.lTensor Ag (KaehlerDifferential.polynomialEquiv R)
  let e3 : Ag ⊗[R[X]] R[X] ≃ₗ[R[X]] Ag := TensorProduct.rid R[X] Ag
  let eCoord : Ω[Ag⁄R] ≃ₗ[R[X]] Ag := e1.symm.trans (e2.trans e3)
  let mapAg : Ω[A⁄R] →ₗ[A] Ω[Ag⁄R] := KaehlerDifferential.map R R A Ag
  let f_ω : Ag := eCoord (mapAg ω₀)
  have hω_eq : mapAg ω₀ = f_ω • KaehlerDifferential.D R Ag (algebraMap A Ag x) := by
    have hsymm : ∀ z : Ag, eCoord.symm z = z • KaehlerDifferential.D R Ag (algebraMap A Ag x) := by
      intro z
      dsimp only [eCoord, e1, e2, e3, LinearEquiv.trans_symm, LinearEquiv.trans_apply]
      change KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R R[X] Ag
        (z ⊗ₜ[R[X]] ((KaehlerDifferential.polynomialEquiv R).symm 1)) = _
      rw [KaehlerDifferential.polynomialEquiv_symm, one_smul,
        KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D,
        IsScalarTower.algebraMap_apply R[X] A Ag]
      simp [RingHom.algebraMap_toAlgebra]
    have h := (eCoord.symm_apply_apply (mapAg ω₀)).symm
    simpa [f_ω, hsymm] using h
  refine ⟨f_ω, fun {W} _ _ φ hφ_unit ↦ ?_⟩
  let φ_g : Ag →ₐ[R] W⟦X⟧ := awayLiftAlgHom g φ hφ_unit
  have hφ_g_alg : ∀ a : A, φ_g (algebraMap A Ag a) = φ a := fun a ↦
    awayLiftAlgHom_algebraMap g φ hφ_unit a
  have hcomp_eq : kaehlerToPowerSeriesDerivOver φ ω₀ =
      kaehlerToPowerSeriesDerivOver φ_g (mapAg ω₀) := by
    have hmem : ω₀ ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨a, rfl⟩
      rw [kaehlerToPowerSeriesDerivOver_D, KaehlerDifferential.map_D,
        kaehlerToPowerSeriesDerivOver_D, hφ_g_alg]
    · simp
    · intro u v _ _ hu hv; rw [map_add, map_add, map_add, hu, hv]
    · intro a u _ hu
      rw [kaehlerToPowerSeriesDerivOver_smul, map_smul,
        ← IsScalarTower.algebraMap_smul Ag a (mapAg u), kaehlerToPowerSeriesDerivOver_smul,
        hu, hφ_g_alg]
  rw [hcomp_eq, hω_eq, kaehlerToPowerSeriesDerivOver_smul, kaehlerToPowerSeriesDerivOver_D,
    hφ_g_alg]

/-- **Exact Kähler Pullback Formula on a Smooth Residue Disc**: combines
`exists_residue_disc_subst_of_prime_shift`, `exists_etale_coord_kaehlerToPowerSeriesDerivOver`, and
`formalLaurentCharZeroDeriv_powerSeries` to prove that for any point `φ_Q : A →ₐ[R] W⟦X⟧` in the
`ℓ`-adic residue disc of `P_lift` (`φ_Q x = C (P_lift x) + ℓ • U_Q`), the product
`(f_ω evaluated at Q) · derK (x evaluated at Q)` equals the Kähler pullback of `ω_alg` along the
residue-disc substitution `(substAlgHom (ℓ • V_Q)) ∘ ψ_Q`! -/
theorem kaehler_tube_pullback_of_residue_disc_point {R K_f A W : Type*} {L : Type u}
    [CommRing R] [Field K_f] [CommRing A] [CommRing W] [Field L] [CharZero L]
    [Algebra R A] [Algebra R K_f] [Algebra R W] [Algebra K_f L] [Algebra R L]
    [IsScalarTower R K_f L]
    (φ_W : W →+* L) (hφ_R : ∀ r : R, φ_W (algebraMap R W r) = algebraMap R L r)
    (I : Ideal W) [IsAdicComplete I W] {ℓ : ℕ} (hℓ0 : ℓ ≠ 0)
    (x g : A) (P_lift : A →ₐ[R] W) (hg_unit : IsUnit (P_lift g))
    (het : let _ : Algebra R[X] A := (Polynomial.aeval x).toRingHom.toAlgebra
      have : IsScalarTower R R[X] A :=
        IsScalarTower.of_algebraMap_eq (R := R) (S := R[X]) (A := A) fun r ↦ by
          simp [RingHom.algebraMap_toAlgebra]
      Algebra.FormallyEtale R[X] (Localization.Away g))
    {ω_alg : K_f ⊗[R] Ω[A⁄R]} {B₀ : ℕ} {ω₀ : Ω[A⁄R]}
    (hω₀ : (ℓ : K_f) ^ B₀ • ω_alg = 1 ⊗ₜ[R] ω₀)
    (φ_Q : A →ₐ[R] W⟦X⟧)
    (hred_Q : ∀ a : A,
      Ideal.Quotient.mk I (PowerSeries.constantCoeff (φ_Q a)) = Ideal.Quotient.mk I (P_lift a))
    (U_Q : W⟦X⟧) (hφ_x : φ_Q x = PowerSeries.C (P_lift x) + (ℓ : W) • U_Q) :
    ∃ (f_ω : Localization.Away g) (hφ_unit : IsUnit (φ_Q g))
      (ψ_Q : A →ₐ[R] W⟦X⟧) (V_Q : W⟦X⟧) (hV_Q : PowerSeries.constantCoeff V_Q = 0),
      have hsub : PowerSeries.HasSubst ((ℓ : W) • V_Q) :=
        PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hV_Q])
      ((ℓ : FormalLaurentCharZero L) ^ B₀)⁻¹ *
          powerSeriesToFormalLaurentCharZero L
            (PowerSeries.map φ_W (awayLiftAlgHom g φ_Q hφ_unit f_ω)) *
        formalLaurentCharZeroDeriv L
          (powerSeriesToFormalLaurentCharZero L (PowerSeries.map φ_W (φ_Q x))) =
      powerSeriesToFormalLaurentCharZero L
        (kaehlerBaseChangeToPowerSeriesDerivOver φ_W hφ_R
          (((PowerSeries.substAlgHom hsub).restrictScalars R).comp ψ_Q) ω_alg) := by
  obtain ⟨ψ_Q, V_Q, hV_Q, _, _, hfac⟩ :=
    exists_residue_disc_subst_of_prime_shift I ℓ x g P_lift hg_unit het φ_Q hred_Q U_Q hφ_x
  obtain ⟨f_ω, hf_ω⟩ := exists_etale_coord_kaehlerToPowerSeriesDerivOver x g het ω₀
  have hφ_unit : IsUnit (φ_Q g) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    exact isUnit_of_mk_eq_of_isAdicComplete I hg_unit (hred_Q g)
  have hsub : PowerSeries.HasSubst ((ℓ : W) • V_Q) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hV_Q])
  refine ⟨f_ω, hφ_unit, ψ_Q, V_Q, hV_Q, ?_⟩
  have hpow_ne : (ℓ : FormalLaurentCharZero L) ^ B₀ ≠ 0 :=
    pow_ne_zero B₀ (Nat.cast_ne_zero.mpr hℓ0)
  apply mul_left_cancel₀ hpow_ne
  have hLHS : (ℓ : FormalLaurentCharZero L) ^ B₀ *
      (((ℓ : FormalLaurentCharZero L) ^ B₀)⁻¹ *
        powerSeriesToFormalLaurentCharZero L
          (PowerSeries.map φ_W (awayLiftAlgHom g φ_Q hφ_unit f_ω)) *
        formalLaurentCharZeroDeriv L
          (powerSeriesToFormalLaurentCharZero L (PowerSeries.map φ_W (φ_Q x)))) =
      powerSeriesToFormalLaurentCharZero L
        (PowerSeries.map φ_W (kaehlerToPowerSeriesDerivOver φ_Q ω₀)) := by
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hpow_ne, one_mul,
      formalLaurentCharZeroDeriv_powerSeries, ← map_mul, ← powerSeries_map_derivative, ← map_mul,
      ← hf_ω φ_Q hφ_unit]
  have hRHS : (ℓ : FormalLaurentCharZero L) ^ B₀ *
      powerSeriesToFormalLaurentCharZero L
        (kaehlerBaseChangeToPowerSeriesDerivOver φ_W hφ_R
          (((PowerSeries.substAlgHom hsub).restrictScalars R).comp ψ_Q) ω_alg) =
      powerSeriesToFormalLaurentCharZero L
        (PowerSeries.map φ_W (kaehlerToPowerSeriesDerivOver φ_Q ω₀)) := by
    have hscale : ∀ P : L⟦X⟧,
        (ℓ : FormalLaurentCharZero L) ^ B₀ * powerSeriesToFormalLaurentCharZero L P =
          powerSeriesToFormalLaurentCharZero L ((ℓ : L) ^ B₀ • P) := fun P ↦ by
      have hsmul : (ℓ : L) ^ B₀ • P = (ℓ ^ B₀ : ℕ) • P := by
        rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
      rw [hsmul, map_nsmul, nsmul_eq_mul, Nat.cast_pow]
    rw [hscale, ← hfac]
    congr 1
    have hsmul_eq : (ℓ : L) ^ B₀ • kaehlerBaseChangeToPowerSeriesDerivOver φ_W hφ_R φ_Q ω_alg =
        kaehlerBaseChangeToPowerSeriesDerivOver φ_W hφ_R φ_Q ((ℓ : K_f) ^ B₀ • ω_alg) := by
      rw [LinearMap.map_smul, show ((ℓ : K_f) ^ B₀ : K_f) = ((ℓ ^ B₀ : ℕ) : K_f) by simp,
        show ((ℓ : L) ^ B₀ : L) = ((ℓ ^ B₀ : ℕ) : L) by simp, Nat.cast_smul_eq_nsmul,
        Nat.cast_smul_eq_nsmul]
    rw [hsmul_eq, hω₀, kaehlerBaseChangeToPowerSeriesDerivOver_tmul, one_smul]
  exact hLHS.trans hRHS.symm

end HenselFormalChartsAndTubeLifting

end PaperLib.GaloisRepresentation.ModularNewform.FormalTubeLifting
