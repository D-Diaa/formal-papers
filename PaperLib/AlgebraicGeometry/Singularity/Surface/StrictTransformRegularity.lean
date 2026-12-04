module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NormalCrossing
public import PaperLib.AlgebraicGeometry.Singularity.Surface.StrictTransformSubscheme

import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.Scheme.StalkSpecializes
import TauCeti.RingTheory.DiscreteValuationRing.Length
import TauCeti.RingTheory.RegularLocalRing.Flat
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.RingTheory.Smooth.Regular

/-!
# Stalk Regularity and Dimension One for the Strict Transform

Given a good resolution `R : GoodSurfaceResolution ι` of a normal complex surface singularity
`(X, o)` and a nonzero regular function `f ∈ Γ(X, ⊤)` vanishing at `o` such that the local
curve ring `C_o = O_{X, o} / (f)` is reduced and `R` is an embedded good resolution of `{f = 0}`,
this module proves that every stalk of the strict transform subscheme `\widetilde{C}` lying over
`Spec O_{X, o}` is a regular local ring, and has Krull dimension `1` at points over `R.singularity`.

## Main declarations

* `PaperLib.AlgebraicGeometry.coheight_singularity_eq_two`: `Order.coheight R.singularity = 2`.
* `PaperLib.AlgebraicGeometry.isRegularLocalRing_stalk_strictTransformSubscheme_of_ne`: every stalk
  of `\widetilde{C}` over `Spec O_{X, o} \setminus \{o\}` is a regular local ring (of dimension
  `0`).
* `PaperLib.AlgebraicGeometry.isRegularLocalRing_and_dim_one_stalk_strictTransformSubscheme_of_eq`:
  every stalk of `\widetilde{C}` lying over `R.singularity` is a regular local ring of Krull
  dimension `1`.

## References

* H. Hironaka, *On the arithmetic genera and the effective genera of algebraic curves*, Mem. Coll.
  Sci. Univ. Kyoto Ser. A Math. 30 (1957), 177–195, doi:10.1215/kjm/1250777055.
* H. Matsumura, *Commutative Ring Theory*, Cambridge Univ. Press, 1986, Theorem 23.7.
* A. Némethi, *Normal Surface Singularities*, Springer, Cham, 2022, Example 6.3.8,
  doi:10.1007/978-3-031-06753-2.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite Order TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.SmoothPair
open TauCeti.AlgebraicGeometry.Scheme
  (exists_comap_stalkSpecializes_maximalIdeal_eq_span_singleton
   ord_algebraMap_stalk_nonneg ord_algebraMap_stalk_eq_one
   ord_algebraMap_stalk_eq_zero_iff ord_algebraMap_stalk)
open scoped TensorProduct

namespace PaperLib.AlgebraicGeometry

noncomputable section

section ChartRegularity

/-- Killing one coordinate of `ℂ[X_0, ..., X_{n-1}]` leaves a regular ring. -/
private lemma isRegularRing_mvPolynomial_quotient_span_X {n : ℕ} (k : Fin n) :
    IsRegularRing (MvPolynomial (Fin n) ℂ ⧸ Ideal.span {MvPolynomial.X (R := ℂ) k}) := by
  let S := MvPolynomial {j : Fin n // j ≠ k} ℂ
  let φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] S :=
    MvPolynomial.aeval fun j ↦ if h : j = k then 0 else MvPolynomial.X ⟨j, h⟩
  have hsurj : Function.Surjective φ := by
    intro p
    refine ⟨MvPolynomial.rename Subtype.val p, ?_⟩
    have hcomp : φ.comp (MvPolynomial.rename (R := ℂ) Subtype.val) = AlgHom.id ℂ S := by
      apply MvPolynomial.algHom_ext
      rintro ⟨j, hj⟩
      simp [φ, hj]; rfl
    exact AlgHom.congr_fun hcomp p
  have hker : RingHom.ker φ.toRingHom = Ideal.span {MvPolynomial.X (R := ℂ) k} := by
    let ψ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
      MvPolynomial.aeval fun j ↦ if j ∈ ({k} : Set (Fin n))ᶜ then MvPolynomial.X j else 0
    have hcomp :
        (MvPolynomial.rename (R := ℂ) (Subtype.val : {j : Fin n // j ≠ k} → Fin n)).comp φ =
          ψ := by
      apply MvPolynomial.algHom_ext
      intro j
      by_cases hj : j = k
      · subst hj; simp [φ, ψ]
      · simp [φ, ψ, hj]
    have hinj : Function.Injective
        (MvPolynomial.rename (R := ℂ) (Subtype.val : {j : Fin n // j ≠ k} → Fin n)) :=
      MvPolynomial.rename_injective Subtype.val Subtype.val_injective
    have hker_eq : RingHom.ker φ.toRingHom = RingHom.ker ψ.toRingHom := by
      ext p
      simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      rw [← AlgHom.congr_fun hcomp p, AlgHom.comp_apply, map_eq_zero_iff _ hinj]
    rw [hker_eq]
    have hs := MvPolynomial.span_X_image_eq_ker_aeval_ite_mem (R := ℂ) ({k} : Set (Fin n))
    rw [Set.image_singleton] at hs
    exact hs.symm
  let e : (MvPolynomial (Fin n) ℂ ⧸ Ideal.span {MvPolynomial.X (R := ℂ) k}) ≃+* S :=
    (Ideal.quotEquivOfEq hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hsurj).toRingEquiv
  have : IsRegularRing S := MvPolynomial.isRegularRing_of_isRegularRing ℂ
  exact IsRegularRing.of_ringEquiv e.symm

/-- Along an algebraic normal crossings chart over `ℂ`, quotienting by the image of a single
boundary coordinate yields a regular ring. -/
private lemma isRegularRing_quotient_coord_X_of_algebraicChart {A : Type*} [CommRing A]
    {σ : ℂ →+* A} {I : Ideal A} (c : AlgebraicChart ℂ σ I) (i : Fin c.r) :
    IsRegularRing (A ⧸ Ideal.span {c.coord (MvPolynomial.X (Fin.castLE c.le i))}) := by
  let P := MvPolynomial (Fin c.n) ℂ
  let J : Ideal P := Ideal.span {MvPolynomial.X (R := ℂ) (Fin.castLE c.le i)}
  let _ : Algebra P A := c.coord.toAlgebra
  have het : Algebra.Etale P A := c.etale
  have hmap : J.map (algebraMap P A) =
      Ideal.span {c.coord (MvPolynomial.X (Fin.castLE c.le i))} := by
    simp only [J, Ideal.map_span, Set.image_singleton, RingHom.algebraMap_toAlgebra]
  let e1 : (A ⧸ J.map (algebraMap P A)) ≃ₐ[P ⧸ J] ((P ⧸ J) ⊗[P] A) :=
    Algebra.TensorProduct.quotIdealMapEquivQuotTensor A J
  have : Algebra.Etale (P ⧸ J) ((P ⧸ J) ⊗[P] A) := inferInstance
  have : Algebra.Etale (P ⧸ J) (A ⧸ J.map (algebraMap P A)) :=
    Algebra.Etale.of_equiv e1.symm
  have : Algebra.Smooth (P ⧸ J) (A ⧸ J.map (algebraMap P A)) := inferInstance
  have : IsRegularRing (P ⧸ J) := isRegularRing_mvPolynomial_quotient_span_X (Fin.castLE c.le i)
  have hreg : IsRegularRing (A ⧸ J.map (algebraMap P A)) :=
    TauCeti.IsRegularRing.of_smooth (R := P ⧸ J)
  exact IsRegularRing.of_ringEquiv (Ideal.quotEquivOfEq hmap)

/-- At a prime `𝔭` of height `2` in the target of an algebraic chart over `ℂ`, at most two
boundary coordinates lie in `𝔭`. -/
private lemma card_filter_coord_X_mem_le_two {A : Type*} [CommRing A] {σ : ℂ →+* A}
    {I : Ideal A} (c : AlgebraicChart ℂ σ I) (𝔭 : Ideal A) [𝔭.IsPrime]
    (hdim : ringKrullDim (Localization.AtPrime 𝔭) = 2)
    [DecidablePred fun i : Fin c.r ↦ c.coord (MvPolynomial.X (Fin.castLE c.le i)) ∈ 𝔭] :
    (Finset.univ.filter fun i : Fin c.r ↦
      c.coord (MvPolynomial.X (Fin.castLE c.le i)) ∈ 𝔭).card ≤ 2 := by
  let P := MvPolynomial (Fin c.n) ℂ
  let _ : Algebra P A := c.coord.toAlgebra
  have het : Algebra.Etale P A := c.etale
  have : IsNoetherianRing P := inferInstance
  have : Algebra.FiniteType P A := inferInstance
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing P A
  have : IsNoetherianRing (Localization.AtPrime 𝔭) :=
    IsLocalization.isNoetherianRing 𝔭.primeCompl _ inferInstance
  let 𝔮 : Ideal P := 𝔭.under P
  have : 𝔮.IsPrime := Ideal.IsPrime.under P 𝔭
  let _ : Algebra (Localization.AtPrime 𝔮) (Localization.AtPrime 𝔭) :=
    Localization.AtPrime.algebraOfLiesOver 𝔮 𝔭
  have hloc : IsLocalHom (algebraMap (Localization.AtPrime 𝔮) (Localization.AtPrime 𝔭)) :=
    Localization.isLocalHom_localRingHom 𝔮 𝔭 (algebraMap P A) rfl
  have hflat : Module.Flat (Localization.AtPrime 𝔮) (Localization.AtPrime 𝔭) :=
    RingHom.Flat.localRingHom (RingHom.flat_algebraMap_iff.mpr inferInstance) 𝔭 𝔮 rfl
  have hess : Algebra.EssFiniteType (Localization.AtPrime 𝔮) (Localization.AtPrime 𝔭) :=
    .of_comp P _ _
  have hunram :
      Algebra.FormallyUnramified (Localization.AtPrime 𝔮) (Localization.AtPrime 𝔭) :=
    .of_restrictScalars P _ _
  have hmax_eq : (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔮)).map
      (algebraMap (Localization.AtPrime 𝔮) (Localization.AtPrime 𝔭)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) :=
    Algebra.FormallyUnramified.map_maximalIdeal (R := Localization.AtPrime 𝔮)
  have hdim_q : ringKrullDim (Localization.AtPrime 𝔮) = 2 := by
    have h := TauCeti.ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq hmax_eq
    exact h.symm.trans hdim
  have hht_q : 𝔮.height = 2 := by
    have h1 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := Localization.AtPrime 𝔮)
    rw [hdim_q] at h1
    have h2 : (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔮)).height = 𝔮.height := by
      have hunder := IsLocalization.height_under 𝔮.primeCompl
        (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔮))
      rw [IsLocalization.AtPrime.under_maximalIdeal (S := Localization.AtPrime 𝔮) 𝔮] at hunder
      exact hunder.symm
    rw [h2] at h1
    exact WithBot.coe_inj.mp h1
  by_contra hgt
  push Not at hgt
  obtain ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
  rw [Finset.mem_filter] at hi₁ hi₂ hi₃
  let j₁ : Fin c.n := Fin.castLE c.le i₁
  let j₂ : Fin c.n := Fin.castLE c.le i₂
  let j₃ : Fin c.n := Fin.castLE c.le i₃
  have hj12 : j₁ ≠ j₂ := fun h ↦ h12 (Fin.castLE_injective c.le h)
  have hj13 : j₁ ≠ j₃ := fun h ↦ h13 (Fin.castLE_injective c.le h)
  have hj23 : j₂ ≠ j₃ := fun h ↦ h23 (Fin.castLE_injective c.le h)
  let P₀ : PrimeSpectrum P := ⟨⊥, inferInstance⟩
  let P₁ : PrimeSpectrum P := ⟨Ideal.span (MvPolynomial.X '' ({j₁} : Set (Fin c.n))),
    MvPolynomial.span_X_image_isPrime _⟩
  let P₂ : PrimeSpectrum P := ⟨Ideal.span (MvPolynomial.X '' ({j₁, j₂} : Set (Fin c.n))),
    MvPolynomial.span_X_image_isPrime _⟩
  let P₃ : PrimeSpectrum P :=
    ⟨Ideal.span (MvPolynomial.X '' ({j₁, j₂, j₃} : Set (Fin c.n))),
      MvPolynomial.span_X_image_isPrime _⟩
  have hlt01 : P₀ < P₁ := by
    refine lt_of_le_of_ne bot_le fun heq ↦ ?_
    have hmem : MvPolynomial.X (R := ℂ) j₁ ∈ P₁.asIdeal :=
      Ideal.subset_span ⟨j₁, Set.mem_singleton j₁, rfl⟩
    rw [← heq] at hmem
    exact MvPolynomial.X_ne_zero j₁ (Ideal.mem_bot.mp hmem)
  have hlt12 : P₁ < P₂ := by
    refine lt_of_le_of_ne (Ideal.span_mono (Set.image_mono (by simp))) fun heq ↦ ?_
    have hmem : MvPolynomial.X (R := ℂ) j₂ ∈ P₂.asIdeal :=
      Ideal.subset_span ⟨j₂, by simp, rfl⟩
    rw [← heq] at hmem
    obtain ⟨m, hm, hm0⟩ := MvPolynomial.mem_ideal_span_X_image.mp hmem (Finsupp.single j₂ 1)
      (by simp [MvPolynomial.X, MvPolynomial.support_monomial])
    simp only [Set.mem_singleton_iff] at hm
    subst hm
    exact hm0 (by simp [Finsupp.single_eq_of_ne hj12])
  have hlt23 : P₂ < P₃ := by
    refine lt_of_le_of_ne
      (Ideal.span_mono (Set.image_mono (by rintro x (rfl | rfl) <;> simp))) fun heq ↦ ?_
    have hmem : MvPolynomial.X (R := ℂ) j₃ ∈ P₃.asIdeal :=
      Ideal.subset_span ⟨j₃, by simp, rfl⟩
    rw [← heq] at hmem
    obtain ⟨m, hm, hm0⟩ := MvPolynomial.mem_ideal_span_X_image.mp hmem (Finsupp.single j₃ 1)
      (by simp [MvPolynomial.X, MvPolynomial.support_monomial])
    rcases hm with rfl | rfl
    · exact hm0 (by simp [Finsupp.single_eq_of_ne hj13])
    · exact hm0 (by simp [Finsupp.single_eq_of_ne hj23])
  have hle3 : P₃.asIdeal ≤ 𝔮 := by
    rw [Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    rcases hj with rfl | rfl | rfl
    · exact hi₁.2
    · exact hi₂.2
    · exact hi₃.2
  have hlt_le : P₃ ≤ (⟨𝔮, inferInstance⟩ : PrimeSpectrum P) := hle3
  let ch : LTSeries (PrimeSpectrum P) :=
    { length := 3
      toFun := ![P₀, P₁, P₂, P₃]
      step := fun k ↦ by fin_cases k <;> assumption }
  have h3_le : (3 : ℕ∞) ≤ 𝔮.height := by
    have hq_ord : 𝔮.height = Order.height (⟨𝔮, inferInstance⟩ : PrimeSpectrum P) :=
      PrimeSpectrum.height_eq_orderHeight ⟨𝔮, inferInstance⟩
    rw [hq_ord, Order.height]
    exact le_iSup₂_of_le ch hlt_le le_rfl
  rw [hht_q] at h3_le
  exact absurd h3_le (by decide)

end ChartRegularity

section BaseAndCurveDimensions

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : GoodSurfaceResolution ι)

/-- The singular point `R.singularity` has coheight `2` on `R.base`. -/
theorem coheight_singularity_eq_two : Order.coheight R.singularity = 2 := by
  refine le_antisymm ?_ R.two_le_coheight_singularity
  have hle : (Order.coheight R.singularity : WithBot ℕ∞) ≤ topologicalKrullDim R.base :=
    TauCeti.coheight_le_topologicalKrullDim R.singularity
  rw [topologicalKrullDim_base_eq_two R] at hle
  exact WithBot.coe_le_coe.mp hle

/-- On an affine scheme, `primeIdealOf` for the top affine open agrees with `isoSpec`. -/
private lemma primeIdealOf_top_eq_isoSpec (X : Scheme) [IsAffine X] (z : X) :
    ((isAffineOpen_top X).primeIdealOf ⟨z, trivial⟩).asIdeal = (X.isoSpec.hom z).asIdeal := by
  rw [(isAffineOpen_top X).primeIdealOf_eq_map_closedPoint, Scheme.isoSpec_hom,
    Scheme.toSpecΓ_apply]
  rfl

/-- Transport `Localization.AtPrime` along an equality of prime ideals. -/
private noncomputable def localizationAtPrimeEquivOfEq {R : Type*} [CommRing R]
    {P Q : Ideal R} [P.IsPrime] [Q.IsPrime] (h : P = Q) :
    Localization.AtPrime P ≃+* Localization.AtPrime Q := by
  subst h
  exact RingEquiv.refl _

private lemma localizationAtPrimeEquivOfEq_algebraMap {R : Type*} [CommRing R]
    {P Q : Ideal R} [P.IsPrime] [Q.IsPrime] (h : P = Q) (x : R) :
    localizationAtPrimeEquivOfEq h (algebraMap R (Localization.AtPrime P) x) =
      algebraMap R (Localization.AtPrime Q) x := by
  subst h
  rfl

/-- The local ring `O_{X, o}` at the singular point has Krull dimension `2`. -/
theorem ringKrullDim_localBaseRing_eq_two :
    let m := (R.base.isoSpec.hom R.singularity).asIdeal
    have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
    ringKrullDim (Localization.AtPrime m) = 2 := by
  intro m _
  let U_top : R.base.affineOpens := ⟨⊤, isAffineOpen_top R.base⟩
  let _ := R.base.presheaf.algebra_section_stalk (⟨R.singularity, trivial⟩ : U_top.1)
  have := U_top.2.isLocalization_stalk (⟨R.singularity, trivial⟩ : U_top.1)
  have hm_eq : (U_top.2.primeIdealOf ⟨R.singularity, trivial⟩).asIdeal = m :=
    primeIdealOf_top_eq_isoSpec R.base R.singularity
  let e_loc : Localization.AtPrime m ≃+* R.base.presheaf.stalk R.singularity :=
    (localizationAtPrimeEquivOfEq hm_eq.symm).trans
      (IsLocalization.algEquiv
        (U_top.2.primeIdealOf ⟨R.singularity, trivial⟩).asIdeal.primeCompl
        (Localization.AtPrime (U_top.2.primeIdealOf ⟨R.singularity, trivial⟩).asIdeal)
        (R.base.presheaf.stalk R.singularity)).toRingEquiv
  rw [ringKrullDim_eq_of_ringEquiv e_loc, ringKrullDim_stalk_eq_coheight,
    coheight_singularity_eq_two R]
  rfl

/-- For `f ≠ 0` vanishing at `R.singularity`, the local curve ring `O_{X, o} / (f)` has
Krull dimension `1`. -/
theorem ringKrullDim_localCurveRing_eq_one {f : Γ(R.base, ⊤)} (hf : f ≠ 0)
    (hf_mem : f ∈ (R.base.isoSpec.hom R.singularity).asIdeal) :
    let m := (R.base.isoSpec.hom R.singularity).asIdeal
    have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
    ringKrullDim (Localization.AtPrime m ⧸
      Ideal.span {algebraMap Γ(R.base, ⊤) (Localization.AtPrime m) f}) = 1 := by
  intro m _
  have : IsDomain Γ(R.base, ⊤) := inferInstance
  have : IsNoetherianRing Γ(R.base, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top R.base⟩
  have : IsNoetherianRing (Localization.AtPrime m) :=
    IsLocalization.isNoetherianRing m.primeCompl _ inferInstance
  have : IsDomain (Localization.AtPrime m) :=
    IsLocalization.isDomain_localization m.primeCompl_le_nonZeroDivisors
  have hf_loc_ne : algebraMap Γ(R.base, ⊤) (Localization.AtPrime m) f ≠ 0 := by
    intro h0
    exact hf (IsLocalization.injective (Localization.AtPrime m)
      m.primeCompl_le_nonZeroDivisors (h0.trans (map_zero _).symm))
  have hf_nzd : algebraMap Γ(R.base, ⊤) (Localization.AtPrime m) f ∈
      nonZeroDivisors (Localization.AtPrime m) :=
    mem_nonZeroDivisors_of_ne_zero hf_loc_ne
  have hf_max : algebraMap Γ(R.base, ⊤) (Localization.AtPrime m) f ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime m) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m]
    exact Ideal.mem_map_of_mem _ hf_mem
  have hadd := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    hf_nzd hf_max
  rw [ringKrullDim_localBaseRing_eq_two R] at hadd
  generalize ringKrullDim (Localization.AtPrime m ⧸
    Ideal.span {algebraMap Γ(R.base, ⊤) (Localization.AtPrime m) f}) = d at hadd ⊢
  cases d with
  | bot => exact absurd hadd (by decide)
  | coe a =>
      cases a with
      | top => exact absurd hadd (by decide)
      | coe k =>
          have hk : (k : ℕ) + 1 = 2 := by
            have h' : ((k + 1 : ℕ) : WithBot ℕ∞) = ((2 : ℕ) : WithBot ℕ∞) := by
              simpa [WithBot.coe_add, Nat.cast_add] using hadd
            exact_mod_cast WithBot.coe_inj.mp h'
          have hk1 : k = 1 := by omega
          subst hk1
          rfl

end BaseAndCurveDimensions

section StalkRegularity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : GoodSurfaceResolution ι)
  {f : Γ(R.base, ⊤)} (hf : f ≠ 0)

/-- Outside the exceptional locus, `R.morphism.stalkMap` is an isomorphism. -/
private lemma isIso_stalkMap_of_ne (y : R.resolution) (hy : R.morphism y ≠ R.singularity) :
    IsIso (R.morphism.stalkMap y) := by
  have : IsIso (R.morphism ∣_ R.puncturedOpen) := R.isIso_away_from_singularity
  let y' : (R.morphism ⁻¹ᵁ R.puncturedOpen).toScheme := ⟨y, hy⟩
  have h1 : IsIso (R.puncturedOpen.ι.stalkMap ((R.morphism ∣_ R.puncturedOpen) y')) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 _
  have h2 : IsIso ((R.morphism ∣_ R.puncturedOpen).stalkMap y') :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 _
  have h3 : IsIso ((R.morphism ⁻¹ᵁ R.puncturedOpen).ι.stalkMap y') :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 _
  have hcomp1 := Scheme.Hom.stalkMap_comp (R.morphism ∣_ R.puncturedOpen) R.puncturedOpen.ι y'
  have hcomp2 := Scheme.Hom.stalkMap_comp (R.morphism ⁻¹ᵁ R.puncturedOpen).ι R.morphism y'
  have heq : (R.morphism ⁻¹ᵁ R.puncturedOpen).ι ≫ R.morphism =
      (R.morphism ∣_ R.puncturedOpen) ≫ R.puncturedOpen.ι :=
    (morphismRestrict_ι R.morphism R.puncturedOpen).symm
  have hleft : IsIso (((R.morphism ⁻¹ᵁ R.puncturedOpen).ι ≫ R.morphism).stalkMap y') := by
    rw [heq, hcomp1]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2
  rw [hcomp2] at hleft
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (R.morphism.stalkMap y)
    ((R.morphism ⁻¹ᵁ R.puncturedOpen).ι.stalkMap y') h3 hleft

/-- The stalk of `strictTransformIdealSheaf R hf` at any point `y` is generated by a single
nonzero element of `O_{X̃, y}` whose order at every codimension-one generization `η ⤳ y` equals
`(R.strictTransform f hf).coeff η`. -/
private lemma exists_stalk_generator_strictTransform (y : R.resolution) :
    ∃ h : R.resolution.presheaf.stalk y, h ≠ 0 ∧
      (strictTransformIdealSheaf R hf).stalkIdeal y = Ideal.span {h} ∧
      ∀ (η : CodimensionOnePoint R.resolution), (η : R.resolution) ⤳ y →
        R.resolution.ord
          (algebraMap (R.resolution.presheaf.stalk y) R.resolution.functionField h) η =
          (R.strictTransform f hf).coeff η := by
  have hcart : (strictTransformIdealSheaf R hf).IsEffectiveCartier :=
    strictTransformIdealSheaf_isEffectiveCartier R hf
  obtain ⟨U, hyU, a, ha_reg, hUa⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff _).mp hcart y
  let h : R.resolution.presheaf.stalk y := (R.resolution.presheaf.germ U.1 y hyU).hom a
  have h_stalk : (strictTransformIdealSheaf R hf).stalkIdeal y = Ideal.span {h} := by
    rw [(strictTransformIdealSheaf R hf).stalkIdeal_eq_map U y hyU, hUa,
      Ideal.map_span, Set.image_singleton]
  have : IsDomain (R.resolution.presheaf.stalk y) := inferInstance
  have : Nonempty U.1 := ⟨⟨y, hyU⟩⟩
  have h_ne : h ≠ 0 := by
    intro h0
    have ha0 : a = 0 := germ_injective_of_isIntegral R.resolution y hyU
      (h0.trans (map_zero _).symm)
    have h1 : (1 : Γ(R.resolution, U)) = 0 := ha_reg (by simp [ha0])
    have : IsDomain Γ(R.resolution, U.1) := inferInstance
    exact one_ne_zero h1
  refine ⟨h, h_ne, h_stalk, fun η hηy ↦ ?_⟩
  have hηU : (η : R.resolution) ∈ U.1 := hηy.mem_open U.1.isOpen hyU
  rw [R.resolution.algebraMap_germ_eq_germToFunctionField hyU a]
  have hfnz : R.resolution.germToFunctionField U.1 a ≠ 0 := by
    rw [← R.resolution.algebraMap_germ_eq_germToFunctionField hyU a]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr h_ne
  let g : R.resolution.functionFieldˣ := Units.mk0 (R.resolution.germToFunctionField U.1 a) hfnz
  rw [← toWeilDivisor_strictTransformCartierDivisor R hf,
    ← ofEffectiveCartier_strictTransformIdealSheaf R hf,
    Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ η hηU g
      (Scheme.CartierDivisor.ofEffectiveCartier_restrict _ U ha_reg hUa rfl).symm]
  rfl

/-- At any point `x` of `\widetilde{C}` mapping outside `R.singularity` (into `R.puncturedOpen`)
whose image specializes to `R.singularity`, if `O_{C, o}` is reduced then the stalk
`O_{\widetilde{C}, x}` is a field, hence a regular local ring. -/
theorem isRegularLocalRing_stalk_strictTransformSubscheme_of_ne
    (hf_mem : f ∈ (R.base.isoSpec.hom R.singularity).asIdeal)
    (hred : let m := (R.base.isoSpec.hom R.singularity).asIdeal
      have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
      _root_.IsReduced (Localization.AtPrime m ⧸
        Ideal.span {algebraMap Γ(R.base, ⊤) (Localization.AtPrime m) f}))
    (x : strictTransformSubscheme R hf)
    (hspec : strictTransformMorphism R hf x ⤳ R.singularity)
    (hne : strictTransformMorphism R hf x ≠ R.singularity) :
    IsRegularLocalRing ((strictTransformSubscheme R hf).presheaf.stalk x) := by
  let m := (R.base.isoSpec.hom R.singularity).asIdeal
  have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
  let y : R.resolution := strictTransformSubschemeι R hf x
  let z : R.base := R.morphism y
  have hz_eq : z = strictTransformMorphism R hf x := by
    rw [strictTransformMorphism_eq]; rfl
  have hz_ne : z ≠ R.singularity := hz_eq ▸ hne
  have hz_spec : z ⤳ R.singularity := hz_eq ▸ hspec
  -- On the punctured locus, `R.morphism` is an isomorphism, so `O_{X, z} ≃+* O_{X̃, y}`.
  have hiso_stalk : IsIso (R.morphism.stalkMap y) := isIso_stalkMap_of_ne R y hz_ne
  -- On `R.morphism ⁻¹ᵁ R.puncturedOpen`, `I_C̃` agrees with `(f) · O_{X̃}`, so
  -- `I_C̃.stalkIdeal y = Ideal.span {germ_y (π^* f)}`.
  have h_stalk_f : (strictTransformIdealSheaf R hf).stalkIdeal y =
      Ideal.span {R.resolution.presheaf.germ ⊤ y trivial (R.morphism.appTop f)} := by
    obtain ⟨h, hh_ne, hh_span, hh_ord⟩ := exists_stalk_generator_strictTransform R hf y
    rw [hh_span]
    have : UniqueFactorizationMonoid (R.resolution.presheaf.stalk y) :=
      uniqueFactorizationMonoid_stalk_resolution R y
    have hfy_ne : R.resolution.presheaf.germ ⊤ y trivial (R.morphism.appTop f) ≠ 0 := by
      intro h0
      have hpf_ne : R.morphism.appTop f ≠ 0 := fun h1 ↦
        R.toFuncField_ne_zero hf
          (show R.resolution.germToFunctionField ⊤ (R.morphism.appTop f) = 0 by rw [h1, map_zero])
      exact hpf_ne (germ_injective_of_isIntegral R.resolution y trivial
        (h0.trans (map_zero _).symm))
    -- Both `h` and `germ_y (π^* f)` have the same orders at every codim-1 generization `η ⤳ y`,
    -- hence generate the same principal ideal in the UFD `O_{X̃, y}`.
    suffices h_assoc : Associated h
        (R.resolution.presheaf.germ ⊤ y trivial (R.morphism.appTop f)) by
      exact Ideal.span_singleton_eq_span_singleton.mpr h_assoc
    have h_same_ord :
        ∀ (η : CodimensionOnePoint R.resolution), (η : R.resolution) ⤳ y →
        R.resolution.ord
          (algebraMap (R.resolution.presheaf.stalk y) R.resolution.functionField h) η =
        R.resolution.ord
          (algebraMap (R.resolution.presheaf.stalk y) R.resolution.functionField
            (R.resolution.presheaf.germ ⊤ y trivial (R.morphism.appTop f))) η := by
      intro η hηy
      rw [hh_ord η hηy, R.resolution.algebraMap_germ_eq_germToFunctionField trivial]
      have hη_ne_exc : ∀ i : ι, η ≠ R.exceptionalPoint i := by
        intro i heq
        subst heq
        have hspec_o : R.singularity ⤳ z := by
          have := hηy.map R.morphism.continuous
          rwa [R.exceptionalPoint_mapsTo i] at this
        exact hz_ne (hspec_o.mem_closed R.singularity_isClosed rfl)
      have hcoeff := congrArg (fun D : SchemeWeilDivisor R.resolution ↦ WeilDivisor.coeff D η)
        (R.pullbackDivisor_eq_add f hf)
      rw [WeilDivisor.coeff_add, R.coeff_exceptionalWeilDivisor_of_notMem_range _
        (by rintro ⟨i, hi⟩; exact hη_ne_exc i hi.symm), zero_add] at hcoeff
      rw [← hcoeff, R.coeff_pullbackDivisor f hf η]
      rfl
    -- In a UFD stalk, two nonzero elements with identical orders at all codim-1 generizations
    -- have the same prime factors with equal multiplicities, hence are associated.
    have hdvd_of_le : ∀ a b : R.resolution.presheaf.stalk y, a ≠ 0 → b ≠ 0 →
        (∀ (η : CodimensionOnePoint R.resolution), (η : R.resolution) ⤳ y →
          R.resolution.ord (algebraMap _ R.resolution.functionField a) η ≤
          R.resolution.ord (algebraMap _ R.resolution.functionField b) η) → a ∣ b := by
      intro a b ha hb hle
      have : IsDomain (R.resolution.presheaf.stalk y) := inferInstance
      have hinj := IsFractionRing.injective (R.resolution.presheaf.stalk y)
        R.resolution.functionField
      induction a using UniqueFactorizationMonoid.induction_on_prime generalizing b with
      | h₁ => exact absurd rfl ha
      | h₂ u hu => exact hu.dvd
      | h₃ a₀ p ha₀ hp ih =>
          obtain ⟨η, hη1, hηy, hprime⟩ :=
            exists_comap_stalkSpecializes_maximalIdeal_eq_span_singleton hp
          have hord_p : R.resolution.ord (algebraMap _ R.resolution.functionField p) η = 1 :=
            ord_algebraMap_stalk_eq_one hη1 hηy hprime
          have hord_a0 := ord_algebraMap_stalk_nonneg hη1 hηy a₀
          have hpK : algebraMap _ R.resolution.functionField p ≠ 0 :=
            (map_ne_zero_iff _ hinj).mpr hp.ne_zero
          have ha0K : algebraMap _ R.resolution.functionField a₀ ≠ 0 :=
            (map_ne_zero_iff _ hinj).mpr ha₀
          have hord_b := hle ⟨η, hη1⟩ hηy
          dsimp only at hord_b
          rw [map_mul, R.resolution.ord_mul hpK ha0K, hord_p] at hord_b
          have hb_mem : b ∈ Ideal.span {p} := by
            rw [← hprime]
            by_contra hnot
            have h0 := (ord_algebraMap_stalk_eq_zero_iff hη1 hηy hb).mpr hnot
            omega
          obtain ⟨b₀, rfl⟩ := Ideal.mem_span_singleton.mp hb_mem
          have hb0_ne : b₀ ≠ 0 := fun h0 ↦ hb (by simp [h0])
          have hb0K : algebraMap _ R.resolution.functionField b₀ ≠ 0 :=
            (map_ne_zero_iff _ hinj).mpr hb0_ne
          refine mul_dvd_mul_left p (ih b₀ ha₀ hb0_ne fun η' hη'y ↦ ?_)
          have h := hle η' hη'y
          rw [map_mul, map_mul, R.resolution.ord_mul hpK ha0K,
            R.resolution.ord_mul hpK hb0K] at h
          omega
    exact associated_of_dvd_dvd
      (hdvd_of_le h _ hh_ne hfy_ne fun η hηy ↦ (h_same_ord η hηy).le)
      (hdvd_of_le _ h hfy_ne hh_ne fun η hηy ↦ (h_same_ord η hηy).ge)
  -- Identify `O_{C̃, x}` with `O_{X, z} / (germ_z f)`.
  have hsurj_ι := (strictTransformSubschemeι R hf).stalkMap_surjective x
  have hker_ι : RingHom.ker ((strictTransformSubschemeι R hf).stalkMap x).hom =
      (strictTransformIdealSheaf R hf).stalkIdeal y :=
    ker_strictTransformSubschemeι_stalkMap R hf x
  let e_stalk :
      (R.resolution.presheaf.stalk y ⧸ (strictTransformIdealSheaf R hf).stalkIdeal y) ≃+*
      (strictTransformSubscheme R hf).presheaf.stalk x :=
    (Ideal.quotEquivOfEq hker_ι.symm).trans
      (RingHom.quotientKerEquivOfSurjective hsurj_ι)
  let e_base : R.base.presheaf.stalk z ≃+* R.resolution.presheaf.stalk y :=
    (asIso (R.morphism.stalkMap y)).commRingCatIsoToRingEquiv
  have hmap_f : (Ideal.span {R.base.presheaf.germ ⊤ z trivial f}).map e_base.toRingHom =
      (strictTransformIdealSheaf R hf).stalkIdeal y := by
    rw [Ideal.map_span, Set.image_singleton, h_stalk_f]
    congr 2
    exact ConcreteCategory.congr_hom (R.morphism.germ_stalkMap ⊤ y trivial) f
  let e_quot : (R.base.presheaf.stalk z ⧸ Ideal.span {R.base.presheaf.germ ⊤ z trivial f}) ≃+*
      (strictTransformSubscheme R hf).presheaf.stalk x :=
    (Ideal.quotientEquiv _ _ e_base hmap_f.symm).trans e_stalk
  -- Now `O_{X, z} / (f)` is the localization of `C_o` at a non-maximal prime `p`, hence a field.
  let p_base : Ideal Γ(R.base, ⊤) := (R.base.isoSpec.hom z).asIdeal
  have hp_prime : p_base.IsPrime := (R.base.isoSpec.hom z).isPrime
  have hp_le_m : p_base ≤ m :=
    (PrimeSpectrum.le_iff_specializes _ _).mpr (hz_spec.map R.base.isoSpec.hom.continuous)
  have hp_ne_m : p_base ≠ m := by
    intro heq
    apply hz_ne
    apply R.base.isoSpec.hom.homeomorph.injective
    exact PrimeSpectrum.ext heq
  let U_top : R.base.affineOpens := ⟨⊤, isAffineOpen_top R.base⟩
  let _ := R.base.presheaf.algebra_section_stalk (⟨z, trivial⟩ : U_top.1)
  have := U_top.2.isLocalization_stalk (⟨z, trivial⟩ : U_top.1)
  have hp_eq_U : (U_top.2.primeIdealOf ⟨z, trivial⟩).asIdeal = p_base :=
    primeIdealOf_top_eq_isoSpec R.base z
  let e_loc : Localization.AtPrime p_base ≃+* R.base.presheaf.stalk z :=
    (localizationAtPrimeEquivOfEq hp_eq_U.symm).trans
      (IsLocalization.algEquiv
        (U_top.2.primeIdealOf ⟨z, trivial⟩).asIdeal.primeCompl
        (Localization.AtPrime (U_top.2.primeIdealOf ⟨z, trivial⟩).asIdeal)
        (R.base.presheaf.stalk z)).toRingEquiv
  have hf_mem_p : f ∈ p_base := by
    -- Since `x : C̃`, `f` vanishes at `y`, hence at `z`.
    by_contra hnot
    have hu_z : IsUnit (R.base.presheaf.germ ⊤ z trivial f) := by
      have : IsUnit (algebraMap Γ(R.base, ⊤) (Localization.AtPrime p_base) f) :=
        IsLocalization.map_units (Localization.AtPrime p_base) (⟨f, hnot⟩ : p_base.primeCompl)
      have hcomm : e_loc (algebraMap Γ(R.base, ⊤) (Localization.AtPrime p_base) f) =
          R.base.presheaf.germ ⊤ z trivial f := by
        dsimp only [e_loc, RingEquiv.trans_apply]
        rw [localizationAtPrimeEquivOfEq_algebraMap, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes]
        exact DFunLike.congr_fun (R.base.presheaf.stalk_open_algebraMap ⟨z, trivial⟩) f
      exact hcomm ▸ this.map e_loc.toRingHom
    have htop : Ideal.span {R.base.presheaf.germ ⊤ z trivial f} = ⊤ :=
      Ideal.span_singleton_eq_top.mpr hu_z
    have hq01 : (0 : R.base.presheaf.stalk z ⧸
        Ideal.span {R.base.presheaf.germ ⊤ z trivial f}) = 1 :=
      (Ideal.Quotient.eq_zero_iff_mem.mpr (htop ▸ Submodule.mem_top)).symm
    have h01 : (0 : (strictTransformSubscheme R hf).presheaf.stalk x) = 1 := by
      simpa only [map_zero, map_one] using congrArg e_quot hq01
    exact zero_ne_one h01
  let A_o := Localization.AtPrime m
  let I_f : Ideal A_o := Ideal.span {algebraMap Γ(R.base, ⊤) A_o f}
  let C_o := A_o ⧸ I_f
  let p_loc : Ideal A_o := p_base.map (algebraMap Γ(R.base, ⊤) A_o)
  have hdisj : Disjoint (m.primeCompl : Set Γ(R.base, ⊤)) p_base :=
    Set.disjoint_left.mpr fun s hs hsp ↦ hs (hp_le_m hsp)
  have hp_loc_prime : p_loc.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl A_o p_base hp_prime hdisj
  have hf_mem_ploc : algebraMap Γ(R.base, ⊤) A_o f ∈ p_loc :=
    Ideal.mem_map_of_mem _ hf_mem_p
  let q_C : Ideal C_o := p_loc.map (Ideal.Quotient.mk I_f)
  have hker_le : I_f ≤ p_loc := (Ideal.span_singleton_le_iff_mem p_loc).mpr hf_mem_ploc
  have hIf_ne_top : I_f ≠ ⊤ := fun h ↦ hp_loc_prime.ne_top (top_le_iff.mp (h ▸ hker_le))
  have : Nontrivial C_o := Ideal.Quotient.nontrivial_iff.mpr hIf_ne_top
  have : IsLocalRing C_o :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I_f) Ideal.Quotient.mk_surjective
  have hq_prime : q_C.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rwa [Ideal.mk_ker])
  have hq_ne_max : q_C ≠ IsLocalRing.maximalIdeal C_o := by
    intro heq
    have hcomap : q_C.comap (Ideal.Quotient.mk I_f) = p_loc :=
      (Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective _).trans
        (by rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hker_le])
    have hmax_comap : (IsLocalRing.maximalIdeal C_o).comap (Ideal.Quotient.mk I_f) =
        IsLocalRing.maximalIdeal A_o :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
          (K := IsLocalRing.maximalIdeal C_o))
    have hp_eq_max : p_loc = IsLocalRing.maximalIdeal A_o := by
      rw [← hcomap, heq, hmax_comap]
    have hback : p_loc.under Γ(R.base, ⊤) = p_base :=
      IsLocalization.under_map_of_isPrime_disjoint m.primeCompl A_o hp_prime hdisj
    rw [hp_eq_max, IsLocalization.AtPrime.under_maximalIdeal (S := A_o) m] at hback
    exact hp_ne_m hback.symm
  -- Since `ringKrullDim C_o = 1` and `q_C ≠ maximalIdeal C_o`, `q_C` has height `0`.
  have hdim_C : ringKrullDim C_o = 1 := ringKrullDim_localCurveRing_eq_one R hf hf_mem
  have : FiniteRingKrullDim C_o :=
    Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
      ⟨by change ringKrullDim C_o ≠ ⊥; rw [hdim_C]; decide,
       by change ringKrullDim C_o ≠ ⊤; rw [hdim_C]; decide⟩
  have hht_q : q_C.height = 0 := by
    have hmax1 : (IsLocalRing.maximalIdeal C_o).height = 1 := by
      have h := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := C_o)
      rw [hdim_C] at h
      exact WithBot.coe_inj.mp h
    have hle1 : q_C.height ≤ 1 :=
      (Ideal.height_mono (IsLocalRing.le_maximalIdeal hq_prime.ne_top)).trans_eq hmax1
    have hne1 : q_C.height ≠ 1 := by
      intro heq1
      have hmax : q_C.IsMaximal := Ideal.isMaximal_of_height_eq_ringKrullDim
        (by rw [hdim_C, heq1]; rfl)
      exact hq_ne_max (IsLocalRing.eq_maximalIdeal hmax)
    cases hq0 : q_C.height with
    | top => simp [hq0] at hle1
    | coe k =>
        have hk : k ≤ 1 := by rw [hq0] at hle1; exact_mod_cast hle1
        have hkne : k ≠ 1 := fun h1 ↦ hne1 (by rw [hq0, h1]; rfl)
        have hk0 : k = 0 := by omega
        simp [hk0]
  have hdim_loc_q : ringKrullDim (Localization.AtPrime q_C) = 0 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q_C (Localization.AtPrime q_C), hht_q]
    rfl
  have : Ring.KrullDimLE 0 (Localization.AtPrime q_C) :=
    Ring.krullDimLE_iff.mpr (le_of_eq hdim_loc_q)
  have : _root_.IsReduced (Localization.AtPrime q_C) :=
    isReduced_localizationPreserves q_C.primeCompl _ hred
  have hfield : IsField (Localization.AtPrime q_C) :=
    Ring.KrullDimLE.isField_of_isReduced
  let _ : Field (Localization.AtPrime q_C) := hfield.toField
  have hreg_q : IsRegularLocalRing (Localization.AtPrime q_C) := inferInstance
  -- Identify `Localization.AtPrime q_C ≃+* Localization.AtPrime p_base / (f) ≃+* O_{C̃, x}`.
  have hp_comap : p_loc.comap (algebraMap Γ(R.base, ⊤) (Localization m.primeCompl)) = p_base :=
    IsLocalization.under_map_of_isPrime_disjoint m.primeCompl A_o hp_prime hdisj
  let e_loc_loc : Localization.AtPrime p_loc ≃+* Localization.AtPrime p_base :=
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization
      m.primeCompl p_loc).symm.toRingEquiv.trans
      (localizationAtPrimeEquivOfEq hp_comap)
  let e_quot_loc : Localization.AtPrime q_C ≃+*
      (Localization.AtPrime p_loc ⧸ I_f.map (algebraMap A_o (Localization.AtPrime p_loc))) := by
    have hM : Algebra.algebraMapSubmonoid C_o p_loc.primeCompl = q_C.primeCompl := by
      ext y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      simp only [Algebra.algebraMapSubmonoid, Submonoid.mem_map, Ideal.mem_primeCompl_iff]
      constructor
      · rintro ⟨b, hb, hba⟩ hmem
        have hcom : b ∈ p_loc := by
          have hbq : Ideal.Quotient.mk I_f b ∈ q_C := hba ▸ hmem
          rwa [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
            ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hker_le] at hbq
        exact hb hcom
      · intro hnot
        refine ⟨a, fun ha ↦ hnot (Ideal.mem_map_of_mem _ ha), rfl⟩
    have : IsLocalization (Algebra.algebraMapSubmonoid C_o p_loc.primeCompl)
        (Localization.AtPrime q_C) := by
      rw [hM]; infer_instance
    exact (IsLocalization.algEquiv (Algebra.algebraMapSubmonoid C_o p_loc.primeCompl)
      (Localization.AtPrime q_C)
      (Localization.AtPrime p_loc ⧸
        I_f.map (algebraMap A_o (Localization.AtPrime p_loc)))).toRingEquiv
  have hmap_I : (I_f.map (algebraMap A_o (Localization.AtPrime p_loc))).map
      (e_loc.toRingHom.comp e_loc_loc.toRingHom) =
      Ideal.span {R.base.presheaf.germ ⊤ z trivial f} := by
    rw [Ideal.map_map]
    simp only [I_f, Ideal.map_span, Set.image_singleton]
    congr 2
    have h1 : e_loc_loc (algebraMap A_o (Localization.AtPrime p_loc)
        (algebraMap Γ(R.base, ⊤) A_o f)) =
        algebraMap Γ(R.base, ⊤) (Localization.AtPrime p_base) f := by
      dsimp only [e_loc_loc, RingEquiv.trans_apply]
      rw [AlgEquiv.coe_toRingEquiv, ← IsScalarTower.algebraMap_apply Γ(R.base, ⊤) A_o,
        AlgEquiv.commutes, localizationAtPrimeEquivOfEq_algebraMap]
    change e_loc (e_loc_loc (algebraMap A_o (Localization.AtPrime p_loc)
      (algebraMap Γ(R.base, ⊤) A_o f))) = _
    rw [h1]
    dsimp only [e_loc, RingEquiv.trans_apply]
    rw [localizationAtPrimeEquivOfEq_algebraMap, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes]
    exact DFunLike.congr_fun (R.base.presheaf.stalk_open_algebraMap ⟨z, trivial⟩) f
  let e_final : Localization.AtPrime q_C ≃+* (strictTransformSubscheme R hf).presheaf.stalk x :=
    e_quot_loc.trans ((Ideal.quotientEquiv _ _ (e_loc_loc.trans e_loc) hmap_I.symm).trans e_quot)
  exact IsRegularLocalRing.of_ringEquiv e_final

/-- At any point `x` of `\widetilde{C}` mapping to `R.singularity`, if `O_{C, o}` is reduced and
`R` is an embedded good resolution of `{f = 0}`, then `O_{\widetilde{C}, x}` is a regular local
ring of Krull dimension `1`. -/
theorem isRegularLocalRing_and_dim_one_stalk_strictTransformSubscheme_of_eq
    (hred : let m := (R.base.isoSpec.hom R.singularity).asIdeal
      have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
      _root_.IsReduced (Localization.AtPrime m ⧸
        Ideal.span {algebraMap Γ(R.base, ⊤) (Localization.AtPrime m) f}))
    (hE_nc : (Scheme.IdealSheafData.vanishingIdeal
      ⟨R.morphism ⁻¹' {R.singularity},
        R.singularity_isClosed.preimage R.morphism.continuous⟩).IsNormalCrossings ℂ)
    (htot_nc : ((Scheme.IdealSheafData.vanishingIdeal
      ⟨R.morphism ⁻¹' {R.singularity},
        R.singularity_isClosed.preimage R.morphism.continuous⟩ *
      ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).comap R.morphism)).radical
      ).IsNormalCrossings ℂ)
    (x : strictTransformSubscheme R hf)
    (hx : strictTransformMorphism R hf x = R.singularity) :
    IsRegularLocalRing ((strictTransformSubscheme R hf).presheaf.stalk x) ∧
      ringKrullDim ((strictTransformSubscheme R hf).presheaf.stalk x) = 1 := by
  let y : R.resolution := strictTransformSubschemeι R hf x
  have hy_fib : R.morphism y = R.singularity := by
    rw [← hx, strictTransformMorphism_eq]; rfl
  have hy_supp : y ∈ (strictTransformIdealSheaf R hf).support :=
    strictTransformSubschemeι_mem_support R hf x
  have hcoht_y : Order.coheight y = 2 :=
    (coheight_eq_two_of_mem_strictTransform_fiber R hf hy_supp hy_fib).1
  have hdim_Ay : ringKrullDim (R.resolution.presheaf.stalk y) = 2 := by
    rw [ringKrullDim_stalk_eq_coheight, hcoht_y]; rfl
  have : UniqueFactorizationMonoid (R.resolution.presheaf.stalk y) :=
    uniqueFactorizationMonoid_stalk_resolution R y
  have : IsDomain (R.resolution.presheaf.stalk y) := inferInstance
  have : IsNoetherianRing (R.resolution.presheaf.stalk y) := inferInstance
  -- Obtain an algebraic normal crossings chart for the reduced total transform at `y`.
  let I_E : R.resolution.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal
    ⟨R.morphism ⁻¹' {R.singularity}, R.singularity_isClosed.preimage R.morphism.continuous⟩
  let I_tot : R.resolution.IdealSheafData :=
    (I_E * ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).comap R.morphism)).radical
  obtain ⟨U, hyU, ⟨c⟩⟩ :=
    (Scheme.IdealSheafData.isNormalCrossings_iff ℂ I_tot).mp htot_nc y
  let 𝔭 : Ideal Γ(R.resolution, U) := (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal
  have : 𝔭.IsPrime := (U.2.primeIdealOf ⟨y, hyU⟩).isPrime
  let _ := R.resolution.presheaf.algebra_section_stalk (⟨y, hyU⟩ : U.1)
  have := U.2.isLocalization_stalk (⟨y, hyU⟩ : U.1)
  let e_Ay : Localization.AtPrime 𝔭 ≃+* R.resolution.presheaf.stalk y :=
    (IsLocalization.algEquiv 𝔭.primeCompl _ _).toRingEquiv
  have hdim_p : ringKrullDim (Localization.AtPrime 𝔭) = 2 := by
    rw [ringKrullDim_eq_of_ringEquiv e_Ay, hdim_Ay]
  let _ : DecidablePred fun i : Fin c.r ↦ c.coord (MvPolynomial.X (Fin.castLE c.le i)) ∈ 𝔭 :=
    Classical.decPred _
  let S : Finset (Fin c.r) := Finset.univ.filter fun i ↦
    c.coord (MvPolynomial.X (Fin.castLE c.le i)) ∈ 𝔭
  have hS_card : S.card ≤ 2 := card_filter_coord_X_mem_le_two c 𝔭 hdim_p
  let t : Fin c.r → R.resolution.presheaf.stalk y := fun i ↦
    (R.resolution.presheaf.germ U.1 y hyU).hom (c.coord (MvPolynomial.X (Fin.castLE c.le i)))
  have ht_reg_quot : ∀ i ∈ S,
      IsRegularLocalRing (R.resolution.presheaf.stalk y ⧸ Ideal.span {t i}) := by
    intro i hi
    have hi_mem : c.coord (MvPolynomial.X (Fin.castLE c.le i)) ∈ 𝔭 :=
      (Finset.mem_filter.mp hi).2
    have hreg_Q : IsRegularRing
        (Γ(R.resolution, U) ⧸ Ideal.span {c.coord (MvPolynomial.X (Fin.castLE c.le i))}) :=
      isRegularRing_quotient_coord_X_of_algebraicChart c i
    let J_i : Ideal Γ(R.resolution, U) :=
      Ideal.span {c.coord (MvPolynomial.X (Fin.castLE c.le i))}
    let Q := Γ(R.resolution, U) ⧸ J_i
    let 𝔭_Q : Ideal Q := 𝔭.map (Ideal.Quotient.mk J_i)
    have hle_p : J_i ≤ 𝔭 := (Ideal.span_singleton_le_iff_mem 𝔭).mpr hi_mem
    have : 𝔭_Q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rwa [Ideal.mk_ker])
    have hreg_locQ : IsRegularLocalRing (Localization.AtPrime 𝔭_Q) :=
      isRegularRing_iff.mp hreg_Q 𝔭_Q
    have hM_Q : Algebra.algebraMapSubmonoid Q 𝔭.primeCompl = 𝔭_Q.primeCompl := by
      ext z
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      simp only [Algebra.algebraMapSubmonoid, Submonoid.mem_map, Ideal.mem_primeCompl_iff]
      constructor
      · rintro ⟨s, hs, hsr⟩ hmem
        have : s ∈ 𝔭 := by
          have hsq : Ideal.Quotient.mk J_i s ∈ 𝔭_Q := hsr ▸ hmem
          rwa [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
            ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hle_p] at hsq
        exact hs this
      · intro hnot
        exact ⟨r, fun hr ↦ hnot (Ideal.mem_map_of_mem _ hr), rfl⟩
    have : IsLocalization (Algebra.algebraMapSubmonoid Q 𝔭.primeCompl)
        (Localization.AtPrime 𝔭_Q) := by
      rw [hM_Q]; infer_instance
    let eQ1 : Localization.AtPrime 𝔭_Q ≃+*
        (Localization.AtPrime 𝔭 ⧸
          J_i.map (algebraMap Γ(R.resolution, U) (Localization.AtPrime 𝔭))) :=
      (IsLocalization.algEquiv (Algebra.algebraMapSubmonoid Q 𝔭.primeCompl)
        (Localization.AtPrime 𝔭_Q)
        (Localization.AtPrime 𝔭 ⧸
          J_i.map (algebraMap Γ(R.resolution, U) (Localization.AtPrime 𝔭)))).toRingEquiv
    have hmap_t : (J_i.map (algebraMap Γ(R.resolution, U) (Localization.AtPrime 𝔭))).map
        e_Ay.toRingHom = Ideal.span {t i} := by
      rw [Ideal.map_map, Ideal.map_span, Set.image_singleton]
      congr 2
      change e_Ay (algebraMap Γ(R.resolution, U) (Localization.AtPrime 𝔭) _) = _
      dsimp only [e_Ay]
      rw [AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes]
      exact DFunLike.congr_fun (R.resolution.presheaf.stalk_open_algebraMap ⟨y, hyU⟩) _
    exact IsRegularLocalRing.of_ringEquiv
      (eQ1.trans (Ideal.quotientEquiv _ _ e_Ay hmap_t.symm))
  have ht_prime : ∀ i ∈ S, Prime (t i) := by
    intro i hi
    have := ht_reg_quot i hi
    have : IsDomain (R.resolution.presheaf.stalk y ⧸ Ideal.span {t i}) := inferInstance
    have hp : (Ideal.span {t i}).IsPrime :=
      (Ideal.Quotient.isDomain_iff_prime (Ideal.span {t i})).mp inferInstance
    have ht_ne : t i ≠ 0 := by
      intro h0
      have hgen_dvd : c.coord (MvPolynomial.X (Fin.castLE c.le i)) ∣ c.generator := by
        rw [c.generator_eq_prod]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      obtain ⟨w, hw⟩ := hgen_dvd
      have hgen0 : (R.resolution.presheaf.germ U.1 y hyU).hom c.generator = 0 := by
        rw [hw, map_mul]
        change t i * (R.resolution.presheaf.germ U.1 y hyU).hom w = 0
        rw [h0, zero_mul]
      have hgenU0 : c.generator = 0 :=
        germ_injective_of_isIntegral R.resolution y hyU (hgen0.trans (map_zero _).symm)
      have : Nonempty U.1 := ⟨⟨y, hyU⟩⟩
      have : IsDomain Γ(R.resolution, U.1) := inferInstance
      exact c.ideal_ne_bot (by rw [c.ideal_eq_span_generator, hgenU0, Ideal.span_singleton_zero])
    exact (Ideal.span_singleton_prime ht_ne).mp hp
  -- The stalk ideal of `I_tot` at `y` is generated by `∏ i ∈ S, t i`.
  have hItot_stalk : I_tot.stalkIdeal y = Ideal.span {∏ i ∈ S, t i} := by
    rw [I_tot.stalkIdeal_eq_map U y hyU]
    have hmap_gen : (I_tot.ideal U).map (R.resolution.presheaf.germ U.1 y hyU).hom =
        (Ideal.span {c.generator}).map (R.resolution.presheaf.germ U.1 y hyU).hom :=
      congrArg (Ideal.map _) c.ideal_eq_span_generator
    rw [hmap_gen, Ideal.map_span, Set.image_singleton, c.generator_eq_prod, map_prod]
    have hsplit : (∏ i : Fin c.r, t i) = (∏ i ∈ S, t i) * (∏ i ∈ Sᶜ, t i) :=
      (Finset.prod_mul_prod_compl S t).symm
    have hu_compl : IsUnit (∏ i ∈ Sᶜ, t i) := by
      refine Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun i hi ↦ ?_
      have hnot : c.coord (MvPolynomial.X (Fin.castLE c.le i)) ∉ 𝔭 := by
        simpa [S] using hi
      have h1 : IsUnit (algebraMap Γ(R.resolution, U) (R.resolution.presheaf.stalk y)
          (c.coord (MvPolynomial.X (Fin.castLE c.le i)))) :=
        IsLocalization.map_units (R.resolution.presheaf.stalk y)
          (⟨c.coord (MvPolynomial.X (Fin.castLE c.le i)), hnot⟩ : 𝔭.primeCompl)
      rwa [R.resolution.presheaf.stalk_open_algebraMap ⟨y, hyU⟩] at h1
    change Ideal.span {∏ i : Fin c.r, t i} = Ideal.span {∏ i ∈ S, t i}
    rw [hsplit]
    exact Ideal.span_singleton_eq_span_singleton.mpr (associated_mul_unit_right _ _ hu_compl).symm
  -- Helper: any prime `p` dividing `I_tot.stalkIdeal y` is associated to some `t i` (`i ∈ S`).
  have hdvd_t_of_Itot_le : ∀ p : R.resolution.presheaf.stalk y, Prime p →
      I_tot.stalkIdeal y ≤ Ideal.span {p} → ∃ i ∈ S, Associated p (t i) := by
    intro p hp hle
    have hprod_mem : ∏ i ∈ S, t i ∈ Ideal.span {p} := by
      rw [hItot_stalk] at hle
      exact hle (Ideal.subset_span rfl)
    have hprod_dvd : p ∣ ∏ i ∈ S, t i := Ideal.mem_span_singleton.mp hprod_mem
    have h_ex :
        ∀ T : Finset (Fin c.r), p ∣ ∏ i ∈ T, t i → ∃ i ∈ T, p ∣ t i := fun T ↦
      Finset.induction_on T
        (fun h ↦ absurd (isUnit_of_dvd_one h) hp.not_isUnit)
        (fun a s ha ih h ↦ by
          rw [Finset.prod_insert ha] at h
          rcases hp.dvd_or_dvd h with hpa | hps
          · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
          · obtain ⟨i, hi, hpi⟩ := ih hps
            exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩)
    obtain ⟨i, hiS, hpi⟩ := h_ex S hprod_dvd
    exact ⟨i, hiS, hp.irreducible.associated_of_dvd (ht_prime i hiS).irreducible hpi⟩
  -- Step A: `I_E` is effective Cartier and vanishes at `y`, so `I_E.stalkIdeal y` has a prime
  -- divisor `q`, which must be associated to some `t i₀` (`i₀ ∈ S`) corresponding to an
  -- exceptional curve `E_j`.
  obtain ⟨e₀, he₀_ne, he₀_span⟩ : ∃ e₀ : R.resolution.presheaf.stalk y, e₀ ≠ 0 ∧
      I_E.stalkIdeal y = Ideal.span {e₀} := by
    obtain ⟨V, hyV, a, ha_reg, hVa⟩ :=
      (Scheme.IdealSheafData.isEffectiveCartier_iff I_E).mp (hE_nc.isEffectiveCartier) y
    have : Nonempty V.1 := ⟨⟨y, hyV⟩⟩
    have : IsDomain Γ(R.resolution, V.1) := inferInstance
    refine ⟨(R.resolution.presheaf.germ V.1 y hyV).hom a, fun h0 ↦ ?_, ?_⟩
    · have ha0 : a = 0 := germ_injective_of_isIntegral R.resolution y hyV
        (h0.trans (map_zero _).symm)
      exact one_ne_zero (ha_reg (by simp [ha0]))
    · rw [I_E.stalkIdeal_eq_map V y hyV, hVa, Ideal.map_span, Set.image_singleton]
  have he₀_notUnit : ¬ IsUnit e₀ := by
    intro hu
    have htop : I_E.stalkIdeal y = ⊤ := by rw [he₀_span, Ideal.span_singleton_eq_top.mpr hu]
    have hmem : y ∈ I_E.support := by
      change y ∈ ((Scheme.IdealSheafData.vanishingIdeal
        ⟨R.morphism ⁻¹' {R.singularity}, _⟩).support : Set R.resolution)
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact hy_fib
    exact (I_E.mem_support_iff_stalkIdeal_ne_top y).mp hmem htop
  obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor he₀_notUnit he₀_ne
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hItot_le_q : I_tot.stalkIdeal y ≤ Ideal.span {q} := by
    have hIE_le_q : I_E.stalkIdeal y ≤ Ideal.span {q} := by
      rw [he₀_span, Ideal.span_singleton_le_span_singleton]
      exact hq_dvd
    have hprod_le : (I_E * ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).comap
        R.morphism)).stalkIdeal y ≤ Ideal.span {q} := by
      rw [Scheme.IdealSheafData.stalkIdeal_mul]
      exact Ideal.mul_le_left.trans hIE_le_q
    have hq_prime_ideal : (Ideal.span {q}).IsPrime :=
      (Ideal.span_singleton_prime hq_prime.ne_zero).mpr hq_prime
    have hcomap_rad : ((Ideal.span {q}).comap
        (R.resolution.presheaf.germ U.1 y hyU).hom).IsRadical :=
      (hq_prime_ideal.comap _).isRadical
    rw [I_tot.stalkIdeal_eq_map U y hyU, Ideal.map_le_iff_le_comap]
    have hle_comap : (I_E * ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).comap
        R.morphism)).ideal U ≤
        (Ideal.span {q}).comap (R.resolution.presheaf.germ U.1 y hyU).hom := by
      rw [← Ideal.map_le_iff_le_comap, ← Scheme.IdealSheafData.stalkIdeal_eq_map _ U y hyU]
      exact hprod_le
    exact (Ideal.radical_mono hle_comap).trans (le_of_eq hcomap_rad.radical)
  obtain ⟨i₀, hi₀S, hq_assoc⟩ := hdvd_t_of_Itot_le q hq_prime hItot_le_q
  -- Step B: The strict transform generator `h_y` is not divisible by `t i₀`, and every prime
  -- divisor `p` of `h_y` is associated to some `t i` (`i ∈ S \ {i₀}`) with multiplicity `1`.
  obtain ⟨h_y, hh_ne, hh_span, hh_ord⟩ := exists_stalk_generator_strictTransform R hf y
  have hh_notUnit : ¬ IsUnit h_y := by
    intro hu
    have htop : (strictTransformIdealSheaf R hf).stalkIdeal y = ⊤ := by
      rw [hh_span, Ideal.span_singleton_eq_top.mpr hu]
    exact ((strictTransformIdealSheaf R hf).mem_support_iff_stalkIdeal_ne_top y).mp hy_supp htop
  have hti0_not_dvd : ¬ t i₀ ∣ h_y := by
    intro hdvd
    obtain ⟨η₀, hη₀1, hη₀y, hη₀_span⟩ :=
      TauCeti.AlgebraicGeometry.Scheme.exists_comap_stalkSpecializes_maximalIdeal_eq_span_singleton
        (ht_prime i₀ hi₀S)
    have hη₀_mem_E : η₀ ∈ I_E.support := by
      rw [I_E.mem_support_iff_stalkIdeal_ne_top]
      intro htop
      have he0_mem : e₀ ∈ Ideal.span {t i₀} := by
        rw [Ideal.span_singleton_eq_span_singleton.mpr hq_assoc.symm, Ideal.mem_span_singleton]
        exact hq_dvd
      rw [← hη₀_span, Ideal.mem_comap] at he0_mem
      have hle_max : I_E.stalkIdeal η₀ ≤
          IsLocalRing.maximalIdeal (R.resolution.presheaf.stalk η₀) := by
        have hspec_eq : I_E.stalkIdeal η₀ =
            (I_E.stalkIdeal y).map (R.resolution.presheaf.stalkSpecializes hη₀y).hom := by
          have hη₀U : η₀ ∈ U.1 := hη₀y.mem_open U.1.isOpen hyU
          rw [I_E.stalkIdeal_eq_map U η₀ hη₀U, I_E.stalkIdeal_eq_map U y hyU, Ideal.map_map,
            ← CommRingCat.hom_comp, TopCat.Presheaf.germ_stalkSpecializes]
        rw [hspec_eq, he₀_span, Ideal.map_span, Set.image_singleton,
          Ideal.span_singleton_le_iff_mem]
        exact he0_mem
      rw [htop] at hle_max
      exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.mp hle_max)
    have hη₀_fib : R.morphism η₀ = R.singularity := by
      change η₀ ∈ ((Scheme.IdealSheafData.vanishingIdeal
        ⟨R.morphism ⁻¹' {R.singularity}, _⟩).support : Set R.resolution) at hη₀_mem_E
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hη₀_mem_E
      exact hη₀_mem_E
    obtain ⟨j, hj⟩ := (R.mem_range_exceptionalPoint_iff ⟨η₀, hη₀1⟩).mp hη₀_fib
    have hcoeff0 : (R.strictTransform f hf).coeff ⟨η₀, hη₀1⟩ = 0 := by
      rw [← hj]
      exact R.coeff_strictTransform_exceptionalPoint f hf j
    have hord_ge : 1 ≤ R.resolution.ord
        (algebraMap _ R.resolution.functionField h_y) η₀ := by
      obtain ⟨w, rfl⟩ := hdvd
      have hw_ne : w ≠ 0 := fun h0 ↦ hh_ne (by simp [h0])
      have hinj := IsFractionRing.injective (R.resolution.presheaf.stalk y)
        R.resolution.functionField
      have htK : algebraMap _ R.resolution.functionField (t i₀) ≠ 0 :=
        (map_ne_zero_iff _ hinj).mpr (ht_prime i₀ hi₀S).ne_zero
      have hwK : algebraMap _ R.resolution.functionField w ≠ 0 :=
        (map_ne_zero_iff _ hinj).mpr hw_ne
      rw [map_mul, R.resolution.ord_mul htK hwK,
        TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_one hη₀1 hη₀y hη₀_span]
      have hw0 := TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_nonneg hη₀1 hη₀y w
      omega
    have hord_eq := hh_ord ⟨η₀, hη₀1⟩ hη₀y
    dsimp only at hord_eq
    omega
  -- Every prime divisor `p` of `h_y` is associated to some `t i` with `i ∈ S.erase i₀`, and
  -- `p ^ 2 ∤ h_y`.
  have hprime_dvd_hy : ∀ p : R.resolution.presheaf.stalk y, Prime p → p ∣ h_y →
      (∃ i ∈ S.erase i₀, Associated p (t i)) ∧ ¬ p ^ 2 ∣ h_y := by
    intro p hp hp_dvd
    obtain ⟨η_p, hηp1, hηpy, hηp_span⟩ :=
      TauCeti.AlgebraicGeometry.Scheme.exists_comap_stalkSpecializes_maximalIdeal_eq_span_singleton
        hp
    have hinj := IsFractionRing.injective (R.resolution.presheaf.stalk y)
      R.resolution.functionField
    have hpK : algebraMap _ R.resolution.functionField p ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr hp.ne_zero
    have hord_hy_ge : 1 ≤ (R.strictTransform f hf).coeff ⟨η_p, hηp1⟩ := by
      rw [← hh_ord ⟨η_p, hηp1⟩ hηpy]
      dsimp only
      obtain ⟨w, rfl⟩ := hp_dvd
      have hw_ne : w ≠ 0 := fun h0 ↦ hh_ne (by simp [h0])
      have hwK : algebraMap _ R.resolution.functionField w ≠ 0 :=
        (map_ne_zero_iff _ hinj).mpr hw_ne
      rw [map_mul, R.resolution.ord_mul hpK hwK,
        TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_one hηp1 hηpy hηp_span]
      have hw0 := TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_nonneg hηp1 hηpy w
      omega
    have hηp_ne_exc : ∀ j : ι, (⟨η_p, hηp1⟩ : CodimensionOnePoint R.resolution) ≠
        R.exceptionalPoint j := by
      intro j heq
      have h0 : (R.strictTransform f hf).coeff ⟨η_p, hηp1⟩ = 0 := by
        rw [heq]; exact R.coeff_strictTransform_exceptionalPoint f hf j
      omega
    have hηp_ne_sing : R.morphism η_p ≠ R.singularity := by
      intro heq
      obtain ⟨j, hj⟩ := (R.mem_range_exceptionalPoint_iff ⟨η_p, hηp1⟩).mp heq
      exact hηp_ne_exc j hj.symm
    have hpb_eq : (R.pullbackDivisor f hf).coeff ⟨η_p, hηp1⟩ =
        (R.strictTransform f hf).coeff ⟨η_p, hηp1⟩ := by
      have hpb := congrArg
        (fun D : SchemeWeilDivisor R.resolution ↦ WeilDivisor.coeff D ⟨η_p, hηp1⟩)
        (R.pullbackDivisor_eq_add f hf)
      rw [WeilDivisor.coeff_add, R.coeff_exceptionalWeilDivisor_of_notMem_range _
        (by rintro ⟨j, hj⟩; exact hηp_ne_exc j hj.symm), zero_add] at hpb
      exact hpb
    -- Therefore `p ∣ germ_y (π^* f)`, so `I_tot.stalkIdeal y ≤ Ideal.span {p}`.
    have hp_dvd_f : p ∣ R.resolution.presheaf.germ ⊤ y trivial (R.morphism.appTop f) := by
      rw [← Ideal.mem_span_singleton, ← hηp_span, Ideal.mem_comap]
      by_contra hnot
      have hfy_ne : R.resolution.presheaf.germ ⊤ y trivial (R.morphism.appTop f) ≠ 0 := by
        intro h0
        have hpf_ne : R.morphism.appTop f ≠ 0 := fun h1 ↦
          R.toFuncField_ne_zero hf
            (show R.resolution.germToFunctionField ⊤ (R.morphism.appTop f) = 0 by
              rw [h1, map_zero])
        exact hpf_ne (germ_injective_of_isIntegral R.resolution y trivial
          (h0.trans (map_zero _).symm))
      have h0 := (ord_algebraMap_stalk_eq_zero_iff hηp1 hηpy hfy_ne).mpr hnot
      rw [R.resolution.algebraMap_germ_eq_germToFunctionField trivial] at h0
      change R.resolution.ord (R.toFuncField f)
        ↑(⟨η_p, hηp1⟩ : CodimensionOnePoint R.resolution) = 0 at h0
      rw [← R.coeff_pullbackDivisor f hf ⟨η_p, hηp1⟩, hpb_eq] at h0
      omega
    have hItot_le_p : I_tot.stalkIdeal y ≤ Ideal.span {p} := by
      have hf_stalk_le : ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).comap
          R.morphism).stalkIdeal y ≤ Ideal.span {p} := by
        rw [Scheme.IdealSheafData.stalkIdeal_comap]
        have htop_f : (Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).stalkIdeal
            (R.morphism y) =
            Ideal.span {R.base.presheaf.germ ⊤ (R.morphism y) trivial f} := by
          rw [(Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).stalkIdeal_eq_map
            ⟨⊤, isAffineOpen_top R.base⟩ (R.morphism y) trivial,
            Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map]
          simp only [Ideal.map_span, Set.image_singleton]
          congr 2
          exact ConcreteCategory.congr_hom
            (R.base.presheaf.germ_res (homOfLE (le_refl ⊤)) (R.morphism y) trivial) f
        rw [htop_f, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
        have hcomm : (R.morphism.stalkMap y).hom
            (R.base.presheaf.germ ⊤ (R.morphism y) trivial f) =
            R.resolution.presheaf.germ ⊤ y trivial (R.morphism.appTop f) :=
          ConcreteCategory.congr_hom (R.morphism.germ_stalkMap ⊤ y trivial) f
        rw [hcomm, Ideal.mem_span_singleton]
        exact hp_dvd_f
      have hprod_le : (I_E * ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).comap
          R.morphism)).stalkIdeal y ≤ Ideal.span {p} := by
        rw [Scheme.IdealSheafData.stalkIdeal_mul]
        exact Ideal.mul_le_right.trans hf_stalk_le
      have hp_prime_ideal : (Ideal.span {p}).IsPrime :=
        (Ideal.span_singleton_prime hp.ne_zero).mpr hp
      have hcomap_rad : ((Ideal.span {p}).comap
          (R.resolution.presheaf.germ U.1 y hyU).hom).IsRadical :=
        (hp_prime_ideal.comap _).isRadical
      rw [I_tot.stalkIdeal_eq_map U y hyU, Ideal.map_le_iff_le_comap]
      have hle_comap : (I_E * ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).comap
          R.morphism)).ideal U ≤
          (Ideal.span {p}).comap (R.resolution.presheaf.germ U.1 y hyU).hom := by
        rw [← Ideal.map_le_iff_le_comap, ← Scheme.IdealSheafData.stalkIdeal_eq_map _ U y hyU]
        exact hprod_le
      exact (Ideal.radical_mono hle_comap).trans (le_of_eq hcomap_rad.radical)
    obtain ⟨i, hiS, hpi⟩ := hdvd_t_of_Itot_le p hp hItot_le_p
    have hi_ne : i ≠ i₀ := by
      rintro rfl
      exact hti0_not_dvd (hpi.symm.dvd.trans hp_dvd)
    refine ⟨⟨i, Finset.mem_erase.mpr ⟨hi_ne, hiS⟩, hpi⟩, fun hp2 ↦ ?_⟩
    -- Use `hred` at the codimension-1 point `R.morphism η_p ∈ R.puncturedOpen` to get
    -- `ord_{η_p}(π^* f) ≤ 1`, contradicting `p ^ 2 ∣ h_y`.
    have hord_ge2 : 2 ≤ (R.strictTransform f hf).coeff ⟨η_p, hηp1⟩ := by
      rw [← hh_ord ⟨η_p, hηp1⟩ hηpy]
      dsimp only
      obtain ⟨w, rfl⟩ := hp2
      have hw_ne : w ≠ 0 := fun h0 ↦ hh_ne (by simp [h0])
      have hwK : algebraMap _ R.resolution.functionField w ≠ 0 :=
        (map_ne_zero_iff _ hinj).mpr hw_ne
      rw [sq, mul_assoc, map_mul, map_mul, R.resolution.ord_mul hpK (mul_ne_zero hpK hwK),
        R.resolution.ord_mul hpK hwK,
        TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_one hηp1 hηpy hηp_span]
      have hw0 := TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_nonneg hηp1 hηpy w
      omega
    -- On the punctured locus `R.morphism.stalkMap η_p` is an iso `O_{X, z_p} ≃+* O_{X̃, η_p}`.
    let z_p : R.base := R.morphism η_p
    have hz_p_spec : z_p ⤳ R.singularity := by
      have := hηpy.map R.morphism.continuous
      rwa [hy_fib] at this
    have hiso_stalk_p : IsIso (R.morphism.stalkMap η_p) :=
      isIso_stalkMap_of_ne R η_p hηp_ne_sing
    let e_p : R.base.presheaf.stalk z_p ≃+* R.resolution.presheaf.stalk η_p :=
      (asIso (R.morphism.stalkMap η_p)).commRingCatIsoToRingEquiv
    -- `O_{X, z_p} / (f)` is a localization of `C_o`, hence reduced; thus `germ_{η_p}(π^* f)` is
    -- squarefree in the DVR `O_{X̃, η_p}`, forcing `ord_{η_p}(π^* f) ≤ 1`.
    have hred_stalk : _root_.IsReduced
        (R.resolution.presheaf.stalk η_p ⧸
          Ideal.span {R.resolution.presheaf.germ ⊤ η_p trivial (R.morphism.appTop f)}) := by
      let m := (R.base.isoSpec.hom R.singularity).asIdeal
      have : m.IsPrime := (R.base.isoSpec.hom R.singularity).isPrime
      let pz : Ideal Γ(R.base, ⊤) := (R.base.isoSpec.hom z_p).asIdeal
      have hpz_prime : pz.IsPrime := (R.base.isoSpec.hom z_p).isPrime
      have hpz_le_m : pz ≤ m :=
        (PrimeSpectrum.le_iff_specializes _ _).mpr (hz_p_spec.map R.base.isoSpec.hom.continuous)
      have hdisj : Disjoint (m.primeCompl : Set Γ(R.base, ⊤)) pz :=
        Set.disjoint_left.mpr fun s hs hsp ↦ hs (hpz_le_m hsp)
      let A_o := Localization.AtPrime m
      let pz_loc : Ideal A_o := pz.map (algebraMap Γ(R.base, ⊤) A_o)
      have : pz_loc.IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl A_o pz hpz_prime hdisj
      let U_top : R.base.affineOpens := ⟨⊤, isAffineOpen_top R.base⟩
      let _ := R.base.presheaf.algebra_section_stalk (⟨z_p, trivial⟩ : U_top.1)
      have := U_top.2.isLocalization_stalk (⟨z_p, trivial⟩ : U_top.1)
      have hpeq : (U_top.2.primeIdealOf ⟨z_p, trivial⟩).asIdeal = pz :=
        primeIdealOf_top_eq_isoSpec R.base z_p
      have hf_mem_pz : f ∈ pz := by
        by_contra hnot
        have hu : IsUnit (R.base.presheaf.germ ⊤ z_p trivial f) := by
          have := IsLocalization.map_units (R.base.presheaf.stalk z_p)
            (⟨f, by rwa [Ideal.mem_primeCompl_iff, hpeq]⟩ :
              (U_top.2.primeIdealOf ⟨z_p, trivial⟩).asIdeal.primeCompl)
          rwa [R.base.presheaf.stalk_open_algebraMap ⟨z_p, trivial⟩] at this
        have hu_η :
            IsUnit (R.resolution.presheaf.germ ⊤ η_p trivial (R.morphism.appTop f)) := by
          have hcomm := ConcreteCategory.congr_hom (R.morphism.germ_stalkMap ⊤ η_p trivial) f
          exact hcomm ▸ hu.map (R.morphism.stalkMap η_p).hom
        have h0 := (TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_zero_iff
          hηp1 specializes_rfl (hu_η.ne_zero)).mpr (fun hmem ↦
          (IsLocalRing.maximalIdeal.isMaximal _).ne_top
            (Ideal.eq_top_of_isUnit_mem _ hmem
              (hu_η.map (R.resolution.presheaf.stalkSpecializes specializes_rfl).hom)))
        rw [R.resolution.algebraMap_germ_eq_germToFunctionField trivial] at h0
        change R.resolution.ord (R.toFuncField f)
          ↑(⟨η_p, hηp1⟩ : CodimensionOnePoint R.resolution) = 0 at h0
        rw [← R.coeff_pullbackDivisor f hf ⟨η_p, hηp1⟩, hpb_eq] at h0
        omega
      let I_f : Ideal A_o := Ideal.span {algebraMap Γ(R.base, ⊤) A_o f}
      let C_o := A_o ⧸ I_f
      let q_C : Ideal C_o := pz_loc.map (Ideal.Quotient.mk I_f)
      have hker_le : I_f ≤ pz_loc :=
        (Ideal.span_singleton_le_iff_mem pz_loc).mpr (Ideal.mem_map_of_mem _ hf_mem_pz)
      have : q_C.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rwa [Ideal.mk_ker])
      have hred_loc : _root_.IsReduced (Localization.AtPrime q_C) :=
        isReduced_localizationPreserves q_C.primeCompl _ hred
      have hM : Algebra.algebraMapSubmonoid C_o pz_loc.primeCompl = q_C.primeCompl := by
        ext w
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective w
        simp only [Algebra.algebraMapSubmonoid, Submonoid.mem_map, Ideal.mem_primeCompl_iff]
        constructor
        · rintro ⟨b, hb, hba⟩ hmem
          have : b ∈ pz_loc := by
            have hbq : Ideal.Quotient.mk I_f b ∈ q_C := hba ▸ hmem
            rwa [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
              ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hker_le] at hbq
          exact hb this
        · intro hnot
          exact ⟨a, fun ha ↦ hnot (Ideal.mem_map_of_mem _ ha), rfl⟩
      have : IsLocalization (Algebra.algebraMapSubmonoid C_o pz_loc.primeCompl)
          (Localization.AtPrime q_C) := by
        rw [hM]; infer_instance
      have hpz_comap : pz_loc.comap (algebraMap Γ(R.base, ⊤) (Localization m.primeCompl)) =
          (U_top.2.primeIdealOf ⟨z_p, trivial⟩).asIdeal :=
        (IsLocalization.under_map_of_isPrime_disjoint m.primeCompl A_o hpz_prime hdisj).trans
          hpeq.symm
      let e_loc_pz : Localization.AtPrime pz_loc ≃+* R.base.presheaf.stalk z_p :=
        (IsLocalization.localizationLocalizationAtPrimeIsoLocalization m.primeCompl pz_loc
          ).symm.toRingEquiv.trans
          ((localizationAtPrimeEquivOfEq hpz_comap).trans
            (IsLocalization.algEquiv
              (U_top.2.primeIdealOf ⟨z_p, trivial⟩).asIdeal.primeCompl _ _).toRingEquiv)
      have hmap_f : (I_f.map (algebraMap A_o (Localization.AtPrime pz_loc))).map
          (e_p.toRingHom.comp e_loc_pz.toRingHom) =
          Ideal.span {R.resolution.presheaf.germ ⊤ η_p trivial (R.morphism.appTop f)} := by
        rw [Ideal.map_map]
        simp only [I_f, Ideal.map_span, Set.image_singleton]
        congr 2
        have h1 : e_loc_pz (algebraMap A_o (Localization.AtPrime pz_loc)
            (algebraMap Γ(R.base, ⊤) A_o f)) = R.base.presheaf.germ ⊤ z_p trivial f := by
          dsimp only [e_loc_pz, RingEquiv.trans_apply]
          simp only [AlgEquiv.coe_toRingEquiv]
          rw [← IsScalarTower.algebraMap_apply Γ(R.base, ⊤) A_o,
            AlgEquiv.commutes, localizationAtPrimeEquivOfEq_algebraMap, AlgEquiv.commutes]
          exact DFunLike.congr_fun (R.base.presheaf.stalk_open_algebraMap ⟨z_p, trivial⟩) f
        change e_p (e_loc_pz _) = _
        rw [h1]
        exact ConcreteCategory.congr_hom (R.morphism.germ_stalkMap ⊤ η_p trivial) f
      let e_quot_pz : Localization.AtPrime q_C ≃+*
          (Localization.AtPrime pz_loc ⧸
            I_f.map (algebraMap A_o (Localization.AtPrime pz_loc))) :=
        (IsLocalization.algEquiv (Algebra.algebraMapSubmonoid C_o pz_loc.primeCompl)
          (Localization.AtPrime q_C)
          (Localization.AtPrime pz_loc ⧸
            I_f.map (algebraMap A_o (Localization.AtPrime pz_loc)))).toRingEquiv
      let e_red : Localization.AtPrime q_C ≃+*
          (R.resolution.presheaf.stalk η_p ⧸
            Ideal.span {R.resolution.presheaf.germ ⊤ η_p trivial (R.morphism.appTop f)}) :=
        e_quot_pz.trans (Ideal.quotientEquiv _ _ (e_loc_pz.trans e_p) hmap_f.symm)
      exact isReduced_of_injective e_red.symm.toRingHom e_red.symm.injective
    have : IsDiscreteValuationRing (R.resolution.presheaf.stalk η_p) :=
      IsDiscreteValuationRing.of_ringKrullDim_eq_one (by
        rw [ringKrullDim_stalk_eq_coheight, hηp1]; norm_cast)
    have hb_ne : R.resolution.presheaf.germ ⊤ η_p trivial (R.morphism.appTop f) ≠ 0 := by
      intro h0
      have hpf_ne : R.morphism.appTop f ≠ 0 := fun h1 ↦
        R.toFuncField_ne_zero hf
          (show R.resolution.germToFunctionField ⊤ (R.morphism.appTop f) = 0 by rw [h1, map_zero])
      exact hpf_ne (germ_injective_of_isIntegral R.resolution η_p trivial
        (h0.trans (map_zero _).symm))
    have hrad : (Ideal.span
        {R.resolution.presheaf.germ ⊤ η_p trivial (R.morphism.appTop f)}).IsRadical :=
      (Ideal.isRadical_iff_quotient_reduced _).mpr hred_stalk
    have hsqf : Squarefree (R.resolution.presheaf.germ ⊤ η_p trivial (R.morphism.appTop f)) :=
      (isRadical_iff_span_singleton.mpr hrad).squarefree hb_ne
    have hle1 := TauCeti.Ring.squarefree_iff_ord_le_one.mp hsqf
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
      (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hb_ne))
    have hord_le1 : (R.pullbackDivisor f hf).coeff ⟨η_p, hηp1⟩ ≤ 1 := by
      rw [R.coeff_pullbackDivisor f hf ⟨η_p, hηp1⟩]
      change R.resolution.ord
        (R.resolution.germToFunctionField ⊤ (R.morphism.appTop f)) η_p ≤ 1
      rw [← R.resolution.algebraMap_germ_eq_germToFunctionField (x := η_p) trivial,
        ord_algebraMap_stalk hηp1, ← hn, ENat.toNat_natCast]
      rw [← hn] at hle1
      exact_mod_cast hle1
    rw [hpb_eq] at hord_le1
    omega
  -- Step C: Since `S.card ≤ 2` and `i₀ ∈ S`, `S.erase i₀` has at most 1 element.
  -- Since `h_y` is a nonzero non-unit, it has a prime divisor `p`, giving a unique
  -- `i₁ ∈ S.erase i₀` with `Associated h_y (t i₁)`.
  obtain ⟨p₀, hp₀_irr, hp₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hh_notUnit hh_ne
  have hp₀_prime : Prime p₀ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp₀_irr
  obtain ⟨⟨i₁, hi₁_erase, hp₀_assoc⟩, _⟩ := hprime_dvd_hy p₀ hp₀_prime hp₀_dvd
  have hi₁S : i₁ ∈ S := (Finset.mem_erase.mp hi₁_erase).2
  have hS_erase_sub : ∀ i ∈ S.erase i₀, i = i₁ := by
    intro i hi
    have hcard : (S.erase i₀).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hi₀S]; omega
    exact Finset.card_le_one.mp hcard i hi i₁ hi₁_erase
  have hhy_assoc : Associated h_y (t i₁) := by
    have hti1_dvd : t i₁ ∣ h_y := hp₀_assoc.symm.dvd.trans hp₀_dvd
    obtain ⟨u, hu⟩ := hti1_dvd
    suffices hu_unit : IsUnit u by
      rw [hu]; exact (associated_mul_unit_right (t i₁) u hu_unit).symm
    by_contra hu_notUnit
    have hu_ne : u ≠ 0 := fun h0 ↦ hh_ne (by simp [hu, h0])
    obtain ⟨p₁, hp₁_irr, hp₁_dvd⟩ :=
      WfDvdMonoid.exists_irreducible_factor hu_notUnit hu_ne
    have hp₁_prime : Prime p₁ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp₁_irr
    have hp₁_dvd_hy : p₁ ∣ h_y := by rw [hu]; exact dvd_mul_of_dvd_right hp₁_dvd _
    obtain ⟨⟨i', hi'_erase, hp₁_assoc⟩, hp₁_nsq⟩ :=
      hprime_dvd_hy p₁ hp₁_prime hp₁_dvd_hy
    have hi'_eq : i' = i₁ := hS_erase_sub i' hi'_erase
    subst hi'_eq
    apply hp₁_nsq
    rw [hu, sq]
    exact mul_dvd_mul hp₁_assoc.dvd hp₁_dvd
  -- Step D: Therefore `O_{C̃, x} ≃+* O_{X̃, y} / (t i₁)` is regular local of Krull dim 1.
  have hsurj_ι := (strictTransformSubschemeι R hf).stalkMap_surjective x
  have hker_ι : RingHom.ker ((strictTransformSubschemeι R hf).stalkMap x).hom =
      Ideal.span {t i₁} := by
    rw [ker_strictTransformSubschemeι_stalkMap R hf x]
    change (strictTransformIdealSheaf R hf).stalkIdeal y = _
    rw [hh_span, Ideal.span_singleton_eq_span_singleton.mpr hhy_assoc]
  let e_stalk : (R.resolution.presheaf.stalk y ⧸ Ideal.span {t i₁}) ≃+*
      (strictTransformSubscheme R hf).presheaf.stalk x :=
    (Ideal.quotEquivOfEq hker_ι.symm).trans
      (RingHom.quotientKerEquivOfSurjective hsurj_ι)
  have : IsRegularLocalRing (R.resolution.presheaf.stalk y ⧸ Ideal.span {t i₁}) :=
    ht_reg_quot i₁ hi₁S
  refine ⟨IsRegularLocalRing.of_ringEquiv e_stalk, ?_⟩
  rw [← ringKrullDim_eq_of_ringEquiv e_stalk]
  have hti1_nzd : t i₁ ∈ nonZeroDivisors (R.resolution.presheaf.stalk y) :=
    mem_nonZeroDivisors_of_ne_zero (ht_prime i₁ hi₁S).ne_zero
  have hti1_max : t i₁ ∈ IsLocalRing.maximalIdeal (R.resolution.presheaf.stalk y) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact (ht_prime i₁ hi₁S).not_isUnit
  have hadd := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    hti1_nzd hti1_max
  rw [hdim_Ay] at hadd
  generalize ringKrullDim (R.resolution.presheaf.stalk y ⧸ Ideal.span {t i₁}) = d at hadd ⊢
  cases d with
  | bot => exact absurd hadd (by decide)
  | coe a =>
      cases a with
      | top => exact absurd hadd (by decide)
      | coe k =>
          have hk : (k : ℕ) + 1 = 2 := by
            have h' : ((k + 1 : ℕ) : WithBot ℕ∞) = ((2 : ℕ) : WithBot ℕ∞) := by
              simpa [WithBot.coe_add, Nat.cast_add] using hadd
            exact_mod_cast WithBot.coe_inj.mp h'
          have hk1 : k = 1 := by omega
          subst hk1
          rfl

end StalkRegularity

end

end PaperLib.AlgebraicGeometry
