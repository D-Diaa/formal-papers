module

public import PaperLib.RingTheory.FrobeniusSplitting.FPurity
public import PaperLib.RingTheory.FrobeniusSplitting.Fedder

import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# Non-Purity and Non-Splitting of Complete Local and Localized Cuspidal Cubics

Let `p` be a prime number (`[Fact p.Prime]`). Completing the uniform all-prime nodal-versus-cuspidal
singularity dichotomy (`\label{cor:fs-nodal-vs-cuspidal}`(3)), this module proves that both the
complete local cuspidal cubic ring `k⟦X₀, X₁⟧ / (X₁² - X₀³)` and the localized cuspidal cubic ring
`(k[X₀, X₁]_{(X₀, X₁)}) / (X₁² - X₀³)` fail cyclic `F`-purity, `F`-purity, and Frobenius splitting
at every prime `p ≥ 2` (including `p = 2` and `p = 3`), with no perfection assumption on `k`:

1. **Complete local cuspidal cubic** (`namespace MvPowerSeries`):
   over any nontrivial commutative ring `k`, the power-series parametrization `X 0 ↦ X ^ 2`,
   `X 1 ↦ X ^ 3` into `PowerSeries k` witnesses nontriviality of
   `MvPowerSeries (Fin 2) k ⧸ Ideal.span {X 1 ^ 2 - X 0 ^ 3}` and shows that the residue classes
   `x̂ = mk _ (X 0)` and `ŷ = mk _ (X 1)` satisfy `ŷ ^ p ∈ (Ideal.span {x̂}).bracketPow p` while
   `ŷ ∉ Ideal.span {x̂}`; hence over any nontrivial commutative ring `k`, the complete local
   cuspidal cubic ring is neither cyclically `F`-pure, `F`-pure, nor Frobenius split at `p`.
2. **Localized cuspidal cubic at the origin** (`namespace MvPolynomial`):
   over any field `k`, composing
   `MvPolynomial.coeToMvPowerSeries.ringHom` with `IsLocalization.lift` at
   `(idealOfVars (Fin 2) k).primeCompl` maps the localized cuspidal
   cubic ring at the origin into the complete local cuspidal cubic ring (and hence into
   `PowerSeries k` with vanishing degree-`1` coefficient), proving that
   `Localization.AtPrime (idealOfVars (Fin 2) k) ⧸ (Ideal.span {X 1 ^ 2 - X 0 ^ 3}).map _` is
   neither cyclically `F`-pure, `F`-pure, nor Frobenius split at `p`.

## Main declarations

* `MvPowerSeries.instNontrivialQuotientCuspidalCubic`,
  `MvPowerSeries.mk_X1_pow_mem_bracketPow_span_mk_X0_cuspidalCubic`,
  `MvPowerSeries.mk_X1_notMem_span_mk_X0_cuspidalCubic`,
  `MvPowerSeries.not_isCyclicallyFPure_quotient_cuspidalCubic`,
  `MvPowerSeries.not_isFPure_quotient_cuspidalCubic`,
  `MvPowerSeries.not_isFrobeniusSplit_quotient_cuspidalCubic`.
* `MvPolynomial.mk_X1_pow_mem_bracketPow_span_mk_X0_localizationOrigin_cuspidalCubic`,
  `MvPolynomial.mk_X1_notMem_span_mk_X0_localizationOrigin_cuspidalCubic`,
  `MvPolynomial.not_isCyclicallyFPure_localizationOrigin_cuspidalCubic`,
  `MvPolynomial.not_isFPure_localizationOrigin_cuspidalCubic`,
  `MvPolynomial.not_isFrobeniusSplit_localizationOrigin_cuspidalCubic_of_field`.
-/

@[expose] public section

private lemma quotient_cuspidal_rel {A : Type*} [CommRing A] {a b : A} {I : Ideal A}
    (hI : b ^ 2 - a ^ 3 ∈ I) :
    (Ideal.Quotient.mk I b) ^ 2 = (Ideal.Quotient.mk I a) ^ 3 := by
  rw [← map_pow, ← map_pow, Ideal.Quotient.eq]
  exact hI

private lemma quotient_mk_notMem_span_singleton {A : Type*} [CommRing A] {I : Ideal A} {a b : A}
    (h : ∀ w : A, b - a * w ∉ I) :
    Ideal.Quotient.mk I b ∉ Ideal.span {Ideal.Quotient.mk I a} := by
  intro hmem
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hmem
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_mul, Ideal.Quotient.eq] at hz
  exact h w hz

private lemma not_isCyclicallyFPure_of_pow_mem_and_notMem {A : Type*} [CommRing A] {p : ℕ}
    [Fact p.Prime] {x y : A} (hp_mem : y ^ p ∈ (Ideal.span {x}).bracketPow p)
    (hnot : y ∉ Ideal.span {x}) :
    ¬ Ring.IsCyclicallyFPure A p := fun hcp ↦
  hnot ((@Ring.IsCyclicallyFPure.pow_mem_bracketPow_iff A _ p _ hcp (Ideal.span {x}) y).mp hp_mem)

private lemma not_isFPure_of_not_isCyclicallyFPure {A : Type*} [CommRing A] {p : ℕ}
    [Fact p.Prime] (h : ¬ Ring.IsCyclicallyFPure A p) :
    ¬ Ring.IsFPure A p := fun hfp ↦
  h (@Ring.IsFPure.isCyclicallyFPure A _ p _ hfp)

private lemma not_isFrobeniusSplit_of_not_isFPure {A : Type*} [CommRing A] {p : ℕ}
    [Fact p.Prime] (h : ¬ Ring.IsFPure A p) :
    ¬ Ring.IsFrobeniusSplit A p := fun hfs ↦
  h (@Ring.IsFrobeniusSplit.isFPure A _ p _ hfs)

/-! ### 1. Complete local cuspidal cubic `k⟦X₀, X₁⟧ / (X₁² - X₀³)` -/

namespace MvPowerSeries

section CompleteLocalCuspidal

private noncomputable def cuspidalParamFamily (k : Type*) [CommRing k] :
    Fin 2 → PowerSeries k :=
  ![(PowerSeries.X : PowerSeries k) ^ 2, (PowerSeries.X : PowerSeries k) ^ 3]

private lemma constantCoeff_cuspidalParamFamily_eq_zero {k : Type*} [CommRing k] (s : Fin 2) :
    constantCoeff (cuspidalParamFamily k s) = 0 := by
  fin_cases s
  · change PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries k) ^ 2) = 0; simp
  · change PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries k) ^ 3) = 0; simp

private lemma hasSubst_cuspidalParamFamily {k : Type*} [CommRing k] :
    HasSubst (cuspidalParamFamily k) :=
  hasSubst_of_constantCoeff_zero constantCoeff_cuspidalParamFamily_eq_zero

private noncomputable def cuspidalParamAlgHom (k : Type*) [CommRing k] :
    MvPowerSeries (Fin 2) k →ₐ[k] PowerSeries k :=
  substAlgHom hasSubst_cuspidalParamFamily

private lemma cuspidalParamAlgHom_X0 {k : Type*} [CommRing k] :
    cuspidalParamAlgHom k (MvPowerSeries.X 0) = (PowerSeries.X : PowerSeries k) ^ 2 := by
  simpa [cuspidalParamAlgHom, cuspidalParamFamily] using
    substAlgHom_X (R := k) (ha := hasSubst_cuspidalParamFamily (k := k)) (0 : Fin 2)

private lemma cuspidalParamAlgHom_X1 {k : Type*} [CommRing k] :
    cuspidalParamAlgHom k (MvPowerSeries.X 1) = (PowerSeries.X : PowerSeries k) ^ 3 := by
  simpa [cuspidalParamAlgHom, cuspidalParamFamily] using
    substAlgHom_X (R := k) (ha := hasSubst_cuspidalParamFamily (k := k)) (1 : Fin 2)

private lemma coeff_one_cuspidalParamAlgHom_eq_zero {k : Type*} [CommRing k]
    (F : MvPowerSeries (Fin 2) k) :
    PowerSeries.coeff 1 (cuspidalParamAlgHom k F) = 0 := by
  rw [cuspidalParamAlgHom, substAlgHom_apply, ← PowerSeries.coeff_coeToMvPowerSeries,
    coeff_subst hasSubst_cuspidalParamFamily, finsum_eq_zero_of_forall_eq_zero]
  intro d
  have hprod : (d.prod fun s e ↦ cuspidalParamFamily k s ^ e) =
      (PowerSeries.X : PowerSeries k) ^ (2 * d 0 + 3 * d 1) := by
    have hsupp : d.support ⊆ ({0, 1} : Finset (Fin 2)) := fun i _ ↦ by fin_cases i <;> simp
    rw [Finsupp.prod_of_support_subset d hsupp _ (fun _ _ ↦ pow_zero _),
      Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
    change ((PowerSeries.X : PowerSeries k) ^ 2) ^ d 0 *
        ((PowerSeries.X : PowerSeries k) ^ 3) ^ d 1 =
      (PowerSeries.X : PowerSeries k) ^ (2 * d 0 + 3 * d 1)
    rw [← pow_mul, ← pow_mul, ← pow_add]
  have hc0 : MvPowerSeries.coeff (Finsupp.single () 1)
      (d.prod fun s e ↦ cuspidalParamFamily k s ^ e) = 0 := by
    rw [hprod, PowerSeries.coeff_coeToMvPowerSeries, PowerSeries.coeff_X_pow,
      ite_eq_right (by omega : 1 ≠ 2 * d 0 + 3 * d 1)]
  rw [hc0, smul_zero]

private lemma span_cuspidalCubic_le_ker_cuspidalParamAlgHom {k : Type*} [CommRing k] :
    Ideal.span {(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) ^ 2 - MvPowerSeries.X 0 ^ 3} ≤
      RingHom.ker (cuspidalParamAlgHom k).toRingHom := by
  rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_sub, map_pow, map_pow, cuspidalParamAlgHom_X1, cuspidalParamAlgHom_X0]
  ring

private noncomputable def quotientCuspidalToPowerSeriesRingHom (k : Type*) [CommRing k] :
    (MvPowerSeries (Fin 2) k ⧸
      Ideal.span {(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) ^ 2 - MvPowerSeries.X 0 ^ 3}) →+*
    PowerSeries k :=
  Ideal.Quotient.lift _ (cuspidalParamAlgHom k).toRingHom
    span_cuspidalCubic_le_ker_cuspidalParamAlgHom

/-- Over any nontrivial commutative ring `k`, the complete local cuspidal cubic ring
`MvPowerSeries (Fin 2) k ⧸ Ideal.span {X 1 ^ 2 - X 0 ^ 3}` is `Nontrivial`. -/
scoped instance instNontrivialQuotientCuspidalCubic {k : Type*} [CommRing k] [Nontrivial k] :
    Nontrivial
      (MvPowerSeries (Fin 2) k ⧸
        Ideal.span
          {(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) ^ 2 - MvPowerSeries.X 0 ^ 3}) :=
  (quotientCuspidalToPowerSeriesRingHom k).domain_nontrivial

/-- Over any commutative ring `k` and prime `p`, the residue class `ŷ = mk _ (X 1)` in the complete
local cuspidal cubic ring satisfies `ŷ ^ p ∈ (Ideal.span {x̂}).bracketPow p` (`x̂ = mk _ (X 0)`). -/
theorem mk_X1_pow_mem_bracketPow_span_mk_X0_cuspidalCubic {k : Type*} [CommRing k] (p : ℕ)
    [hp : Fact p.Prime] :
    (Ideal.Quotient.mk
        (Ideal.span {(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) ^ 2 - MvPowerSeries.X 0 ^ 3})
        (MvPowerSeries.X 1)) ^ p ∈
      (Ideal.span
        {Ideal.Quotient.mk
          (Ideal.span {(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) ^ 2 - MvPowerSeries.X 0 ^ 3})
          (MvPowerSeries.X 0)}).bracketPow p :=
  Ideal.pow_mem_bracketPow_span_of_sq_eq_cube (quotient_cuspidal_rel (Ideal.subset_span rfl))
    hp.out.two_le

/-- Over any nontrivial commutative ring `k`, the residue class `ŷ = mk _ (X 1)` in the complete
local cuspidal cubic ring does not belong to `Ideal.span {mk _ (X 0)}`. -/
theorem mk_X1_notMem_span_mk_X0_cuspidalCubic {k : Type*} [CommRing k] [Nontrivial k] :
    Ideal.Quotient.mk
        (Ideal.span {(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) ^ 2 - MvPowerSeries.X 0 ^ 3})
        (MvPowerSeries.X 1) ∉
      Ideal.span
        {Ideal.Quotient.mk
          (Ideal.span {(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) ^ 2 - MvPowerSeries.X 0 ^ 3})
          (MvPowerSeries.X 0)} :=
  quotient_mk_notMem_span_singleton fun F hz ↦ by
    have h0 : cuspidalParamAlgHom k (MvPowerSeries.X 1 - MvPowerSeries.X 0 * F) = 0 :=
      span_cuspidalCubic_le_ker_cuspidalParamAlgHom hz
    rw [map_sub, map_mul, sub_eq_zero, cuspidalParamAlgHom_X1, cuspidalParamAlgHom_X0] at h0
    have hc3 := congrArg (PowerSeries.coeff 3) h0
    rw [PowerSeries.coeff_X_pow_self, show (3 : ℕ) = 1 + 2 from rfl,
      PowerSeries.coeff_X_pow_mul, coeff_one_cuspidalParamAlgHom_eq_zero] at hc3
    exact one_ne_zero hc3

/-- **Complete local cuspidal cubic is not cyclically `F`-pure**: over every nontrivial commutative
ring `k` and prime `p ≥ 2`, `k⟦X₀, X₁⟧ / (X₁² - X₀³)` is not cyclically `F`-pure at `p`. -/
theorem not_isCyclicallyFPure_quotient_cuspidalCubic {k : Type*} [CommRing k] [Nontrivial k]
    {p : ℕ} [Fact p.Prime] :
    ¬ Ring.IsCyclicallyFPure
      (MvPowerSeries (Fin 2) k ⧸
        Ideal.span
          {(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) ^ 2 - MvPowerSeries.X 0 ^ 3}) p :=
  not_isCyclicallyFPure_of_pow_mem_and_notMem
    (mk_X1_pow_mem_bracketPow_span_mk_X0_cuspidalCubic (k := k) p)
    (mk_X1_notMem_span_mk_X0_cuspidalCubic (k := k))

/-- **Complete local cuspidal cubic is not `F`-pure**: over every nontrivial commutative ring `k`
and prime `p ≥ 2`, `k⟦X₀, X₁⟧ / (X₁² - X₀³)` is not `F`-pure at `p`. -/
theorem not_isFPure_quotient_cuspidalCubic {k : Type*} [CommRing k] [Nontrivial k] {p : ℕ}
    [Fact p.Prime] :
    ¬ Ring.IsFPure
      (MvPowerSeries (Fin 2) k ⧸
        Ideal.span
          {(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) ^ 2 - MvPowerSeries.X 0 ^ 3}) p :=
  not_isFPure_of_not_isCyclicallyFPure not_isCyclicallyFPure_quotient_cuspidalCubic

/-- **Complete local cuspidal cubic is not Frobenius split**: over every nontrivial commutative ring
`k` and prime `p ≥ 2`, `k⟦X₀, X₁⟧ / (X₁² - X₀³)` is not Frobenius split at `p`. -/
theorem not_isFrobeniusSplit_quotient_cuspidalCubic {k : Type*} [CommRing k] [Nontrivial k] {p : ℕ}
    [Fact p.Prime] :
    ¬ Ring.IsFrobeniusSplit
      (MvPowerSeries (Fin 2) k ⧸
        Ideal.span
          {(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) ^ 2 - MvPowerSeries.X 0 ^ 3}) p :=
  not_isFrobeniusSplit_of_not_isFPure not_isFPure_quotient_cuspidalCubic

end CompleteLocalCuspidal

end MvPowerSeries

/-! ### 2. Localized cuspidal cubic `(k[X₀, X₁]_{(X₀, X₁)}) / (X₁² - X₀³)` -/

namespace MvPolynomial

section LocalizedCuspidal

private noncomputable def localizationOriginToMvPowerSeriesRingHom (k : Type*) [Field k] :
    Localization.AtPrime (idealOfVars (Fin 2) k) →+* MvPowerSeries (Fin 2) k :=
  IsLocalization.lift (M := (idealOfVars (Fin 2) k).primeCompl)
    (g := MvPolynomial.coeToMvPowerSeries.ringHom) fun s ↦ by
      rw [MvPowerSeries.isUnit_iff_constantCoeff]
      have hs : MvPolynomial.constantCoeff s.1 ≠ 0 := mem_idealOfVars_iff.not.mp s.2
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeff_coe,
        ← MvPolynomial.constantCoeff_eq]
      exact Ne.isUnit hs

private lemma localizationOriginToMvPowerSeriesRingHom_algebraMap {k : Type*} [Field k]
    (P : MvPolynomial (Fin 2) k) :
    localizationOriginToMvPowerSeriesRingHom k
      (algebraMap (MvPolynomial (Fin 2) k)
        (Localization.AtPrime (idealOfVars (Fin 2) k)) P) =
      MvPolynomial.coeToMvPowerSeries.ringHom P :=
  IsLocalization.lift_eq _ P

private lemma map_cuspidal_le_ker_localizationOrigin {k : Type*} [Field k] :
    (Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 - MvPolynomial.X 0 ^ 3}).map
        (algebraMap (MvPolynomial (Fin 2) k)
          (Localization.AtPrime (idealOfVars (Fin 2) k))) ≤
      RingHom.ker
        ((MvPowerSeries.cuspidalParamAlgHom k).toRingHom.comp
          (localizationOriginToMvPowerSeriesRingHom k)) := by
  rw [Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem]
  change MvPowerSeries.cuspidalParamAlgHom k
    (localizationOriginToMvPowerSeriesRingHom k
      (algebraMap _ _ ((MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 - MvPolynomial.X 0 ^ 3))) = 0
  rw [localizationOriginToMvPowerSeriesRingHom_algebraMap, map_sub, map_pow, map_pow,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coe_X, MvPolynomial.coe_X, map_sub, map_pow, map_pow,
    MvPowerSeries.cuspidalParamAlgHom_X1, MvPowerSeries.cuspidalParamAlgHom_X0]
  ring

private lemma localizationOrigin_sub_mul_notMem_map_cuspidal {k : Type*} [Field k]
    (w : Localization.AtPrime (idealOfVars (Fin 2) k)) :
    algebraMap (MvPolynomial (Fin 2) k) (Localization.AtPrime (idealOfVars (Fin 2) k))
        (MvPolynomial.X 1) -
      algebraMap (MvPolynomial (Fin 2) k) (Localization.AtPrime (idealOfVars (Fin 2) k))
        (MvPolynomial.X 0) * w ∉
      (Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 - MvPolynomial.X 0 ^ 3}).map
        (algebraMap (MvPolynomial (Fin 2) k)
          (Localization.AtPrime (idealOfVars (Fin 2) k))) := fun hz ↦ by
  have h0 : MvPowerSeries.cuspidalParamAlgHom k
      (localizationOriginToMvPowerSeriesRingHom k
        (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X 1) -
          algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X 0) * w)) = 0 :=
    map_cuspidal_le_ker_localizationOrigin hz
  rw [map_sub, map_mul, map_sub, map_mul, sub_eq_zero,
    localizationOriginToMvPowerSeriesRingHom_algebraMap,
    localizationOriginToMvPowerSeriesRingHom_algebraMap,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coe_X, MvPolynomial.coe_X, MvPowerSeries.cuspidalParamAlgHom_X1,
    MvPowerSeries.cuspidalParamAlgHom_X0] at h0
  have hc3 := congrArg (PowerSeries.coeff 3) h0
  rw [PowerSeries.coeff_X_pow_self, show (3 : ℕ) = 1 + 2 from rfl,
    PowerSeries.coeff_X_pow_mul, MvPowerSeries.coeff_one_cuspidalParamAlgHom_eq_zero] at hc3
  exact one_ne_zero hc3

private lemma localizationOrigin_cuspidal_mem_map {k : Type*} [Field k] :
    (algebraMap (MvPolynomial (Fin 2) k)
      (Localization.AtPrime (idealOfVars (Fin 2) k)) (MvPolynomial.X 1)) ^ 2 -
      (algebraMap (MvPolynomial (Fin 2) k)
        (Localization.AtPrime (idealOfVars (Fin 2) k)) (MvPolynomial.X 0)) ^ 3 ∈
      (Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 - MvPolynomial.X 0 ^ 3}).map
        (algebraMap (MvPolynomial (Fin 2) k)
          (Localization.AtPrime (idealOfVars (Fin 2) k))) := by
  rw [← map_pow, ← map_pow, ← map_sub]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)

/-- Over any field `k` and prime `p`, the residue class of `X 1` in the localized cuspidal cubic
ring at `idealOfVars (Fin 2) k` has its `p`-th power in `(Ideal.span {mk _ (X 0)}).bracketPow p`. -/
theorem mk_X1_pow_mem_bracketPow_span_mk_X0_localizationOrigin_cuspidalCubic {k : Type*}
    [Field k] (p : ℕ) [hp : Fact p.Prime] :
    (Ideal.Quotient.mk
        ((Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 - MvPolynomial.X 0 ^ 3}).map
          (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.AtPrime (idealOfVars (Fin 2) k))))
        (algebraMap (MvPolynomial (Fin 2) k)
          (Localization.AtPrime (idealOfVars (Fin 2) k)) (MvPolynomial.X 1))) ^ p ∈
      (Ideal.span
        {Ideal.Quotient.mk
          ((Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 - MvPolynomial.X 0 ^ 3}).map
            (algebraMap (MvPolynomial (Fin 2) k)
              (Localization.AtPrime (idealOfVars (Fin 2) k))))
          (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.AtPrime (idealOfVars (Fin 2) k)) (MvPolynomial.X 0))}).bracketPow p :=
  Ideal.pow_mem_bracketPow_span_of_sq_eq_cube
    (quotient_cuspidal_rel localizationOrigin_cuspidal_mem_map) hp.out.two_le

/-- Over any field `k`, the residue class of `X 1` in the localized cuspidal cubic ring at
`idealOfVars (Fin 2) k` does not belong to `Ideal.span {mk _ (X 0)}`. -/
theorem mk_X1_notMem_span_mk_X0_localizationOrigin_cuspidalCubic {k : Type*} [Field k] :
    Ideal.Quotient.mk
        ((Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 - MvPolynomial.X 0 ^ 3}).map
          (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.AtPrime (idealOfVars (Fin 2) k))))
        (algebraMap (MvPolynomial (Fin 2) k)
          (Localization.AtPrime (idealOfVars (Fin 2) k)) (MvPolynomial.X 1)) ∉
      Ideal.span
        {Ideal.Quotient.mk
          ((Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 - MvPolynomial.X 0 ^ 3}).map
            (algebraMap (MvPolynomial (Fin 2) k)
              (Localization.AtPrime (idealOfVars (Fin 2) k))))
          (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.AtPrime (idealOfVars (Fin 2) k)) (MvPolynomial.X 0))} :=
  quotient_mk_notMem_span_singleton localizationOrigin_sub_mul_notMem_map_cuspidal

/-- **Localized cuspidal cubic at the origin is not cyclically `F`-pure**: over any field `k` and
prime `p` (with no characteristic or perfection hypothesis on `k`), the local ring at
`idealOfVars (Fin 2) k` of `X 1 ^ 2 - X 0 ^ 3` is not cyclically `F`-pure at `p`. -/
theorem not_isCyclicallyFPure_localizationOrigin_cuspidalCubic {k : Type*} [Field k] {p : ℕ}
    [Fact p.Prime] :
    ¬ Ring.IsCyclicallyFPure
      (Localization.AtPrime (idealOfVars (Fin 2) k) ⧸
        (Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 - MvPolynomial.X 0 ^ 3}).map
          (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.AtPrime (idealOfVars (Fin 2) k)))) p :=
  not_isCyclicallyFPure_of_pow_mem_and_notMem
    (mk_X1_pow_mem_bracketPow_span_mk_X0_localizationOrigin_cuspidalCubic (k := k) p)
    (mk_X1_notMem_span_mk_X0_localizationOrigin_cuspidalCubic (k := k))

/-- **Localized cuspidal cubic at the origin is not `F`-pure**: over any field `k` and prime `p`
(with no characteristic or perfection hypothesis on `k`), the local ring at `idealOfVars (Fin 2) k`
of `X 1 ^ 2 - X 0 ^ 3` is not `F`-pure at `p`. -/
theorem not_isFPure_localizationOrigin_cuspidalCubic {k : Type*} [Field k] {p : ℕ}
    [Fact p.Prime] :
    ¬ Ring.IsFPure
      (Localization.AtPrime (idealOfVars (Fin 2) k) ⧸
        (Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 - MvPolynomial.X 0 ^ 3}).map
          (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.AtPrime (idealOfVars (Fin 2) k)))) p :=
  not_isFPure_of_not_isCyclicallyFPure not_isCyclicallyFPure_localizationOrigin_cuspidalCubic

/-- **Localized cuspidal cubic at the origin is not Frobenius split over any field**: over any field
`k` and prime `p` (dropping `[CharP k p]` and `[PerfectRing k p]`), the local ring at
`idealOfVars (Fin 2) k` of `X 1 ^ 2 - X 0 ^ 3` is not Frobenius split at `p`. -/
theorem not_isFrobeniusSplit_localizationOrigin_cuspidalCubic_of_field {k : Type*} [Field k]
    {p : ℕ} [Fact p.Prime] :
    ¬ Ring.IsFrobeniusSplit
      (Localization.AtPrime (idealOfVars (Fin 2) k) ⧸
        (Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 2 - MvPolynomial.X 0 ^ 3}).map
          (algebraMap (MvPolynomial (Fin 2) k)
            (Localization.AtPrime (idealOfVars (Fin 2) k)))) p :=
  not_isFrobeniusSplit_of_not_isFPure not_isFPure_localizationOrigin_cuspidalCubic

end LocalizedCuspidal

end MvPolynomial
