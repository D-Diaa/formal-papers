/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.RatFunc.Defs
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.DualNumber
public import PaperLib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import PaperLib.AlgebraicGeometry.Morphisms.Projective
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Desingularization
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Embedded.IdealPrincipalization
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Excellence
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfaceGlue
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Witnesses
public import TauCeti.AlgebraicGeometry.Noetherian

import Mathlib.Algebra.Polynomial.SpecificDegree
import PaperLib.AlgebraicGeometry.RegularLocus.Smooth
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CompletionDerivation
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.FunctorialHironaka
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.ProjectiveConsequences
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.RegularSurfaceLog
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfaceOracle
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfacePrincipalization
import TauCeti.AlgebraicGeometry.IdealSheaf.Extension
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus
import TauCeti.RingTheory.LocalRing.ResidueField.Fiber

/-!
# Functorial Resolution of Singularities in Characteristic Zero

Automatic excellence (`dim ≤ 2`), exact étale base-change stability of strong resolutions,
embedded log-resolution of effective Cartier divisors, canonical smooth-functorial and
group-equivariant resolution of reduced quasi-projective curves (`dim ≤ 1`) via
`reducedNormalization`, and projective strong resolution of reduced quasi-projective surfaces
(`dim ≤ 2`) with exact étale pullback stability (Hironaka 1964; EGA IV₂ 1965; Lipman 1978;
Matsumura 1980; Bierstone--Milman 1997; Kollár 2007).
-/

public section

universe u v

open CategoryTheory CategoryTheory.Limits IsLocalRing TopologicalSpace
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence
open scoped Polynomial TensorProduct

namespace PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Embedded

/-! ### 1. Automatic Excellence of Finite-Type Characteristic-Zero Varieties (`dim ≤ 2`) -/

/-- Over a perfect field `k`, every regular Noetherian `k`-algebra `B` is geometrically regular. -/
theorem geometricallyRegular_of_perfectField_isRegularRing {k : Type u} {B : Type u}
    [Field k] [PerfectField k] [CommRing B] [Algebra k B] [IsRegularRing B] :
    GeometricallyRegular k B where
  isNoetherianRing := inferInstance
  isRegularRing_tensorProduct L _ _ _ _ := by
    have : Algebra.IsAlgebraic k L := .of_finite k L
    have : Algebra.IsSeparable k L := inferInstance
    let e : k ≃ₐ[k] L := AlgEquiv.ofBijective (Algebra.ofId k L)
      (IsPurelyInseparable.bijective_algebraMap_of_isSeparable k L)
    exact .of_ringEquiv ((Algebra.TensorProduct.congr e.symm AlgEquiv.refl).trans
      (Algebra.TensorProduct.lid k B)).symm.toRingEquiv

private lemma isRadical_map_localization_prime {A : Type u} [CommRing A] {q J : Ideal A}
    [q.IsPrime] (hJ : J.IsRadical) : (J.map (algebraMap A (Localization.AtPrime q))).IsRadical := by
  let S := Localization.AtPrime q; let ι := algebraMap A S; intro x ⟨n, hn⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [pow_zero] at hn; rw [Ideal.eq_top_of_isUnit_mem _ hn isUnit_one]; trivial
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj q.primeCompl x
  rw [IsLocalization.eq_mk'_iff_mul_eq.mpr hs, ← IsLocalization.mk'_pow,
    IsLocalization.mem_map_algebraMap_iff q.primeCompl S] at hn
  obtain ⟨⟨⟨j, hj⟩, t⟩, hjt⟩ := hn
  obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists q.primeCompl S).mp (show ι (t.1 * a ^ n) =
    ι (s.1 ^ n * j) by
      have h2 := congrArg (· * ι (s.1 ^ n)) hjt
      rwa [show IsLocalization.mk' S (a ^ n) (s ^ n) * ι t.1 * ι (s.1 ^ n) = ι (t.1 * a ^ n) by
        rw [mul_right_comm, show ι (s.1 ^ n) = ι ((s ^ n : q.primeCompl) : A) from rfl,
          IsLocalization.mk'_spec, ← map_mul, mul_comm], ← map_mul, mul_comm j] at h2)
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos) with ⟨m, rfl⟩
  have hpow : (u.1 * t.1 * a) ^ (m + 1) ∈ J := by
    rw [show (u.1 * t.1 * a) ^ (m + 1) = (u.1 ^ m * t.1 ^ m) * (u.1 * (t.1 * a ^ (m + 1))) by
      ring, hu]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hj))
  rw [IsLocalization.eq_mk'_iff_mul_eq.mpr hs,
    show IsLocalization.mk' S a s = IsLocalization.mk' S (u.1 * t.1 * a) (u * t * s) by
      rw [IsLocalization.mk'_eq_iff_eq]; simp [mul_left_comm, mul_comm],
    IsLocalization.mem_map_algebraMap_iff q.primeCompl S]
  exact ⟨⟨⟨u.1 * t.1 * a, hJ ⟨m + 1, hpow⟩⟩, u * t * s⟩, IsLocalization.mk'_spec _ _ _⟩

private lemma isRadical_map_adicCompletion_of_isN1_dim_one {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (q : Ideal A) [q.IsPrime] [TauCeti.Ring.IsN1 (A ⧸ q)]
    (hdim : ringKrullDim (A ⧸ q) = 1) :
    (q.map (algebraMap A (AdicCompletion (maximalIdeal A) A))).IsRadical := by
  have : Nontrivial (A ⧸ q) := Ideal.Quotient.nontrivial_iff.mpr Ideal.IsPrime.ne_top'
  have : IsLocalRing (A ⧸ q) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
  let I := maximalIdeal A; let Ahat := AdicCompletion I A
  let π : A →+* A ⧸ q := Ideal.Quotient.mk q; let mQ := maximalIdeal (A ⧸ q)
  have hmax_q : mQ = I.map π :=
    (IsLocalRing.map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective).symm
  have hle_max : I ≤ mQ.comap (RingHom.toIntAlgHom π) := fun a ha ↦
    hmax_q.symm ▸ Ideal.mem_map_of_mem π ha
  let φ : Ahat →+* AdicCompletion mQ (A ⧸ q) :=
    (AdicCompletion.mapₐ (R := ℤ) (I := I) (I' := mQ) (RingHom.toIntAlgHom π) hle_max).toRingHom
  have hred_hat := isReduced_adicCompletion_of_isN1_dim_one (D := A ⧸ q) hdim
  have hker : RingHom.ker φ = q.map (algebraMap A Ahat) := le_antisymm (fun x hx ↦ by
    have hmap_zero : AdicCompletion.map I (Submodule.mkQ q) x = 0 := AdicCompletion.ext fun n ↦ by
      have hev : AdicCompletion.evalₐ mQ n (φ x) = 0 := by rw [RingHom.mem_ker.mp hx, map_zero]
      dsimp only [φ] at hev
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AdicCompletion.evalₐ_mapₐ] at hev
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
      rw [← hr, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem, hmax_q,
        ← Ideal.map_pow] at hev
      have hxval : x.val n = Submodule.Quotient.mk r := by
        have hq := AdicCompletion.factor_evalₐ_eq_eval (I := I) (n := n) x
          (le_of_eq (Ideal.mul_top (I ^ n)).symm)
        change AdicCompletion.eval I A n x = Submodule.Quotient.mk r; rw [← hq, ← hr]; rfl
      change ((AdicCompletion.map I (Submodule.mkQ q)) x).val n = 0
      rw [AdicCompletion.map_val_apply, hxval]; exact (Submodule.Quotient.mk_eq_zero _).mpr (by
        change π r ∈ I ^ n • (⊤ : Submodule A (A ⧸ q)); rwa [Ideal.smul_top_eq_map])
    have htmul_zero : (Submodule.mkQ q).lTensor Ahat (x ⊗ₜ[A] (1 : A)) = 0 := by
      apply (AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian I (A ⧸ q)).1
      rw [map_zero]; have h1 := LinearMap.congr_fun
        (AdicCompletion.ofTensorProduct_naturality I (Submodule.mkQ q)) (x ⊗ₜ[A] (1 : A))
      simp only [LinearMap.comp_apply, AdicCompletion.ofTensorProduct_tmul] at h1
      have h2 : AdicCompletion.map I (Submodule.mkQ q) (x • AdicCompletion.of I A 1) = 0 := by
        have hof1 : AdicCompletion.of I A (1 : A) = 1 := rfl
        rw [hof1, smul_eq_mul, mul_one]; exact hmap_zero
      exact h1.symm.trans h2
    obtain ⟨t, ht⟩ := (lTensor_exact Ahat (LinearMap.exact_subtype_mkQ q)
      (Submodule.mkQ_surjective q) _).mp htmul_zero
    rw [← (by simp : TensorProduct.rid A Ahat (x ⊗ₜ[A] (1 : A)) = x), ← ht]
    refine TensorProduct.inductionOn (motive := fun z ↦
      TensorProduct.rid A Ahat (q.subtype.lTensor Ahat z) ∈ q.map (algebraMap A Ahat)) t
      (fun y a ↦ by
        simp only [LinearMap.lTensor_tmul, Submodule.coe_subtype, TensorProduct.rid_tmul,
          Algebra.smul_def, mul_comm]; exact Ideal.mul_mem_left _ y (Ideal.mem_map_of_mem _ a.2))
      (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add]; exact Ideal.add_mem _ h₁ h₂))
    (Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by
      change AdicCompletion.mapₐ (R := ℤ) (I := I) (I' := mQ) (RingHom.toIntAlgHom π) hle_max
        (AdicCompletion.of I A a) = 0
      rw [AdicCompletion.mapₐ_of]; change AdicCompletion.of mQ (A ⧸ q) (π a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero])
  rw [Ideal.isRadical_iff_quotient_reduced]
  refine isReduced_of_injective (Ideal.Quotient.lift (q.map (algebraMap A Ahat)) φ
    fun a ha ↦ RingHom.mem_ker.mp (hker ▸ ha)) ((injective_iff_map_eq_zero _).mpr fun a ha ↦ ?_)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker ▸ RingHom.mem_ker.mp ha)

private lemma isRegularLocalRing_of_field_quotient {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {J : Ideal R} (hJ : J = maximalIdeal R) : IsRegularLocalRing (R ⧸ J) := by
  have : J.IsMaximal := hJ ▸ maximalIdeal.isMaximal R; let : Field (R ⧸ J) := Ideal.Quotient.field J
  exact (isRegularLocalRing_iff _).mpr
    (by rw [IsLocalRing.maximalIdeal_eq_bot, Submodule.spanFinrank_bot,
      ringKrullDim_eq_zero_of_field]; rfl)

/-- Polynomial rings in at most two variables over a characteristic-zero field are G-rings. -/
theorem isGRing_mvPolynomial_charZero_of_card_le_two (k : Type u) [Field k] [CharZero k]
    (s : ℕ) (hs : s ≤ 2) : IsGRing (MvPolynomial (Fin s) k) where
  isNoetherianRing := inferInstance
  regularAlgebraMap_adicCompletion p _ := by
    let P := MvPolynomial (Fin s) k
    have : IsRegularRing P := TauCeti.IsRegularRing.of_smooth (R := k)
    let A := Localization.AtPrime p; let mA := maximalIdeal A
    let Ahat := AdicCompletion mA A; let mH := maximalIdeal Ahat; let ι := algebraMap A Ahat
    have : IsRegularLocalRing A := inferInstance; have : IsRegularLocalRing Ahat := inferInstance
    have : IsDomain A := inferInstance; have : IsDomain Ahat := inferInstance
    have hdimA : ringKrullDim A ≤ 2 := (ringKrullDim_localization_le p.primeCompl A).trans (by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
      exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hs))
    have : TauCeti.Ring.IsNagata P := TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType k P
    have : TauCeti.Ring.IsNagata A := TauCeti.Ring.IsNagata.of_isLocalization p.primeCompl A
    refine ⟨inferInstance, fun q _ ↦ ?_⟩
    let : Algebra k q.ResidueField :=
      ((algebraMap A q.ResidueField).comp (algebraMap k A)).toAlgebra
    have : CharZero q.ResidueField := charZero_of_injective_algebraMap (algebraMap k _).injective
    suffices IsRegularRing (q.Fiber Ahat) from geometricallyRegular_of_perfectField_isRegularRing
    refine isRegularRing_iff.mpr fun Q _ ↦ ?_
    let qHat : Ideal Ahat := Q.comap (Algebra.TensorProduct.includeRight : Ahat →ₐ[A] q.Fiber Ahat)
    have : qHat.IsPrime := Ideal.IsPrime.comap _; let S := Localization.AtPrime qHat
    suffices IsRegularLocalRing (S ⧸ (q.map ι).map (algebraMap Ahat S)) from
      IsRegularLocalRing.of_ringEquiv (Ideal.Fiber.algEquivAux₂ q Q).toRingEquiv.symm
    have hq_le_qHat : q ≤ qHat.comap ι := fun a ha ↦ by
      have h2 := Ideal.Fiber.map_le_maximalIdeal q Q (Ideal.mem_map_of_mem _ ha)
      rwa [IsScalarTower.algebraMap_apply A Ahat S,
        IsLocalization.AtPrime.to_map_mem_maximal_iff S qHat] at h2
    have hqHat_over : qHat.comap ι = q := le_antisymm (fun a ha ↦ by
      by_contra ha_not
      have hu : IsUnit (algebraMap A q.ResidueField a) := by
        rw [IsScalarTower.algebraMap_apply A (Localization.AtPrime q) q.ResidueField]
        exact (IsLocalization.map_units (Localization.AtPrime q)
          (⟨a, ha_not⟩ : q.primeCompl)).map (algebraMap (Localization.AtPrime q) q.ResidueField)
      have hmemQ : algebraMap A (q.Fiber Ahat) a ∈ Q := by
        rw [← (Algebra.TensorProduct.includeRight : Ahat →ₐ[A] q.Fiber Ahat).commutes a]; exact ha
      exact Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem Q hmemQ
        (hu.map (Algebra.TensorProduct.includeLeft : q.ResidueField →ₐ[A] q.Fiber Ahat).toRingHom)))
      hq_le_qHat
    by_cases hbot : q = ⊥
    · have : IsRegularLocalRing S := inferInstance
      exact IsRegularLocalRing.of_ringEquiv ((RingEquiv.quotientBot _).symm.trans
        (Ideal.quotEquivOfEq (by rw [hbot, Ideal.map_bot, Ideal.map_bot])))
    · by_cases hmax : q = mA
      · have hmax_hat : mH = mA.map ι := AdicCompletion.maximalIdeal_eq_map
        have hqHat_max : qHat = mH := IsLocalRing.eq_maximalIdeal
          ((maximalIdeal.isMaximal Ahat).eq_of_le Ideal.IsPrime.ne_top' (hmax_hat ▸
            Ideal.map_le_iff_le_comap.mpr fun x hx ↦ hq_le_qHat (hmax.symm ▸ hx)) ▸
            maximalIdeal.isMaximal Ahat)
        exact isRegularLocalRing_of_field_quotient
          (by rw [hmax, ← hmax_hat, ← hqHat_max, Localization.AtPrime.map_eq_maximalIdeal])
      · have hq_lt_max : q < mA :=
          lt_of_le_of_ne (IsLocalRing.le_maximalIdeal Ideal.IsPrime.ne_top') hmax
        have hq_ht_ge : (1 : ℕ∞) ≤ q.height := by
          simpa using Ideal.height_add_one_le_of_lt_of_isPrime
            (lt_of_le_of_ne bot_le (Ne.symm hbot))
        have hdim_quot : ringKrullDim (A ⧸ q) = 1 := le_antisymm (by
          have h2 := (Ideal.height_add_ringKrullDim_quotient_le q).trans hdimA
          cases hd : ringKrullDim (A ⧸ q) with
          | bot => exact bot_le
          | coe d =>
            rw [hd, ← WithBot.coe_add] at h2; have h1' : (1 : ℕ∞) + d ≤ 2 :=
              (add_le_add hq_ht_ge le_rfl).trans (WithBot.coe_le_coe.mp h2)
            cases d with
            | top => simp at h1'
            | coe n =>
              have hn : 1 + n ≤ 2 := Nat.cast_le.mp (by simpa using h1')
              exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))) (by
          let mQ : PrimeSpectrum (A ⧸ q) := ⟨mA.map (Ideal.Quotient.mk q),
            Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
              (by rw [Ideal.mk_ker]; exact hq_lt_max.le)⟩
          exact Order.LTSeries.length_le_krullDim ⟨1, ![⊥, mQ], fun i ↦ by
            fin_cases i; change (⊥ : Ideal (A ⧸ q)) < mA.map (Ideal.Quotient.mk q)
            rw [bot_lt_iff_ne_bot]; intro hzero
            obtain ⟨m, hm, hmq⟩ := Set.exists_of_ssubset hq_lt_max
            exact hmq (Ideal.Quotient.eq_zero_iff_mem.mp
              (Ideal.mem_bot.mp (hzero ▸ Ideal.mem_map_of_mem _ hm)))⟩)
        have : TauCeti.Ring.IsN1 (A ⧸ q) :=
          ⟨TauCeti.Ring.IsJapanese.finite_integralClosure_fractionRing (FractionRing (A ⧸ q))⟩
        have hrad := isRadical_map_adicCompletion_of_isN1_dim_one q hdim_quot
        have hqHat_ht_le : qHat.height ≤ 1 := by
          have hsum : qHat.height + 1 ≤ 2 := (Ideal.height_add_one_le_of_lt_of_isPrime
            (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal Ideal.IsPrime.ne_top') fun heq ↦
              hmax (by rw [← hqHat_over, heq, IsLocalRing.maximalIdeal_comap ι]))).trans
            (WithBot.coe_le_coe.mp (Ideal.height_le_ringKrullDim_of_isPrime.trans
              (by rw [TauCeti.AdicCompletion.ringKrullDim_eq]; exact hdimA)))
          cases hh : qHat.height with
          | top => rw [hh] at hsum; simp at hsum
          | coe m =>
            rw [hh] at hsum; have hm : m + 1 ≤ 2 := Nat.cast_le.mp (by simpa using hsum)
            exact Nat.cast_le.mpr (by omega)
        refine isRegularLocalRing_of_field_quotient ?_
        have hJq_rad := isRadical_map_localization_prime (q := qHat) hrad
        have hq_map : qHat.map (algebraMap Ahat S) = maximalIdeal S :=
          Localization.AtPrime.map_eq_maximalIdeal
        rw [← hJq_rad.radical, Ideal.radical_eq_sInf]
        refine le_antisymm (sInf_le ⟨by
          rw [← hq_map]; exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr hq_le_qHat),
          (maximalIdeal.isMaximal _).isPrime⟩) (le_sInf fun P' ⟨hJqP', hP'⟩ ↦ ?_)
        have : P'.IsPrime := hP'; let r' : Ideal Ahat := P'.comap (algebraMap Ahat S)
        have : r'.IsPrime := Ideal.IsPrime.comap _; have hr'_le : r' ≤ qHat := fun x hx ↦ by
          by_contra hnot; exact hP'.ne_top (Ideal.eq_top_of_isUnit_mem P' hx
            (IsLocalization.map_units S (⟨x, hnot⟩ : qHat.primeCompl)))
        have : Algebra.HasGoingDown A Ahat := Algebra.HasGoingDown.of_flat
        have hgd : (r'.comap ι).height ≤ r'.height := by
          rw [PrimeSpectrum.height_eq_orderHeight ⟨r'.comap ι, inferInstance⟩,
            PrimeSpectrum.height_eq_orderHeight ⟨r', inferInstance⟩, Order.height_eq_iSup_last_eq]
          refine iSup₂_le fun l hl ↦ ?_; have : r'.LiesOver l.last.asIdeal := ⟨by rw [hl]⟩
          obtain ⟨L, hlen, hlast, _⟩ := Ideal.exists_ltSeries_of_hasGoingDown l r'
          rw [← hlen]; exact Order.length_le_height (by rw [hlast])
        have hq_le_r' : q ≤ r'.comap ι := fun a ha ↦
          hJqP' (Ideal.mem_map_of_mem (algebraMap Ahat S) (Ideal.mem_map_of_mem ι ha))
        have hr'_ht_ge : (1 : ℕ∞) ≤ r'.height :=
          hq_ht_ge.trans ((Ideal.height_mono hq_le_r').trans hgd)
        have hr'_eq : r' = qHat := by
          by_contra hne
          exact absurd (((add_le_add hr'_ht_ge le_rfl).trans
            (Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hr'_le hne))).trans
            hqHat_ht_le) (by decide)
        rw [← hq_map, Ideal.map_le_iff_le_comap]; exact hr'_eq.ge

/-- Every polynomial ring `MvPolynomial (Fin s) k` (`s ≤ 2`, `CharZero k`) is excellent. -/
theorem isExcellentRing_mvPolynomial_charZero_of_card_le_two (k : Type u) [Field k] [CharZero k]
    (s : ℕ) (hs : s ≤ 2) : IsExcellentRing (MvPolynomial (Fin s) k) := by
  have : IsExcellentRing k := IsExcellentRing.of_charZero_field k
  have : IsGRing (MvPolynomial (Fin s) k) := isGRing_mvPolynomial_charZero_of_card_le_two k s hs
  exact (isExcellentRing_iff _).mpr ⟨inferInstance, inferInstance, inferInstance,
    IsJ2.of_finiteType (R := k)⟩

/-- Every finitely generated algebra `R` (`dim R ≤ 2`) over a char-zero field is excellent. -/
theorem isExcellentRing_of_finiteType_charZero_dim_le_two (k : Type u) [Field k] [CharZero k]
    (R : Type u) [CommRing R] [Algebra k R] [Algebra.FiniteType k R] (hdim : ringKrullDim R ≤ 2) :
    IsExcellentRing R := by
  by_cases hsub : Subsingleton R
  · have : IsExcellentRing k := IsExcellentRing.of_charZero_field k
    have : IsUniversallyCatenary R := IsUniversallyCatenary.of_essFiniteType (R := k)
    have : IsGRing R := ⟨inferInstance, fun p hp ↦ (hp.ne_top (Subsingleton.elim p ⊤)).elim⟩
    exact (isExcellentRing_iff R).mpr ⟨inferInstance, inferInstance, inferInstance,
      IsJ2.of_finiteType (R := k)⟩
  · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k R
    let : Algebra (MvPolynomial (Fin s) k) R := g.toRingHom.toAlgebra
    have : Module.Finite (MvPolynomial (Fin s) k) R := RingHom.finite_algebraMap.mp hfin
    have hs : s ≤ 2 := Nat.cast_le.mp (WithBot.coe_le_coe.mp (by
      rwa [show ringKrullDim R = s by
        simpa using TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial
          g.toRingHom hinj hfin.to_isIntegral] at hdim))
    have : IsExcellentRing (MvPolynomial (Fin s) k) :=
      isExcellentRing_mvPolynomial_charZero_of_card_le_two k s hs
    exact IsExcellentRing.of_finite (R := MvPolynomial (Fin s) k)

/-- Every scheme `X` locally of finite type over a characteristic-zero field `k` with
`topologicalKrullDim X ≤ 2` is an excellent scheme. -/
theorem isExcellentScheme_of_locallyOfFiniteType_charZero_dim_le_two (k : Type u) [Field k]
    [CharZero k] (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (hdim : topologicalKrullDim X ≤ 2) :
    IsExcellentScheme X := (isExcellentScheme_iff X).mpr fun U ↦ by
  let : Algebra k Γ(X, U) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appLE ⊤ U.1 le_top).hom.toAlgebra
  have : Algebra.FiniteType k Γ(X, U) := RingHom.finiteType_algebraMap.mp (RingHom.FiniteType.comp
    (HasRingHomProperty.appLE @LocallyOfFiniteType (X ↘ Spec (.of k)) inferInstance
      ⟨⊤, isAffineOpen_top (Spec (.of k))⟩ U le_top)
    (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2))
  exact isExcellentRing_of_finiteType_charZero_dim_le_two k Γ(X, U)
    (((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, U)).symm.trans
      (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso
        U.2.isoSpec)).isHomeomorph.topologicalKrullDim_eq.symm).le.trans
      (U.1.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hdim))

/-! ### 2. Strong-Resolution Functoriality, Lift Uniqueness, and Étale Base Change -/

/-- Over a characteristic-zero field `k`, any strong resolution `π : Y ⟶ X` of a
locally-of-finite-type `k`-scheme has smooth source and restricts to an isomorphism over
`smoothLocus`. -/
theorem smooth_of_isStrongResolution_charZero (k : Type u) [Field k] [CharZero k]
    {Y X : Scheme.{u}} [Scheme.Over Y (Spec (.of k))] [Scheme.Over X (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (π : Y ⟶ X) [π.IsOver (Spec (.of k))]
    [IsStrongResolution π] :
    Smooth (Y ↘ Spec (.of k)) ∧ IsIso (π ∣_ (X ↘ Spec (.of k)).smoothLocus) := by
  have : IsRegular Y := IsDesingularization.isRegular_source (f := π)
  have : LocallyOfFiniteType (Y ↘ Spec (.of k)) := by
    rw [← CategoryTheory.comp_over π (Spec (.of k))]
    exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  exact ⟨smooth_of_isRegular_locallyOfFiniteType_charZero k (Y ↘ Spec (.of k)),
    IsStrongResolution.isIso_morphismRestrict_of_subset_regularLocus _ (by
      rw [Scheme.Hom.smoothLocus_eq_regularLocus_of_perfectField (X ↘ Spec (.of k))])⟩

/-- **Uniqueness of lifts over the smooth locus**: over any field `k`, any two lifts
`h₁, h₂ : Z ⟶ Y` along a strong resolution `π : Y ⟶ X` of a morphism `g : Z ⟶ X` from a reduced
scheme with dense preimage of `smoothLocus` coincide. -/
theorem strongResolution_lift_unique (k : Type u) [Field k]
    {Y X Z : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (π : Y ⟶ X)
    [IsStrongResolution π] [IsReduced Z] {g : Z ⟶ X}
    (hdense : Dense (g ⁻¹' ((X ↘ Spec (.of k)).smoothLocus : Set X)))
    {h₁ h₂ : Z ⟶ Y} (hh₁ : h₁ ≫ π = g) (hh₂ : h₂ ≫ π = g) : h₁ = h₂ := by
  let U : X.Opens := (X ↘ Spec (.of k)).smoothLocus
  have : IsRegular (Spec (.of k)) := isRegular_Spec (.of k)
  have : IsRegular U.toScheme := IsRegular.of_smooth (U.ι ≫ (X ↘ Spec (.of k)))
  have hU_reg : (U : Set X) ⊆ X.regularLocus := fun x hx ↦
    have _ := IsRegular.isRegularLocalRing_stalk (X := U.toScheme) ⟨x, hx⟩
    IsRegularLocalRing.of_ringEquiv (U.stalkIso ⟨x, hx⟩).commRingCatIsoToRingEquiv
  have : IsIso (π ∣_ U) :=
    IsStrongResolution.isIso_morphismRestrict_of_subset_regularLocus U hU_reg
  let V : Z.Opens := g ⁻¹ᵁ U
  have : IsDominant V.ι := ⟨by rw [DenseRange, Scheme.Opens.range_ι]; exact hdense⟩
  have hV_eq : V.ι ≫ h₁ = V.ι ≫ h₂ := by
    have hres (h : Z ⟶ Y) (hh : h ≫ π = g) :
        ∃ hle : V ≤ h ⁻¹ᵁ (π ⁻¹ᵁ U), h.resLE (π ⁻¹ᵁ U) V hle ≫ (π ∣_ U) = g.resLE U V le_rfl :=
      ⟨fun z hz ↦ by
        change π (h z) ∈ U
        rwa [show π (h z) = g z from congrArg (fun f : Z ⟶ X ↦ f z) hh],
       by rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι,
         Scheme.Hom.resLE_comp_ι_assoc, Scheme.Hom.resLE_comp_ι, hh]⟩
    obtain ⟨hle₁, hr₁⟩ := hres h₁ hh₁; obtain ⟨hle₂, hr₂⟩ := hres h₂ hh₂
    have heq := (cancel_mono (π ∣_ U)).mp (hr₁.trans hr₂.symm)
    rw [← Scheme.Hom.resLE_comp_ι h₁ hle₁, heq, Scheme.Hom.resLE_comp_ι h₂ hle₂]
  exact ext_of_isDominant_of_isSeparated π (by rw [hh₁, hh₂]) V.ι hV_eq

private lemma sum_toCotangent_eq_zero_iff {R : Type u} [CommRing R] [IsLocalRing R]
    {ι : Type*} (s : Finset ι) (c t : ι → R) (ht : ∀ i, t i ∈ maximalIdeal R) :
    (∑ i ∈ s, Ideal.Quotient.mk (maximalIdeal R) (c i) •
      toCotangentSpace R ⟨t i, ht i⟩ = 0) ↔ ∑ i ∈ s, c i * t i ∈ maximalIdeal R ^ 2 := by
  have hrew : ∑ i ∈ s, Ideal.Quotient.mk (maximalIdeal R) (c i) •
      (maximalIdeal R).toCotangent ⟨t i, ht i⟩ = (maximalIdeal R).toCotangent
        ⟨∑ i ∈ s, c i * t i, sum_mem fun i _ ↦ Ideal.mul_mem_left _ _ (ht i)⟩ := by
    rw [Finset.sum_congr rfl fun i _ ↦ (by
      rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul, ← map_smul]; rfl :
        Ideal.Quotient.mk (maximalIdeal R) (c i) • (maximalIdeal R).toCotangent ⟨t i, ht i⟩ =
          (maximalIdeal R).toCotangent ⟨c i * t i, Ideal.mul_mem_left _ _ (ht i)⟩), ← map_sum]
    congr 1; exact Subtype.ext (by simp)
  exact (congrArg (· = 0) hrew).to_iff.trans (Ideal.toCotangent_eq_zero (maximalIdeal R) _)

/-- Pulling back a regular normal crossings divisor along an étale morphism preserves RNC. -/
theorem isRegularNormalCrossings_comap_of_etale {U X : Scheme.{u}} (φ : U ⟶ X) [Etale φ]
    {D : X.IdealSheafData} (hD : D.IsRegularNormalCrossings) :
    (D.comap φ).IsRegularNormalCrossings := by
  classical
  have : IsRegular X := hD.isRegular; have : IsRegular U := IsRegular.of_smooth φ
  have hred : IsReduced (D.comap φ).subscheme := by
    have : IsReduced D.subscheme := hD.isReduced_subscheme
    have : Etale (pullback.snd φ D.subschemeι) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback φ D.subschemeι) inferInstance
    have : Etale ((D.comapIso φ).hom ≫ pullback.snd φ D.subschemeι) :=
      MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
    exact ((D.comapIso φ).hom ≫ pullback.snd φ D.subschemeι).isReduced_of_smooth
  refine ⟨inferInstance, hD.isEffectiveCartier.comap φ, hred, fun u ↦ ?_⟩
  let A := X.presheaf.stalk (φ u); let B := U.presheaf.stalk u
  let mA := maximalIdeal A; let mB := maximalIdeal B
  let f : A →+* B := (φ.stalkMap u).hom; let : Algebra A B := f.toAlgebra
  have : IsRegularLocalRing A := IsRegular.isRegularLocalRing_stalk (φ u)
  have : Module.Flat A B := RingHom.flat_algebraMap_iff.mp (Flat.stalkMap φ u)
  have hmax : mA.map f = mB := φ.map_maximalIdeal_stalkMap_of_formallyUnramified u
  obtain ⟨r, t, ht, hli, hspan⟩ := hD.2.2.2 (φ u); let t' : Fin r → B := fun i ↦ f (t i)
  have ht' (i : Fin r) : t' i ∈ mB := hmax ▸ Ideal.mem_map_of_mem f (ht i)
  refine ⟨r, t', ht', ?_, by rw [Scheme.IdealSheafData.stalkIdeal_comap, hspan, Ideal.map_span,
    Set.image_singleton, map_prod]⟩
  rw [linearIndependent_iff']; intro s g hg i₀ hi₀
  choose c hc using fun i ↦ Ideal.Quotient.mk_surjective (g i)
  have hsum_mem : ∑ i ∈ s, c i * t' i ∈ mB ^ 2 := (sum_toCotangent_eq_zero_iff s c t' ht').mp
    (by rw [← hg]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hc i]; rfl)
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (mA ^ 2)
  have hspan_B : mB ^ 2 = Submodule.span B (T.image f : Set B) := by
    rw [← hmax, ← Ideal.map_pow, ← hT, Ideal.map_span]; simp [Finset.coe_image]
  rw [hspan_B, Submodule.mem_span_finset] at hsum_mem
  obtain ⟨w, -, hw_eq⟩ := hsum_mem; let S_img : Finset B := T.image f
  choose pre hpre_mem hpre_eq using fun b : S_img ↦ Finset.mem_image.mp b.2
  let α : (s ⊕ S_img) → A := Sum.elim (fun i ↦ t i.1) (fun b ↦ pre b)
  let β : (s ⊕ S_img) → B := Sum.elim (fun i ↦ c i.1) (fun b ↦ - w b.1)
  have hrel : ∑ x : s ⊕ S_img, α x • β x = 0 := by
    rw [Fintype.sum_sum_type, show ∑ i : s, α (Sum.inl i) • β (Sum.inl i) = ∑ i ∈ s, c i * t' i by
      rw [← Finset.sum_coe_sort s]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm (f (t i.1)) _,
      show ∑ b : S_img, α (Sum.inr b) • β (Sum.inr b) = -(∑ b ∈ S_img, w b • b) by
        rw [← Finset.sum_coe_sort S_img, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ by
          change f (pre b) * (-w b.1) = -(w b.1 * b.1); rw [hpre_eq b, mul_neg, mul_comm],
      hw_eq, add_neg_cancel]
  obtain ⟨N, a, y, hβ_eq, hα_eq⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
  have ha_mem (j : Fin N) : a (Sum.inl ⟨i₀, hi₀⟩) j ∈ mA := by
    have hj := hα_eq j; rw [Fintype.sum_sum_type] at hj
    change ∑ i : s, t i.1 * a (Sum.inl i) j + ∑ b : S_img, pre b * a (Sum.inr b) j = 0 at hj
    have hsum_A : ∑ i : s, t i.1 * a (Sum.inl i) j ∈ mA ^ 2 := by
      rw [eq_neg_of_add_eq_zero_left hj]; exact Submodule.neg_mem _ (Ideal.sum_mem _ fun b _ ↦
        Ideal.mul_mem_right _ _ (hT ▸ Ideal.subset_span (hpre_mem b)))
    let coef : Fin r → A := fun i ↦ if hi : i ∈ s then a (Sum.inl ⟨i, hi⟩) j else 0
    have hsum_A' : ∑ i ∈ s, coef i * t i ∈ mA ^ 2 := by
      rw [← Finset.sum_coe_sort s]; convert hsum_A using 1
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [coef, i.2, ↓reduceDIte]; exact mul_comm _ _
    simpa only [coef, hi₀, ↓reduceDIte] using Ideal.Quotient.eq_zero_iff_mem.mp
      ((linearIndependent_iff'.mp hli) s (fun i ↦ Ideal.Quotient.mk mA (coef i))
        ((sum_toCotangent_eq_zero_iff s coef t ht).mpr hsum_A') i₀ hi₀)
  rw [← hc i₀]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (by
    change β (Sum.inl ⟨i₀, hi₀⟩) ∈ mB; rw [hβ_eq (Sum.inl ⟨i₀, hi₀⟩), ← hmax]
    exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem f (ha_mem j)))

/-- **Exact étale pullback stability of strong resolutions in characteristic zero**: pulling back
`π : Y ⟶ X` (with RNC exceptional divisor `E` cutting out `π.exceptionalLocus`) along an étale
`k`-morphism `φ : U ⟶ X` yields a strong resolution `π' : Y' ⟶ U` with smooth source, isomorphism
over `smoothLocus`, and exact equality `((E.comap φ').support : Set Y') = π'.exceptionalLocus`. -/
theorem strongResolution_pullback_of_etale_charZero (k : Type u) [Field k] [CharZero k]
    {Y X U : Scheme.{u}} [Scheme.Over Y (Spec (.of k))] [Scheme.Over X (Spec (.of k))]
    [Scheme.Over U (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (π : Y ⟶ X) [Scheme.Hom.IsOver π (Spec (.of k))] [IsStrongResolution π]
    (E : Y.IdealSheafData) (hE_rnc : E.IsRegularNormalCrossings)
    (hE_exc : (E.support : Set Y) = π.exceptionalLocus)
    (φ : U ⟶ X) [Scheme.Hom.IsOver φ (Spec (.of k))] [Etale φ] :
    ∃ (Y' : Scheme.{u}) (_ : Scheme.Over Y' (Spec (.of k))) (π' : Y' ⟶ U)
      (_ : π'.IsOver (Spec (.of k))) (φ' : Y' ⟶ Y) (_ : φ'.IsOver (Spec (.of k)))
      (_ : LocallyOfFinitePresentation (U ↘ Spec (.of k))),
      Etale φ' ∧ IsPullback π' φ' φ π ∧ Smooth (Y' ↘ Spec (.of k)) ∧
      IsStrongResolution π' ∧ IsIso (π' ∣_ (U ↘ Spec (.of k)).smoothLocus) ∧
      (E.comap φ').IsRegularNormalCrossings ∧
      ((E.comap φ').support : Set Y') = π'.exceptionalLocus := by
  let Y' := pullback φ π; let π' : Y' ⟶ U := pullback.fst φ π; let φ' : Y' ⟶ Y := pullback.snd φ π
  let hpb : IsPullback π' φ' φ π := IsPullback.of_hasPullback φ π
  let : Y'.Over (Spec (.of k)) := ⟨π' ≫ (U ↘ Spec (.of k))⟩
  have hπ'_over : π'.IsOver (Spec (.of k)) := ⟨rfl⟩; have hφ'_over : φ'.IsOver (Spec (.of k)) := ⟨by
    change φ' ≫ (Y ↘ Spec (.of k)) = π' ≫ (U ↘ Spec (.of k))
    rw [← CategoryTheory.comp_over π (Spec (.of k)), ← Category.assoc, ← hpb.w, Category.assoc,
      CategoryTheory.comp_over]⟩
  have hφ'_et : Etale φ' := MorphismProperty.of_isPullback hpb inferInstance
  have : Smooth (Y ↘ Spec (.of k)) := (smooth_of_isStrongResolution_charZero k π).1
  have hsmY' : Smooth (Y' ↘ Spec (.of k)) := by
    rw [← CategoryTheory.comp_over φ' (Spec (.of k))]
    exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have : IsRegular Y' := IsRegular.of_smooth (Y' ↘ Spec (.of k))
  have : LocallyOfFiniteType (U ↘ Spec (.of k)) := by
    rw [← CategoryTheory.comp_over φ (Spec (.of k))]
    exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have hπ'_sr : IsStrongResolution π' :=
    { toIsDesingularization :=
        { toIsModification := isModification_of_isPullback_etale hpb
          isRegular_source := inferInstance }
      isIso_morphismRestrict_of_subset_regularLocus := fun W hW ↦ by
        let V : X.Opens := (X ↘ Spec (.of k)).smoothLocus
        have : IsIso (π ∣_ V) := (smooth_of_isStrongResolution_charZero k π).2
        have : IsIso (π' ∣_ (φ ⁻¹ᵁ V)) := isIso_morphismRestrict_of_isPullback hpb V
        have hW_le : W ≤ φ ⁻¹ᵁ V := fun u hu ↦ by
          change φ u ∈ (V : Set X)
          rw [Scheme.Hom.smoothLocus_eq_regularLocus_of_perfectField (X ↘ Spec (.of k)),
            Scheme.mem_regularLocus]
          let A := X.presheaf.stalk (φ u); let B := U.presheaf.stalk u
          have : IsRegularLocalRing B := Scheme.mem_regularLocus.mp (hW hu)
          let : Algebra A B := (φ.stalkMap u).hom.toAlgebra
          have : Module.Flat A B := RingHom.flat_algebraMap_iff.mp (Flat.stalkMap φ u)
          have : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (φ.stalkMap u).hom)
          exact TauCeti.IsRegularLocalRing.of_flat_of_isLocalHom (S := B)
        exact π'.le_maxIsoOpen_iff.mp (hW_le.trans (π'.le_maxIsoOpen_iff.mpr inferInstance)) }
  have hE'_exc : ((E.comap φ').support : Set Y') = π'.exceptionalLocus := Set.Subset.antisymm
    (fun y' hy' ↦ by
      rw [Scheme.IdealSheafData.support_comap] at hy'; change φ' y' ∈ (E.support : Set Y) at hy'
      rw [hE_exc, π.exceptionalLocus_eq_preimage_compl] at hy'
      rw [π'.exceptionalLocus_eq_preimage_compl]; intro hu
      have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (U ↘ Spec (.of k))
      obtain ⟨W₀, hW₀_aff, huW₀, hW₀_le⟩ := exists_isAffineOpen_mem_and_subset hu
      let V₀ : X.Opens := ⟨φ '' (W₀ : Set U), φ.isOpenMap _ W₀.isOpen⟩
      have hW₀_sub : W₀ ≤ φ ⁻¹ᵁ V₀ := fun w hw ↦ ⟨w, hw, rfl⟩
      let φ₀ : W₀.toScheme ⟶ V₀.toScheme := φ.resLE V₀ W₀ hW₀_sub; have hφ₀_flat : Flat φ₀ := by
        have : Etale (φ ∣_ V₀) :=
          MorphismProperty.of_isPullback (isPullback_morphismRestrict φ V₀).flip inferInstance
        rw [← (by rw [← cancel_mono V₀.ι, Category.assoc, morphismRestrict_ι,
          Scheme.homOfLE_ι_assoc, Scheme.Hom.resLE_comp_ι] : U.homOfLE hW₀_sub ≫ (φ ∣_ V₀) = φ₀)]
        exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
      have hφ₀_qc : QuasiCompact φ₀ := by
        have : IsNoetherianRing Γ(U, W₀) := IsLocallyNoetherian.component_noetherian ⟨W₀, hW₀_aff⟩
        have : NoetherianSpace W₀.toScheme := noetherianSpace_of_isAffineOpen W₀ hW₀_aff
        exact ⟨fun _ _ _ ↦ NoetherianSpace.isCompact _⟩
      let ψ : (π' ⁻¹ᵁ W₀).toScheme ⟶ (π ⁻¹ᵁ V₀).toScheme := φ'.resLE (π ⁻¹ᵁ V₀) (π' ⁻¹ᵁ W₀)
        fun z hz ↦ by
          have hpt : φ (π' z) = π (φ' z) := congrArg (fun f : Y' ⟶ X ↦ f z) hpb.w
          change π (φ' z) ∈ V₀; rw [← hpt]; exact ⟨π' z, hz, rfl⟩
      have hcomm : (π' ∣_ W₀) ≫ φ₀ = ψ ≫ (π ∣_ V₀) := by
        rw [← cancel_mono V₀.ι, Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι,
          morphismRestrict_ι, morphismRestrict_ι_assoc, Scheme.Hom.resLE_comp_ι_assoc, hpb.w]
      have hπ_V₀ : IsIso (π ∣_ V₀) := MorphismProperty.of_isPullback_of_descendsAlong
        (P := MorphismProperty.isomorphisms Scheme) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
        (IsPullback.of_bot (by
          rw [Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι]
          exact (isPullback_morphismRestrict π' W₀).paste_vert hpb) hcomm
          (isPullback_morphismRestrict π V₀))
        ⟨⟨⟨fun ⟨_, w, hw, hwx⟩ ↦ ⟨⟨w, hw⟩, Subtype.ext (by simpa [φ₀] using hwx)⟩⟩,
          hφ₀_flat⟩, hφ₀_qc⟩ (π'.le_maxIsoOpen_iff.mp hW₀_le)
      have hpt : φ (π' y') = π (φ' y') := congrArg (fun f : Y' ⟶ X ↦ f y') hpb.w
      exact hy' (by rw [← hpt]; exact (π.le_maxIsoOpen_iff.mpr hπ_V₀) ⟨π' y', huW₀, rfl⟩))
    (fun y' hy' ↦ by
      have : IsIso (π ∣_ π.maxIsoOpen) := π.isIso_morphismRestrict_maxIsoOpen
      have : IsIso (π' ∣_ (φ ⁻¹ᵁ π.maxIsoOpen)) :=
        isIso_morphismRestrict_of_isPullback hpb π.maxIsoOpen
      rw [Scheme.IdealSheafData.support_comap]; change φ' y' ∈ (E.support : Set Y)
      rw [hE_exc, π.exceptionalLocus_eq_preimage_compl]
      rw [π'.exceptionalLocus_eq_preimage_compl] at hy'; intro hmem
      have hpt : φ (π' y') = π (φ' y') := congrArg (fun f : Y' ⟶ X ↦ f y') hpb.w
      exact hy' ((π'.le_maxIsoOpen_iff (U := φ ⁻¹ᵁ π.maxIsoOpen)).mpr inferInstance
        (show φ (π' y') ∈ (π.maxIsoOpen : Set X) by rwa [hpt])))
  exact ⟨Y', inferInstance, π', hπ'_over, φ', hφ'_over, inferInstance, hφ'_et, hpb, hsmY', hπ'_sr,
    (smooth_of_isStrongResolution_charZero k π').2,
    isRegularNormalCrossings_comap_of_etale φ' hE_rnc, hE'_exc⟩

/-! ### 3. Embedded Resolution from Principalization and Functorial Resolution in Char Zero -/

/-- **Embedded log-resolution of effective Cartier divisors from ideal principalization**: every
effective Cartier divisor `I` on a quasi-compact smooth char-zero variety `X` (`dim ≤ 2`) admits a
projective smooth-center blowup tower `π : X' ⟶ X` with RNC total transform, exceptional divisor,
and combined boundary, isomorphism over the RNC locus of `I`, and étale stability. -/
theorem embeddedLogResolution_of_idealPrincipalization_charZero (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    (hdim : topologicalKrullDim X ≤ 2)
    (I : X.IdealSheafData) (hI_cart : I.IsEffectiveCartier) :
    ∃ (n : ℕ) (X' : Scheme.{u}) (_ : Scheme.Over X' (Spec (.of k)))
      (π : X' ⟶ X) (_ : π.IsOver (Spec (.of k))) (E : X'.IdealSheafData),
      IsSmoothBlowupTower k n π ∧ IsPrincipalization I π ∧ IsProjective π ∧
      (I.comap π).radical.IsRegularNormalCrossings ∧ E.IsRegularNormalCrossings ∧
      (E.support : Set X') = π.exceptionalLocus ∧
      ((I.comap π) * E).radical.IsRegularNormalCrossings ∧
      (∀ U : X.Opens, (I.comap U.ι).IsRegularNormalCrossings → IsIso (π ∣_ U)) ∧
      (∀ (U : Scheme.{u}) [Scheme.Over U (Spec (.of k))] (φ : U ⟶ X) [φ.IsOver (Spec (.of k))]
        [Etale φ],
        ∃ (U' : Scheme.{u}) (_ : Scheme.Over U' (Spec (.of k))) (π' : U' ⟶ U)
          (_ : π'.IsOver (Spec (.of k))) (φ' : U' ⟶ X') (_ : φ'.IsOver (Spec (.of k))),
          Etale φ' ∧ IsPullback π' φ' φ π ∧ IsSmoothBlowupTower k n π' ∧
          IsPrincipalization (I.comap φ) π' ∧ (E.comap φ').IsRegularNormalCrossings) := by
  have hI_dense : Dense (I.support.compl : Set X) :=
    dense_iff_inter_open.mpr fun W hW ⟨x, hxW⟩ ↦ by
      obtain ⟨U, hUW, hxU, a, ha, hUa⟩ := hI_cart.exists_eq_span_singleton_le ⟨W, hW⟩ hxW
      have : Nontrivial Γ(X, U) := RingHom.domain_nontrivial (X.presheaf.germ U.1 x hxU).hom
      have hnot_nil : a ∉ nilradical Γ(X, U) := fun ⟨m, hm⟩ ↦ zero_ne_one ((ha.pow m) (by
        have hm0 : a ^ m = 0 := hm
        simp only [smul_eq_mul, hm0, zero_mul] : a ^ m • (0 : Γ(X, U)) = a ^ m • 1))
      rw [nilradical_eq_sInf, Ideal.mem_sInf] at hnot_nil; push Not at hnot_nil
      obtain ⟨p, hp, hap⟩ := hnot_nil; let q : PrimeSpectrum Γ(X, U) := ⟨p, hp⟩
      refine ⟨U.2.fromSpec q, hUW (U.2.range_fromSpec.le ⟨q, rfl⟩), fun hmem ↦ hap ?_⟩
      have hmem' : q ∈ PrimeSpectrum.zeroLocus (I.ideal U : Set Γ(X, U)) :=
        (Set.ext_iff.mp (I.fromSpec_preimage_support U.2) q).mp hmem
      rwa [PrimeSpectrum.mem_zeroLocus, hUa, SetLike.coe_subset_coe,
        Ideal.span_singleton_le_iff_mem] at hmem'
  obtain ⟨n, X', instOver', π, hπ_over, E, htw, hprinc, hproj, hrad_rnc, hE_rnc, hE_exc, hcomb_rnc,
    hiso⟩ := coherentIdeal_principalization_charZero k X hdim I hI_dense
  exact ⟨n, X', instOver', π, hπ_over, E, htw, hprinc, hproj, hrad_rnc, hE_rnc, hE_exc, hcomb_rnc,
    fun U hU_rnc ↦ hiso U hU_rnc.isEffectiveCartier
      (by rwa [(I.comap U.ι).isReduced_subscheme_iff_radical_eq.mp hU_rnc.isReduced_subscheme]),
    fun U _ φ _ _ ↦ by
      obtain ⟨U', iU', π', hπ', φ', hφ', hφ'_et, hpb, htw', hprinc'⟩ :=
        coherentIdeal_principalization_pullback_of_etale k htw hprinc φ
      exact ⟨U', iU', π', hπ', φ', hφ', hφ'_et, hpb, htw', hprinc',
        isRegularNormalCrossings_comap_of_etale φ' hE_rnc⟩⟩

/-- Canonical disjoint-union normalization `∐_{C ∈ irreducibleComponents X} (X_C)^ν`. -/
@[expose] noncomputable def reducedNormalization (X : Scheme.{u}) [IsReduced X] [IsNoetherian X] :
    Scheme.{u} := ∐ fun C : irreducibleComponents X ↦ (X.irreducibleComponent C.1 C.2).normalization

/-- Definitional equation for `reducedNormalization`. -/
theorem reducedNormalization_def (X : Scheme.{u}) [IsReduced X] [IsNoetherian X] :
    reducedNormalization X =
      ∐ fun C : irreducibleComponents X ↦ (X.irreducibleComponent C.1 C.2).normalization := rfl

/-- Canonical morphism `reducedNormalization X ⟶ X` induced by the component normalizations. -/
@[expose] noncomputable def fromReducedNormalization (X : Scheme.{u}) [IsReduced X]
    [IsNoetherian X] : reducedNormalization X ⟶ X :=
  Sigma.desc fun C : irreducibleComponents X ↦
    (X.irreducibleComponent C.1 C.2).fromNormalization ≫ X.irreducibleComponentι C.1 C.2

/-- Definitional equation for `fromReducedNormalization`. -/
theorem fromReducedNormalization_def (X : Scheme.{u}) [IsReduced X] [IsNoetherian X] :
    fromReducedNormalization X = Sigma.desc fun C : irreducibleComponents X ↦
      (X.irreducibleComponent C.1 C.2).fromNormalization ≫ X.irreducibleComponentι C.1 C.2 := rfl

/-- On each irreducible component summand `C`, `fromReducedNormalization X` restricts to
`(X.irreducibleComponent C.1 C.2).fromNormalization ≫ X.irreducibleComponentι C.1 C.2`. -/
theorem ι_comp_fromReducedNormalization (X : Scheme.{u}) [IsReduced X] [IsNoetherian X]
    (C : irreducibleComponents X) :
    Sigma.ι (fun D : irreducibleComponents X ↦
        (X.irreducibleComponent D.1 D.2).normalization) C ≫
      fromReducedNormalization X =
    (X.irreducibleComponent C.1 C.2).fromNormalization ≫ X.irreducibleComponentι C.1 C.2 :=
  Sigma.ι_comp_desc _ C

private noncomputable abbrev compObj {X : Scheme.{u}} [IsNoetherian X]
    (C : irreducibleComponents X) : Scheme.{u} := X.irreducibleComponent C.1 C.2
private noncomputable abbrev compι {X : Scheme.{u}} [IsNoetherian X]
    (C : irreducibleComponents X) : compObj C ⟶ X := X.irreducibleComponentι C.1 C.2
private lemma range_compι {X : Scheme.{u}} [IsNoetherian X]
    (C : irreducibleComponents X) : Set.range (compι C) = C.1 := by
  change Set.range (X.irreducibleComponentIdeal C.1 C.2).subschemeι = C.1
  rw [Scheme.IdealSheafData.range_subschemeι, X.coe_support_irreducibleComponentIdeal C.1 C.2]
private lemma irreducibleComponentOpen_subset (X : Scheme.{u}) [IsNoetherian X] (Z : Set X) :
    (X.irreducibleComponentOpen Z : Set X) ⊆ Z := fun x hx ↦ by
  by_contra h; exact hx ⟨irreducibleComponent x, ⟨irreducibleComponent_mem_irreducibleComponents x,
    fun h' ↦ h (h' ▸ mem_irreducibleComponent)⟩, mem_irreducibleComponent⟩
private lemma mem_closure_image_singleton {X Y : Scheme.{u}} (f : X ⟶ Y) {x y : X}
    (hy : y ∈ closure ({x} : Set X)) : f y ∈ closure ({f x} : Set Y) := by
  simpa only [Set.image_singleton] using
    image_closure_subset_closure_image f.continuous ⟨y, hy, rfl⟩
private lemma morphismRestrict_ι_apply {Y X : Scheme.{u}} (f : Y ⟶ X) (V : X.Opens)
    (y : (f ⁻¹ᵁ V).toScheme) : V.ι ((f ∣_ V) y) = f y.1 :=
  congrArg (fun h : (f ⁻¹ᵁ V).toScheme ⟶ X ↦ h y) (morphismRestrict_ι f V)
private lemma eqToHom_comp_opens_ι {X : Scheme.{u}} {U₁ U₂ : X.Opens} (h : U₁ = U₂) :
    eqToHom (congrArg Scheme.Opens.toScheme h) ≫ U₂.ι = U₁.ι := by subst h; exact Category.id_comp _
private lemma isGenericPoint_compι {X : Scheme.{u}} [IsNoetherian X]
    (C : irreducibleComponents X) : IsGenericPoint (compι C (genericPoint (compObj C))) C.1 := by
  have h := (genericPoint_spec (compObj C)).image (compι C).continuous
  rwa [Set.image_univ, range_compι C,
    (isClosed_of_mem_irreducibleComponents C.1 C.2).closure_eq] at h
private lemma isIso_compι_restrict {X : Scheme.{u}} [IsNoetherian X]
    (C : irreducibleComponents X) : IsIso (compι C ∣_ X.irreducibleComponentOpen C.1) := by
  let U : X.Opens := X.irreducibleComponentOpen C.1; let I := X.irreducibleComponentIdeal C.1 C.2
  have hcomap : I.comap U.ι = ⊥ := by
    have : IsIso (⊥ : U.toScheme.IdealSheafData).subschemeι :=
      (Scheme.isIso_subschemeι_iff_eq_bot _).mpr rfl
    have hmap_bot : (⊥ : U.toScheme.IdealSheafData).map U.ι = U.ι.ker :=
      Scheme.Hom.ker_comp_of_isIso (⊥ : U.toScheme.IdealSheafData).subschemeι U.ι
    dsimp only [I]; rw [X.irreducibleComponentIdeal_def C.1 C.2, ← hmap_bot]
    exact Scheme.IdealSheafData.comap_map_of_isOpenImmersion _ U.ι
  have : IsIso (I.comap U.ι).subschemeι := hcomap ▸ (Scheme.isIso_subschemeι_iff_eq_bot _).mpr rfl
  let e := I.comapIso U.ι ≪≫ (isPullback_morphismRestrict I.subschemeι U).isoPullback.symm
  change IsIso (I.subschemeι ∣_ U)
  rw [show (I.subschemeι ∣_ U) = e.inv ≫ (I.comap U.ι).subschemeι by
    rw [Iso.eq_inv_comp, ← cancel_mono U.ι]; simp [e]]; infer_instance
private lemma isIso_compι_restrict_le {X : Scheme.{u}} [IsNoetherian X]
    (C : irreducibleComponents X) {V : X.Opens} (hV : V ≤ X.irreducibleComponentOpen C.1) :
    IsIso (compι C ∣_ V) :=
  (compι C).le_maxIsoOpen_iff.mp
    (hV.trans ((compι C).le_maxIsoOpen_iff.mpr (isIso_compι_restrict C)))

private lemma isIso_sigmaDesc_restrict_of_components {X : Scheme.{u}} [IsNoetherian X]
    {F : irreducibleComponents X → Scheme.{u}} (g : ∀ C, F C ⟶ X)
    (hrange : ∀ C, Set.range (g C) ⊆ C.1) (U : X.Opens)
    (hU : (U : Set X) ⊆ (X.disjointComponentsOpen : Set X))
    (hg_iso : ∀ C, IsIso (g C ∣_ (U ⊓ X.irreducibleComponentOpen C.1))) :
    IsIso (Sigma.desc g ∣_ U) := by
  let ν : (∐ F : Scheme.{u}) ⟶ X := Sigma.desc g
  let Wi : irreducibleComponents X → U.toScheme.Opens :=
    fun C ↦ U.ι ⁻¹ᵁ X.irreducibleComponentOpen C.1
  rw [← MorphismProperty.isomorphisms.iff, IsZariskiLocalAtTarget.iff_of_iSup_eq_top
    (P := .isomorphisms _) Wi (eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦
      let ⟨W, hW, hxW⟩ := X.mem_disjointComponentsOpen_iff.mp (hU hx)
      Opens.mem_iSup.mpr ⟨⟨W, hW⟩, hxW⟩)]
  intro C
  refine ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict ν U (Wi C))).mpr ((MorphismProperty.isomorphisms.iff _).mpr ?_)
  let VC : X.Opens := U ⊓ X.irreducibleComponentOpen C.1
  rw [show U.ι ''ᵁ Wi C = VC from Opens.ext (Set.ext fun x ↦
    ⟨by rintro ⟨⟨y, hyU⟩, hyO, rfl⟩; exact ⟨hyU, hyO⟩, fun ⟨hxU, hxO⟩ ↦ ⟨⟨x, hxU⟩, hxO, rfl⟩⟩)]
  have hpre_sub : ν ⁻¹ᵁ VC ≤ (Sigma.ι F C).opensRange := fun w hw ↦ by
    obtain ⟨⟨D, a⟩, rfl⟩ := (sigmaMk F).surjective w; rw [sigmaMk_mk] at hw ⊢
    by_cases hDC : D = C
    · subst hDC; exact ⟨a, rfl⟩
    · exfalso; refine hw.2 ⟨D.1, ⟨D.2, fun h ↦ hDC (Subtype.ext h)⟩, ?_⟩
      change (Sigma.ι F D ≫ ν) a ∈ D.1; rw [Sigma.ι_comp_desc]; exact hrange D ⟨a, rfl⟩
  have hσ_pre : Sigma.ι F C ⁻¹ᵁ (ν ⁻¹ᵁ VC) = g C ⁻¹ᵁ VC := by
    rw [← Scheme.Hom.comp_preimage, show Sigma.ι F C ≫ ν = g C from Sigma.ι_comp_desc g C]
  have hσ_res : IsIso ((Sigma.ι F C) ∣_ (ν ⁻¹ᵁ VC)) :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ (eq_top_iff.mpr fun ⟨w, hw⟩ _ ↦
      let ⟨a, ha⟩ := hpre_sub hw
      ⟨⟨a, by change Sigma.ι F C a ∈ ν ⁻¹ᵁ VC; rwa [ha]⟩,
        Subtype.ext ((morphismRestrict_ι_apply _ _ _).trans ha)⟩)
  have hcomp_res : ((Sigma.ι F C) ∣_ (ν ⁻¹ᵁ VC)) ≫ (ν ∣_ VC) =
      eqToHom (by rw [hσ_pre]) ≫ (g C ∣_ VC) := by
    rw [← cancel_mono VC.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
      morphismRestrict_ι, Category.assoc, show Sigma.ι F C ≫ ν = g C from Sigma.ι_comp_desc g C,
      Category.assoc, morphismRestrict_ι, ← Category.assoc]
    exact congrArg (· ≫ g C) (eqToHom_comp_opens_ι hσ_pre).symm
  have : IsIso (((Sigma.ι F C) ∣_ (ν ⁻¹ᵁ VC)) ≫ (ν ∣_ VC)) := by
    rw [hcomp_res]; have := hg_iso C; infer_instance
  exact IsIso.of_isIso_comp_left ((Sigma.ι F C) ∣_ (ν ⁻¹ᵁ VC)) (ν ∣_ VC)

private lemma isFinite_fromReducedNormalization (X : Scheme.{u}) [IsReduced X] [IsNoetherian X]
    [IsNagataScheme X] : IsFinite (fromReducedNormalization X) := by
  classical
  have hfin : (irreducibleComponents X).Finite := NoetherianSpace.finite_irreducibleComponents
  let eComp : ULift.{u} (Fin hfin.toFinset.card) ≃ irreducibleComponents X :=
    Equiv.ulift.trans ((Finset.equivFinOfCardEq rfl).symm.trans
      (Equiv.subtypeEquivRight fun Z ↦ hfin.mem_toFinset))
  let F : irreducibleComponents X → Scheme.{u} := fun C ↦ (compObj C).normalization
  let g : ∀ C, F C ⟶ X := fun C ↦ (compObj C).fromNormalization ≫ compι C
  have (i : ULift.{u} (Fin hfin.toFinset.card)) : IsFinite (g (eComp i)) :=
    have : IsNagataScheme (compObj (eComp i)) := IsNagataScheme.of_isClosedImmersion (compι _)
    inferInstance
  let e : (∐ F ∘ eComp) ≅ (∐ F) := Sigma.reindex eComp F
  have hfac : fromReducedNormalization X =
      e.inv ≫ Sigma.desc (f := F ∘ eComp) fun i ↦ g (eComp i) := by
    change Sigma.desc g = _; rw [Iso.eq_inv_comp]; apply Sigma.hom_ext; intro i
    dsimp only [e]; rw [Sigma.ι_reindex_hom_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
  have : IsFinite (Sigma.desc (f := F ∘ eComp) fun i ↦ g (eComp i)) :=
    isFinite_sigmaDesc_uliftFin (fun i ↦ g (eComp i))
  rw [hfac]; exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance

private lemma isStrongResolution_fromReducedNormalization (X : Scheme.{u}) [IsReduced X]
    [IsNoetherian X] [IsNagataScheme X] (hopen : IsOpen X.regularLocus)
    (hdim : topologicalKrullDim X ≤ 1) : IsStrongResolution (fromReducedNormalization X) := by
  let F : irreducibleComponents X → Scheme.{u} := fun C ↦ (compObj C).normalization
  let g : ∀ C, F C ⟶ X := fun C ↦ (compObj C).fromNormalization ≫ compι C
  have hF_reg (C : irreducibleComponents X) : IsRegular (F C) :=
    have : IsNoetherian (compObj C) := isNoetherian_of_finiteType (compι C)
    (compObj C).isRegular_normalization_of_topologicalKrullDim_le_one
      ((compι C).isClosedEmbedding.isInducing.topologicalKrullDim_le.trans hdim)
  have hfin := isFinite_fromReducedNormalization X
  have : IsLocallyNoetherian (reducedNormalization X) :=
    LocallyOfFiniteType.isLocallyNoetherian (fromReducedNormalization X)
  have : IsRegular (reducedNormalization X) := ⟨fun w ↦ by
    obtain ⟨⟨C, a⟩, rfl⟩ := (sigmaMk F).surjective w; rw [sigmaMk_mk]; have := hF_reg C
    exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion (Sigma.ι F C) a).mpr inferInstance⟩
  let Ureg : X.Opens := ⟨X.regularLocus, hopen⟩
  have hν_iso_Ureg : IsIso (fromReducedNormalization X ∣_ Ureg) :=
    isIso_sigmaDesc_restrict_of_components g (fun C _ ⟨a, ha⟩ ↦ ha ▸ (range_compι C) ▸ ⟨_, rfl⟩)
      Ureg (regularLocus_subset_disjointComponentsOpen X) fun C ↦ by
      let VC := Ureg ⊓ X.irreducibleComponentOpen C.1
      have hι := isIso_compι_restrict_le C (inf_le_right : VC ≤ _)
      have : IsRegular (VC : Scheme.{u}) :=
        (X.isRegular_opens_iff_subset_regularLocus VC).mpr inf_le_left
      have : IsRegular ((compι C ⁻¹ᵁ VC : _).toScheme) :=
        IsRegular.of_isOpenImmersion (compι C ∣_ VC)
      have hfr : IsIso ((compObj C).fromNormalization ∣_ (compι C ⁻¹ᵁ VC)) :=
        ((compObj C).isIso_morphismRestrict_fromNormalization_iff_isNormalScheme _).mpr
          inferInstance
      dsimp only [g]; rw [morphismRestrict_comp]; exact IsIso.comp_isIso' hfr hι
  have hdense_pre : Dense ((fromReducedNormalization X ⁻¹ᵁ Ureg : _).1 : Set _) :=
    dense_iff_inter_open.mpr fun W hW ⟨w, hwW⟩ ↦ by
      obtain ⟨⟨C, a⟩, rfl⟩ := (sigmaMk F).surjective w; rw [sigmaMk_mk] at hwW
      let η := genericPoint (F C); let ηX := C.2.1.genericPoint
      have hη_in : η ∈ (Sigma.ι F C) ⁻¹' W :=
        ((genericPoint_spec (F C)).mem_open_set_iff (hW.preimage (Sigma.ι F C).continuous)).mpr
          ⟨a, trivial, hwW⟩
      have hgen_XC : (compObj C).fromNormalization η = genericPoint (compObj C) := by
        have himg := (genericPoint_spec (F C)).image (compObj C).fromNormalization.continuous
        rw [Set.image_univ,
          (inferInstance : IsDominant (compObj C).fromNormalization).denseRange.closure_eq] at himg
        exact himg.eq (genericPoint_spec _)
      have hgen_X : compι C (genericPoint (compObj C)) = ηX := (isGenericPoint_compι C).eq
        (C.2.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C.1 C.2))
      have hval : fromReducedNormalization X (Sigma.ι F C η) = ηX := by
        change (Sigma.ι F C ≫ fromReducedNormalization X) η = _
        rw [show Sigma.ι F C ≫ fromReducedNormalization X = g C from Sigma.ι_comp_desc g C]
        change compι C ((compObj C).fromNormalization η) = _; rw [hgen_XC, hgen_X]
      have hfield := isField_stalk_of_closure_mem_irreducibleComponents X ηX
        ((C.2.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents C.1 C.2)).symm ▸ C.2)
      have : IsDomain (X.presheaf.stalk ηX) := hfield.isDomain
      have : IsPrincipalIdealRing (X.presheaf.stalk ηX) := hfield.isPrincipalIdealRing
      exact ⟨Sigma.ι F C η, hη_in,
        by change _ ∈ X.regularLocus; rw [hval]; exact Scheme.mem_regularLocus.mpr inferInstance⟩
  have : IsModification (fromReducedNormalization X) :=
    ⟨⟨Ureg, Scheme.dense_regularLocus_of_isReduced X, hdense_pre, hν_iso_Ureg⟩⟩
  exact (isStrongResolution_iff_of_isOpen_regularLocus (fromReducedNormalization X) hopen).mpr
    ⟨{ toIsModification := inferInstance }, hν_iso_Ureg⟩

private lemma isModification_of_isPullback_smooth {U' U X' X : Scheme.{u}}
    {π' : U' ⟶ U} {φ' : U' ⟶ X'} {φ : U ⟶ X} {π : X' ⟶ X}
    (hpb : IsPullback π' φ' φ π) [IsModification π] [Smooth φ] : IsModification π' := by
  have : IsProper π' := MorphismProperty.of_isPullback hpb.flip inferInstance
  have : Smooth φ' := MorphismProperty.of_isPullback hpb inferInstance
  obtain ⟨V, hV, hπV, _⟩ := IsModification.exists_isIso_morphismRestrict (f := π)
  refine ⟨⟨φ ⁻¹ᵁ V, hV.preimage φ.isOpenMap, ?_, isIso_morphismRestrict_of_isPullback hpb V⟩⟩
  rw [show (π' ⁻¹ᵁ (φ ⁻¹ᵁ V) : Set U') = φ' ⁻¹' (π ⁻¹ᵁ V : Set X') from Set.ext fun z ↦ by
    change φ (π' z) ∈ V ↔ π (φ' z) ∈ V; exact (congrArg (fun f : U' ⟶ X ↦ f z) hpb.w) ▸ Iff.rfl]
  exact hπV.preimage φ'.isOpenMap

/-- **Canonical uniqueness of desingularizations of reduced curves**: for any reduced Noetherian
Nagata scheme `X` with open regular locus and `topologicalKrullDim X ≤ 1`, every desingularization
`f : Y ⟶ X` admits a unique isomorphism `e : Y ≅ reducedNormalization X` over `X`. -/
theorem existsUnique_iso_reducedNormalization_of_isDesingularization (X : Scheme.{u})
    [IsReduced X] [IsNoetherian X] [IsNagataScheme X] (hopen : IsOpen X.regularLocus)
    (hdim : topologicalKrullDim X ≤ 1) {Y : Scheme.{u}} (f : Y ⟶ X) [IsDesingularization f] :
    ∃! e : Y ≅ reducedNormalization X, e.hom ≫ fromReducedNormalization X = f := by
  have : IsRegular Y := IsDesingularization.isRegular_source (f := f)
  have : IsNoetherian Y := isNoetherian_of_finiteType f
  have : IsReduced Y := Scheme.isReduced_of_regularLocus_eq_univ Y.regularLocus_eq_univ
  have hsr_X := isStrongResolution_fromReducedNormalization X hopen hdim
  let GY : irreducibleComponents Y → Scheme.{u} := compObj; let ιY : ∀ W, GY W ⟶ Y := compι
  have hY_disj : Y.disjointComponentsOpen = ⊤ := eq_top_iff.mpr fun y _ ↦
    regularLocus_subset_disjointComponentsOpen Y (Y.regularLocus_eq_univ.symm ▸ trivial)
  have hY_W_open (W : irreducibleComponents Y) : (Y.irreducibleComponentOpen W.1 : Set Y) = W.1 :=
    Set.Subset.antisymm (irreducibleComponentOpen_subset Y W.1) fun y hy ⟨W', ⟨hW', hne⟩, hyW'⟩ ↦ by
      obtain ⟨Z, -, hyZ⟩ := Y.mem_disjointComponentsOpen_iff.mp (hY_disj.symm ▸ trivial : y ∈ _)
      exact hne ((by by_contra h; exact hyZ ⟨W', ⟨hW', h⟩, hyW'⟩ : W' = Z).trans
        (by by_contra h; exact hyZ ⟨W.1, ⟨W.2, h⟩, hy⟩ : W.1 = Z).symm)
  have hιY_desc_iso : IsIso (Sigma.desc ιY) := (Sigma.desc ιY).maxIsoOpen_eq_top_iff.mp
    (top_le_iff.mp ((Sigma.desc ιY).le_maxIsoOpen_iff.mpr (isIso_sigmaDesc_restrict_of_components ιY
      (fun W _ ⟨a, ha⟩ ↦ ha ▸ (range_compι W) ▸ ⟨a, rfl⟩)
      ⊤ (by rw [hY_disj]) fun W ↦ isIso_compι_restrict_le W inf_le_right)))
  let eY : (∐ GY : Scheme.{u}) ≅ Y := asIso (Sigma.desc ιY)
  obtain ⟨V, hV_dense, hfV_dense, hfV_iso⟩ := IsModification.exists_isIso_morphismRestrict (f := f)
  let ηY (W : irreducibleComponents Y) : Y := ιY W (genericPoint (GY W))
  have hηY_gen (W : irreducibleComponents Y) : IsGenericPoint (ηY W) W.1 := isGenericPoint_compι W
  have hW_open (W : irreducibleComponents Y) : IsOpen W.1 :=
    hY_W_open W ▸ (Y.irreducibleComponentOpen W.1).isOpen
  have hηY_V (W : irreducibleComponents Y) : ηY W ∈ (f ⁻¹ᵁ V : Set Y) :=
    let ⟨y, hyW, hyV⟩ := dense_iff_inter_open.mp hfV_dense W.1 (hW_open W) W.2.1.nonempty
    ((hηY_gen W).mem_open_set_iff (f ⁻¹ᵁ V).isOpen).mpr ⟨y, hyW, hyV⟩
  have hmap_mem (W : irreducibleComponents Y) : closure {f (ηY W)} ∈ irreducibleComponents X := by
    refine ⟨isIrreducible_singleton.closure, fun K hK hsub ↦ ?_⟩
    have hKV_ne : (K ∩ (V : Set X)).Nonempty :=
      ⟨f (ηY W), hsub (subset_closure (Set.mem_singleton _)), hηY_V W⟩
    have hK_V_irr : IsIrreducible (V.ι ⁻¹' K) :=
      hK.preimage V.ι.isOpenEmbedding (by simpa [Scheme.Opens.range_ι] using hKV_ne)
    let S : Set (f ⁻¹ᵁ V).toScheme := (f ∣_ V) ⁻¹' (V.ι ⁻¹' K)
    have hS_irr : IsIrreducible S := hK_V_irr.preimage (f ∣_ V).homeomorph.isOpenEmbedding
      (let ⟨x, hx⟩ := hK_V_irr.nonempty; ⟨x, hx, (f ∣_ V).homeomorph.surjective x⟩)
    let T : Set (f ⁻¹ᵁ V).toScheme := (f ⁻¹ᵁ V).ι ⁻¹' W.1; have hST : S ⊆ T := by
      rcases isPreirreducible_iff_isClosed_union_isClosed.mp hS_irr.isPreirreducible T Tᶜ
        ((isClosed_of_mem_irreducibleComponents W.1 W.2).preimage (f ⁻¹ᵁ V).ι.continuous)
        ((hW_open W).preimage (f ⁻¹ᵁ V).ι.continuous).isClosed_compl (fun x _ ↦ em (x ∈ T)) with
        h1 | h2
      · exact h1
      · exfalso
        have hmemS : (⟨ηY W, hηY_V W⟩ : (f ⁻¹ᵁ V).toScheme) ∈ S := by
          have h1 := morphismRestrict_ι_apply f V ⟨ηY W, hηY_V W⟩
          change V.ι ((f ∣_ V) ⟨ηY W, hηY_V W⟩) ∈ K
          rw [h1]; exact hsub (subset_closure (Set.mem_singleton _))
        exact h2 hmemS (hηY_gen W).mem
    refine (subset_closure_inter_of_isPreirreducible_of_isOpen hK.isPreirreducible V.isOpen
      hKV_ne).trans (closure_minimal (fun x ⟨hxK, hxV⟩ ↦ ?_) isClosed_closure)
    obtain ⟨y, hy⟩ := (f ∣_ V).homeomorph.surjective ⟨x, hxV⟩; have hyS : y ∈ S := by
      change V.ι ((f ∣_ V) y) ∈ K; rw [show (f ∣_ V) y = ⟨x, hxV⟩ from hy]; exact hxK
    have hfy : f y.1 = x := (morphismRestrict_ι_apply f V y).symm.trans (congrArg Subtype.val hy)
    rw [← hfy]; exact mem_closure_image_singleton f ((hηY_gen W).def ▸ hST hyS)
  let mapComp : irreducibleComponents Y → irreducibleComponents X :=
    fun W ↦ ⟨closure {f (ηY W)}, hmap_mem W⟩
  have hbij : Function.Bijective mapComp := ⟨fun W₁ W₂ heq ↦ by
    have hcl : closure {f (ηY W₁)} = closure {f (ηY W₂)} := congrArg Subtype.val heq
    have hf_eq : f (ηY W₁) = f (ηY W₂) :=
      (isGenericPoint_closure : IsGenericPoint (f (ηY W₁)) _).eq (hcl ▸ isGenericPoint_closure)
    have hy_val : ηY W₁ = ηY W₂ := congrArg Subtype.val ((f ∣_ V).homeomorph.injective (Subtype.ext
      ((morphismRestrict_ι_apply f V ⟨ηY W₁, hηY_V W₁⟩).trans
        (hf_eq.trans (morphismRestrict_ι_apply f V ⟨ηY W₂, hηY_V W₂⟩).symm))))
    exact Subtype.ext (by rw [← (hηY_gen W₁).def, hy_val, (hηY_gen W₂).def]),
  fun C ↦ by
    let ηC : X := C.2.1.genericPoint; have hηC_gen : IsGenericPoint ηC C.1 :=
      C.2.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C.1 C.2)
    have hηC_open : ηC ∈ (X.irreducibleComponentOpen C.1 : Set X) := fun ⟨C', ⟨hC', hne⟩, hmem⟩ ↦
      hne (C.2.eq_of_le hC'.1 (hηC_gen.def ▸ closure_minimal (Set.singleton_subset_iff.mpr hmem)
        (isClosed_of_mem_irreducibleComponents C' hC'))).symm
    obtain ⟨x, hxO, hxV⟩ := dense_iff_inter_open.mp hV_dense _
      (X.irreducibleComponentOpen C.1).isOpen ⟨ηC, hηC_open⟩
    obtain ⟨y, hy⟩ := (f ∣_ V).homeomorph.surjective ⟨ηC, (hηC_gen.mem_open_set_iff V.isOpen).mpr
      ⟨x, irreducibleComponentOpen_subset X C.1 hxO, hxV⟩⟩
    have hfy : f y.1 = ηC := (morphismRestrict_ι_apply f V y).symm.trans (congrArg Subtype.val hy)
    let W : irreducibleComponents Y :=
      ⟨irreducibleComponent y.1, irreducibleComponent_mem_irreducibleComponents y.1⟩
    exact ⟨W, Subtype.ext (C.2.eq_of_le (mapComp W).2.1 (by
      rw [← hηC_gen.def]; refine closure_minimal (Set.singleton_subset_iff.mpr ?_) isClosed_closure
      rw [← hfy]
      exact mem_closure_image_singleton f ((hηY_gen W).def ▸ mem_irreducibleComponent))).symm⟩⟩
  let eComp : irreducibleComponents Y ≃ irreducibleComponents X := Equiv.ofBijective mapComp hbij
  have hlift (W : irreducibleComponents Y) :
      ∃ eW : GY W ≅ (compObj (eComp W)).normalization,
        eW.hom ≫ (compObj (eComp W)).fromNormalization ≫ compι (eComp W) = ιY W ≫ f := by
    let C := eComp W; let OY := Y.irreducibleComponentOpen W.1
    have hker : (compι C).ker ≤ (ιY W ≫ f).ker := by
      change (X.irreducibleComponentIdeal C.1 C.2).subschemeι.ker ≤ _
      rw [Scheme.IdealSheafData.ker_subschemeι,
        X.irreducibleComponentIdeal_eq_vanishingIdeal_of_isReduced C.1 C.2]
      exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset (ιY W ≫ f) (by
        rintro _ ⟨a, rfl⟩
        exact mem_closure_image_singleton f ((hηY_gen W).def ▸ (range_compι W) ▸ ⟨a, rfl⟩))
    let fW := IsClosedImmersion.lift (compι C) (ιY W ≫ f) hker
    have hfW_fac : fW ≫ compι C = ιY W ≫ f := IsClosedImmersion.lift_fac _ _ hker
    have : IsProper (fW ≫ compι C) :=
      hfW_fac.symm ▸ MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
    have : IsProper fW := IsProper.of_comp fW (compι C); have : IsRegular (GY W) := by
      have := isIso_compι_restrict W; have hpre : ιY W ⁻¹ᵁ OY = ⊤ := eq_top_iff.mpr fun a _ ↦
        show ιY W a ∈ (OY : Set Y) by rw [hY_W_open W]; exact (range_compι W) ▸ ⟨a, rfl⟩
      have : IsRegular (OY : Scheme.{u}) := IsRegular.of_isOpenImmersion OY.ι
      have : IsRegular ((ιY W ⁻¹ᵁ OY : _).toScheme) := IsRegular.of_isOpenImmersion (ιY W ∣_ OY)
      exact IsRegular.of_isOpenImmersion
        ((GY W).topIso.symm ≪≫ eqToIso (congrArg Scheme.Opens.toScheme hpre.symm)).hom
    let VC : X.Opens := V ⊓ X.irreducibleComponentOpen C.1; let UC := compι C ⁻¹ᵁ VC
    have hη_UC : fW (genericPoint (GY W)) ∈ (UC : Set _) := by
      have hpt : compι C (fW (genericPoint (GY W))) = f (ηY W) :=
        congrArg (fun h : GY W ⟶ X ↦ h (genericPoint (GY W))) hfW_fac
      change compι C (fW (genericPoint (GY W))) ∈ VC; rw [hpt]
      exact ⟨hηY_V W, fun ⟨C', ⟨hC', hne⟩, hmem⟩ ↦ hne (C.2.eq_of_le hC'.1
        (closure_minimal (Set.singleton_subset_iff.mpr hmem)
          (isClosed_of_mem_irreducibleComponents C' hC'))).symm⟩
    have hfW_iso_UC : IsIso (fW ∣_ UC) := by
      have := isIso_compι_restrict_le C (inf_le_right : VC ≤ _); have : IsIso (f ∣_ VC) :=
        f.le_maxIsoOpen_iff.mp (inf_le_left.trans (f.le_maxIsoOpen_iff.mpr hfV_iso))
      have : IsIso (ιY W ∣_ (f ⁻¹ᵁ VC)) := isIso_compι_restrict_le W fun y hy ↦ by
        change y ∈ (OY : Set Y); rw [hY_W_open W]; let W' : irreducibleComponents Y :=
          ⟨irreducibleComponent y, irreducibleComponent_mem_irreducibleComponents y⟩
        have hW'C : mapComp W' = C := by
          by_contra hne
          exact hy.2 ⟨(mapComp W').1, ⟨(mapComp W').2, fun h ↦ hne (Subtype.ext h)⟩,
            mem_closure_image_singleton f ((hηY_gen W').def ▸ mem_irreducibleComponent)⟩
        exact (eComp.injective hW'C) ▸ mem_irreducibleComponent
      have hpre_eq : fW ⁻¹ᵁ UC = ιY W ⁻¹ᵁ f ⁻¹ᵁ VC := by
        dsimp only [UC]; rw [← Scheme.Hom.comp_preimage, hfW_fac, Scheme.Hom.comp_preimage]
      have hcomp_eq : (fW ∣_ UC) ≫ (compι C ∣_ VC) =
          eqToHom (congrArg Scheme.Opens.toScheme hpre_eq) ≫ (ιY W ∣_ (f ⁻¹ᵁ VC)) ≫ (f ∣_ VC) := by
        apply (IsOpenImmersion.mono VC.ι).right_cancellation
        rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, morphismRestrict_ι,
          Category.assoc, Category.assoc, Category.assoc, morphismRestrict_ι,
          ← Category.assoc (ιY W ∣_ _), morphismRestrict_ι, Category.assoc,
          ← Category.assoc (eqToHom _), eqToHom_comp_opens_ι hpre_eq, hfW_fac]
      have : IsIso ((fW ∣_ UC) ≫ (compι C ∣_ VC)) := by rw [hcomp_eq]; infer_instance
      exact IsIso.of_isIso_comp_right (fW ∣_ UC) (compι C ∣_ VC)
    have : IsBirational fW := ⟨⟨UC, UC.isOpen.dense (X := compObj C) ⟨_, hη_UC⟩,
      (fW ⁻¹ᵁ UC).isOpen.dense (X := GY W) ⟨genericPoint (GY W), hη_UC⟩, hfW_iso_UC⟩⟩
    have : IsDesingularization fW := { toIsModification := IsBirational.isModification fW }
    have : IsLocallyNoetherian (compObj C) := LocallyOfFiniteType.isLocallyNoetherian (compι C)
    have hdimC : topologicalKrullDim (compObj C) ≤ 1 :=
      (compι C).isClosedEmbedding.isInducing.topologicalKrullDim_le.trans hdim
    exact ⟨(compObj C).liftNormalizationIso hdimC fW,
      by rw [← Category.assoc, Scheme.liftNormalizationIso_hom_fromNormalization, hfW_fac]⟩
  choose eW heW using hlift
  let F : irreducibleComponents X → Scheme.{u} := fun C ↦ (compObj C).normalization
  let eSum : (∐ GY : Scheme.{u}) ≅ (∐ F) :=
    Sigma.mapIso (g := F ∘ eComp) eW ≪≫ Sigma.reindex eComp F
  let e : Y ≅ reducedNormalization X := eY.symm ≪≫ eSum
  have he_fac : e.hom ≫ fromReducedNormalization X = f := by
    change (eY.inv ≫ eSum.hom) ≫ Sigma.desc _ = f
    rw [← Iso.cancel_iso_hom_left eY, Category.assoc, Iso.hom_inv_id_assoc]
    apply Sigma.hom_ext; intro W; dsimp only [eSum, eY, asIso_hom]
    rw [Iso.trans_hom, Category.assoc, Sigma.ι_mapIso_hom_assoc, Sigma.ι_reindex_hom_assoc,
      Sigma.ι_comp_desc, ← Category.assoc (Sigma.ι GY W), Sigma.ι_comp_desc]; exact heW W
  exact ⟨e, he_fac, fun e₁ he₁ ↦ Iso.ext
    (IsStrongResolution.eq_of_comp_eq_of_dense_preimage_regularLocus (fromReducedNormalization X)
      hopen ((IsModification.toIsBirational (f := f)).dense_preimage (W := ⟨X.regularLocus, hopen⟩)
        (Scheme.dense_regularLocus_of_isReduced X)) he₁ he_fac)⟩

/-- **Canonical Functorial Resolution of Reduced Quasi-Projective Curves in Characteristic Zero**
(Hironaka 1964; Bierstone--Milman 1997; Kollár 2007, Chapter 3): for every reduced quasi-projective
scheme `X` of dimension `≤ 1` over a characteristic-zero field `k`, `fromReducedNormalization X` is
a canonical finite projective strong resolution with smooth source and isomorphism over
`smoothLocus`, satisfying canonical uniqueness, Cartesian smooth/étale functoriality with
composition law, and unique lifting of arbitrary-universe group actions `Γ : Type v`. -/
theorem functorial_resolution_charZero (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))] [IsReduced X]
    [IsQuasiProjective (X ↘ Spec (.of k))] (hdim : topologicalKrullDim X ≤ 1) :
    let : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    let : (reducedNormalization X).Over (Spec (.of k)) :=
      ⟨fromReducedNormalization X ≫ (X ↘ Spec (.of k))⟩
    let ν : Over.mk (reducedNormalization X ↘ Spec (.of k)) ⟶ Over.mk (X ↘ Spec (.of k)) :=
      Over.homMk (fromReducedNormalization X) rfl
    Smooth (reducedNormalization X ↘ Spec (.of k)) ∧
    IsStrongResolution (fromReducedNormalization X) ∧
    IsFinite (fromReducedNormalization X) ∧ IsProjective (fromReducedNormalization X) ∧
    IsIso (fromReducedNormalization X ∣_ (X ↘ Spec (.of k)).smoothLocus) ∧
    (∀ (Y : Scheme.{u}) (f : Y ⟶ X) [IsDesingularization f],
      ∃! e : Y ≅ reducedNormalization X, e.hom ≫ fromReducedNormalization X = f) ∧
    (∀ (U : Scheme.{u}) [Scheme.Over U (Spec (.of k))] [IsReduced U]
      [IsQuasiProjective (U ↘ Spec (.of k))] (_hdimU : topologicalKrullDim U ≤ 1)
      (φ : U ⟶ X) [φ.IsOver (Spec (.of k))] [Smooth φ],
      let : IsNoetherian U := isNoetherian_of_finiteType (U ↘ Spec (.of k))
      (∃! φtilde : reducedNormalization U ⟶ reducedNormalization X,
        φtilde ≫ fromReducedNormalization X = fromReducedNormalization U ≫ φ) ∧
      (∀ φtilde : reducedNormalization U ⟶ reducedNormalization X,
        φtilde ≫ fromReducedNormalization X = fromReducedNormalization U ≫ φ →
        IsPullback (fromReducedNormalization U) φtilde φ (fromReducedNormalization X) ∧
        Smooth φtilde ∧ (Etale φ → Etale φtilde))) ∧
    (∀ (W U : Scheme.{u}) [Scheme.Over W (Spec (.of k))] [Scheme.Over U (Spec (.of k))]
      [IsReduced W] [IsReduced U] [IsQuasiProjective (W ↘ Spec (.of k))]
      [IsQuasiProjective (U ↘ Spec (.of k))] (_hdimW : topologicalKrullDim W ≤ 1)
      (_hdimU : topologicalKrullDim U ≤ 1) (ψ : W ⟶ U) (φ : U ⟶ X)
      [ψ.IsOver (Spec (.of k))] [φ.IsOver (Spec (.of k))] [Smooth ψ] [Smooth φ],
      let : IsNoetherian W := isNoetherian_of_finiteType (W ↘ Spec (.of k))
      let : IsNoetherian U := isNoetherian_of_finiteType (U ↘ Spec (.of k))
      ∀ (ψtilde : reducedNormalization W ⟶ reducedNormalization U)
        (φtilde : reducedNormalization U ⟶ reducedNormalization X)
        (θ : reducedNormalization W ⟶ reducedNormalization X),
        ψtilde ≫ fromReducedNormalization U = fromReducedNormalization W ≫ ψ →
        φtilde ≫ fromReducedNormalization X = fromReducedNormalization U ≫ φ →
        θ ≫ fromReducedNormalization X = fromReducedNormalization W ≫ (ψ ≫ φ) →
        θ = ψtilde ≫ φtilde) ∧
    (∀ (Γ : Type v) [Group Γ] (ρ : Γ →* Aut (Over.mk (X ↘ Spec (.of k)))),
      ∃! ρ' : Γ →* Aut (Over.mk (reducedNormalization X ↘ Spec (.of k))),
        ∀ g : Γ, (ρ' g).asIso.hom ≫ ν = ν ≫ (ρ g).asIso.hom) := by
  let : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  let νX := fromReducedNormalization X
  let : (reducedNormalization X).Over (Spec (.of k)) := ⟨νX ≫ (X ↘ Spec (.of k))⟩
  have hν_over : νX.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsNagataScheme X := IsNagataScheme.of_locallyOfFiniteType_field (X ↘ Spec (.of k))
  have hopenX : IsOpen X.regularLocus := (X ↘ Spec (.of k)).isOpen_regularLocus_of_perfectField
  have hsrX := isStrongResolution_fromReducedNormalization X hopenX hdim
  have hfinX := isFinite_fromReducedNormalization X
  have ⟨hsmX, hsmX_iso⟩ := smooth_of_isStrongResolution_charZero k νX
  have hlift (U : Scheme.{u}) [Scheme.Over U (Spec (.of k))] [IsReduced U]
      [IsQuasiProjective (U ↘ Spec (.of k))] (hdimU : topologicalKrullDim U ≤ 1)
      (φ : U ⟶ X) [φ.IsOver (Spec (.of k))] [Smooth φ] :
      let : IsNoetherian U := isNoetherian_of_finiteType (U ↘ Spec (.of k))
      (∃! φtilde : reducedNormalization U ⟶ reducedNormalization X,
        φtilde ≫ νX = fromReducedNormalization U ≫ φ) ∧
      (∀ φtilde : reducedNormalization U ⟶ reducedNormalization X,
        φtilde ≫ νX = fromReducedNormalization U ≫ φ →
        IsPullback (fromReducedNormalization U) φtilde φ νX ∧
        Smooth φtilde ∧ (Etale φ → Etale φtilde)) := by
    let : IsNoetherian U := isNoetherian_of_finiteType (U ↘ Spec (.of k))
    let νU := fromReducedNormalization U
    have : IsNagataScheme U := IsNagataScheme.of_locallyOfFiniteType_field (U ↘ Spec (.of k))
    have hopenU : IsOpen U.regularLocus := (U ↘ Spec (.of k)).isOpen_regularLocus_of_perfectField
    have hsrU := isStrongResolution_fromReducedNormalization U hopenU hdimU
    have : IsRegular (reducedNormalization U) := IsDesingularization.isRegular_source (f := νU)
    have : IsReduced (reducedNormalization U) :=
      Scheme.isReduced_of_regularLocus_eq_univ (reducedNormalization U).regularLocus_eq_univ
    let π' := pullback.fst φ νX; let φ' := pullback.snd φ νX
    have hpb : IsPullback π' φ' φ νX := IsPullback.of_hasPullback _ _
    have hφ'_sm : Smooth φ' := MorphismProperty.of_isPullback hpb inferInstance
    have : IsRegular (reducedNormalization X) := IsDesingularization.isRegular_source (f := νX)
    have : IsRegular (pullback φ νX) := IsRegular.of_smooth φ'
    have : IsDesingularization π' := { toIsModification := isModification_of_isPullback_smooth hpb }
    obtain ⟨e, he, -⟩ :=
      existsUnique_iso_reducedNormalization_of_isDesingularization U hopenU hdimU π'
    let φtilde₀ : reducedNormalization U ⟶ reducedNormalization X := e.inv ≫ φ'
    have hφ₀_comm : φtilde₀ ≫ νX = νU ≫ φ := by
      dsimp only [φtilde₀]
      rw [Category.assoc, ← hpb.w, ← Category.assoc, (Iso.inv_comp_eq e).mpr he.symm]
    have hdense : Dense ((νU ≫ φ) ⁻¹' X.regularLocus) := by
      have h1 : Dense (νU ⁻¹' (φ ⁻¹' X.regularLocus)) :=
        (IsModification.toIsBirational (f := νU)).dense_preimage
          (W := φ ⁻¹ᵁ ⟨X.regularLocus, hopenX⟩)
          ((Scheme.dense_regularLocus_of_isReduced X).preimage φ.isOpenMap)
      exact h1
    have huniq (ψ : reducedNormalization U ⟶ reducedNormalization X) (hψ : ψ ≫ νX = νU ≫ φ) :
        ψ = φtilde₀ :=
      IsStrongResolution.eq_of_comp_eq_of_dense_preimage_regularLocus νX hopenX hdense hψ hφ₀_comm
    refine ⟨⟨φtilde₀, hφ₀_comm, huniq⟩, fun ψ hψ ↦ ?_⟩
    rw [huniq ψ hψ]; exact ⟨hpb.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [he]) (by simp [φtilde₀]) (by simp) (by simp),
      MorphismProperty.comp_mem _ _ _ inferInstance hφ'_sm, fun het ↦
        have : Etale φ' := MorphismProperty.of_isPullback hpb het
        MorphismProperty.comp_mem _ _ _ inferInstance this⟩
  refine ⟨hsmX, hsrX, hfinX, isProjective_of_isFinite νX, hsmX_iso,
    fun Y f _ ↦ existsUnique_iso_reducedNormalization_of_isDesingularization X hopenX hdim f,
    hlift, fun W U _ _ _ _ _ _ hdimW _ ψ φ _ _ _ _ ψtilde φtilde θ hψ hφ hθ ↦ ?_, fun Γ _ ρ ↦ ?_⟩
  · let : IsNoetherian W := isNoetherian_of_finiteType (W ↘ Spec (.of k))
    have : Smooth (ψ ≫ φ) := MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
    obtain ⟨⟨_, _, hu⟩, -⟩ := hlift W hdimW (ψ ≫ φ); exact (hu θ hθ).trans (hu (ψtilde ≫ φtilde)
      (by dsimp only; rw [Category.assoc, hφ, ← Category.assoc, hψ, Category.assoc])).symm
  · refine existsUnique_autHom_of_isStrongResolution k νX ρ fun g ↦ ?_
    let fg : X ⟶ X := (ρ g).asIso.hom.left
    have : IsIso fg := inferInstanceAs (IsIso ((Over.forget (Spec (.of k))).mapIso (ρ g).asIso).hom)
    have : fg.IsOver (Spec (.of k)) := ⟨Over.w (ρ g).asIso.hom⟩
    obtain ⟨⟨g', hg', -⟩, -⟩ := hlift X hdim fg; exact ⟨g', hg'⟩

/-- **Projective Strong Resolution of Surfaces in Characteristic Zero with Exact Étale Pullback**
(Hironaka 1964, Main Theorem I; Lipman 1978): every reduced quasi-projective variety `X` of
dimension `≤ 2` over a characteristic-zero field `k` admits a projective strong resolution
`π : Y ⟶ X` with smooth source, isomorphism over `smoothLocus`, RNC exceptional divisor `E`
cutting out `π.exceptionalLocus`, exact étale pullback stability, and lift uniqueness. -/
theorem surface_strongResolution_etalePullback_charZero (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))] [IsReduced X]
    [IsQuasiProjective (X ↘ Spec (.of k))] (hdim : topologicalKrullDim X ≤ 2) :
    ∃ (Y : Scheme.{u}) (_ : Scheme.Over Y (Spec (.of k)))
      (π : Y ⟶ X) (_ : π.IsOver (Spec (.of k))) (E : Y.IdealSheafData),
      Smooth (Y ↘ Spec (.of k)) ∧ IsStrongResolution π ∧ IsProjective π ∧
      IsIso (π ∣_ (X ↘ Spec (.of k)).smoothLocus) ∧ E.IsRegularNormalCrossings ∧
      (E.support : Set Y) = π.exceptionalLocus ∧
      (∀ (U : Scheme.{u}) [Scheme.Over U (Spec (.of k))] (φ : U ⟶ X) [φ.IsOver (Spec (.of k))]
        [Etale φ],
        ∃ (Y' : Scheme.{u}) (_ : Scheme.Over Y' (Spec (.of k))) (π' : Y' ⟶ U)
          (_ : π'.IsOver (Spec (.of k))) (φ' : Y' ⟶ Y) (_ : φ'.IsOver (Spec (.of k)))
          (_ : LocallyOfFinitePresentation (U ↘ Spec (.of k))),
          Etale φ' ∧ IsPullback π' φ' φ π ∧ Smooth (Y' ↘ Spec (.of k)) ∧
          IsStrongResolution π' ∧ IsIso (π' ∣_ (U ↘ Spec (.of k)).smoothLocus) ∧
          (E.comap φ').IsRegularNormalCrossings ∧
          ((E.comap φ').support : Set Y') = π'.exceptionalLocus) ∧
      (∀ (Z : Scheme.{u}) [IsReduced Z] (g : Z ⟶ X),
        Dense (g ⁻¹' ((X ↘ Spec (.of k)).smoothLocus : Set X)) →
        ∀ h₁ h₂ : Z ⟶ Y, h₁ ≫ π = g → h₂ ≫ π = g → h₁ = h₂) := by
  have : IsSeparated (X ↘ Spec (.of k)) := isSeparated_of_isQuasiProjective (X ↘ Spec (.of k))
  have : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from (X ↘ Spec (.of k))]
    exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have : IsExcellentScheme X :=
    isExcellentScheme_of_locallyOfFiniteType_charZero_dim_le_two k X hdim
  obtain ⟨Y, π, E, -, -, -, -, hπ_sr, hπ_proj, hE_rnc, hE_exc, -⟩ :=
    lipman_surface_logResolution_of_oracles X hdim (Fin.elim0 : Fin 0 → X.IdealSheafData)
      (fun j ↦ j.elim0) localCompleteNormalSurfaceBlowupOracle
      (fun _ _ _ hdimY J hJ ↦ exists_pointBlowupTower_principalization hdimY J hJ)
      (fun _ _ _ _ hdimY hN1 D hD ↦ exists_pointBlowupTower_isRegularNormalCrossings hdimY hN1 D hD)
  let : Y.Over (Spec (.of k)) := ⟨π ≫ (X ↘ Spec (.of k))⟩
  have hπ_over : π.IsOver (Spec (.of k)) := ⟨rfl⟩
  have ⟨hY_sm, hπ_sm_iso⟩ := smooth_of_isStrongResolution_charZero k π
  exact ⟨Y, inferInstance, π, hπ_over, E, hY_sm, hπ_sr, hπ_proj, hπ_sm_iso, hE_rnc, hE_exc,
    fun U _ φ _ _ ↦ strongResolution_pullback_of_etale_charZero k π E hE_rnc hE_exc φ,
    fun Z _ g hdense h₁ h₂ hh₁ hh₂ ↦ strongResolution_lift_unique k π hdense hh₁ hh₂⟩

/-- **Canonical equivariant resolution of integral quasi-projective curves**: for any integral
quasi-projective curve `X` over a characteristic-zero field `k`, `X.fromNormalization` is a finite
projective strong resolution lifting every `Γ`-action (`Γ : Type v`) uniquely. -/
theorem canonical_equivariant_curve_resolution_charZero (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))] [IsIntegral X]
    [IsQuasiProjective (X ↘ Spec (.of k))] (hdim : topologicalKrullDim X ≤ 1) :
    let : X.normalization.Over (Spec (.of k)) := ⟨X.fromNormalization ≫ (X ↘ Spec (.of k))⟩
    let ν : Over.mk (X.normalization ↘ Spec (.of k)) ⟶ Over.mk (X ↘ Spec (.of k)) :=
      Over.homMk X.fromNormalization rfl
    Smooth (X.normalization ↘ Spec (.of k)) ∧ IsStrongResolution X.fromNormalization ∧
    IsFinite X.fromNormalization ∧ IsProjective X.fromNormalization ∧
    IsIso (X.fromNormalization ∣_ (X ↘ Spec (.of k)).smoothLocus) ∧
    ∀ (Γ : Type v) [Group Γ] (ρ : Γ →* Aut (Over.mk (X ↘ Spec (.of k)))),
      ∃! ρ' : Γ →* Aut (Over.mk (X.normalization ↘ Spec (.of k))),
        ∀ g : Γ, (ρ' g).asIso.hom ≫ ν = ν ≫ (ρ g).asIso.hom := by
  let : X.normalization.Over (Spec (.of k)) := ⟨X.fromNormalization ≫ (X ↘ Spec (.of k))⟩
  have hν_over : X.fromNormalization.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsNagataScheme X := IsNagataScheme.of_locallyOfFiniteType_field (X ↘ Spec (.of k))
  have hsr := IsNagataScheme.isStrongResolution_fromNormalization X hdim
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have ⟨hsm, hsm_iso⟩ := smooth_of_isStrongResolution_charZero k X.fromNormalization
  refine ⟨hsm, hsr, inferInstance, isProjective_of_isFinite X.fromNormalization, hsm_iso,
    fun Γ _ ρ ↦ existsUnique_autHom_of_isStrongResolution k X.fromNormalization ρ fun g ↦ ?_⟩
  let fg : X ⟶ X := (ρ g).asIso.hom.left
  have : IsIso fg := inferInstanceAs (IsIso ((Over.forget (Spec (.of k))).mapIso (ρ g).asIso).hom)
  have : IsDominant (X.fromNormalization ≫ fg) := ⟨by
    change DenseRange (fg ∘ X.fromNormalization)
    exact DenseRange.comp (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso
      (asIso fg))).surjective.denseRange (IsDominant.denseRange (f := X.fromNormalization))
      fg.continuous⟩
  exact ⟨(X.fromNormalization ≫ fg).liftNormalization,
    Scheme.Hom.liftNormalization_fromNormalization _⟩

/-! ### 4. Concrete Ground Examples and Drop-One Sharpness Obstructions -/

private lemma isQuasiProjective_affinePlane_rat :
    IsQuasiProjective (Spec (.of (MvPolynomial (Fin 2) ℚ)) ↘ Spec (.of ℚ)) := by
  let Q1 := Polynomial ℚ; let A1 : Scheme.{0} := Spec (.of Q1)
  let f1 : A1 ⟶ Spec (.of ℚ) := Spec.map (CommRingCat.ofHom (algebraMap ℚ Q1))
  let C := (projectiveLine.denseCompactification ℚ).obj
  let : C.Xbar.Over (Spec (.of ℚ)) := ⟨C.p⟩; let pProj := C.Xbar ↘ Spec (.of ℚ)
  have : IsProjective (C.Xbar ↘ Spec (.of ℚ)) := by
    change IsProjective C.p; rw [projectiveLine.denseCompactification_p]; infer_instance
  have hjp : C.j ≫ pProj = f1 := C.obj.ι_π
  have : IsProjective (pullback.fst pProj pProj ≫ pProj) := IsProjective.pullback_spec
  let j2 := pullback.map f1 f1 pProj pProj C.j C.j (𝟙 _)
    (by simpa using hjp.symm) (by simpa using hjp.symm)
  have hj2_open : IsOpenImmersion j2 := by
    let m₁ := pullback.map f1 f1 pProj f1 C.j (𝟙 A1) (𝟙 _) (by simpa using hjp.symm) (by simp)
    let m₂ := pullback.map pProj f1 pProj pProj (𝟙 C.Xbar) C.j (𝟙 _) (by simp)
      (by simpa using hjp.symm)
    have : IsOpenImmersion m₁ := MorphismProperty.of_isPullback (IsPullback.of_right
      (h₁₂ := pullback.snd pProj f1) (h₂₂ := pProj)
      (by rw [hjp]; simpa [m₁] using (IsPullback.of_hasPullback f1 f1).flip) (by simp [m₁])
      (IsPullback.of_hasPullback pProj f1).flip).flip inferInstance
    have : IsOpenImmersion m₂ := MorphismProperty.of_isPullback (IsPullback.of_right
      (h₁₂ := pullback.fst pProj pProj) (h₂₂ := pProj)
      (by rw [hjp]; simpa [m₂] using IsPullback.of_hasPullback pProj f1) (by simp [m₂])
      (IsPullback.of_hasPullback pProj pProj)).flip inferInstance
    rw [show j2 = m₁ ≫ m₂ by apply pullback.hom_ext <;> simp [j2, m₁, m₂]]
    exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have hfac : j2 ≫ (pullback.fst pProj pProj ≫ pProj) = pullback.fst f1 f1 ≫ f1 := by
    rw [← Category.assoc, pullback.lift_fst, Category.assoc]; exact congrArg (_ ≫ ·) hjp
  have : QuasiCompact (j2 ≫ (pullback.fst pProj pProj ≫ pProj)) := hfac.symm ▸ inferInstance
  have : QuasiCompact j2 := QuasiCompact.of_comp j2 (pullback.fst pProj pProj ≫ pProj)
  have : IsQuasiProjective (pullback.fst f1 f1 ≫ f1) :=
    hfac ▸ IsQuasiProjective.of_isOpenImmersion_isProjective j2 _
  let ePoly : (Q1 ⊗[ℚ] Q1) ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    (polyEquivTensor ℚ Q1).symm.trans ((MvPolynomial.finSuccEquiv ℚ 1).trans
      (Polynomial.mapAlgEquiv ((MvPolynomial.finSuccEquiv ℚ 0).trans
        (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv ℚ (Fin 0)))))).symm
  let eSpec := Scheme.Spec.mapIso ePoly.toRingEquiv.toCommRingCatIso.op ≪≫
    (pullbackSpecIso ℚ Q1 Q1).symm
  rw [← (by
    dsimp only [eSpec, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    rw [Category.assoc, ← Category.assoc (pullbackSpecIso ℚ _ _).inv,
      pullbackSpecIso_inv_fst ℚ Q1 Q1, specOverSpec_over]
    dsimp only [f1]; change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro q; exact ePoly.commutes q :
    eSpec.hom ≫ (pullback.fst f1 f1 ≫ f1) = Spec (.of (MvPolynomial (Fin 2) ℚ)) ↘ Spec (.of ℚ))]
  exact IsQuasiProjective.comp_immersion eSpec.hom _

private lemma isQuasiProjective_of_surjective_mvPolynomial_two {A : Type} [CommRing A]
    [Algebra ℚ A] (φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] A) (hφ : Function.Surjective φ) :
    IsQuasiProjective (Spec (.of A) ↘ Spec (.of ℚ)) := by
  have := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom φ.toRingHom) hφ
  have := isQuasiProjective_affinePlane_rat; have hfac : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      (Spec (.of (MvPolynomial (Fin 2) ℚ)) ↘ Spec (.of ℚ)) = Spec (.of A) ↘ Spec (.of ℚ) := by
    rw [specOverSpec_over, specOverSpec_over, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro q; exact φ.commutes q
  rw [← hfac]; exact IsQuasiProjective.comp_immersion _ _

private lemma isQuasiProjective_cuspidalSubalgebraRat :
    IsQuasiProjective (Spec (.of cuspidalSubalgebraRat) ↘ Spec (.of ℚ)) := by
  let x2 : cuspidalSubalgebraRat := ⟨Polynomial.X ^ 2, Algebra.subset_adjoin (by simp)⟩
  let x3 : cuspidalSubalgebraRat := ⟨Polynomial.X ^ 3, Algebra.subset_adjoin (by simp)⟩
  let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] cuspidalSubalgebraRat := MvPolynomial.aeval ![x2, x3]
  refine isQuasiProjective_of_surjective_mvPolynomial_two φ fun ⟨p, hp⟩ ↦ ?_
  rw [cuspidalSubalgebraRat_def] at hp
  obtain ⟨_, ⟨g, rfl⟩, hzp⟩ : p ∈ (φ.range.map cuspidalSubalgebraRat.val) :=
    Algebra.adjoin_induction (fun y hy ↦ by
      rcases hy with rfl | rfl
      · exact ⟨x2, ⟨MvPolynomial.X 0, by simp [φ]⟩, rfl⟩
      · exact ⟨x3, ⟨MvPolynomial.X 1, by simp [φ]⟩, rfl⟩)
      (fun q ↦ ⟨algebraMap ℚ _ q, ⟨MvPolynomial.C q, by simp [φ]⟩, rfl⟩)
      (fun _ _ _ _ ↦ Subalgebra.add_mem _) (fun _ _ _ _ ↦ Subalgebra.mul_mem _) hp
  exact ⟨g, Subtype.ext hzp⟩

/-- **Concrete canonical functorial and equivariant resolution of the split nodal plane curve**
`Spec ℚ[x, y]/(xy)` (exact dimension `1`), with unique nontrivial lift of the explicit branch-swap
involution `(x, y) ↦ (y, x)`. -/
theorem splitNode_functorial_resolution_rat :
    let X : Scheme.{0} := Spec (.of (TauCeti.NodeAlgebra ℚ 0))
    have : IsReduced X := exists_nontrivial_strongResolution_snc_splitNodeRat.2.1
    have : IsNoetherianRing (TauCeti.NodeAlgebra ℚ 0) :=
      Algebra.FiniteType.isNoetherianRing ℚ (TauCeti.NodeAlgebra ℚ 0)
    let : (reducedNormalization X).Over (Spec (.of ℚ)) :=
      ⟨fromReducedNormalization X ≫ (X ↘ Spec (.of ℚ))⟩
    let ν : Over.mk (reducedNormalization X ↘ Spec (.of ℚ)) ⟶ Over.mk (X ↘ Spec (.of ℚ)) :=
      Over.homMk (fromReducedNormalization X) rfl
    let sw : TauCeti.NodeAlgebra ℚ 0 →ₐ[ℚ] TauCeti.NodeAlgebra ℚ 0 :=
      TauCeti.NodeAlgebra.lift (0 : ℚ) (TauCeti.NodeAlgebra.coord (0 : ℚ) 1)
        (TauCeti.NodeAlgebra.coord (0 : ℚ) 0)
        (by rw [mul_comm, TauCeti.NodeAlgebra.coord_zero_mul_coord_one])
    IsReduced X ∧ IsQuasiProjective (X ↘ Spec (.of ℚ)) ∧ topologicalKrullDim X = 1 ∧
    ¬ IsRegular X ∧ ¬ IsIso (fromReducedNormalization X) ∧
    Smooth (reducedNormalization X ↘ Spec (.of ℚ)) ∧
    IsStrongResolution (fromReducedNormalization X) ∧ IsFinite (fromReducedNormalization X) ∧
    IsProjective (fromReducedNormalization X) ∧
    IsIso (fromReducedNormalization X ∣_ (X ↘ Spec (.of ℚ)).smoothLocus) ∧
    (∀ (Γ : Type v) [Group Γ] (ρ : Γ →* Aut (Over.mk (X ↘ Spec (.of ℚ)))),
      ∃! ρ' : Γ →* Aut (Over.mk (reducedNormalization X ↘ Spec (.of ℚ))),
        ∀ g : Γ, (ρ' g).asIso.hom ≫ ν = ν ≫ (ρ g).asIso.hom) ∧
    (sw (TauCeti.NodeAlgebra.coord (0 : ℚ) 0) = TauCeti.NodeAlgebra.coord (0 : ℚ) 1 ∧
      sw (TauCeti.NodeAlgebra.coord (0 : ℚ) 1) = TauCeti.NodeAlgebra.coord (0 : ℚ) 0 ∧
      ∃ σ : Aut (Over.mk (X ↘ Spec (.of ℚ))),
        σ.asIso.hom.left = Spec.map (CommRingCat.ofHom sw.toRingHom) ∧
        σ ≠ 1 ∧ σ * σ = 1 ∧
        ∃! σ' : Aut (Over.mk (reducedNormalization X ↘ Spec (.of ℚ))),
          σ' ≠ 1 ∧ σ' * σ' = 1 ∧ σ'.asIso.hom ≫ ν = ν ≫ σ.asIso.hom) := by
  dsimp only; let N := TauCeti.NodeAlgebra ℚ 0; let X : Scheme.{0} := Spec (.of N)
  have hred : IsReduced X := exists_nontrivial_strongResolution_snc_splitNodeRat.2.1
  have : IsNoetherianRing N := Algebra.FiniteType.isNoetherianRing ℚ N
  have hqp := isQuasiProjective_of_surjective_mvPolynomial_two
    (TauCeti.NodeAlgebra.mk (0 : ℚ)) (TauCeti.NodeAlgebra.mk_surjective (0 : ℚ))
  let νX := fromReducedNormalization X
  let : (reducedNormalization X).Over (Spec (.of ℚ)) := ⟨νX ≫ (X ↘ Spec (.of ℚ))⟩
  have hnreg := not_isRegular_spec_nodeAlgebra_rat
  have hdim_eq := topologicalKrullDim_spec_nodeAlgebra_rat_eq_one
  obtain ⟨hsm, hsr, hfin, hproj, hsm_iso, -, hlift, hcomp, heq⟩ :=
    functorial_resolution_charZero.{0, v} ℚ X hdim_eq.le
  let sw := TauCeti.NodeAlgebra.lift (0 : ℚ) (TauCeti.NodeAlgebra.coord (0 : ℚ) 1)
    (TauCeti.NodeAlgebra.coord (0 : ℚ) 0)
    (by rw [mul_comm, TauCeti.NodeAlgebra.coord_zero_mul_coord_one])
  have hsw_sq : sw.comp sw = AlgHom.id ℚ _ := by ext <;> simp [sw]
  let fsw : X ⟶ X := Spec.map (CommRingCat.ofHom sw.toRingHom); have hfsw_sq : fsw ≫ fsw = 𝟙 X := by
    dsimp only [fsw]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show sw.toRingHom.comp sw.toRingHom = RingHom.id _ from congrArg AlgHom.toRingHom hsw_sq]
    exact Spec.map_id _
  have hfsw_over : fsw ≫ (X ↘ Spec (.of ℚ)) = X ↘ Spec (.of ℚ) := by
    dsimp only [fsw]; rw [specOverSpec_over, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro q; exact sw.commutes q
  have : IsIso fsw := ⟨fsw, hfsw_sq, hfsw_sq⟩; have : fsw.IsOver (Spec (.of ℚ)) := ⟨hfsw_over⟩
  let OX := Over.mk (X ↘ Spec (.of ℚ)); let OY := Over.mk (reducedNormalization X ↘ Spec (.of ℚ))
  let σ : Aut OX := Aut.of ⟨Over.homMk fsw hfsw_over, Over.homMk fsw hfsw_over,
    Over.OverMorphism.ext hfsw_sq, Over.OverMorphism.ext hfsw_sq⟩
  have hσ_ne : σ ≠ 1 := fun h1 ↦ by
    have hf1 : fsw = 𝟙 X := congrArg (fun a : Aut OX ↦ a.asIso.hom.left) h1
    have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom sw.toRingHom)
    have happ : (Spec.map (CommRingCat.ofHom sw.toRingHom)).appTop = 𝟙 _ := by
      change fsw.appTop = 𝟙 _; rw [hf1]; simp
    rw [happ, Category.comp_id] at hnat
    have hsw1 : CommRingCat.ofHom sw.toRingHom = 𝟙 (CommRingCat.of (TauCeti.NodeAlgebra ℚ 0)) :=
      (cancel_mono (Scheme.ΓSpecIso (.of (TauCeti.NodeAlgebra ℚ 0))).inv).mp
        (hnat.trans (Category.id_comp _).symm)
    have hc01 : TauCeti.NodeAlgebra.coord (0 : ℚ) 1 = TauCeti.NodeAlgebra.coord (0 : ℚ) 0 := by
      simpa [sw] using ConcreteCategory.congr_hom hsw1 (TauCeti.NodeAlgebra.coord (0 : ℚ) 0)
    simpa using congrArg (TauCeti.NodeAlgebra.lift (0 : ℚ) (1 : ℚ) 0 (by simp)) hc01
  obtain ⟨⟨g', hg'_comm, hg'_uniq⟩, -⟩ := hlift X hdim_eq.le fsw
  have hg'_sq : g' ≫ g' = 𝟙 (reducedNormalization X) :=
    (hcomp X X hdim_eq.le hdim_eq.le fsw fsw g' g' (𝟙 _) hg'_comm hg'_comm
      (by rw [hfsw_sq, Category.id_comp, Category.comp_id])).symm
  have hg'_over : g' ≫ (reducedNormalization X ↘ Spec (.of ℚ)) =
      reducedNormalization X ↘ Spec (.of ℚ) := by
    change g' ≫ νX ≫ (X ↘ Spec (.of ℚ)) = _
    rw [← Category.assoc, hg'_comm, Category.assoc, hfsw_over]; rfl
  let σ' : Aut OY := Aut.of ⟨Over.homMk g' hg'_over, Over.homMk g' hg'_over,
    Over.OverMorphism.ext hg'_sq, Over.OverMorphism.ext hg'_sq⟩
  have hσ'_ne : σ' ≠ 1 := fun h1 ↦ hσ_ne (by
    have h1l : g' = 𝟙 _ := congrArg (fun a : Aut OY ↦ a.asIso.hom.left) h1
    have : IsSeparated (X ↘ Spec (.of ℚ)) := isSeparated_of_isQuasiProjective _
    exact Aut.ext (Iso.ext (Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated
      (X ↘ Spec (.of ℚ)) (f := fsw) (g := 𝟙 X) (by rw [Category.id_comp]; exact hfsw_over)
      νX (by simpa [h1l] using hg'_comm.symm)))))
  exact ⟨hred, hqp, hdim_eq, hnreg, fun _ ↦ hnreg (IsStrongResolution.isRegular_of_isIso νX),
    hsm, hsr, hfin, hproj, hsm_iso, heq,
    ⟨by simp, by simp, σ, rfl, hσ_ne, Aut.ext (Iso.ext (Over.OverMorphism.ext hfsw_sq)),
      σ', ⟨hσ'_ne, Aut.ext (Iso.ext (Over.OverMorphism.ext hg'_sq)),
        Over.OverMorphism.ext hg'_comm⟩,
      fun τ hτ ↦ Aut.ext (Iso.ext (Over.OverMorphism.ext
        (hg'_uniq τ.asIso.hom.left (congrArg Over.Hom.left hτ.2.2))))⟩⟩

/-- Canonical functorial and equivariant resolution of `Spec ℚ[t², t³]` (exact dimension `1`). -/
theorem cuspidalCurve_functorial_resolution_rat :
    let X : Scheme.{0} := Spec (.of cuspidalSubalgebraRat)
    have : LocallyOfFiniteType (X ↘ Spec (.of ℚ)) := by
      rw [specOverSpec_over, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact RingHom.finiteType_algebraMap.mpr (by
        rw [cuspidalSubalgebraRat_def]; exact Algebra.FiniteType.adjoin_of_finite (Set.toFinite _))
    have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of ℚ))
    let : (reducedNormalization X).Over (Spec (.of ℚ)) :=
      ⟨fromReducedNormalization X ≫ (X ↘ Spec (.of ℚ))⟩
    let ν : Over.mk (reducedNormalization X ↘ Spec (.of ℚ)) ⟶ Over.mk (X ↘ Spec (.of ℚ)) :=
      Over.homMk (fromReducedNormalization X) rfl
    IsIntegral X ∧ IsQuasiProjective (X ↘ Spec (.of ℚ)) ∧ topologicalKrullDim X = 1 ∧
    ¬ IsRegular X ∧ ¬ IsIso (fromReducedNormalization X) ∧
    Smooth (reducedNormalization X ↘ Spec (.of ℚ)) ∧
    IsStrongResolution (fromReducedNormalization X) ∧ IsFinite (fromReducedNormalization X) ∧
    IsProjective (fromReducedNormalization X) ∧
    IsIso (fromReducedNormalization X ∣_ (X ↘ Spec (.of ℚ)).smoothLocus) ∧
    ∀ (Γ : Type v) [Group Γ] (ρ : Γ →* Aut (Over.mk (X ↘ Spec (.of ℚ)))),
      ∃! ρ' : Γ →* Aut (Over.mk (reducedNormalization X ↘ Spec (.of ℚ))),
        ∀ g : Γ, (ρ' g).asIso.hom ≫ ν = ν ≫ (ρ g).asIso.hom := by
  dsimp only; let X : Scheme.{0} := Spec (.of cuspidalSubalgebraRat)
  have hqp := isQuasiProjective_cuspidalSubalgebraRat
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of ℚ))
  let : (reducedNormalization X).Over (Spec (.of ℚ)) :=
    ⟨fromReducedNormalization X ≫ (X ↘ Spec (.of ℚ))⟩
  have hnreg := not_isRegular_spec_cuspidalSubalgebraRat
  have hdim_eq := topologicalKrullDim_spec_cuspidalSubalgebraRat_eq_one
  obtain ⟨hsm, hsr, hfin, hproj, hsm_iso, -, -, -, heq⟩ :=
    functorial_resolution_charZero.{0, v} ℚ X hdim_eq.le
  exact ⟨inferInstance, hqp, hdim_eq, hnreg,
    fun _ ↦ hnreg (IsStrongResolution.isRegular_of_isIso (fromReducedNormalization X)),
    hsm, hsr, hfin, hproj, hsm_iso, heq⟩

/-- Non-reduced `dim = 0` finite scheme `Spec (DualNumber ℚ)` admits no desingularization. -/
theorem nonReduced_quasiProjective_resolution_obstruction :
    let X : Scheme.{0} := Spec (.of (DualNumber ℚ))
    IsFinite (X ↘ Spec (.of ℚ)) ∧ IsQuasiProjective (X ↘ Spec (.of ℚ)) ∧
    topologicalKrullDim X = 0 ∧ ¬ IsReduced X ∧
    ¬ ∃ (Y : Scheme.{0}) (π : Y ⟶ X), IsDesingularization π := by
  dsimp only; let X : Scheme.{0} := Spec (.of (DualNumber ℚ))
  have hfin : IsFinite (X ↘ Spec (.of ℚ)) := by
    rw [specOverSpec_over, IsFinite.SpecMap_iff]; exact RingHom.finite_algebraMap.mpr inferInstance
  have : IsProjective (X ↘ Spec (.of ℚ)) := isProjective_of_isFinite (X ↘ Spec (.of ℚ))
  have hdim : topologicalKrullDim X = 0 := by
    have : IsArtinianRing (DualNumber ℚ) := isArtinian_of_tower ℚ inferInstance
    change topologicalKrullDim (PrimeSpectrum (DualNumber ℚ)) = 0
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact le_antisymm (Ring.krullDimLE_iff.mp inferInstance) ringKrullDim_nonneg_of_nontrivial
  exact ⟨hfin, inferInstance, hdim, fun hred ↦ by
    have : _root_.IsReduced (DualNumber ℚ) := (affine_isReduced_iff (.of (DualNumber ℚ))).mp hred
    have heps : (DualNumber.eps : DualNumber ℚ) = 0 :=
      isNilpotent_iff_eq_zero.mp ⟨2, DualNumber.eps_pow_two⟩
    exact one_ne_zero (by simpa using congrArg TrivSqZeroExt.snd heps : (1 : ℚ) = 0),
    not_admitsDesingularization_of_regularLocus_eq_empty regularLocus_spec_dualNumberRat_eq_empty⟩

/-- Over imperfect `k = RatFunc (ZMod 2)`, `Spec (k[x]/(x² - t))` is integral, finite, and
quasi-projective of exact dimension `0`, yet admits no desingularization with smooth source. -/
theorem charP_imperfect_smoothResolution_obstruction :
    let k := RatFunc (ZMod 2)
    let P : Polynomial k := Polynomial.X ^ 2 - Polynomial.C (RatFunc.X : k)
    let L := AdjoinRoot P; let X : Scheme.{0} := Spec (.of L)
    IsIntegral X ∧ IsFinite (X ↘ Spec (.of k)) ∧ IsQuasiProjective (X ↘ Spec (.of k)) ∧
    topologicalKrullDim X = 0 ∧
    ¬ ∃ (Y : Scheme.{0}) (_ : Scheme.Over Y (Spec (.of k)))
      (π : Y ⟶ X) (_ : π.IsOver (Spec (.of k))),
      IsDesingularization π ∧ Smooth (Y ↘ Spec (.of k)) := by
  dsimp only; let k := RatFunc (ZMod 2)
  let P : Polynomial k := Polynomial.X ^ 2 - Polynomial.C (RatFunc.X : k)
  let L := AdjoinRoot P; let X : Scheme.{0} := Spec (.of L)
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C _ (by decide : 2 ≠ 0)
  have hP_deg : P.natDegree = 2 := Polynomial.natDegree_eq_of_degree_eq_some
    (Polynomial.degree_X_pow_sub_C (by decide) (RatFunc.X : k))
  have hP_irred : Irreducible P := by
    rw [hP_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
      Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    have hr2 : r ^ 2 = (RatFunc.X : k) := sub_eq_zero.mp (by
      simpa [P, Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_C] using (Polynomial.mem_roots_iff_aeval_eq_zero hP_monic.ne_zero).mp hr)
    let a := RatFunc.num r; let b := RatFunc.denom r
    have hb0 : b ≠ 0 := RatFunc.denom_ne_zero r; rw [← RatFunc.num_div_denom r] at hr2
    have hpoly : a ^ 2 = Polynomial.X * b ^ 2 := by
      have hbn : algebraMap (Polynomial (ZMod 2)) k b ≠ 0 := fun h0 ↦
        hb0 (IsFractionRing.injective (Polynomial (ZMod 2)) k (by rwa [map_zero]))
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hbn)] at hr2
      exact IsFractionRing.injective (Polynomial (ZMod 2)) k
        (by simpa [k, a, b, map_pow, map_mul, RatFunc.algebraMap_X] using hr2)
    have hnd := congrArg Polynomial.natDegree hpoly
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hb0),
      Polynomial.natDegree_X, Polynomial.natDegree_pow] at hnd; omega
  have : Fact (Irreducible P) := ⟨hP_irred⟩; let : Field L := inferInstance
  let pb := AdjoinRoot.powerBasis hP_monic.ne_zero; have hfin : IsFinite (X ↘ Spec (.of k)) := by
    rw [specOverSpec_over, IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr (Module.Finite.of_basis pb.basis)
  have : IsProjective (X ↘ Spec (.of k)) := isProjective_of_isFinite (X ↘ Spec (.of k))
  have hdim : topologicalKrullDim X = 0 :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim L).trans (ringKrullDim_eq_zero_of_field L)
  refine ⟨inferInstance, hfin, inferInstance, hdim, fun ⟨Y, _, π, _, hdes, hY_sm⟩ ↦ ?_⟩
  have : IsModification π := hdes.toIsModification
  obtain ⟨U, hU_dense, -, hU_iso⟩ := IsModification.exists_isIso_morphismRestrict (f := π)
  have hU_top : U = ⊤ := Opens.ext (Set.ext fun x ↦
    let ⟨y, hyU⟩ := hU_dense.nonempty; ⟨fun _ ↦ trivial, fun _ ↦ (Subsingleton.elim x y) ▸ hyU⟩)
  have : IsIso π :=
    π.maxIsoOpen_eq_top_iff.mp (top_le_iff.mp (hU_top ▸ π.le_maxIsoOpen_iff.mpr hU_iso))
  have hX_sm : Smooth (X ↘ Spec (.of k)) := by
    rw [← (by rw [← CategoryTheory.comp_over π (Spec (.of k)), IsIso.inv_hom_id_assoc] :
      inv π ≫ (Y ↘ Spec (.of k)) = X ↘ Spec (.of k))]
    exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have : Algebra.Smooth k L := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp (by rwa [specOverSpec_over] at hX_sm))
  have hred_tensor : _root_.IsReduced (L ⊗[k] L) := TauCeti.isReduced_of_smooth L (L ⊗[k] L)
  let α : L := AdjoinRoot.root P; let z : L ⊗[k] L := α ⊗ₜ[k] (1 : L) - (1 : L) ⊗ₜ[k] α
  have hα2 : α ^ 2 = algebraMap k L (RatFunc.X : k) := sub_eq_zero.mp (by
    change α ^ 2 - AdjoinRoot.of P (RatFunc.X : k) = 0
    simpa [α, P, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] using
      AdjoinRoot.eval₂_root P)
  have hchar2 : (2 : L ⊗[k] L) = 0 := by
    have h2k : (2 : k) = 0 := by
      rw [← map_ofNat (algebraMap (Polynomial (ZMod 2)) k) 2, ← map_ofNat Polynomial.C 2,
        show (2 : ZMod 2) = 0 by decide, map_zero, map_zero]
    rw [← map_ofNat (algebraMap k (L ⊗[k] L)) 2, h2k, map_zero]
  have hz_zero : z = 0 := hred_tensor.eq_zero z ⟨2, by
    have h1 : z ^ 2 = (α ^ 2) ⊗ₜ[k] (1 : L) + (1 : L) ⊗ₜ[k] (α ^ 2) -
        2 * ((α ⊗ₜ[k] (1 : L)) * ((1 : L) ⊗ₜ[k] α)) := by
      dsimp only [z]; ring_nf; simp [Algebra.TensorProduct.tmul_pow]
    rw [h1, hchar2, zero_mul, sub_zero, hα2, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul, ← two_mul, hchar2, zero_mul]⟩
  have hpb_dim : pb.dim = 2 := by simpa [pb] using hP_deg
  let i0 : Fin pb.dim := ⟨0, by omega⟩; let i1 : Fin pb.dim := ⟨1, by omega⟩
  have h1 : (1 : L) = pb.basis i0 := by rw [PowerBasis.coe_basis]; dsimp only [i0]; rw [pow_zero]
  have hα : α = pb.basis i1 := by rw [PowerBasis.coe_basis]; dsimp only [i1]; rw [pow_one]; rfl
  have hne01 : i0 ≠ i1 := fun heq ↦ Nat.zero_ne_one (congrArg Fin.val heq)
  have hval := congrArg (fun x ↦ (pb.basis.tensorProduct pb.basis).repr x (i1, i0)) hz_zero
  simp only [z, map_sub, Finsupp.coe_sub, Pi.sub_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    h1, hα, pb.basis.repr_self_apply, ↓reduceIte, hne01, hne01.symm, smul_eq_mul, mul_one,
    mul_zero, sub_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hval
  exact one_ne_zero hval

end PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Embedded
