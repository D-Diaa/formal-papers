module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.PurelyInseparable.Exponent
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Polynomial.GaussLemma

import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Integral Closures in Positive-Characteristic Global Function Fields

This module establishes the foundational ring-theoretic and valuative properties of integral
closures of $\mathbb{F}_p[t]$ and $\mathbb{F}_p[t^{-1}]$ inside an arbitrary (possibly inseparable)
finite field extension $K / \mathbb{F}_p(t)$:
- finiteness (`Module.Finite`), Noetherianity (`IsNoetherianRing`), and Dedekind-domain structure
  (`IsDedekindDomain`) of `integralClosure R K` for any subring `R ≃+* Polynomial (ZMod p)` with
  `IsFractionRing R F`, proved without separability via the separable closure `separableClosure F K`
  and the iterated Frobenius homomorphism `IsPurelyInseparable.iterateFrobenius`;
- finiteness of every nonzero ideal quotient `C ⧸ I` of such an integral closure `C`;
- construction of the infinity polynomial ring `infPolySubring p` ($\mathbb{F}_p[t^{-1}] \subset
  \mathbb{F}_p(t)$) together with `infPolyEquiv p : Polynomial (ZMod p) ≃+* infPolySubring p`;
- boundedness of valuations away from infinity for elements of
  `integralClosure (Polynomial (ZMod p)) K`, and injectivity of
  `integralClosure A K ∩ integralClosure A_∞ K` into any residue field at infinity.

## Main declarations

- `FirstOrder.Ring.isNoetherian_integralClosure_of_ringEquiv_polyZMod`
- `FirstOrder.Ring.moduleFinite_integralClosure_of_ringEquiv_polyZMod`
- `FirstOrder.Ring.isDedekindDomain_integralClosure_of_ringEquiv_polyZMod`
- `FirstOrder.Ring.finite_quotient_of_ne_bot_of_ringEquiv_polyZMod`
- `FirstOrder.Ring.infPolySubring`, `FirstOrder.Ring.infPolyEquiv`, `FirstOrder.Ring.infPolyUInf`
- `FirstOrder.Ring.valuation_le_one_of_mem_polyClosure_of_notMem_uInf`
- `FirstOrder.Ring.eq_zero_of_mem_both_closures_of_valuation_lt_one`
- `FirstOrder.Ring.finite_inter_poly_inf_closures`
-/

@[expose] public section

namespace FirstOrder.Ring

open Polynomial IsDedekindDomain

/-! ### General Dedekind-domain helper -/

/-- In any Dedekind domain `R`, a nonzero element belongs to only finitely many
height-one primes. -/
theorem finite_heightOneSpectrum_containing {R : Type*} [CommRing R] [IsDedekindDomain R]
    {x : R} (hx : x ≠ 0) : {v : HeightOneSpectrum R | x ∈ v.asIdeal}.Finite := by
  classical
  have hne : (Ideal.span {x} : Ideal R) ≠ ⊥ := by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  let fac : Finset (Ideal R) :=
    (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x})).toFinset
  refine Set.Finite.subset (fac.finite_toSet.preimage HeightOneSpectrum.asIdeal_injective.injOn) ?_
  intro v hv
  simp only [Set.mem_preimage, Finset.mem_coe, fac, Multiset.mem_toFinset]
  have hdvd : v.asIdeal ∣ Ideal.span {x} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hv)
  obtain ⟨q, hq_mem, hq_assoc⟩ :=
    UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hne v.irreducible hdvd
  have hq_eq : v.asIdeal = q := by
    rcases hq_assoc with ⟨u, rfl⟩
    have hu1 : (u : Ideal R) = 1 := by
      apply le_antisymm
      · rw [Ideal.one_eq_top]; exact le_top
      · rw [← u.mul_inv]; exact Ideal.mul_le_left
    rw [hu1, mul_one]
  exact hq_eq ▸ hq_mem

/-! ### Finiteness of the iterated Frobenius on `Polynomial (ZMod p)` -/

private lemma zmod_pow_prime_pow (p : ℕ) [Fact p.Prime] (e : ℕ) (a : ZMod p) :
    a ^ p ^ e = a := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_mul, ih, ZMod.pow_card]

private lemma polyZMod_finite_over_frobRange (p : ℕ) [Fact p.Prime] (e : ℕ) :
    let φ : Polynomial (ZMod p) →+* Polynomial (ZMod p) :=
      iterateFrobenius (Polynomial (ZMod p)) p e
    Module.Finite φ.range (Polynomial (ZMod p)) := by
  classical
  intro φ
  have hpe_pos : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  let S : Finset (Polynomial (ZMod p)) :=
    Finset.univ.image (fun r : Fin (p ^ e) ↦ (Polynomial.X : Polynomial (ZMod p)) ^ r.1)
  have hspan : ∀ f : Polynomial (ZMod p),
      f ∈ Submodule.span φ.range (S : Set (Polynomial (ZMod p))) := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
    | monomial n a =>
      let q : ℕ := n / p ^ e
      let r : Fin (p ^ e) := ⟨n % p ^ e, Nat.mod_lt n hpe_pos⟩
      have hqr : q * p ^ e + r.1 = n := by
        dsimp only [q, r]
        rw [mul_comm]
        exact Nat.div_add_mod n (p ^ e)
      have hpow : φ (Polynomial.monomial q a) = Polynomial.monomial (q * p ^ e) a := by
        change (Polynomial.monomial q a) ^ p ^ e = Polynomial.monomial (q * p ^ e) a
        rw [Polynomial.monomial_pow, zmod_pow_prime_pow p e a]
      have hmul :
          (⟨φ (Polynomial.monomial q a), ⟨Polynomial.monomial q a, rfl⟩⟩ : φ.range) •
            ((Polynomial.X : Polynomial (ZMod p)) ^ r.1) = Polynomial.monomial n a := by
        change φ (Polynomial.monomial q a) * Polynomial.X ^ r.1 = Polynomial.monomial n a
        rw [hpow, Polynomial.monomial_mul_X_pow, hqr]
      rw [← hmul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
  exact Module.Finite.of_fg_top ⟨S, top_unique fun f _ ↦ hspan f⟩

/-! ### Integral closure finiteness and Dedekind-domain structure -/

private lemma transfer_isPrincipalIdealRing {A R : Type*} [CommRing A] [CommRing R]
    [IsPrincipalIdealRing A] (e : A ≃+* R) : IsPrincipalIdealRing R := by
  refine ⟨fun I ↦ ?_⟩
  let J : Ideal A := Ideal.comap e.toRingHom I
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal J).principal
  refine ⟨⟨e a, le_antisymm ?_ ?_⟩⟩
  · intro x hx
    have hmem : e.symm x ∈ J := by
      change e (e.symm x) ∈ I
      simpa using hx
    rw [ha] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    rw [Submodule.mem_span_singleton]
    refine ⟨e c, ?_⟩
    have h1 := congrArg e hc
    simpa [smul_eq_mul, map_mul] using h1
  · rw [Submodule.span_singleton_le_iff_mem]
    have hmem : a ∈ J := ha ▸ Submodule.subset_span (Set.mem_singleton a)
    exact hmem

private lemma isNoetherian_ring_of_ringEquiv {A R : Type*} [CommRing A] [CommRing R]
    [IsNoetherianRing A] (e : A ≃+* R) : IsNoetherianRing R :=
  isNoetherianRing_of_surjective A R e.toRingHom e.surjective

private lemma isIntegrallyClosed_of_ringEquiv {A R : Type*} [CommRing A] [CommRing R]
    [IsDomain R] [IsPrincipalIdealRing A] (e : A ≃+* R) :
    IsIntegrallyClosed R := by
  have hpir : IsPrincipalIdealRing R := transfer_isPrincipalIdealRing e
  exact UniqueFactorizationMonoid.instIsIntegrallyClosed

private lemma isDedekindDomain_of_ringEquiv_polyZMod (p : ℕ) [Fact p.Prime]
    {R : Type*} [CommRing R] [IsDomain R] (eR : Polynomial (ZMod p) ≃+* R) :
    IsDedekindDomain R := by
  have : IsPrincipalIdealRing R := transfer_isPrincipalIdealRing eR
  infer_instance

private lemma expChar_of_ringEquiv_polyZMod (p : ℕ) [Fact p.Prime]
    {R : Type*} [CommRing R] (eR : Polynomial (ZMod p) ≃+* R) :
    ExpChar R p := by
  have hcharA : CharP (Polynomial (ZMod p)) p := inferInstance
  have hcharR : CharP R p := by
    refine ⟨fun n ↦ ?_⟩
    rw [← eR.symm.injective.eq_iff, map_natCast, map_zero]
    exact CharP.cast_eq_zero_iff (Polynomial (ZMod p)) p n
  exact ExpChar.prime (Fact.out : p.Prime)

/-- For any finite field extension `K / F` where `F = Frac(R)` and `R ≃+* Polynomial (ZMod p)`,
the integral closure of `R` in `K` is a Noetherian `R`-module (even when `K / F` is inseparable). -/
theorem isNoetherian_integralClosure_of_ringEquiv_polyZMod (p : ℕ) [Fact p.Prime]
    {R : Type*} (F : Type*) {K : Type*} [CommRing R] [IsDomain R] (eR : Polynomial (ZMod p) ≃+* R)
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field K] [Algebra R K] [Algebra F K] [IsScalarTower R F K] [FiniteDimensional F K] :
    IsNoetherian R (integralClosure R K) := by
  classical
  have : IsNoetherianRing R := isNoetherian_ring_of_ringEquiv eR
  have : IsIntegrallyClosed R := isIntegrallyClosed_of_ringEquiv eR
  have : ExpChar R p := expChar_of_ringEquiv_polyZMod p eR
  have : ExpChar F p := expChar_of_injective_ringHom (IsFractionRing.injective R F) p
  let Ksep := separableClosure F K
  have : ExpChar Ksep p := expChar_of_injective_ringHom (algebraMap F Ksep).injective p
  have : FiniteDimensional F Ksep := Module.Finite.of_injective
    (Subalgebra.val Ksep.toSubalgebra).toLinearMap Subtype.val_injective
  have : FiniteDimensional Ksep K := Module.Finite.of_restrictScalars_finite F Ksep K
  have hsep_alg : Algebra.IsAlgebraic Ksep K := Algebra.IsAlgebraic.of_finite Ksep K
  have hpi : IsPurelyInseparable Ksep K :=
    (separableClosure.eq_bot_iff).mp (separableClosure.separableClosure_eq_bot F K)
  have hexp : IsPurelyInseparable.HasExponent Ksep K :=
    IsPurelyInseparable.hasExponent_of_finiteDimensional
  let e : ℕ := IsPurelyInseparable.exponent Ksep K
  let ψ : K →+* Ksep := IsPurelyInseparable.iterateFrobenius Ksep K p le_rfl
  have hψ_val : ∀ x : K, (ψ x : K) = x ^ p ^ e := fun x ↦
    IsPurelyInseparable.algebraMap_iterateFrobenius Ksep p le_rfl x
  have hψ_inj : Function.Injective ψ := ψ.injective
  let D := integralClosure R K
  let Dsep := integralClosure R Ksep
  have : IsScalarTower R Ksep K := Subalgebra.isScalarTower_mid Ksep.toSubalgebra
  have hDsep_fin : Module.Finite R Dsep := IsIntegralClosure.finite R F Ksep Dsep
  have hψ_alg : ∀ r : R, ψ (algebraMap R K r) = algebraMap R Ksep (r ^ p ^ e) := by
    intro r
    apply (algebraMap Ksep K).injective
    rw [IntermediateField.algebraMap_apply, hψ_val, ← IsScalarTower.algebraMap_apply R Ksep K,
      map_pow]
  have hψ_mem : ∀ x : D, ψ x.1 ∈ Dsep := by
    intro x
    have hx_pow : IsIntegral R (x.1 ^ p ^ e) := x.2.pow (p ^ e)
    rw [← hψ_val x.1] at hx_pow
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom R Ksep K)
      (algebraMap Ksep K).injective).mp hx_pow
  let ψD : D →+* Dsep :=
    { toFun := fun x ↦ ⟨ψ x.1, hψ_mem x⟩
      map_one' := Subtype.ext (map_one ψ)
      map_mul' := fun x y ↦ Subtype.ext (map_mul ψ x.1 y.1)
      map_zero' := Subtype.ext (map_zero ψ)
      map_add' := fun x y ↦ Subtype.ext (map_add ψ x.1 y.1) }
  have hψD_inj : Function.Injective ψD := by
    intro x y hxy
    exact Subtype.ext (hψ_inj (congrArg Subtype.val hxy))
  let φR : R →+* R := iterateFrobenius R p e
  have hψD_smul : ∀ (r : R) (x : D), ψD (r • x) = (φR r) • ψD x := by
    intro r x
    apply Subtype.ext
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    change ψ (algebraMap R K r) * ψ x.1 = algebraMap R Ksep (φR r) * ψ x.1
    rw [hψ_alg r]
    rfl
  have hR_fin_φR : Module.Finite φR.range R := by
    let φA : Polynomial (ZMod p) →+* Polynomial (ZMod p) :=
      iterateFrobenius (Polynomial (ZMod p)) p e
    have hA_fin : Module.Finite φA.range (Polynomial (ZMod p)) :=
      polyZMod_finite_over_frobRange p e
    obtain ⟨S, hS⟩ := hA_fin.fg_top
    refine Module.Finite.of_fg_top ⟨S.image eR, top_unique fun r _ ↦ ?_⟩
    have hmem : eR.symm r ∈ Submodule.span φA.range (S : Set (Polynomial (ZMod p))) :=
      hS.symm ▸ Submodule.mem_top
    have hmap : ∀ f : Polynomial (ZMod p),
        f ∈ Submodule.span φA.range (S : Set (Polynomial (ZMod p))) →
        eR f ∈ Submodule.span φR.range ((S.image eR) : Set R) := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem s hs =>
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem eR hs))
      | zero => simp
      | add f₁ f₂ _ _ h₁ h₂ => simpa [map_add] using Submodule.add_mem _ h₁ h₂
      | smul c f _ hf =>
        rcases c with ⟨_, ⟨a, rfl⟩⟩
        have hsm : eR ((⟨φA a, ⟨a, rfl⟩⟩ : φA.range) • f) =
            (⟨φR (eR a), ⟨eR a, rfl⟩⟩ : φR.range) • eR f := by
          change eR (a ^ p ^ e * f) = (eR a) ^ p ^ e * eR f
          rw [map_mul, map_pow]
        rw [hsm]
        exact Submodule.smul_mem _ _ hf
    simpa using hmap (eR.symm r) hmem
  have hφR_inj : Function.Injective φR := iterateFrobenius_inj R p e
  have hφR_noeth : IsNoetherianRing φR.range := by
    let eφ : R ≃+* φR.range := RingEquiv.ofBijective φR.rangeRestrict
      ⟨fun _ _ h ↦ hφR_inj (congrArg Subtype.val h), φR.rangeRestrict_surjective⟩
    exact isNoetherian_ring_of_ringEquiv eφ
  have hDsep_fin_φR : Module.Finite φR.range Dsep := Module.Finite.trans R Dsep
  have hDsep_noeth : IsNoetherian φR.range Dsep :=
    isNoetherian_of_isNoetherianRing_of_finite φR.range Dsep
  refine ⟨fun N ↦ ?_⟩
  let M : Submodule φR.range Dsep :=
    { carrier := ψD '' (N : Set D)
      zero_mem' := ⟨0, N.zero_mem, map_zero ψD⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, N.add_mem hx hy, map_add ψD x y⟩
      smul_mem' := by
        rintro ⟨_, ⟨r, rfl⟩⟩ _ ⟨x, hx, rfl⟩
        exact ⟨r • x, N.smul_mem r hx, hψD_smul r x⟩ }
  obtain ⟨T, hT⟩ := hDsep_noeth.noetherian M
  have hT_sub : ∀ y ∈ T, ∃ x ∈ N, ψD x = y := by
    intro y hy
    have hyM : y ∈ M := hT ▸ Submodule.subset_span (Finset.mem_coe.mpr hy)
    exact hyM
  let liftT : Dsep → D := fun y ↦
    if hy : y ∈ T then Classical.choose (hT_sub y hy) else 0
  have hliftT_spec : ∀ y ∈ T, liftT y ∈ N ∧ ψD (liftT y) = y := fun y hy ↦ by
    simpa [liftT, hy] using Classical.choose_spec (hT_sub y hy)
  refine ⟨T.image liftT, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro z hz
    rw [Finset.mem_coe, Finset.mem_image] at hz
    rcases hz with ⟨y, hy, rfl⟩
    exact (hliftT_spec y hy).1
  · intro x hx
    have hψx : ψD x ∈ Submodule.span φR.range (T : Set Dsep) := hT.symm ▸ ⟨x, hx, rfl⟩
    rw [Submodule.mem_span_finset] at hψx
    obtain ⟨c, _, hc_sum⟩ := hψx
    let coeffR : Dsep → R := fun y ↦ Classical.choose (c y).2
    have hcoeffR : ∀ y : Dsep, φR (coeffR y) = (c y).1 := fun y ↦
      Classical.choose_spec (c y).2
    have hsum_eq : ψD (∑ y ∈ T, coeffR y • liftT y) = ψD x := by
      rw [map_sum, ← hc_sum]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [hψD_smul, (hliftT_spec y hy).2, hcoeffR y]
      rfl
    rw [← hψD_inj hsum_eq]
    refine Submodule.sum_mem _ fun y hy ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem liftT hy)

/-- For any finite field extension `K / F` where `F = Frac(R)` and `R ≃+* Polynomial (ZMod p)`,
the integral closure of `R` in `K` is a finitely generated `R`-module. -/
theorem moduleFinite_integralClosure_of_ringEquiv_polyZMod (p : ℕ) [Fact p.Prime]
    {R : Type*} (F : Type*) {K : Type*} [CommRing R] [IsDomain R] (eR : Polynomial (ZMod p) ≃+* R)
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field K] [Algebra R K] [Algebra F K] [IsScalarTower R F K] [FiniteDimensional F K] :
    Module.Finite R (integralClosure R K) := by
  have : IsNoetherian R (integralClosure R K) :=
    isNoetherian_integralClosure_of_ringEquiv_polyZMod p F eR
  exact Module.IsNoetherian.finite R (integralClosure R K)

/-- For any finite field extension `K / F` where `F = Frac(R)` and `R ≃+* Polynomial (ZMod p)`,
the integral closure of `R` in `K` is a Noetherian ring. -/
theorem isNoetherianRing_integralClosure_of_ringEquiv_polyZMod (p : ℕ) [Fact p.Prime]
    {R : Type*} (F : Type*) {K : Type*} [CommRing R] [IsDomain R] (eR : Polynomial (ZMod p) ≃+* R)
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field K] [Algebra R K] [Algebra F K] [IsScalarTower R F K] [FiniteDimensional F K] :
    IsNoetherianRing (integralClosure R K) :=
  isNoetherianRing_iff.mpr <|
    isNoetherian_of_tower R (isNoetherian_integralClosure_of_ringEquiv_polyZMod p F eR)

/-- For any finite field extension `K / F` where `F = Frac(R)` and `R ≃+* Polynomial (ZMod p)`,
`K` is the fraction field of `integralClosure R K`. -/
theorem isFractionRing_integralClosure_of_ringEquiv_polyZMod (p : ℕ) [Fact p.Prime]
    {R : Type*} (F : Type*) {K : Type*} [CommRing R] [IsDomain R] (eR : Polynomial (ZMod p) ≃+* R)
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field K] [Algebra R K] [Algebra F K] [IsScalarTower R F K] [FiniteDimensional F K] :
    IsFractionRing (integralClosure R K) K := by
  have : IsIntegrallyClosed R := isIntegrallyClosed_of_ringEquiv eR
  exact IsIntegralClosure.isFractionRing_of_finite_extension R F K (integralClosure R K)

/-- For any finite field extension `K / F` where `F = Frac(R)` and `R ≃+* Polynomial (ZMod p)`,
the integral closure of `R` in `K` is a Dedekind domain. -/
theorem isDedekindDomain_integralClosure_of_ringEquiv_polyZMod (p : ℕ) [Fact p.Prime]
    {R : Type*} (F : Type*) {K : Type*} [CommRing R] [IsDomain R] (eR : Polynomial (ZMod p) ≃+* R)
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field K] [Algebra R K] [Algebra F K] [IsScalarTower R F K] [FiniteDimensional F K] :
    IsDedekindDomain (integralClosure R K) := by
  have : IsDedekindDomain R := isDedekindDomain_of_ringEquiv_polyZMod p eR
  have : IsFractionRing (integralClosure R K) K :=
    isFractionRing_integralClosure_of_ringEquiv_polyZMod p F eR
  have : Algebra.IsIntegral R (integralClosure R K) :=
    IsIntegralClosure.isIntegral_algebra R K
  have hnoeth : IsNoetherianRing (integralClosure R K) :=
    isNoetherianRing_integralClosure_of_ringEquiv_polyZMod p F eR
  have hdim : Ring.DimensionLEOne (integralClosure R K) :=
    Ring.DimensionLEOne.of_isIntegral R (integralClosure R K)
  exact (isDedekindDomain_iff (A := integralClosure R K) K).mpr
    ⟨inferInstance, hnoeth, hdim, fun {x} hx ↦
      ⟨IsIntegralClosure.mk' (integralClosure R K) x (isIntegral_trans (R := R) _ hx),
        IsIntegralClosure.algebraMap_mk' _ _ _⟩⟩

/-! ### Finiteness of quotients by nonzero ideals -/

private lemma finite_polyZMod_quotient (p : ℕ) [Fact p.Prime]
    {g : Polynomial (ZMod p)} (hg : g ≠ 0) :
    Finite (Polynomial (ZMod p) ⧸ Ideal.span {g}) := by
  let d := g.natDegree
  let toQuot : (Fin (d + 1) → ZMod p) → Polynomial (ZMod p) ⧸ Ideal.span {g} := fun c ↦
    Ideal.Quotient.mk (Ideal.span {g}) (∑ i : Fin (d + 1), Polynomial.monomial i.1 (c i))
  refine Finite.of_surjective toQuot fun y ↦ ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  let r := f % g
  have hr_eq : Ideal.Quotient.mk (Ideal.span {g}) r = Ideal.Quotient.mk (Ideal.span {g}) f := by
    rw [Ideal.Quotient.eq]
    have hdiv : f - r = g * (f / g) := by
      have h := EuclideanDomain.div_add_mod f g
      dsimp only [r]
      linear_combination -h
    rw [show r - f = -(f - r) by ring, hdiv]
    exact (Ideal.span {g}).neg_mem (Ideal.mem_span_singleton.mpr ⟨f / g, rfl⟩)
  refine ⟨fun i ↦ r.coeff i.1, ?_⟩
  have hr_sum : ∑ i : Fin (d + 1), Polynomial.monomial i.1 (r.coeff i.1) = r := by
    ext k
    rw [Polynomial.finsetSum_coeff]
    by_cases hk : k < d + 1
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hne
        have hne' : j.1 ≠ k := fun h ↦ hne (Fin.ext h)
        simp [Polynomial.coeff_monomial, hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · symm
        by_cases hr0 : r = 0
        · simp [hr0]
        · apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have hlt : r.natDegree < g.natDegree := Polynomial.natDegree_mod_lt f (by
            intro hdeg
            have hunit : IsUnit g := Polynomial.isUnit_iff_degree_eq_zero.mpr
              (by rw [Polynomial.degree_eq_natDegree hg, hdeg]; rfl)
            have h0 : r = 0 := by
              rw [show r = f % g from rfl]
              exact EuclideanDomain.mod_eq_zero.mpr (hunit.dvd)
            exact hr0 h0)
          omega
      · intro j _
        have hne' : j.1 ≠ k := by omega
        simp [Polynomial.coeff_monomial, hne']
  dsimp only [toQuot]
  rw [hr_sum, hr_eq]

/-- Every nonzero ideal `I` of `integralClosure R K` (with `R ≃+* Polynomial (ZMod p)`) has
finite quotient `integralClosure R K ⧸ I`. -/
theorem finite_quotient_of_ne_bot_of_ringEquiv_polyZMod (p : ℕ) [Fact p.Prime]
    {R : Type*} (F : Type*) {K : Type*} [CommRing R] [IsDomain R] (eR : Polynomial (ZMod p) ≃+* R)
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field K] [Algebra R K] [Algebra F K] [IsScalarTower R F K] [FiniteDimensional F K]
    (I : Ideal (integralClosure R K)) (hI : I ≠ ⊥) :
    Finite (integralClosure R K ⧸ I) := by
  classical
  let C := integralClosure R K
  have : IsIntegrallyClosed R := isIntegrallyClosed_of_ringEquiv eR
  have : Module.Finite R C := moduleFinite_integralClosure_of_ringEquiv_polyZMod p F eR
  have hRC_inj : Function.Injective (algebraMap R C) := by
    intro r₁ r₂ h
    have hK : algebraMap R K r₁ = algebraMap R K r₂ := congrArg Subtype.val h
    rw [IsScalarTower.algebraMap_apply R F K, IsScalarTower.algebraMap_apply R F K] at hK
    exact IsFractionRing.injective R F ((algebraMap F K).injective hK)
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hx_int : IsIntegral R x := (IsIntegralClosure.isIntegral_algebra R K).isIntegral x
  let P : Polynomial R := minpoly R x
  have hP_eval : Polynomial.aeval x P = 0 := minpoly.aeval R x
  have hP_ne0 : P ≠ 0 := minpoly.ne_zero hx_int
  have hP_c0_ne : P.coeff 0 ≠ 0 := by
    intro hc0
    have hdvdX : Polynomial.X ∣ P := Polynomial.X_dvd_iff.mpr hc0
    obtain ⟨Q, hQ⟩ := hdvdX
    have hQ_eval : x * Polynomial.aeval x Q = 0 := by
      have h := congrArg (Polynomial.aeval x) hQ
      simp only [hP_eval, map_mul, Polynomial.aeval_X] at h
      exact h.symm
    have hQx : Polynomial.aeval x Q = 0 := (mul_eq_zero.mp hQ_eval).resolve_left hx0
    have hQ_ne0 : Q ≠ 0 := fun h0 ↦ hP_ne0 (by rw [hQ, h0, mul_zero])
    have hle : P.degree ≤ Q.degree := by
      have : Module.IsTorsionFree R C := Module.IsTorsionFree.of_smul_eq_zero fun r c h ↦ by
        rw [Algebra.smul_def, mul_eq_zero] at h
        exact h.imp (fun hr ↦ hRC_inj (hr.trans (map_zero _).symm)) id
      exact minpoly.IsIntegrallyClosed.degree_le_of_ne_zero hQ_ne0 hQx
    have hdeg_lt : Q.degree < P.degree := by
      rw [hQ, Polynomial.degree_mul, Polynomial.degree_X, Polynomial.degree_eq_natDegree hQ_ne0]
      exact_mod_cast (show Q.natDegree < 1 + Q.natDegree by omega)
    exact not_lt_of_ge hle hdeg_lt
  have hc0_mem : algebraMap R C (P.coeff 0) ∈ I := by
    have hsplit : P = Polynomial.C (P.coeff 0) + Polynomial.X * P.divX := by
      ext n
      cases n with
      | zero => simp
      | succ n => simp [Polynomial.coeff_X_mul, Polynomial.coeff_divX]
    have hev := congrArg (Polynomial.aeval x) hsplit
    rw [hP_eval, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hev
    have hmem : algebraMap R C (P.coeff 0) = -(x * Polynomial.aeval x P.divX) := by
      linear_combination -hev
    rw [hmem]
    exact I.neg_mem (I.mul_mem_right _ hxI)
  let r : R := P.coeff 0
  let g : Polynomial (ZMod p) := eR.symm r
  have hg_ne : g ≠ 0 := fun h0 ↦ hP_c0_ne (eR.symm.injective (h0.trans (map_zero _).symm))
  have hfin_poly : Finite (Polynomial (ZMod p) ⧸ Ideal.span {g}) :=
    finite_polyZMod_quotient p hg_ne
  let qMap : Polynomial (ZMod p) →+* R ⧸ Ideal.span {r} :=
    (Ideal.Quotient.mk (Ideal.span {r})).comp eR.toRingHom
  have hqMap_surj : Function.Surjective qMap :=
    Ideal.Quotient.mk_surjective.comp eR.surjective
  have hspan_le_ker : Ideal.span {g} ≤ RingHom.ker qMap := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change Ideal.Quotient.mk (Ideal.span {r}) (eR (eR.symm r)) = 0
    simp
  let qLift : (Polynomial (ZMod p) ⧸ Ideal.span {g}) →+* (R ⧸ Ideal.span {r}) :=
    Ideal.Quotient.lift (Ideal.span {g}) qMap (fun a ha ↦ hspan_le_ker ha)
  have hqLift_surj : Function.Surjective qLift := fun y ↦ by
    obtain ⟨a, rfl⟩ := hqMap_surj y
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  have hfin_Rr : Finite (R ⧸ Ideal.span {r}) := Finite.of_surjective qLift hqLift_surj
  let qI : R →+* C ⧸ I := (Ideal.Quotient.mk I).comp (algebraMap R C)
  have hspan_r_le : Ideal.span {r} ≤ RingHom.ker qI := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hc0_mem
  let fbar : (R ⧸ Ideal.span {r}) →+* (C ⧸ I) :=
    Ideal.Quotient.lift (Ideal.span {r}) qI (fun a ha ↦ hspan_r_le ha)
  algebraize [fbar]
  have hfin_mod : Module.Finite (R ⧸ Ideal.span {r}) (C ⧸ I) := by
    obtain ⟨B, hB⟩ := Module.Finite.fg_top (R := R) (M := C)
    have hspan : ∀ c : C, Ideal.Quotient.mk I c ∈
        Submodule.span (R ⧸ Ideal.span {r}) ((B.image (Ideal.Quotient.mk I)) : Set (C ⧸ I)) := by
      intro c
      have hc : c ∈ Submodule.span R (B : Set C) := hB.symm ▸ Submodule.mem_top
      induction hc using Submodule.span_induction with
      | mem b hb =>
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hb))
      | zero => simp
      | add c₁ c₂ _ _ h₁ h₂ => simpa [map_add] using Submodule.add_mem _ h₁ h₂
      | smul a c _ hc =>
        have hsm : Ideal.Quotient.mk I (a • c) =
            Ideal.Quotient.mk (Ideal.span {r}) a • Ideal.Quotient.mk I c := by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul]
          rfl
        rw [hsm]
        exact Submodule.smul_mem _ _ hc
    refine Module.Finite.of_fg_top ⟨B.image (Ideal.Quotient.mk I), top_unique fun y _ ↦ ?_⟩
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact hspan c
  exact Module.finite_of_finite (R ⧸ Ideal.span {r})

/-! ### The infinity polynomial subring `𝔽_p[t⁻¹]` inside `𝔽_p(t)` -/

/-- The variable `t = algebraMap (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p))) X`. -/
noncomputable def polyVar (p : ℕ) [Fact p.Prime] : FractionRing (Polynomial (ZMod p)) :=
  algebraMap (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p))) Polynomial.X

theorem polyVar_ne_zero (p : ℕ) [Fact p.Prime] : polyVar p ≠ 0 := by
  intro h0
  have hX : (Polynomial.X : Polynomial (ZMod p)) = 0 :=
    IsFractionRing.injective (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p)))
      (h0.trans (map_zero _).symm)
  exact Polynomial.X_ne_zero hX

/-- The ring homomorphism `Polynomial (ZMod p) →+* FractionRing (Polynomial (ZMod p))` sending
`X ↦ t⁻¹`. -/
noncomputable def infPolyHom (p : ℕ) [Fact p.Prime] :
    Polynomial (ZMod p) →+* FractionRing (Polynomial (ZMod p)) :=
  Polynomial.eval₂RingHom
    ((algebraMap (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p)))).comp Polynomial.C)
    (polyVar p)⁻¹

@[simp]
theorem infPolyHom_C (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    infPolyHom p (Polynomial.C c) =
      algebraMap (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p))) (Polynomial.C c) := by
  simp [infPolyHom]

@[simp]
theorem infPolyHom_X (p : ℕ) [Fact p.Prime] :
    infPolyHom p Polynomial.X = (polyVar p)⁻¹ := by
  simp [infPolyHom]

private lemma polyVar_pow_mul_infPolyHom (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p)) :
    (polyVar p) ^ f.natDegree * infPolyHom p f =
      algebraMap (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p)))
        (∑ k ∈ Finset.range (f.natDegree + 1),
          Polynomial.monomial (f.natDegree - k) (f.coeff k)) := by
  have ht : polyVar p ≠ 0 := polyVar_ne_zero p
  have hf_sum : f = ∑ k ∈ Finset.range (f.natDegree + 1), Polynomial.monomial k (f.coeff k) :=
    f.as_sum_range
  conv_lhs =>
    arg 2
    rw [hf_sum]
  rw [map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, infPolyHom_C, infPolyHom_X, inv_pow]
  have hpow : (polyVar p) ^ f.natDegree * ((polyVar p) ^ k)⁻¹ =
      (polyVar p) ^ (f.natDegree - k) := by
    have hadd : f.natDegree = (f.natDegree - k) + k := (Nat.sub_add_cancel hkle).symm
    conv_lhs => rw [hadd, pow_add]
    rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero k ht), mul_one]
  change (polyVar p) ^ f.natDegree *
      (algebraMap (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p)))
        (Polynomial.C (f.coeff k)) * ((polyVar p) ^ k)⁻¹) =
    algebraMap (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p)))
      (Polynomial.C (f.coeff k)) * (polyVar p) ^ (f.natDegree - k)
  rw [← mul_assoc, mul_comm ((polyVar p) ^ f.natDegree), mul_assoc, hpow]

theorem infPolyHom_injective (p : ℕ) [Fact p.Prime] : Function.Injective (infPolyHom p) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hf0
  have h0 : (polyVar p) ^ f.natDegree * infPolyHom p f = 0 := by rw [hf, mul_zero]
  rw [polyVar_pow_mul_infPolyHom] at h0
  have hpoly0 :
      (∑ k ∈ Finset.range (f.natDegree + 1),
        Polynomial.monomial (f.natDegree - k) (f.coeff k)) = 0 :=
    IsFractionRing.injective (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p)))
      (h0.trans (map_zero _).symm)
  have hc0 := congrArg (fun g : Polynomial (ZMod p) ↦ g.coeff 0) hpoly0
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc0
  rw [Finset.sum_eq_single f.natDegree] at hc0
  · simp only [Nat.sub_self, Polynomial.coeff_monomial, Finsupp.single_eq_same] at hc0
    exact Polynomial.leadingCoeff_ne_zero.mpr hf0 hc0
  · intro k hk hne
    have hkle : k ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpos : f.natDegree - k ≠ 0 := by omega
    simp [Polynomial.coeff_monomial, hpos]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

/-- The infinity polynomial subring `𝔽_p[t⁻¹]` inside `FractionRing (Polynomial (ZMod p))`. -/
noncomputable def infPolySubring (p : ℕ) [Fact p.Prime] :
    Subring (FractionRing (Polynomial (ZMod p))) :=
  (infPolyHom p).range

/-- The canonical ring isomorphism `Polynomial (ZMod p) ≃+* infPolySubring p` sending `X ↦ t⁻¹`. -/
noncomputable def infPolyEquiv (p : ℕ) [Fact p.Prime] :
    Polynomial (ZMod p) ≃+* infPolySubring p :=
  RingEquiv.ofBijective (infPolyHom p).rangeRestrict
    ⟨fun _ _ h ↦ infPolyHom_injective p (congrArg Subtype.val h),
      (infPolyHom p).rangeRestrict_surjective⟩

/-- The uniformizer `u_∞ = t⁻¹` in `infPolySubring p`. -/
noncomputable def infPolyUInf (p : ℕ) [Fact p.Prime] : infPolySubring p :=
  infPolyEquiv p Polynomial.X

@[simp]
theorem infPolyUInf_val (p : ℕ) [Fact p.Prime] :
    (infPolyUInf p : FractionRing (Polynomial (ZMod p))) = (polyVar p)⁻¹ :=
  infPolyHom_X p

theorem infPolyUInf_ne_zero (p : ℕ) [Fact p.Prime] : infPolyUInf p ≠ 0 := by
  intro h0
  have h1 := congrArg Subtype.val h0
  simp only [infPolyUInf_val, ZeroMemClass.coe_zero, inv_eq_zero] at h1
  exact polyVar_ne_zero p h1

/-- `FractionRing (Polynomial (ZMod p))` is the fraction field of `infPolySubring p`. -/
theorem infPolySubring_isFractionRing (p : ℕ) [Fact p.Prime] :
    IsFractionRing (infPolySubring p) (FractionRing (Polynomial (ZMod p))) := by
  have ht : polyVar p ≠ 0 := polyVar_ne_zero p
  have hmem_tinv : ∀ n : ℕ, ((polyVar p)⁻¹) ^ n ∈ infPolySubring p := fun n ↦ by
    refine ⟨Polynomial.X ^ n, ?_⟩
    simp [map_pow]
  have hmul_poly : ∀ f : Polynomial (ZMod p),
      (polyVar p)⁻¹ ^ f.natDegree *
        algebraMap (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p))) f ∈
      infPolySubring p := by
    intro f
    have hrewrite :
        (polyVar p)⁻¹ ^ f.natDegree *
          algebraMap (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p))) f =
        ∑ k ∈ Finset.range (f.natDegree + 1),
          (polyVar p)⁻¹ ^ f.natDegree *
            algebraMap (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p)))
              (Polynomial.monomial k (f.coeff k)) := by
      conv_lhs =>
        arg 2
        rw [f.as_sum_range]
      rw [map_sum, Finset.mul_sum]
    rw [hrewrite]
    refine Subring.sum_mem _ fun k hk ↦ ?_
    have hkle : k ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    have hpow : (polyVar p)⁻¹ ^ f.natDegree * (polyVar p) ^ k =
        (polyVar p)⁻¹ ^ (f.natDegree - k) := by
      have hadd : f.natDegree = (f.natDegree - k) + k := (Nat.sub_add_cancel hkle).symm
      conv_lhs => rw [hadd, pow_add, inv_pow, inv_pow]
      rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero k ht), mul_one, ← inv_pow]
    change (polyVar p)⁻¹ ^ f.natDegree *
        (algebraMap (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p)))
          (Polynomial.C (f.coeff k)) * (polyVar p) ^ k) ∈ infPolySubring p
    rw [← mul_assoc, mul_comm ((polyVar p)⁻¹ ^ f.natDegree), mul_assoc, hpow]
    refine Subring.mul_mem _ ⟨Polynomial.C (f.coeff k), infPolyHom_C p (f.coeff k)⟩ (hmem_tinv _)
  refine
    { map_units := fun y ↦ isUnit_iff_ne_zero.mpr (by
        intro h0
        exact nonZeroDivisors.coe_ne_zero y (Subtype.ext h0))
      surj := fun z ↦ ?_
      exists_of_eq := fun {x y} h ↦ ⟨1, by simpa using Subtype.ext h⟩ }
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial (ZMod p)) z
  have hg0 : g ≠ 0 := nonZeroDivisors.ne_zero hg
  let N := max f.natDegree g.natDegree
  let fn : infPolySubring p :=
    ⟨(polyVar p)⁻¹ ^ N *
        algebraMap (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p))) f, by
      have hN : N = (N - f.natDegree) + f.natDegree := (Nat.sub_add_cancel (le_max_left _ _)).symm
      rw [hN, pow_add, mul_assoc]
      exact Subring.mul_mem _ (hmem_tinv _) (hmul_poly f)⟩
  let gn : infPolySubring p :=
    ⟨(polyVar p)⁻¹ ^ N *
        algebraMap (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p))) g, by
      have hN : N = (N - g.natDegree) + g.natDegree := (Nat.sub_add_cancel (le_max_right _ _)).symm
      rw [hN, pow_add, mul_assoc]
      exact Subring.mul_mem _ (hmem_tinv _) (hmul_poly g)⟩
  have hgn_ne : gn ≠ 0 := by
    intro h0
    have h1 := congrArg Subtype.val h0
    simp only [gn, ZeroMemClass.coe_zero, mul_eq_zero, pow_eq_zero_iff', inv_eq_zero, ht,
      false_and, false_or] at h1
    exact hg0 (IsFractionRing.injective (Polynomial (ZMod p)) _ (h1.trans (map_zero _).symm))
  refine ⟨⟨fn, ⟨gn, mem_nonZeroDivisors_of_ne_zero hgn_ne⟩⟩, ?_⟩
  change (algebraMap (Polynomial (ZMod p)) _ f / algebraMap (Polynomial (ZMod p)) _ g) *
      ((polyVar p)⁻¹ ^ N * algebraMap (Polynomial (ZMod p)) _ g) =
    (polyVar p)⁻¹ ^ N * algebraMap (Polynomial (ZMod p)) _ f
  have hgK : algebraMap (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p))) g ≠ 0 :=
    fun h ↦ hg0 (IsFractionRing.injective (Polynomial (ZMod p)) _ (h.trans (map_zero _).symm))
  field_simp [hgK]

/-- The intersection of `Polynomial (ZMod p)` and `infPolySubring p` inside `𝔽_p(t)` consists
solely of the constants `ZMod p`. -/
theorem eq_C_of_mem_infPolySubring (p : ℕ) [Fact p.Prime] {g : Polynomial (ZMod p)}
    (hg : algebraMap (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p))) g ∈
      infPolySubring p) :
    ∃ c : ZMod p, g = Polynomial.C c := by
  rcases hg with ⟨h, hh⟩
  have hmul :
      algebraMap (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p)))
        (Polynomial.X ^ h.natDegree * g) =
      algebraMap (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p)))
        (∑ k ∈ Finset.range (h.natDegree + 1),
          Polynomial.monomial (h.natDegree - k) (h.coeff k)) := by
    rw [map_mul, map_pow]
    change (polyVar p) ^ h.natDegree *
      algebraMap (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p))) g = _
    rw [← hh, polyVar_pow_mul_infPolyHom]
  have heq : Polynomial.X ^ h.natDegree * g =
      ∑ k ∈ Finset.range (h.natDegree + 1), Polynomial.monomial (h.natDegree - k) (h.coeff k) :=
    IsFractionRing.injective (Polynomial (ZMod p)) _ hmul
  have hdeg_rhs :
      (∑ k ∈ Finset.range (h.natDegree + 1),
        Polynomial.monomial (h.natDegree - k) (h.coeff k)).natDegree ≤ h.natDegree := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k _ ↦ ?_⟩
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.sub_le _ _)
  have hg_deg : g.natDegree = 0 := by
    by_cases hg0 : g = 0
    · simp [hg0]
    · have hdeg_lhs : (Polynomial.X ^ h.natDegree * g).natDegree = h.natDegree + g.natDegree := by
        rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hg0,
          Polynomial.natDegree_X_pow]
      rw [← heq, hdeg_lhs] at hdeg_rhs
      omega
  exact ⟨g.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hg_deg⟩

theorem polyVar_notMem_infPolySubring (p : ℕ) [Fact p.Prime] :
    polyVar p ∉ infPolySubring p := by
  intro hmem
  obtain ⟨c, hc⟩ := eq_C_of_mem_infPolySubring p hmem
  have hdeg := congrArg Polynomial.natDegree hc
  simp at hdeg

/-! ### Valuations away from infinity and the intersection `O_K ∩ O_{K,∞}` -/

/-- For a finite extension `K / 𝔽_p(t)`, any element of `integralClosure (Polynomial (ZMod p)) K`
has valuation `≤ 1` at every height-one prime `w` of `integralClosure (infPolySubring p) K` that
does not contain `u_∞ = t⁻¹`. -/
theorem valuation_le_one_of_mem_polyClosure_of_notMem_uInf (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K]
    [Algebra (FractionRing (Polynomial (ZMod p))) K]
    [Algebra (Polynomial (ZMod p)) K]
    [IsScalarTower (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p))) K]
    [Algebra (infPolySubring p) K]
    [IsScalarTower (infPolySubring p) (FractionRing (Polynomial (ZMod p))) K]
    (hded : IsDedekindDomain (integralClosure (infPolySubring p) K))
    (hfrac : IsFractionRing (integralClosure (infPolySubring p) K) K)
    (w : HeightOneSpectrum (integralClosure (infPolySubring p) K))
    (hw : algebraMap (infPolySubring p) (integralClosure (infPolySubring p) K) (infPolyUInf p) ∉
      w.asIdeal)
    {y : K} (hy : y ∈ integralClosure (Polynomial (ZMod p)) K) :
    w.valuation K y ≤ 1 := by
  let A := Polynomial (ZMod p)
  let F := FractionRing A
  let Ainf := infPolySubring p
  let Cinf := integralClosure Ainf K
  have hwu_one : w.valuation K (algebraMap F K (polyVar p)⁻¹) = 1 := by
    have hmap : algebraMap Cinf K (algebraMap Ainf Cinf (infPolyUInf p)) =
        algebraMap F K (polyVar p)⁻¹ := by
      rw [← IsScalarTower.algebraMap_apply Ainf Cinf K,
        IsScalarTower.algebraMap_apply Ainf F K]
      exact congrArg (algebraMap F K) (infPolyUInf_val p)
    rw [← hmap, w.valuation_eq_one_iff_notMem]
    exact hw
  have hwt_one : w.valuation K (algebraMap F K (polyVar p)) = 1 := by
    have h1 : w.valuation K (algebraMap F K (polyVar p)) *
        w.valuation K (algebraMap F K (polyVar p)⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ (polyVar_ne_zero p), map_one, map_one]
    rwa [hwu_one, mul_one] at h1
  have hwc_le : ∀ a : A, w.valuation K (algebraMap A K a) ≤ 1 := by
    intro a
    induction a using Polynomial.induction_on' with
    | add a₁ a₂ h₁ h₂ =>
      rw [map_add]
      exact (w.valuation K).map_add_le_max' _ _ |>.trans (max_le h₁ h₂)
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
      have hc_le : w.valuation K (algebraMap A K (Polynomial.C c)) ≤ 1 := by
        have hC : algebraMap A K (Polynomial.C c) =
            algebraMap Cinf K (algebraMap Ainf Cinf ⟨algebraMap A F (Polynomial.C c),
              ⟨Polynomial.C c, infPolyHom_C p c⟩⟩) := by
          rw [← IsScalarTower.algebraMap_apply Ainf Cinf K,
            IsScalarTower.algebraMap_apply Ainf F K,
            IsScalarTower.algebraMap_apply A F K]
          rfl
        rw [hC]
        exact w.valuation_le_one _
      have hX_eq : w.valuation K (algebraMap A K Polynomial.X) = 1 := by
        rw [IsScalarTower.algebraMap_apply A F K]
        exact hwt_one
      rw [hX_eq, one_pow, mul_one]
      exact hc_le
  by_contra hgt
  push Not at hgt
  obtain ⟨P, hP_monic, hP_eval⟩ := hy
  let n := P.natDegree
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_monic hn0
    rw [hP1, Polynomial.eval₂_one] at hP_eval
    exact one_ne_zero hP_eval
  have hsplit : y ^ n = -∑ i ∈ Finset.range n, algebraMap A K (P.coeff i) * y ^ i := by
    have hsum := P.eval₂_eq_sum_range (algebraMap A K) y
    rw [show Polynomial.eval₂ (algebraMap A K) y P = 0 from hP_eval] at hsum
    rw [Finset.sum_range_succ, hP_monic.coeff_natDegree, map_one, one_mul] at hsum
    linear_combination -hsum
  have hsum_lt : w.valuation K (∑ i ∈ Finset.range n, algebraMap A K (P.coeff i) * y ^ i) <
      w.valuation K (y ^ n) := by
    have hterm_lt : ∀ i ∈ Finset.range n,
        w.valuation K (algebraMap A K (P.coeff i) * y ^ i) < w.valuation K (y ^ n) := by
      intro i hi
      have hil : i < n := Finset.mem_range.mp hi
      rw [map_mul, map_pow, map_pow]
      have hpow_lt : w.valuation K y ^ i < w.valuation K y ^ n := pow_lt_pow_right₀ hgt hil
      calc w.valuation K (algebraMap A K (P.coeff i)) * w.valuation K y ^ i
          ≤ 1 * w.valuation K y ^ i := mul_le_mul' (hwc_le _) le_rfl
        _ = w.valuation K y ^ i := one_mul _
        _ < w.valuation K y ^ n := hpow_lt
    have hval_lt : ∀ s : Finset ℕ, (∀ i ∈ s,
        w.valuation K (algebraMap A K (P.coeff i) * y ^ i) < w.valuation K (y ^ n)) →
        w.valuation K (∑ i ∈ s, algebraMap A K (P.coeff i) * y ^ i) < w.valuation K (y ^ n) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.sum_empty, map_zero, map_pow]
        exact pow_pos (lt_trans (by simp) hgt) n
      | insert a s' ha ih =>
        intro hs
        rw [Finset.sum_insert ha]
        exact ((w.valuation K).map_add_le_max' _ _).trans_lt
          (max_lt (hs a (Finset.mem_insert_self a s'))
            (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)))
    exact hval_lt (Finset.range n) hterm_lt
  rw [hsplit, Valuation.map_neg] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- If `y ∈ K` is integral over both `Polynomial (ZMod p)` and `infPolySubring p`, and satisfies
`w.valuation K y < 1` at some height-one prime `w` of `integralClosure (infPolySubring p) K`,
then `y = 0`. -/
theorem eq_zero_of_mem_both_closures_of_valuation_lt_one (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K]
    [Algebra (FractionRing (Polynomial (ZMod p))) K]
    [FiniteDimensional (FractionRing (Polynomial (ZMod p))) K]
    [Algebra (Polynomial (ZMod p)) K]
    [IsScalarTower (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p))) K]
    [Algebra (infPolySubring p) K]
    [IsScalarTower (infPolySubring p) (FractionRing (Polynomial (ZMod p))) K]
    (hded : IsDedekindDomain (integralClosure (infPolySubring p) K))
    (hfrac : IsFractionRing (integralClosure (infPolySubring p) K) K)
    (w : HeightOneSpectrum (integralClosure (infPolySubring p) K))
    {y : K} (hyA : y ∈ integralClosure (Polynomial (ZMod p)) K)
    (hyInf : y ∈ integralClosure (infPolySubring p) K)
    (hwy : w.valuation K y < 1) : y = 0 := by
  let A := Polynomial (ZMod p)
  let F := FractionRing A
  let Ainf := infPolySubring p
  let Cinf := integralClosure Ainf K
  have : IsFractionRing Ainf F := infPolySubring_isFractionRing p
  have : IsIntegrallyClosed Ainf := isIntegrallyClosed_of_ringEquiv (infPolyEquiv p)
  by_contra hy0
  have hminA : minpoly F y = (minpoly A y).map (algebraMap A F) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' (R := A) (K := F) (S := K) hyA
  have hminInf : minpoly F y = (minpoly Ainf y).map (algebraMap Ainf F) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' (R := Ainf) (K := F) (S := K) hyInf
  let P := minpoly F y
  have hP_c0_ne : P.coeff 0 ≠ 0 := by
    intro hc0
    have hdvdX : Polynomial.X ∣ P := Polynomial.X_dvd_iff.mpr hc0
    have hP_irr : Irreducible P := minpoly.irreducible (Algebra.IsIntegral.isIntegral y)
    obtain ⟨Q, hQ⟩ := hdvdX
    rcases hP_irr.isUnit_or_isUnit hQ with hX | hQunit
    · exact Polynomial.not_isUnit_X hX
    · obtain ⟨c, hc_unit, hc⟩ := Polynomial.isUnit_iff.mp hQunit
      have hev := congrArg (Polynomial.aeval y) hQ
      rw [minpoly.aeval F y, map_mul, Polynomial.aeval_X, ← hc, Polynomial.aeval_C] at hev
      have hcy : (algebraMap F K c) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap F K).injective).mpr hc_unit.ne_zero
      exact hy0 ((mul_eq_zero.mp hev.symm).resolve_right hcy)
  have hcoeff_ZMod : ∀ i : ℕ, ∃ c : ZMod p, P.coeff i = algebraMap A F (Polynomial.C c) := by
    intro i
    have hA : P.coeff i = algebraMap A F ((minpoly A y).coeff i) := by
      change (minpoly F y).coeff i = _
      rw [hminA, Polynomial.coeff_map]
    have hInf : P.coeff i ∈ Ainf := by
      change (minpoly F y).coeff i ∈ Ainf
      rw [hminInf, Polynomial.coeff_map]
      exact ((minpoly Ainf y).coeff i).2
    rw [hA] at hInf
    obtain ⟨c, hc⟩ := eq_C_of_mem_infPolySubring p hInf
    exact ⟨c, by rw [hA, hc]⟩
  obtain ⟨c0, hc0_eq⟩ := hcoeff_ZMod 0
  have hc0_ne : c0 ≠ 0 := fun h0 ↦ hP_c0_ne (by rw [hc0_eq, h0, map_zero, map_zero])
  have hval_c0 : w.valuation K (algebraMap F K (P.coeff 0)) = 1 := by
    have hunit : IsUnit (algebraMap F K (P.coeff 0)) := by
      rw [hc0_eq, ← IsScalarTower.algebraMap_apply A F K]
      have hcu : IsUnit c0 := isUnit_iff_ne_zero.mpr hc0_ne
      exact (hcu.map Polynomial.C).map (algebraMap A K)
    have hc0_mem : algebraMap F K (P.coeff 0) =
        algebraMap Cinf K (algebraMap Ainf Cinf ⟨algebraMap A F (Polynomial.C c0),
          ⟨Polynomial.C c0, infPolyHom_C p c0⟩⟩) := by
      rw [hc0_eq, ← IsScalarTower.algebraMap_apply Ainf Cinf K,
        IsScalarTower.algebraMap_apply Ainf F K]
      rfl
    have hinv_mem : (algebraMap F K (P.coeff 0))⁻¹ =
        algebraMap Cinf K (algebraMap Ainf Cinf ⟨algebraMap A F (Polynomial.C c0⁻¹),
          ⟨Polynomial.C c0⁻¹, infPolyHom_C p c0⁻¹⟩⟩) := by
      apply mul_left_cancel₀ hunit.ne_zero
      rw [mul_inv_cancel₀ hunit.ne_zero, hc0_mem, ← map_mul, ← map_mul]
      have h1 : (⟨algebraMap A F (Polynomial.C c0), ⟨Polynomial.C c0, infPolyHom_C p c0⟩⟩ :
          Ainf) * ⟨algebraMap A F (Polynomial.C c0⁻¹),
            ⟨Polynomial.C c0⁻¹, infPolyHom_C p c0⁻¹⟩⟩ = 1 := by
        apply Subtype.ext
        change algebraMap A F (Polynomial.C c0) * algebraMap A F (Polynomial.C c0⁻¹) = 1
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc0_ne, map_one, map_one]
      rw [h1, map_one, map_one]
    have hle1 : w.valuation K (algebraMap F K (P.coeff 0)) ≤ 1 := by
      rw [hc0_mem]; exact w.valuation_le_one _
    have hle2 : (w.valuation K (algebraMap F K (P.coeff 0)))⁻¹ ≤ 1 := by
      rw [← map_inv₀, hinv_mem]; exact w.valuation_le_one _
    have hge1 : 1 ≤ w.valuation K (algebraMap F K (P.coeff 0)) := by
      have hpos : (0 : WithZero (Multiplicative ℤ)) < w.valuation K (algebraMap F K (P.coeff 0)) :=
        (Valuation.ne_zero_iff _).mpr hunit.ne_zero |> zero_lt_iff.mpr
      have hmul := mul_le_mul_right hle2 (w.valuation K (algebraMap F K (P.coeff 0)))
      rwa [mul_inv_cancel₀ hpos.ne', mul_one] at hmul
    exact le_antisymm hle1 hge1
  have hval_ci : ∀ i : ℕ, w.valuation K (algebraMap F K (P.coeff i)) ≤ 1 := by
    intro i
    obtain ⟨ci, hci⟩ := hcoeff_ZMod i
    have hmem : algebraMap F K (P.coeff i) =
        algebraMap Cinf K (algebraMap Ainf Cinf ⟨algebraMap A F (Polynomial.C ci),
          ⟨Polynomial.C ci, infPolyHom_C p ci⟩⟩) := by
      rw [hci, ← IsScalarTower.algebraMap_apply Ainf Cinf K,
        IsScalarTower.algebraMap_apply Ainf F K]
      rfl
    rw [hmem]
    exact w.valuation_le_one _
  have hsum_eq : algebraMap F K (P.coeff 0) =
      -∑ i ∈ Finset.range P.natDegree, algebraMap F K (P.coeff (i + 1)) * y ^ (i + 1) := by
    have hsum := P.eval₂_eq_sum_range (algebraMap F K) y
    rw [show Polynomial.eval₂ (algebraMap F K) y P = 0 from minpoly.aeval F y] at hsum
    rw [Finset.sum_range_succ', pow_zero, mul_one] at hsum
    linear_combination -hsum
  have hsum_lt : w.valuation K
      (∑ i ∈ Finset.range P.natDegree, algebraMap F K (P.coeff (i + 1)) * y ^ (i + 1)) < 1 := by
    have hlt_s : ∀ s : Finset ℕ,
        w.valuation K (∑ i ∈ s, algebraMap F K (P.coeff (i + 1)) * y ^ (i + 1)) < 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s' ha ih =>
        rw [Finset.sum_insert ha]
        refine ((w.valuation K).map_add_le_max' _ _).trans_lt (max_lt ?_ ih)
        change w.valuation K (algebraMap F K (P.coeff (a + 1)) * y ^ (a + 1)) < 1
        rw [map_mul, map_pow]
        have hy_pow : w.valuation K y ^ (a + 1) < 1 := by
          calc w.valuation K y ^ (a + 1) = w.valuation K y ^ a * w.valuation K y := pow_succ _ _
            _ ≤ 1 * w.valuation K y := mul_le_mul' (pow_le_one₀ zero_le hwy.le) le_rfl
            _ = w.valuation K y := one_mul _
            _ < 1 := hwy
        calc w.valuation K (algebraMap F K (P.coeff (a + 1))) * w.valuation K y ^ (a + 1)
            ≤ 1 * w.valuation K y ^ (a + 1) := mul_le_mul' (hval_ci _) le_rfl
          _ = w.valuation K y ^ (a + 1) := one_mul _
          _ < 1 := hy_pow
    exact hlt_s (Finset.range P.natDegree)
  rw [hsum_eq, Valuation.map_neg] at hval_c0
  exact (ne_of_lt hsum_lt) hval_c0

/-- The intersection of `integralClosure (Polynomial (ZMod p)) K` and
`integralClosure (infPolySubring p) K` inside `K` is finite. -/
theorem finite_inter_poly_inf_closures (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K]
    [Algebra (FractionRing (Polynomial (ZMod p))) K]
    [FiniteDimensional (FractionRing (Polynomial (ZMod p))) K]
    [Algebra (Polynomial (ZMod p)) K]
    [IsScalarTower (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p))) K]
    [Algebra (infPolySubring p) K]
    [IsScalarTower (infPolySubring p) (FractionRing (Polynomial (ZMod p))) K]
    (hded : IsDedekindDomain (integralClosure (infPolySubring p) K))
    (hfrac : IsFractionRing (integralClosure (infPolySubring p) K) K)
    (w : HeightOneSpectrum (integralClosure (infPolySubring p) K)) :
    {y : K | y ∈ integralClosure (Polynomial (ZMod p)) K ∧
      y ∈ integralClosure (infPolySubring p) K}.Finite := by
  let Ainf := infPolySubring p
  let Cinf := integralClosure Ainf K
  have : IsFractionRing Ainf (FractionRing (Polynomial (ZMod p))) :=
    infPolySubring_isFractionRing p
  have hfin_q : Finite (Cinf ⧸ w.asIdeal) :=
    finite_quotient_of_ne_bot_of_ringEquiv_polyZMod p (FractionRing (Polynomial (ZMod p)))
      (infPolyEquiv p) w.asIdeal w.ne_bot
  let S := {y : K | y ∈ integralClosure (Polynomial (ZMod p)) K ∧ y ∈ Cinf}
  let φ : S → Cinf ⧸ w.asIdeal := fun y ↦ Ideal.Quotient.mk w.asIdeal ⟨y.1, y.2.2⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨y₁, h₁A, h₁Inf⟩ ⟨y₂, h₂A, h₂Inf⟩ h
    apply Subtype.ext
    change y₁ = y₂
    have hdiff_mem : (⟨y₁, h₁Inf⟩ : Cinf) - ⟨y₂, h₂Inf⟩ ∈ w.asIdeal :=
      Ideal.Quotient.eq.mp h
    have hdiff_val : w.valuation K (y₁ - y₂) < 1 := by
      have hcast : y₁ - y₂ = algebraMap Cinf K (⟨y₁, h₁Inf⟩ - ⟨y₂, h₂Inf⟩) := rfl
      rw [hcast, w.valuation_lt_one_iff_mem]
      exact hdiff_mem
    have h0 : y₁ - y₂ = 0 :=
      eq_zero_of_mem_both_closures_of_valuation_lt_one p hded hfrac w
        (Subalgebra.sub_mem _ h₁A h₂A) (Subalgebra.sub_mem _ h₁Inf h₂Inf) hdiff_val
    exact sub_eq_zero.mp h0
  exact Set.finite_coe_iff.mp (Finite.of_injective φ hφ_inj)

end FirstOrder.Ring
