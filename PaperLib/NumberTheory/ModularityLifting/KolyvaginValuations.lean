module

public import PaperLib.NumberTheory.ModularityLifting.KolyvaginDerivatives

/-!
# Kolyvagin Valuation Laws and Teichmüller Projections

This module proves the unramified and ramified valuation laws for Kolyvagin's derivative classes
`κ(S)` and constructs their Teichmüller eigenspace projections `κ_i(S)`:

* `dvd_addVal_kolyKappa`: unramified valuation law `p ^ m ∣ addVal v (κ(S))` for all primes `v`
  not dividing any `ℓ ∈ S`.
* `addVal_kolyKappa_insert_mod`: ramified valuation law
  `(addVal v (κ(insert q S)) : ZMod (p ^ m)) = -eulerPhi (p ^ m) q hp3 hq hpq v (κ(S))`
  for every prime `v ∣ q`.
* `kolyIdempCoeff`, `kolyProject`, and `kolyKappaEig`: Teichmüller eigenspace projections of `κ(S)`
  inheriting both valuation laws and satisfying the `ω_p^{2i}`-eigenspace relation modulo
  `((realCyclotomicField p)ˣ) ^ (p ^ m)`.
-/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped NumberField

public section

namespace Iwasawa

/-! ### 3. Unramified and Ramified Valuation Laws for `kolyKappa` -/

private lemma exists_heightOne_over {K L : Type*} [Field K] [Field L]
    [Algebra K L] [Algebra (𝓞 K) (𝓞 L)] [IsScalarTower (𝓞 K) K L]
    [IsScalarTower (𝓞 K) (𝓞 L) L] (v : HeightOneSpectrum (𝓞 K)) :
    ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal := by
  have : Algebra.IsIntegral (𝓞 K) (𝓞 L) := by
    have : IsScalarTower ℤ (𝓞 K) (𝓞 L) := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    exact Algebra.IsIntegral.tower_top ℤ
  have hle : (⊥ : Ideal (𝓞 L)).comap (algebraMap (𝓞 K) (𝓞 L)) ≤ v.asIdeal := by
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_bot] at ha
    have ha0 : a = 0 := by
      have h1 := congrArg (algebraMap (𝓞 L) L) ha
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 K) K L,
        map_zero] at h1
      exact FaithfulSMul.algebraMap_injective (𝓞 K) K
        ((algebraMap K L).injective (h1.trans (map_zero _).symm))
    rw [ha0]; exact zero_mem _
  obtain ⟨Q, -, hQ_prime, hQ_over⟩ := Ideal.exists_ideal_over_prime_of_isIntegral v.asIdeal ⊥ hle
  have : Q.LiesOver v.asIdeal := ⟨hQ_over.symm⟩
  have : FaithfulSMul (𝓞 K) (𝓞 L) := ⟨fun {a b} h ↦ by
    have h1 : algebraMap (𝓞 K) (𝓞 L) a = algebraMap (𝓞 K) (𝓞 L) b := by
      simpa [Algebra.smul_def] using h 1
    have h2 := congrArg (algebraMap (𝓞 L) L) h1
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply (𝓞 K) K L,
      IsScalarTower.algebraMap_apply (𝓞 K) K L] at h2
    exact FaithfulSMul.algebraMap_injective (𝓞 K) K ((algebraMap K L).injective h2)⟩
  have hQ_bot : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
  exact ⟨⟨Q, hQ_prime, hQ_bot⟩, inferInstance⟩

/-- **Unramified valuation law for `kolyKappa`**: if `v` is a height-one prime of
`realCyclotomicField p` not dividing any `ℓ ∈ S`, then `p ^ m ∣ addVal v (κ(S))`. -/
theorem dvd_addVal_kolyKappa {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ)
    {m : ℕ} (hm : 1 ≤ m) {S : Finset ℕ} (hS : IsDistinctPrimeSet p S)
    (hSM : ∀ ℓ ∈ S, p ^ m ∣ ℓ - 1)
    (v : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
    (hv : ∀ ℓ ∈ S, (ℓ : 𝓞 (realCyclotomicField p)) ∉ v.asIdeal) :
    ((p ^ m : ℕ) : ℤ) ∣ addVal v (kolyKappa hp3 a hm hS hSM : realCyclotomicField p) := by
  have : NumberField (eulerRealField p S) := numberField_eulerRealField hS
  let K0 := eulerRealSub p (Finset.empty_subset S)
  let e0 := eulerBaseSubEquiv p hp3 S
  have : NumberField K0 := NumberField.of_intermediateField K0
  let v0 : HeightOneSpectrum (𝓞 K0) := mapSpec e0.toRingEquiv v
  obtain ⟨w, hw_over⟩ := exists_heightOne_over (L := eulerRealField p S) v0
  have hw_not_mem : ∀ ℓ ∈ S, (ℓ : 𝓞 (eulerRealField p S)) ∉ w.asIdeal := by
    intro ℓ hℓ hmem
    have hℓ0 : (ℓ : 𝓞 K0) ∈ v0.asIdeal := by
      have : algebraMap (𝓞 K0) (𝓞 (eulerRealField p S)) (ℓ : 𝓞 K0) = (ℓ : _) := map_natCast _ ℓ
      rw [← this] at hmem
      exact (Ideal.mem_of_liesOver w.asIdeal v0.asIdeal (ℓ : 𝓞 K0)).mpr hmem
    exact mapSpec_natCast_not_mem e0.toRingEquiv v (hv ℓ hℓ) hℓ0
  have he_dvd_two : w.asIdeal.ramificationIdx (𝓞 K0) ∣ 2 :=
    ramificationIdx_eulerRealField_dvd_two_of_not_mem hp3 hS w.asIdeal w.ne_bot hw_not_mem
  have hspec := kolyKappa_spec hp3 a hm hS hSM
  have hval0 : addVal w ((kolyDeriv hS (eulerAlphaFieldUnit hp3 a hS) :
      (eulerRealField p S)ˣ) : eulerRealField p S) = 0 :=
    addVal_kolyDeriv_eulerAlphaFieldUnit hp3 a hS w
  rw [hspec, Units.val_mul, Units.val_pow_eq_pow_val,
    addVal_mul w (Units.ne_zero _) (pow_ne_zero _ (Units.ne_zero _)), addVal_pow] at hval0
  have hval_κ : addVal w ((Units.map (eulerBaseEmbed p hp3 S).toMonoidHom
      (kolyKappa hp3 a hm hS hSM) : (eulerRealField p S)ˣ) : eulerRealField p S) =
      (w.asIdeal.ramificationIdx (𝓞 K0) : ℤ) *
        addVal v (kolyKappa hp3 a hm hS hSM : realCyclotomicField p) := by
    change addVal w (eulerBaseEmbed p hp3 S (kolyKappa hp3 a hm hS hSM : _)) = _
    rw [eulerBaseEmbed_eq_algebraMap_subEquiv, addVal_liesOver v0 w,
      show e0 (kolyKappa hp3 a hm hS hSM : _) = e0.toRingEquiv (kolyKappa hp3 a hm hS hSM : _)
        from rfl, addVal_mapSpec]
  rw [hval_κ] at hval0
  have hdvd_mul : ((p ^ m : ℕ) : ℤ) ∣
      (w.asIdeal.ramificationIdx (𝓞 K0) : ℤ) *
        addVal v (kolyKappa hp3 a hm hS hSM : realCyclotomicField p) :=
    ⟨-addVal w (kolyBeta hp3 a hm hS hSM : eulerRealField p S), by linarith⟩
  have hcop_nat : (p ^ m).Coprime (w.asIdeal.ramificationIdx (𝓞 K0)) :=
    Nat.Coprime.coprime_dvd_right he_dvd_two
      (Nat.Coprime.pow_left m ((Nat.coprime_primes hp.out Nat.prime_two).mpr (by omega)))
  exact (Nat.isCoprime_iff_coprime.mpr hcop_nat).dvd_of_dvd_mul_left hdvd_mul

private lemma kolyVal_tower_liesOver {p q : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {S : Finset ℕ}
    (hq : q.Prime) (hqp : q ≠ p) (hS : IsDistinctPrimeSet p S)
    (v : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
    (PS : HeightOneSpectrum (𝓞 (eulerRealField p S)))
    (Q : HeightOneSpectrum (𝓞 (eulerRealField p (insert q S))))
    [PS.asIdeal.LiesOver (mapSpec (eulerBaseSubEquiv p hp3 S).toRingEquiv v).asIdeal]
    [Q.asIdeal.LiesOver
      (mapSpec (eulerRealSubEquiv p (Finset.subset_insert q S)).toRingEquiv PS).asIdeal] :
    Q.asIdeal.LiesOver (mapSpec (eulerBaseSubEquiv p hp3 (insert q S)).toRingEquiv v).asIdeal := by
  let T := insert q S
  let hT := hS.insert hq hqp
  have : NumberField (eulerRealField p S) := numberField_eulerRealField hS
  have : NumberField (eulerRealField p T) := numberField_eulerRealField hT
  let K0S := eulerRealSub p (Finset.empty_subset S)
  let K0T := eulerRealSub p (Finset.empty_subset T)
  let KS := eulerRealSub p (Finset.subset_insert q S)
  have : NumberField K0S := NumberField.of_intermediateField K0S
  have : NumberField K0T := NumberField.of_intermediateField K0T
  have : NumberField KS := NumberField.of_intermediateField KS
  let e0S := eulerBaseSubEquiv p hp3 S
  let e0T := eulerBaseSubEquiv p hp3 T
  let eST := eulerRealSubEquiv p (Finset.subset_insert q S)
  let v0S : HeightOneSpectrum (𝓞 K0S) := mapSpec e0S.toRingEquiv v
  let v0T : HeightOneSpectrum (𝓞 K0T) := mapSpec e0T.toRingEquiv v
  let PS_sub : HeightOneSpectrum (𝓞 KS) := mapSpec eST.toRingEquiv PS
  constructor
  rw [Ideal.under_def]
  refine Ideal.ext fun a ↦ ?_
  rw [Ideal.mem_comap]
  let b : 𝓞 (realCyclotomicField p) := (RingOfIntegers.mapRingEquiv e0T.toRingEquiv).symm a
  have ha_eq : a = RingOfIntegers.mapRingEquiv e0T.toRingEquiv b :=
    ((RingOfIntegers.mapRingEquiv e0T.toRingEquiv).apply_symm_apply a).symm
  have hmem_v0T : a ∈ v0T.asIdeal ↔ b ∈ v.asIdeal := by
    rw [ha_eq, mapSpec_asIdeal,
      Ideal.mem_map_iff_of_surjective (RingOfIntegers.mapRingEquiv e0T.toRingEquiv).toRingHom
        (RingOfIntegers.mapRingEquiv e0T.toRingEquiv).surjective]
    exact ⟨fun ⟨x, hx, hxb⟩ ↦ (RingOfIntegers.mapRingEquiv e0T.toRingEquiv).injective hxb ▸ hx,
      fun hb ↦ ⟨b, hb, rfl⟩⟩
  have hmap_eq : algebraMap (𝓞 K0T) (𝓞 (eulerRealField p T)) a =
      algebraMap (𝓞 KS) (𝓞 (eulerRealField p T))
        (RingOfIntegers.mapRingEquiv eST.toRingEquiv
          (algebraMap (𝓞 K0S) (𝓞 (eulerRealField p S))
            (RingOfIntegers.mapRingEquiv e0S.toRingEquiv b))) := by
    apply RingOfIntegers.coe_injective; apply Subtype.ext
    rw [ha_eq]
    change ((algebraMap K0T (eulerRealField p T) (e0T (b : realCyclotomicField p)) :
        eulerRealField p T) : ℂ) =
      ((algebraMap KS (eulerRealField p T) (eST (algebraMap K0S (eulerRealField p S)
        (e0S (b : realCyclotomicField p)))) : eulerRealField p T) : ℂ)
    rw [← eulerBaseEmbed_eq_algebraMap_subEquiv, eulerBaseEmbed_coe,
      ← eulerSubEmbed_eq_algebraMap_subEquiv, eulerSubEmbed_coe,
      ← eulerBaseEmbed_eq_algebraMap_subEquiv, eulerBaseEmbed_coe]
  rw [hmem_v0T, hmap_eq, ← Ideal.mem_of_liesOver Q.asIdeal PS_sub.asIdeal, mapSpec_asIdeal,
    Ideal.mem_map_iff_of_surjective (RingOfIntegers.mapRingEquiv eST.toRingEquiv).toRingHom
      (RingOfIntegers.mapRingEquiv eST.toRingEquiv).surjective]
  constructor
  · intro hb
    refine ⟨algebraMap (𝓞 K0S) (𝓞 (eulerRealField p S))
      (RingOfIntegers.mapRingEquiv e0S.toRingEquiv b), ?_, rfl⟩
    rw [← Ideal.mem_of_liesOver PS.asIdeal v0S.asIdeal, mapSpec_asIdeal]
    exact Ideal.mem_map_of_mem _ hb
  · rintro ⟨x, hx, hx_eq⟩
    have hx' := (RingOfIntegers.mapRingEquiv eST.toRingEquiv).injective hx_eq
    rw [hx', ← Ideal.mem_of_liesOver PS.asIdeal v0S.asIdeal, mapSpec_asIdeal,
      Ideal.mem_map_iff_of_surjective (RingOfIntegers.mapRingEquiv e0S.toRingEquiv).toRingHom
        (RingOfIntegers.mapRingEquiv e0S.toRingEquiv).surjective] at hx
    obtain ⟨y, hy, hyb⟩ := hx
    exact (RingOfIntegers.mapRingEquiv e0S.toRingEquiv).injective hyb ▸ hy

private lemma kolyVal_lhs_resUnit {p q : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {S : Finset ℕ}
    (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S) (hS : IsDistinctPrimeSet p S)
    [NumberField (eulerRealField p (insert q S))]
    (Q : HeightOneSpectrum (𝓞 (eulerRealField p (insert q S))))
    [Q.asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    [CharP (𝓞 (eulerRealField p (insert q S)) ⧸ Q.asIdeal) q]
    (βT : (eulerRealField p (insert q S))ˣ) :
    let g := kolyPrimRoot q hq
    let σg := eulerGalInsert hq hqp hqS hS g
    ∃ hσβ_val : addVal Q ((σg • βT / βT : (eulerRealField p (insert q S))ˣ) :
        eulerRealField p (insert q S)) = 0,
      resUnit Q (σg • βT / βT) hσβ_val =
        Units.map (ZMod.castHom (dvd_refl q)
          (𝓞 (eulerRealField p (insert q S)) ⧸ Q.asIdeal)).toMonoidHom
          (g ^ addVal Q (βT : eulerRealField p (insert q S))) := by
  intro g σg
  let T := insert q S
  let hT := hS.insert hq hqp
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : IsAbelianGalois ℚ (eulerRealField p T) := isAbelianGalois_eulerRealField hT
  obtain ⟨-, -, -, hinertia, zqO, hzq_coe, hzq_val⟩ :=
    ramification_and_uniformizer_at_q hp3 hq hqp hqS hS Q.asIdeal
  let ιq : ZMod q →+* 𝓞 (eulerRealField p T) ⧸ Q.asIdeal := ZMod.castHom (dvd_refl q) _
  have hπ_ne : (zqO - 1 : 𝓞 (eulerRealField p T)) ≠ 0 := by
    intro h0
    have hval := hzq_val Q.ne_bot
    change Q.intValuation (zqO - 1) = Multiplicative.ofAdd (-1 : ℤ) at hval
    rw [h0, map_zero] at hval
    exact WithZero.zero_ne_coe hval
  have hπ_val : addVal Q (algebraMap (𝓞 (eulerRealField p T)) (eulerRealField p T) (zqO - 1)) =
      1 := by
    rw [addVal_of_int Q hπ_ne]
    have hval := hzq_val Q.ne_bot
    change Q.intValuation (zqO - 1) = WithZero.exp (-1 : ℤ) at hval
    rw [Q.intValuation_eq_exp_neg_multiplicity hπ_ne] at hval
    have hlog := congrArg WithZero.log hval
    simp only [WithZero.log_exp] at hlog
    omega
  let πU : (eulerRealField p T)ˣ :=
    Units.mk0 (algebraMap (𝓞 (eulerRealField p T)) (eulerRealField p T) (zqO - 1))
      ((FaithfulSMul.algebraMap_injective _ _).ne_iff.mpr hπ_ne)
  have hπU_val : addVal Q (πU : eulerRealField p T) = 1 := hπ_val
  have hσQ : mapSpec σg.toRingEquiv Q = Q := by
    apply IsDedekindDomain.HeightOneSpectrum.ext
    rw [mapSpec_asIdeal]
    let eO := RingOfIntegers.mapRingEquiv σg.toRingEquiv
    have heO : ∀ x, eO x = σg • x := fun x ↦ RingOfIntegers.coe_injective rfl
    refine Ideal.ext fun y ↦ ?_
    rw [Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective]
    constructor
    · rintro ⟨x, hx, rfl⟩
      change eO x ∈ Q.asIdeal
      rw [heO]
      simpa using Q.asIdeal.add_mem (hinertia g x) hx
    · intro hy
      refine ⟨eO.symm y, ?_, eO.apply_symm_apply y⟩
      have hsub := hinertia g (eO.symm y)
      rw [← heO, eO.apply_symm_apply] at hsub
      simpa using Q.asIdeal.sub_mem hy hsub
  have hσπ_div : addVal Q ((σg • πU / πU : (eulerRealField p T)ˣ) : eulerRealField p T) = 0 := by
    have hσ_val : addVal Q ((σg • πU : (eulerRealField p T)ˣ) : eulerRealField p T) = 1 := by
      have h1 := addVal_mapSpec σg.toRingEquiv Q (πU : eulerRealField p T)
      rw [hσQ] at h1
      exact h1.trans hπU_val
    rw [Units.val_div_eq_div_val, addVal_div Q (Units.ne_zero _) πU.ne_zero, hσ_val, hπU_val,
      sub_self]
  have hres_σπ : resUnit Q (σg • πU / πU) hσπ_div = Units.map ιq.toMonoidHom g := by
    have hσzq : σg • zqO = zqO ^ (g : ZMod q).val := by
      apply RingOfIntegers.coe_injective; apply Subtype.ext
      have h2 : (zqO : eulerRealField p T) =
          ⟨zetaComplex q, zetaComplex_mem_eulerRealField p (Finset.mem_insert_self q S)⟩ :=
        Subtype.ext hzq_coe
      have hlhs : (((σg • zqO : 𝓞 (eulerRealField p T)) : eulerRealField p T) : ℂ) =
          ((σg (zqO : eulerRealField p T) : eulerRealField p T) : ℂ) := rfl
      have hrhs : (((zqO ^ (g : ZMod q).val : 𝓞 (eulerRealField p T)) :
          eulerRealField p T) : ℂ) = (zetaComplex q) ^ (g : ZMod q).val := by
        simp [hzq_coe]
      rw [hlhs, hrhs, h2]
      exact eulerGalInsert_apply_zeta_q hq hqp hqS hS g
    have hgeom : σg • (zqO - 1) = (zqO - 1) * ∑ j ∈ Finset.range (g : ZMod q).val, zqO ^ j := by
      rw [smul_sub, smul_one, hσzq, mul_comm, geom_sum_mul]
    have hmul_eq : ((σg • πU / πU : (eulerRealField p T)ˣ) : eulerRealField p T) =
        algebraMap (𝓞 (eulerRealField p T)) (eulerRealField p T)
          (∑ j ∈ Finset.range (g : ZMod q).val, zqO ^ j) := by
      rw [Units.val_div_eq_div_val, div_eq_iff πU.ne_zero]
      change algebraMap (𝓞 (eulerRealField p T)) (eulerRealField p T) (σg • (zqO - 1)) =
        algebraMap (𝓞 (eulerRealField p T)) (eulerRealField p T)
          (∑ j ∈ Finset.range (g : ZMod q).val, zqO ^ j) *
        algebraMap (𝓞 (eulerRealField p T)) (eulerRealField p T) (zqO - 1)
      rw [← map_mul, mul_comm, hgeom]
    have hzq_mod1 : Ideal.Quotient.mk Q.asIdeal zqO = 1 := by
      rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk Q.asIdeal), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem, ← Q.intValuation_lt_one_iff_mem]
      have hval := hzq_val Q.ne_bot
      change Q.intValuation (zqO - 1) = WithZero.exp (-1 : ℤ) at hval
      rw [hval, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      norm_num
    apply Units.ext
    rw [resUnit_of_int Q (σg • πU / πU) hmul_eq hσπ_div, map_sum]
    have hsum_eq : ∑ j ∈ Finset.range (g : ZMod q).val,
        Ideal.Quotient.mk Q.asIdeal (zqO ^ j) =
          ((g : ZMod q).val : 𝓞 (eulerRealField p T) ⧸ Q.asIdeal) := by
      simp [hzq_mod1]
    rw [hsum_eq]
    change ((g : ZMod q).val : 𝓞 (eulerRealField p T) ⧸ Q.asIdeal) = ιq (g : ZMod q)
    conv_rhs => rw [← ZMod.natCast_zmod_val (g : ZMod q), map_natCast]
  let uT : (eulerRealField p T)ˣ := βT * πU ^ (-addVal Q (βT : eulerRealField p T))
  have huT_val : addVal Q (uT : eulerRealField p T) = 0 := by
    dsimp only [uT]
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val,
      addVal_mul Q βT.ne_zero (zpow_ne_zero _ πU.ne_zero), addVal_zpow, hπU_val, mul_one,
      add_neg_cancel]
  have hσuT_val : addVal Q ((σg • uT : (eulerRealField p T)ˣ) : eulerRealField p T) = 0 := by
    have h1 := addVal_mapSpec σg.toRingEquiv Q (uT : eulerRealField p T)
    rw [hσQ] at h1
    exact h1.trans huT_val
  have hβT_decomp : σg • βT / βT =
      (σg • uT / uT) * (σg • πU / πU) ^ addVal Q (βT : eulerRealField p T) := by
    have h1 : βT = uT * πU ^ addVal Q (βT : eulerRealField p T) := by
      dsimp only [uT]; rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    conv_lhs => rw [h1]
    have hsmul_zpow : σg • (πU ^ addVal Q (βT : eulerRealField p T)) =
        (σg • πU) ^ addVal Q (βT : eulerRealField p T) := by
      apply Units.ext
      change σg ((πU ^ addVal Q (βT : eulerRealField p T) : (eulerRealField p T)ˣ) : _) = _
      rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀]
      rfl
    rw [smul_mul', hsmul_zpow, div_zpow]
    exact mul_div_mul_comm _ _ _ _
  have hσβ_val : addVal Q ((σg • βT / βT : (eulerRealField p T)ˣ) : eulerRealField p T) = 0 := by
    rw [hβT_decomp, Units.val_mul, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val,
      addVal_mul Q (div_ne_zero (Units.ne_zero _) uT.ne_zero) (zpow_ne_zero _ (Units.ne_zero _)),
      addVal_div Q (Units.ne_zero _) uT.ne_zero, hσuT_val, huT_val, sub_self, zero_add,
      addVal_zpow, hσπ_div, mul_zero]
  refine ⟨hσβ_val, ?_⟩
  have hu_div_val :
      addVal Q ((σg • uT / uT : (eulerRealField p T)ˣ) : eulerRealField p T) = 0 := by
    rw [Units.val_div_eq_div_val, addVal_div Q (Units.ne_zero _) uT.ne_zero, hσuT_val, huT_val,
      sub_self]
  have hpow_val : addVal Q (((σg • πU / πU) ^ addVal Q (βT : eulerRealField p T) :
      (eulerRealField p T)ˣ) : eulerRealField p T) = 0 := by
    rw [Units.val_zpow_eq_zpow_val, addVal_zpow, hσπ_div, mul_zero]
  rw [resUnit_congr Q hβT_decomp hσβ_val (by
      rw [Units.val_mul, addVal_mul Q (Units.ne_zero _) (Units.ne_zero _), hu_div_val, hpow_val,
        add_zero]),
    resUnit_mul Q hu_div_val hpow_val, resUnit_zpow Q _ hσπ_div _ hpow_val, hres_σπ, ← map_zpow]
  have hu1 : resUnit Q (σg • uT / uT) hu_div_val = 1 := by
    have hdiv_eq : σg • uT / uT = (σg • uT) * uT⁻¹ := div_eq_mul_inv _ _
    have hinv_val : addVal Q ((uT⁻¹ : (eulerRealField p T)ˣ) : eulerRealField p T) = 0 := by
      rw [Units.val_inv_eq_inv_val, addVal_inv, huT_val, neg_zero]
    rw [resUnit_congr Q hdiv_eq hu_div_val (by
        rw [Units.val_mul, addVal_mul Q (Units.ne_zero _) (Units.ne_zero _), hσuT_val, hinv_val,
          add_zero]),
      resUnit_mul Q hσuT_val hinv_val, resUnit_inv Q uT huT_val hinv_val,
      resUnit_inertia Q σg (hinertia g) uT huT_val hσuT_val, mul_inv_cancel]
  rw [hu1, one_mul]

private lemma kolyVal_z_congr {p q : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ)
    {S : Finset ℕ} (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S) (hS : IsDistinctPrimeSet p S)
    [NumberField (eulerRealField p (insert q S))]
    (Q : HeightOneSpectrum (𝓞 (eulerRealField p (insert q S))))
    [Q.asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    (hz_val : addVal Q ((kolyDerivSub hq hqp hqS hS (eulerAlphaFieldUnit hp3 a (hS.insert hq hqp)) :
      (eulerRealField p (insert q S))ˣ) : eulerRealField p (insert q S)) = 0)
    (hdS_val : addVal Q ((Units.map (eulerSubEmbed p (Finset.subset_insert q S)).toMonoidHom
      (kolyDeriv hS (eulerAlphaFieldUnit hp3 a hS)) : (eulerRealField p (insert q S))ˣ) :
      eulerRealField p (insert q S)) = 0) :
    resUnit Q (kolyDerivSub hq hqp hqS hS (eulerAlphaFieldUnit hp3 a (hS.insert hq hqp))) hz_val =
      resUnit Q (Units.map (eulerSubEmbed p (Finset.subset_insert q S)).toMonoidHom
        (kolyDeriv hS (eulerAlphaFieldUnit hp3 a hS))) hdS_val := by
  let T := insert q S
  let hT := hS.insert hq hqp
  have : NeZero (eulerCond S) := ⟨(eulerCond_pos hS).ne'⟩
  let ι := eulerSubEmbed p (Finset.subset_insert q S)
  let z := kolyDerivSub hq hqp hqS hS (eulerAlphaFieldUnit hp3 a hT)
  have hz_map := kolyDerivSub_eulerAlphaFieldUnit_eq_map hp3 a hq hqp hqS hS
  have hdS_map := kolyDeriv_eulerAlphaFieldUnit_eq_map hp3 a hS
  let zInt : (𝓞 (eulerRealField p T))ˣ :=
    ∏ b : (ZMod (eulerCond S))ˣ,
      (eulerGalRel hT (eulerCondInsertEquiv hq hqS hS (1, b)) •
        eulerAlphaUnit hp3 a hT) ^ kolyWeight hS b
  let dSInt : (𝓞 (eulerRealField p S))ˣ :=
    ∏ b : (ZMod (eulerCond S))ˣ,
      (eulerGalRel hS b • eulerAlphaUnit hp3 a hS) ^ kolyWeight hS b
  let ιO : 𝓞 (eulerRealField p S) →+* 𝓞 (eulerRealField p T) :=
    RingOfIntegers.mapRingHom ι.toRingHom
  apply Units.ext
  rw [resUnit_of_int Q z (a := (zInt : 𝓞 (eulerRealField p T))) (by
      rw [show z = _ from hz_map]; rfl),
    resUnit_of_int Q _ (a := ιO (dSInt : 𝓞 (eulerRealField p S))) (by
      have hm' : Units.map ι.toMonoidHom (kolyDeriv hS (eulerAlphaFieldUnit hp3 a hS)) =
          Units.map (algebraMap (𝓞 (eulerRealField p T))
            (eulerRealField p T)).toMonoidHom (Units.map ιO.toMonoidHom dSInt) := by
        rw [hdS_map]; apply Units.ext; rfl
      rw [hm']; rfl)]
  dsimp only [zInt, dSInt]
  simp only [← Units.coeHom_apply, map_prod, map_pow]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  congr 1
  simp only [Units.coeHom_apply]
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  let σbT := eulerGalRel hT (eulerCondInsertEquiv hq hqS hS (1, b))
  let Q' := mapSpec σbT.symm.toRingEquiv Q
  have : Q'.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) :=
    mapSpec_liesOver_int σbT.symm.toRingEquiv Q q
  have hcongr : (eulerAlphaUnit hp3 a hT : 𝓞 (eulerRealField p T)) -
      ιO (eulerAlphaUnit hp3 a hS : 𝓞 (eulerRealField p S)) ∈ Q'.asIdeal := by
    have hιO_eq : ιO (eulerAlphaUnit hp3 a hS : 𝓞 (eulerRealField p S)) =
        RingOfIntegers.mapRingHom
          (IntermediateField.inclusion (eulerRealField_mono p (Finset.subset_insert q S))).toRingHom
          (eulerAlphaUnit hp3 a hS : 𝓞 (eulerRealField p S)) :=
      RingOfIntegers.coe_injective (Subtype.ext (eulerSubEmbed_coe (Finset.subset_insert q S) _))
    rw [hιO_eq]
    exact eulerAlphaUnit_congr_insert hp3 a hq hqp hqS hS Q'.asIdeal
  have hcomm_ι : σbT • ιO (eulerAlphaUnit hp3 a hS : 𝓞 (eulerRealField p S)) =
      ιO ((eulerGalRel hS b • eulerAlphaUnit hp3 a hS : (𝓞 (eulerRealField p S))ˣ) :
        𝓞 (eulerRealField p S)) := by
    apply RingOfIntegers.coe_injective
    exact eulerGalRel_insert_inr_coe hp3 hq hqp hqS hS b _
  have hmem_Q : σbT • ((eulerAlphaUnit hp3 a hT : 𝓞 (eulerRealField p T)) -
      ιO (eulerAlphaUnit hp3 a hS : 𝓞 (eulerRealField p S))) ∈ Q.asIdeal := by
    have hmap : RingOfIntegers.mapRingEquiv σbT.toRingEquiv
        ((eulerAlphaUnit hp3 a hT : 𝓞 (eulerRealField p T)) -
          ιO (eulerAlphaUnit hp3 a hS : 𝓞 (eulerRealField p S))) ∈
        (mapSpec σbT.toRingEquiv Q').asIdeal := by
      rw [mapSpec_asIdeal]; exact Ideal.mem_map_of_mem _ hcongr
    have hQQ' : mapSpec σbT.toRingEquiv Q' = Q := by
      have htr : σbT.symm.toRingEquiv.trans σbT.toRingEquiv = RingEquiv.refl _ :=
        RingEquiv.ext fun x ↦ σbT.apply_symm_apply x
      dsimp only [Q']; rw [← mapSpec_trans, htr, mapSpec_id]
    rw [hQQ'] at hmap
    exact hmap
  rw [smul_sub, hcomm_ι] at hmem_Q
  exact hmem_Q

private lemma kolyVal_rhs_resUnit {p q : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ)
    {m : ℕ} (hm : 1 ≤ m) {S : Finset ℕ} (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S)
    (hS : IsDistinctPrimeSet p S) (hqM : p ^ m ∣ q - 1)
    [NumberField (eulerRealField p S)] [NumberField (eulerRealField p (insert q S))]
    (v : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
    [v.asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    (PS : HeightOneSpectrum (𝓞 (eulerRealField p S)))
    (Q : HeightOneSpectrum (𝓞 (eulerRealField p (insert q S))))
    [PS.asIdeal.LiesOver (mapSpec (eulerBaseSubEquiv p hp3 S).toRingEquiv v).asIdeal]
    [PS.asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    [Q.asIdeal.LiesOver
      (mapSpec (eulerRealSubEquiv p (Finset.subset_insert q S)).toRingEquiv PS).asIdeal]
    [Q.asIdeal.LiesOver (Ideal.span {(q : ℤ)})]
    [CharP (𝓞 (eulerRealField p (insert q S)) ⧸ Q.asIdeal) q]
    (hram_PS_K0 : PS.asIdeal.ramificationIdx (𝓞 (eulerRealSub p (Finset.empty_subset S))) = 1)
    (κS' : (realCyclotomicField p)ˣ) (βS' : (eulerRealField p S)ˣ)
    (hval_κS' : addVal v (κS' : realCyclotomicField p) = 0)
    (hval_βS' : addVal PS (βS' : eulerRealField p S) = 0)
    (hspec_S' : kolyDeriv hS (eulerAlphaFieldUnit hp3 a hS) =
      Units.map (eulerBaseEmbed p hp3 S).toMonoidHom κS' * βS' ^ (p ^ m))
    (βT : (eulerRealField p (insert q S))ˣ)
    (hβ_eq : eulerGalInsert hq hqp hqS hS (kolyPrimRoot q hq) • βT / βT =
      (kolyDerivSub hq hqp hqS hS (eulerAlphaFieldUnit hp3 a (hS.insert hq hqp))) ^
          ((q - 1) / p ^ m) /
        Units.map (eulerSubEmbed p (Finset.subset_insert q S)).toMonoidHom
          (eulerFrob hS hq hqp hqS • βS' / βS'))
    (hσβ_val : addVal Q ((eulerGalInsert hq hqp hqS hS (kolyPrimRoot q hq) • βT / βT :
      (eulerRealField p (insert q S))ˣ) : eulerRealField p (insert q S)) = 0) :
    let hpq : p ∣ q - 1 := dvd_trans (dvd_pow_self p (by omega : m ≠ 0)) hqM
    let ιq : ZMod q →+* 𝓞 (eulerRealField p (insert q S)) ⧸ Q.asIdeal :=
      ZMod.castHom (dvd_refl q) _
    resUnit Q (eulerGalInsert hq hqp hqS hS (kolyPrimRoot q hq) • βT / βT) hσβ_val =
      Units.map ιq.toMonoidHom
        ((Units.map (resEquivZMod hp3 hq hpq v).toMonoidHom (resUnit v κS' hval_κS')) ^
          ((q - 1) / p ^ m)) := by
  intro hpq ιq
  let T := insert q S
  let hT := hS.insert hq hqp
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  let K0S := eulerRealSub p (Finset.empty_subset S)
  let KS := eulerRealSub p (Finset.subset_insert q S)
  have : NumberField K0S := NumberField.of_intermediateField K0S
  have : NumberField KS := NumberField.of_intermediateField KS
  let e0S := eulerBaseSubEquiv p hp3 S
  let eST := eulerRealSubEquiv p (Finset.subset_insert q S)
  let v0S : HeightOneSpectrum (𝓞 K0S) := mapSpec e0S.toRingEquiv v
  let PS_sub : HeightOneSpectrum (𝓞 KS) := mapSpec eST.toRingEquiv PS
  let ι := eulerSubEmbed p (Finset.subset_insert q S)
  let z := kolyDerivSub hq hqp hqS hS (eulerAlphaFieldUnit hp3 a hT)
  let quotMapS : 𝓞 (eulerRealField p S) ⧸ PS.asIdeal →+* 𝓞 (eulerRealField p T) ⧸ Q.asIdeal :=
    (Ideal.Quotient.lift PS_sub.asIdeal
      ((Ideal.Quotient.mk Q.asIdeal).comp (algebraMap (𝓞 KS) (𝓞 (eulerRealField p T))))
      (fun x hx ↦ by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact (Ideal.mem_of_liesOver Q.asIdeal PS_sub.asIdeal x).mp hx)).comp
      (Ideal.quotientEquiv PS.asIdeal PS_sub.asIdeal (RingOfIntegers.mapRingEquiv eST.toRingEquiv)
        (mapSpec_asIdeal eST.toRingEquiv PS)).toRingHom
  have hres_embed_S : ∀ (u : (eulerRealField p S)ˣ) (hu : addVal PS (u : _) = 0)
      (huT : addVal Q ((Units.map ι.toMonoidHom u : (eulerRealField p T)ˣ) : _) = 0),
      resUnit Q (Units.map ι.toMonoidHom u) huT =
        Units.map quotMapS.toMonoidHom (resUnit PS u hu) := by
    intro u hu huT
    have huSub : addVal PS_sub ((Units.map eST.toRingEquiv.toMonoidHom u : KSˣ) : KS) = 0 := by
      change addVal PS_sub (eST.toRingEquiv (u : _)) = 0
      rw [addVal_mapSpec, hu]
    have hcomp : Units.map (algebraMap KS (eulerRealField p T)).toMonoidHom
        (Units.map eST.toRingEquiv.toMonoidHom u) = Units.map ι.toMonoidHom u := by
      apply Units.ext; exact (eulerSubEmbed_eq_algebraMap_subEquiv _ _).symm
    have h1 := resUnit_mapSpec eST.toRingEquiv PS u hu huSub
    have h2 := resUnit_tower PS_sub Q (Units.map eST.toRingEquiv.toMonoidHom u) huSub
      (by rwa [hcomp])
    rw [resUnit_congr Q hcomp.symm huT (by rwa [hcomp]), ← h2, ← h1]
    apply Units.ext; rfl
  let quotMap0 : 𝓞 (realCyclotomicField p) ⧸ v.asIdeal →+* 𝓞 (eulerRealField p S) ⧸ PS.asIdeal :=
    (Ideal.Quotient.lift v0S.asIdeal
      ((Ideal.Quotient.mk PS.asIdeal).comp (algebraMap (𝓞 K0S) (𝓞 (eulerRealField p S))))
      (fun x hx ↦ by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact (Ideal.mem_of_liesOver PS.asIdeal v0S.asIdeal x).mp hx)).comp
      (Ideal.quotientEquiv v.asIdeal v0S.asIdeal (RingOfIntegers.mapRingEquiv e0S.toRingEquiv)
        (mapSpec_asIdeal e0S.toRingEquiv v)).toRingHom
  have hres_embed_0 : ∀ (u : (realCyclotomicField p)ˣ) (hu : addVal v (u : _) = 0)
      (huS : addVal PS ((Units.map (eulerBaseEmbed p hp3 S).toMonoidHom u :
        (eulerRealField p S)ˣ) : _) = 0),
      resUnit PS (Units.map (eulerBaseEmbed p hp3 S).toMonoidHom u) huS =
        Units.map quotMap0.toMonoidHom (resUnit v u hu) := by
    intro u hu huS
    have huSub : addVal v0S ((Units.map e0S.toRingEquiv.toMonoidHom u : K0Sˣ) : K0S) = 0 := by
      change addVal v0S (e0S.toRingEquiv (u : _)) = 0
      rw [addVal_mapSpec, hu]
    have hcomp : Units.map (algebraMap K0S (eulerRealField p S)).toMonoidHom
        (Units.map e0S.toRingEquiv.toMonoidHom u) =
        Units.map (eulerBaseEmbed p hp3 S).toMonoidHom u := by
      apply Units.ext; exact (eulerBaseEmbed_eq_algebraMap_subEquiv hp3 S _).symm
    have h1 := resUnit_mapSpec e0S.toRingEquiv v u hu huSub
    have h2 := resUnit_tower v0S PS (Units.map e0S.toRingEquiv.toMonoidHom u) huSub
      (by rwa [hcomp])
    rw [resUnit_congr PS hcomp.symm huS (by rwa [hcomp]), ← h2, ← h1]
    apply Units.ext; rfl
  have hFrob_PS : mapSpec (eulerFrob hS hq hqp hqS).toRingEquiv PS = PS := by
    apply IsDedekindDomain.HeightOneSpectrum.ext
    rw [mapSpec_asIdeal]
    let eO := RingOfIntegers.mapRingEquiv (eulerFrob hS hq hqp hqS).toRingEquiv
    have heO : ∀ x, eO x = eulerFrob hS hq hqp hqS • x := fun x ↦ RingOfIntegers.coe_injective rfl
    have hfr := eulerFrob_spec_mod_prime hS hq hqp hqS PS.asIdeal
    refine Ideal.ext fun y ↦ ?_
    rw [Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective]
    constructor
    · rintro ⟨x, hx, rfl⟩
      change eO x ∈ PS.asIdeal
      rw [heO]
      have hxpow : x ^ q ∈ PS.asIdeal := by
        rcases Nat.exists_eq_succ_of_ne_zero hq.ne_zero with ⟨r, hr⟩
        rw [hr, pow_succ]
        exact PS.asIdeal.mul_mem_left _ hx
      simpa using PS.asIdeal.add_mem (hfr x) hxpow
    · intro hy
      refine ⟨eO.symm y, ?_, eO.apply_symm_apply y⟩
      have hsub := hfr (eO.symm y)
      rw [← heO, eO.apply_symm_apply] at hsub
      have hpow_mem : (eO.symm y) ^ q ∈ PS.asIdeal := by simpa using PS.asIdeal.sub_mem hy hsub
      exact PS.isPrime.mem_of_pow_mem q hpow_mem
  have hval_frob_βS' :
      addVal PS ((eulerFrob hS hq hqp hqS • βS' : (eulerRealField p S)ˣ) : _) = 0 := by
    have h1 := addVal_mapSpec (eulerFrob hS hq hqp hqS).toRingEquiv PS (βS' : _)
    rw [hFrob_PS] at h1
    exact h1.trans hval_βS'
  have hval_frob_div : addVal PS ((eulerFrob hS hq hqp hqS • βS' / βS' :
      (eulerRealField p S)ˣ) : _) = 0 := by
    rw [Units.val_div_eq_div_val, addVal_div PS (Units.ne_zero _) βS'.ne_zero, hval_frob_βS',
      hval_βS', sub_self]
  have hres_frob_div : resUnit PS (eulerFrob hS hq hqp hqS • βS' / βS') hval_frob_div =
      (resUnit PS βS' hval_βS') ^ (q - 1) := by
    have hdiv_eq : eulerFrob hS hq hqp hqS • βS' / βS' =
        (eulerFrob hS hq hqp hqS • βS') * βS'⁻¹ := div_eq_mul_inv _ _
    have hinv_val : addVal PS ((βS'⁻¹ : (eulerRealField p S)ˣ) : _) = 0 := by
      rw [Units.val_inv_eq_inv_val, addVal_inv, hval_βS', neg_zero]
    rw [resUnit_congr PS hdiv_eq hval_frob_div (by
        rw [Units.val_mul, addVal_mul PS (Units.ne_zero _) (Units.ne_zero _), hval_frob_βS',
          hinv_val, add_zero]),
      resUnit_mul PS hval_frob_βS' hinv_val, resUnit_inv PS βS' hval_βS' hinv_val,
      resUnit_frob PS (eulerFrob hS hq hqp hqS) (eulerFrob_spec_mod_prime hS hq hqp hqS PS.asIdeal)
        βS' hval_βS' hval_frob_βS']
    have hq1 : q = (q - 1) + 1 := (Nat.sub_add_cancel hq.one_lt.le).symm
    conv_lhs => rw [hq1, pow_succ]
    rw [mul_inv_cancel_right]
  have hval_dS : addVal PS ((kolyDeriv hS (eulerAlphaFieldUnit hp3 a hS) :
      (eulerRealField p S)ˣ) : _) = 0 :=
    addVal_kolyDeriv_eulerAlphaFieldUnit hp3 a hS PS
  have hval_κS'_PS : addVal PS ((Units.map (eulerBaseEmbed p hp3 S).toMonoidHom κS' :
      (eulerRealField p S)ˣ) : _) = 0 := by
    change addVal PS (eulerBaseEmbed p hp3 S (κS' : _)) = 0
    rw [eulerBaseEmbed_eq_algebraMap_subEquiv, addVal_liesOver v0S PS, hram_PS_K0,
      Nat.cast_one, one_mul, show e0S (κS' : _) = e0S.toRingEquiv (κS' : _) from rfl,
      addVal_mapSpec, hval_κS']
  have hres_dS : resUnit PS (kolyDeriv hS (eulerAlphaFieldUnit hp3 a hS)) hval_dS =
      Units.map quotMap0.toMonoidHom (resUnit v κS' hval_κS') *
        (resUnit PS βS' hval_βS') ^ (p ^ m) := by
    have hβpow_val : addVal PS ((βS' ^ (p ^ m) : (eulerRealField p S)ˣ) : _) = 0 := by
      rw [Units.val_pow_eq_pow_val, addVal_pow, hval_βS', mul_zero]
    rw [resUnit_congr PS hspec_S' hval_dS (by
        rw [Units.val_mul, addVal_mul PS (Units.ne_zero _) (Units.ne_zero _), hval_κS'_PS,
          hβpow_val, add_zero]),
      resUnit_mul PS hval_κS'_PS hβpow_val, hres_embed_0 κS' hval_κS' hval_κS'_PS,
      resUnit_pow PS βS' hval_βS' (p ^ m) hβpow_val]
  have hval_z_Q : addVal Q ((z : (eulerRealField p T)ˣ) : _) = 0 := by
    rw [show z = _ from kolyDerivSub_eulerAlphaFieldUnit_eq_map hp3 a hq hqp hqS hS]
    exact addVal_eq_zero_of_isUnit Q _
  have hval_dS_Q : addVal Q ((Units.map ι.toMonoidHom
      (kolyDeriv hS (eulerAlphaFieldUnit hp3 a hS)) : (eulerRealField p T)ˣ) : _) = 0 := by
    change addVal Q (ι _) = 0
    rw [eulerSubEmbed_eq_algebraMap_subEquiv, addVal_liesOver PS_sub Q,
      show eST _ = eST.toRingEquiv _ from rfl, addVal_mapSpec, hval_dS, mul_zero]
  have hval_ι_frob : addVal Q ((Units.map ι.toMonoidHom (eulerFrob hS hq hqp hqS • βS' / βS') :
      (eulerRealField p T)ˣ) : _) = 0 := by
    change addVal Q (ι _) = 0
    rw [eulerSubEmbed_eq_algebraMap_subEquiv, addVal_liesOver PS_sub Q,
      show eST _ = eST.toRingEquiv _ from rfl, addVal_mapSpec, hval_frob_div, mul_zero]
  have hzpow_val : addVal Q ((z ^ ((q - 1) / p ^ m) : (eulerRealField p T)ˣ) : _) = 0 := by
    rw [Units.val_pow_eq_pow_val, addVal_pow, hval_z_Q, mul_zero]
  have hinv_val : addVal Q (((Units.map ι.toMonoidHom (eulerFrob hS hq hqp hqS • βS' / βS'))⁻¹ :
      (eulerRealField p T)ˣ) : _) = 0 := by
    rw [Units.val_inv_eq_inv_val, addVal_inv, hval_ι_frob, neg_zero]
  have hdiv_eq : eulerGalInsert hq hqp hqS hS (kolyPrimRoot q hq) • βT / βT =
      z ^ ((q - 1) / p ^ m) *
        (Units.map ι.toMonoidHom (eulerFrob hS hq hqp hqS • βS' / βS'))⁻¹ := by
    rw [hβ_eq, div_eq_mul_inv]
  have hRHS_mid : resUnit Q (eulerGalInsert hq hqp hqS hS (kolyPrimRoot q hq) • βT / βT) hσβ_val =
      Units.map (quotMapS.comp quotMap0).toMonoidHom
        ((resUnit v κS' hval_κS') ^ ((q - 1) / p ^ m)) := by
    rw [resUnit_congr Q hdiv_eq hσβ_val (by
        rw [Units.val_mul, addVal_mul Q (Units.ne_zero _) (Units.ne_zero _), hzpow_val, hinv_val,
          add_zero]),
      resUnit_mul Q hzpow_val hinv_val, resUnit_pow Q z hval_z_Q _ hzpow_val,
      resUnit_inv Q _ hval_ι_frob hinv_val,
      kolyVal_z_congr hp3 a hq hqp hqS hS Q hval_z_Q hval_dS_Q,
      hres_embed_S _ hval_dS hval_dS_Q, hres_embed_S _ hval_frob_div hval_ι_frob,
      hres_dS, hres_frob_div, map_mul, map_pow, map_pow, mul_pow,
      ← pow_mul, Nat.mul_div_cancel' hqM, mul_inv_cancel_right]
    apply Units.ext
    simp [Units.val_pow_eq_pow_val]
  have hcomp_q : (quotMapS.comp quotMap0).comp (resEquivZMod hp3 hq hpq v).symm.toRingHom = ιq := by
    ext x
    rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]
  rw [hRHS_mid]
  apply Units.ext
  rw [Units.coe_map, Units.coe_map]
  change (quotMapS.comp quotMap0) ((resUnit v κS' hval_κS' : _) ^ ((q - 1) / p ^ m)) =
    ιq ((resEquivZMod hp3 hq hpq v (resUnit v κS' hval_κS' : _)) ^ ((q - 1) / p ^ m))
  rw [← hcomp_q]
  simp [RingHom.comp_apply]

/-- **Ramified valuation law for `kolyKappa`**: for `T = insert q S` (`q ∉ S`, `p ^ m ∣ q - 1`)
and any height-one prime `v ∣ q` of `realCyclotomicField p`,
`(addVal v (κ(T)) : ZMod (p ^ m)) = -eulerPhi (p ^ m) q hp3 hq hpq v (κ(S))`. -/
theorem addVal_kolyKappa_insert_mod {p q : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ)
    {m : ℕ} (hm : 1 ≤ m) {S : Finset ℕ} (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S)
    (hS : IsDistinctPrimeSet p S) (hSM : ∀ ℓ ∈ S, p ^ m ∣ ℓ - 1) (hqM : p ^ m ∣ q - 1)
    (v : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
    [v.asIdeal.LiesOver (Ideal.span {(q : ℤ)})] :
    let hT := hS.insert hq hqp
    let hTM : ∀ ℓ ∈ insert q S, p ^ m ∣ ℓ - 1 := fun ℓ hℓ ↦
      (Finset.mem_insert.mp hℓ).elim (fun h ↦ h ▸ hqM) (hSM ℓ)
    let hpq : p ∣ q - 1 := dvd_trans (dvd_pow_self p (by omega : m ≠ 0)) hqM
    ((addVal v (kolyKappa hp3 a hm hT hTM : realCyclotomicField p) : ℤ) : ZMod (p ^ m)) =
      -eulerPhi (p ^ m) q hp3 hq hpq v (kolyKappa hp3 a hm hS hSM) := by
  intro hT hTM hpq
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  let T := insert q S
  have : NumberField (eulerRealField p S) := numberField_eulerRealField hS
  have : NumberField (eulerRealField p T) := numberField_eulerRealField hT
  have : IsAbelianGalois ℚ (eulerRealField p S) := isAbelianGalois_eulerRealField hS
  have : IsAbelianGalois ℚ (eulerRealField p T) := isAbelianGalois_eulerRealField hT
  let K0S := eulerRealSub p (Finset.empty_subset S)
  let K0T := eulerRealSub p (Finset.empty_subset T)
  let KS := eulerRealSub p (Finset.subset_insert q S)
  have : NumberField K0S := NumberField.of_intermediateField K0S
  have : NumberField K0T := NumberField.of_intermediateField K0T
  have : NumberField KS := NumberField.of_intermediateField KS
  let e0S := eulerBaseSubEquiv p hp3 S
  let e0T := eulerBaseSubEquiv p hp3 T
  let eST := eulerRealSubEquiv p (Finset.subset_insert q S)
  let v0S : HeightOneSpectrum (𝓞 K0S) := mapSpec e0S.toRingEquiv v
  let v0T : HeightOneSpectrum (𝓞 K0T) := mapSpec e0T.toRingEquiv v
  have : v0S.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) := mapSpec_liesOver_int e0S.toRingEquiv v q
  have : v0T.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) := mapSpec_liesOver_int e0T.toRingEquiv v q
  obtain ⟨PS, hPS_over⟩ := exists_heightOne_over (L := eulerRealField p S) v0S
  have : PS.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) :=
    Ideal.LiesOver.trans PS.asIdeal v0S.asIdeal (Ideal.span {(q : ℤ)})
  let PS_sub : HeightOneSpectrum (𝓞 KS) := mapSpec eST.toRingEquiv PS
  have : PS_sub.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) :=
    mapSpec_liesOver_int eST.toRingEquiv PS q
  obtain ⟨Q, hQ_over_PS⟩ := exists_heightOne_over (L := eulerRealField p T) PS_sub
  have : Q.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) :=
    Ideal.LiesOver.trans Q.asIdeal PS_sub.asIdeal (Ideal.span {(q : ℤ)})
  have hQ_over_v0T : Q.asIdeal.LiesOver v0T.asIdeal :=
    kolyVal_tower_liesOver hp3 hq hqp hS v PS Q
  obtain ⟨hram_Z, hram_KS, hram_K0, -, -, -, -⟩ :=
    ramification_and_uniformizer_at_q hp3 hq hqp hqS hS Q.asIdeal
  have hq1_cast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
    rw [Nat.cast_sub hq.one_lt.le, Nat.cast_one]
  have hq1_ne : (q - 1 : ℤ) ≠ 0 := by have := hq.one_lt; omega
  have hval_q_v : addVal v (q : realCyclotomicField p) = 1 := by
    rw [addVal_natCast_prime hq v,
      (ramificationIdx_and_card_quotient_realCyclotomic hp3 hq hpq v).1]; rfl
  have hval_q_PS : addVal PS (q : eulerRealField p S) = 1 := by
    have h1 : addVal Q (q : eulerRealField p T) = (q - 1 : ℤ) := by
      rw [addVal_natCast_prime hq Q, hram_Z, hq1_cast]
    have h2 : addVal Q (q : eulerRealField p T) = (q - 1 : ℤ) * addVal PS_sub (q : KS) := by
      have hcast : (q : eulerRealField p T) = algebraMap KS (eulerRealField p T) (q : KS) := by
        simp
      rw [hcast, addVal_liesOver PS_sub Q, hram_KS, hq1_cast]
    have hPS_sub : addVal PS_sub (q : KS) = 1 :=
      mul_left_cancel₀ hq1_ne (by rw [mul_one, ← h2, h1])
    have hmap := addVal_mapSpec eST.toRingEquiv PS (q : eulerRealField p S)
    rw [map_natCast] at hmap
    exact hmap.symm.trans hPS_sub
  have hram_PS_K0 : PS.asIdeal.ramificationIdx (𝓞 K0S) = 1 := by
    have hcast : (q : eulerRealField p S) = algebraMap K0S (eulerRealField p S) (q : K0S) := by
      simp
    have h1 := addVal_liesOver v0S PS (q : K0S)
    rw [← hcast, hval_q_PS] at h1
    have h2 : addVal v0S (q : K0S) = 1 := by
      have hm' := addVal_mapSpec e0S.toRingEquiv v (q : realCyclotomicField p)
      rw [map_natCast] at hm'
      exact hm'.trans hval_q_v
    rw [h2, mul_one] at h1
    exact_mod_cast h1.symm
  let κS := kolyKappa hp3 a hm hS hSM
  let βS := kolyBeta hp3 a hm hS hSM
  let κT := kolyKappa hp3 a hm hT hTM
  let βT := kolyBeta hp3 a hm hT hTM
  have hval_κT_Q : addVal Q (eulerBaseEmbed p hp3 T (κT : realCyclotomicField p)) =
      (q - 1 : ℤ) * addVal v (κT : realCyclotomicField p) := by
    rw [eulerBaseEmbed_eq_algebraMap_subEquiv, addVal_liesOver v0T Q, hram_K0, hq1_cast,
      show e0T (κT : _) = e0T.toRingEquiv (κT : _) from rfl, addVal_mapSpec]
  have hval_βT : addVal Q (βT : eulerRealField p T) =
      -((q - 1) / p ^ m : ℕ) * addVal v (κT : realCyclotomicField p) := by
    have h0 := addVal_kolyDeriv_eulerAlphaFieldUnit hp3 a hT Q
    dsimp only at h0
    rw [kolyKappa_spec hp3 a hm hT hTM, Units.val_mul, Units.val_pow_eq_pow_val,
      addVal_mul Q (Units.ne_zero _) (pow_ne_zero _ (Units.ne_zero _)), addVal_pow] at h0
    change addVal Q (eulerBaseEmbed p hp3 T (κT : _)) +
      ((p ^ m : ℕ) : ℤ) * addVal Q (βT : _) = 0 at h0
    rw [hval_κT_Q] at h0
    have hM_mul : ((p ^ m : ℕ) : ℤ) * ((q - 1) / p ^ m : ℕ) = (q - 1 : ℤ) := by
      have h1 : p ^ m * ((q - 1) / p ^ m) = q - 1 := Nat.mul_div_cancel' hqM
      have h2 : ((p ^ m * ((q - 1) / p ^ m) : ℕ) : ℤ) = ((q - 1 : ℕ) : ℤ) :=
        congrArg Nat.cast h1
      simpa [hq1_cast] using h2
    have hlin : (q - 1 : ℤ) * addVal v (κT : realCyclotomicField p) =
        ((p ^ m : ℕ) : ℤ) * (((q - 1) / p ^ m : ℕ) * addVal v (κT : realCyclotomicField p)) := by
      rw [← mul_assoc, hM_mul]
    have hM_ne : ((p ^ m : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero m hp.out.ne_zero
    apply mul_left_cancel₀ hM_ne
    linarith
  let k : ℤ := addVal PS (βS : eulerRealField p S)
  let qK : (realCyclotomicField p)ˣ :=
    Units.mk0 (q : realCyclotomicField p) (Nat.cast_ne_zero.mpr hq.ne_zero)
  let qKS : (eulerRealField p S)ˣ :=
    Units.mk0 (q : eulerRealField p S) (Nat.cast_ne_zero.mpr hq.ne_zero)
  let κS' : (realCyclotomicField p)ˣ := κS * qK ^ (((p ^ m : ℕ) : ℤ) * k)
  let βS' : (eulerRealField p S)ˣ := βS * qKS ^ (-k)
  have hval_βS' : addVal PS (βS' : eulerRealField p S) = 0 := by
    dsimp only [βS', qKS]
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val,
      addVal_mul PS βS.ne_zero (zpow_ne_zero _ (Units.ne_zero _)), addVal_zpow]
    change k + (-k) * addVal PS (q : eulerRealField p S) = 0
    rw [hval_q_PS]; ring
  have hval_κS_v : addVal v (κS : realCyclotomicField p) = -(((p ^ m : ℕ) : ℤ) * k) := by
    have h0 := addVal_kolyDeriv_eulerAlphaFieldUnit hp3 a hS PS
    dsimp only at h0
    rw [kolyKappa_spec hp3 a hm hS hSM, Units.val_mul, Units.val_pow_eq_pow_val,
      addVal_mul PS (Units.ne_zero _) (pow_ne_zero _ (Units.ne_zero _)), addVal_pow] at h0
    have hκS_PS : addVal PS (eulerBaseEmbed p hp3 S (κS : _)) =
        addVal v (κS : realCyclotomicField p) := by
      rw [eulerBaseEmbed_eq_algebraMap_subEquiv, addVal_liesOver v0S PS, hram_PS_K0,
        Nat.cast_one, one_mul, show e0S (κS : _) = e0S.toRingEquiv (κS : _) from rfl,
        addVal_mapSpec]
    change addVal PS (eulerBaseEmbed p hp3 S (κS : _)) + ((p ^ m : ℕ) : ℤ) * k = 0 at h0
    linarith
  have hval_κS' : addVal v (κS' : realCyclotomicField p) = 0 := by
    dsimp only [κS', qK]
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val,
      addVal_mul v κS.ne_zero (zpow_ne_zero _ (Units.ne_zero _)), addVal_zpow, hval_κS_v]
    change -(((p ^ m : ℕ) : ℤ) * k) + (((p ^ m : ℕ) : ℤ) * k) * addVal v (q : _) = 0
    rw [hval_q_v]; ring
  have hspec_S' : kolyDeriv hS (eulerAlphaFieldUnit hp3 a hS) =
      Units.map (eulerBaseEmbed p hp3 S).toMonoidHom κS' * βS' ^ (p ^ m) := by
    rw [kolyKappa_spec hp3 a hm hS hSM]
    apply Units.ext
    dsimp only [κS', βS', qK, qKS]
    rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      Units.coe_map, Units.coe_map, Units.val_mul, Units.val_mul,
      Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
    change (eulerBaseEmbed p hp3 S (κS : _)) * (βS : eulerRealField p S) ^ (p ^ m) =
      (eulerBaseEmbed p hp3 S ((κS : _) * (q : _) ^ (((p ^ m : ℕ) : ℤ) * k))) *
        ((βS : eulerRealField p S) * (q : eulerRealField p S) ^ (-k)) ^ (p ^ m)
    have hq_ne : (q : eulerRealField p S) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    have hqpow : ((q : eulerRealField p S) ^ (-k)) ^ (p ^ m) =
        (q : eulerRealField p S) ^ (-(((p ^ m : ℕ) : ℤ) * k)) := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
    rw [map_mul, map_zpow₀, map_natCast, mul_pow, hqpow]
    calc (eulerBaseEmbed p hp3 S (κS : _)) * (βS : eulerRealField p S) ^ (p ^ m)
        = (eulerBaseEmbed p hp3 S (κS : _)) * (βS : eulerRealField p S) ^ (p ^ m) *
            ((q : eulerRealField p S) ^ (((p ^ m : ℕ) : ℤ) * k) *
              (q : eulerRealField p S) ^ (-(((p ^ m : ℕ) : ℤ) * k))) := by
          rw [← zpow_add₀ hq_ne, add_neg_cancel, zpow_zero, mul_one]
      _ = _ := by ring
  have hfrob_βS' : eulerFrob hS hq hqp hqS • βS' / βS' = eulerFrob hS hq hqp hqS • βS / βS := by
    apply Units.ext
    dsimp only [βS', qKS]
    have hq_fix : eulerFrob hS hq hqp hqS (q : eulerRealField p S) = (q : eulerRealField p S) :=
      map_natCast _ q
    have hval_smul : ∀ u : (eulerRealField p S)ˣ,
        ((eulerFrob hS hq hqp hqS • u : (eulerRealField p S)ˣ) : eulerRealField p S) =
          eulerFrob hS hq hqp hqS (u : eulerRealField p S) := fun _ ↦ rfl
    rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, hval_smul, hval_smul,
      Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0, map_mul, map_zpow₀, hq_fix,
      mul_div_mul_right _ _ (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne_zero))]
  have hβ_eq := kolyBeta_gal_insert hp3 a hm hq hqp hqS hS hSM hqM
  dsimp only at hβ_eq
  rw [← hfrob_βS'] at hβ_eq
  have : Q.asIdeal.IsMaximal := Q.isMaximal
  let : Field (𝓞 (eulerRealField p T) ⧸ Q.asIdeal) := Ideal.Quotient.field Q.asIdeal
  have : CharP (𝓞 (eulerRealField p T) ⧸ Q.asIdeal) q := by
    have hqQ : (q : 𝓞 (eulerRealField p T)) ∈ Q.asIdeal := by
      have h1 : (q : ℤ) ∈ Ideal.span {(q : ℤ)} := Ideal.subset_span rfl
      rw [Q.asIdeal.over_def (Ideal.span {(q : ℤ)}), Ideal.under_def, Ideal.mem_comap] at h1
      simpa using h1
    have hq0 : ((q : ℕ) : 𝓞 (eulerRealField p T) ⧸ Q.asIdeal) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk Q.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
      exact hqQ
    exact (CharP.charP_iff_prime_eq_zero hq).mpr hq0
  let ιq : ZMod q →+* 𝓞 (eulerRealField p T) ⧸ Q.asIdeal := ZMod.castHom (dvd_refl q) _
  let g := kolyPrimRoot q hq
  obtain ⟨hσβ_val, hLHS_res⟩ := kolyVal_lhs_resUnit hp3 hq hqp hqS hS Q βT
  have hRHS_res := kolyVal_rhs_resUnit hp3 a hm hq hqp hqS hS hqM v PS Q hram_PS_K0
    κS' βS' hval_κS' hval_βS' hspec_S' βT hβ_eq hσβ_val
  let c : (ZMod q)ˣ := Units.map (resEquivZMod hp3 hq hpq v).toMonoidHom (resUnit v κS' hval_κS')
  have hEq_q : g ^ addVal Q (βT : eulerRealField p T) = c ^ ((q - 1) / p ^ m) := by
    have h1 := hLHS_res.symm.trans hRHS_res
    apply Units.ext
    exact ιq.injective (congrArg Units.val h1)
  have hEq_g : g ^ (-(↑((q - 1) / p ^ m) * addVal v (κT : realCyclotomicField p))) =
      g ^ (((kolyDlog q hq c).val * ((q - 1) / p ^ m) : ℕ) : ℤ) := by
    rw [zpow_natCast, pow_mul, kolyPrimRoot_pow_dlog, ← hEq_q, hval_βT, neg_mul]
  have hord_dvd : ((q - 1 : ℕ) : ℤ) ∣
      -(↑((q - 1) / p ^ m) * addVal v (κT : realCyclotomicField p)) -
        (((kolyDlog q hq c).val * ((q - 1) / p ^ m) : ℕ) : ℤ) := by
    have h1 : g ^ (-(↑((q - 1) / p ^ m) * addVal v (κT : realCyclotomicField p)) -
        (((kolyDlog q hq c).val * ((q - 1) / p ^ m) : ℕ) : ℤ)) = 1 := by
      rw [zpow_sub, hEq_g, mul_inv_cancel]
    have hord := orderOf_dvd_iff_zpow_eq_one.mpr h1
    rwa [orderOf_kolyPrimRoot q hq] at hord
  have hfactor : (((q - 1) / p ^ m : ℕ) : ℤ) * ((p ^ m : ℕ) : ℤ) ∣
      (((q - 1) / p ^ m : ℕ) : ℤ) *
        (-addVal v (κT : realCyclotomicField p) - ((kolyDlog q hq c).val : ℤ)) := by
    have hmul1 : (((q - 1) / p ^ m : ℕ) : ℤ) * ((p ^ m : ℕ) : ℤ) = ((q - 1 : ℕ) : ℤ) := by
      have h1 : ((q - 1) / p ^ m) * p ^ m = q - 1 := Nat.div_mul_cancel hqM
      exact_mod_cast h1
    have hmul2 : (((q - 1) / p ^ m : ℕ) : ℤ) *
        (-addVal v (κT : realCyclotomicField p) - ((kolyDlog q hq c).val : ℤ)) =
        -(↑((q - 1) / p ^ m) * addVal v (κT : realCyclotomicField p)) -
          (((kolyDlog q hq c).val * ((q - 1) / p ^ m) : ℕ) : ℤ) := by
      push_cast; ring
    rw [hmul1, hmul2]; exact hord_dvd
  have hqdiv_ne : (((q - 1) / p ^ m : ℕ) : ℤ) ≠ 0 := by
    have hpos : 0 < (q - 1) / p ^ m :=
      Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hqM) (pow_pos hp.out.pos m)
    exact_mod_cast hpos.ne'
  have hdvd_M : ((p ^ m : ℕ) : ℤ) ∣
      (-addVal v (κT : realCyclotomicField p) - ((kolyDlog q hq c).val : ℤ)) :=
    (mul_dvd_mul_iff_left hqdiv_ne).mp hfactor
  have hcast_eq :
      ((-addVal v (κT : realCyclotomicField p) : ℤ) : ZMod (p ^ m)) =
        ((kolyDlog q hq c).val : ZMod (p ^ m)) := by
    rw [← sub_eq_zero]
    have h0 : ((-addVal v (κT : realCyclotomicField p) - ((kolyDlog q hq c).val : ℤ) : ℤ) :
        ZMod (p ^ m)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ m)).mpr hdvd_M
    simpa using h0
  have hphi_eq : eulerPhi (p ^ m) q hp3 hq hpq v κS =
      ((kolyDlog q hq c).val : ZMod (p ^ m)) := by
    have h1 : eulerPhi (p ^ m) q hp3 hq hpq v κS' =
        ((kolyDlog q hq c).val : ZMod (p ^ m)) :=
      eulerPhi_of_addVal_zero hp3 hq hpq v κS' hval_κS'
    rw [← h1]
    dsimp only [κS', qK]
    rw [eulerPhi_mul hp3 hq hpq hqM, eulerPhi_zpow hp3 hq hpq hqM, eulerPhi_natCast_q, mul_zero,
      add_zero]
  rw [hphi_eq, ← hcast_eq, Int.cast_neg, neg_neg]

/-! ### 4. Teichmüller Eigenspace Projection `kolyKappaEig` -/

/-- The `i`-th Teichmüller idempotent coefficient `d⁻¹ · ω_p(σ)^{-2i} ∈ ZMod (p ^ m)` for
`σ ∈ Gal(realCyclotomicField p/ℚ)`, where `d = (p - 1) / 2`. -/
noncomputable def kolyIdempCoeff (p : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p) (m i : ℕ)
    (σ : Gal(realCyclotomicField p/ℚ)) : ZMod (p ^ m) :=
  let d := (p - 1) / 2
  have hcop : d.Coprime (p ^ m) := by
    have hlt : d < p := by omega
    have hpos : 0 < d := by omega
    exact ((hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hlt)).symm).pow_right m
  ((ZMod.unitOfCoprime d hcop)⁻¹ : (ZMod (p ^ m))ˣ) *
    (((galRealTeichmullerSq p m hp3 σ) ^ i)⁻¹ : (ZMod (p ^ m))ˣ)

lemma kolyIdempCoeff_mul {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (m i : ℕ)
    (τ σ : Gal(realCyclotomicField p/ℚ)) :
    kolyIdempCoeff p hp3 m i (τ * σ) =
      (((galRealTeichmullerSq p m hp3 τ) ^ i)⁻¹ : (ZMod (p ^ m))ˣ) *
        kolyIdempCoeff p hp3 m i σ := by
  dsimp only [kolyIdempCoeff]
  rw [map_mul, mul_pow, mul_inv, Units.val_mul]
  ring

/-- The Teichmüller idempotent orthogonality sum `∑ σ, ω_p(σ)^{2i} * e_i(σ) = 1` in
`ZMod (p ^ m)`. -/
lemma sum_galRealTeichmullerSq_mul_kolyIdempCoeff {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (m i : ℕ) :
    ∑ σ : Gal(realCyclotomicField p/ℚ),
      (((galRealTeichmullerSq p m hp3 σ) ^ i : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) *
        kolyIdempCoeff p hp3 m i σ = 1 := by
  let d : ℕ := (p - 1) / 2
  have hcop : d.Coprime (p ^ m) := by
    have hlt : d < p := by omega
    have hpos : 0 < d := by omega
    exact ((hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hlt)).symm).pow_right m
  have hterm : ∀ σ : Gal(realCyclotomicField p/ℚ),
      (((galRealTeichmullerSq p m hp3 σ) ^ i : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) *
        kolyIdempCoeff p hp3 m i σ =
        (((ZMod.unitOfCoprime d hcop)⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) := fun σ ↦ by
    dsimp only [kolyIdempCoeff]
    rw [mul_left_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcardG : Fintype.card Gal(realCyclotomicField p/ℚ) = d := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, finrank_realCyclotomicField hp3]
  rw [hcardG, ← ZMod.coe_unitOfCoprime d hcop, ← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- The Teichmüller eigenspace projector on `(realCyclotomicField p)ˣ` modulo `(p ^ m)`-th powers:
`x ↦ ∏ σ, (σ • x) ^ (kolyIdempCoeff p hp3 m i σ).val`. -/
noncomputable def kolyProject (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (m i : ℕ)
    (x : (realCyclotomicField p)ˣ) : (realCyclotomicField p)ˣ :=
  ∏ σ : Gal(realCyclotomicField p/ℚ), (σ • x) ^ (kolyIdempCoeff p hp3 m i σ).val

lemma kolyProject_eq {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (m i : ℕ)
    (x : (realCyclotomicField p)ˣ) :
    kolyProject p hp3 m i x =
      ∏ σ : Gal(realCyclotomicField p/ℚ), (σ • x) ^ (kolyIdempCoeff p hp3 m i σ).val := by
  rfl

@[simp]
lemma kolyProject_one {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (m i : ℕ) :
    kolyProject p hp3 m i 1 = 1 := by
  simp [kolyProject]

lemma kolyProject_mul {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (m i : ℕ)
    (x y : (realCyclotomicField p)ˣ) :
    kolyProject p hp3 m i (x * y) = kolyProject p hp3 m i x * kolyProject p hp3 m i y := by
  simp only [kolyProject, smul_mul', mul_pow, Finset.prod_mul_distrib]

lemma kolyProject_pow {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (m i : ℕ)
    (x : (realCyclotomicField p)ˣ) (n : ℕ) :
    kolyProject p hp3 m i (x ^ n) = (kolyProject p hp3 m i x) ^ n := by
  dsimp only [kolyProject]
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [smul_pow', ← pow_mul, mul_comm, pow_mul]

/-- Modulo `(p ^ m)`-th powers, `kolyProject p hp3 m i x` transforms under `τ ∈ Gal(K⁺/ℚ)` by
the character `ω_p(τ)^{2i}`. -/
lemma kolyProject_gal_mod_pow {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (m i : ℕ)
    (τ : Gal(realCyclotomicField p/ℚ)) (x : (realCyclotomicField p)ˣ) :
    ∃ u : (realCyclotomicField p)ˣ,
      τ • kolyProject p hp3 m i x =
        (kolyProject p hp3 m i x) ^
          (((galRealTeichmullerSq p m hp3 τ) ^ i : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)).val *
        u ^ (p ^ m) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  let ωτ : (ZMod (p ^ m))ˣ := (galRealTeichmullerSq p m hp3 τ) ^ i
  -- Reindex `τ • ∏ σ, (σ • x)^{c_σ}` as `∏ σ, (σ • x)^{c_{τ⁻¹ σ}}`.
  have hshift : τ • kolyProject p hp3 m i x =
      ∏ σ : Gal(realCyclotomicField p/ℚ),
        (σ • x) ^ (kolyIdempCoeff p hp3 m i (τ⁻¹ * σ)).val := by
    dsimp only [kolyProject]
    rw [show τ • _ = (MulDistribMulAction.toMulAut _ _ τ) _ from rfl, map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
    change τ • (σ • x) ^ (kolyIdempCoeff p hp3 m i σ).val =
      ((τ * σ) • x) ^ (kolyIdempCoeff p hp3 m i (τ⁻¹ * (τ * σ))).val
    rw [inv_mul_cancel_left, smul_pow', ← mul_smul]
  have hcoeff : ∀ σ : Gal(realCyclotomicField p/ℚ),
      ∃ q : ℤ, ((kolyIdempCoeff p hp3 m i (τ⁻¹ * σ)).val : ℤ) -
        ((kolyIdempCoeff p hp3 m i σ).val * (ωτ : ZMod (p ^ m)).val : ℤ) =
          q * ((p ^ m : ℕ) : ℤ) := by
    intro σ
    have hmod : (kolyIdempCoeff p hp3 m i (τ⁻¹ * σ) : ZMod (p ^ m)) =
        kolyIdempCoeff p hp3 m i σ * (ωτ : ZMod (p ^ m)) := by
      rw [kolyIdempCoeff_mul, map_inv, inv_pow, inv_inv]
      ring
    have hdvd : ((p ^ m : ℕ) : ℤ) ∣
        ((kolyIdempCoeff p hp3 m i (τ⁻¹ * σ)).val : ℤ) -
          ((kolyIdempCoeff p hp3 m i σ).val * (ωτ : ZMod (p ^ m)).val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hmod, sub_self]
    obtain ⟨q, hq⟩ := hdvd
    exact ⟨q, by linarith⟩
  let qf : Gal(realCyclotomicField p/ℚ) → ℤ := fun σ ↦ (hcoeff σ).choose
  refine ⟨∏ σ : Gal(realCyclotomicField p/ℚ), (σ • x) ^ qf σ, ?_⟩
  rw [hshift, kolyProject, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast (_ ^ qf σ), ← zpow_mul,
    ← zpow_add]
  congr 1
  have hq := (hcoeff σ).choose_spec
  change ((kolyIdempCoeff p hp3 m i (τ⁻¹ * σ)).val : ℤ) -
    ((kolyIdempCoeff p hp3 m i σ).val * (ωτ : ZMod (p ^ m)).val : ℤ) =
      qf σ * ((p ^ m : ℕ) : ℤ) at hq
  dsimp only [ωτ] at hq
  push_cast at hq ⊢
  linarith

/-- The `ω_p^{2i}`-eigenspace Kolyvagin class `κ_i(S) ∈ (realCyclotomicField p)ˣ`. -/
noncomputable def kolyKappaEig {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ)
    {m : ℕ} (hm : 1 ≤ m) (i : ℕ) {S : Finset ℕ} (hS : IsDistinctPrimeSet p S)
    (hSM : ∀ ℓ ∈ S, p ^ m ∣ ℓ - 1) : (realCyclotomicField p)ˣ :=
  kolyProject p hp3 m i (kolyKappa hp3 a hm hS hSM)

lemma kolyKappaEig_gal_mod_pow {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ)
    {m : ℕ} (hm : 1 ≤ m) (i : ℕ) {S : Finset ℕ} (hS : IsDistinctPrimeSet p S)
    (hSM : ∀ ℓ ∈ S, p ^ m ∣ ℓ - 1) (τ : Gal(realCyclotomicField p/ℚ)) :
    ∃ u : (realCyclotomicField p)ˣ,
      τ • kolyKappaEig hp3 a hm i hS hSM =
        (kolyKappaEig hp3 a hm i hS hSM) ^
          (((galRealTeichmullerSq p m hp3 τ) ^ i : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)).val *
        u ^ (p ^ m) :=
  kolyProject_gal_mod_pow hp3 m i τ _

lemma kolyKappaEig_empty_mod_pow {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ)
    {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    ∃ u : (realCyclotomicField p)ˣ,
      kolyKappaEig hp3 a hm i (IsDistinctPrimeSet.empty p) (by simp) * u ^ (p ^ m) =
        kolyProject p hp3 m i
          (Units.map (algebraMap (𝓞 (realCyclotomicField p)) (realCyclotomicField p)).toMonoidHom
            ((cyclotomicUnit p hp3 a) ^ 2)) := by
  obtain ⟨β, hβ⟩ := kolyKappa_empty_mod_pow hp3 a hm
  refine ⟨kolyProject p hp3 m i β, ?_⟩
  rw [kolyKappaEig, ← kolyProject_pow, ← kolyProject_mul, hβ]

/-- **Unramified valuation law for `kolyKappaEig`**: `p ^ m ∣ addVal v (κ_i(S))` for every prime
`v` not dividing any `ℓ ∈ S`. -/
theorem dvd_addVal_kolyKappaEig {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ)
    {m : ℕ} (hm : 1 ≤ m) (i : ℕ) {S : Finset ℕ} (hS : IsDistinctPrimeSet p S)
    (hSM : ∀ ℓ ∈ S, p ^ m ∣ ℓ - 1)
    (v : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
    (hv : ∀ ℓ ∈ S, (ℓ : 𝓞 (realCyclotomicField p)) ∉ v.asIdeal) :
    ((p ^ m : ℕ) : ℤ) ∣ addVal v (kolyKappaEig hp3 a hm i hS hSM : realCyclotomicField p) := by
  dsimp only [kolyKappaEig, kolyProject]
  change ((p ^ m : ℕ) : ℤ) ∣ addVal v (Units.coeHom (realCyclotomicField p) _)
  rw [map_prod (Units.coeHom (realCyclotomicField p))]
  simp only [Units.coeHom_apply]
  rw [addVal_prod v _ _ (fun σ _ ↦ Units.ne_zero _)]
  refine Finset.dvd_sum fun σ _ ↦ ?_
  rw [Units.val_pow_eq_pow_val, addVal_pow]
  refine dvd_mul_of_dvd_right ?_ _
  have hval_σ : addVal v ((σ • kolyKappa hp3 a hm hS hSM : (realCyclotomicField p)ˣ) :
      realCyclotomicField p) =
      addVal (mapSpec σ.symm.toRingEquiv v)
        (kolyKappa hp3 a hm hS hSM : realCyclotomicField p) := by
    have h1 := addVal_mapSpec σ.symm.toRingEquiv v
      ((σ • kolyKappa hp3 a hm hS hSM : (realCyclotomicField p)ˣ) : realCyclotomicField p)
    rw [← h1]
    congr 1
    exact σ.symm_apply_apply _
  rw [hval_σ]
  exact dvd_addVal_kolyKappa hp3 a hm hS hSM (mapSpec σ.symm.toRingEquiv v)
    (fun ℓ hℓ ↦ mapSpec_natCast_not_mem σ.symm.toRingEquiv v (hv ℓ hℓ))

/-- **Ramified valuation law for `kolyKappaEig`**: for `T = insert q S` (`q ∉ S`, `p ^ m ∣ q - 1`)
and every prime `v ∣ q` of `realCyclotomicField p`,
`(addVal v (κ_i(T)) : ZMod (p ^ m)) = -eulerPhi (p ^ m) q hp3 hq hpq v (κ_i(S))`. -/
theorem addVal_kolyKappaEig_insert_mod {p q : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ)
    {m : ℕ} (hm : 1 ≤ m) (i : ℕ) {S : Finset ℕ} (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S)
    (hS : IsDistinctPrimeSet p S) (hSM : ∀ ℓ ∈ S, p ^ m ∣ ℓ - 1) (hqM : p ^ m ∣ q - 1)
    (v : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
    [v.asIdeal.LiesOver (Ideal.span {(q : ℤ)})] :
    let hT := hS.insert hq hqp
    let hTM : ∀ ℓ ∈ insert q S, p ^ m ∣ ℓ - 1 := fun ℓ hℓ ↦
      (Finset.mem_insert.mp hℓ).elim (fun h ↦ h ▸ hqM) (hSM ℓ)
    let hpq : p ∣ q - 1 := dvd_trans (dvd_pow_self p (by omega : m ≠ 0)) hqM
    ((addVal v (kolyKappaEig hp3 a hm i hT hTM : realCyclotomicField p) : ℤ) : ZMod (p ^ m)) =
      -eulerPhi (p ^ m) q hp3 hq hpq v (kolyKappaEig hp3 a hm i hS hSM) := by
  intro hT hTM hpq
  dsimp only [kolyKappaEig, kolyProject]
  change ((addVal v (Units.coeHom (realCyclotomicField p) _) : ℤ) : ZMod (p ^ m)) = _
  rw [map_prod (Units.coeHom (realCyclotomicField p))]
  simp only [Units.coeHom_apply]
  rw [addVal_prod v _ _ (fun σ _ ↦ Units.ne_zero _),
    eulerPhi_prod hp3 hq hpq hqM, Int.cast_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.val_pow_eq_pow_val, addVal_pow, Int.cast_mul, Int.cast_natCast,
    eulerPhi_pow hp3 hq hpq hqM, ← mul_neg]
  congr 1
  let vσ := mapSpec σ.symm.toRingEquiv v
  have : vσ.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) :=
    mapSpec_liesOver_int σ.symm.toRingEquiv v q
  have : (mapSpec σ.toRingEquiv vσ).asIdeal.LiesOver (Ideal.span {(q : ℤ)}) :=
    mapSpec_liesOver_int σ.toRingEquiv vσ q
  have hval_σ : addVal v ((σ • kolyKappa hp3 a hm hT hTM : (realCyclotomicField p)ˣ) :
      realCyclotomicField p) =
      addVal vσ (kolyKappa hp3 a hm hT hTM : realCyclotomicField p) := by
    have h1 := addVal_mapSpec σ.symm.toRingEquiv v
      ((σ • kolyKappa hp3 a hm hT hTM : (realCyclotomicField p)ˣ) : realCyclotomicField p)
    rw [← h1]; congr 1; exact σ.symm_apply_apply _
  rw [hval_σ, addVal_kolyKappa_insert_mod hp3 a hm hq hqp hqS hS hSM hqM vσ]
  congr 1
  have hphi_σ := eulerPhi_mapSpec (M := p ^ m) hp3 hq hpq σ vσ
    (kolyKappa hp3 a hm hS hSM)
  have hv_eq : mapSpec σ.toRingEquiv vσ = v := by
    have htr : σ.symm.toRingEquiv.trans σ.toRingEquiv = RingEquiv.refl _ :=
      RingEquiv.ext fun x ↦ σ.apply_symm_apply x
    dsimp only [vσ]; rw [← mapSpec_trans, htr, mapSpec_id]
  simpa [hv_eq] using hphi_σ.symm

/-- Galois equivariance of `addVal` on `kolyKappaEig` modulo `p ^ m`. -/
lemma addVal_kolyKappaEig_mapSpec_mod {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ)
    {m : ℕ} (hm : 1 ≤ m) (i : ℕ) {S : Finset ℕ} (hS : IsDistinctPrimeSet p S)
    (hSM : ∀ ℓ ∈ S, p ^ m ∣ ℓ - 1) (τ : Gal(realCyclotomicField p/ℚ))
    (v : HeightOneSpectrum (𝓞 (realCyclotomicField p))) :
    ((addVal (mapSpec τ.toRingEquiv v)
      (kolyKappaEig hp3 a hm i hS hSM : realCyclotomicField p) : ℤ) : ZMod (p ^ m)) =
      (((galRealTeichmullerSq p m hp3 τ) ^ i)⁻¹ : (ZMod (p ^ m))ˣ) *
        ((addVal v (kolyKappaEig hp3 a hm i hS hSM : realCyclotomicField p) : ℤ) :
          ZMod (p ^ m)) := by
  obtain ⟨u, hu⟩ := kolyKappaEig_gal_mod_pow hp3 a hm i hS hSM τ⁻¹
  have h1 : addVal (mapSpec τ.toRingEquiv v)
      (kolyKappaEig hp3 a hm i hS hSM : realCyclotomicField p) =
      addVal v ((τ⁻¹ • kolyKappaEig hp3 a hm i hS hSM : (realCyclotomicField p)ˣ) :
        realCyclotomicField p) := by
    have h2 := addVal_mapSpec τ.toRingEquiv v
      ((τ⁻¹ • kolyKappaEig hp3 a hm i hS hSM : (realCyclotomicField p)ˣ) :
        realCyclotomicField p)
    rw [← h2]; congr 1; exact (τ.apply_symm_apply _).symm
  rw [h1, hu, Units.val_mul, Units.val_pow_eq_pow_val (kolyKappaEig hp3 a hm i hS hSM),
    Units.val_pow_eq_pow_val u (p ^ m),
    addVal_mul v (pow_ne_zero _ (Units.ne_zero _)) (pow_ne_zero _ u.ne_zero),
    addVal_pow, addVal_pow, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
    Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val,
    map_inv, inv_pow]

end Iwasawa
