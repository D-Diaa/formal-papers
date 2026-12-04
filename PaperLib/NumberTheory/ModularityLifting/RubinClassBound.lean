module

public import PaperLib.NumberTheory.ModularityLifting.KummerSpiegelung
import PaperLib.NumberTheory.ModularityLifting.CyclotomicUnitOrder
import PaperLib.NumberTheory.ModularityLifting.KummerExtension
import PaperLib.NumberTheory.ModularityLifting.KummerUnit
import PaperLib.NumberTheory.ModularityLifting.RubinChebotarev
import Mathlib.GroupTheory.PGroup
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.Splitting

/-!
# Rubin's Class-Group Eigenspace Bound and Ribet's Converse

This module completes the Euler-system induction (Rubin 1990) bounding the orders of the
Teichmüller eigenspaces of the real cyclotomic class group `Cl(K⁺)[p^∞]` by those of the real
cyclotomic unit quotient `(𝓞 K⁺)ˣ ⧸ C⁺`, and deduces Ribet's converse of Herbrand's theorem:

* `card_realClassGroupEigenspace_le`: for `1 ≤ i < (p - 1) / 2`,
  `Nat.card (realGalEigenspace p hp3 (realClassGroupAction p) i) ≤`
  `Nat.card (realGalEigenspace p hp3 (realUnitQuotAction p hp3) i)`.
* `card_realClassGroupEigenspace_eq`: combining the upper bound over all `1 ≤ i < (p - 1) / 2`
  with the analytic class number formula gives equality in every eigenspace.
* `ribet_direction_classGroup`: for prime `p ≥ 5` and even `k` with `2 ≤ k ≤ p - 3`, if
  `(p : ℤ) ∣ (bernoulli k).num`, then the `ω_p^{1 - k}`-eigenspace of `Cl(ℚ(ζ_p))[p]` is
  nontrivial.
-/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField IsCyclotomicExtension.Rat
open scoped NumberField nonZeroDivisors

public section

namespace Iwasawa

/-! ### 1. Odd-Order Roots of Unity and Prime Splitting in `realCyclotomicField p` -/

/-- Any element of `(realCyclotomicField p)ˣ` of odd finite order is `1`. -/
private lemma eq_one_of_pow_odd_eq_one_realCyclotomicField {p : ℕ} [Fact p.Prime] {r : ℕ}
    (hr : Odd r) {z : (realCyclotomicField p)ˣ} (hz : z ^ r = 1) : z = 1 := by
  let Kp := realCyclotomicField p
  have hr_pos : 0 < r := hr.pos
  have hz_pow : (z : Kp) ^ r = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hz
  have hz_inv_pow : ((z⁻¹ : Kpˣ) : Kp) ^ r = 1 := by
    have hinv : (z⁻¹) ^ r = 1 := by rw [inv_pow, hz, inv_one]
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hinv
  have hz_int : IsIntegral ℤ (z : Kp) :=
    IsIntegral.of_pow hr_pos (hz_pow ▸ isIntegral_one)
  have hz_inv_int : IsIntegral ℤ ((z⁻¹ : Kpˣ) : Kp) :=
    IsIntegral.of_pow hr_pos (hz_inv_pow ▸ isIntegral_one)
  let u : (𝓞 Kp)ˣ :=
    { val := ⟨(z : Kp), hz_int⟩
      inv := ⟨((z⁻¹ : Kpˣ) : Kp), hz_inv_int⟩
      val_inv := Subtype.ext (Units.mul_inv z)
      inv_val := Subtype.ext (Units.inv_mul z) }
  have hu_pow : u ^ r = 1 := Units.ext (Subtype.ext hz_pow)
  have hu_tors : u ∈ NumberField.Units.torsion Kp := by
    rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨r, hr_pos, hu_pow⟩
  have hu_sq : u ^ 2 = 1 := by
    have hcard : Nat.card (NumberField.Units.torsion Kp) = 2 := torsionOrder_realCyclotomicField
    have hord := orderOf_dvd_natCard (⟨u, hu_tors⟩ : NumberField.Units.torsion Kp)
    rw [hcard, orderOf_dvd_iff_pow_eq_one] at hord
    exact congrArg (Subtype.val : NumberField.Units.torsion Kp → (𝓞 Kp)ˣ) hord
  rcases hr with ⟨k, rfl⟩
  have hu_one : u = 1 := by
    calc u = 1 ^ k * u := by rw [one_pow, one_mul]
      _ = (u ^ 2) ^ k * u := by rw [hu_sq]
      _ = u ^ (2 * k + 1) := by rw [← pow_mul, pow_succ]
      _ = 1 := hu_pow
  exact Units.ext (congrArg (fun w : (𝓞 Kp)ˣ ↦ (w.1 : Kp)) hu_one)

/-- Galois action on prime ideal classes in `realCyclotomicField p` agrees with `mapSpec`. -/
private lemma realClassGroupAction_classGroupMk {p : ℕ} [Fact p.Prime]
    (σ : Gal(realCyclotomicField p/ℚ))
    (v : HeightOneSpectrum (𝓞 (realCyclotomicField p))) :
    realClassGroupAction p σ v.classGroupMk = (mapSpec σ.toRingEquiv v).classGroupMk := by
  rw [realClassGroupAction_apply, v.classGroupMk_eq_mk0, RingEquiv.classGroupEquiv_mk0,
    (mapSpec σ.toRingEquiv v).classGroupMk_eq_mk0]
  exact congrArg ClassGroup.mk0 (Subtype.ext (mapSpec_asIdeal σ.toRingEquiv v).symm)

/-- For a prime `q` with `p ∣ q - 1` and a prime `v₀ ∣ q` of `realCyclotomicField p`, the map
`τ ↦ mapSpec τ.toRingEquiv v₀` is a bijection from `Gal(realCyclotomicField p/ℚ)` onto the
primes of `𝓞 (realCyclotomicField p)` containing `q`. -/
private lemma mapSpec_bijective_over_split_prime {p q : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (hq : q.Prime) (hpq : p ∣ q - 1)
    (v₀ : HeightOneSpectrum (𝓞 (realCyclotomicField p)))
    [v₀.asIdeal.LiesOver (Ideal.span {(q : ℤ)})] :
    Function.Injective (fun τ : Gal(realCyclotomicField p/ℚ) ↦ mapSpec τ.toRingEquiv v₀) ∧
    ∀ v : HeightOneSpectrum (𝓞 (realCyclotomicField p)),
      (q : 𝓞 (realCyclotomicField p)) ∈ v.asIdeal ↔
        ∃ τ : Gal(realCyclotomicField p/ℚ), mapSpec τ.toRingEquiv v₀ = v := by
  let Kp := realCyclotomicField p
  let P : Ideal ℤ := Ideal.span {(q : ℤ)}
  have hP_prime : P.IsPrime := by
    rw [Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hq.ne_zero)]
    exact Nat.prime_iff_prime_int.mp hq
  have hP_max : P.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
  have hmem_iff_lo : ∀ v : HeightOneSpectrum (𝓞 Kp),
      (q : 𝓞 Kp) ∈ v.asIdeal ↔ v.asIdeal.LiesOver P := by
    intro v
    constructor
    · intro hqv
      refine ⟨?_⟩
      have hle : P ≤ Ideal.comap (algebraMap ℤ (𝓞 Kp)) v.asIdeal := by
        rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
        simpa using hqv
      have : v.asIdeal.IsPrime := v.isPrime
      have hne_top : Ideal.comap (algebraMap ℤ (𝓞 Kp)) v.asIdeal ≠ ⊤ :=
        (Ideal.IsPrime.comap (algebraMap ℤ (𝓞 Kp))).ne_top
      exact hP_max.eq_of_le hne_top hle
    · intro hlo
      have h1 : (q : ℤ) ∈ P := Ideal.subset_span rfl
      rw [hlo.over, Ideal.mem_comap] at h1
      simpa using h1
  -- Transitivity: every prime `v` over `q` is `mapSpec τ.toRingEquiv v₀` for some `τ`.
  have hsurj : ∀ v : HeightOneSpectrum (𝓞 Kp),
      (q : 𝓞 Kp) ∈ v.asIdeal → ∃ τ : Gal(Kp/ℚ), mapSpec τ.toRingEquiv v₀ = v := by
    intro v hqv
    have hlo : v.asIdeal.LiesOver P := (hmem_iff_lo v).mp hqv
    obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup P v₀.asIdeal v.asIdeal Gal(Kp/ℚ)
    refine ⟨τ, HeightOneSpectrum.ext ?_⟩
    rw [mapSpec_asIdeal, ← hτ, Ideal.pointwise_smul_def]
    congr 1
  -- Counting primes over `P`: every `Q ∈ P.primesOver (𝓞 Kp)` has `e = 1` and `f = 1`.
  have hncard : (P.primesOver (𝓞 Kp)).ncard = Fintype.card Gal(Kp/ℚ) := by
    have hrank : Module.finrank ℤ (𝓞 Kp) = Fintype.card Gal(Kp/ℚ) := by
      rw [NumberField.RingOfIntegers.rank Kp, ← Nat.card_eq_fintype_card,
        IsGalois.card_aut_eq_finrank]
    rw [← hrank,
      Ideal.ncard_primesOver_eq_finrank_iff_forall_ramificationIdx_eq_one_and_inertiaDeg_eq_one P]
    intro Q hQ
    rcases hQ with ⟨hQ_prime, hQ_lo⟩
    have hQ_ne_bot : Q ≠ ⊥ := by
      intro hbot
      have hq0 : (q : ℤ) ∈ P := Ideal.subset_span rfl
      rw [hQ_lo.over, hbot, Ideal.mem_comap, Ideal.mem_bot, eq_intCast, Int.cast_natCast,
        Nat.cast_eq_zero] at hq0
      exact hq.ne_zero hq0
    let vQ : HeightOneSpectrum (𝓞 Kp) := ⟨Q, hQ_prime, hQ_ne_bot⟩
    have hrc := ramificationIdx_and_card_quotient_realCyclotomic hp3 hq hpq vQ
    refine ⟨hrc.1, ?_⟩
    have hQ_max : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q P
    let _ := Ideal.Quotient.field P
    have : NeZero q := ⟨hq.ne_zero⟩
    have hcard_P : Nat.card (ℤ ⧸ P) = q := by
      rw [Nat.card_congr (Int.quotientSpanNatEquivZMod q).toEquiv, Nat.card_eq_fintype_card,
        ZMod.card]
    have hpow := Module.natCard_eq_pow_finrank (K := ℤ ⧸ P) (V := 𝓞 Kp ⧸ Q)
    rw [← Ideal.inertiaDeg_eq_of_isMaximal P Q, hcard_P, hrc.2] at hpow
    have hpow' : q ^ 1 = q ^ Q.inertiaDeg ℤ := by rw [pow_one]; exact hpow
    exact (Nat.pow_right_injective hq.two_le hpow').symm
  -- Injectivity from surjection onto a finite set of equal cardinality.
  let φ : Gal(Kp/ℚ) → P.primesOver (𝓞 Kp) := fun τ ↦
    ⟨(mapSpec τ.toRingEquiv v₀).asIdeal, (mapSpec τ.toRingEquiv v₀).isPrime,
      mapSpec_liesOver_int τ.toRingEquiv v₀ q⟩
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨Q, hQ_prime, hQ_lo⟩
    have hQ_ne_bot : Q ≠ ⊥ := by
      intro hbot
      have hq0 : (q : ℤ) ∈ P := Ideal.subset_span rfl
      rw [hQ_lo.over, hbot, Ideal.mem_comap, Ideal.mem_bot, eq_intCast, Int.cast_natCast,
        Nat.cast_eq_zero] at hq0
      exact hq.ne_zero hq0
    let vQ : HeightOneSpectrum (𝓞 Kp) := ⟨Q, hQ_prime, hQ_ne_bot⟩
    obtain ⟨τ, hτ⟩ := hsurj vQ ((hmem_iff_lo vQ).mpr hQ_lo)
    exact ⟨τ, Subtype.ext (congrArg HeightOneSpectrum.asIdeal hτ)⟩
  have hfin_over : (P.primesOver (𝓞 Kp)).Finite :=
    Algebra.QuasiFinite.finite_primesOver (S := 𝓞 Kp) P
  let _ : Fintype (P.primesOver (𝓞 Kp)) := hfin_over.fintype
  have hcard_eq : Fintype.card Gal(Kp/ℚ) = Fintype.card (P.primesOver (𝓞 Kp)) := by
    rw [← hncard, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  have hφ_inj : Function.Injective φ :=
    (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hφ_surj, hcard_eq⟩ |>.1
  refine ⟨fun τ₁ τ₂ h ↦ hφ_inj (Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)), fun v ↦ ?_⟩
  constructor
  · exact hsurj v
  · rintro ⟨τ, rfl⟩
    have : (mapSpec τ.toRingEquiv v₀).asIdeal.LiesOver P :=
      mapSpec_liesOver_int τ.toRingEquiv v₀ q
    exact (hmem_iff_lo _).mpr this

/-- The finite set of height-one primes of `𝓞 (realCyclotomicField p)` dividing some `ℓ ∈ S`. -/
private lemma exists_finset_primes_over_set {p : ℕ} [Fact p.Prime] (S : Finset ℕ)
    (hS : IsDistinctPrimeSet p S) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 (realCyclotomicField p))),
      ∀ v : HeightOneSpectrum (𝓞 (realCyclotomicField p)),
        v ∈ T ↔ ∃ ℓ ∈ S, (ℓ : 𝓞 (realCyclotomicField p)) ∈ v.asIdeal := by
  classical
  let Kp := realCyclotomicField p
  have hfin_one : ∀ ℓ ∈ S,
      ({v : HeightOneSpectrum (𝓞 Kp) | (ℓ : 𝓞 Kp) ∈ v.asIdeal}).Finite := by
    intro ℓ hℓ
    have hℓp : ℓ.Prime := hS.prime_of_mem hℓ
    let P : Ideal ℤ := Ideal.span {(ℓ : ℤ)}
    have hP_max : P.IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hℓp).irreducible
    have hsub : (fun v : HeightOneSpectrum (𝓞 Kp) ↦ v.asIdeal) ''
        {v : HeightOneSpectrum (𝓞 Kp) | (ℓ : 𝓞 Kp) ∈ v.asIdeal} ⊆ P.primesOver (𝓞 Kp) := by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨v.isPrime, ⟨?_⟩⟩
      have hle : P ≤ Ideal.comap (algebraMap ℤ (𝓞 Kp)) v.asIdeal := by
        rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
        simpa using hv
      have : v.asIdeal.IsPrime := v.isPrime
      exact hP_max.eq_of_le (Ideal.IsPrime.comap (algebraMap ℤ (𝓞 Kp))).ne_top hle
    have hfin_img := (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 Kp) P).subset hsub
    exact hfin_img.of_finite_image (fun v₁ _ v₂ _ h ↦ HeightOneSpectrum.ext h)
  have hfin_all : ({v : HeightOneSpectrum (𝓞 Kp) | ∃ ℓ ∈ S, (ℓ : 𝓞 Kp) ∈ v.asIdeal}).Finite := by
    have heq : {v : HeightOneSpectrum (𝓞 Kp) | ∃ ℓ ∈ S, (ℓ : 𝓞 Kp) ∈ v.asIdeal} =
        ⋃ ℓ ∈ S, {v : HeightOneSpectrum (𝓞 Kp) | (ℓ : 𝓞 Kp) ∈ v.asIdeal} := by
      ext v; simp
    rw [heq]
    exact S.finite_toSet.biUnion fun ℓ hℓ ↦ hfin_one ℓ hℓ
  exact ⟨hfin_all.toFinset, fun v ↦ Set.Finite.mem_toFinset hfin_all⟩

/-! ### 2. The `i`-th Eigenspace Projector on `Cl(K⁺)` -/

/-- `p`-group order characterization for a `realGalEigenspace` of a finite commutative group. -/
private lemma exists_card_realGalEigenspace_eq_pow {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {M : Type*} [CommGroup M] [Finite M]
    (act : Gal(realCyclotomicField p/ℚ) →* MulAut M) (i : ℕ) :
    ∃ a : ℕ, Nat.card (realGalEigenspace p hp3 act i) = p ^ a ∧
      ∀ x ∈ realGalEigenspace p hp3 act i, x ^ (p ^ a) = 1 := by
  let E := realGalEigenspace p hp3 act i
  have hpg : IsPGroup p E := by
    intro x
    have hx : x.1 ∈ pPrimarySubgroup p M := (realGalEigenspace_le_pPrimarySubgroup hp3 act i) x.2
    obtain ⟨n, hn⟩ := (mem_pPrimarySubgroup_iff).mp hx
    exact ⟨n, Subtype.ext (by rw [Subgroup.coe_pow]; exact hn)⟩
  obtain ⟨a, ha⟩ := (IsPGroup.iff_card (p := p) (G := E)).mp hpg
  refine ⟨a, ha, fun x hx ↦ ?_⟩
  have hord := orderOf_dvd_natCard (⟨x, hx⟩ : E)
  rw [ha, orderOf_dvd_iff_pow_eq_one] at hord
  have := congrArg (Subtype.val : E → M) hord
  rwa [Subgroup.coe_pow] at this

/-- Existence of a `Gal(K⁺/ℚ)`-equivariant retraction `projCl : Cl(K⁺) →* A_i` onto the
`ω_p^{2i}`-eigenspace `A_i` of `Cl(K⁺)`. -/
private lemma exists_classGroup_eigenspace_projector {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (i : ℕ) :
    let A := realGalEigenspace p hp3 (realClassGroupAction p) i
    ∃ proj : ClassGroup (𝓞 (realCyclotomicField p)) →* A,
      (∀ x : A, proj x.1 = x) ∧
      (∀ (σ : Gal(realCyclotomicField p/ℚ)) (c : ClassGroup (𝓞 (realCyclotomicField p))),
        (proj (realClassGroupAction p σ c)).1 = realClassGroupAction p σ (proj c).1) := by
  intro A
  let Kp := realCyclotomicField p
  let G := Gal(Kp/ℚ)
  let h : ℕ := Nat.card (ClassGroup (𝓞 Kp))
  have hh_pos : 0 < h := Nat.card_pos
  let e : ℕ := h.factorization p
  let u : ℕ := h / p ^ e
  have hpe_dvd : p ^ e ∣ h := Nat.ordProj_dvd h p
  have hhu : p ^ e * u = h := Nat.mul_div_cancel' hpe_dvd
  have hcop_pu : p.Coprime u := by
    rw [hp.out.coprime_iff_not_dvd]
    intro hpu
    have hdvd_succ : p ^ (e + 1) ∣ h := by
      rcases hpu with ⟨k, hk⟩
      exact ⟨k, by rw [← hhu, hk, pow_succ]; ring⟩
    have hle : e + 1 ≤ e := (hp.out.pow_dvd_iff_le_factorization hh_pos.ne').mp hdvd_succ
    omega
  obtain ⟨a, _, ha_pow⟩ := exists_card_realGalEigenspace_eq_pow hp3 (realClassGroupAction p) i
  let N : ℕ := max (max e a) 1
  have hN1 : 1 ≤ N := le_max_right _ _
  have heN : e ≤ N := le_trans (le_max_left e a) (le_max_left _ _)
  have haN : a ≤ N := le_trans (le_max_right e a) (le_max_left _ _)
  have hcop_uN : u.Coprime (p ^ N) := hcop_pu.symm.pow_right N
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.out.ne_zero⟩
  let uInv : ℕ := (((ZMod.unitOfCoprime u hcop_uN)⁻¹ : (ZMod (p ^ N))ˣ) : ZMod (p ^ N)).val
  let t : ℕ := u * uInv
  have ht_mod : t ≡ 1 [MOD p ^ N] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    dsimp only [t, uInv]
    rw [Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime u hcop_uN,
      ← Units.val_mul, mul_inv_cancel, Units.val_one]
  let raw : ClassGroup (𝓞 Kp) →* ClassGroup (𝓞 Kp) :=
    { toFun := fun c ↦ ∏ σ : G,
        (realClassGroupAction p σ (c ^ t)) ^ (kolyIdempCoeff p hp3 N i σ).val
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [mul_pow, Finset.prod_mul_distrib] }
  have hct_pow : ∀ c : ClassGroup (𝓞 Kp), (c ^ t) ^ (p ^ N) = 1 := fun c ↦ by
    have h1 : (c ^ u) ^ (p ^ e) = 1 := by
      rw [← pow_mul, mul_comm, hhu]
      exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard c)
    have h2 : (c ^ u) ^ (p ^ N) = 1 := by
      rw [← Nat.add_sub_of_le heN, pow_add, pow_mul, h1, one_pow]
    dsimp only [t]
    rw [pow_mul, ← pow_mul, mul_comm uInv, pow_mul, h2, one_pow]
  have hraw_pow : ∀ c : ClassGroup (𝓞 Kp), (raw c) ^ (p ^ N) = 1 := fun c ↦ by
    dsimp only [raw, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun σ _ ↦ ?_
    rw [← pow_mul, mul_comm, pow_mul, ← map_pow, hct_pow c, map_one, one_pow]
  have hraw_gal : ∀ (τ : G) (c : ClassGroup (𝓞 Kp)),
      realClassGroupAction p τ (raw c) = raw (realClassGroupAction p τ c) := fun τ c ↦ by
    dsimp only [raw, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [map_prod]
    refine Finset.prod_congr rfl fun σ _ ↦ ?_
    rw [map_pow, ← MulAut.mul_apply, ← map_mul, IsMulCommutative.is_comm.comm τ σ, map_mul,
      MulAut.mul_apply, map_pow]
  have hraw_eig : ∀ (τ : G) (c : ClassGroup (𝓞 Kp)),
      realClassGroupAction p τ (raw c) =
        (raw c) ^
          (((galRealTeichmullerSq p N hp3 τ) ^ i : (ZMod (p ^ N))ˣ) : ZMod (p ^ N)).val := by
    intro τ c
    let ωτ : (ZMod (p ^ N))ˣ := (galRealTeichmullerSq p N hp3 τ) ^ i
    dsimp only [raw, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [map_prod, ← Finset.prod_pow]
    let g : G → ClassGroup (𝓞 Kp) := fun σ ↦
      (realClassGroupAction p σ (c ^ t)) ^ (kolyIdempCoeff p hp3 N i (τ⁻¹ * σ)).val
    refine (Fintype.prod_equiv (Equiv.mulLeft τ) _ g fun σ ↦ ?_).trans ?_
    · dsimp only [g, Equiv.coe_mulLeft]
      rw [map_pow, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel_left]
    · refine Finset.prod_congr rfl fun σ _ ↦ ?_
      dsimp only [g]
      rw [← pow_mul]
      have hmod : (kolyIdempCoeff p hp3 N i (τ⁻¹ * σ) : ZMod (p ^ N)) =
          kolyIdempCoeff p hp3 N i σ * (ωτ : ZMod (p ^ N)) := by
        rw [kolyIdempCoeff_mul, map_inv, inv_pow, inv_inv]; ring
      have hterm_pow : (realClassGroupAction p σ (c ^ t)) ^ (p ^ N) = 1 := by
        rw [← map_pow, hct_pow c, map_one]
      refine pow_eq_pow_of_modEq ?_ hterm_pow
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_mul,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact hmod
  have hraw_mem : ∀ c : ClassGroup (𝓞 Kp), raw c ∈ A := fun c ↦
    (mem_realGalEigenspace_iff_of_pow_eq_one hp3 hN1 (hraw_pow c)).mpr fun τ ↦ hraw_eig τ c
  let proj : ClassGroup (𝓞 Kp) →* A :=
    { toFun := fun c ↦ ⟨raw c, hraw_mem c⟩
      map_one' := Subtype.ext (map_one raw)
      map_mul' := fun x y ↦ Subtype.ext (map_mul raw x y) }
  refine ⟨proj, fun x ↦ Subtype.ext ?_, fun σ c ↦ (hraw_gal σ c).symm⟩
  have hxN : x.1 ^ (p ^ N) = 1 := by
    rw [← Nat.add_sub_of_le haN, pow_add, pow_mul, ha_pow x.1 x.2, one_pow]
  have hxt : x.1 ^ t = x.1 := by
    simpa [pow_one] using pow_eq_pow_of_modEq ht_mod hxN
  have hact := (mem_realGalEigenspace_iff_of_pow_eq_one hp3 hN1 hxN).mp x.2
  change raw x.1 = x.1
  dsimp only [raw, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [hxt]
  have hterms : ∀ σ : G,
      (realClassGroupAction p σ x.1) ^ (kolyIdempCoeff p hp3 N i σ).val =
        x.1 ^ ((((galRealTeichmullerSq p N hp3 σ) ^ i : (ZMod (p ^ N))ˣ) : ZMod (p ^ N)).val *
          (kolyIdempCoeff p hp3 N i σ).val) := fun σ ↦ by
    rw [hact σ, ← pow_mul]
  simp_rw [hterms]
  rw [Finset.prod_pow_eq_pow_sum]
  conv_rhs => rw [← pow_one x.1]
  refine pow_eq_pow_of_modEq ?_ hxN
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sum, Nat.cast_one]
  simp_rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  exact sum_galRealTeichmullerSq_mul_kolyIdempCoeff hp3 N i

/-! ### 3. Prime-Power Divisibility and Quotient-Order Helpers -/

/-- Exact `p`-divisibility of an integer from the additive order of its reduction mod `p ^ m`. -/
private lemma prime_pow_dvd_and_not_dvd_of_addOrderOf_zmod {p m d : ℕ} [hp : Fact p.Prime]
    (hd : d < m) {z : ℤ} (hord : addOrderOf (z : ZMod (p ^ m)) = p ^ (m - d)) :
    ((p ^ d : ℕ) : ℤ) ∣ z ∧ ¬ ((p ^ (d + 1) : ℕ) : ℤ) ∣ z := by
  have hp_pos : 0 < p := hp.out.pos
  have h0 : p ^ (m - d) • (z : ZMod (p ^ m)) = 0 := by
    rw [← hord]; exact addOrderOf_nsmul_eq_zero _
  rw [nsmul_eq_mul, ← Int.cast_natCast (p ^ (m - d)), ← Int.cast_mul,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have hdvd : ((p ^ d : ℕ) : ℤ) ∣ z := by
    rcases h0 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpm : ((p ^ m : ℕ) : ℤ) = ((p ^ (m - d) : ℕ) : ℤ) * ((p ^ d : ℕ) : ℤ) := by
      exact_mod_cast (by
        rw [← pow_add, Nat.sub_add_cancel (by omega)] : p ^ m = p ^ (m - d) * p ^ d)
    have hne : ((p ^ (m - d) : ℕ) : ℤ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    calc ((p ^ (m - d) : ℕ) : ℤ) * z = ((p ^ m : ℕ) : ℤ) * k := hk
      _ = ((p ^ (m - d) : ℕ) : ℤ) * (((p ^ d : ℕ) : ℤ) * k) := by rw [hpm, mul_assoc]
  refine ⟨hdvd, fun hbad ↦ ?_⟩
  have hmd1 : p ^ (m - d - 1) • (z : ZMod (p ^ m)) = 0 := by
    rw [nsmul_eq_mul, ← Int.cast_natCast (p ^ (m - d - 1)), ← Int.cast_mul,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    rcases hbad with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpm : ((p ^ m : ℕ) : ℤ) = ((p ^ (m - d - 1) : ℕ) : ℤ) * ((p ^ (d + 1) : ℕ) : ℤ) := by
      exact_mod_cast (by
        rw [← pow_add]
        congr 1; omega : p ^ m = p ^ (m - d - 1) * p ^ (d + 1))
    rw [hk, ← mul_assoc, ← hpm]
  have hdvd_ord : p ^ (m - d) ∣ p ^ (m - d - 1) := by
    rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero hmd1
  have hle : p ^ (m - d) ≤ p ^ (m - d - 1) := Nat.le_of_dvd (pow_pos hp_pos _) hdvd_ord
  have hlt : p ^ (m - d - 1) < p ^ (m - d) :=
    Nat.pow_lt_pow_right hp.out.one_lt (by omega)
  omega

/-- Third-isomorphism cardinality identity for adjoining one cyclic generator to `H ≤ A`. -/
private lemma card_quotient_eq_orderOf_mul_card_quotient_sup_zpowers {A : Type*} [CommGroup A]
    (H : Subgroup A) (c : A) :
    Nat.card (A ⧸ H) =
      orderOf (QuotientGroup.mk c : A ⧸ H) * Nat.card (A ⧸ (H ⊔ Subgroup.zpowers c)) := by
  let H' : Subgroup A := H ⊔ Subgroup.zpowers c
  let qc : A ⧸ H := QuotientGroup.mk c
  have hle : H ≤ H' := le_sup_left
  have hmap : H'.map (QuotientGroup.mk' H) = Subgroup.zpowers qc := by
    have hH_bot : H.map (QuotientGroup.mk' H) = ⊥ := by
      ext x
      simp only [Subgroup.mem_map, Subgroup.mem_bot]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact (QuotientGroup.eq_one_iff a).mpr ha
      · rintro rfl
        exact ⟨1, H.one_mem, map_one _⟩
    have hzc : (Subgroup.zpowers c).map (QuotientGroup.mk' H) = Subgroup.zpowers qc :=
      MonoidHom.map_zpowers (QuotientGroup.mk' H) c
    dsimp only [H']
    rw [Subgroup.map_sup, hH_bot, bot_sup_eq, hzc]
  have hcard1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (H'.map (QuotientGroup.mk' H))
  have heq1 := QuotientGroup.quotientQuotientEquivQuotient H H' hle
  rw [Nat.card_congr heq1.toEquiv, hmap, Nat.card_zpowers, mul_comm] at hcard1
  exact hcard1

/-! ### 4. Rubin's Euler-System Induction Bound on `Cl(K⁺)[p^∞](ω_p^{2i})` -/

/-- **Rubin's Euler-system bound**: for `1 ≤ i < (p - 1) / 2`, the order of the `ω_p^{2i}`-
eigenspace of `Cl(K⁺)[p^∞]` is bounded above by the order of the `ω_p^{2i}`-eigenspace of
`(𝓞 K⁺)ˣ ⧸ C⁺`. -/
theorem card_realClassGroupEigenspace_le {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    {i : ℕ} (hi_pos : 1 ≤ i) (hi_lt : i < (p - 1) / 2) :
    Nat.card (realGalEigenspace p hp3 (realClassGroupAction p) i) ≤
      Nat.card (realGalEigenspace p hp3 (realUnitQuotAction p hp3) i) := by
  classical
  let Kp := realCyclotomicField p
  let G := Gal(Kp/ℚ)
  let Ai := realGalEigenspace p hp3 (realClassGroupAction p) i
  let Bi := realGalEigenspace p hp3 (realUnitQuotAction p hp3) i
  have : Finite (ClassGroup (𝓞 Kp)) := inferInstance
  have : Finite ((𝓞 Kp)ˣ ⧸ cyclotomicUnitSubgroup p hp3) := finite_realUnitQuot p hp3
  obtain ⟨a, ha_card, ha_pow⟩ := exists_card_realGalEigenspace_eq_pow hp3 (realClassGroupAction p) i
  obtain ⟨b, hb_card, hb_pow⟩ :=
    exists_card_realGalEigenspace_eq_pow hp3 (realUnitQuotAction p hp3) i
  let m : ℕ := a + b + 1
  have hm : 1 ≤ m := by omega
  let M : ℕ := p ^ m
  have hModd : Odd M := (hp.out.odd_of_ne_two (by omega)).pow
  obtain ⟨projCl, hproj_id, hproj_gal⟩ := exists_classGroup_eigenspace_projector hp3 i
  -- Strong induction on `Nat.card (Ai ⧸ H)`.
  have hind : ∀ (N : ℕ) (H : Subgroup Ai) (S : Finset ℕ) (hS : IsDistinctPrimeSet p S)
      (hSM : ∀ ℓ ∈ S, M ∣ ℓ - 1) (d : ℕ),
      Nat.card (Ai ⧸ H) = N →
      d ≤ b →
      (∀ v : HeightOneSpectrum (𝓞 Kp),
        (∃ ℓ ∈ S, (ℓ : 𝓞 Kp) ∈ v.asIdeal) → projCl v.classGroupMk ∈ H) →
      orderOf (QuotientGroup.mk
        (kolyKappaEig hp3 (kummerPrimitiveRoot p) hm i hS hSM) : modPowQuot Kpˣ M) =
        p ^ (m - d) →
      Nat.card (Ai ⧸ H) ≤ p ^ d := by
    intro N
    refine Nat.strongRecOn N fun N ih H S hS hSM d hN hd_le hHS hordS ↦ ?_
    by_cases htop : H = ⊤
    · subst htop
      have hcard1 : Nat.card (Ai ⧸ (⊤ : Subgroup Ai)) = 1 := by
        have : Subsingleton (Ai ⧸ (⊤ : Subgroup Ai)) := by
          refine ⟨fun x y ↦ ?_⟩
          obtain ⟨a₁, rfl⟩ := QuotientGroup.mk_surjective x
          obtain ⟨a₂, rfl⟩ := QuotientGroup.mk_surjective y
          exact QuotientGroup.eq.mpr (Subgroup.mem_top _)
        have : Unique (Ai ⧸ (⊤ : Subgroup Ai)) := uniqueOfSubsingleton 1
        exact Nat.card_unique
      rw [hcard1]
      exact Nat.one_le_pow d p hp.out.pos
    · -- Pick `c ∈ Ai \ H` and let `qc = [c] ∈ Ai ⧸ H`.
      have hex_c : ∃ c : Ai, c ∉ H := by
        by_contra hall
        push Not at hall
        exact htop (eq_top_iff.mpr fun x _ ↦ hall x)
      obtain ⟨c, hcH⟩ := hex_c
      let qc : Ai ⧸ H := QuotientGroup.mk c
      have hqc_ne : qc ≠ 1 := fun h1 ↦ hcH ((QuotientGroup.eq_one_iff c).mp h1)
      have hqc_pow_a : qc ^ (p ^ a) = 1 := by
        change QuotientGroup.mk (c ^ (p ^ a)) = (1 : Ai ⧸ H)
        rw [show c ^ (p ^ a) = 1 from Subtype.ext (by rw [Subgroup.coe_pow]; exact ha_pow c.1 c.2)]
        rfl
      obtain ⟨n, hn_le_a, hord_qc⟩ :=
        (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one hqc_pow_a)
      have hn_pos : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        rw [hn0, pow_zero, orderOf_eq_one_iff] at hord_qc
        exact hqc_ne hord_qc
      -- Apply Chebotarev to choose `q ∉ S` and `v₀ ∣ q` with `[v₀] = c` and maximal `eulerPhi`.
      let κS := kolyKappaEig hp3 (kummerPrimitiveRoot p) hm i hS hSM
      obtain ⟨q, hq, hqp, hqS, hqM, v₀, hv₀_lo, hv₀_class, _, haddOrd_phi⟩ :=
        exists_prime_chebotarev_koly hp3 hm c.1 κS S
      have : v₀.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) := hv₀_lo
      have hpq : p ∣ q - 1 := dvd_trans (dvd_pow_self p (by omega : m ≠ 0)) hqM
      let T : Finset ℕ := insert q S
      have hT : IsDistinctPrimeSet p T := hS.insert hq hqp
      have hTM : ∀ ℓ ∈ T, M ∣ ℓ - 1 := fun ℓ hℓ ↦
        (Finset.mem_insert.mp hℓ).elim (fun h ↦ h ▸ hqM) (hSM ℓ)
      let κT := kolyKappaEig hp3 (kummerPrimitiveRoot p) hm i hT hTM
      -- Exact `p`-divisibility of `addVal v₀ κT`.
      have hval_T_ord : addOrderOf ((addVal v₀ (κT : Kp) : ℤ) : ZMod M) = p ^ (m - d) := by
        have hins := addVal_kolyKappaEig_insert_mod hp3 (kummerPrimitiveRoot p) hm i hq hqp hqS
          hS hSM hqM v₀
        change ((addVal v₀ (κT : Kp) : ℤ) : ZMod M) = -eulerPhi M q hp3 hq hpq v₀ κS at hins
        rw [hins, addOrderOf_neg, haddOrd_phi]
        exact hordS
      have hdm : d < m := by omega
      obtain ⟨hdvd_v₀_T, hndvd_v₀_T⟩ :=
        prime_pow_dvd_and_not_dvd_of_addOrderOf_zmod hdm hval_T_ord
      -- Write `orderOf ([κT] : modPowQuot Kpˣ M) = p ^ (m - d')` and take a `(p ^ d')`-th root `u`.
      have hκT_ord_dvd : orderOf (QuotientGroup.mk κT : modPowQuot Kpˣ M) ∣ p ^ m :=
        orderOf_dvd_of_pow_eq_one (modPowQuot_pow_eq_one M _)
      obtain ⟨eT, heT_le, hordT⟩ := (Nat.dvd_prime_pow hp.out).mp hκT_ord_dvd
      let d' : ℕ := m - eT
      have hd'_le_m : d' ≤ m := Nat.sub_le m eT
      have hmd'_eq : m - d' = eT := Nat.sub_sub_self heT_le
      have hκT_pow_one : (QuotientGroup.mk κT : modPowQuot Kpˣ M) ^ (p ^ (m - d')) = 1 := by
        rw [hmd'_eq, ← hordT]; exact pow_orderOf_eq_one _
      change QuotientGroup.mk (κT ^ (p ^ (m - d'))) = (1 : modPowQuot Kpˣ M) at hκT_pow_one
      rw [QuotientGroup.eq_one_iff, mem_powSubgroup_iff] at hκT_pow_one
      obtain ⟨u, hu_pow⟩ := hκT_pow_one
      have hκT_eq : κT = u ^ (p ^ d') := by
        have hdiff : (κT * (u ^ (p ^ d'))⁻¹) ^ (p ^ (m - d')) = 1 := by
          rw [mul_pow, inv_pow, ← pow_mul, ← pow_add, Nat.add_sub_of_le hd'_le_m, hu_pow,
            mul_inv_cancel]
        have hodd_e : Odd (p ^ (m - d')) := (hp.out.odd_of_ne_two (by omega)).pow
        exact mul_inv_eq_one.mp (eq_one_of_pow_odd_eq_one_realCyclotomicField hodd_e hdiff)
      have hval_κT_u : ∀ v : HeightOneSpectrum (𝓞 Kp),
          addVal v (κT : Kp) = ((p ^ d' : ℕ) : ℤ) * addVal v (u : Kp) := fun v ↦ by
        rw [hκT_eq, Units.val_pow_eq_pow_val, addVal_pow]
      -- Deduce `d' ≤ d`, `¬ p ^ (d - d' + 1) ∣ addVal v₀ u`, and unramified/Galois laws for `u`.
      have hd'_le_d : d' ≤ d := by
        by_contra hgt
        have hle1 : d + 1 ≤ d' := by omega
        have hdvd1 : ((p ^ (d + 1) : ℕ) : ℤ) ∣ ((p ^ d' : ℕ) : ℤ) := by
          exact_mod_cast Nat.pow_dvd_pow p hle1
        exact hndvd_v₀_T (dvd_trans hdvd1 ⟨addVal v₀ (u : Kp), hval_κT_u v₀⟩)
      have hd'_le_b : d' ≤ b := le_trans hd'_le_d hd_le
      have ha_le_md' : a ≤ m - d' := by omega
      have hndvd_v₀_u : ¬ ((p ^ (d - d' + 1) : ℕ) : ℤ) ∣ addVal v₀ (u : Kp) := by
        rintro ⟨k, hk⟩
        apply hndvd_v₀_T
        refine ⟨k, ?_⟩
        rw [hval_κT_u v₀, hk, ← mul_assoc]
        congr 1
        exact_mod_cast (by rw [← pow_add]; congr 1; omega : p ^ d' * p ^ (d - d' + 1) = p ^ (d + 1))
      have hdiv_outside : ∀ v : HeightOneSpectrum (𝓞 Kp),
          (∀ ℓ ∈ T, (ℓ : 𝓞 Kp) ∉ v.asIdeal) →
          ((p ^ (m - d') : ℕ) : ℤ) ∣ addVal v (u : Kp) := by
        intro v hv
        have hdvd_T := dvd_addVal_kolyKappaEig hp3 (kummerPrimitiveRoot p) hm i hT hTM v hv
        rw [hval_κT_u v] at hdvd_T
        rcases hdvd_T with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hpm : ((p ^ m : ℕ) : ℤ) = ((p ^ d' : ℕ) : ℤ) * ((p ^ (m - d') : ℕ) : ℤ) := by
          exact_mod_cast (by rw [← pow_add, Nat.add_sub_of_le hd'_le_m] :
            p ^ m = p ^ d' * p ^ (m - d'))
        have hne : ((p ^ d' : ℕ) : ℤ) ≠ 0 := by positivity
        apply mul_left_cancel₀ hne
        calc ((p ^ d' : ℕ) : ℤ) * addVal v (u : Kp) = ((p ^ m : ℕ) : ℤ) * k := hk
          _ = ((p ^ d' : ℕ) : ℤ) * (((p ^ (m - d') : ℕ) : ℤ) * k) := by rw [hpm, mul_assoc]
      -- Galois congruence for `addVal (mapSpec τ v₀) u` modulo `p ^ a`.
      let α (τ : G) : ℕ :=
        (((galRealTeichmullerSq p m hp3 τ) ^ i : (ZMod M)ˣ) : ZMod M).val
      let β (τ : G) : ℕ :=
        ((((galRealTeichmullerSq p m hp3 τ) ^ i)⁻¹ : (ZMod M)ˣ) : ZMod M).val
      have hαβ : ∀ τ : G, ((p ^ a : ℕ) : ℤ) ∣ ((α τ * β τ : ℕ) : ℤ) - 1 := fun τ ↦ by
        have h1 : ((α τ * β τ : ℕ) : ZMod M) = (1 : ZMod M) := by
          have : NeZero M := ⟨hModd.pos.ne'⟩
          dsimp only [α, β]
          rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← Units.val_mul,
            mul_inv_cancel, Units.val_one]
        have h2 : ((((α τ * β τ : ℕ) : ℤ) - 1 : ℤ) : ZMod M) = 0 := by
          rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, h1, sub_self]
        have hdvdM := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp h2
        exact dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (by omega : a ≤ m)) hdvdM
      have hval_gal_u : ∀ τ : G,
          ((p ^ a : ℕ) : ℤ) ∣
            addVal (mapSpec τ.toRingEquiv v₀) (u : Kp) - (β τ : ℤ) * addVal v₀ (u : Kp) := by
        intro τ
        have : NeZero M := ⟨hModd.pos.ne'⟩
        have hmod := addVal_kolyKappaEig_mapSpec_mod hp3 (kummerPrimitiveRoot p) hm i hT hTM τ v₀
        have hzero : ((addVal (mapSpec τ.toRingEquiv v₀) (κT : Kp) -
            (β τ : ℤ) * addVal v₀ (κT : Kp) : ℤ) : ZMod M) = 0 := by
          rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
          dsimp only [β]
          rw [ZMod.natCast_zmod_val]
          change ((addVal (mapSpec τ.toRingEquiv v₀) (κT : Kp) : ℤ) : ZMod M) -
            ((((galRealTeichmullerSq p m hp3 τ) ^ i)⁻¹ : (ZMod M)ˣ) : ZMod M) *
              ((addVal v₀ (κT : Kp) : ℤ) : ZMod M) = 0
          rw [hmod, sub_self]
        have hdvdM := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hzero
        rw [hval_κT_u (mapSpec τ.toRingEquiv v₀), hval_κT_u v₀] at hdvdM
        have hfac : ((p ^ d' : ℕ) : ℤ) * addVal (mapSpec τ.toRingEquiv v₀) (u : Kp) -
            (β τ : ℤ) * (((p ^ d' : ℕ) : ℤ) * addVal v₀ (u : Kp)) =
            ((p ^ d' : ℕ) : ℤ) *
              (addVal (mapSpec τ.toRingEquiv v₀) (u : Kp) - (β τ : ℤ) * addVal v₀ (u : Kp)) := by
          ring
        rw [hfac] at hdvdM
        rcases hdvdM with ⟨k, hk⟩
        have hdvd_md' : ((p ^ (m - d') : ℕ) : ℤ) ∣
            addVal (mapSpec τ.toRingEquiv v₀) (u : Kp) - (β τ : ℤ) * addVal v₀ (u : Kp) := by
          refine ⟨k, ?_⟩
          have hpm : ((p ^ m : ℕ) : ℤ) = ((p ^ d' : ℕ) : ℤ) * ((p ^ (m - d') : ℕ) : ℤ) := by
            exact_mod_cast (by rw [← pow_add, Nat.add_sub_of_le hd'_le_m] :
              p ^ m = p ^ d' * p ^ (m - d'))
          have hne : ((p ^ d' : ℕ) : ℤ) ≠ 0 := by positivity
          apply mul_left_cancel₀ hne
          calc ((p ^ d' : ℕ) : ℤ) * _ = ((p ^ m : ℕ) : ℤ) * k := hk
            _ = ((p ^ d' : ℕ) : ℤ) * (((p ^ (m - d') : ℕ) : ℤ) * k) := by rw [hpm, mul_assoc]
        exact dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p ha_le_md') hdvd_md'
      -- Assemble the principal-ideal relation in `Cl(K⁺)` for `u` modulo `p ^ (m - d')`.
      obtain ⟨T_S, hT_S⟩ := exists_finset_primes_over_set S hS
      obtain ⟨hmap_inj, hmap_iff⟩ := mapSpec_bijective_over_split_prime hp3 hq hpq v₀
      let T_q : Finset (HeightOneSpectrum (𝓞 Kp)) :=
        Finset.univ.image (fun τ : G ↦ mapSpec τ.toRingEquiv v₀)
      have hT_q_mem : ∀ v : HeightOneSpectrum (𝓞 Kp), v ∈ T_q ↔ (q : 𝓞 Kp) ∈ v.asIdeal := by
        intro v
        simp only [T_q, Finset.mem_image, Finset.mem_univ, true_and]
        exact (hmap_iff v).symm
      have hdisj : Disjoint T_S T_q := by
        rw [Finset.disjoint_left]
        intro v hvS hvq
        obtain ⟨ℓ, hℓS, hℓv⟩ := (hT_S v).mp hvS
        have hqv : (q : 𝓞 Kp) ∈ v.asIdeal := (hT_q_mem v).mp hvq
        have hℓp : ℓ.Prime := hS.prime_of_mem hℓS
        have hqne : q ≠ ℓ := fun h ↦ hqS (h ▸ hℓS)
        have hcop_qℓ : IsCoprime (q : ℤ) (ℓ : ℤ) :=
          Nat.isCoprime_iff_coprime.mpr ((hq.coprime_iff_not_dvd.mpr
            (fun hd ↦ hqne ((Nat.prime_dvd_prime_iff_eq hq hℓp).mp hd))))
        rcases hcop_qℓ with ⟨x, y, hxy⟩
        have h1 : (1 : 𝓞 Kp) ∈ v.asIdeal := by
          have hcast : (x : 𝓞 Kp) * (q : 𝓞 Kp) + (y : 𝓞 Kp) * (ℓ : 𝓞 Kp) = 1 := by
            exact_mod_cast hxy
          rw [← hcast]
          exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hqv) (v.asIdeal.mul_mem_left _ hℓv)
        exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
      have hT_bad : ∀ v : HeightOneSpectrum (𝓞 Kp),
          v ∉ T_S ∪ T_q → ((p ^ (m - d') : ℕ) : ℤ) ∣ addVal v (u : Kp) := by
        intro v hv
        refine hdiv_outside v fun ℓ hℓT hℓv ↦ hv ?_
        rcases Finset.mem_insert.mp hℓT with rfl | hℓS
        · exact Finset.mem_union_right _ ((hT_q_mem v).mpr hℓv)
        · exact Finset.mem_union_left _ ((hT_S v).mpr ⟨ℓ, hℓS, hℓv⟩)
      obtain ⟨cI, hcI⟩ :=
        exists_pow_eq_prod_classGroupMk_of_dvd_addVal (T_S ∪ T_q) (p ^ (m - d')) u hT_bad
      -- Project the class-group relation to `Ai ⧸ H` via `QuotientGroup.mk' H ∘ projCl`.
      let π : ClassGroup (𝓞 Kp) →* Ai ⧸ H := (QuotientGroup.mk' H).comp projCl
      have hπ_rhs : π (cI ^ ((p ^ (m - d') : ℕ) : ℤ)) = 1 := by
        rw [map_zpow, zpow_natCast]
        change QuotientGroup.mk ((projCl cI) ^ (p ^ (m - d'))) = (1 : Ai ⧸ H)
        have hpow_one : (projCl cI) ^ (p ^ (m - d')) = 1 := by
          apply Subtype.ext
          rw [Subgroup.coe_pow, ← Nat.add_sub_of_le ha_le_md', pow_add, pow_mul,
            ha_pow (projCl cI).1 (projCl cI).2, one_pow]
          rfl
        rw [hpow_one]; rfl
      have hproj_mapSpec : ∀ τ : G, projCl (mapSpec τ.toRingEquiv v₀).classGroupMk = c ^ α τ := by
        intro τ
        apply Subtype.ext
        rw [← realClassGroupAction_classGroupMk τ v₀, hproj_gal τ v₀.classGroupMk, hv₀_class,
          hproj_id c, Subgroup.coe_pow]
        have hcM : c.1 ^ M = 1 := by
          have : a ≤ m := by omega
          rw [show M = p ^ m from rfl, ← Nat.add_sub_of_le this, pow_add, pow_mul,
            ha_pow c.1 c.2, one_pow]
        exact (mem_realGalEigenspace_iff_of_pow_eq_one hp3 hm hcM).mp c.2 τ
      have hπ_rel : qc ^ (((p - 1) / 2 : ℕ) * addVal v₀ (u : Kp) : ℤ) = 1 := by
        have h0 := congrArg π hcI
        rw [hπ_rhs, map_prod, Finset.prod_union hdisj] at h0
        have hprod_S : ∏ v ∈ T_S, π (v.classGroupMk ^ addVal v (u : Kp)) = 1 := by
          refine Finset.prod_eq_one fun v hv ↦ ?_
          rw [map_zpow]
          have h1 : π v.classGroupMk = 1 :=
            (QuotientGroup.eq_one_iff (projCl v.classGroupMk)).mpr (hHS v ((hT_S v).mp hv))
          rw [h1, one_zpow]
        rw [hprod_S, one_mul] at h0
        dsimp only [T_q] at h0
        rw [Finset.prod_image (fun τ₁ _ τ₂ _ h ↦ hmap_inj h)] at h0
        have hterm : ∀ τ : G,
            π ((mapSpec τ.toRingEquiv v₀).classGroupMk ^
              addVal (mapSpec τ.toRingEquiv v₀) (u : Kp)) = qc ^ addVal v₀ (u : Kp) := by
          intro τ
          rw [map_zpow]
          change (QuotientGroup.mk (projCl (mapSpec τ.toRingEquiv v₀).classGroupMk) : Ai ⧸ H) ^
            addVal (mapSpec τ.toRingEquiv v₀) (u : Kp) = qc ^ addVal v₀ (u : Kp)
          rw [hproj_mapSpec τ, QuotientGroup.mk_pow, ← zpow_natCast, ← zpow_mul]
          obtain ⟨k₁, hk₁⟩ := hval_gal_u τ
          obtain ⟨k₂, hk₂⟩ := hαβ τ
          have hexp : (α τ : ℤ) * addVal (mapSpec τ.toRingEquiv v₀) (u : Kp) =
              addVal v₀ (u : Kp) +
                ((p ^ a : ℕ) : ℤ) *
                  ((α τ : ℤ) * k₁ + k₂ * addVal v₀ (u : Kp)) := by
            have h1 : addVal (mapSpec τ.toRingEquiv v₀) (u : Kp) =
                (β τ : ℤ) * addVal v₀ (u : Kp) + ((p ^ a : ℕ) : ℤ) * k₁ := by linarith
            have h2 : (α τ : ℤ) * (β τ : ℤ) = 1 + ((p ^ a : ℕ) : ℤ) * k₂ := by
              have : ((α τ * β τ : ℕ) : ℤ) = (α τ : ℤ) * (β τ : ℤ) := Nat.cast_mul _ _
              linarith
            calc (α τ : ℤ) * addVal (mapSpec τ.toRingEquiv v₀) (u : Kp)
                = ((α τ : ℤ) * (β τ : ℤ)) * addVal v₀ (u : Kp) +
                    ((p ^ a : ℕ) : ℤ) * ((α τ : ℤ) * k₁) := by rw [h1]; ring
              _ = (1 + ((p ^ a : ℕ) : ℤ) * k₂) * addVal v₀ (u : Kp) +
                    ((p ^ a : ℕ) : ℤ) * ((α τ : ℤ) * k₁) := by rw [h2]
              _ = _ := by ring
          rw [hexp, zpow_add, zpow_mul, zpow_natCast, hqc_pow_a, one_zpow, mul_one]
        simp_rw [hterm] at h0
        rw [Finset.prod_const, Finset.card_univ, ← zpow_natCast, ← zpow_mul, mul_comm] at h0
        have hcardG : Fintype.card G = (p - 1) / 2 := by
          rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
            finrank_realCyclotomicField hp3]
        rwa [hcardG] at h0
      -- Deduce `p ^ n ∣ addVal v₀ u` and hence `n + d' ≤ d`.
      have hord_dvd_prod : ((p ^ n : ℕ) : ℤ) ∣ (((p - 1) / 2 : ℕ) : ℤ) * addVal v₀ (u : Kp) := by
        rw [← hord_qc]
        exact orderOf_dvd_iff_zpow_eq_one.mpr hπ_rel
      have hcop_pn_d : IsCoprime ((p ^ n : ℕ) : ℤ) (((p - 1) / 2 : ℕ) : ℤ) := by
        refine Nat.isCoprime_iff_coprime.mpr ?_
        have hlt : (p - 1) / 2 < p := by omega
        have hpos : 0 < (p - 1) / 2 := by omega
        exact (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hlt)).pow_left n
      have hpn_dvd_u : ((p ^ n : ℕ) : ℤ) ∣ addVal v₀ (u : Kp) :=
        hcop_pn_d.dvd_of_dvd_mul_left hord_dvd_prod
      have hn_le_dd' : n + d' ≤ d := by
        by_contra hgt
        have hle1 : d - d' + 1 ≤ n := by omega
        have hdvd1 : ((p ^ (d - d' + 1) : ℕ) : ℤ) ∣ ((p ^ n : ℕ) : ℤ) := by
          exact_mod_cast Nat.pow_dvd_pow p hle1
        exact hndvd_v₀_u (dvd_trans hdvd1 hpn_dvd_u)
      -- Apply the induction hypothesis to `H' = H ⊔ Subgroup.zpowers c`, `T`, and `d'`.
      let H' : Subgroup Ai := H ⊔ Subgroup.zpowers c
      have hcard_mul := card_quotient_eq_orderOf_mul_card_quotient_sup_zpowers H c
      change Nat.card (Ai ⧸ H) = orderOf qc * Nat.card (Ai ⧸ H') at hcard_mul
      rw [hord_qc] at hcard_mul
      have hcard_H'_pos : 0 < Nat.card (Ai ⧸ H') := Nat.card_pos
      have hpn_gt1 : 1 < p ^ n := one_lt_pow₀ hp.out.one_lt (by omega)
      have hcard_lt : Nat.card (Ai ⧸ H') < N := by
        rw [← hN, hcard_mul]
        exact lt_mul_of_one_lt_left hcard_H'_pos hpn_gt1
      have hH'T : ∀ v : HeightOneSpectrum (𝓞 Kp),
          (∃ ℓ ∈ T, (ℓ : 𝓞 Kp) ∈ v.asIdeal) → projCl v.classGroupMk ∈ H' := by
        rintro v ⟨ℓ, hℓT, hℓv⟩
        rcases Finset.mem_insert.mp hℓT with rfl | hℓS
        · obtain ⟨τ, rfl⟩ := (hmap_iff v).mp hℓv
          rw [hproj_mapSpec τ]
          exact Subgroup.mem_sup_right (Subgroup.npow_mem_zpowers c (α τ))
        · exact Subgroup.mem_sup_left (hHS v ⟨ℓ, hℓS, hℓv⟩)
      have hordT' : orderOf (QuotientGroup.mk κT : modPowQuot Kpˣ M) = p ^ (m - d') := by
        rw [hmd'_eq]; exact hordT
      have hih := ih (Nat.card (Ai ⧸ H')) hcard_lt H' T hT hTM d' rfl hd'_le_b hH'T hordT'
      calc Nat.card (Ai ⧸ H) = p ^ n * Nat.card (Ai ⧸ H') := hcard_mul
        _ ≤ p ^ n * p ^ d' := Nat.mul_le_mul_left _ hih
        _ = p ^ (n + d') := (pow_add p n d').symm
        _ ≤ p ^ d := Nat.pow_le_pow_right hp.out.pos hn_le_dd'
  -- Initialize the induction at `H = ⊥`, `S = ∅`, `d = b`.
  have hB_pow_m : ∀ x ∈ Bi, x ^ M = 1 := fun x hx ↦ by
    have hbm : b ≤ m := by omega
    rw [show M = p ^ m from rfl, ← Nat.add_sub_of_le hbm, pow_add, pow_mul, hb_pow x hx, one_pow]
  have hbase := orderOf_kolyKappaEig_empty hp3 hm hi_pos hi_lt hB_pow_m
  have hord0 : orderOf (QuotientGroup.mk
      (kolyKappaEig hp3 (kummerPrimitiveRoot p) hm i (IsDistinctPrimeSet.empty p) (by simp)) :
        modPowQuot Kpˣ M) = p ^ (m - b) := by
    rw [hbase.2, hb_card, Nat.pow_div (by omega : b ≤ m) hp.out.pos]
  have hle_bot := hind (Nat.card (Ai ⧸ (⊥ : Subgroup Ai))) ⊥ ∅ (IsDistinctPrimeSet.empty p)
    (by simp) b rfl le_rfl (by simp) hord0
  rw [Nat.card_congr (QuotientGroup.quotientBot.toEquiv)] at hle_bot
  rwa [hb_card]

/-- **Exact eigenspace equality** `|Cl(K⁺)[p^∞](ω_p^{2i})| = |((𝓞 K⁺)ˣ ⧸ C⁺)[p^∞](ω_p^{2i})|`
for every `1 ≤ i < (p - 1) / 2`. -/
theorem card_realClassGroupEigenspace_eq {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    {i : ℕ} (hi_pos : 1 ≤ i) (hi_lt : i < (p - 1) / 2) :
    Nat.card (realGalEigenspace p hp3 (realClassGroupAction p) i) =
      Nat.card (realGalEigenspace p hp3 (realUnitQuotAction p hp3) i) := by
  let d := (p - 1) / 2
  refine le_antisymm (card_realClassGroupEigenspace_le hp3 hi_pos hi_lt) ?_
  by_contra hlt
  push Not at hlt
  have hprod_eq := prod_card_realClassGroupEigenspace_eq_prod_card_realUnitQuotEigenspace hp3
  have hi_mem : i ∈ Finset.Ico 1 d := Finset.mem_Ico.mpr ⟨hi_pos, hi_lt⟩
  have hrest_le : ∏ j ∈ (Finset.Ico 1 d).erase i,
      Nat.card (realGalEigenspace p hp3 (realClassGroupAction p) j) ≤
      ∏ j ∈ (Finset.Ico 1 d).erase i,
      Nat.card (realGalEigenspace p hp3 (realUnitQuotAction p hp3) j) :=
    Finset.prod_le_prod fun j hj ↦ by
      have hj' := Finset.mem_Ico.mp (Finset.mem_of_mem_erase hj)
      exact card_realClassGroupEigenspace_le hp3 hj'.1 hj'.2
  have hrest_pos : 0 < ∏ j ∈ (Finset.Ico 1 d).erase i,
      Nat.card (realGalEigenspace p hp3 (realUnitQuotAction p hp3) j) :=
    Finset.prod_pos fun j _ ↦ by
      have : Finite ((𝓞 (realCyclotomicField p))ˣ ⧸ cyclotomicUnitSubgroup p hp3) :=
        finite_realUnitQuot p hp3
      exact Nat.card_pos
  have hlt_prod : ∏ j ∈ Finset.Ico 1 d,
      Nat.card (realGalEigenspace p hp3 (realClassGroupAction p) j) <
      ∏ j ∈ Finset.Ico 1 d,
      Nat.card (realGalEigenspace p hp3 (realUnitQuotAction p hp3) j) := by
    rw [← Finset.mul_prod_erase _ _ hi_mem, ← Finset.mul_prod_erase _ _ hi_mem]
    calc Nat.card (realGalEigenspace p hp3 (realClassGroupAction p) i) *
          ∏ j ∈ (Finset.Ico 1 d).erase i,
            Nat.card (realGalEigenspace p hp3 (realClassGroupAction p) j)
        ≤ Nat.card (realGalEigenspace p hp3 (realClassGroupAction p) i) *
          ∏ j ∈ (Finset.Ico 1 d).erase i,
            Nat.card (realGalEigenspace p hp3 (realUnitQuotAction p hp3) j) :=
          Nat.mul_le_mul_left _ hrest_le
      _ < Nat.card (realGalEigenspace p hp3 (realUnitQuotAction p hp3) i) *
          ∏ j ∈ (Finset.Ico 1 d).erase i,
            Nat.card (realGalEigenspace p hp3 (realUnitQuotAction p hp3) j) :=
          Nat.mul_lt_mul_of_pos_right hlt hrest_pos
  exact hlt_prod.ne hprod_eq

/-! ### 5. Ribet's Converse for `Cl(ℚ(ζ_p))[p](ω_p^{1 - k})` -/

/-- **Ribet's converse** (multiplicative class-group form): for every prime `p ≥ 5` and even `k`
with `2 ≤ k ≤ p - 3`, if `(p : ℤ) ∣ (bernoulli k).num`, then there exists a nontrivial element of
`Cl(ℚ(ζ_p))[p]` on which `Gal(ℚ(ζ_p)/ℚ)` acts via `ω_p^{1 - k}`. -/
theorem ribet_direction_classGroup {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) {k : ℕ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_le : k ≤ p - 3)
    (hB : (p : ℤ) ∣ (bernoulli k).num) :
    have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
      CyclotomicField.isCyclotomicExtension p ℚ
    ∃ x : ClassGroup (𝓞 (CyclotomicField p ℚ)),
      x ≠ 1 ∧ x ^ p = 1 ∧
      ∀ σ : Gal(CyclotomicField p ℚ/ℚ),
        RingEquiv.classGroupEquiv σ.toRingEquiv x =
          x ^ ((galEquivZMod p (CyclotomicField p ℚ) σ ^ (1 - (k : ℤ)) :
            (ZMod p)ˣ) : ZMod p).val := by
  have hp3 : 3 ≤ p := by omega
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  by_cases hpow : ∃ β : CyclotomicField p ℚ,
      (((kummerUnit p hp3 k : 𝓞 (realCyclotomicField p)) : realCyclotomicField p) :
        CyclotomicField p ℚ) = β ^ p
  · -- Case 2: `kummerUnit p hp3 k` is a `p`-th power ⇒ `B_{k/2}` nontrivial ⇒ `A_{k/2}` nontrivial
    -- (by Rubin's bound) ⇒ `Cl(ℚ(ζ_p))[p](ω_p^{1 - k})` nontrivial (by Kummer Spiegelungssatz).
    have hB_nt := nontrivial_realUnitQuotEigenspace_of_kummerUnit_is_pow hp3 hp5 hk_even hk_ge
      hk_le hpow
    have hi_pos : 1 ≤ k / 2 := by omega
    have hi_lt : k / 2 < (p - 1) / 2 := by omega
    have : Finite ((𝓞 (realCyclotomicField p))ˣ ⧸ cyclotomicUnitSubgroup p hp3) :=
      finite_realUnitQuot p hp3
    have hB_gt1 : 1 < Nat.card (realGalEigenspace p hp3 (realUnitQuotAction p hp3) (k / 2)) :=
      Finite.one_lt_card
    have hA_gt1 : 1 < Nat.card (realGalEigenspace p hp3 (realClassGroupAction p) (k / 2)) := by
      rwa [card_realClassGroupEigenspace_eq hp3 hi_pos hi_lt]
    have hA_nt : Nontrivial (realGalEigenspace p hp3 (realClassGroupAction p) (k / 2)) :=
      Finite.one_lt_card_iff_nontrivial.mp hA_gt1
    exact exists_classGroup_eigenspace_of_realClassGroupEigenspace hp5 hk_even hk_ge hk_le hA_nt
  · -- Case 1: `kummerUnit p hp3 k` is not a `p`-th power ⇒ unramified Kummer extension.
    push Not at hpow
    exact exists_classGroup_eigenspace_of_kummerUnit_not_pow hp3 hp5 hk_ge hk_le hB hpow

end Iwasawa
