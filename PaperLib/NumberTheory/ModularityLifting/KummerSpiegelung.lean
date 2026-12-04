module

public import PaperLib.NumberTheory.ModularityLifting.KummerExtension

import PaperLib.NumberTheory.ModularityLifting.HilbertClassLift
import Mathlib.GroupTheory.Sylow
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.AlgebraicGeometry.WeilDivisor.FractionalIdealDivisor.NthRoot
import TauCeti.FieldTheory.Galois.Hilbert90
import TauCeti.NumberTheory.ClassGroup.Equiv
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Radical
import TauCeti.RingTheory.FractionalIdeal.Operations

/-!
# Kummer Reflection (Spiegelungssatz) for Cyclotomic Class Groups

This module proves Case 2 of Ribet's converse (Scholz–Leopoldt reflection): for a prime `p ≥ 5`
and an even integer `k` with `2 ≤ k ≤ p - 3`, if the `ω_p^k`-eigenspace of `Cl(K⁺)[p^∞]` is
nontrivial (where `K⁺ = realCyclotomicField p` and `k = 2i`), then the reflected eigenspace
`Cl(K)[p](ω_p^{1 - k})` of `K = CyclotomicField p ℚ` is nontrivial.

## Proof outline
1. **Equivariant index-`p` subgroup of `Cl(K⁺)`**: project `Cl(K⁺)` onto the nontrivial finite
   abelian `p`-group `Cl(K⁺)[p^∞](ω_p^{2i})` and use Sylow's theorem to extract a subgroup
   `M ≤ Cl(K⁺)` of index `p` whose quotient carries the `ω_p^{2i}`-action.
2. **Galois stability of the Hilbert class field `H` of a totally real number field `F`**: every
   `τ ∈ Gal(F/ℚ)` stabilizes `hilbertClassField F` inside `SeparableClosure F`, yielding a lift
   `τH : H ≃ₐ[ℚ] H` intertwining `hilbertClassArtinEquiv F` with conjugation on `Gal(H/F)`.
3. **Unit-eigenspace non-existence (`ζ_p ∉ (Kˣ)^p`)**: using `units_cyclotomic_eq_mul_real`,
   no element of `(𝓞 K)ˣ \ (Kˣ)^p` can lie in the `ω_p^{1 - k}`-eigenspace of `Kˣ / (Kˣ)^p`.
4. **Kummer reflection**: form the cyclic unramified degree-`p` subextension `L⁺ ⊆ H⁺` cut out by
   `M`, lift to `L = L⁺ · K` over `K`, apply Hilbert's Theorem 90 to produce a Kummer radical
   `a ∈ Kˣ \ (Kˣ)^p` with `p`-divisible valuation at every finite prime, and extract its `p`-th
   root ideal class in `Cl(K)[p](ω_p^{1 - k})`.
-/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial
open IsCyclotomicExtension.Rat TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.AlgebraicGeometry.WeilDivisor
open scoped nonZeroDivisors NumberField

public section

namespace Iwasawa

/-! ### 1. Equivariant Index-`p` Subgroup of `Cl(K⁺)` -/

private lemma pow_eq_pow_of_modEq_ks {M : Type*} [Monoid M] {x : M} {n a b : ℕ}
    (h : a ≡ b [MOD n]) (hx : x ^ n = 1) : x ^ a = x ^ b := by
  have hred (m : ℕ) : x ^ m = x ^ (m % n) := by
    conv_lhs => rw [← Nat.mod_add_div m n, pow_add, pow_mul, hx, one_pow, mul_one]
  rw [hred a, hred b, h]

private lemma zmod_val_neg_one_prime {p : ℕ} [hp : Fact p.Prime] :
    ((-1 : ZMod p)).val = p - 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp.out.pos, ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.sub_lt hp.out.pos (by decide))]

private lemma exists_equivariant_quotient_of_realClassGroupEigenspace
    {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) {i : ℕ}
    (hnt : Nontrivial (realGalEigenspace p hp3 (realClassGroupAction p) i)) :
    ∃ (M : Subgroup (ClassGroup (𝓞 (realCyclotomicField p)))),
      M.index = p ∧
      ∀ (τ : Gal(realCyclotomicField p/ℚ)) (c : ClassGroup (𝓞 (realCyclotomicField p))),
        QuotientGroup.mk' M (RingEquiv.classGroupEquiv τ.toRingEquiv c) =
          (QuotientGroup.mk' M c) ^
            (((galRealTeichmullerSq p 1 hp3 τ) ^ i : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1)).val := by
  classical
  let Kp := realCyclotomicField p
  let G := Gal(Kp/ℚ)
  let A := ClassGroup (𝓞 Kp)
  let act := realClassGroupAction p
  let P := pPrimarySubgroup p A
  let E := realGalEigenspace p hp3 act i
  let m := Nat.card A
  have hm_pos : 0 < m := Nat.card_pos
  let e := m.factorization p
  let b := m / p ^ e
  have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
  have hpe_b : p ^ e * b = m := Nat.mul_div_cancel' hpe_dvd
  have hcop_b : Nat.Coprime b (p ^ e) := Nat.Coprime.pow_right e
    (hp.out.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have h1 : p ^ (e + 1) ∣ m := by rw [← hpe_b, pow_succ]; exact mul_dvd_mul_left _ hdvd
      have h2 := (hp.out.pow_dvd_iff_le_factorization hm_pos.ne').mp h1; omega).symm
  have hpow_m (x : A) : x ^ m = 1 := by
    let _ : Fintype A := Fintype.ofFinite A; simp [m, Nat.card_eq_fintype_card]
  let piP : A →* P :=
    { toFun := fun c ↦
        ⟨c ^ b, (mem_pPrimarySubgroup_iff (p := p)).mpr
          ⟨e, by rw [← pow_mul, mul_comm, hpe_b]; exact hpow_m c⟩⟩
      map_one' := Subtype.ext (one_pow b)
      map_mul' := fun x y ↦ Subtype.ext (mul_pow x y b) }
  have hpiP_surj : Function.Surjective piP := by
    intro x
    let _ : Fintype P := Fintype.ofFinite P
    have hx_pe : x.1 ^ (p ^ e) = 1 := by
      have hcardP : Fintype.card P = p ^ e := by
        rw [← Nat.card_eq_fintype_card, card_pPrimarySubgroup]
      exact congrArg Subtype.val (hcardP ▸ pow_card_eq_one (x := x))
    rcases Nat.isCoprime_iff_coprime.mpr hcop_b with ⟨u, v, huv⟩
    refine ⟨x.1 ^ u, Subtype.ext ?_⟩
    change (x.1 ^ u) ^ b = x.1
    rw [← zpow_natCast, ← zpow_mul, mul_comm u (b : ℤ),
      show (b : ℤ) * u = 1 - ((p ^ e : ℕ) : ℤ) * v by linear_combination huv,
      zpow_sub, zpow_one, zpow_mul, zpow_natCast, hx_pe, one_zpow, inv_one, mul_one]
  obtain ⟨N, hN, hpowN⟩ := exists_pow_prime_pow_eq_one_pPrimary (p := p) (M := A)
  have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.out.ne_zero⟩
  have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.out.ne_zero⟩
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let d : ℕ := (p - 1) / 2
  have hcardG : Fintype.card G = d := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, finrank_realCyclotomicField hp3]
  have hd_pos : 0 < d := by rcases hp.out.odd_of_ne_two (by omega) with ⟨r, rfl⟩; omega
  have hd_cop : d.Coprime (p ^ N) := Nat.Coprime.pow_right N
    (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_pos (by omega))).symm
  let dUnit : (ZMod (p ^ N))ˣ := ZMod.unitOfCoprime d hd_cop
  let dInv : ZMod (p ^ N) := (dUnit⁻¹ : (ZMod (p ^ N))ˣ)
  have hd_mul_inv : (d : ZMod (p ^ N)) * dInv = 1 := by
    change (dUnit : ZMod (p ^ N)) * (dUnit⁻¹ : (ZMod (p ^ N))ˣ) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  let ω : G →* (ZMod (p ^ N))ˣ := galRealTeichmullerSq p N hp3
  have hpow_zmod_mul (x : A) (hx : x ^ (p ^ N) = 1) (c₁ c₂ : ZMod (p ^ N)) :
      (x ^ c₁.val) ^ c₂.val = x ^ (c₁ * c₂).val := by
    rw [← pow_mul]
    refine pow_eq_pow_of_modEq_ks (by rw [← ZMod.natCast_eq_natCast_iff]; simp) hx
  let projVal (x : P) : A :=
    ∏ σ : G, (act σ x.1) ^ (dInv * ((ω σ ^ i)⁻¹ : (ZMod (p ^ N))ˣ)).val
  have hproj_powN (x : P) : projVal x ^ (p ^ N) = 1 := by
    dsimp only [projVal]; rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun σ _ ↦ ?_
    rw [← pow_mul, mul_comm, pow_mul, ← map_pow,
      show x.1 ^ (p ^ N) = 1 from congrArg Subtype.val (hpowN x), map_one, one_pow]
  have hproj_mem (x : P) : projVal x ∈ E := by
    rw [mem_realGalEigenspace_iff_of_pow_eq_one hp3 hN (hproj_powN x)]
    intro τ
    dsimp only [projVal]; rw [map_prod, ← Finset.prod_pow]
    refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
    simp only [Equiv.coe_mulLeft, map_pow, ← MulAut.mul_apply, ← map_mul]
    have hact_powN : (act (τ * σ) x.1) ^ (p ^ N) = 1 := by
      rw [← map_pow, show x.1 ^ (p ^ N) = 1 from congrArg Subtype.val (hpowN x), map_one]
    rw [hpow_zmod_mul _ hact_powN]
    congr 2
    rw [map_mul, mul_pow, mul_inv, Units.val_mul]
    have hcancel : ((ω τ ^ i : (ZMod (p ^ N))ˣ) : ZMod (p ^ N)) *
        (((ω τ ^ i)⁻¹ : (ZMod (p ^ N))ˣ) : ZMod (p ^ N)) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    dsimp only [ω] at hcancel ⊢
    linear_combination -dInv * (((galRealTeichmullerSq p N hp3 σ) ^ i)⁻¹ : (ZMod (p ^ N))ˣ) *
      hcancel
  let piE : P →* E :=
    { toFun := fun x ↦ ⟨projVal x, hproj_mem x⟩
      map_one' := Subtype.ext (by change ∏ σ : G, (act σ 1) ^ _ = 1; simp)
      map_mul' := fun x y ↦ Subtype.ext (by
        change ∏ σ : G, (act σ (x.1 * y.1)) ^ _ =
          (∏ σ : G, (act σ x.1) ^ _) * (∏ σ : G, (act σ y.1) ^ _)
        simp_rw [map_mul, mul_pow, Finset.prod_mul_distrib]) }
  have hpiE_surj : Function.Surjective piE := by
    intro y
    let yP : P := ⟨y.1, realGalEigenspace_le_pPrimarySubgroup hp3 act i y.2⟩
    refine ⟨yP, Subtype.ext ?_⟩
    change projVal yP = y.1
    have hyN : y.1 ^ (p ^ N) = 1 := congrArg Subtype.val (hpowN yP)
    have hyact := (mem_realGalEigenspace_iff_of_pow_eq_one hp3 hN hyN).mp y.2
    dsimp only [projVal, yP]
    have hterm (σ : G) :
        (act σ y.1) ^ (dInv * ((ω σ ^ i)⁻¹ : (ZMod (p ^ N))ˣ)).val = y.1 ^ dInv.val := by
      rw [hyact σ, hpow_zmod_mul y.1 hyN]
      have hmul : (((ω σ ^ i : (ZMod (p ^ N))ˣ) : ZMod (p ^ N)) *
          (dInv * (((ω σ ^ i)⁻¹ : (ZMod (p ^ N))ˣ) : ZMod (p ^ N)))) = dInv := by
        rw [mul_left_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      rw [hmul]
    simp_rw [hterm]
    rw [Finset.prod_const, Finset.card_univ, hcardG, ← pow_mul]
    refine (pow_eq_pow_of_modEq_ks ?_ hyN).trans (pow_one y.1)
    rw [← ZMod.natCast_eq_natCast_iff]; simp [mul_comm, hd_mul_inv]
  let π : A →* E := piE.comp piP
  have hπ_surj : Function.Surjective π := hpiE_surj.comp hpiP_surj
  have hG_comm (σ τ : G) : σ * τ = τ * σ := IsMulCommutative.is_comm.comm σ τ
  have hπ_equiv (τ : G) (c : A) :
      π (act τ c) = (π c) ^ (((ω τ) ^ i : (ZMod (p ^ N))ˣ) : ZMod (p ^ N)).val := by
    apply Subtype.ext
    have hmem := (π c).2
    have hpow := congrArg Subtype.val (hpowN ⟨(π c).1,
      realGalEigenspace_le_pPrimarySubgroup hp3 act i hmem⟩)
    rw [Subgroup.coe_pow, ← (mem_realGalEigenspace_iff_of_pow_eq_one hp3 hN hpow).mp hmem τ]
    change projVal (piP (act τ c)) = act τ (projVal (piP c))
    dsimp only [projVal, piP]; rw [map_prod]
    refine Finset.prod_congr rfl fun σ _ ↦ ?_
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, map_pow, ← MulAut.mul_apply, ← map_mul,
      hG_comm σ τ]
  have hcardE_dvd : Nat.card E ∣ p ^ e := by
    have hdvd := Subgroup.card_dvd_of_le (realGalEigenspace_le_pPrimarySubgroup hp3 act i)
    rwa [card_pPrimarySubgroup] at hdvd
  obtain ⟨r, -, hr_card⟩ := (Nat.dvd_prime_pow hp.out).mp hcardE_dvd
  have hr_pos : 1 ≤ r := by
    have hgt : 1 < Nat.card E := Finite.one_lt_card
    rw [hr_card] at hgt
    by_contra h0; rw [show r = 0 by omega, pow_zero] at hgt; omega
  obtain ⟨ME, hME_card⟩ := Sylow.exists_subgroup_card_pow_prime p
    (hr_card ▸ pow_dvd_pow p (Nat.sub_le r 1) : p ^ (r - 1) ∣ Nat.card E)
  have hME_index : ME.index = p := by
    have hmul := ME.card_mul_index
    rw [hME_card, hr_card, show p ^ r = p ^ (r - 1) * p by
      rw [← pow_succ, Nat.sub_add_cancel hr_pos]] at hmul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos (r - 1)) hmul
  let φ : A →* E ⧸ ME := (QuotientGroup.mk' ME).comp π
  have hφ_surj : Function.Surjective φ := (QuotientGroup.mk'_surjective ME).comp hπ_surj
  let M : Subgroup A := φ.ker
  refine ⟨M, ?_, ?_⟩
  · have heq := QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj
    rw [Subgroup.index, Nat.card_congr heq.toEquiv, ← Subgroup.index, hME_index]
  · intro τ c
    have hcard_q : Nat.card (E ⧸ ME) = p := by rw [← Subgroup.index, hME_index]
    have hpow_p (y : E ⧸ ME) : y ^ p = 1 := by
      let _ : Fintype (E ⧸ ME) := Fintype.ofFinite _
      simpa [← Nat.card_eq_fintype_card, hcard_q] using pow_card_eq_one (x := y)
    have hφ_act : φ (act τ c) =
        (φ c) ^ (((galRealTeichmullerSq p 1 hp3 τ) ^ i : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1)).val := by
      change QuotientGroup.mk' ME (π (act τ c)) = _
      rw [hπ_equiv τ c, map_pow]
      refine pow_eq_pow_of_modEq_ks ?_ (hpow_p (φ c))
      rw [← ZMod.natCast_eq_natCast_iff]
      have hcast := galRealTeichmullerSq_compat hp3 (le_refl 1) hN τ
      have hcast_i : ZMod.castHom (pow_dvd_pow p hN) (ZMod (p ^ 1))
          (((ω τ) ^ i : (ZMod (p ^ N))ˣ) : ZMod (p ^ N)) =
          (((galRealTeichmullerSq p 1 hp3 τ) ^ i : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1)) := by
        dsimp only [ω]; simp only [Units.val_pow_eq_pow_val, map_pow, hcast]
      have hval1 (n : ℕ) [NeZero n] (hndvd : p ∣ n) (z : ZMod n) :
          (z.val : ZMod p) = ZMod.castHom hndvd (ZMod p) z := by
        conv_rhs => rw [← ZMod.natCast_zmod_val z]
        exact (map_natCast (ZMod.castHom hndvd (ZMod p)) z.val).symm
      have hcast1 : ZMod.castHom (by rw [pow_one]) (ZMod p)
          (((galRealTeichmullerSq p 1 hp3 τ) ^ i : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1)) =
          ZMod.castHom (dvd_pow_self p (by omega : N ≠ 0)) (ZMod p)
            (((ω τ) ^ i : (ZMod (p ^ N))ˣ) : ZMod (p ^ N)) := by
        rw [← hcast_i]
        generalize (((ω τ) ^ i : (ZMod (p ^ N))ˣ) : ZMod (p ^ N)) = z
        conv_lhs => rw [← ZMod.natCast_zmod_val z]
        conv_rhs => rw [← ZMod.natCast_zmod_val z]
        simp only [map_natCast]
      rw [hval1 (p ^ N) (dvd_pow_self p (by omega : N ≠ 0)),
        hval1 (p ^ 1) (by rw [pow_one]), hcast1]
    let heq := QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj
    apply heq.injective
    rw [map_pow, ← realClassGroupAction_apply]
    change heq (QuotientGroup.mk (act τ c)) = (heq (QuotientGroup.mk c)) ^ _
    rw [QuotientGroup.quotientKerEquivOfSurjective_apply_mk,
      QuotientGroup.quotientKerEquivOfSurjective_apply_mk]
    exact hφ_act

/-! ### 2. Non-existence of `ω_p^{1 - k}`-Eigenspace Units Modulo `p`-th Powers -/

/-- A primitive `p`-th root of unity `ζ_p` is not a `p`-th power in `ℚ(ζ_p)`. -/
lemma zeta_not_pow_cyclotomic {p : ℕ} [hp : Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] :
    ¬ ∃ y : CyclotomicField p ℚ, y ^ p = IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ) := by
  rintro ⟨y, hy⟩
  let K := CyclotomicField p ℚ
  let ζ := IsCyclotomicExtension.zeta p ℚ K
  change y ^ p = ζ at hy
  have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ K
  have hy_prim : IsPrimitiveRoot y (p ^ 2) := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by rw [sq, pow_mul, hy, hζ.pow_eq_one], fun l hl ↦ ?_⟩
    obtain ⟨m, rfl⟩ := hζ.dvd_of_pow_eq_one l
      (by rw [← hy, ← pow_mul, mul_comm, pow_mul, hl, one_pow])
    obtain ⟨n, rfl⟩ := hζ.dvd_of_pow_eq_one m (by rw [← hy, ← pow_mul]; exact hl)
    exact ⟨n, by ring⟩
  have hmin : minpoly ℚ y = Polynomial.cyclotomic (p ^ 2) ℚ :=
    (hy_prim.minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat (pow_pos hp.out.pos 2))).symm
  have hdeg_y : (minpoly ℚ y).natDegree = p * (p - 1) := by
    rw [hmin, Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow hp.out (by decide : 0 < 2)]
    simp
  have hdeg_le : (minpoly ℚ y).natDegree ≤ Module.finrank ℚ K := by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ y)]
    exact Submodule.finrank_le (IntermediateField.adjoin ℚ {y}).toSubmodule
  have hdeg_K : Module.finrank ℚ K = p - 1 := by
    rw [IsCyclotomicExtension.finrank (n := p) (K := ℚ) (L := K)
      (Polynomial.cyclotomic.irreducible_rat hp.out.pos), Nat.totient_prime hp.out]
  rw [hdeg_y, hdeg_K] at hdeg_le
  have hp2 : 2 ≤ p := hp.out.two_le
  have : 1 ≤ p - 1 := by omega
  nlinarith

private lemma unit_eigenspace_not_pow_contradiction
    {p : ℕ} [hp : Fact p.Prime] [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)]
    (hp5 : 5 ≤ p) {k : ℕ} (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_le : k ≤ p - 3)
    (uK : (𝓞 (CyclotomicField p ℚ))ˣ)
    (huK_not_pow : ¬ ∃ w : (CyclotomicField p ℚ)ˣ, w ^ p =
      Units.map (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) :
        𝓞 (CyclotomicField p ℚ) →* CyclotomicField p ℚ) uK)
    (huK_eig : ∀ σ : Gal(CyclotomicField p ℚ/ℚ),
      ∃ z : (CyclotomicField p ℚ)ˣ,
        Units.map σ.toMonoidHom
          (Units.map (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) :
            𝓞 (CyclotomicField p ℚ) →* CyclotomicField p ℚ) uK) =
          (Units.map (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ) :
            𝓞 (CyclotomicField p ℚ) →* CyclotomicField p ℚ) uK) ^
            ((galEquivZMod p (CyclotomicField p ℚ) σ ^ (1 - (k : ℤ)) : (ZMod p)ˣ) : ZMod p).val *
            z ^ p) :
    False := by
  let K := CyclotomicField p ℚ
  let ζ := IsCyclotomicExtension.zeta p ℚ K
  have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ K
  have hp3 : 3 ≤ p := by omega
  let u : Kˣ := Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) uK
  let ζu : Kˣ := Units.mk0 ζ (hζ.ne_zero hp.out.ne_zero)
  obtain ⟨r, wPlus, hwPlus⟩ := units_cyclotomic_eq_mul_real (p := p) hp3 uK
  let uPlus : K := ((realRingOfIntegersMap p (wPlus : 𝓞 (realCyclotomicField p)) : 𝓞 K) : K)
  have huPlus_coe : uPlus = (((wPlus : 𝓞 (realCyclotomicField p)) : realCyclotomicField p) : K) :=
    realRingOfIntegersMap_coe p (wPlus : 𝓞 (realCyclotomicField p))
  have hu_eq : (u : K) = ζ ^ r * uPlus := by
    have h1 := congrArg (algebraMap (𝓞 K) K) hwPlus
    rw [map_mul, map_pow] at h1; change (u : K) = ζ ^ r * uPlus at h1; exact h1
  have hc_uPlus : cyclotomicComplexConj p uPlus = uPlus :=
    (show uPlus ∈ realCyclotomicField p by
      rw [huPlus_coe]; exact ((wPlus : 𝓞 (realCyclotomicField p)) : realCyclotomicField p).2)
      ⟨cyclotomicComplexConj p, Subgroup.mem_zpowers _⟩
  let c : Gal(K/ℚ) := cyclotomicComplexConj p
  obtain ⟨zc, hzc⟩ := huK_eig c
  have hc_gal : galEquivZMod p K c = -1 := by
    dsimp only [c]; rw [cyclotomicComplexConj_eq, MulEquiv.apply_symm_apply]
  have hc_exp :
      ((galEquivZMod p K c ^ (1 - (k : ℤ)) : (ZMod p)ˣ) : ZMod p).val = p - 1 := by
    rw [hc_gal]; rcases hk_even with ⟨m, rfl⟩
    have hodd : (-1 : (ZMod p)ˣ) ^ (1 - ((m + m : ℕ) : ℤ)) = -1 := by
      rw [sub_eq_add_neg, zpow_add, zpow_one, Nat.cast_add,
        show -(↑m + ↑m : ℤ) = 2 * (-↑m) by ring, zpow_mul,
        show (-1 : (ZMod p)ˣ) ^ (2 : ℤ) = 1 by simp, one_zpow, mul_one]
    rw [hodd, Units.val_neg, Units.val_one]; exact zmod_val_neg_one_prime
  rw [hc_exp] at hzc
  have hu_mul_cu : u * Units.map c.toMonoidHom u = (u * zc) ^ p := by
    rw [hzc, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.out.pos, mul_pow]
  have hc_ζ : c ζ = ζ ^ (p - 1) := by
    have h1 := galEquivZMod_apply_of_pow_eq p K c hζ.pow_eq_one
    rwa [hc_gal, Units.val_neg, Units.val_one, zmod_val_neg_one_prime] at h1
  have hu_mul_cu_val : (u : K) * c (u : K) = uPlus ^ 2 := by
    rw [hu_eq, map_mul, map_pow, hc_ζ, hc_uPlus]
    have hζr : ζ ^ r * (ζ ^ (p - 1)) ^ r = 1 := by
      rw [← mul_pow, ← pow_succ', Nat.sub_add_cancel hp.out.pos, hζ.pow_eq_one, one_pow]
    calc (ζ ^ r * uPlus) * ((ζ ^ (p - 1)) ^ r * uPlus)
        = (ζ ^ r * (ζ ^ (p - 1)) ^ r) * uPlus ^ 2 := by ring
      _ = uPlus ^ 2 := by rw [hζr, one_mul]
  let t : Kˣ := u * zc
  have hu2_eq : u ^ 2 = ζu ^ (2 * r) * t ^ p := by
    apply Units.ext
    have ht_eq : uPlus ^ 2 = (t : K) ^ p := by
      rw [← hu_mul_cu_val]; exact congrArg Units.val hu_mul_cu
    calc ((u ^ 2 : Kˣ) : K) = (u : K) ^ 2 := by simp
      _ = (ζ ^ r * uPlus) ^ 2 := by rw [hu_eq]
      _ = ζ ^ (2 * r) * uPlus ^ 2 := by ring
      _ = ((ζu ^ (2 * r) * t ^ p : Kˣ) : K) := by rw [ht_eq]; simp [ζu]
  -- Step 3: Deduce `¬ p ∣ r` since `u ∉ (Kˣ)^p` and `p` is odd.
  have hr_ndvd : ¬ p ∣ r := by
    intro hdvd
    have hζ2r : ζu ^ (2 * r) = 1 := by
      apply Units.ext
      rcases hdvd with ⟨q, rfl⟩
      simp only [Units.val_pow_eq_pow_val, Units.val_one, ζu, Units.val_mk0]
      rw [show 2 * (p * q) = p * (2 * q) by ring, pow_mul, hζ.pow_eq_one, one_pow]
    rw [hζ2r, one_mul] at hu2_eq
    rcases hp.out.odd_of_ne_two (by omega) with ⟨q, hq⟩
    refine huK_not_pow ⟨t ^ (q + 1) * u⁻¹, ?_⟩
    have h2q : 2 * (q + 1) = p + 1 := by omega
    calc (t ^ (q + 1) * u⁻¹) ^ p
        = (t ^ p) ^ (q + 1) * (u⁻¹) ^ p := by rw [mul_pow, ← pow_mul, mul_comm (q + 1) p, pow_mul]
      _ = (u ^ 2) ^ (q + 1) * (u ^ p)⁻¹ := by rw [← hu2_eq, inv_pow]
      _ = u ^ (p + 1) * (u ^ p)⁻¹ := by rw [← pow_mul, h2q]
      _ = u := by rw [pow_succ, mul_comm (u ^ p) u, mul_assoc, mul_inv_cancel, mul_one]
  -- Step 4: Apply the eigenspace condition at a primitive root `g = kummerPrimitiveRoot p`.
  let g : (ZMod p)ˣ := kummerPrimitiveRoot p
  let σg : Gal(K/ℚ) := (galEquivZMod p K).symm g
  have hσg_gal : galEquivZMod p K σg = g := MulEquiv.apply_symm_apply _ _
  obtain ⟨zg, hzg⟩ := huK_eig σg
  let dg : ℕ := ((g ^ (1 - (k : ℤ)) : (ZMod p)ˣ) : ZMod p).val
  have hzg' : Units.map σg.toMonoidHom u = u ^ dg * zg ^ p := by
    change Units.map σg.toMonoidHom u = u ^ ((galEquivZMod p K σg ^ (1 - (k : ℤ)) :
      (ZMod p)ˣ) : ZMod p).val * zg ^ p at hzg
    rwa [hσg_gal] at hzg
  have hσg_ζu : Units.map σg.toMonoidHom ζu = ζu ^ (g : ZMod p).val := by
    apply Units.ext
    simpa [ζu, hσg_gal] using galEquivZMod_apply_of_pow_eq p K σg hζ.pow_eq_one
  have h1 : Units.map σg.toMonoidHom (u ^ 2) =
      ζu ^ (2 * r * (g : ZMod p).val) * (Units.map σg.toMonoidHom t) ^ p := by
    rw [hu2_eq, map_mul, map_pow, map_pow, hσg_ζu, ← pow_mul, mul_comm (g : ZMod p).val (2 * r)]
  have h2 : Units.map σg.toMonoidHom (u ^ 2) =
      ζu ^ (2 * r * dg) * (t ^ dg * zg ^ 2) ^ p := by
    calc Units.map σg.toMonoidHom (u ^ 2)
        = (u ^ dg * zg ^ p) ^ 2 := by rw [map_pow, hzg']
      _ = (u ^ 2) ^ dg * (zg ^ 2) ^ p := by
          rw [mul_pow]
          congr 1
          · rw [← pow_mul, mul_comm dg 2, pow_mul]
          · rw [← pow_mul, mul_comm p 2, pow_mul]
      _ = (ζu ^ (2 * r) * t ^ p) ^ dg * (zg ^ 2) ^ p := by rw [hu2_eq]
      _ = ζu ^ (2 * r * dg) * (t ^ dg * zg ^ 2) ^ p := by
          rw [mul_pow, ← pow_mul, mul_assoc]
          congr 1
          rw [← pow_mul, mul_comm p dg, pow_mul, ← mul_pow]
  let m : ℤ := (2 * r * (g : ZMod p).val : ℕ) - (2 * r * dg : ℕ)
  have hζm_pow : ∃ w : Kˣ, w ^ p = ζu ^ m := by
    refine ⟨t ^ dg * zg ^ 2 * (Units.map σg.toMonoidHom t)⁻¹, ?_⟩
    rw [mul_pow, inv_pow]
    have heq := h1.symm.trans h2
    have hmul : (t ^ dg * zg ^ 2) ^ p * ((Units.map σg.toMonoidHom t) ^ p)⁻¹ =
        ζu ^ (2 * r * (g : ZMod p).val) * (ζu ^ (2 * r * dg))⁻¹ := by
      apply mul_right_cancel (b := (Units.map σg.toMonoidHom t) ^ p)
      rw [mul_assoc, inv_mul_cancel, mul_one]
      apply mul_left_cancel (a := ζu ^ (2 * r * dg))
      rw [← heq]
      group
    rw [hmul, ← zpow_natCast, ← zpow_natCast, ← zpow_sub]
  -- If `¬ (p : ℤ) ∣ m`, then `ζ ∈ (Kˣ)^p`, contradicting `zeta_not_pow_cyclotomic`.
  have hm_dvd : (p : ℤ) ∣ m := by
    by_contra hndvd
    have hcop : IsCoprime m (p : ℤ) :=
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hp.out)).coprime_iff_not_dvd.mpr hndvd |>.symm
    rcases hcop with ⟨a, b, hab⟩
    obtain ⟨w, hw⟩ := hζm_pow
    refine zeta_not_pow_cyclotomic (p := p) ⟨((w ^ a : Kˣ) : K), ?_⟩
    have hζu_p : ζu ^ (p : ℤ) = 1 := by
      rw [zpow_natCast]; exact Units.ext (by simpa [ζu] using hζ.pow_eq_one)
    have hpow : (w ^ a) ^ p = ζu := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm a (p : ℤ), zpow_mul, zpow_natCast, hw,
        ← zpow_mul, mul_comm m a, show a * m = 1 - (p : ℤ) * b by linear_combination hab,
        zpow_sub, zpow_one, zpow_mul, hζu_p, one_zpow, inv_one, mul_one]
    simpa [ζu] using congrArg Units.val hpow
  -- Step 5: `p ∣ 2 * r * (g - g^{1-k})` implies `g ^ k = 1`, contradicting `k < p - 1`.
  have hm_zmod : (m : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr hm_dvd
  have hprod0 : (2 : ZMod p) * (r : ZMod p) *
      ((g : ZMod p) - ((g ^ (1 - (k : ℤ)) : (ZMod p)ˣ) : ZMod p)) = 0 := by
    have hcast : (m : ZMod p) = (2 : ZMod p) * (r : ZMod p) *
        ((g : ZMod p) - ((g ^ (1 - (k : ℤ)) : (ZMod p)ˣ) : ZMod p)) := by
      change (((2 * r * (g : ZMod p).val : ℕ) - (2 * r * dg : ℕ) : ℤ) : ZMod p) = _
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
        show (dg : ZMod p) = ((g ^ (1 - (k : ℤ)) : (ZMod p)ˣ) : ZMod p) from
          ZMod.natCast_zmod_val _]
      ring
    rwa [← hcast]
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have := Nat.le_of_dvd (by decide) hdvd2
    omega
  have hr_ne : (r : ZMod p) ≠ 0 := fun hr0 ↦ hr_ndvd ((ZMod.natCast_eq_zero_iff r p).mp hr0)
  have hsub0 : (g : ZMod p) - ((g ^ (1 - (k : ℤ)) : (ZMod p)ˣ) : ZMod p) = 0 := by
    rcases mul_eq_zero.mp hprod0 with h2r | hsub
    · rcases mul_eq_zero.mp h2r with h2 | hr
      · exact absurd h2 h2_ne
      · exact absurd hr hr_ne
    · exact hsub
  have hg_eq : g = g ^ (1 - (k : ℤ)) := Units.ext (sub_eq_zero.mp hsub0)
  have hgk : g ^ k = 1 := by
    have h1 : g ^ (k : ℤ) = 1 := by
      have h2 := congrArg (fun x : (ZMod p)ˣ ↦ x * g ^ (k : ℤ)) hg_eq
      rw [← zpow_add, sub_add_cancel, zpow_one] at h2
      have h3 := congrArg (fun x : (ZMod p)ˣ ↦ g⁻¹ * x) h2
      simpa [← mul_assoc] using h3
    exact_mod_cast h1
  exact kummerPrimitiveRoot_pow_ne_one (p := p) (by omega) (by omega) hgk

/-! ### 4. Kummer Radical Extraction and Class-Group Reflection -/

private lemma ringEquivOfRingEquiv_spanSingleton {K : Type*} [Field K] [NumberField K]
    (σ : K ≃+* K) (a : K) :
    FractionalIdeal.ringEquivOfRingEquiv K K (RingOfIntegers.mapRingEquiv σ)
        (FractionalIdeal.spanSingleton (𝓞 K)⁰ a) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (σ a) := by
  let fO := RingOfIntegers.mapRingEquiv σ
  let : RingHomInvPair (fO : 𝓞 K →+* 𝓞 K) (fO.symm : 𝓞 K →+* 𝓞 K) :=
    RingHomInvPair.of_ringEquiv fO
  let : RingHomInvPair (fO.symm : 𝓞 K →+* 𝓞 K) (fO : 𝓞 K →+* 𝓞 K) :=
    RingHomInvPair.of_ringEquiv fO.symm
  apply FractionalIdeal.coeToSubmodule_injective
  dsimp only
  rw [← FractionalIdeal.val_eq_coe, FractionalIdeal.ringEquivOfRingEquiv_apply_val,
    FractionalIdeal.val_eq_coe, FractionalIdeal.coeToSubmodule_spanSingleton,
    FractionalIdeal.coeToSubmodule_spanSingleton, Submodule.map_span, Set.image_singleton]
  congr 1
  ext x
  simp only [Set.mem_singleton_iff]
  have heq : (IsFractionRing.semilinearEquivOfRingEquiv K K fO).toLinearMap a = σ a := by
    erw [IsFractionRing.semilinearEquivOfRingEquiv_apply,
      IsFractionRing.ringEquivOfRingEquiv_apply]
    change IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K) fO a = σ a
    rw [RingOfIntegers.ringEquivOfRingEquiv_mapRingEquiv]
  rw [heq]

private lemma ringEquiv_classGroupEquiv_nthRootClass {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp_ne : p ≠ 0) (σ : K ≃+* K) {a b : Kˣ} {d : ℕ}
    (ha : a ∈ unitsNDivisible (𝓞 K) K p)
    (hσa : Units.map σ.toMonoidHom a = a ^ d * b ^ p) :
    RingEquiv.classGroupEquiv σ (nthRootClass (𝓞 K) K p ⟨a, ha⟩) =
      (nthRootClass (𝓞 K) K p ⟨a, ha⟩) ^ d := by
  let fO := RingOfIntegers.mapRingEquiv σ
  let J : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    nthRootHom (𝓞 K) K p (unitsNDivisibleToNDivisible (𝓞 K) K p ⟨a, ha⟩)
  let φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ ≃* (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv K K fO).toMulEquiv
  have hJp : J ^ p = toPrincipalIdeal (𝓞 K) K a := by
    rw [nthRootHom_pow, coe_unitsNDivisibleToNDivisible]
  have hφ_prin (u : Kˣ) :
      φ (toPrincipalIdeal (𝓞 K) K u) =
        toPrincipalIdeal (𝓞 K) K (Units.map σ.toMonoidHom u) := by
    apply Units.ext
    simpa [φ, coe_toPrincipalIdeal] using ringEquivOfRingEquiv_spanSingleton σ (u : K)
  have hpow_eq : (φ J) ^ p = (J ^ d * toPrincipalIdeal (𝓞 K) K b) ^ p := by
    rw [← map_pow, hJp, hφ_prin, hσa, map_mul, map_pow, map_pow, mul_pow, ← pow_mul, mul_comm d p,
      pow_mul, hJp]
  have hφJ : φ J = J ^ d * toPrincipalIdeal (𝓞 K) K b := by
    refine FractionalIdeal.units_ext_count fun v ↦ ?_
    have hcount := congrArg (fun I : (FractionalIdeal (𝓞 K)⁰ K)ˣ ↦
      FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K)) hpow_eq
    simp only [Units.val_pow_eq_pow_val, FractionalIdeal.count_pow] at hcount
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp_ne) hcount
  rw [nthRootClass_apply, RingEquiv.classGroupEquiv_def, ClassGroup.mulEquiv_mk (K := K) (L := K)]
  change ClassGroup.mk K (φ J) = ClassGroup.mk K J ^ d
  rw [hφJ, map_mul, map_pow, ClassGroup.mk_toPrincipalIdeal, mul_one]

/-- Extract the Kummer radical `a ∈ (K')ˣ \ ((K')ˣ)^p` and its reflected class in `Cl(K)` from an
unramified degree-`p` extension `L / K'` equipped with lifts `σL` of `Gal(K/ℚ)` acting by `ω_p^k`
on `Gal(L/K')`. -/
private lemma exists_classGroup_eigenspace_of_unramified_lift
    {p : ℕ} [hp : Fact p.Prime] [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)]
    (hp5 : 5 ≤ p) {k : ℕ} (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_le : k ≤ p - 3)
    {K' L : Type} [Field K'] [NumberField K'] [Field L] [NumberField L]
    [Algebra K' L] [IsGalois K' L]
    (eK' : CyclotomicField p ℚ ≃ₐ[ℚ] K')
    (hdeg : Module.finrank K' L = p)
    (hunram : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.ramificationIdx (𝓞 K') = 1)
    (hlifts : ∀ σ : Gal(CyclotomicField p ℚ/ℚ),
      let σK' : K' ≃ₐ[ℚ] K' := eK'.symm.trans (σ.trans eK')
      ∃ σL : L ≃ₐ[ℚ] L,
        (∀ x : K', σL (algebraMap K' L x) = algebraMap K' L (σK' x)) ∧
        ∀ (hσ : ∀ x : K', σL (algebraMap K' L x) = algebraMap K' L (σK' x)) (g : Gal(L/K')),
          conjAut σK' σL hσ g =
            g ^ (((galEquivZMod p (CyclotomicField p ℚ) σ : ZMod p) ^ k).val)) :
    ∃ x : ClassGroup (𝓞 (CyclotomicField p ℚ)),
      x ≠ 1 ∧ x ^ p = 1 ∧
      ∀ σ : Gal(CyclotomicField p ℚ/ℚ),
        RingEquiv.classGroupEquiv σ.toRingEquiv x =
          x ^ ((galEquivZMod p (CyclotomicField p ℚ) σ ^ (1 - (k : ℤ)) :
            (ZMod p)ˣ) : ZMod p).val := by
  let K := CyclotomicField p ℚ
  let ζ := IsCyclotomicExtension.zeta p ℚ K
  have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ K
  let ζ' : K' := eK' ζ
  have hζ'_prim : IsPrimitiveRoot ζ' p := hζ.map_of_injective eK'.injective
  have hcard_LK' : Nat.card Gal(L/K') = p := by
    rw [IsGalois.card_aut_eq_finrank, hdeg]
  have hcyc : IsCyclic Gal(L/K') := isCyclic_of_prime_card hcard_LK'
  obtain ⟨g₀, hg₀⟩ := hcyc.exists_generator
  have hg₀_ord : orderOf g₀ = p := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg₀, hcard_LK']
  let ζ'u : Lˣ := Units.mk0 (algebraMap K' L ζ')
    ((map_ne_zero_iff (algebraMap K' L) (algebraMap K' L).injective).mpr
      (hζ'_prim.ne_zero hp.out.ne_zero))
  have hnorm_ζ' : Algebra.norm K' (ζ'u : L) = 1 := by
    change Algebra.norm K' (algebraMap K' L ζ') = 1
    rw [Algebra.norm_algebraMap, hdeg, hζ'_prim.pow_eq_one]
  obtain ⟨α, hα⟩ := (TauCeti.exists_smul_div_eq_iff_norm_eq_one hg₀).mpr hnorm_ζ'
  have hg₀_α : g₀ (α : L) = algebraMap K' L ζ' * (α : L) := by
    have h1 := congrArg Units.val hα
    simp only [AlgEquiv.smul_units_def, Units.val_div_eq_div_val, Units.coe_map,
      MonoidHom.coe_ofClass, ζ'u, Units.val_mk0] at h1
    exact (div_eq_iff α.ne_zero).mp h1
  have hg₀_pow_α (n : ℕ) : (g₀ ^ n) (α : L) = algebraMap K' L (ζ' ^ n) * (α : L) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, AlgEquiv.commutes, hg₀_α, ← mul_assoc,
        ← map_mul, mul_comm (ζ' ^ n) ζ', ← pow_succ']
  -- `α ^ p` is fixed by `Gal(L/K')`, so `α ^ p = algebraMap K' L a` for `a : K'ˣ`.
  have hαp_fix : (α : L) ^ p ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(L/K')) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro g _
    obtain ⟨n, rfl⟩ := hg₀ g
    have hgn : (g₀ ^ n) (α : L) ^ p = (α : L) ^ p := by
      have hmod : (g₀ ^ n) = g₀ ^ (n.emod p).toNat := by
        have h1 : (g₀ ^ (n.emod p) : Gal(L/K')) = g₀ ^ n := by
          conv_rhs => rw [← Int.mul_ediv_add_emod n p]
          rw [zpow_add, zpow_mul, zpow_natCast, ← hg₀_ord, pow_orderOf_eq_one, one_zpow, one_mul]
          rfl
        rw [← h1]
        have hnn : 0 ≤ n.emod p := Int.emod_nonneg n (Int.natCast_ne_zero.mpr hp.out.ne_zero)
        rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
      rw [hmod, hg₀_pow_α, mul_pow, ← map_pow, ← pow_mul, mul_comm _ p, pow_mul,
        hζ'_prim.pow_eq_one, one_pow, map_one, one_mul]
    simpa [map_pow] using hgn
  rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hαp_fix
  obtain ⟨aVal, haVal⟩ := hαp_fix
  have haVal_ne : aVal ≠ 0 := by
    intro h0
    rw [h0, map_zero] at haVal
    exact pow_ne_zero p α.ne_zero haVal.symm
  let a : K'ˣ := Units.mk0 aVal haVal_ne
  have hα_pow_a : (α : L) ^ p = algebraMap K' L (a : K') := haVal.symm
  have ha_not_pow : ¬ ∃ w : K'ˣ, w ^ p = a := by
    rintro ⟨w, hw⟩
    have hpow_eq : ((α : L) * (algebraMap K' L (w : K'))⁻¹) ^ p = 1 := by
      rw [mul_pow, inv_pow, hα_pow_a, ← map_pow, show (w : K') ^ p = (a : K') from
        congrArg Units.val hw, mul_inv_cancel₀ ((map_ne_zero_iff _ (algebraMap K' L).injective).mpr
          a.ne_zero)]
    have hprim_L : IsPrimitiveRoot (algebraMap K' L ζ') p :=
      hζ'_prim.map_of_injective (algebraMap K' L).injective
    obtain ⟨j, -, hj⟩ := hprim_L.eq_pow_of_pow_eq_one hpow_eq
    have hα_in_K' : (α : L) = algebraMap K' L (ζ' ^ j * w) := by
      have hw_ne : algebraMap K' L (w : K') ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap K' L).injective).mpr w.ne_zero
      rw [map_mul, map_pow, hj, mul_assoc, inv_mul_cancel₀ hw_ne, mul_one]
    have hfix : g₀ (α : L) = (α : L) := by rw [hα_in_K', AlgEquiv.commutes]
    rw [hg₀_α] at hfix
    have hζ1 : algebraMap K' L ζ' = 1 := mul_right_cancel₀ α.ne_zero (hfix.trans (one_mul _).symm)
    exact hζ'_prim.ne_one hp.out.one_lt ((algebraMap K' L).injective (hζ1.trans (map_one _).symm))
  have ha_div : a ∈ unitsNDivisible (𝓞 K') K' p := by
    rw [mem_unitsNDivisible]
    intro v
    obtain ⟨Q, hQp, hQover⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
    have hQ_ne_bot : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
    let w : HeightOneSpectrum (𝓞 L) := ⟨Q, hQp, hQ_ne_bot⟩
    have hram : w.asIdeal.ramificationIdx (𝓞 K') = 1 := hunram w
    have hval := v.valuation_eq_pow_of_pow_eq (L := L) w hram hα_pow_a
    have hcount := FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation (A := 𝓞 K') K' v a
    rw [coe_toPrincipalIdeal] at hcount
    rw [hcount, hval, WithZero.log_pow]
    exact ⟨-WithZero.log (w.valuation L (α : L)), by ring⟩
  have ha_eig : ∀ σ : Gal(K/ℚ),
      let σK' : K' ≃ₐ[ℚ] K' := eK'.symm.trans (σ.trans eK')
      ∃ b : K'ˣ,
        Units.map σK'.toMonoidHom a =
          a ^ ((galEquivZMod p K σ ^ (1 - (k : ℤ)) : (ZMod p)ˣ) : ZMod p).val * b ^ p := by
    intro σ σK'
    obtain ⟨σL, hσL_K', hσL_conj⟩ := hlifts σ
    let ek : ℕ := ((galEquivZMod p K σ : ZMod p) ^ k).val
    let d : ℕ := ((galEquivZMod p K σ ^ (1 - (k : ℤ)) : (ZMod p)ˣ) : ZMod p).val
    have hconj_g₀ : conjAut σK' σL hσL_K' g₀ = g₀ ^ ek := hσL_conj hσL_K' g₀
    have hσL_g₀ : σL (g₀ (α : L)) = (g₀ ^ ek) (σL (α : L)) := by
      have h1 := congrArg (fun f : Gal(L/K') ↦ f (σL (α : L))) hconj_g₀
      simpa [conjAut_apply] using h1
    have hσK'_ζ' : σK' ζ' = ζ' ^ (galEquivZMod p K σ : ZMod p).val := by
      change eK' (σ (eK'.symm (eK' ζ))) = (eK' ζ) ^ _
      rw [AlgEquiv.symm_apply_apply, galEquivZMod_apply_of_pow_eq p K σ hζ.pow_eq_one, map_pow]
    have hact_σα : (g₀ ^ ek) (σL (α : L)) =
        algebraMap K' L (ζ' ^ (galEquivZMod p K σ : ZMod p).val) * σL (α : L) := by
      rw [← hσL_g₀, hg₀_α, map_mul, hσL_K', hσK'_ζ']
    have hact_αd : (g₀ ^ ek) ((α : L) ^ d) =
        algebraMap K' L (ζ' ^ (galEquivZMod p K σ : ZMod p).val) * (α : L) ^ d := by
      rw [map_pow, hg₀_pow_α, mul_pow, ← map_pow, ← pow_mul]
      congr 2
      have hmod : ek * d ≡ (galEquivZMod p K σ : ZMod p).val [MOD p] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        dsimp only [ek, d]
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
          ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add,
          add_sub_cancel, zpow_one]
      exact pow_eq_pow_of_modEq_ks hmod hζ'_prim.pow_eq_one
    let β : L := σL (α : L) * ((α : L) ^ d)⁻¹
    have hβ_fix_g₀ek : (g₀ ^ ek) β = β := by
      dsimp only [β]
      rw [map_mul, map_inv₀, hact_σα, hact_αd, mul_inv]
      have hne : algebraMap K' L (ζ' ^ (galEquivZMod p K σ : ZMod p).val) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap K' L).injective).mpr
          (pow_ne_zero _ (hζ'_prim.ne_zero hp.out.ne_zero))
      calc algebraMap K' L (ζ' ^ (galEquivZMod p K σ : ZMod p).val) * σL (α : L) *
              ((algebraMap K' L (ζ' ^ (galEquivZMod p K σ : ZMod p).val))⁻¹ * ((α : L) ^ d)⁻¹)
          = (algebraMap K' L (ζ' ^ (galEquivZMod p K σ : ZMod p).val) *
              (algebraMap K' L (ζ' ^ (galEquivZMod p K σ : ZMod p).val))⁻¹) *
              (σL (α : L) * ((α : L) ^ d)⁻¹) := by ring
        _ = σL (α : L) * ((α : L) ^ d)⁻¹ := by rw [mul_inv_cancel₀ hne, one_mul]
    have hek_cop : Nat.Coprime ek p := by
      refine (hp.out.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
      have h0 : (ek : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff ek p).mpr hdvd
      dsimp only [ek] at h0
      rw [ZMod.natCast_zmod_val] at h0
      exact Units.ne_zero ((galEquivZMod p K σ) ^ k) (by simp at h0)
    have hfix_zpow_gen (g : Gal(L/K')) (hgβ : g β = β) (n : ℤ) : (g ^ n) β = β := by
      have hinv : g⁻¹ β = β := by
        calc g⁻¹ β = g⁻¹ (g β) := congrArg (fun z : L ↦ g⁻¹ z) hgβ.symm
          _ = β := by rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
      induction n using Int.induction_on with
      | zero => simp
      | succ m ih => rw [zpow_add, zpow_one, AlgEquiv.mul_apply, hgβ, ih]
      | pred m ih => rw [zpow_sub, zpow_one, AlgEquiv.mul_apply, hinv, ih]
    have hβ_fix_g₀ : g₀ β = β := by
      obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hek_cop
      have hg₀_eq : g₀ = (g₀ ^ ek) ^ u := by
        rw [← zpow_natCast, ← zpow_mul,
          show (ek : ℤ) * u = 1 - (p : ℤ) * v by linear_combination huv,
          zpow_sub, zpow_one, zpow_mul, zpow_natCast, ← hg₀_ord, pow_orderOf_eq_one, one_zpow,
          inv_one, mul_one]
      rw [hg₀_eq]
      exact hfix_zpow_gen (g₀ ^ ek) hβ_fix_g₀ek u
    have hβ_mem : β ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(L/K')) := by
      rw [IntermediateField.mem_fixedField_iff]
      intro g _
      obtain ⟨m, rfl⟩ := hg₀ g
      exact hfix_zpow_gen g₀ hβ_fix_g₀ m
    rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hβ_mem
    obtain ⟨bVal, hbVal⟩ := hβ_mem
    have hbVal_ne : bVal ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hbVal
      have hβ_ne : β ≠ 0 := mul_ne_zero ((map_ne_zero_iff σL σL.injective).mpr α.ne_zero)
        (inv_ne_zero (pow_ne_zero d α.ne_zero))
      exact hβ_ne hbVal.symm
    let b : K'ˣ := Units.mk0 bVal hbVal_ne
    refine ⟨b, Units.ext <| (algebraMap K' L).injective ?_⟩
    have hσα_eq : σL (α : L) = (α : L) ^ d * algebraMap K' L (b : K') := by
      change σL (α : L) = (α : L) ^ d * algebraMap K' L bVal
      rw [hbVal]
      dsimp only [β]
      rw [mul_comm ((α : L) ^ d), mul_assoc, inv_mul_cancel₀ (pow_ne_zero d α.ne_zero), mul_one]
    calc algebraMap K' L ((Units.map σK'.toMonoidHom a : K'ˣ) : K')
        = σL (algebraMap K' L (a : K')) := (hσL_K' (a : K')).symm
      _ = (σL (α : L)) ^ p := by rw [← hα_pow_a, map_pow]
      _ = ((α : L) ^ d * algebraMap K' L (b : K')) ^ p := by rw [hσα_eq]
      _ = ((α : L) ^ p) ^ d * algebraMap K' L ((b : K') ^ p) := by
          rw [mul_pow, ← pow_mul, mul_comm d p, pow_mul, map_pow]
      _ = algebraMap K' L ((a ^ d * b ^ p : K'ˣ) : K') := by
          rw [hα_pow_a, ← map_pow, ← map_mul]; simp
  let x' : ClassGroup (𝓞 K') := nthRootClass (𝓞 K') K' p ⟨a, ha_div⟩
  let x : ClassGroup (𝓞 K) := RingEquiv.classGroupEquiv eK'.symm.toRingEquiv x'
  have hx_pow : x ^ p = 1 := by
    rw [← map_pow, nthRootClass_pow, map_one]
  have hx_eig (σ : Gal(K/ℚ)) :
      RingEquiv.classGroupEquiv σ.toRingEquiv x =
        x ^ ((galEquivZMod p K σ ^ (1 - (k : ℤ)) : (ZMod p)ˣ) : ZMod p).val := by
    let σK' : K' ≃ₐ[ℚ] K' := eK'.symm.trans (σ.trans eK')
    obtain ⟨b, hb⟩ := ha_eig σ
    have hcomp : eK'.symm.toRingEquiv.trans σ.toRingEquiv =
        σK'.toRingEquiv.trans eK'.symm.toRingEquiv := by
      ext y
      change σ (eK'.symm y) = eK'.symm (eK' (σ (eK'.symm y)))
      rw [AlgEquiv.symm_apply_apply]
    dsimp only [x]
    rw [← MulEquiv.trans_apply, ← RingEquiv.classGroupEquiv_trans, hcomp,
      RingEquiv.classGroupEquiv_trans, MulEquiv.trans_apply,
      ringEquiv_classGroupEquiv_nthRootClass hp.out.ne_zero σK'.toRingEquiv ha_div hb, map_pow]
  have hx_ne : x ≠ 1 := by
    intro hx1
    have hx'1 : x' = 1 := by
      have := congrArg (RingEquiv.classGroupEquiv eK'.toRingEquiv) hx1
      simpa [x, ← MulEquiv.trans_apply, ← RingEquiv.classGroupEquiv_trans] using this
    obtain ⟨u', w', hu'w'⟩ := (nthRootClass_eq_one_iff (R := 𝓞 K') (K := K') ⟨a, ha_div⟩).mp hx'1
    let uK : (𝓞 K)ˣ := Units.map (RingOfIntegers.mapRingEquiv eK'.symm.toRingEquiv).toMonoidHom u'
    have huK_val : Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) uK =
        Units.map eK'.symm.toMonoidHom (Units.map (algebraMap (𝓞 K') K' : 𝓞 K' →* K') u') := by
      apply Units.ext
      rfl
    have ha_u'w' : Units.map (algebraMap (𝓞 K') K' : 𝓞 K' →* K') u' * w' ^ p = a := hu'w'
    refine unit_eigenspace_not_pow_contradiction hp5 hk_even hk_ge hk_le uK ?_ ?_
    · rintro ⟨w, hw⟩
      refine ha_not_pow ⟨Units.map eK'.toMonoidHom w * w', ?_⟩
      rw [mul_pow, ← ha_u'w']
      congr 1
      apply Units.ext
      have h1 := congrArg (fun z : Kˣ ↦ eK' (z : K)) hw
      rw [huK_val] at h1
      simpa using h1
    · intro σ
      let σK' : K' ≃ₐ[ℚ] K' := eK'.symm.trans (σ.trans eK')
      obtain ⟨b, hb⟩ := ha_eig σ
      let d : ℕ := ((galEquivZMod p K σ ^ (1 - (k : ℤ)) : (ZMod p)ˣ) : ZMod p).val
      let u'K' : K'ˣ := Units.map (algebraMap (𝓞 K') K' : 𝓞 K' →* K') u'
      have hσ_u' : Units.map σK'.toMonoidHom u'K' =
          u'K' ^ d * (w' ^ d * b * (Units.map σK'.toMonoidHom w')⁻¹) ^ p := by
        have h1 : Units.map σK'.toMonoidHom u'K' * (Units.map σK'.toMonoidHom w') ^ p =
            u'K' ^ d * (w' ^ d * b) ^ p := by
          rw [← map_pow, ← map_mul, ha_u'w', hb, ← ha_u'w', mul_pow, mul_assoc, ← pow_mul,
            mul_comm p d, pow_mul, ← mul_pow]
        rw [mul_pow, inv_pow, ← mul_assoc]
        apply mul_right_cancel (b := (Units.map σK'.toMonoidHom w') ^ p)
        rw [mul_assoc, inv_mul_cancel, mul_one]
        exact h1
      refine ⟨Units.map eK'.symm.toMonoidHom (w' ^ d * b * (Units.map σK'.toMonoidHom w')⁻¹), ?_⟩
      rw [huK_val]
      change Units.map σ.toMonoidHom (Units.map eK'.symm.toMonoidHom u'K') =
        (Units.map eK'.symm.toMonoidHom u'K') ^ d *
          (Units.map eK'.symm.toMonoidHom (w' ^ d * b * (Units.map σK'.toMonoidHom w')⁻¹)) ^ p
      rw [← map_pow (Units.map eK'.symm.toMonoidHom),
        ← map_pow (Units.map eK'.symm.toMonoidHom), ← map_mul, ← hσ_u']
      apply Units.ext
      change σ (eK'.symm (u'K' : K')) = eK'.symm (eK' (σ (eK'.symm (u'K' : K'))))
      rw [AlgEquiv.symm_apply_apply]
  exact ⟨x, hx_ne, hx_pow, hx_eig⟩

/-- **Kummer reflection (Spiegelungssatz)**: for a prime `p ≥ 5` and even `k` with `2 ≤ k ≤ p - 3`,
nontriviality of `Cl(K⁺)[p^∞](ω_p^k)` implies nontriviality of `Cl(K)[p](ω_p^{1 - k})`. -/
theorem exists_classGroup_eigenspace_of_realClassGroupEigenspace
    {p : ℕ} [hp : Fact p.Prime] [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)]
    (hp5 : 5 ≤ p) {k : ℕ} (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_le : k ≤ p - 3)
    (hnt : Nontrivial (realGalEigenspace p (by omega : 3 ≤ p) (realClassGroupAction p) (k / 2))) :
    ∃ x : ClassGroup (𝓞 (CyclotomicField p ℚ)),
      x ≠ 1 ∧ x ^ p = 1 ∧
      ∀ σ : Gal(CyclotomicField p ℚ/ℚ),
        RingEquiv.classGroupEquiv σ.toRingEquiv x =
          x ^ ((galEquivZMod p (CyclotomicField p ℚ) σ ^ (1 - (k : ℤ)) :
            (ZMod p)ˣ) : ZMod p).val := by
  have hp3 : 3 ≤ p := by omega
  let K := CyclotomicField p ℚ
  have : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {p} ℚ K
  have : IsAbelianGalois (realCyclotomicField p) K :=
    IsAbelianGalois.tower_top ℚ (realCyclotomicField p) K
  have : IsScalarTower ℚ (realCyclotomicField p) K :=
    IsScalarTower.of_algebraMap_eq fun q ↦
      (RingHom.map_rat_algebraMap (algebraMap (realCyclotomicField p) K) q).symm
  obtain ⟨M, hM_index, hM_equiv_tau⟩ :=
    exists_equivariant_quotient_of_realClassGroupEigenspace hp3 hnt
  have hK_deg : Module.finrank (realCyclotomicField p) K = 2 :=
    finrank_over_realCyclotomicField hp3
  have hM_equiv : ∀ (σ : Gal(K/ℚ)) (c : ClassGroup (𝓞 (realCyclotomicField p))),
      QuotientGroup.mk' M
          (RingEquiv.classGroupEquiv
            (AlgEquiv.restrictNormalHom (realCyclotomicField p) σ).toRingEquiv c) =
        (QuotientGroup.mk' M c) ^ (((galEquivZMod p K σ : ZMod p) ^ k).val) := by
    intro σ c
    rw [hM_equiv_tau (AlgEquiv.restrictNormalHom (realCyclotomicField p) σ) c]
    have hpow_p : (QuotientGroup.mk' M c) ^ p = 1 := by
      let _ : Fintype (ClassGroup (𝓞 (realCyclotomicField p)) ⧸ M) := Fintype.ofFinite _
      have hcard : Fintype.card (ClassGroup (𝓞 (realCyclotomicField p)) ⧸ M) = p := by
        rw [← Nat.card_eq_fintype_card, ← Subgroup.index, hM_index]
      have h1 := pow_card_eq_one (x := QuotientGroup.mk' M c)
      rwa [hcard] at h1
    refine pow_eq_pow_of_modEq_ks ?_ hpow_p
    have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.out.ne_zero⟩
    have : NeZero p := ⟨hp.out.ne_zero⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    have htwo_mul : 2 * (k / 2) = k := by rcases hk_even with ⟨m, rfl⟩; omega
    have hcast_e1 (z : ZMod (p ^ 1)) :
        (z.val : ZMod p) = ZMod.castHom (by rw [pow_one]) (ZMod p) z := by
      conv_rhs => rw [← ZMod.natCast_zmod_val z]
      exact (map_natCast _ _).symm
    rw [hcast_e1, ZMod.natCast_zmod_val, galRealTeichmullerSq_restrictNormal hp3 σ]
    simp only [Units.val_pow_eq_pow_val, map_pow, ← pow_mul, htwo_mul]
    rw [show ZMod.castHom (by rw [pow_one]) (ZMod p)
        (teichmullerModPow p 1 (galEquivZMod p K σ) : ZMod (p ^ 1)) =
        (galEquivZMod p K σ : ZMod p) from
        teichmullerModPow_mod_p (p := p) (N := 1) (le_refl 1) (galEquivZMod p K σ)]
  obtain ⟨K', L, _, _, _, _, _, _, eK', hdeg, hunram, hlifts⟩ :=
    exists_unramified_lift_of_subgroup (F := realCyclotomicField p) hp5 hK_deg M hM_index hM_equiv
  exact exists_classGroup_eigenspace_of_unramified_lift hp5 hk_even hk_ge hk_le eK' hdeg hunram
    hlifts

end Iwasawa
