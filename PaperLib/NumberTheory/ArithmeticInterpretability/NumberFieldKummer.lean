module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.Frobenius
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev

/-!
# Multi-Quadratic Kummer Theory and Chebotarev Prime Realization

This module proves the Kummer-theoretic and Chebotarev density step used to interpret `ℤ` in
localizations of rings of integers of number fields: given a finite set of nonzero algebraic
integers `W` and a finite family `π : α → 𝓞 K` independent modulo squares over `W`, there exist
primes `𝔮` of `𝓞 K` avoiding any prescribed finite set of primes such that every element of `W`
is a square modulo `𝔮` and each `π i` has a prescribed quadratic residue character modulo `𝔮`.

## Main declarations

- `NumberField.exists_prime_quadRes_spec`: realizes any prescribed quadratic residue pattern on a
  finite family of algebraic integers independent modulo squares over a finite auxiliary set `W`,
  via Kummer theory in a multiquadratic splitting field and the Chebotarev density theorem.
-/

@[expose] public section

open scoped NumberField
open IsDedekindDomain

namespace NumberField

private lemma exists_subset_prod_of_mem_adjoin_sqrt {F E : Type*} [Field F] [Field E] [Algebra F E]
    (h2 : (2 : F) ≠ 0) (s : Finset E) (hs : ∀ u ∈ s, ∃ c : F, algebraMap F E c = u ^ 2) :
    ∀ {a : F} {y : E}, y ^ 2 = algebraMap F E a → y ∈ IntermediateField.adjoin F (s : Set E) →
      ∃ t ⊆ s, ∃ d : F, y = algebraMap F E d * ∏ u ∈ t, u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a y _ hymem
    rw [Finset.coe_empty, IntermediateField.adjoin_empty, IntermediateField.mem_bot] at hymem
    obtain ⟨d, rfl⟩ := hymem
    exact ⟨∅, Finset.Subset.refl _, d, by simp⟩
  | insert u s hu ih =>
    intro a y hy2 hymem
    have hs' : ∀ v ∈ s, ∃ c : F, algebraMap F E c = v ^ 2 := fun v hv ↦
      hs v (Finset.mem_insert_of_mem hv)
    let M : IntermediateField F E := IntermediateField.adjoin F (s : Set E)
    by_cases huM : u ∈ M
    · have hle : IntermediateField.adjoin F ((insert u s : Finset E) : Set E) ≤ M := by
        rw [IntermediateField.adjoin_le_iff]
        intro x hx
        rw [Finset.mem_coe, Finset.mem_insert] at hx
        rcases hx with rfl | hxs
        · exact huM
        · exact IntermediateField.subset_adjoin F (s : Set E) hxs
      obtain ⟨t, ht, d, hd⟩ := ih hs' hy2 (hle hymem)
      exact ⟨t, ht.trans (Finset.subset_insert u s), d, hd⟩
    · obtain ⟨cu, hcu⟩ := hs u (Finset.mem_insert_self u s)
      have hu2M : u ^ 2 ∈ M := hcu ▸ M.algebraMap_mem cu
      let Mext : IntermediateField F E :=
        { carrier := {x : E | ∃ p ∈ M, ∃ q ∈ M, x = p + q * u}
          mul_mem' := by
            rintro _ _ ⟨p₁, hp₁, q₁, hq₁, rfl⟩ ⟨p₂, hp₂, q₂, hq₂, rfl⟩
            refine ⟨p₁ * p₂ + q₁ * q₂ * u ^ 2,
              M.add_mem (M.mul_mem hp₁ hp₂) (M.mul_mem (M.mul_mem hq₁ hq₂) hu2M),
              p₁ * q₂ + q₁ * p₂,
              M.add_mem (M.mul_mem hp₁ hq₂) (M.mul_mem hq₁ hp₂), ?_⟩
            ring
          add_mem' := by
            rintro _ _ ⟨p₁, hp₁, q₁, hq₁, rfl⟩ ⟨p₂, hp₂, q₂, hq₂, rfl⟩
            exact ⟨p₁ + p₂, M.add_mem hp₁ hp₂, q₁ + q₂, M.add_mem hq₁ hq₂, by ring⟩
          algebraMap_mem' := fun c ↦
            ⟨algebraMap F E c, M.algebraMap_mem c, 0, M.zero_mem, by simp⟩
          inv_mem' := by
            rintro x ⟨p, hp, q, hq, rfl⟩
            by_cases hx0 : p + q * u = 0
            · refine ⟨0, M.zero_mem, 0, M.zero_mem, ?_⟩
              rw [hx0, inv_zero]
              ring
            · let denom : E := p ^ 2 - q ^ 2 * u ^ 2
              have hdenomM : denom ∈ M := by
                change p ^ 2 - q ^ 2 * u ^ 2 ∈ M
                rw [sq, sq]
                exact M.sub_mem (M.mul_mem hp hp) (M.mul_mem (M.mul_mem hq hq) hu2M)
              have hdenom0 : denom ≠ 0 := by
                intro hd0
                have hfac : (p + q * u) * (p - q * u) = 0 := by
                  calc (p + q * u) * (p - q * u) = denom := by ring
                    _ = 0 := hd0
                have hsub : p - q * u = 0 := (mul_eq_zero.mp hfac).resolve_left hx0
                by_cases hq0 : q = 0
                · have hp0 : p = 0 := by
                    rw [hq0, zero_mul, sub_zero] at hsub
                    exact hsub
                  exact hx0 (by simp [hp0, hq0])
                · have hu_eq : u = p * q⁻¹ := by
                    have hqu : q * u = p := (sub_eq_zero.mp hsub).symm
                    calc u = (q * u) * q⁻¹ := by field_simp [hq0]
                      _ = p * q⁻¹ := by rw [hqu]
                  exact huM (hu_eq ▸ M.mul_mem hp (M.inv_mem hq))
              refine ⟨p * denom⁻¹, M.mul_mem hp (M.inv_mem hdenomM),
                -q * denom⁻¹, M.mul_mem (M.neg_mem hq) (M.inv_mem hdenomM), ?_⟩
              symm
              refine eq_inv_of_mul_eq_one_right ?_
              have hprod : (p + q * u) * (p * denom⁻¹ + -q * denom⁻¹ * u) = denom * denom⁻¹ := by
                dsimp only [denom]
                ring
              rw [hprod, mul_inv_cancel₀ hdenom0] }
      have hle : IntermediateField.adjoin F ((insert u s : Finset E) : Set E) ≤ Mext := by
        rw [IntermediateField.adjoin_le_iff]
        intro x hx
        rw [Finset.mem_coe, Finset.mem_insert] at hx
        rcases hx with rfl | hxs
        · exact ⟨0, M.zero_mem, 1, M.one_mem, by simp⟩
        · exact ⟨x, IntermediateField.subset_adjoin F (s : Set E) hxs, 0, M.zero_mem, by simp⟩
      obtain ⟨p, hp, q, hq, rfl⟩ := hle hymem
      have h2pq_u : (2 * p * q) * u ∈ M := by
        have h1 : (p + q * u) ^ 2 ∈ M := hy2 ▸ M.algebraMap_mem a
        have h2m : p ^ 2 + q ^ 2 * u ^ 2 ∈ M := by
          rw [sq, sq]
          exact M.add_mem (M.mul_mem hp hp) (M.mul_mem (M.mul_mem hq hq) hu2M)
        have hsub : (p + q * u) ^ 2 - (p ^ 2 + q ^ 2 * u ^ 2) = (2 * p * q) * u := by ring
        exact hsub ▸ M.sub_mem h1 h2m
      have h2pq0 : 2 * p * q = 0 := by
        by_contra hne
        have h2M : (2 : E) ∈ M := by
          have : algebraMap F E 2 = (2 : E) := map_ofNat (algebraMap F E) 2
          exact this ▸ M.algebraMap_mem 2
        have h2pqM : 2 * p * q ∈ M := M.mul_mem (M.mul_mem h2M hp) hq
        have hu_eq : u = ((2 * p * q) * u) * (2 * p * q)⁻¹ := by
          rw [mul_comm (2 * p * q) u, mul_assoc, mul_inv_cancel₀ hne, mul_one]
        exact huM (hu_eq ▸ M.mul_mem h2pq_u (M.inv_mem h2pqM))
      have h2E : (2 : E) ≠ 0 := by
        intro h
        exact h2 ((algebraMap F E).injective (by rw [map_ofNat, map_zero]; exact h))
      have hpq : p = 0 ∨ q = 0 := by
        rcases mul_eq_zero.mp h2pq0 with h2p | hq0
        · exact Or.inl ((mul_eq_zero.mp h2p).resolve_left h2E)
        · exact Or.inr hq0
      rcases hpq with rfl | rfl
      · have hcu0 : cu ≠ 0 := by
          intro h0
          rw [h0, map_zero] at hcu
          have hu0 : u = 0 := sq_eq_zero_iff.mp hcu.symm
          exact huM (hu0 ▸ M.zero_mem)
        have hq2 : q ^ 2 = algebraMap F E (a * cu⁻¹) := by
          have h1 : q ^ 2 * algebraMap F E cu = algebraMap F E a := by
            rw [hcu]
            calc q ^ 2 * u ^ 2 = (0 + q * u) ^ 2 := by ring
              _ = algebraMap F E a := hy2
          rw [map_mul, map_inv₀]
          have hcuE : algebraMap F E cu ≠ 0 :=
            fun h ↦ hcu0 ((algebraMap F E).injective (h.trans (map_zero _).symm))
          calc q ^ 2 = (q ^ 2 * algebraMap F E cu) * (algebraMap F E cu)⁻¹ := by
                field_simp [hcuE]
            _ = algebraMap F E a * (algebraMap F E cu)⁻¹ := by rw [h1]
        obtain ⟨t, ht, d, hd⟩ := ih hs' hq2 hq
        have hu_not_t : u ∉ t := fun h ↦ hu (ht h)
        refine ⟨insert u t, Finset.insert_subset_insert u ht, d, ?_⟩
        rw [Finset.prod_insert hu_not_t, zero_add, hd]
        ring
      · rw [zero_mul, add_zero] at hy2 ⊢
        obtain ⟨t, ht, d, hd⟩ := ih hs' hy2 hp
        exact ⟨t, ht.trans (Finset.subset_insert u s), d, hd⟩

private lemma exists_algEquiv_neg_sqrt {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Normal K L] (M : IntermediateField K L) {a : K} {y : L}
    (hy2 : y ^ 2 = algebraMap K L a) (hy_not : y ∉ M) :
    ∃ τ : L ≃ₐ[K] L, (∀ x ∈ M, τ x = x) ∧ τ y = -y := by
  let P : Polynomial M := Polynomial.X ^ 2 - Polynomial.C (algebraMap K M a)
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C _ (by omega)
  have hP_aeval : Polynomial.aeval y P = 0 := by
    simp only [P, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      IsScalarTower.algebraMap_apply K M L, hy2, sub_self]
  have hy_int : IsIntegral M y := ⟨P, hP_monic, hP_aeval⟩
  have hy_alg : IsAlgebraic M y := hy_int.isAlgebraic
  have hdvd : minpoly M y ∣ P := minpoly.dvd M y hP_aeval
  have hP_deg : P.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C _
  have hdeg_le : (minpoly M y).natDegree ≤ 2 :=
    hP_deg ▸ Polynomial.natDegree_le_of_dvd hdvd hP_monic.ne_zero
  have hdeg_pos : 0 < (minpoly M y).natDegree := minpoly.natDegree_pos hy_int
  have hdeg_ne_one : (minpoly M y).natDegree ≠ 1 := by
    intro h1
    have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one h1.le
    have hlc : (minpoly M y).coeff 1 = 1 := by
      have hm := (minpoly.monic hy_int).leadingCoeff
      rwa [Polynomial.leadingCoeff, h1] at hm
    rw [hlc, map_one, one_mul] at hlin
    have hev : Polynomial.aeval y (minpoly M y) = 0 := minpoly.aeval M y
    rw [hlin] at hev
    simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hev
    have hy_eq : y = -((minpoly M y).coeff 0 : L) := eq_neg_of_add_eq_zero_left hev
    exact hy_not (hy_eq ▸ M.neg_mem ((minpoly M y).coeff 0).2)
  have hdeg_eq : (minpoly M y).natDegree = 2 := by omega
  have hmin_eq : minpoly M y = P := by
    obtain ⟨q, hq⟩ := hdvd
    have hq_ne : q ≠ 0 := fun h0 ↦ hP_monic.ne_zero (by simp [hq, h0])
    have hq_deg : q.natDegree = 0 := by
      have hadd := Polynomial.natDegree_mul (minpoly.ne_zero hy_int) hq_ne
      rw [← hq, hP_deg, hdeg_eq] at hadd
      omega
    have hq_lc : q.leadingCoeff = 1 := by
      have hlc : P.leadingCoeff = (minpoly M y).leadingCoeff * q.leadingCoeff := by
        rw [hq, Polynomial.leadingCoeff_mul]
      rw [hP_monic.leadingCoeff, (minpoly.monic hy_int).leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hq_one : q = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
      have : q.coeff 0 = 1 := by rwa [Polynomial.leadingCoeff, hq_deg] at hq_lc
      rw [this, map_one]
    rw [hq, hq_one, mul_one]
  have hneg_ev : Polynomial.aeval (-y) (minpoly M y) = 0 := by
    rw [hmin_eq]
    simp only [P, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      IsScalarTower.algebraMap_apply K M L, neg_sq, hy2, sub_self]
  obtain ⟨τ', hτ'⟩ := minpoly.exists_algEquiv_of_root' (K := M) (L := L) hy_alg hneg_ev
  let τ : L ≃ₐ[K] L :=
    { toRingEquiv := τ'.toRingEquiv
      commutes' := fun k ↦ by
        change τ' (algebraMap M L (algebraMap K M k)) = algebraMap K L k
        rw [τ'.commutes, ← IsScalarTower.algebraMap_apply K M L] }
  refine ⟨τ, fun x hx ↦ ?_, hτ'⟩
  change τ' (algebraMap M L ⟨x, hx⟩) = x
  exact τ'.commutes ⟨x, hx⟩

private lemma isSquare_iff_pow_div_two_eq_one {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) {a : F} (ha : a ≠ 0) :
    IsSquare a ↔ a ^ ((Fintype.card F - 1) / 2) = 1 := by
  classical
  have hneg_ne : (-1 : Fˣ) ≠ 1 := by
    intro h
    have hval : (-1 : F) = 1 := congrArg Units.val h
    exact h2 (by linear_combination -hval)
  have hord_neg : orderOf (-1 : Fˣ) = 2 := by
    refine orderOf_eq_prime ?_ hneg_ne
    ext
    simp
  have h2dvd : 2 ∣ Fintype.card F - 1 := by
    rw [← Fintype.card_units, ← hord_neg]
    exact orderOf_dvd_card
  have hcard_ge : 2 ≤ Fintype.card F - 1 := by
    rw [← Fintype.card_units, ← hord_neg]
    exact Nat.le_of_dvd Fintype.card_pos orderOf_dvd_card
  have hmul_div : 2 * ((Fintype.card F - 1) / 2) = Fintype.card F - 1 :=
    Nat.mul_div_cancel' h2dvd
  have hm_pos : 0 < (Fintype.card F - 1) / 2 := by omega
  constructor
  · rintro ⟨b, rfl⟩
    have hb0 : b ≠ 0 := fun h ↦ ha (by simp [h])
    rw [← sq, ← pow_mul, hmul_div]
    exact FiniteField.pow_card_sub_one_eq_one b hb0
  · intro hpow
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 a ha))
    dsimp only at hk
    have hgk : g ^ (k * ((Fintype.card F - 1) / 2)) = 1 := by
      rw [pow_mul, hk]
      ext
      simpa using hpow
    have hord_g : orderOf g = 2 * ((Fintype.card F - 1) / 2) := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        Fintype.card_units, hmul_div]
    have hdvd : 2 * ((Fintype.card F - 1) / 2) ∣ k * ((Fintype.card F - 1) / 2) := by
      rw [← hord_g]
      exact orderOf_dvd_iff_pow_eq_one.mpr hgk
    have h2k : 2 ∣ k := Nat.dvd_of_mul_dvd_mul_right hm_pos hdvd
    obtain ⟨r, rfl⟩ := h2k
    refine ⟨((g ^ r : Fˣ) : F), ?_⟩
    have hu : Units.mk0 a ha = (g ^ r) ^ 2 := by
      rw [← hk, mul_comm 2 r, pow_mul]
    have hval := congrArg Units.val hu
    simpa [sq] using hval

private lemma quadRes_iff_of_isArithFrobAt {K L : Type*} [Field K] [NumberField K]
    [Field L] [Algebra K L]
    {𝔮 : HeightOneSpectrum (𝓞 K)} {Q : 𝔮.asIdeal.primesOver (𝓞 L)}
    {σ : L ≃ₐ[K] L} (hFrob : IsArithFrobAt (𝓞 K) σ Q.1)
    (h2 : (2 : 𝓞 K) ∉ 𝔮.asIdeal) {a : 𝓞 K} (ha : a ∉ 𝔮.asIdeal)
    {y : L} (hy2 : y ^ 2 = algebraMap K L (algebraMap (𝓞 K) K a)) :
    (σ y = y → ∃ z : 𝓞 K, z ^ 2 - a ∈ 𝔮.asIdeal) ∧
    (σ y = -y → ¬ ∃ z : 𝓞 K, z ^ 2 - a ∈ 𝔮.asIdeal) := by
  classical
  have hQ_under : Q.1.under (𝓞 K) = 𝔮.asIdeal := (Q.2.2.over).symm
  have : Q.1.IsPrime := Q.2.1
  have : 𝔮.asIdeal.IsMaximal := 𝔮.isMaximal
  have hfin_q : Finite (𝓞 K ⧸ 𝔮.asIdeal) := hQ_under ▸ hFrob.finite_quotient
  let : Fintype (𝓞 K ⧸ 𝔮.asIdeal) := Fintype.ofFinite _
  let : Field (𝓞 K ⧸ 𝔮.asIdeal) := Ideal.Quotient.field 𝔮.asIdeal
  let ι : (𝓞 K ⧸ 𝔮.asIdeal) →+* (𝓞 L ⧸ Q.1) :=
    Ideal.quotientMap Q.1 (algebraMap (𝓞 K) (𝓞 L)) (le_of_eq hQ_under.symm)
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hrQ : algebraMap (𝓞 K) (𝓞 L) r ∈ Q.1 := Ideal.Quotient.eq_zero_iff_mem.mp hx
    have hr𝔮 : r ∈ 𝔮.asIdeal := hQ_under ▸ hrQ
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hr𝔮
  have hy_intZ : IsIntegral ℤ y := by
    have haL : IsIntegral ℤ (algebraMap K L (algebraMap (𝓞 K) K a)) :=
      a.2.map (IsScalarTower.toAlgHom ℤ K L)
    exact IsIntegral.of_pow (by omega : 0 < 2) (hy2 ▸ haL)
  let yO : 𝓞 L := ⟨y, hy_intZ⟩
  have hyO_sq : yO ^ 2 = algebraMap (𝓞 K) (𝓞 L) a := by
    apply Subtype.ext
    change y ^ 2 = algebraMap K L (algebraMap (𝓞 K) K a)
    exact hy2
  have h2F : (2 : 𝓞 K ⧸ 𝔮.asIdeal) ≠ 0 := by
    intro h
    exact h2 (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_ofNat]; exact h))
  have haF : Ideal.Quotient.mk 𝔮.asIdeal a ≠ 0 :=
    fun h ↦ ha (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hneg_ne : (-1 : (𝓞 K ⧸ 𝔮.asIdeal)ˣ) ≠ 1 := by
    intro h
    have hval : (-1 : 𝓞 K ⧸ 𝔮.asIdeal) = 1 := congrArg Units.val h
    exact h2F (by linear_combination -hval)
  have h2dvd : 2 ∣ Fintype.card (𝓞 K ⧸ 𝔮.asIdeal) - 1 := by
    rw [← Fintype.card_units]
    have hord : orderOf (-1 : (𝓞 K ⧸ 𝔮.asIdeal)ˣ) = 2 :=
      orderOf_eq_prime (by ext; simp) hneg_ne
    exact hord ▸ orderOf_dvd_card
  have hcard_ge : 2 ≤ Fintype.card (𝓞 K ⧸ 𝔮.asIdeal) - 1 := by
    rw [← Fintype.card_units]
    have hord : orderOf (-1 : (𝓞 K ⧸ 𝔮.asIdeal)ˣ) = 2 :=
      orderOf_eq_prime (by ext; simp) hneg_ne
    exact hord ▸ Nat.le_of_dvd Fintype.card_pos orderOf_dvd_card
  let q : ℕ := Fintype.card (𝓞 K ⧸ 𝔮.asIdeal)
  let m : ℕ := (q - 1) / 2
  have hq_eq : q = 2 * m + 1 := by
    have hm2 : 2 * m = q - 1 := Nat.mul_div_cancel' h2dvd
    omega
  have hnatCard : Nat.card (𝓞 K ⧸ Q.1.under (𝓞 K)) = q := by
    rw [hQ_under, Nat.card_eq_fintype_card]
  have hyQ_ne : Ideal.Quotient.mk Q.1 yO ≠ 0 := by
    intro h0
    have hsq0 : Ideal.Quotient.mk Q.1 (yO ^ 2) = 0 := by rw [map_pow, h0, zero_pow (by omega)]
    rw [hyO_sq] at hsq0
    have hιa : ι (Ideal.Quotient.mk 𝔮.asIdeal a) = 0 := hsq0
    exact haF (hι_inj (hιa.trans (map_zero ι).symm))
  have hpow_eq : (Ideal.Quotient.mk Q.1 yO) ^ q =
      ι ((Ideal.Quotient.mk 𝔮.asIdeal a) ^ m) * Ideal.Quotient.mk Q.1 yO := by
    rw [hq_eq, pow_succ, pow_mul, ← map_pow, hyO_sq, map_pow]
    rfl
  have hfrob_y : Ideal.Quotient.mk Q.1 (σ • yO) =
      ι ((Ideal.Quotient.mk 𝔮.asIdeal a) ^ m) * Ideal.Quotient.mk Q.1 yO := by
    have h := hFrob.mk_apply yO
    rw [MulSemiringAction.toAlgHom_apply, hnatCard, hpow_eq] at h
    exact h
  have hsq_iff : (∃ z : 𝓞 K, z ^ 2 - a ∈ 𝔮.asIdeal) ↔
      IsSquare (Ideal.Quotient.mk 𝔮.asIdeal a) := by
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨Ideal.Quotient.mk 𝔮.asIdeal z, ?_⟩
      have h0 : Ideal.Quotient.mk 𝔮.asIdeal (z ^ 2 - a) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hz
      rw [map_sub, map_pow, sq] at h0
      exact (sub_eq_zero.mp h0).symm
    · rintro ⟨zQ, hzQ⟩
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective zQ
      refine ⟨z, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
      rw [map_sub, map_pow, sq, ← hzQ, sub_self]
  constructor
  · intro hσy
    have hsmul : σ • yO = yO := Subtype.ext hσy
    rw [hsmul] at hfrob_y
    have hmul1 : ι ((Ideal.Quotient.mk 𝔮.asIdeal a) ^ m) * Ideal.Quotient.mk Q.1 yO =
        1 * Ideal.Quotient.mk Q.1 yO := by rw [one_mul, ← hfrob_y]
    have hι1 : ι ((Ideal.Quotient.mk 𝔮.asIdeal a) ^ m) = ι 1 := by
      rw [map_one]
      exact mul_right_cancel₀ hyQ_ne hmul1
    have ham1 : (Ideal.Quotient.mk 𝔮.asIdeal a) ^ m = 1 := hι_inj hι1
    exact hsq_iff.mpr ((isSquare_iff_pow_div_two_eq_one h2F haF).mpr ham1)
  · intro hσy hmem
    have hsmul : σ • yO = -yO := Subtype.ext hσy
    rw [hsmul, map_neg] at hfrob_y
    have hmul1 : ι ((Ideal.Quotient.mk 𝔮.asIdeal a) ^ m) * Ideal.Quotient.mk Q.1 yO =
        (-1) * Ideal.Quotient.mk Q.1 yO := by rw [neg_one_mul, ← hfrob_y]
    have hιneg : ι ((Ideal.Quotient.mk 𝔮.asIdeal a) ^ m) = ι (-1) := by
      rw [map_neg, map_one]
      exact mul_right_cancel₀ hyQ_ne hmul1
    have ham_neg : (Ideal.Quotient.mk 𝔮.asIdeal a) ^ m = -1 := hι_inj hιneg
    have ham1 : (Ideal.Quotient.mk 𝔮.asIdeal a) ^ m = 1 :=
      (isSquare_iff_pow_div_two_eq_one h2F haF).mp (hsq_iff.mp hmem)
    exact h2F (by linear_combination ham_neg - ham1)

private lemma finite_primes_containing {K : Type*} [Field K] [NumberField K]
    {x : 𝓞 K} (hx : x ≠ 0) :
    {𝔮 : HeightOneSpectrum (𝓞 K) | x ∈ 𝔮.asIdeal}.Finite := by
  have hsub : {𝔮 : HeightOneSpectrum (𝓞 K) | x ∈ 𝔮.asIdeal} ⊆
      HeightOneSpectrum.Support (𝓞 K) (algebraMap (𝓞 K) K x)⁻¹ := by
    intro 𝔮 h𝔮
    change 1 < 𝔮.valuation K (algebraMap (𝓞 K) K x)⁻¹
    have hlt : 𝔮.valuation K (algebraMap (𝓞 K) K x) < 1 :=
      (𝔮.valuation_lt_one_iff_mem (K := K) x).mpr h𝔮
    have hne : 𝔮.valuation K (algebraMap (𝓞 K) K x) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact fun h ↦ hx (IsFractionRing.injective (𝓞 K) K (h.trans (map_zero _).symm))
    rw [map_inv₀]
    exact one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr hne, hlt⟩
  exact (HeightOneSpectrum.Support.finite (𝓞 K) _).subset hsub

/-- **Multi-quadratic Chebotarev prime realization**:
Given a number field `K`, a finite set `bad` of height-one primes of `𝓞 K`, a finite set `W` of
nonzero algebraic integers, and a finite family `π : α → 𝓞 K` on `S` with `T ⊆ S` whose elements
are multiplicatively independent modulo squares over `W` in `K`, there exists a prime `𝔮 ∉ bad`
such that every `w ∈ W` is a square modulo `𝔮` and each `π i` (`i ∈ S`) is a square modulo `𝔮`
if and only if `i ∉ T`. -/
theorem exists_prime_quadRes_spec {K α : Type*} [Field K] [NumberField K]
    (bad : Finset (HeightOneSpectrum (𝓞 K)))
    (W : Finset (𝓞 K)) (hW0 : ∀ w ∈ W, w ≠ 0)
    (S T : Finset α) (hTS : T ⊆ S)
    (π : α → 𝓞 K) (hπ0 : ∀ i ∈ S, π i ≠ 0)
    (hindep : ∀ t ⊆ S, ∀ u ⊆ W, t.Nonempty →
      ¬ IsSquare ((∏ i ∈ t, algebraMap (𝓞 K) K (π i)) *
        (∏ w ∈ u, algebraMap (𝓞 K) K w))) :
    ∃ 𝔮 : HeightOneSpectrum (𝓞 K), 𝔮 ∉ bad ∧
      (∀ w ∈ W, ∃ z : 𝓞 K, z ^ 2 - w ∈ 𝔮.asIdeal) ∧
      (∀ i ∈ S, (∃ z : 𝓞 K, z ^ 2 - π i ∈ 𝔮.asIdeal) ↔ i ∉ T) := by
  classical
  let A : Finset K :=
    W.image (algebraMap (𝓞 K) K) ∪ S.image (fun i ↦ algebraMap (𝓞 K) K (π i))
  let f : Polynomial K := ∏ a ∈ A, (Polynomial.X ^ 2 - Polynomial.C a)
  have hf_ne : f ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro a _
    exact (Polynomial.monic_X_pow_sub_C a (by omega)).ne_zero
  let L := f.SplittingField
  have : Normal K L := Polynomial.SplittingField.instNormal f
  have : FiniteDimensional K L := Polynomial.IsSplittingField.finiteDimensional L f
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun q ↦ by
    have h1 : algebraMap ℚ L q = (q : L) := by simp
    have h2 : algebraMap ℚ K q = (q : K) := by simp
    rw [h1, h2, map_ratCast]
  have : FiniteDimensional ℚ L := Module.Finite.trans K L
  have : NumberField L := ⟨⟩
  have : IsGalois K L := ⟨⟩
  have hex_sqrt : ∀ a ∈ A, ∃ y : L, y ^ 2 = algebraMap K L a := by
    intro a ha
    have hdvd : Polynomial.X ^ 2 - Polynomial.C a ∣ f := Finset.dvd_prod_of_mem _ ha
    have hsplit : ((Polynomial.X ^ 2 - Polynomial.C a).map (algebraMap K L)).Splits :=
      (Polynomial.SplittingField.splits f).of_dvd (Polynomial.map_ne_zero hf_ne)
        (Polynomial.map_dvd (algebraMap K L) hdvd)
    have hdeg : ((Polynomial.X ^ 2 - Polynomial.C a).map (algebraMap K L)).natDegree = 2 := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      exact Polynomial.natDegree_X_pow_sub_C _
    have hdeg_ne : ((Polynomial.X ^ 2 - Polynomial.C a).map (algebraMap K L)).degree ≠ 0 := by
      have hne0 : (Polynomial.X ^ 2 - Polynomial.C a).map (algebraMap K L) ≠ 0 :=
        Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
      rw [Polynomial.degree_eq_natDegree hne0, hdeg]
      simp
    obtain ⟨y, hy⟩ := Polynomial.Splits.exists_eval_eq_zero hsplit hdeg_ne
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at hy
    exact ⟨y, hy⟩
  let yW : 𝓞 K → L := fun w ↦
    if hw : algebraMap (𝓞 K) K w ∈ A then Classical.choose (hex_sqrt _ hw) else 0
  have hyW : ∀ w ∈ W, (yW w) ^ 2 = algebraMap K L (algebraMap (𝓞 K) K w) := by
    intro w hw
    have hmem : algebraMap (𝓞 K) K w ∈ A :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hw)
    simp only [yW, hmem, ↓reduceDIte]
    exact Classical.choose_spec (hex_sqrt _ hmem)
  let yS : α → L := fun i ↦
    if hi : algebraMap (𝓞 K) K (π i) ∈ A then Classical.choose (hex_sqrt _ hi) else 0
  have hyS : ∀ i ∈ S, (yS i) ^ 2 = algebraMap K L (algebraMap (𝓞 K) K (π i)) := by
    intro i hi
    have hmem : algebraMap (𝓞 K) K (π i) ∈ A :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
    simp only [yS, hmem, ↓reduceDIte]
    exact Classical.choose_spec (hex_sqrt _ hmem)
  have hτ_exists : ∀ i ∈ S, ∃ τ : L ≃ₐ[K] L,
      (∀ w ∈ W, τ (yW w) = yW w) ∧ (∀ j ∈ S, j ≠ i → τ (yS j) = yS j) ∧ τ (yS i) = -yS i := by
    intro i hi
    let gens : Finset L := W.image yW ∪ (S.erase i).image yS
    let M : IntermediateField K L := IntermediateField.adjoin K (gens : Set L)
    have hyi_not : yS i ∉ M := by
      intro hmem
      have hgens_sq : ∀ u ∈ gens, ∃ c : K, algebraMap K L c = u ^ 2 := by
        intro u hu
        rcases Finset.mem_union.mp hu with huW | huS
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp huW
          exact ⟨algebraMap (𝓞 K) K w, (hyW w hw).symm⟩
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp huS
          exact ⟨algebraMap (𝓞 K) K (π j), (hyS j (Finset.mem_of_mem_erase hj)).symm⟩
      have h2K : (2 : K) ≠ 0 := two_ne_zero
      obtain ⟨t, ht, d, hd⟩ :=
        exists_subset_prod_of_mem_adjoin_sqrt h2K gens hgens_sq (hyS i hi) hmem
      let tS : Finset L := t.filter (fun u ↦ u ∈ (S.erase i).image yS)
      let tW : Finset L := t.filter (fun u ↦ u ∉ (S.erase i).image yS)
      have htW_sub : tW ⊆ W.image yW := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hut, hnotS⟩
        exact (Finset.mem_union.mp (ht hut)).resolve_right hnotS
      have ht_prod : ∏ u ∈ t, u = (∏ u ∈ tS, u) * (∏ u ∈ tW, u) := by
        have hdisj : Disjoint tS tW := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
        have hunion : tS ∪ tW = t := Finset.filter_union_filter_not_eq _ t
        rw [← Finset.prod_union hdisj, hunion]
      let pickS : L → α := fun u ↦
        if hu : ∃ j ∈ S.erase i, yS j = u then Classical.choose hu else i
      let pickW : L → 𝓞 K := fun u ↦
        if hu : ∃ w ∈ W, yW w = u then Classical.choose hu else 0
      let t' : Finset α := tS.image pickS
      let u' : Finset (𝓞 K) := tW.image pickW
      have ht'_sub : t' ⊆ S.erase i := by
        intro j hj
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
        have hex : ∃ k ∈ S.erase i, yS k = x :=
          Finset.mem_image.mp (Finset.mem_filter.mp hx).2
        simp only [pickS, hex, ↓reduceDIte]
        exact (Classical.choose_spec hex).1
      have hu'_sub : u' ⊆ W := by
        intro w hw
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
        have hex : ∃ w₀ ∈ W, yW w₀ = x := Finset.mem_image.mp (htW_sub hx)
        simp only [pickW, hex, ↓reduceDIte]
        exact (Classical.choose_spec hex).1
      have hprod_t' : ∏ j ∈ t', yS j = ∏ x ∈ tS, x := by
        rw [Finset.prod_image]
        · refine Finset.prod_congr rfl fun x hx ↦ ?_
          have hex : ∃ k ∈ S.erase i, yS k = x :=
            Finset.mem_image.mp (Finset.mem_filter.mp hx).2
          simp only [pickS, hex, ↓reduceDIte]
          exact (Classical.choose_spec hex).2
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 : ∃ k ∈ S.erase i, yS k = x₁ :=
            Finset.mem_image.mp (Finset.mem_filter.mp hx₁).2
          have h2 : ∃ k ∈ S.erase i, yS k = x₂ :=
            Finset.mem_image.mp (Finset.mem_filter.mp hx₂).2
          have hp1 : yS (pickS x₁) = x₁ := by
            simp only [pickS, h1, ↓reduceDIte]
            exact (Classical.choose_spec h1).2
          have hp2 : yS (pickS x₂) = x₂ := by
            simp only [pickS, h2, ↓reduceDIte]
            exact (Classical.choose_spec h2).2
          rw [← hp1, ← hp2, heq]
      have hprod_u' : ∏ w ∈ u', yW w = ∏ x ∈ tW, x := by
        rw [Finset.prod_image]
        · refine Finset.prod_congr rfl fun x hx ↦ ?_
          have hex : ∃ w₀ ∈ W, yW w₀ = x := Finset.mem_image.mp (htW_sub hx)
          simp only [pickW, hex, ↓reduceDIte]
          exact (Classical.choose_spec hex).2
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 : ∃ w₀ ∈ W, yW w₀ = x₁ := Finset.mem_image.mp (htW_sub hx₁)
          have h2 : ∃ w₀ ∈ W, yW w₀ = x₂ := Finset.mem_image.mp (htW_sub hx₂)
          have hp1 : yW (pickW x₁) = x₁ := by
            simp only [pickW, h1, ↓reduceDIte]
            exact (Classical.choose_spec h1).2
          have hp2 : yW (pickW x₂) = x₂ := by
            simp only [pickW, h2, ↓reduceDIte]
            exact (Classical.choose_spec h2).2
          rw [← hp1, ← hp2, heq]
      have hsqL : algebraMap K L (algebraMap (𝓞 K) K (π i)) =
          algebraMap K L (d ^ 2 * (∏ j ∈ t', algebraMap (𝓞 K) K (π j)) *
            (∏ w ∈ u', algebraMap (𝓞 K) K w)) := by
        rw [← hyS i hi, hd, ht_prod, ← hprod_t', ← hprod_u', mul_pow, mul_pow,
          ← Finset.prod_pow, ← Finset.prod_pow]
        have h1 : ∏ j ∈ t', yS j ^ 2 =
            algebraMap K L (∏ j ∈ t', algebraMap (𝓞 K) K (π j)) := by
          rw [map_prod]
          exact Finset.prod_congr rfl fun j hj ↦
            hyS j (Finset.mem_of_mem_erase (ht'_sub hj))
        have h2 : ∏ w ∈ u', yW w ^ 2 =
            algebraMap K L (∏ w ∈ u', algebraMap (𝓞 K) K w) := by
          rw [map_prod]
          exact Finset.prod_congr rfl fun w hw ↦ hyW w (hu'_sub hw)
        rw [h1, h2, map_mul, map_mul, map_pow]
        ring
      have hsqK : algebraMap (𝓞 K) K (π i) =
          d ^ 2 * (∏ j ∈ t', algebraMap (𝓞 K) K (π j)) *
            (∏ w ∈ u', algebraMap (𝓞 K) K w) := (algebraMap K L).injective hsqL
      have hi_not_t' : i ∉ t' := fun h ↦ (Finset.notMem_erase i S) (ht'_sub h)
      have hsq_final : IsSquare ((∏ j ∈ insert i t', algebraMap (𝓞 K) K (π j)) *
          (∏ w ∈ u', algebraMap (𝓞 K) K w)) := by
        refine ⟨d * (∏ j ∈ t', algebraMap (𝓞 K) K (π j)) *
          (∏ w ∈ u', algebraMap (𝓞 K) K w), ?_⟩
        rw [Finset.prod_insert hi_not_t', hsqK]
        ring
      have hsub_ins : insert i t' ⊆ S :=
        Finset.insert_subset hi (ht'_sub.trans (Finset.erase_subset i S))
      exact hindep (insert i t') hsub_ins u' hu'_sub ⟨i, Finset.mem_insert_self i t'⟩ hsq_final
    obtain ⟨τ, hτ_fix, hτ_neg⟩ := exists_algEquiv_neg_sqrt M (hyS i hi) hyi_not
    refine ⟨τ, fun w hw ↦ hτ_fix _ (IntermediateField.subset_adjoin K _ ?_),
      fun j hj hne ↦ hτ_fix _ (IntermediateField.subset_adjoin K _ ?_), hτ_neg⟩
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hw))
    · exact Finset.mem_coe.mpr
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, hj⟩)))
  have hσ_exists : ∀ U ⊆ S, ∃ σ : L ≃ₐ[K] L,
      (∀ w ∈ W, σ (yW w) = yW w) ∧
      (∀ i ∈ S, σ (yS i) = if i ∈ U then -yS i else yS i) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩
    | insert k U hk ih =>
      intro hUS
      have hkS : k ∈ S := hUS (Finset.mem_insert_self k U)
      obtain ⟨σ', hσ'W, hσ'S⟩ := ih ((Finset.subset_insert k U).trans hUS)
      obtain ⟨τ, hτW, hτS, hτk⟩ := hτ_exists k hkS
      refine ⟨σ'.trans τ, fun w hw ↦ ?_, fun i hi ↦ ?_⟩
      · simp only [AlgEquiv.trans_apply, hσ'W w hw, hτW w hw]
      · simp only [AlgEquiv.trans_apply, hσ'S i hi]
        by_cases hik : i = k
        · subst hik
          simp [hk, hτk]
        · by_cases hiU : i ∈ U
          · simp [hiU, map_neg, hτS i hi hik]
          · simp [hik, hiU, hτS i hi hik]
  obtain ⟨σ, hσW, hσS⟩ := hσ_exists T hTS
  have hinf := NumberField.Chebotarev.infinite_frobeniusPrimeSet K L (ConjClasses.mk σ)
  have h2_ne : (2 : 𝓞 K) ≠ 0 := two_ne_zero
  have hbad_fin : ((bad : Set (HeightOneSpectrum (𝓞 K))) ∪
      {𝔮 : HeightOneSpectrum (𝓞 K) | (2 : 𝓞 K) ∈ 𝔮.asIdeal} ∪
      (⋃ w ∈ (W : Set (𝓞 K)), {𝔮 : HeightOneSpectrum (𝓞 K) | w ∈ 𝔮.asIdeal}) ∪
      (⋃ i ∈ (S : Set α), {𝔮 : HeightOneSpectrum (𝓞 K) | π i ∈ 𝔮.asIdeal})).Finite := by
    refine (((bad.finite_toSet.union (finite_primes_containing h2_ne)).union ?_).union ?_)
    · exact W.finite_toSet.biUnion fun w hw ↦ finite_primes_containing (hW0 w hw)
    · exact S.finite_toSet.biUnion fun i hi ↦ finite_primes_containing (hπ0 i hi)
  obtain ⟨𝔮, h𝔮_frob, h𝔮_notBad⟩ := hinf.exists_notMem_finset hbad_fin.toFinset
  have h𝔮_clean : 𝔮 ∉ bad ∧ (2 : 𝓞 K) ∉ 𝔮.asIdeal ∧
      (∀ w ∈ W, w ∉ 𝔮.asIdeal) ∧ (∀ i ∈ S, π i ∉ 𝔮.asIdeal) := by
    rw [Set.Finite.mem_toFinset] at h𝔮_notBad
    refine ⟨fun h ↦ h𝔮_notBad (Or.inl (Or.inl (Or.inl h))),
      fun h ↦ h𝔮_notBad (Or.inl (Or.inl (Or.inr h))),
      fun w hw hmem ↦ h𝔮_notBad (Or.inl (Or.inr (Set.mem_biUnion hw hmem))),
      fun i hi hmem ↦ h𝔮_notBad (Or.inr (Set.mem_biUnion hi hmem))⟩
  obtain ⟨Q, hFrob⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk h𝔮_frob
  refine ⟨𝔮, h𝔮_clean.1, fun w hw ↦ ?_, fun i hi ↦ ?_⟩
  · exact (quadRes_iff_of_isArithFrobAt hFrob h𝔮_clean.2.1 (h𝔮_clean.2.2.1 w hw) (hyW w hw)).1
      (hσW w hw)
  · have hpair := quadRes_iff_of_isArithFrobAt hFrob h𝔮_clean.2.1 (h𝔮_clean.2.2.2 i hi) (hyS i hi)
    by_cases hiT : i ∈ T
    · have hσi : σ (yS i) = -yS i := by simpa [hiT] using hσS i hi
      exact ⟨fun h ↦ False.elim (hpair.2 hσi h), fun h ↦ False.elim (h hiT)⟩
    · have hσi : σ (yS i) = yS i := by simpa [hiT] using hσS i hi
      exact ⟨fun _ ↦ hiT, fun _ ↦ hpair.1 hσi⟩

end NumberField
