module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MilnorKTheory
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

import Mathlib.SetTheory.Cardinal.Finite

/-!
# Milnor's Euclidean Filtration and Tate's Decomposition of $K_2^{\mathrm{M}}(\mathbb{Q})$

Under standard Lean axioms, this module formalizes Milnor's classical Euclidean smooth-prime
filtration on $K_2^{\mathrm{M}}(\mathbb{Q})$ and deduces Tate's global odd-prime tame decomposition
(Milnor 1971, *Introduction to Algebraic K-Theory*, §11, Theorem 11.6; Tate 1976, *Invent. Math.*
36, §6):

1. **Rational prime places and $\ell$-adic Bass–Tate tame symbols**:
   height-one prime ideals $\mathfrak{p}_\ell = (\ell) \in \Sigma(\mathbb{Z})$, exhaustiveness and
   injectivity on primes, and the surjective $\mathbb{Z}$-linear tame residue maps
   $\partial_\ell : K_2^{\mathrm{M}}(\mathbb{Q}) \to
   \mathrm{Additive}((\mathbb{Z}/\ell\mathbb{Z})^\times)$ with $\partial_2 = 0$.
2. **Milnor's Euclidean filtration $L_m \le K_2^{\mathrm{M}}(\mathbb{Q})$**:
   exhaustiveness $K_2^{\mathrm{M}}(\mathbb{Q}) = \bigcup_{m \in \mathbb{N}} L_m$, dyadic collapse
   $L_0 = L_1 = L_2 = \mathbb{Z} \cdot \{-1, -1\} \simeq_{\mathbb{Z}} \mathbb{Z}/2\mathbb{Z}$ of
   cardinality $2$, composite-step invariance $L_m = L_{m - 1}$, and the prime-step Euclidean
   quotient isomorphism $L_\ell / L_{\ell - 1} \simeq_{\mathbb{Z}}
   \mathrm{Additive}((\mathbb{Z}/\ell\mathbb{Z})^\times)$.
3. **Tate's global odd-prime tame boundary**:
   surjectivity of $\partial_{\mathrm{odd}} : K_2^{\mathrm{M}}(\mathbb{Q}) \to
   \bigoplus_{\ell \text{ odd}} \mathrm{Additive}((\mathbb{Z}/\ell\mathbb{Z})^\times)$ and
   identification of $\ker(\partial_{\mathrm{odd}})$ with
   $L_2 \simeq_{\mathbb{Z}} \mathbb{Z}/2\mathbb{Z}$ of exact cardinality $2$.

## Main declarations

* `Iwasawa.RationalTameKernel.ratPlace`, `Iwasawa.RationalTameKernel.ratTameHom`,
  `Iwasawa.RationalTameKernel.smoothRatUnits`, `Iwasawa.RationalTameKernel.milnorFiltration`,
  `Iwasawa.RationalTameKernel.OddPrimes`, `Iwasawa.RationalTameKernel.oddTameBoundary`.
* `Iwasawa.RationalTameKernel.ratTameHom_surjective`,
  `Iwasawa.RationalTameKernel.milnorFiltration_two_eq_zero`,
  `Iwasawa.RationalTameKernel.milnorFiltrationTwoEquivZMod2`,
  `Iwasawa.RationalTameKernel.milnorFiltration_eq_pred_of_not_prime`,
  `Iwasawa.RationalTameKernel.milnorFiltrationQuotEquiv`,
  `Iwasawa.RationalTameKernel.oddTameBoundary_surjective`,
  `Iwasawa.RationalTameKernel.ker_oddTameBoundary_eq_milnorFiltration_two`,
  `Iwasawa.RationalTameKernel.kerOddTameBoundaryEquivZMod2`,
  `Iwasawa.RationalTameKernel.card_ker_oddTameBoundary`.
-/

public section

open Function IsDedekindDomain MilnorKTheory Submodule
open scoped DirectSum WithZero

namespace PaperLib.NumberTheory.Iwasawa.RationalTameKernel

/-! ### 1. Rational Prime Places and $\ell$-Adic Bass–Tate Tame Symbols -/

/-- The height-one prime ideal $\mathfrak{p}_\ell = (\ell) \in \Sigma(\mathbb{Z})$ attached to a
rational prime $\ell \in \mathbb{N}$. -/
@[expose]
def ratPlace (ℓ : ℕ) [Fact ℓ.Prime] : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(ℓ : ℤ)}
  isPrime := (Ideal.span_singleton_prime
    (by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero)).mpr (Nat.prime_iff_prime_int.mp Fact.out)
  ne_bot := mt Ideal.span_singleton_eq_bot.mp (by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero)

@[simp] theorem ratPlace_asIdeal (ℓ : ℕ) [Fact ℓ.Prime] :
    (ratPlace ℓ).asIdeal = Ideal.span {(ℓ : ℤ)} := rfl

/-- Injectivity of `ℓ ↦ ratPlace ℓ` on prime numbers. -/
theorem ratPlace_eq_iff {p q : ℕ} [Fact p.Prime] [Fact q.Prime] :
    ratPlace p = ratPlace q ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hspan : (Ideal.span {(p : ℤ)} : Ideal ℤ) = Ideal.span {(q : ℤ)} :=
    congrArg HeightOneSpectrum.asIdeal h
  exact Int.associated_iff_natAbs.mp (Ideal.span_singleton_eq_span_singleton.mp hspan)

/-- Exhaustiveness of `ratPlace`: every place of $\Sigma(\mathbb{Z})$ is `ratPlace ℓ`. -/
theorem exists_ratPlace_eq (v : HeightOneSpectrum ℤ) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), v = @ratPlace ℓ ‹_› := by
  let g : ℤ := Submodule.IsPrincipal.generator v.asIdeal
  have hg_prime : Prime g := Submodule.IsPrincipal.prime_generator_of_isPrime v.asIdeal v.ne_bot
  let ℓ : ℕ := g.natAbs
  have hℓ : Fact ℓ.Prime := ⟨Int.prime_iff_natAbs_prime.mp hg_prime⟩
  refine ⟨ℓ, hℓ, HeightOneSpectrum.ext ?_⟩
  change v.asIdeal = Ideal.span {(ℓ : ℤ)}
  rw [← Ideal.span_singleton_generator v.asIdeal, Ideal.span_singleton_eq_span_singleton]
  exact Int.associated_natAbs g

/-- `(ratPlace ℓ).valuationSubringAtPrime ℚ` is a localization of $\mathbb{Z}$ at $(\ell)$. -/
theorem isLocAtPrimeRatPlace (ℓ : ℕ) [Fact ℓ.Prime] :
    IsLocalization.AtPrime ((ratPlace ℓ).valuationSubringAtPrime ℚ) (ratPlace ℓ).asIdeal :=
  inferInstanceAs
    (IsLocalization (ratPlace ℓ).asIdeal.primeCompl ((ratPlace ℓ).valuationSubringAtPrime ℚ))

attribute [local instance] isLocAtPrimeRatPlace

/-- `(ratPlace ℓ).valuationSubringAtPrime ℚ` is a discrete valuation ring. -/
theorem isDVRRatPlace (ℓ : ℕ) [Fact ℓ.Prime] :
    IsDiscreteValuationRing ((ratPlace ℓ).valuationSubringAtPrime ℚ) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ (ratPlace ℓ).ne_bot
    ((ratPlace ℓ).valuationSubringAtPrime ℚ)

attribute [local instance] isDVRRatPlace

/-- Canonical ring homomorphism $\mathbb{Z}/\ell\mathbb{Z} \to
\mathrm{ResidueField}(\mathbb{Z}_{(\ell)})$. -/
@[expose]
noncomputable def zmodToRatDVRResidue (ℓ : ℕ) [Fact ℓ.Prime] :
    ZMod ℓ →+* IsLocalRing.ResidueField ((ratPlace ℓ).valuationSubringAtPrime ℚ) :=
  (Ideal.Quotient.lift (Ideal.span {(ℓ : ℤ)})
    ((IsLocalRing.residue ((ratPlace ℓ).valuationSubringAtPrime ℚ)).comp
      (algebraMap ℤ ((ratPlace ℓ).valuationSubringAtPrime ℚ)))
    fun r hr ↦ by
      simp only [RingHom.coe_comp, comp_apply, IsLocalRing.residue_eq_zero_iff]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
        ((ratPlace ℓ).valuationSubringAtPrime ℚ) (ratPlace ℓ).asIdeal r).mpr hr).comp
    (Int.quotientSpanNatEquivZMod ℓ).symm.toRingHom

/-- Bijectivity of `zmodToRatDVRResidue ℓ`. -/
theorem bijective_zmodToRatDVRResidue (ℓ : ℕ) [Fact ℓ.Prime] :
    Bijective (zmodToRatDVRResidue ℓ) := by
  refine ⟨RingHom.injective _, fun z ↦ ?_⟩
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := (ratPlace ℓ).valuationSubringAtPrime ℚ) z
  obtain ⟨⟨r, s⟩, hxs⟩ := IsLocalization.surj (ratPlace ℓ).asIdeal.primeCompl x
  have hs0 : ((s : ℤ) : ZMod ℓ) ≠ 0 := by
    intro h0
    exact s.2 (Ideal.mem_span_singleton.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0))
  refine ⟨(r : ZMod ℓ) * ((s : ℤ) : ZMod ℓ)⁻¹, ?_⟩
  have hmap_int (a : ℤ) : zmodToRatDVRResidue ℓ (a : ZMod ℓ) =
      IsLocalRing.residue ((ratPlace ℓ).valuationSubringAtPrime ℚ)
        (algebraMap ℤ ((ratPlace ℓ).valuationSubringAtPrime ℚ) a) := by
    have hq : (Int.quotientSpanNatEquivZMod ℓ).symm.toRingHom (a : ZMod ℓ) =
        Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ)}) a :=
      (Int.quotientSpanNatEquivZMod ℓ).injective
        ((RingEquiv.apply_symm_apply _ _).trans (map_intCast _ a).symm)
    rw [zmodToRatDVRResidue, RingHom.comp_apply, hq, Ideal.Quotient.lift_mk, RingHom.comp_apply]
  have hmap_s : zmodToRatDVRResidue ℓ ((s : ℤ) : ZMod ℓ) ≠ 0 :=
    (map_ne_zero_iff _ (RingHom.injective _)).mpr hs0
  have hmul : zmodToRatDVRResidue ℓ (r : ZMod ℓ) =
      IsLocalRing.residue ((ratPlace ℓ).valuationSubringAtPrime ℚ) x *
        zmodToRatDVRResidue ℓ ((s : ℤ) : ZMod ℓ) := by
    rw [hmap_int, hmap_int, ← map_mul, hxs]
  rw [map_mul, map_inv₀, hmul, mul_inv_cancel_right₀ hmap_s]

/-- Canonical ring isomorphism $\mathbb{Z}/\ell\mathbb{Z} \simeq+*
\mathrm{ResidueField}(\mathbb{Z}_{(\ell)})$. -/
@[expose]
noncomputable def zmodRatDVRResidueEquiv (ℓ : ℕ) [Fact ℓ.Prime] :
    ZMod ℓ ≃+* IsLocalRing.ResidueField ((ratPlace ℓ).valuationSubringAtPrime ℚ) :=
  RingEquiv.ofBijective (zmodToRatDVRResidue ℓ) (bijective_zmodToRatDVRResidue ℓ)

/-- Evaluation of `(zmodRatDVRResidueEquiv ℓ).symm` on the residue of an integer $r$. -/
theorem zmodRatDVRResidueEquiv_symm_residue_int (ℓ : ℕ) [Fact ℓ.Prime] (r : ℤ) :
    (zmodRatDVRResidueEquiv ℓ).symm
      (IsLocalRing.residue ((ratPlace ℓ).valuationSubringAtPrime ℚ)
        (algebraMap ℤ ((ratPlace ℓ).valuationSubringAtPrime ℚ) r)) = (r : ZMod ℓ) := by
  apply (zmodRatDVRResidueEquiv ℓ).injective
  rw [RingEquiv.apply_symm_apply]
  have hq : (Int.quotientSpanNatEquivZMod ℓ).symm.toRingHom (r : ZMod ℓ) =
      Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ)}) r :=
    (Int.quotientSpanNatEquivZMod ℓ).injective
      ((RingEquiv.apply_symm_apply _ _).trans (map_intCast _ r).symm)
  change _ = zmodToRatDVRResidue ℓ (r : ZMod ℓ)
  rw [zmodToRatDVRResidue, RingHom.comp_apply, hq, Ideal.Quotient.lift_mk, RingHom.comp_apply]

/-- Multiplicative $\ell$-adic tame residue homomorphism
$\mathrm{Multiplicative}(K_2^{\mathrm{M}}(\mathbb{Q})) \to_* (\mathbb{Z}/\ell\mathbb{Z})^\times$. -/
@[expose]
noncomputable def ratTameMulHom (ℓ : ℕ) [Fact ℓ.Prime] :
    Multiplicative (MilnorKGroup ℚ 2) →* (ZMod ℓ)ˣ :=
  (Units.mapEquiv (zmodRatDVRResidueEquiv ℓ).symm.toMulEquiv).toMonoidHom.comp
    (MilnorKTheory.tameHom ((ratPlace ℓ).valuationSubringAtPrime ℚ) ℚ)

/-- The rational $\ell$-adic tame residue homomorphism
$\partial_\ell : K_2^{\mathrm{M}}(\mathbb{Q}) \to_{\mathbb{Z}}
\mathrm{Additive}((\mathbb{Z}/\ell\mathbb{Z})^\times)$. -/
@[expose]
noncomputable def ratTameHom (ℓ : ℕ) [Fact ℓ.Prime] :
    MilnorKGroup ℚ 2 →ₗ[ℤ] Additive (ZMod ℓ)ˣ where
  toFun z := Additive.ofMul (ratTameMulHom ℓ (Multiplicative.ofAdd z))
  map_add' x y := by rw [ofAdd_add, map_mul, ofMul_mul]
  map_smul' n x := by
    change Additive.ofMul (ratTameMulHom ℓ (Multiplicative.ofAdd (n • x))) =
      n • Additive.ofMul (ratTameMulHom ℓ (Multiplicative.ofAdd x))
    cases n with
    | ofNat k =>
      have hk : (Int.ofNat k : ℤ) • x = k • x := natCast_zsmul x k
      rw [hk, ofAdd_nsmul, map_pow, ofMul_pow, Int.ofNat_eq_natCast, natCast_zsmul]
    | negSucc k =>
      have hk : Int.negSucc k • x = -((k + 1) • x) := negSucc_zsmul x k
      rw [hk, ofAdd_neg, ofAdd_nsmul, map_inv, map_pow, ofMul_inv, ofMul_pow, negSucc_zsmul]

@[simp] theorem toMul_ratTameHom_apply (ℓ : ℕ) [Fact ℓ.Prime] (z : MilnorKGroup ℚ 2) :
    Additive.toMul (ratTameHom ℓ z) = ratTameMulHom ℓ (Multiplicative.ofAdd z) := rfl

/-- **Surjectivity of $\partial_\ell$** for every prime $\ell$. -/
theorem ratTameHom_surjective (ℓ : ℕ) [Fact ℓ.Prime] : Surjective (ratTameHom ℓ) := fun y ↦ by
  obtain ⟨z, hz⟩ := MilnorKTheory.tameHom_surjective ((ratPlace ℓ).valuationSubringAtPrime ℚ) ℚ
    (Units.mapEquiv (zmodRatDVRResidueEquiv ℓ).toMulEquiv (Additive.toMul y))
  refine ⟨Multiplicative.toAdd z, Additive.toMul.injective ?_⟩
  rw [toMul_ratTameHom_apply, ofAdd_toAdd, ratTameMulHom, MonoidHom.coe_comp, comp_apply, hz,
    MulEquiv.coe_toMonoidHom]
  exact Units.ext ((zmodRatDVRResidueEquiv ℓ).symm_apply_apply _)

private theorem subsingletonUnitsZModTwo : Subsingleton (ZMod 2)ˣ :=
  ⟨fun u v ↦ Units.ext (by
    have hu := u.ne_zero; have hv := v.ne_zero; revert u v hu hv; decide)⟩

attribute [local instance] subsingletonUnitsZModTwo

/-- At $\ell = 2$, $(\mathbb{Z}/2\mathbb{Z})^\times$ is trivial, so $\partial_2 = 0$. -/
@[simp] theorem ratTameHom_two_eq_zero :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ratTameHom 2 = 0 := by
  intro _
  apply LinearMap.ext; intro _
  have : Subsingleton (Additive (ZMod 2)ˣ) := inferInstanceAs (Subsingleton (ZMod 2)ˣ)
  exact Subsingleton.elim _ _

/-- Canonical unit in $\mathbb{Q}^\times$ attached to a nonzero natural number $n$. -/
@[expose]
def ratNatUnit (n : ℕ) (hn : n ≠ 0) : ℚˣ :=
  Units.mk0 (n : ℚ) (Nat.cast_ne_zero.mpr hn)

@[simp] theorem val_ratNatUnit (n : ℕ) (hn : n ≠ 0) : (ratNatUnit n hn : ℚ) = (n : ℚ) := rfl

private lemma ratTameHom_symbol₂_of_valuation_eq_one (ℓ : ℕ) [Fact ℓ.Prime] {a b : ℚˣ}
    (ha : (ratPlace ℓ).valuation ℚ a = 1) (hb : (ratPlace ℓ).valuation ℚ b = 1) :
    ratTameHom ℓ (symbol₂ a b) = 0 := by
  let Aℓ := (ratPlace ℓ).valuationSubringAtPrime ℚ
  let ua : Aℓˣ :=
    { val := ⟨(a : ℚ), by
        change (a : ℚ) ∈ (ratPlace ℓ).valuationSubringAtPrime ℚ
        rw [(ratPlace ℓ).valuationSubringAtPrime_eq_valuationSubring]; exact ha.le⟩
      inv := ⟨(a⁻¹ : ℚˣ), by
        change ((a⁻¹ : ℚˣ) : ℚ) ∈ (ratPlace ℓ).valuationSubringAtPrime ℚ
        rw [(ratPlace ℓ).valuationSubringAtPrime_eq_valuationSubring,
          Valuation.mem_valuationSubring_iff, Units.val_inv_eq_inv_val, map_inv₀, ha, inv_one]⟩
      val_inv := Subtype.ext a.val_inv
      inv_val := Subtype.ext a.inv_val }
  let ub : Aℓˣ :=
    { val := ⟨(b : ℚ), by
        change (b : ℚ) ∈ (ratPlace ℓ).valuationSubringAtPrime ℚ
        rw [(ratPlace ℓ).valuationSubringAtPrime_eq_valuationSubring]; exact hb.le⟩
      inv := ⟨(b⁻¹ : ℚˣ), by
        change ((b⁻¹ : ℚˣ) : ℚ) ∈ (ratPlace ℓ).valuationSubringAtPrime ℚ
        rw [(ratPlace ℓ).valuationSubringAtPrime_eq_valuationSubring,
          Valuation.mem_valuationSubring_iff, Units.val_inv_eq_inv_val, map_inv₀, hb, inv_one]⟩
      val_inv := Subtype.ext b.val_inv
      inv_val := Subtype.ext b.inv_val }
  have ha' : Units.map (algebraMap Aℓ ℚ : Aℓ →* ℚ) ua = a := Units.ext rfl
  have hb' : Units.map (algebraMap Aℓ ℚ : Aℓ →* ℚ) ub = b := Units.ext rfl
  apply Additive.toMul.injective
  rw [toMul_ratTameHom_apply, toMul_zero, ratTameMulHom, MonoidHom.coe_comp, comp_apply,
    ← ha', ← hb', MilnorKTheory.tameHom_units_map, map_one]

private lemma irreducible_prime_in_ratDVR (ℓ : ℕ) [Fact ℓ.Prime] :
    Irreducible (algebraMap ℤ ((ratPlace ℓ).valuationSubringAtPrime ℚ) (ℓ : ℤ)) := by
  let Aℓ := (ratPlace ℓ).valuationSubringAtPrime ℚ
  have hℓQ : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  have hϖ : (ratPlace ℓ).intValuation (ℓ : ℤ) = WithZero.exp (-1 : ℤ) :=
    (ratPlace ℓ).intValuation_singleton (by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero) rfl
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
  apply le_antisymm
  · intro x hx
    obtain ⟨⟨r, s⟩, hxs⟩ := IsLocalization.surj (ratPlace ℓ).asIdeal.primeCompl x
    have hr_mem : r ∈ (ratPlace ℓ).asIdeal := by
      rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff Aℓ (ratPlace ℓ).asIdeal, ← hxs]
      exact Ideal.mul_mem_right _ _ hx
    rw [Ideal.mem_span_singleton]
    obtain ⟨us, hus⟩ : IsUnit (algebraMap ℤ Aℓ s) := IsLocalization.map_units Aℓ s
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr_mem
    refine ⟨algebraMap ℤ Aℓ c * ↑us⁻¹, mul_right_cancel₀ us.ne_zero ?_⟩
    rw [hus, hxs, map_mul, mul_assoc, mul_assoc, ← hus]
    change algebraMap ℤ Aℓ ℓ * algebraMap ℤ Aℓ c =
      algebraMap ℤ Aℓ ℓ * (algebraMap ℤ Aℓ c * ((↑us⁻¹ : Aℓ) * ↑us))
    rw [Units.inv_mul, mul_one]
  · rw [Ideal.span_singleton_le_iff_mem,
      IsLocalization.AtPrime.to_map_mem_maximal_iff Aℓ (ratPlace ℓ).asIdeal]
    exact Ideal.mem_span_singleton_self (ℓ : ℤ)

private lemma ratTameHom_nat_prime (ℓ : ℕ) [Fact ℓ.Prime] {a : ℕ} (ha0 : a ≠ 0)
    (ha : (a : ZMod ℓ) ≠ 0) :
    ratTameHom ℓ (symbol₂ (ratNatUnit a ha0)
      (ratNatUnit ℓ (Fact.out : ℓ.Prime).ne_zero)) =
      Additive.ofMul (Units.mk0 (a : ZMod ℓ) ha) := by
  let Aℓ := (ratPlace ℓ).valuationSubringAtPrime ℚ
  have ha_not_mem : (a : ℤ) ∉ (ratPlace ℓ).asIdeal := by
    rw [ratPlace_asIdeal, Ideal.mem_span_singleton, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_natCast]; exact ha
  obtain ⟨ur, hur⟩ : IsUnit (algebraMap ℤ Aℓ (a : ℤ)) :=
    IsLocalization.map_units Aℓ (⟨(a : ℤ), ha_not_mem⟩ : (ratPlace ℓ).asIdeal.primeCompl)
  have hur_Q : Units.map (algebraMap Aℓ ℚ : Aℓ →* ℚ) ur = ratNatUnit a ha0 :=
    Units.ext ((congrArg (algebraMap Aℓ ℚ) hur).trans (by simp))
  have hπQ : algebraMap Aℓ ℚ (algebraMap ℤ Aℓ (ℓ : ℤ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  have hπ_eq : ratNatUnit ℓ (Fact.out : ℓ.Prime).ne_zero =
      Units.mk0 (algebraMap Aℓ ℚ (algebraMap ℤ Aℓ (ℓ : ℤ))) hπQ := Units.ext (by simp)
  apply Additive.toMul.injective
  rw [toMul_ratTameHom_apply, toMul_ofMul, ratTameMulHom, MonoidHom.coe_comp, comp_apply,
    ← hur_Q, hπ_eq, MilnorKTheory.tameHom_unit_irreducible Aℓ ℚ ur (irreducible_prime_in_ratDVR ℓ)
      hπQ]
  apply Units.ext
  change (zmodRatDVRResidueEquiv ℓ).symm (IsLocalRing.residue Aℓ (ur : Aℓ)) = (a : ZMod ℓ)
  rw [hur, zmodRatDVRResidueEquiv_symm_residue_int, Int.cast_natCast]

/-! ### 2. Milnor's Euclidean Filtration $L_m \le K_2^{\mathrm{M}}(\mathbb{Q})$ -/

/-- Subgroup $U_m \le \mathbb{Q}^\times$ generated by $-1$ and all rational primes $q \le m$. -/
@[expose]
def smoothRatUnits (m : ℕ) : Subgroup ℚˣ :=
  Subgroup.closure ({(-1 : ℚˣ)} ∪
    {u : ℚˣ | ∃ (q : ℕ) (hq : q.Prime), q ≤ m ∧ u = ratNatUnit q hq.ne_zero})

/-- $-1 \in U_m$ for every $m \in \mathbb{N}$. -/
theorem neg_one_mem_smoothRatUnits (m : ℕ) : (-1 : ℚˣ) ∈ smoothRatUnits m :=
  Subgroup.subset_closure (Or.inl rfl)

private lemma prime_mem_smoothRatUnits {m q : ℕ} (hq : q.Prime) (hle : q ≤ m) :
    ratNatUnit q hq.ne_zero ∈ smoothRatUnits m :=
  Subgroup.subset_closure (Or.inr ⟨q, hq, hle, rfl⟩)

private lemma smoothRatUnits_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    smoothRatUnits m₁ ≤ smoothRatUnits m₂ :=
  Subgroup.closure_mono (Set.union_subset_union_right _ fun _ ⟨q, hq, hqm, hu⟩ ↦
    ⟨q, hq, hqm.trans h, hu⟩)

private lemma ratNatUnit_mem_smoothRatUnits {m a : ℕ} (ha0 : a ≠ 0) (hle : a ≤ m) :
    ratNatUnit a ha0 ∈ smoothRatUnits m := by
  induction a using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      rw [show ratNatUnit 1 one_ne_zero = 1 from Units.ext (by simp)]
      exact (smoothRatUnits m).one_mem
    · obtain ⟨q, hq, d, rfl⟩ := Nat.exists_prime_and_dvd hk1
      have hd0 : d ≠ 0 := fun h ↦ ha0 (by simp [h])
      have hq_le : q ≤ m := (Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero hd0)).trans hle
      have hd_lt : d < q * d := by have := hq.two_le; nlinarith [Nat.pos_of_ne_zero hd0]
      have hmul : ratNatUnit (q * d) ha0 = ratNatUnit q hq.ne_zero * ratNatUnit d hd0 :=
        Units.ext (by simp)
      rw [hmul]
      exact (smoothRatUnits m).mul_mem (prime_mem_smoothRatUnits hq hq_le)
        (ih d hd_lt hd0 (hd_lt.le.trans hle))

private lemma exists_mem_smoothRatUnits (x : ℚˣ) : ∃ m : ℕ, x ∈ smoothRatUnits m := by
  let a : ℕ := (x : ℚ).num.natAbs
  let b : ℕ := (x : ℚ).den
  have ha0 : a ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr x.ne_zero)
  have hb0 : b ≠ 0 := (x : ℚ).den_nz
  refine ⟨max a b, ?_⟩
  have ha_mem := ratNatUnit_mem_smoothRatUnits ha0 (le_max_left a b)
  have hb_mem := ratNatUnit_mem_smoothRatUnits hb0 (le_max_right a b)
  rcases Int.natAbs_eq (x : ℚ).num with hnum | hnum
  · have hx_eq : x = ratNatUnit a ha0 * (ratNatUnit b hb0)⁻¹ := by
      apply Units.ext
      change (x : ℚ) = (a : ℚ) * ((b : ℚ))⁻¹
      rw [← div_eq_mul_inv, ← (x : ℚ).num_div_den]; congr 1
      exact (congrArg (Int.cast (R := ℚ)) hnum).trans (Int.cast_natCast a)
    rw [hx_eq]
    exact (smoothRatUnits (max a b)).mul_mem ha_mem ((smoothRatUnits (max a b)).inv_mem hb_mem)
  · have hx_eq : x = (-1 : ℚˣ) * ratNatUnit a ha0 * (ratNatUnit b hb0)⁻¹ := by
      apply Units.ext
      change (x : ℚ) = (-1 : ℚ) * (a : ℚ) * ((b : ℚ))⁻¹
      rw [neg_one_mul, ← div_eq_mul_inv, ← (x : ℚ).num_div_den]; congr 1
      exact (congrArg (Int.cast (R := ℚ)) hnum).trans
        ((Int.cast_neg _).trans (congrArg Neg.neg (Int.cast_natCast a)))
    rw [hx_eq]
    exact (smoothRatUnits (max a b)).mul_mem
      ((smoothRatUnits (max a b)).mul_mem (neg_one_mem_smoothRatUnits _) ha_mem)
      ((smoothRatUnits (max a b)).inv_mem hb_mem)

/-- **Milnor's Euclidean filtration** $L_m \le K_2^{\mathrm{M}}(\mathbb{Q})$. -/
@[expose]
noncomputable def milnorFiltration (m : ℕ) : Submodule ℤ (MilnorKGroup ℚ 2) :=
  Submodule.span ℤ
    {z : MilnorKGroup ℚ 2 | ∃ u ∈ smoothRatUnits m, ∃ v ∈ smoothRatUnits m, z = symbol₂ u v}

/-- Monotonicity of Milnor's filtration: $m_1 \le m_2 \implies L_{m_1} \le L_{m_2}$. -/
theorem milnorFiltration_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    milnorFiltration m₁ ≤ milnorFiltration m₂ :=
  Submodule.span_mono fun _ ⟨u, hu, v, hv, hz⟩ ↦
    ⟨u, smoothRatUnits_mono h hu, v, smoothRatUnits_mono h hv, hz⟩

/-- Generators $\{u, v\}$ with $u, v \in U_m$ belong to $L_m$. -/
theorem symbol₂_mem_milnorFiltration {m : ℕ} {u v : ℚˣ}
    (hu : u ∈ smoothRatUnits m) (hv : v ∈ smoothRatUnits m) :
    symbol₂ u v ∈ milnorFiltration m :=
  Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

/-- **Exhaustiveness of Milnor's filtration**: $K_2^{\mathrm{M}}(\mathbb{Q}) =
\bigcup_{m \in \mathbb{N}} L_m$. -/
theorem exists_mem_milnorFiltration (z : MilnorKGroup ℚ 2) :
    ∃ m : ℕ, z ∈ milnorFiltration m := by
  have htop : z ∈ AddSubgroup.closure (Set.range fun p : ℚˣ × ℚˣ ↦ symbol₂ p.1 p.2) := by
    rw [MilnorKTheory.span_symbol₂_eq_top]; trivial
  induction htop using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨⟨u, v⟩, rfl⟩ := hy
    obtain ⟨m₁, hu⟩ := exists_mem_smoothRatUnits u
    obtain ⟨m₂, hv⟩ := exists_mem_smoothRatUnits v
    exact ⟨max m₁ m₂, symbol₂_mem_milnorFiltration
      (smoothRatUnits_mono (le_max_left m₁ m₂) hu) (smoothRatUnits_mono (le_max_right m₁ m₂) hv)⟩
  | zero => exact ⟨0, (milnorFiltration 0).zero_mem⟩
  | add _ _ _ _ ihx ihy =>
    obtain ⟨m₁, hx⟩ := ihx; obtain ⟨m₂, hy⟩ := ihy
    exact ⟨max m₁ m₂, (milnorFiltration (max m₁ m₂)).add_mem
      (milnorFiltration_mono (le_max_left m₁ m₂) hx)
      (milnorFiltration_mono (le_max_right m₁ m₂) hy)⟩
  | neg _ _ ih => obtain ⟨m, hx⟩ := ih; exact ⟨m, (milnorFiltration m).neg_mem hx⟩

/-- Steinberg vanishing $\{2, -1\} = 0$ in $K_2^{\mathrm{M}}(\mathbb{Q})$. -/
@[simp] theorem symbol₂_two_neg_one_rat : symbol₂ (ratNatUnit 2 two_ne_zero) (-1 : ℚˣ) = 0 :=
  MilnorKTheory.symbol₂_eq_zero_of_add_eq_one (by norm_num [val_ratNatUnit])

/-- Diagonal vanishing $\{2, 2\} = 0$ in $K_2^{\mathrm{M}}(\mathbb{Q})$. -/
@[simp] theorem symbol₂_two_two_rat :
    symbol₂ (ratNatUnit 2 two_ne_zero) (ratNatUnit 2 two_ne_zero) = 0 := by
  rw [MilnorKTheory.symbol₂_self_eq_neg_one, symbol₂_two_neg_one_rat]

private lemma bilat_closure_le {G : Type*} [CommGroup G] {S : Set G} (P : G → G → Prop)
    (hone_l : ∀ y, P 1 y) (hmul_l : ∀ x₁ x₂ y, P x₁ y → P x₂ y → P (x₁ * x₂) y)
    (hinv_l : ∀ x y, P x y → P x⁻¹ y)
    (hone_r : ∀ x, P x 1) (hmul_r : ∀ x y₁ y₂, P x y₁ → P x y₂ → P x (y₁ * y₂))
    (hinv_r : ∀ x y, P x y → P x y⁻¹) (hgen : ∀ x ∈ S, ∀ y ∈ S, P x y) :
    ∀ x ∈ Subgroup.closure S, ∀ y ∈ Subgroup.closure S, P x y := by
  have hstep1 : ∀ y ∈ S, ∀ x ∈ Subgroup.closure S, P x y := fun y hy ↦ by
    let H : Subgroup G :=
      { carrier := {x | P x y}
        mul_mem' := fun hx₁ hx₂ ↦ hmul_l _ _ y hx₁ hx₂
        one_mem' := hone_l y
        inv_mem' := fun hx ↦ hinv_l _ y hx }
    intro x hx
    exact (Subgroup.closure_le (K := H)).mpr (fun w hw ↦ hgen w hw y hy) hx
  intro x hx
  let K : Subgroup G :=
    { carrier := {y | P x y}
      mul_mem' := fun hy₁ hy₂ ↦ hmul_r x _ _ hy₁ hy₂
      one_mem' := hone_r x
      inv_mem' := fun hy ↦ hinv_r x _ hy }
  intro y hy
  exact (Subgroup.closure_le (K := K)).mpr (fun w hw ↦ hstep1 w hw x hx) hy

/-- **Base filtration collapse**: $L_0 = L_1 = L_2 = \mathbb{Z} \cdot \{-1, -1\}$. -/
theorem milnorFiltration_two_eq_zero :
    milnorFiltration 0 = Submodule.span ℤ {symbol₂ (-1 : ℚˣ) (-1 : ℚˣ)} ∧
    milnorFiltration 1 = Submodule.span ℤ {symbol₂ (-1 : ℚˣ) (-1 : ℚˣ)} ∧
    milnorFiltration 2 = Submodule.span ℤ {symbol₂ (-1 : ℚˣ) (-1 : ℚˣ)} := by
  let S₀ : Submodule ℤ (MilnorKGroup ℚ 2) := Submodule.span ℤ {symbol₂ (-1 : ℚˣ) (-1 : ℚˣ)}
  have h0_ge : S₀ ≤ milnorFiltration 0 := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact symbol₂_mem_milnorFiltration (neg_one_mem_smoothRatUnits 0)
      (neg_one_mem_smoothRatUnits 0)
  have h2_le : milnorFiltration 2 ≤ S₀ := by
    rw [milnorFiltration, Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    refine bilat_closure_le (fun x y ↦ symbol₂ x y ∈ S₀)
      (fun y ↦ by rw [symbol₂_one_left]; exact S₀.zero_mem)
      (fun x₁ x₂ y h₁ h₂ ↦ by rw [symbol₂_mul_left]; exact S₀.add_mem h₁ h₂)
      (fun x y hx ↦ by rw [symbol₂_inv_left]; exact S₀.neg_mem hx)
      (fun x ↦ by rw [symbol₂_one_right]; exact S₀.zero_mem)
      (fun x y₁ y₂ h₁ h₂ ↦ by rw [symbol₂_mul_right]; exact S₀.add_mem h₁ h₂)
      (fun x y hy ↦ by rw [symbol₂_inv_right]; exact S₀.neg_mem hy) ?_ u hu v hv
    rintro x (rfl | ⟨q, hq, hq2, rfl⟩) y (rfl | ⟨r, hr, hr2, rfl⟩)
    · exact Submodule.subset_span rfl
    · obtain rfl : r = 2 := le_antisymm hr2 hr.two_le
      rw [MilnorKTheory.symbol₂_symm, symbol₂_two_neg_one_rat, neg_zero]; exact S₀.zero_mem
    · obtain rfl : q = 2 := le_antisymm hq2 hq.two_le
      rw [symbol₂_two_neg_one_rat]; exact S₀.zero_mem
    · obtain rfl : q = 2 := le_antisymm hq2 hq.two_le
      obtain rfl : r = 2 := le_antisymm hr2 hr.two_le
      rw [symbol₂_two_two_rat]; exact S₀.zero_mem
  have h01 := milnorFiltration_mono (m₁ := 0) (m₂ := 1) (by omega)
  have h12 := milnorFiltration_mono (m₁ := 1) (m₂ := 2) (by omega)
  exact ⟨le_antisymm (h01.trans (h12.trans h2_le)) h0_ge,
    le_antisymm (h12.trans h2_le) (h0_ge.trans h01),
    le_antisymm h2_le (h0_ge.trans (h01.trans h12))⟩

/-- Canonical $\mathbb{Z}$-linear map $\mathbb{Z}/2\mathbb{Z} \to_{\mathbb{Z}} L_2$ sending
$1 \mapsto \{-1, -1\}$. -/
@[expose]
noncomputable def milnorFiltrationTwoMap : ZMod 2 →ₗ[ℤ] milnorFiltration 2 :=
  let c₀ : milnorFiltration 2 := ⟨symbol₂ (-1 : ℚˣ) (-1 : ℚˣ),
    symbol₂_mem_milnorFiltration (neg_one_mem_smoothRatUnits 2) (neg_one_mem_smoothRatUnits 2)⟩
  (Submodule.liftQ (Ideal.span {(2 : ℤ)})
    (LinearMap.toSpanSingleton ℤ (milnorFiltration 2) c₀)
    fun k hk ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hk
      change (2 * c) • c₀ = 0
      have h2 : (2 : ℤ) • c₀ = 0 := Subtype.ext (MilnorKTheory.two_zsmul_symbol₂_self (-1 : ℚˣ))
      rw [mul_comm, mul_smul, h2, smul_zero]).comp
    (Int.quotientSpanNatEquivZMod 2).symm.toIntLinearEquiv.toLinearMap

/-- Bijectivity of `milnorFiltrationTwoMap`. -/
theorem bijective_milnorFiltrationTwoMap : Bijective milnorFiltrationTwoMap := by
  refine ⟨(LinearMap.ker_eq_bot).mp (eq_bot_iff.mpr fun x hx ↦ ?_), fun z ↦ ?_⟩
  · have hx01 : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
    rcases hx01 x with rfl | rfl
    · rfl
    · exfalso
      have hq : (Int.quotientSpanNatEquivZMod 2).symm.toIntLinearEquiv.toLinearMap 1 =
          Submodule.Quotient.mk (p := Ideal.span {(2 : ℤ)}) (1 : ℤ) :=
        (Int.quotientSpanNatEquivZMod 2).injective
          ((RingEquiv.apply_symm_apply _ _).trans (map_one _).symm)
      have hval : (milnorFiltrationTwoMap 1 : MilnorKGroup ℚ 2) = symbol₂ (-1 : ℚˣ) (-1 : ℚˣ) := by
        rw [milnorFiltrationTwoMap, LinearMap.comp_apply, hq, Submodule.liftQ_apply,
          LinearMap.toSpanSingleton_apply, one_smul]
      have h0 : (milnorFiltrationTwoMap 1 : MilnorKGroup ℚ 2) = 0 := congrArg Subtype.val hx
      exact MilnorKTheory.symbol₂_neg_one_ne_zero_rat (hval.symm.trans h0)
  · have hz_mem : z.1 ∈ Submodule.span ℤ {symbol₂ (-1 : ℚˣ) (-1 : ℚˣ)} := by
      rw [← milnorFiltration_two_eq_zero.2.2]; exact z.2
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hz_mem
    refine ⟨(k : ZMod 2), Subtype.ext ?_⟩
    have hq : (Int.quotientSpanNatEquivZMod 2).symm.toIntLinearEquiv.toLinearMap (k : ZMod 2) =
        Submodule.Quotient.mk (p := Ideal.span {(2 : ℤ)}) k :=
      (Int.quotientSpanNatEquivZMod 2).injective
        ((RingEquiv.apply_symm_apply _ _).trans (map_intCast _ k).symm)
    rw [milnorFiltrationTwoMap, LinearMap.comp_apply, hq, Submodule.liftQ_apply,
      LinearMap.toSpanSingleton_apply, SetLike.val_smul]
    exact hk

/-- **Canonical $\mathbb{Z}$-linear isomorphism
$\mathbb{Z}/2\mathbb{Z} \simeq_{\mathbb{Z}} L_2$**. -/
@[expose]
noncomputable def milnorFiltrationTwoEquivZMod2 : ZMod 2 ≃ₗ[ℤ] milnorFiltration 2 :=
  LinearEquiv.ofBijective milnorFiltrationTwoMap bijective_milnorFiltrationTwoMap

/-- Exact cardinality $\lvert L_2 \rvert = 2$. -/
theorem card_milnorFiltration_two : Nat.card ↥(milnorFiltration 2) = 2 := by
  rw [Nat.card_congr milnorFiltrationTwoEquivZMod2.toEquiv.symm, Nat.card_zmod]

/-- **Composite-step invariance**: if $m \ge 1$ is not prime, then $L_m = L_{m - 1}$. -/
theorem milnorFiltration_eq_pred_of_not_prime {m : ℕ} (hm : 1 ≤ m) (hnp : ¬ m.Prime) :
    milnorFiltration m = milnorFiltration (m - 1) := by
  have hU : smoothRatUnits m = smoothRatUnits (m - 1) := by
    apply le_antisymm _ (smoothRatUnits_mono (Nat.sub_le m 1))
    rw [smoothRatUnits, Subgroup.closure_le]
    rintro u (rfl | ⟨q, hq, hqm, rfl⟩)
    · exact neg_one_mem_smoothRatUnits _
    · have hq_ne : q ≠ m := fun h ↦ hnp (h ▸ hq)
      exact prime_mem_smoothRatUnits hq (by omega)
  simp [milnorFiltration, hU]

/-- Vanishing of $\partial_\ell$ on $L_{\ell - 1}$ for every prime $\ell$. -/
theorem ratTameHom_eq_zero_of_mem_milnorFiltration_pred (ℓ : ℕ) [Fact ℓ.Prime]
    {z : MilnorKGroup ℚ 2} (hz : z ∈ milnorFiltration (ℓ - 1)) : ratTameHom ℓ z = 0 := by
  have hle : milnorFiltration (ℓ - 1) ≤ LinearMap.ker (ratTameHom ℓ) := by
    rw [milnorFiltration, Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    have hval : ∀ w ∈ smoothRatUnits (ℓ - 1), (ratPlace ℓ).valuation ℚ w = 1 := by
      let H : Subgroup ℚˣ :=
        { carrier := {w | (ratPlace ℓ).valuation ℚ w = 1}
          mul_mem' := fun {a b} ha hb ↦ by
            change (ratPlace ℓ).valuation ℚ ((a : ℚ) * b) = 1
            rw [map_mul, ha, hb, one_mul]
          one_mem' := by simp
          inv_mem' := fun {a} ha ↦ by
            change (ratPlace ℓ).valuation ℚ ((a⁻¹ : ℚˣ) : ℚ) = 1
            rw [Units.val_inv_eq_inv_val, map_inv₀, ha, inv_one] }
      refine Subgroup.closure_le (K := H).mpr ?_
      rintro w (rfl | ⟨q, hq, hq_le, rfl⟩)
      · change (ratPlace ℓ).valuation ℚ (algebraMap ℤ ℚ (-1 : ℤ)) = 1
        rw [(ratPlace ℓ).valuation_eq_one_iff_notMem]
        exact fun hm ↦ (ratPlace ℓ).isPrime.ne_top
          (Ideal.eq_top_of_isUnit_mem _ hm isUnit_one.neg)
      · change (ratPlace ℓ).valuation ℚ (algebraMap ℤ ℚ (q : ℤ)) = 1
        rw [(ratPlace ℓ).valuation_eq_one_iff_notMem, ratPlace_asIdeal, Ideal.mem_span_singleton,
          Int.natCast_dvd_natCast]
        have := (Fact.out : ℓ.Prime).two_le
        exact fun hdvd ↦ by have := Nat.le_of_dvd hq.pos hdvd; omega
    exact ratTameHom_symbol₂_of_valuation_eq_one ℓ (hval u hu) (hval v hv)
  exact hle hz

/-- Descended prime-step tame map $\overline{\partial}_\ell : L_\ell / L_{\ell - 1} \to_{\mathbb{Z}}
\mathrm{Additive}((\mathbb{Z}/\ell\mathbb{Z})^\times)$. -/
@[expose]
noncomputable def milnorFiltrationStepMap (ℓ : ℕ) [Fact ℓ.Prime] :
    (milnorFiltration ℓ ⧸
      (milnorFiltration (ℓ - 1)).comap (milnorFiltration ℓ).subtype) →ₗ[ℤ]
      Additive (ZMod ℓ)ˣ :=
  Submodule.liftQ _ ((ratTameHom ℓ).comp (milnorFiltration ℓ).subtype) fun _ hz ↦
    ratTameHom_eq_zero_of_mem_milnorFiltration_pred ℓ hz

private lemma symbol₂_pred_prime_eq_neg_one (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    symbol₂ (ratNatUnit (ℓ - 1) (by omega)) (ratNatUnit ℓ (by omega)) =
      symbol₂ (-1 : ℚˣ) (ratNatUnit ℓ (by omega)) := by
  let u₁ : ℚˣ := (ratNatUnit ℓ (by omega))⁻¹
  let u₂ : ℚˣ := ratNatUnit (ℓ - 1) (by omega) * (ratNatUnit ℓ (by omega))⁻¹
  have hadd : (u₁ : ℚ) + (u₂ : ℚ) = 1 := by
    simp only [u₁, u₂, Units.val_mul, Units.val_inv_eq_inv_val, val_ratNatUnit]
    have hℓ0 : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub (by omega)]; field_simp; ring
  have hst := MilnorKTheory.symbol₂_eq_zero_of_add_eq_one hadd
  simp only [u₁, u₂, symbol₂_mul_right, symbol₂_inv_left, symbol₂_inv_right, neg_neg,
    MilnorKTheory.symbol₂_symm (ratNatUnit ℓ _) (ratNatUnit (ℓ - 1) _),
    MilnorKTheory.symbol₂_self_eq_neg_one (ratNatUnit ℓ _),
    MilnorKTheory.symbol₂_symm (ratNatUnit ℓ _) (-1 : ℚˣ)] at hst
  exact eq_of_sub_eq_zero (by abel_nf at hst ⊢; exact hst)

private noncomputable def psiGlobalFun (ℓ : ℕ) [Fact ℓ.Prime] (x : Additive (ZMod ℓ)ˣ) :
    MilnorKGroup ℚ 2 ⧸ milnorFiltration (ℓ - 1) :=
  have : Fact (1 < ℓ) := ⟨(Fact.out : ℓ.Prime).one_lt⟩
  let α : (ZMod ℓ)ˣ := Additive.toMul x
  have ha0 : (α : ZMod ℓ).val ≠ 0 := fun h ↦ α.ne_zero ((ZMod.val_eq_zero _).mp h)
  Submodule.Quotient.mk (symbol₂ (ratNatUnit (α : ZMod ℓ).val ha0)
    (ratNatUnit ℓ (Fact.out : ℓ.Prime).ne_zero))

private lemma psiGlobalFun_add (ℓ : ℕ) [Fact ℓ.Prime] (x y : Additive (ZMod ℓ)ˣ) :
    psiGlobalFun ℓ (x + y) = psiGlobalFun ℓ x + psiGlobalFun ℓ y := by
  have : Fact (1 < ℓ) := ⟨(Fact.out : ℓ.Prime).one_lt⟩
  let α : (ZMod ℓ)ˣ := Additive.toMul x
  let β : (ZMod ℓ)ˣ := Additive.toMul y
  let a : ℕ := (α : ZMod ℓ).val; let b : ℕ := (β : ZMod ℓ).val
  let r : ℕ := ((α * β : (ZMod ℓ)ˣ) : ZMod ℓ).val; let q : ℕ := (a * b) / ℓ
  have ha0 : a ≠ 0 := fun h ↦ α.ne_zero ((ZMod.val_eq_zero _).mp h)
  have hb0 : b ≠ 0 := fun h ↦ β.ne_zero ((ZMod.val_eq_zero _).mp h)
  have hr0 : r ≠ 0 := fun h ↦ (α * β).ne_zero ((ZMod.val_eq_zero _).mp h)
  have ha_lt : a < ℓ := ZMod.val_lt _; have hb_lt : b < ℓ := ZMod.val_lt _
  have hr_lt : r < ℓ := ZMod.val_lt _
  have hr_mod : r = (a * b) % ℓ := ZMod.val_mul (α : ZMod ℓ) (β : ZMod ℓ)
  have hdiv : ℓ * q + r = a * b := hr_mod ▸ Nat.div_add_mod (a * b) ℓ
  have hq_lt : q < ℓ := Nat.div_lt_of_lt_mul (by nlinarith)
  change psiGlobalFun ℓ (Additive.ofMul (α * β)) =
    psiGlobalFun ℓ (Additive.ofMul α) + psiGlobalFun ℓ (Additive.ofMul β)
  simp only [psiGlobalFun, toMul_ofMul, ← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
  by_cases hq0 : q = 0
  · have hab : r = a * b := by rw [← hdiv, hq0, mul_zero, zero_add]
    have hu_eq : ratNatUnit r hr0 = ratNatUnit a ha0 * ratNatUnit b hb0 := Units.ext (by simp [hab])
    rw [hu_eq, symbol₂_mul_left, sub_self]; exact (milnorFiltration (ℓ - 1)).zero_mem
  · let u_ab : ℚˣ := ratNatUnit a ha0 * ratNatUnit b hb0
    let u₁ : ℚˣ := (ratNatUnit q hq0 * u_ab⁻¹) * ratNatUnit ℓ (Fact.out : ℓ.Prime).ne_zero
    let u₂ : ℚˣ := ratNatUnit r hr0 * u_ab⁻¹
    have hadd : (u₁ : ℚ) + (u₂ : ℚ) = 1 := by
      simp only [u₁, u₂, u_ab, Units.val_mul, Units.val_inv_eq_inv_val, val_ratNatUnit]
      have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha0
      have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
      have hdivQ : (ℓ : ℚ) * (q : ℚ) + (r : ℚ) = (a : ℚ) * (b : ℚ) := by exact_mod_cast hdiv
      field_simp; linarith
    have hst := MilnorKTheory.symbol₂_eq_zero_of_add_eq_one hadd
    rw [symbol₂_mul_left] at hst
    have hq_le : q ≤ ℓ - 1 := Nat.le_sub_one_of_lt hq_lt
    have huab_u : u_ab ∈ smoothRatUnits (ℓ - 1) := (smoothRatUnits (ℓ - 1)).mul_mem
      (ratNatUnit_mem_smoothRatUnits ha0 (by omega))
      (ratNatUnit_mem_smoothRatUnits hb0 (by omega))
    have hmem_L : symbol₂ (ratNatUnit q hq0 * u_ab⁻¹) u₂ ∈ milnorFiltration (ℓ - 1) :=
      symbol₂_mem_milnorFiltration
        ((smoothRatUnits (ℓ - 1)).mul_mem (ratNatUnit_mem_smoothRatUnits hq0 hq_le)
          ((smoothRatUnits (ℓ - 1)).inv_mem huab_u))
        ((smoothRatUnits (ℓ - 1)).mul_mem (ratNatUnit_mem_smoothRatUnits hr0 (by omega))
          ((smoothRatUnits (ℓ - 1)).inv_mem huab_u))
    have hℓ0 : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero
    have hexp : symbol₂ (ratNatUnit ℓ hℓ0) u₂ =
        -(symbol₂ (ratNatUnit r hr0) (ratNatUnit ℓ hℓ0) -
          (symbol₂ (ratNatUnit a ha0) (ratNatUnit ℓ hℓ0) +
            symbol₂ (ratNatUnit b hb0) (ratNatUnit ℓ hℓ0))) := by
      rw [MilnorKTheory.symbol₂_symm]
      simp only [u₂, u_ab, symbol₂_mul_left, symbol₂_inv_left]
      abel
    rw [hexp] at hst
    have heq_sub : symbol₂ (ratNatUnit r hr0) (ratNatUnit ℓ hℓ0) -
        (symbol₂ (ratNatUnit a ha0) (ratNatUnit ℓ hℓ0) +
          symbol₂ (ratNatUnit b hb0) (ratNatUnit ℓ hℓ0)) =
        symbol₂ (ratNatUnit q hq0 * u_ab⁻¹) u₂ := (add_neg_eq_zero.mp hst).symm
    rwa [heq_sub]

/-- Bijectivity of `milnorFiltrationStepMap ℓ` for every prime $\ell$. -/
theorem bijective_milnorFiltrationStepMap (ℓ : ℕ) [Fact ℓ.Prime] :
    Bijective (milnorFiltrationStepMap ℓ) := by
  have : Fact (1 < ℓ) := ⟨(Fact.out : ℓ.Prime).one_lt⟩
  let pUnit : ℚˣ := ratNatUnit ℓ (Fact.out : ℓ.Prime).ne_zero
  refine ⟨(LinearMap.ker_eq_bot).mp (eq_bot_iff.mpr fun q₀ hq₀ ↦ ?_), fun x ↦ ?_⟩
  · let ψ : Additive (ZMod ℓ)ˣ →ₗ[ℤ] MilnorKGroup ℚ 2 ⧸ milnorFiltration (ℓ - 1) :=
      (AddMonoidHom.mk' (psiGlobalFun ℓ) (psiGlobalFun_add ℓ)).toIntLinearMap
    have hpsi_unit : ∀ u ∈ smoothRatUnits (ℓ - 1),
        ψ (ratTameHom ℓ (symbol₂ u pUnit)) = Submodule.Quotient.mk (symbol₂ u pUnit) := by
      let H : Subgroup ℚˣ :=
        { carrier := {u | ψ (ratTameHom ℓ (symbol₂ u pUnit)) =
              Submodule.Quotient.mk (symbol₂ u pUnit)}
          mul_mem' := fun {a b} ha hb ↦ by
            change ψ (ratTameHom ℓ (symbol₂ (a * b) pUnit)) =
              Submodule.Quotient.mk (symbol₂ (a * b) pUnit)
            rw [symbol₂_mul_left, map_add, map_add, Submodule.Quotient.mk_add, ha, hb]
          one_mem' := by
            change ψ (ratTameHom ℓ (symbol₂ 1 pUnit)) = Submodule.Quotient.mk (symbol₂ 1 pUnit)
            simp
          inv_mem' := fun {a} ha ↦ by
            change ψ (ratTameHom ℓ (symbol₂ a⁻¹ pUnit)) = Submodule.Quotient.mk (symbol₂ a⁻¹ pUnit)
            rw [symbol₂_inv_left, map_neg, map_neg, Submodule.Quotient.mk_neg, ha] }
      refine Subgroup.closure_le (K := H).mpr ?_
      rintro u (rfl | ⟨q, hq, hq_le, rfl⟩)
      · change ψ (ratTameHom ℓ (symbol₂ (-1) pUnit)) = Submodule.Quotient.mk (symbol₂ (-1) pUnit)
        by_cases hℓ2 : ℓ = 2
        · subst hℓ2
          rw [ratTameHom_two_eq_zero, LinearMap.zero_apply, map_zero, MilnorKTheory.symbol₂_symm,
            symbol₂_two_neg_one_rat, neg_zero, Submodule.Quotient.mk_zero]
        · have hℓ_gt2 : 2 < ℓ := lt_of_le_of_ne (Fact.out : ℓ.Prime).two_le (Ne.symm hℓ2)
          have hcast : (((ℓ - 1 : ℕ) : ZMod ℓ)) = -1 := by
            rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
          have hne : (((ℓ - 1 : ℕ) : ZMod ℓ)) ≠ 0 := hcast ▸ (-1 : (ZMod ℓ)ˣ).ne_zero
          rw [show pUnit = ratNatUnit ℓ (by omega) from rfl,
            ← symbol₂_pred_prime_eq_neg_one ℓ (by omega), ratTameHom_nat_prime ℓ (by omega) hne]
          change psiGlobalFun ℓ (Additive.ofMul (Units.mk0 _ hne)) = _
          simp only [psiGlobalFun, toMul_ofMul]
          have hval : ((Units.mk0 (((ℓ - 1 : ℕ) : ZMod ℓ)) hne : (ZMod ℓ)ˣ) : ZMod ℓ).val =
              ℓ - 1 := ZMod.val_natCast_of_lt (by omega)
          have hu_eq : ratNatUnit (((Units.mk0 _ hne : (ZMod ℓ)ˣ) : ZMod ℓ).val)
              (by rw [hval]; omega) = ratNatUnit (ℓ - 1) (by omega) :=
            Units.ext (by rw [val_ratNatUnit, val_ratNatUnit, hval])
          rw [hu_eq]
      · change ψ (ratTameHom ℓ (symbol₂ (ratNatUnit q hq.ne_zero) pUnit)) = _
        have hq_lt : q < ℓ := by have := (Fact.out : ℓ.Prime).two_le; omega
        have hq_ne : (q : ZMod ℓ) ≠ 0 := fun h0 ↦ by
          have hdvd : ℓ ∣ q := Int.natCast_dvd_natCast.mp
            ((ZMod.intCast_zmod_eq_zero_iff_dvd (q : ℤ) ℓ).mp (by simpa using h0))
          exact Nat.not_le.mpr hq_lt (Nat.le_of_dvd hq.pos hdvd)
        rw [ratTameHom_nat_prime ℓ hq.ne_zero hq_ne]
        change psiGlobalFun ℓ (Additive.ofMul (Units.mk0 (q : ZMod ℓ) hq_ne)) = _
        simp only [psiGlobalFun, toMul_ofMul]
        have hval : ((Units.mk0 (q : ZMod ℓ) hq_ne : (ZMod ℓ)ˣ) : ZMod ℓ).val = q :=
          ZMod.val_natCast_of_lt hq_lt
        have hu_eq : ratNatUnit (((Units.mk0 (q : ZMod ℓ) hq_ne : (ZMod ℓ)ˣ) : ZMod ℓ).val)
            (by rw [hval]; exact hq.ne_zero) = ratNatUnit q hq.ne_zero :=
          Units.ext (by rw [val_ratNatUnit, val_ratNatUnit, hval])
        rw [hu_eq]
    have hU_eq : smoothRatUnits ℓ =
        Subgroup.closure ((smoothRatUnits (ℓ - 1) : Set ℚˣ) ∪ {pUnit}) := by
      apply le_antisymm
      · rw [smoothRatUnits, Subgroup.closure_le]
        rintro w (rfl | ⟨q, hq, hq_le, rfl⟩)
        · exact Subgroup.subset_closure (Or.inl (neg_one_mem_smoothRatUnits _))
        · rcases lt_or_eq_of_le hq_le with hq_lt | rfl
          · exact Subgroup.subset_closure (Or.inl (prime_mem_smoothRatUnits hq (by omega)))
          · exact Subgroup.subset_closure (Or.inr rfl)
      · rw [Subgroup.closure_le]
        rintro w (hw | rfl)
        · exact smoothRatUnits_mono (Nat.sub_le ℓ 1) hw
        · exact prime_mem_smoothRatUnits Fact.out le_rfl
    have hpsi_all : ∀ z ∈ milnorFiltration ℓ,
        ψ (ratTameHom ℓ z) = Submodule.Quotient.mk z := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨u, hu, v, hv, rfl⟩ := hw
        rw [hU_eq] at hu hv
        refine bilat_closure_le
          (fun x y ↦ ψ (ratTameHom ℓ (symbol₂ x y)) = Submodule.Quotient.mk (symbol₂ x y))
          (fun y ↦ by simp) (fun x₁ x₂ y h₁ h₂ ↦ by simp [symbol₂_mul_left, h₁, h₂])
          (fun x y hx ↦ by simp [symbol₂_inv_left, hx])
          (fun x ↦ by simp) (fun x y₁ y₂ h₁ h₂ ↦ by simp [symbol₂_mul_right, h₁, h₂])
          (fun x y hy ↦ by simp [symbol₂_inv_right, hy]) ?_ u hu v hv
        rintro x (hx | rfl) y (hy | rfl)
        · have h0 := symbol₂_mem_milnorFiltration hx hy
          rw [ratTameHom_eq_zero_of_mem_milnorFiltration_pred ℓ h0, map_zero,
            (Submodule.Quotient.mk_eq_zero _).mpr h0]
        · exact hpsi_unit x hx
        · rw [MilnorKTheory.symbol₂_symm, map_neg, map_neg, Submodule.Quotient.mk_neg,
            hpsi_unit y hy]
        · rw [MilnorKTheory.symbol₂_self_eq_neg_one, MilnorKTheory.symbol₂_symm, map_neg, map_neg,
            Submodule.Quotient.mk_neg, hpsi_unit (-1) (neg_one_mem_smoothRatUnits _)]
      | zero => simp
      | add _ _ _ _ iha ihb => simp [iha, ihb]
      | smul _ _ _ iha => simp [iha]
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
    have h0 : ratTameHom ℓ z = 0 := hq₀
    have hmk0 : (Submodule.Quotient.mk z : MilnorKGroup ℚ 2 ⧸ milnorFiltration (ℓ - 1)) = 0 := by
      rw [← hpsi_all z hz, h0, map_zero]
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact (Submodule.Quotient.mk_eq_zero _).mp hmk0
  · let α : (ZMod ℓ)ˣ := Additive.toMul x
    have ha0 : (α : ZMod ℓ).val ≠ 0 := fun h ↦ α.ne_zero ((ZMod.val_eq_zero _).mp h)
    have ha_lt : (α : ZMod ℓ).val ≤ ℓ - 1 := Nat.le_sub_one_of_lt (ZMod.val_lt _)
    have ha_cast : (((α : ZMod ℓ).val : ℕ) : ZMod ℓ) = (α : ZMod ℓ) := ZMod.natCast_zmod_val _
    have ha_ne : (((α : ZMod ℓ).val : ℕ) : ZMod ℓ) ≠ 0 := ha_cast.symm ▸ α.ne_zero
    refine ⟨Submodule.Quotient.mk ⟨symbol₂ (ratNatUnit (α : ZMod ℓ).val ha0) pUnit,
      symbol₂_mem_milnorFiltration
        (smoothRatUnits_mono (Nat.sub_le ℓ 1) (ratNatUnit_mem_smoothRatUnits ha0 ha_lt))
        (prime_mem_smoothRatUnits Fact.out le_rfl)⟩, ?_⟩
    change ratTameHom ℓ (symbol₂ _ _) = x
    rw [ratTameHom_nat_prime ℓ ha0 ha_ne]
    rw [show Units.mk0 (((α : ZMod ℓ).val : ℕ) : ZMod ℓ) ha_ne = α from Units.ext ha_cast,
      ofMul_toMul]

/-- **Prime-step Euclidean quotient isomorphism (Milnor 1971, Theorem 11.6)**:
$L_\ell / L_{\ell - 1} \simeq_{\mathbb{Z}}
\mathrm{Additive}((\mathbb{Z}/\ell\mathbb{Z})^\times)$. -/
@[expose]
noncomputable def milnorFiltrationQuotEquiv (ℓ : ℕ) [Fact ℓ.Prime] :
    (milnorFiltration ℓ ⧸
      (milnorFiltration (ℓ - 1)).comap (milnorFiltration ℓ).subtype) ≃ₗ[ℤ]
      Additive (ZMod ℓ)ˣ :=
  LinearEquiv.ofBijective (milnorFiltrationStepMap ℓ) (bijective_milnorFiltrationStepMap ℓ)

/-! ### 3. Tate's Global Odd-Prime Tame Decomposition of $K_2^{\mathrm{M}}(\mathbb{Q})$ -/

/-- The type of odd prime numbers $\mathcal{P}_{\mathrm{odd}}$. -/
abbrev OddPrimes : Type := {ℓ : ℕ // ℓ.Prime ∧ ℓ ≠ 2}

/-- Automatic `Fact ℓ.1.Prime` witness for `ℓ : OddPrimes`. -/
theorem factPrimeOddPrimes (ℓ : OddPrimes) : Fact ℓ.1.Prime := ⟨ℓ.2.1⟩

attribute [local instance] factPrimeOddPrimes

/-- Finset of odd primes $\le m$. -/
@[expose]
def oddPrimesLE (m : ℕ) : Finset OddPrimes :=
  (Finset.range (m + 1)).subtype (fun ℓ ↦ ℓ.Prime ∧ ℓ ≠ 2)

@[simp] theorem mem_oddPrimesLE_iff {m : ℕ} {ℓ : OddPrimes} : ℓ ∈ oddPrimesLE m ↔ ℓ.1 ≤ m := by
  simp only [oddPrimesLE, Finset.mem_subtype, Finset.mem_range]
  omega

/-- Truncated odd-prime tame boundary sum up to level $m$. -/
@[expose]
noncomputable def oddTameBoundarySum (m : ℕ) (z : MilnorKGroup ℚ 2) :
    ⨁ ℓ : OddPrimes, Additive (ZMod ℓ.1)ˣ :=
  ∑ ℓ ∈ oddPrimesLE m,
    DirectSum.lof ℤ OddPrimes (fun ℓ ↦ Additive (ZMod ℓ.1)ˣ) ℓ (ratTameHom ℓ.1 z)

private lemma directSum_sum_lof_apply {ι : Type*} [DecidableEq ι] {β : ι → Type*}
    [∀ i, AddCommGroup (β i)] [∀ i, Module ℤ (β i)] (s : Finset ι) (f : ∀ i, β i) (i : ι) :
    (∑ j ∈ s, DirectSum.lof ℤ ι β j (f j)) i = if i ∈ s then f i else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, DFinsupp.add_apply, ih, DirectSum.lof_eq_of]
    by_cases hia : i = a
    · subst hia
      rw [DirectSum.of_eq_same, ite_eq_right_iff.mpr (fun h ↦ absurd h has), add_zero]
      simp
    · rw [DirectSum.of_eq_of_ne a i (f a) hia, zero_add]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (Finset.mem_insert_of_mem h1) h2
      · rcases Finset.mem_insert.mp h2 with rfl | hs
        · exact absurd rfl hia
        · exact absurd hs h1
      · rfl

private lemma oddTameBoundarySum_apply (m : ℕ) (z : MilnorKGroup ℚ 2) (ℓ : OddPrimes) :
    oddTameBoundarySum m z ℓ = if ℓ.1 ≤ m then ratTameHom ℓ.1 z else 0 := by
  rw [oddTameBoundarySum, directSum_sum_lof_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (mem_oddPrimesLE_iff.mp h1) h2
  · exact absurd (mem_oddPrimesLE_iff.mpr h2) h1
  · rfl

private lemma oddTameBoundarySum_eq_of_mem {m₁ m₂ : ℕ} {z : MilnorKGroup ℚ 2}
    (hz₁ : z ∈ milnorFiltration m₁) (hz₂ : z ∈ milnorFiltration m₂) :
    oddTameBoundarySum m₁ z = oddTameBoundarySum m₂ z := by
  refine DFinsupp.ext fun ℓ ↦ ?_
  rw [oddTameBoundarySum_apply, oddTameBoundarySum_apply]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact ratTameHom_eq_zero_of_mem_milnorFiltration_pred ℓ.1
      (milnorFiltration_mono (by omega) hz₂)
  · exact (ratTameHom_eq_zero_of_mem_milnorFiltration_pred ℓ.1
      (milnorFiltration_mono (by omega) hz₁)).symm
  · rfl

/-- **The combined odd-prime tame boundary homomorphism** $\partial_{\mathrm{odd}}$. -/
@[expose]
noncomputable def oddTameBoundary :
    MilnorKGroup ℚ 2 →ₗ[ℤ] ⨁ ℓ : OddPrimes, Additive (ZMod ℓ.1)ˣ where
  toFun z := oddTameBoundarySum (exists_mem_milnorFiltration z).choose z
  map_add' x y := by
    let mx := (exists_mem_milnorFiltration x).choose
    have hx : x ∈ milnorFiltration mx := (exists_mem_milnorFiltration x).choose_spec
    let my := (exists_mem_milnorFiltration y).choose
    have hy : y ∈ milnorFiltration my := (exists_mem_milnorFiltration y).choose_spec
    have hxm := milnorFiltration_mono (le_max_left mx my) hx
    have hym := milnorFiltration_mono (le_max_right mx my) hy
    change oddTameBoundarySum _ (x + y) = oddTameBoundarySum mx x + oddTameBoundarySum my y
    rw [oddTameBoundarySum_eq_of_mem (exists_mem_milnorFiltration (x + y)).choose_spec
        ((milnorFiltration (max mx my)).add_mem hxm hym),
      oddTameBoundarySum_eq_of_mem hx hxm, oddTameBoundarySum_eq_of_mem hy hym]
    simp [oddTameBoundarySum, map_add, Finset.sum_add_distrib]
  map_smul' n x := by
    let mx := (exists_mem_milnorFiltration x).choose
    have hx : x ∈ milnorFiltration mx := (exists_mem_milnorFiltration x).choose_spec
    change oddTameBoundarySum _ (n • x) = n • oddTameBoundarySum mx x
    rw [oddTameBoundarySum_eq_of_mem (exists_mem_milnorFiltration (n • x)).choose_spec
        ((milnorFiltration mx).smul_mem n hx)]
    simp [oddTameBoundarySum, map_smul, Finset.smul_sum]

@[simp] theorem oddTameBoundary_apply (z : MilnorKGroup ℚ 2) (ℓ : OddPrimes) :
    oddTameBoundary z ℓ = ratTameHom ℓ.1 z := by
  let mz := (exists_mem_milnorFiltration z).choose
  have hz : z ∈ milnorFiltration mz := (exists_mem_milnorFiltration z).choose_spec
  change oddTameBoundarySum mz z ℓ = ratTameHom ℓ.1 z
  rw [oddTameBoundarySum_eq_of_mem hz (milnorFiltration_mono (le_max_left mz ℓ.1) hz),
    oddTameBoundarySum_apply, ite_eq_left_iff.mpr fun h ↦ absurd (le_max_right mz ℓ.1) h]

private lemma ker_and_surj_oddTameBoundary_level :
    ∀ m : ℕ,
      (∀ z ∈ milnorFiltration m, oddTameBoundary z = 0 → z ∈ milnorFiltration 2) ∧
      (∀ (ℓ : OddPrimes), ℓ.1 ≤ m → ∀ α : Additive (ZMod ℓ.1)ˣ,
        ∃ w ∈ milnorFiltration m,
          oddTameBoundary w = DirectSum.lof ℤ OddPrimes (fun q ↦ Additive (ZMod q.1)ˣ) ℓ α)
  | 0 => ⟨fun _ hz _ ↦ milnorFiltration_mono (by omega) hz,
      fun ℓ hle _ ↦ absurd hle (by have := ℓ.2.1.two_le; omega)⟩
  | m + 1 => by
    obtain ⟨ih_ker, ih_surj⟩ := ker_and_surj_oddTameBoundary_level m
    by_cases hp : (m + 1).Prime ∧ m + 1 ≠ 2
    · let pOdd : OddPrimes := ⟨m + 1, hp⟩
      have hp_fact : Fact (m + 1).Prime := ⟨hp.1⟩
      constructor
      · intro z hz h0
        have hp0 : milnorFiltrationQuotEquiv (m + 1) (Submodule.Quotient.mk ⟨z, hz⟩) = 0 := by
          have h := DFunLike.congr_fun h0 pOdd
          rw [oddTameBoundary_apply, DFinsupp.zero_apply] at h
          exact h
        have hker := (milnorFiltrationQuotEquiv (m + 1)).map_eq_zero_iff.mp hp0
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hker
        exact ih_ker z hker h0
      · intro ℓ hle α
        rcases lt_or_eq_of_le hle with hlt | heq
        · obtain ⟨w, hw, hw_eq⟩ := ih_surj ℓ (by omega) α
          exact ⟨w, milnorFiltration_mono (Nat.le_succ m) hw, hw_eq⟩
        · have hℓ_eq : ℓ = pOdd := Subtype.ext heq
          subst hℓ_eq
          obtain ⟨q₀, hq₀⟩ := (milnorFiltrationQuotEquiv (m + 1)).surjective α
          obtain ⟨⟨w₀, hw₀⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
          have hw₀_p : ratTameHom (m + 1) w₀ = α := hq₀
          have hall : ∀ s : Finset OddPrimes, (∀ q ∈ s, q.1 ≤ m) →
              ∃ w₁ ∈ milnorFiltration m,
                oddTameBoundary w₁ =
                  ∑ q ∈ s, DirectSum.lof ℤ OddPrimes (fun r ↦ Additive (ZMod r.1)ˣ) q
                    (ratTameHom q.1 w₀) := by
            intro s
            induction s using Finset.induction_on with
            | empty => exact fun _ ↦ ⟨0, (milnorFiltration m).zero_mem, by simp⟩
            | insert a s has ihs =>
              intro hs
              obtain ⟨wa, hwa, hwa_eq⟩ :=
                ih_surj a (hs a (Finset.mem_insert_self a s)) (ratTameHom a.1 w₀)
              obtain ⟨ws, hws, hws_eq⟩ := ihs (fun q hq ↦ hs q (Finset.mem_insert_of_mem hq))
              exact ⟨wa + ws, (milnorFiltration m).add_mem hwa hws, by
                rw [map_add, Finset.sum_insert has, hwa_eq, hws_eq]⟩
          obtain ⟨w₁, hw₁, hw₁_eq⟩ := hall (oddPrimesLE m) (fun _ hq ↦ mem_oddPrimesLE_iff.mp hq)
          refine ⟨w₀ - w₁, (milnorFiltration (m + 1)).sub_mem hw₀
            (milnorFiltration_mono (Nat.le_succ m) hw₁), DFinsupp.ext fun r ↦ ?_⟩
          rw [map_sub, hw₁_eq, DFinsupp.sub_apply, oddTameBoundary_apply, directSum_sum_lof_apply,
            DirectSum.lof_eq_of]
          by_cases hrp : r = pOdd
          · subst hrp
            have hnot : pOdd ∉ oddPrimesLE m := by
              rw [mem_oddPrimesLE_iff]; change ¬(m + 1 ≤ m); omega
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), sub_zero, DirectSum.of_eq_same]
            exact hw₀_p
          · rw [DirectSum.of_eq_of_ne (β := fun q : OddPrimes ↦ Additive (ZMod q.1)ˣ) pOdd r α hrp]
            rcases lt_trichotomy r.1 (m + 1) with hlt' | heq' | hgt'
            · have hmem : r ∈ oddPrimesLE m := mem_oddPrimesLE_iff.mpr (by omega)
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), sub_self]
            · exact absurd (Subtype.ext heq') hrp
            · have hnot : r ∉ oddPrimesLE m := by rw [mem_oddPrimesLE_iff]; omega
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), sub_zero]
              exact ratTameHom_eq_zero_of_mem_milnorFiltration_pred r.1
                (milnorFiltration_mono (by omega) hw₀)
    · have hsame : milnorFiltration (m + 1) = milnorFiltration m := by
        by_cases hm2 : m + 1 ≤ 2
        · rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
          · exact milnorFiltration_two_eq_zero.2.1.trans milnorFiltration_two_eq_zero.1.symm
          · exact milnorFiltration_two_eq_zero.2.2.trans milnorFiltration_two_eq_zero.2.1.symm
        · exact milnorFiltration_eq_pred_of_not_prime (by omega) (fun hpr ↦ hp ⟨hpr, by omega⟩)
      refine ⟨fun z hz h0 ↦ ih_ker z (hsame ▸ hz) h0, fun ℓ hle α ↦ ?_⟩
      have hne : ℓ.1 ≠ m + 1 := fun heq ↦ hp ⟨heq ▸ ℓ.2.1, heq ▸ ℓ.2.2⟩
      obtain ⟨w, hw, hw_eq⟩ := ih_surj ℓ (by omega) α
      exact ⟨w, hsame.symm ▸ hw, hw_eq⟩

/-- **Tate's global surjectivity**: $\partial_{\mathrm{odd}}$ is surjective. -/
theorem oddTameBoundary_surjective : Surjective oddTameBoundary := by
  intro y
  rw [← LinearMap.mem_range]
  induction y using DirectSum.induction_on with
  | zero => exact (LinearMap.range oddTameBoundary).zero_mem
  | of ℓ α =>
    obtain ⟨w, -, hw⟩ := (ker_and_surj_oddTameBoundary_level ℓ.1).2 ℓ le_rfl α
    exact ⟨w, hw⟩
  | add _ _ ihx ihy => exact (LinearMap.range oddTameBoundary).add_mem ihx ihy

/-- **Tate's global kernel identification**: $\ker(\partial_{\mathrm{odd}}) = L_2 =
\mathbb{Z} \cdot \{-1, -1\}$. -/
theorem ker_oddTameBoundary_eq_milnorFiltration_two :
    LinearMap.ker oddTameBoundary = milnorFiltration 2 ∧
    LinearMap.ker oddTameBoundary = Submodule.span ℤ {symbol₂ (-1 : ℚˣ) (-1 : ℚˣ)} := by
  have heq : LinearMap.ker oddTameBoundary = milnorFiltration 2 := by
    refine le_antisymm (fun z hz ↦ ?_) ?_
    · obtain ⟨m, hm⟩ := exists_mem_milnorFiltration z
      exact (ker_and_surj_oddTameBoundary_level m).1 z hm hz
    · rw [milnorFiltration_two_eq_zero.2.2, Submodule.span_singleton_le_iff_mem,
        LinearMap.mem_ker]
      refine DFinsupp.ext fun ℓ ↦ ?_
      rw [oddTameBoundary_apply, DFinsupp.zero_apply]
      exact ratTameHom_eq_zero_of_mem_milnorFiltration_pred ℓ.1
        (milnorFiltration_mono (Nat.zero_le _)
          (symbol₂_mem_milnorFiltration (neg_one_mem_smoothRatUnits 0)
            (neg_one_mem_smoothRatUnits 0)))
  exact ⟨heq, heq.trans milnorFiltration_two_eq_zero.2.2⟩

/-- Canonical $\mathbb{Z}$-linear isomorphism $\mathbb{Z}/2\mathbb{Z} \simeq_{\mathbb{Z}}
\ker(\partial_{\mathrm{odd}})$. -/
@[expose]
noncomputable def kerOddTameBoundaryEquivZMod2 :
    ZMod 2 ≃ₗ[ℤ] LinearMap.ker oddTameBoundary :=
  milnorFiltrationTwoEquivZMod2.trans
    (LinearEquiv.ofEq _ _ ker_oddTameBoundary_eq_milnorFiltration_two.1.symm)

/-- Exact cardinality $\lvert \ker(\partial_{\mathrm{odd}}) \rvert = 2$. -/
theorem card_ker_oddTameBoundary : Nat.card ↥(LinearMap.ker oddTameBoundary) = 2 := by
  rw [Nat.card_congr kerOddTameBoundaryEquivZMod2.toEquiv.symm, Nat.card_zmod]

end PaperLib.NumberTheory.Iwasawa.RationalTameKernel
