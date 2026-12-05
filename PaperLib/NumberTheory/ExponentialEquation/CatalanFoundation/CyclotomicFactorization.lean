module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois

import PaperLib.NumberTheory.ExponentialEquation.CatalanFoundation.CyclotomicUnits
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.Complex
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.Cyclotomic.RootsOfUnity
import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.StickelbergerPhi.Basic
import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.StickelbergerPhi.Relation

/-!
# Cyclotomic Ideal Factorization and Stickelberger Unit Extraction

Cyclotomic ideal factorization and Stickelberger annihilation in $\mathcal{O}_{\mathbb{Q}(\zeta_p)}$
for odd primes $p \ge 3$, proved under standard Lean axioms.

## Main declarations

- `CatalanFoundation.galPow`, `CatalanFoundation.idealGalPow`: integral group-ring powers.
- `CatalanFoundation.stickelbergerCoeff`, `CatalanFoundation.stickelbergerCoeff_add_conj`,
  `CatalanFoundation.sum_stickelbergerCoeff`,
  `CatalanFoundation.exists_span_eq_idealGalPow_stickelberger`: Stickelberger coefficients and
  ideal-level principalization.
- `CatalanFoundation.prod_sub_zeta_pow`, `CatalanFoundation.exists_ideal_pow_of_catalan_factor`:
  cyclotomic ideal factorization $(x - \zeta_p) = (1 - \zeta_p)\mathfrak{A}^q$.
- `CatalanFoundation.exists_minus_stickelberger_pow_eq`,
  `CatalanFoundation.exists_even_weight_stickelberger_pow_eq`: Stickelberger unit extraction.
-/

public section

namespace CatalanFoundation

open IsDedekindDomain NumberField UniqueFactorizationMonoid IsCyclotomicExtension.Rat
open scoped Pointwise nonZeroDivisors

private abbrev OK (p : ℕ) := 𝓞 (CyclotomicField p ℚ)

private abbrev GalP (p : ℕ) := Gal(CyclotomicField p ℚ / ℚ)

/-! ### 1. Group-Ring Powers and Stickelberger Coefficients -/

section BasicGroupRing
variable {p : ℕ}
private lemma gal_smul_pow (σ : GalP p) (z : OK p) (n : ℕ) : σ • (z ^ n) = (σ • z) ^ n :=
  map_pow (MulSemiringAction.toRingHom _ _ σ) z n

private lemma gal_smul_intCast (σ : GalP p) (m : ℤ) : σ • (m : OK p) = (m : OK p) :=
  map_intCast (MulSemiringAction.toRingHom _ _ σ) m

/-- Integral group-ring power $\prod_{\tau} (\tau^{-1}(z))^{\theta(\tau)}$. -/
noncomputable def galPow (θ : Gal(CyclotomicField p ℚ/ℚ) → ℕ) (z : 𝓞 (CyclotomicField p ℚ)) :
    𝓞 (CyclotomicField p ℚ) := ∏ τ : Gal(CyclotomicField p ℚ/ℚ), (τ⁻¹ • z) ^ θ τ

/-- Defining formula for `galPow`. -/
theorem galPow_def (θ : Gal(CyclotomicField p ℚ/ℚ) → ℕ) (z : 𝓞 (CyclotomicField p ℚ)) :
    galPow θ z = ∏ τ : Gal(CyclotomicField p ℚ/ℚ), (τ⁻¹ • z) ^ θ τ := by rfl

@[simp] theorem galPow_one (θ : Gal(CyclotomicField p ℚ/ℚ) → ℕ) :
    galPow θ (1 : 𝓞 (CyclotomicField p ℚ)) = 1 := by simp [galPow]

@[simp] theorem galPow_mul (θ : Gal(CyclotomicField p ℚ/ℚ) → ℕ)
    (z₁ z₂ : 𝓞 (CyclotomicField p ℚ)) :
    galPow θ (z₁ * z₂) = galPow θ z₁ * galPow θ z₂ := by
  simp only [galPow, smul_mul', mul_pow, Finset.prod_mul_distrib]

/-- Group-ring power distributes over natural-number powers. -/
theorem galPow_pow (θ : Gal(CyclotomicField p ℚ/ℚ) → ℕ) (z : 𝓞 (CyclotomicField p ℚ)) (n : ℕ) :
    galPow θ (z ^ n) = galPow θ z ^ n := by
  rw [galPow, galPow, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun τ _ ↦ by rw [gal_smul_pow, ← pow_mul, mul_comm n, pow_mul]

/-- Pointwise sum of exponents corresponds to multiplication of group-ring powers. -/
theorem galPow_add (θ₁ θ₂ : Gal(CyclotomicField p ℚ/ℚ) → ℕ) (z : 𝓞 (CyclotomicField p ℚ)) :
    galPow (fun τ ↦ θ₁ τ + θ₂ τ) z = galPow θ₁ z * galPow θ₂ z := by
  simp only [galPow, pow_add, Finset.prod_mul_distrib]

/-- Constant scaling of exponents corresponds to raising `galPow` to that power. -/
theorem galPow_const_mul (c : ℕ) (θ : Gal(CyclotomicField p ℚ/ℚ) → ℕ)
    (z : 𝓞 (CyclotomicField p ℚ)) : galPow (fun τ ↦ c * θ τ) z = galPow θ z ^ c := by
  simp only [galPow, mul_comm c, pow_mul, Finset.prod_pow]

/-- Integral group-ring power $\prod_{\tau} (\tau^{-1}(\mathfrak{I}))^{\theta(\tau)}$ on ideals. -/
noncomputable def idealGalPow (θ : Gal(CyclotomicField p ℚ/ℚ) → ℕ)
    (I : Ideal (𝓞 (CyclotomicField p ℚ))) : Ideal (𝓞 (CyclotomicField p ℚ)) :=
  ∏ τ : Gal(CyclotomicField p ℚ/ℚ), (τ⁻¹ • I) ^ θ τ

/-- Defining formula for `idealGalPow`. -/
theorem idealGalPow_def (θ : Gal(CyclotomicField p ℚ/ℚ) → ℕ)
    (I : Ideal (𝓞 (CyclotomicField p ℚ))) :
    idealGalPow θ I = ∏ τ : Gal(CyclotomicField p ℚ/ℚ), (τ⁻¹ • I) ^ θ τ := by rfl

/-- `idealGalPow` sends the unit ideal to the unit ideal. -/
theorem idealGalPow_one (θ : Gal(CyclotomicField p ℚ/ℚ) → ℕ) :
    idealGalPow θ (1 : Ideal (𝓞 (CyclotomicField p ℚ))) = 1 :=
  Finset.prod_eq_one fun τ _ ↦ by
    rw [Ideal.one_eq_top, Ideal.pointwise_smul_def, Ideal.map_top, ← Ideal.one_eq_top, one_pow]

/-- `idealGalPow` is multiplicative on ideals. -/
theorem idealGalPow_mul (θ : Gal(CyclotomicField p ℚ/ℚ) → ℕ)
    (I J : Ideal (𝓞 (CyclotomicField p ℚ))) :
    idealGalPow θ (I * J) = idealGalPow θ I * idealGalPow θ J := by
  simp only [idealGalPow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun τ _ ↦ by simp only [Ideal.pointwise_smul_def, Ideal.map_mul,
    mul_pow]

/-- `idealGalPow` commutes with ideal powers. -/
theorem idealGalPow_pow (θ : Gal(CyclotomicField p ℚ/ℚ) → ℕ)
    (I : Ideal (𝓞 (CyclotomicField p ℚ))) (n : ℕ) :
    idealGalPow θ (I ^ n) = idealGalPow θ I ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, idealGalPow_one]
  | succ n ih => rw [pow_succ, idealGalPow_mul, ih, pow_succ]

/-- `idealGalPow` on a principal ideal is the principal ideal generated by `galPow`. -/
theorem idealGalPow_span_singleton (θ : Gal(CyclotomicField p ℚ/ℚ) → ℕ)
    (z : 𝓞 (CyclotomicField p ℚ)) :
    idealGalPow θ (Ideal.span {z}) = Ideal.span {galPow θ z} := by
  rw [idealGalPow, galPow, ← Ideal.prod_span_singleton]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [Ideal.pointwise_smul_def, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow]; rfl

private lemma ringEquiv_mapRingEquiv_eq_mulSemiringAction (σ : GalP p) :
    (NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv : OK p →+* OK p) =
      MulSemiringAction.toRingHom _ _ σ := RingHom.ext fun _ ↦ rfl

private lemma smul_ideal_ne_bot (σ : GalP p) {I : Ideal (OK p)} (hI : I ≠ ⊥) : σ • I ≠ ⊥ := by
  rw [Ideal.pointwise_smul_def, ← ringEquiv_mapRingEquiv_eq_mulSemiringAction]
  exact (Ideal.map_eq_bot_iff_of_injective
    (NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv).injective).not.mpr hI

private lemma idealGalPow_ne_bot (θ : GalP p → ℕ) {I : Ideal (OK p)} (hI : I ≠ ⊥) :
    idealGalPow θ I ≠ ⊥ := by
  rw [idealGalPow, ← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
  exact fun τ _ ↦ pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact smul_ideal_ne_bot τ⁻¹ hI)

private lemma idealGalPow_isCoprime_span_intCast (θ : GalP p → ℕ) {I : Ideal (OK p)} {m : ℤ}
    (hcop : IsCoprime I (Ideal.span {(m : OK p)})) :
    IsCoprime (idealGalPow θ I) (Ideal.span {(m : OK p)}) := by
  rw [idealGalPow]; refine IsCoprime.prod_left fun τ _ ↦ IsCoprime.pow_left ?_
  have hfix : τ⁻¹ • Ideal.span {(m : OK p)} = Ideal.span {(m : OK p)} := by
    rw [Ideal.pointwise_smul_def, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun a ↦ Ideal.span ({a} : Set (OK p))) (gal_smul_intCast τ⁻¹ m)
  rw [← hfix, Ideal.isCoprime_iff_sup_eq]; rw [Ideal.isCoprime_iff_sup_eq] at hcop
  rw [Ideal.pointwise_smul_def, Ideal.pointwise_smul_def, ← Ideal.map_sup, hcop, Ideal.map_top]
end BasicGroupRing

section StickelbergerCoefficients
private noncomputable abbrev galZMod (p : ℕ) [Fact p.Prime] : GalP p ≃* (ZMod p)ˣ :=
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  galEquivZMod p (CyclotomicField p ℚ)

private noncomputable abbrev conjGal (p : ℕ) [Fact p.Prime] : GalP p :=
  (galZMod p).symm (-1)

/-- Stickelberger coefficient $\lfloor c \cdot a(\tau) / p \rfloor$. -/
noncomputable def stickelbergerCoeff (p c : ℕ) [Fact p.Prime]
    (τ : Gal(CyclotomicField p ℚ/ℚ)) : ℕ :=
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  c * (galEquivZMod p (CyclotomicField p ℚ) τ : ZMod p).val / p

/-- Defining formula for `stickelbergerCoeff`. -/
theorem stickelbergerCoeff_def (p c : ℕ) [Fact p.Prime] (τ : Gal(CyclotomicField p ℚ/ℚ)) :
    have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
      CyclotomicField.isCyclotomicExtension p ℚ
    stickelbergerCoeff p c τ =
      c * (galEquivZMod p (CyclotomicField p ℚ) τ : ZMod p).val / p := by rfl
variable {p : ℕ} [hp : Fact p.Prime]
private lemma gal_mul_comm (σ τ : GalP p) : σ * τ = τ * σ :=
  (galZMod p).injective (by rw [map_mul, map_mul, mul_comm])

/-- Galois automorphisms commute with `galPow`. -/
theorem smul_galPow (σ : Gal(CyclotomicField p ℚ/ℚ))
    (θ : Gal(CyclotomicField p ℚ/ℚ) → ℕ) (z : 𝓞 (CyclotomicField p ℚ)) :
    σ • galPow θ z = galPow θ (σ • z) := by
  change (MulSemiringAction.toRingHom _ _ σ) (galPow θ z) = galPow θ (σ • z)
  rw [galPow_def, galPow_def, map_prod]
  exact Finset.prod_congr rfl fun τ _ ↦ by
    rw [map_pow]; congr 1; change σ • (τ⁻¹ • z) = τ⁻¹ • (σ • z)
    rw [smul_smul, smul_smul, gal_mul_comm]

/-- Shifting the Galois action on `galPow θ z` shifts the exponent function. -/
theorem smul_galPow_eq_shift (σ : Gal(CyclotomicField p ℚ/ℚ))
    (θ : Gal(CyclotomicField p ℚ/ℚ) → ℕ) (z : 𝓞 (CyclotomicField p ℚ)) :
    σ • galPow θ z = galPow (fun τ ↦ θ (σ * τ)) z := by
  rw [smul_galPow, galPow_def, galPow_def]
  refine Fintype.prod_equiv (Equiv.mulLeft σ⁻¹) _ _ fun τ ↦ ?_
  change (τ⁻¹ • (σ • z)) ^ θ τ = ((σ⁻¹ * τ)⁻¹ • z) ^ θ (σ * (σ⁻¹ * τ))
  rw [smul_smul, mul_inv_rev, inv_inv, gal_mul_comm τ⁻¹ σ, mul_inv_cancel_left]

private lemma val_galZMod_pos (τ : GalP p) : 0 < ((galZMod p τ : (ZMod p)ˣ) : ZMod p).val :=
  Nat.pos_of_ne_zero fun h0 ↦ Units.ne_zero (galZMod p τ) ((ZMod.val_eq_zero _).mp h0)

/-- Conjugation symmetry of Stickelberger coefficients: $\theta_c(\tau) + \theta_c(\iota\tau)
= c - 1$ for $1 \le c < p$. -/
theorem stickelbergerCoeff_add_conj {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p)
    (τ : Gal(CyclotomicField p ℚ/ℚ)) :
    have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
      CyclotomicField.isCyclotomicExtension p ℚ
    stickelbergerCoeff p c τ +
      stickelbergerCoeff p c ((galEquivZMod p (CyclotomicField p ℚ)).symm (-1) * τ) = c - 1 := by
  have hconj : ((galZMod p (conjGal p * τ) : (ZMod p)ˣ) : ZMod p).val =
      p - ((galZMod p τ : (ZMod p)ˣ) : ZMod p).val := by
    have h1 : ((galZMod p (conjGal p * τ) : (ZMod p)ˣ) : ZMod p) =
        -((galZMod p τ : (ZMod p)ˣ) : ZMod p) := by
      rw [map_mul, conjGal, MulEquiv.apply_symm_apply]; simp
    rw [h1, ZMod.neg_val]; simp [Units.ne_zero]
  change c * ((galZMod p τ : (ZMod p)ˣ) : ZMod p).val / p +
    c * ((galZMod p (conjGal p * τ) : (ZMod p)ˣ) : ZMod p).val / p = c - 1
  rw [hconj]; set a := ((galZMod p τ : (ZMod p)ˣ) : ZMod p).val
  have ha_pos : 0 < a := val_galZMod_pos τ; have ha_lt : a < p := ZMod.val_lt _
  have hmod_pos : 0 < (c * a) % p := Nat.pos_of_ne_zero fun h0 ↦
    (hp.out.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0)).elim
      (fun h ↦ absurd (Nat.le_of_dvd (by omega) h) (by omega))
      (fun h ↦ absurd (Nat.le_of_dvd ha_pos h) (by omega))
  have hdiv_lt : c * a / p < c :=
    (Nat.div_lt_iff_lt_mul hp.out.pos).mpr (Nat.mul_lt_mul_of_pos_left ha_lt (by omega))
  have hdecomp : c * (p - a) = p * (c - 1 - c * a / p) + (p - (c * a) % p) := by
    have hdm := Nat.div_add_mod (c * a) p; have hmlt := Nat.mod_lt (c * a) hp.out.pos
    have hle1 : c * a / p ≤ c - 1 := Nat.le_sub_one_of_lt hdiv_lt
    zify [ha_lt.le, hmlt.le, hc1, hle1] at hdm ⊢; linarith
  rw [hdecomp, Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt (Nat.sub_lt hp.out.pos hmod_pos),
    add_zero]; omega

/-- Total weight: $\sum_{\tau} \lfloor c a(\tau) / p \rfloor = (c - 1)(p - 1)/2$. -/
theorem sum_stickelbergerCoeff (hp3 : 3 ≤ p) {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p) :
    ∑ τ : Gal(CyclotomicField p ℚ/ℚ), stickelbergerCoeff p c τ = (c - 1) * ((p - 1) / 2) := by
  have hshift := Fintype.sum_equiv (Equiv.mulLeft (conjGal p))
    (fun τ ↦ stickelbergerCoeff p c (conjGal p * τ))
    (fun τ ↦ stickelbergerCoeff p c τ) (fun _ ↦ rfl)
  have h2 : 2 * ∑ τ, stickelbergerCoeff p c τ = Fintype.card (GalP p) * (c - 1) := by
    calc 2 * ∑ τ, stickelbergerCoeff p c τ
        = ∑ τ, (stickelbergerCoeff p c τ +
            stickelbergerCoeff p c (conjGal p * τ)) := by
          rw [Finset.sum_add_distrib, hshift, two_mul]
      _ = ∑ _τ : GalP p, (c - 1) :=
          Finset.sum_congr rfl fun τ _ ↦ stickelbergerCoeff_add_conj hc1 hcp τ
      _ = Fintype.card (GalP p) * (c - 1) := by simp
  rw [Fintype.card_congr (galZMod p).toEquiv, ZMod.card_units_eq_totient,
    Nat.totient_prime hp.out] at h2
  rcases hp.out.odd_of_ne_two (by omega) with ⟨m, rfl⟩
  rw [show 2 * m + 1 - 1 = 2 * m by omega] at h2 ⊢; rw [show 2 * m / 2 = m by omega]; linarith

/-- Every Stickelberger coefficient at $c = 2$ is $0$ or $1$. -/
theorem stickelbergerCoeff_two_eq_zero_or_one (τ : Gal(CyclotomicField p ℚ/ℚ)) :
    stickelbergerCoeff p 2 τ = 0 ∨ stickelbergerCoeff p 2 τ = 1 := by
  have hlt : stickelbergerCoeff p 2 τ < 2 := by
    change 2 * ((galZMod p τ : (ZMod p)ˣ) : ZMod p).val / p < 2
    exact (Nat.div_lt_iff_lt_mul hp.out.pos).mpr
      (by have := ZMod.val_lt (galZMod p τ : ZMod p); omega)
  match stickelbergerCoeff p 2 τ, hlt with | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr rfl

/-- For $p \ge 3$, `stickelbergerCoeff p 2` differs on $\tau$ and $\iota \tau$. -/
theorem stickelbergerCoeff_two_ne_conj (hp3 : 3 ≤ p) (τ : Gal(CyclotomicField p ℚ/ℚ)) :
    have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
      CyclotomicField.isCyclotomicExtension p ℚ
    stickelbergerCoeff p 2 τ ≠
      stickelbergerCoeff p 2 ((galEquivZMod p (CyclotomicField p ℚ)).symm (-1) * τ) := by
  have hsum := stickelbergerCoeff_add_conj (p := p) (c := 2) (by omega) (by omega) τ; omega

private lemma ideal_eq_of_pow_eq_aux {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I J : Ideal R} {n : ℕ} (hn : n ≠ 0) (h : I ^ n = J ^ n) : I = J := by
  classical
  by_cases hI : I = 0
  · subst hI; rw [zero_pow hn] at h; by_contra hJne; exact pow_ne_zero n (Ne.symm hJne) h.symm
  by_cases hJ : J = 0
  · subst hJ; rw [zero_pow hn] at h; exact absurd h (pow_ne_zero n hI)
  have hnf : normalizedFactors (I ^ n) = normalizedFactors (J ^ n) := congrArg _ h
  rw [normalizedFactors_pow, normalizedFactors_pow] at hnf
  have hnf' : normalizedFactors I = normalizedFactors J := by
    ext q; have hc := congrArg (Multiset.count q) hnf; simp only [Multiset.count_nsmul] at hc
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) hc
  rw [← Ideal.prod_normalizedFactors_eq_self hI, ← Ideal.prod_normalizedFactors_eq_self hJ, hnf']

omit hp in
private lemma classGroupEquiv_mk0_eq_pointwise_smul_aux (σ : GalP p) (I : (Ideal (OK p))⁰) :
    RingEquiv.classGroupEquiv σ.toRingEquiv (ClassGroup.mk0 I) =
      ClassGroup.mk0 ⟨σ • I.1,
        mem_nonZeroDivisors_iff_ne_zero.mpr <| by
          rw [Ideal.zero_eq_bot, Ideal.pointwise_smul_def,
            ← ringEquiv_mapRingEquiv_eq_mulSemiringAction]
          exact (Ideal.map_eq_bot_iff_of_injective
            (NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv).injective).not.mpr
            (mem_nonZeroDivisors_iff_ne_zero.mp I.2)⟩ := by
  rw [RingEquiv.classGroupEquiv_mk0]
  refine congrArg ClassGroup.mk0 (Subtype.ext ?_)
  change Ideal.map (NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv : OK p →+* OK p) I.1 =
    σ • I.1
  rw [Ideal.pointwise_smul_def, ← ringEquiv_mapRingEquiv_eq_mulSemiringAction]

private lemma stickelbergerPhi_pow_eq_smul_mul_jacobiProd_aux
    (P : Ideal (OK p)) [P.IsMaximal] (hP : (Ideal.absNorm P).Coprime p)
    {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p) :
    let K := CyclotomicField p ℚ
    have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
    let hc_cop : c.Coprime p :=
      ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr (Nat.not_dvd_of_pos_of_lt (by omega) hcp)).symm
    let σc : Gal(K/ℚ) := (galEquivZMod p K).symm (ZMod.unitOfCoprime c hc_cop)
    ∃ γ : 𝓞 K,
      Ideal.stickelbergerPhi P p ^ c = (σc • Ideal.stickelbergerPhi P p) * γ ^ p := by
  intro K hcyc hc_cop σc
  let _ := Ideal.Quotient.field P; let _ := Fintype.ofFinite (𝓞 K ⧸ P)
  have hm : 2 ≤ p := hp.out.two_le
  set χ₀ : MulChar (𝓞 K ⧸ P) (𝓞 K) := (Ideal.powerResidueSymbol P p)⁻¹
  refine ⟨∏ j ∈ Finset.Ico 1 c, jacobiSum χ₀ (χ₀ ^ j), ?_⟩
  let f : 𝓞 K →+* ℂ := (Classical.arbitrary (K →+* ℂ)).comp (algebraMap (𝓞 K) K)
  have hf : Function.Injective f :=
    (Classical.arbitrary (K →+* ℂ)).injective.comp (FaithfulSMul.algebraMap_injective _ _)
  have hψ := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive (𝓞 K ⧸ P)
  set ψ := AddChar.FiniteField.primitiveChar_to_Complex (𝓞 K ⧸ P)
  have h1 := Ideal.stickelbergerPhi_prime P hP hm hf hψ
  let τc : 𝓞 K ≃+* 𝓞 K := MulSemiringAction.toRingEquiv Gal(K/ℚ) (𝓞 K) σc
  have hτc : ∀ ζ : 𝓞 K, ζ ^ p = 1 → τc ζ = ζ ^ c := fun ζ hζ ↦ by
    rw [MulSemiringAction.toRingEquiv_apply_apply, galEquivZMod_smul_of_pow_eq p K σc hζ]
    simp only [σc, MulEquiv.apply_symm_apply, ZMod.coe_unitOfCoprime, ZMod.val_natCast,
      Nat.mod_eq_of_lt hcp]
  have h2 := Ideal.apply_stickelbergerPhi_eq_gaussSum_pow P hP hm τc hτc hf hψ
  set χ : MulChar (𝓞 K ⧸ P) ℂ := χ₀.ringHomComp f
  have hχ : orderOf χ = p := by
    have hord_eq : orderOf χ = orderOf χ₀ := by
      rw [orderOf_eq_orderOf_iff]; intro n
      have hcomp : χ ^ n = (χ₀ ^ n).ringHomComp f := by dsimp only [χ]; rw [MulChar.ringHomComp_pow]
      constructor <;> intro h <;> refine MulChar.ext fun a ↦ ?_
      · have ha := congrArg (fun φ : MulChar (𝓞 K ⧸ P) ℂ ↦ φ (a : 𝓞 K ⧸ P)) (hcomp.symm.trans h)
        rw [MulChar.ringHomComp_apply, MulChar.one_apply a.isUnit, ← map_one f] at ha
        rw [MulChar.one_apply a.isUnit]; exact hf ha
      · rw [hcomp, MulChar.ringHomComp_apply, h, MulChar.one_apply a.isUnit,
          MulChar.one_apply a.isUnit, map_one]
    rw [hord_eq, orderOf_inv, Ideal.orderOf_powerResidueSymbol hP]
  have haux := gaussSum_pow_eq_prod_jacobiSum_aux χ ψ (n := c) (by omega) (by omega)
  have hpow := congrArg (· ^ p) haux
  rw [← pow_mul, mul_comm c p, pow_mul, mul_pow, ← h1] at hpow
  rw [← MulChar.ringHomComp_pow] at h2
  have hjac : f (∏ j ∈ Finset.Ico 1 c, jacobiSum χ₀ (χ₀ ^ j)) =
      ∏ j ∈ Finset.Ico 1 c, jacobiSum χ (χ ^ j) := by
    rw [map_prod]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [χ]; rw [MulChar.ringHomComp_pow, ← jacobiSum_ringHomComp]
  apply hf; rw [map_pow, map_mul, map_pow, hjac]
  have hσc_eq : σc • Ideal.stickelbergerPhi P p = τc (Ideal.stickelbergerPhi P p) := rfl
  rw [hσc_eq, h2]; exact hpow

private lemma ideal_eq_span_zeta_sub_one_of_not_coprime_aux
    (P : Ideal (OK p)) [P.IsMaximal] (hP : ¬ (Ideal.absNorm P).Coprime p) :
    ∃ x : OK p, P = Ideal.span {x} := by
  let K := CyclotomicField p ℚ
  have _ : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ K; refine ⟨hζ.toInteger - 1, ?_⟩
  have hp_dvd : p ∣ Ideal.absNorm P := by
    by_contra hndvd; exact hP ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hndvd).symm
  obtain ⟨q, hq, hPq⟩ : ∃ q : ℕ, q.Prime ∧ P.LiesOver (Ideal.span {(q : ℤ)}) :=
    ⟨Ideal.absNorm (P.under ℤ), Nat.absNorm_under_prime P, inferInstance⟩
  have _ : Fact q.Prime := ⟨hq⟩
  rw [← Ideal.pow_inertiaDeg q P] at hp_dvd
  have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp.out hq).mp (hp.out.dvd_of_dvd_pow hp_dvd)
  subst hqp
  have hpP : (p : 𝓞 K) ∈ P := by
    simpa using (Ideal.mem_of_liesOver P (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.mem_span_singleton_self _)
  have hpowP : (hζ.toInteger - 1) ^ (p - 1) ∈ P := by
    obtain ⟨u, hu⟩ := (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hζ).symm
    have hmul : (p : 𝓞 K) * (u : 𝓞 K) ∈ P := P.mul_mem_right _ hpP; rwa [hu] at hmul
  have hmem : hζ.toInteger - 1 ∈ P := ‹P.IsMaximal›.isPrime.mem_of_pow_mem (p - 1) hpowP
  have hprime : Prime (hζ.toInteger - 1) := hζ.zeta_sub_one_prime'
  have hspan_max : (Ideal.span {hζ.toInteger - 1}).IsMaximal :=
    ((Ideal.span_singleton_prime hprime.ne_zero).mpr hprime).isMaximal
      (mt Ideal.span_singleton_eq_bot.mp hprime.ne_zero)
  exact (hspan_max.eq_of_le ‹P.IsMaximal›.ne_top
    ((Ideal.span_singleton_le_iff_mem P).mpr hmem)).symm

private lemma span_jacobiProd_eq_stickelberger_quot_aux
    (P : Ideal (OK p)) [P.IsMaximal] (hP : (Ideal.absNorm P).Coprime p)
    {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p) :
    let K := CyclotomicField p ℚ
    have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
    ∃ γ : 𝓞 K,
      Ideal.span {γ} =
        ∏ τ : Gal(K/ℚ), (τ⁻¹ • P) ^ (c * (galEquivZMod p K τ : ZMod p).val / p) := by
  intro K hcyc
  have hm : 2 ≤ p := hp.out.two_le
  have hc_cop : c.Coprime p :=
    ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr (Nat.not_dvd_of_pos_of_lt (by omega) hcp)).symm
  set σc : Gal(K/ℚ) := (galEquivZMod p K).symm (ZMod.unitOfCoprime c hc_cop)
  obtain ⟨γ, hγ⟩ := stickelbergerPhi_pow_eq_smul_mul_jacobiProd_aux P hP hc1 hcp; refine ⟨γ, ?_⟩
  have hspan_eq : Ideal.span {Ideal.stickelbergerPhi P p ^ c} =
      Ideal.span {(σc • Ideal.stickelbergerPhi P p) * γ ^ p} := congrArg (fun x ↦ Ideal.span {x}) hγ
  rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_mul_span_singleton,
    ← Ideal.span_singleton_pow] at hspan_eq
  have hΦ : Ideal.span {Ideal.stickelbergerPhi P p} =
      ∏ σ : Gal(K/ℚ), (σ⁻¹ • P) ^ (galEquivZMod p K σ : ZMod p).val :=
    Ideal.span_stickelbergerPhi_of_isMaximal hm P hP
  have hσc_span : Ideal.span {σc • Ideal.stickelbergerPhi P p} =
      σc • Ideal.span {Ideal.stickelbergerPhi P p} := by
    rw [Ideal.smul_closure, Set.smul_set_singleton]
  have hσc_prod : σc • Ideal.span {Ideal.stickelbergerPhi P p} =
      ∏ τ : Gal(K/ℚ), (τ⁻¹ • P) ^ (c * (galEquivZMod p K τ : ZMod p).val % p) := by
    have hsmul_pow (I : Ideal (𝓞 K)) (n : ℕ) : σc • I ^ n = (σc • I) ^ n := by
      rw [Ideal.pointwise_smul_def, Ideal.pointwise_smul_def, Ideal.map_pow]
    rw [hΦ, Finset.smul_prod']
    refine Fintype.prod_equiv (Equiv.mulRight σc⁻¹) _ _ fun σ ↦ ?_
    simp only [Equiv.coe_mulRight, hsmul_pow, mul_inv_rev, inv_inv, mul_smul]; congr 2
    have hmul : galEquivZMod p K σ =
        galEquivZMod p K (σ * σc⁻¹) * ZMod.unitOfCoprime c hc_cop := by
      rw [map_mul, map_inv, show galEquivZMod p K σc = ZMod.unitOfCoprime c hc_cop from
        MulEquiv.apply_symm_apply _ _]; group
    rw [hmul, Units.val_mul, ZMod.coe_unitOfCoprime, mul_comm, ZMod.val_mul,
      ZMod.val_natCast, Nat.mod_mul_mod]
  have hlhs_prod : (Ideal.span {Ideal.stickelbergerPhi P p}) ^ c =
      (∏ τ : Gal(K/ℚ), (τ⁻¹ • P) ^ (c * (galEquivZMod p K τ : ZMod p).val / p)) ^ p *
        ∏ τ : Gal(K/ℚ), (τ⁻¹ • P) ^ (c * (galEquivZMod p K τ : ZMod p).val % p) := by
    rw [hΦ, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm _ c]
    exact congrArg _ (Nat.div_add_mod' (c * (galEquivZMod p K τ : ZMod p).val) p).symm
  rw [hlhs_prod, hσc_span, hσc_prod, mul_comm (∏ τ : Gal(K/ℚ), _)] at hspan_eq
  have hR_ne : (∏ τ : Gal(K/ℚ), (τ⁻¹ • P) ^ (c * (galEquivZMod p K τ : ZMod p).val % p)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro τ _; refine pow_ne_zero _ ?_
    have hPne : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField ‹_› (RingOfIntegers.not_isField K)
    rw [Ideal.zero_eq_bot]; exact smul_ideal_ne_bot τ⁻¹ hPne
  exact (ideal_eq_of_pow_eq_aux hp.out.ne_zero (mul_right_cancel₀ hR_ne hspan_eq)).symm

private lemma classGroup_stickelberger_annihilate_aux {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p)
    (x : ClassGroup (OK p)) :
    ∏ τ : GalP p, (RingEquiv.classGroupEquiv τ⁻¹.toRingEquiv x) ^
      stickelbergerCoeff p c τ = 1 := by
  let K := CyclotomicField p ℚ
  have _ : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective x; rcases I with ⟨I, hI⟩
  suffices h : ∀ (J : Ideal (OK p)) (hJ : J ∈ (Ideal (OK p))⁰),
      ∏ τ : GalP p, (RingEquiv.classGroupEquiv τ⁻¹.toRingEquiv (ClassGroup.mk0 ⟨J, hJ⟩)) ^
        stickelbergerCoeff p c τ = 1 from h I hI
  intro J
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h0; exact absurd (mem_nonZeroDivisors_iff_ne_zero.mp h0) (by simp)
  | h₂ A hA =>
    intro hA0
    have hmk : ClassGroup.mk0 ⟨A, hA0⟩ = 1 := by
      have : (⟨A, hA0⟩ : (Ideal (OK p))⁰) = 1 :=
        Subtype.ext ((Ideal.isUnit_iff.mp hA).trans Ideal.one_eq_top.symm)
      rw [this, map_one]
    simp [hmk]
  | h₃ A P hA0 hPprime ih =>
    intro hAP
    have hPne : P ≠ 0 := hPprime.ne_zero
    have hA_mem : A ∈ (Ideal (OK p))⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr hA0
    have hP_mem : P ∈ (Ideal (OK p))⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr hPne
    have hmul : (⟨P * A, hAP⟩ : (Ideal (OK p))⁰) = ⟨P, hP_mem⟩ * ⟨A, hA_mem⟩ := rfl
    rw [hmul, map_mul]; simp only [map_mul, mul_pow, Finset.prod_mul_distrib, ih hA_mem, mul_one]
    have _ : P.IsMaximal := (Ideal.isPrime_of_prime hPprime).isMaximal hPne
    by_cases hPcop : (Ideal.absNorm P).Coprime p
    · obtain ⟨γ, hγ⟩ := span_jacobiProd_eq_stickelberger_quot_aux P hPcop hc1 hcp
      have hγ_ne : γ ≠ 0 := fun h0 ↦ by
        rw [h0, Ideal.span_singleton_zero, ← Ideal.zero_eq_bot] at hγ
        have hR : (∏ τ : GalP p, (τ⁻¹ • P) ^ stickelbergerCoeff p c τ) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]; intro τ _
          exact pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact smul_ideal_ne_bot τ⁻¹ hPne)
        exact hR hγ.symm
      have hmk_prod :
          (∏ τ : GalP p, (RingEquiv.classGroupEquiv τ⁻¹.toRingEquiv (ClassGroup.mk0 ⟨P, hP_mem⟩)) ^
              stickelbergerCoeff p c τ) =
            ClassGroup.mk0 ⟨Ideal.span {γ},
              mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hγ_ne)⟩ := by
        simp_rw [classGroupEquiv_mk0_eq_pointwise_smul_aux, ← map_pow, ← map_prod]
        refine congrArg ClassGroup.mk0 (Subtype.ext ?_)
        change (nonZeroDivisors (Ideal (OK p))).subtype _ = Ideal.span {γ}
        rw [map_prod]; simp only [map_pow, Submonoid.coe_subtype]; exact hγ.symm
      rw [hmk_prod]; exact (ClassGroup.mk0_eq_one_iff _).mpr ⟨γ, rfl⟩
    · obtain ⟨y, hy⟩ := ideal_eq_span_zeta_sub_one_of_not_coprime_aux P hPcop
      have hmkP : ClassGroup.mk0 ⟨P, hP_mem⟩ = 1 := (ClassGroup.mk0_eq_one_iff _).mpr ⟨y, hy⟩
      simp [hmkP]

/-- **Ideal-level Stickelberger principalization**: for nonzero $\mathfrak{A}$ and $1 \le c < p$,
$\mathfrak{A}^{\theta_c}$ is principal and generated by a nonzero algebraic integer $\beta$. -/
theorem exists_span_eq_idealGalPow_stickelberger {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p)
    {𝔄 : Ideal (𝓞 (CyclotomicField p ℚ))} (h𝔄 : 𝔄 ≠ ⊥) :
    ∃ β : 𝓞 (CyclotomicField p ℚ), β ≠ 0 ∧
      idealGalPow (stickelbergerCoeff p c) 𝔄 = Ideal.span {β} := by
  have h𝔄0 : 𝔄 ∈ (Ideal (OK p))⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr (by rwa [Ideal.zero_eq_bot])
  have hann : ∏ τ : GalP p, (RingEquiv.classGroupEquiv τ⁻¹.toRingEquiv (ClassGroup.mk0 ⟨𝔄, h𝔄0⟩)) ^
        stickelbergerCoeff p c τ = 1 :=
    classGroup_stickelberger_annihilate_aux hc1 hcp (ClassGroup.mk0 ⟨𝔄, h𝔄0⟩)
  have hterm : ∀ τ : GalP p,
      (RingEquiv.classGroupEquiv τ⁻¹.toRingEquiv (ClassGroup.mk0 ⟨𝔄, h𝔄0⟩)) ^
          stickelbergerCoeff p c τ =
        ClassGroup.mk0 ⟨(τ⁻¹ • 𝔄) ^ stickelbergerCoeff p c τ,
          mem_nonZeroDivisors_iff_ne_zero.mpr
            (pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact smul_ideal_ne_bot τ⁻¹ h𝔄))⟩ := by
    intro τ; rw [RingEquiv.classGroupEquiv_mk0, ← map_pow]
    refine congrArg ClassGroup.mk0 (Subtype.ext ?_)
    change (Ideal.map (NumberField.RingOfIntegers.mapRingEquiv τ⁻¹.toRingEquiv : OK p →+* OK p) 𝔄) ^
      stickelbergerCoeff p c τ = (τ⁻¹ • 𝔄) ^ stickelbergerCoeff p c τ
    rw [Ideal.pointwise_smul_def, ← ringEquiv_mapRingEquiv_eq_mulSemiringAction]
  have hprod : ClassGroup.mk0 ⟨idealGalPow (stickelbergerCoeff p c) 𝔄,
      mem_nonZeroDivisors_iff_ne_zero.mpr
        (by rw [Ideal.zero_eq_bot]; exact idealGalPow_ne_bot _ h𝔄)⟩ = 1 := by
    have h1 : ClassGroup.mk0 (∏ τ : GalP p, ⟨(τ⁻¹ • 𝔄) ^ stickelbergerCoeff p c τ,
        mem_nonZeroDivisors_iff_ne_zero.mpr
          (pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact smul_ideal_ne_bot τ⁻¹ h𝔄))⟩) = 1 := by
      rw [map_prod]; simpa only [hterm] using hann
    convert h1 using 2; refine Subtype.ext ?_
    change idealGalPow (stickelbergerCoeff p c) 𝔄 =
      (nonZeroDivisors (Ideal (OK p))).subtype (∏ x, _)
    rw [idealGalPow_def, map_prod]; rfl
  obtain ⟨β, hβ⟩ := ((ClassGroup.mk0_eq_one_iff _).mp hprod).principal
  rw [Ideal.submodule_span_eq] at hβ
  exact ⟨β, fun hβ0 ↦ idealGalPow_ne_bot _ h𝔄 (by rwa [hβ0, Ideal.span_singleton_zero] at hβ), hβ⟩
end StickelbergerCoefficients

/-! ### 2. Ideal Factorization of $x - \zeta_p$ in $\mathcal{O}_{\mathbb{Q}(\zeta_p)}$ -/

section IdealFactorization
private noncomputable abbrev ζ₀ (p : ℕ) [Fact p.Prime] : OK p :=
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger
variable {p : ℕ} [hp : Fact p.Prime]
private lemma zetaInt_pow_eq_one : ζ₀ p ^ p = 1 := by
  have _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  exact NumberField.RingOfIntegers.coe_injective
    (by push_cast; exact (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).pow_eq_one)

/-- Cyclotomic norm factorization: $\prod_{i=1}^{p-1} (x - \zeta_p^i) = \sum_{i=0}^{p-1} x^i$. -/
theorem prod_sub_zeta_pow (x : ℤ) :
    have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
      CyclotomicField.isCyclotomicExtension p ℚ
    ∏ i ∈ Finset.Ico 1 p,
      ((x : 𝓞 (CyclotomicField p ℚ)) -
        (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger ^ i) =
      ((∑ i ∈ Finset.range p, x ^ i : ℤ) : 𝓞 (CyclotomicField p ℚ)) := by
  dsimp only
  have _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have hprim : IsPrimitiveRoot (ζ₀ p) p :=
    (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger_isPrimitiveRoot
  have heval := congrArg (Polynomial.evalRingHom (x : OK p)) <|
    show ∏ η ∈ primitiveRoots p (OK p), (Polynomial.X - Polynomial.C η) =
      ∑ i ∈ Finset.range p, (Polynomial.X : Polynomial (OK p)) ^ i by
      rw [← Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim,
        Polynomial.cyclotomic_prime (OK p) p]
  simp only [map_prod, map_sum, map_sub, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X,
    Polynomial.eval_C] at heval
  have hbij : ∏ i ∈ Finset.Ico 1 p, ((x : OK p) - ζ₀ p ^ i) =
      ∏ η ∈ primitiveRoots p (OK p), ((x : OK p) - η) := by
    refine Finset.prod_bij (fun i _ ↦ ζ₀ p ^ i)
      (fun i hi ↦ (mem_primitiveRoots hp.out.pos).mpr <| hprim.pow_of_coprime i <|
        ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr <|
          Nat.not_dvd_of_pos_of_lt (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2).symm)
      (fun _ hi _ hj hij ↦ hprim.pow_inj (Finset.mem_Ico.mp hi).2 (Finset.mem_Ico.mp hj).2 hij)
      (fun η hη ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨i, hi_lt, hi_cop, hi_eq⟩ :=
      hprim.isPrimitiveRoot_iff.mp ((mem_primitiveRoots hp.out.pos).mp hη)
    have hi_pos : 1 ≤ i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      subst hi0; simp [hp.out.ne_one] at hi_cop
    exact ⟨i, Finset.mem_Ico.mpr ⟨hi_pos, hi_lt⟩, hi_eq⟩
  change ∏ i ∈ Finset.Ico 1 p, ((x : OK p) - ζ₀ p ^ i) = _; rw [hbij, heval]; push_cast; rfl

/-- The Galois norm `galPow (fun _ ↦ 1) (x - ζ_p)` equals $\sum_{i=0}^{p-1} x^i$. -/
theorem galPow_one_sub_zeta (x : ℤ) :
    have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
      CyclotomicField.isCyclotomicExtension p ℚ
    galPow (fun _ ↦ 1)
      ((x : 𝓞 (CyclotomicField p ℚ)) -
        (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger) =
      ((∑ i ∈ Finset.range p, x ^ i : ℤ) : 𝓞 (CyclotomicField p ℚ)) := by
  dsimp only
  have _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  change galPow (fun _ ↦ 1) ((x : OK p) - ζ₀ p) = _; rw [galPow_def, ← prod_sub_zeta_pow x]
  refine Finset.prod_bij (fun τ _ ↦ ((galZMod p τ⁻¹ : (ZMod p)ˣ) : ZMod p).val)
    (fun τ _ ↦ Finset.mem_Ico.mpr ⟨val_galZMod_pos τ⁻¹, ZMod.val_lt _⟩)
    (fun _ _ _ _ h ↦ inv_injective ((galZMod p).injective (Units.ext (ZMod.val_injective p h))))
    (fun i hi ↦ ?_) (fun τ _ ↦ by
      rw [pow_one, smul_sub, gal_smul_intCast]
      exact congrArg ((x : OK p) - ·) (galEquivZMod_smul_of_pow_eq p _ τ⁻¹ zetaInt_pow_eq_one))
  rw [Finset.mem_Ico] at hi
  have hcop : i.Coprime p :=
    ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr (Nat.not_dvd_of_pos_of_lt hi.1 hi.2)).symm
  exact ⟨((galZMod p).symm (ZMod.unitOfCoprime i hcop))⁻¹, Finset.mem_univ _,
    by simp [Nat.mod_eq_of_lt hi.2]⟩

private lemma span_one_sub_zeta_eq_span_zeta_sub_one :
    Ideal.span {1 - ζ₀ p} = Ideal.span {ζ₀ p - 1} := by
  rw [show (1 - ζ₀ p : OK p) = -(ζ₀ p - 1) by ring, Ideal.span_singleton_neg]

private lemma span_one_sub_zeta_pow_eq_span_p :
    Ideal.span {1 - ζ₀ p} ^ (p - 1) = Ideal.span {(p : OK p)} := by
  have _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  rw [span_one_sub_zeta_eq_span_zeta_sub_one, Ideal.span_singleton_pow]
  exact Ideal.span_singleton_eq_span_singleton.mpr
    (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p
      (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)))

private lemma span_one_sub_zeta_pow_i_eq {i : ℕ} (hi : i ∈ Finset.Ico 1 p) :
    Ideal.span {1 - ζ₀ p ^ i} = Ideal.span {1 - ζ₀ p} := by
  have _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  set hζ := IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ); rw [Finset.mem_Ico] at hi
  have hη : IsPrimitiveRoot ((hζ.toInteger : CyclotomicField p ℚ) ^ i) p := hζ.pow_of_coprime i
    ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr (Nat.not_dvd_of_pos_of_lt hi.1 hi.2)).symm
  have hassoc := IsCyclotomicExtension.Rat.associated_sub_one_of_isPrimitiveRoot p hζ hη
  rw [show hη.toInteger = ζ₀ p ^ i from Subtype.ext
    (by change (hζ.toInteger : CyclotomicField p ℚ) ^ i = ((ζ₀ p ^ i : OK p) : _); push_cast; rfl)]
    at hassoc
  rw [span_one_sub_zeta_eq_span_zeta_sub_one,
    show (1 - ζ₀ p ^ i : OK p) = -(ζ₀ p ^ i - 1) by ring, Ideal.span_singleton_neg]
  exact (Ideal.span_singleton_eq_span_singleton.mpr hassoc).symm

private lemma span_one_sub_zeta_isPrime : (Ideal.span {1 - ζ₀ p}).IsPrime := by
  have _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  rw [span_one_sub_zeta_eq_span_zeta_sub_one]
  exact IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one' p
    (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ))

private lemma span_one_sub_zeta_ne_bot : Ideal.span {1 - ζ₀ p} ≠ ⊥ := fun hbot ↦
  hp.out.ne_zero <| by
    have hpbot : Ideal.span {(p : OK p)} = ⊥ := by
      rw [← span_one_sub_zeta_pow_eq_span_p, hbot, ← Ideal.zero_eq_bot,
        zero_pow (Nat.sub_ne_zero_of_lt hp.out.one_lt)]
    exact_mod_cast Ideal.span_singleton_eq_bot.mp hpbot

private lemma exists_cofactor_sub_zeta_pow (hp3 : 3 ≤ p) {x : ℤ} (hpx : (p : ℤ) ∣ x - 1)
    {i : ℕ} (hi : i ∈ Finset.Ico 1 p) :
    ∃ B : Ideal (OK p), Ideal.span {(x : OK p) - ζ₀ p ^ i} = Ideal.span {1 - ζ₀ p} * B ∧
      IsCoprime B (Ideal.span {1 - ζ₀ p}) := by
  set 𝔭 : Ideal (OK p) := Ideal.span {1 - ζ₀ p}
  have h𝔭_max : 𝔭.IsMaximal := span_one_sub_zeta_isPrime.isMaximal span_one_sub_zeta_ne_bot
  have hx1_sq : (x : OK p) - 1 ∈ 𝔭 ^ 2 := by
    obtain ⟨k, hk⟩ := hpx
    have hmem_p : (x : OK p) - 1 ∈ Ideal.span {(p : OK p)} := Ideal.mem_span_singleton.mpr
      ⟨(k : OK p), by simpa using congrArg (Int.cast (R := OK p)) hk⟩
    rw [← span_one_sub_zeta_pow_eq_span_p] at hmem_p
    exact Ideal.pow_le_pow_right (by omega : 2 ≤ p - 1) hmem_p
  have hmem1 : 1 - ζ₀ p ^ i ∈ 𝔭 := by
    change 1 - ζ₀ p ^ i ∈ Ideal.span {1 - ζ₀ p}
    rw [← span_one_sub_zeta_pow_i_eq hi]; exact Ideal.subset_span rfl
  obtain ⟨B, hB⟩ : 𝔭 ∣ Ideal.span {(x : OK p) - ζ₀ p ^ i} := Ideal.dvd_iff_le.mpr <|
    (Ideal.span_singleton_le_iff_mem 𝔭).mpr <| by
      rw [show (x : OK p) - ζ₀ p ^ i = ((x : OK p) - 1) + (1 - ζ₀ p ^ i) by ring]
      exact 𝔭.add_mem (Ideal.pow_le_self (by decide) hx1_sq) hmem1
  refine ⟨B, hB, ?_⟩; rw [Ideal.isCoprime_iff_sup_eq]; by_contra htop
  have hBle : B ≤ 𝔭 := le_trans le_sup_left (h𝔭_max.eq_of_le htop le_sup_right).symm.le
  have h1_mem_sq : 1 - ζ₀ p ^ i ∈ 𝔭 ^ 2 := by
    rw [show 1 - ζ₀ p ^ i = ((x : OK p) - ζ₀ p ^ i) - ((x : OK p) - 1) by ring]
    exact (𝔭 ^ 2).sub_mem ((by rw [hB, sq]; exact Ideal.mul_mono_right hBle :
      Ideal.span {_} ≤ 𝔭 ^ 2) (Ideal.subset_span rfl)) hx1_sq
  obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.mpr <| show 𝔭 ≤ 𝔭 ^ 2 by
    change Ideal.span {1 - ζ₀ p} ≤ 𝔭 ^ 2; rw [← span_one_sub_zeta_pow_i_eq hi]
    exact (Ideal.span_singleton_le_iff_mem (𝔭 ^ 2)).mpr h1_mem_sq
  have h1 : (1 : Ideal (OK p)) = 𝔭 * C :=
    mul_left_cancel₀ (by rw [Ideal.zero_eq_bot]; exact span_one_sub_zeta_ne_bot)
      (by rw [mul_one, ← mul_assoc, ← sq, ← hC])
  exact span_one_sub_zeta_isPrime.ne_top
    (top_unique (by rw [← Ideal.one_eq_top, h1]; exact Ideal.mul_le_left))

private lemma isCoprime_cofactors_of_lt {x : ℤ} {i j : ℕ}
    (hi : i ∈ Finset.Ico 1 p) (hj : j ∈ Finset.Ico 1 p) (hij : i < j) {Bi Bj : Ideal (OK p)}
    (hBi : Ideal.span {(x : OK p) - ζ₀ p ^ i} = Ideal.span {1 - ζ₀ p} * Bi)
    (hBj : Ideal.span {(x : OK p) - ζ₀ p ^ j} = Ideal.span {1 - ζ₀ p} * Bj)
    (hcop : IsCoprime Bi (Ideal.span {1 - ζ₀ p})) : IsCoprime Bi Bj := by
  have hζp : ζ₀ p ^ p = 1 := zetaInt_pow_eq_one
  rw [Ideal.isCoprime_iff_sup_eq]; by_contra htop
  obtain ⟨𝔮, h𝔮_max, hle⟩ := Ideal.exists_le_maximal (Bi ⊔ Bj) htop
  have hBi_le : Bi ≤ 𝔮 := le_trans le_sup_left hle
  have hdiff_in : ζ₀ p ^ j - ζ₀ p ^ i ∈ 𝔮 := by
    rw [show ζ₀ p ^ j - ζ₀ p ^ i = ((x : OK p) - ζ₀ p ^ i) - ((x : OK p) - ζ₀ p ^ j) by ring]
    exact 𝔮.sub_mem (hBi_le (Ideal.mul_le_right (hBi ▸ Ideal.subset_span rfl)))
      ((le_trans le_sup_right hle) (Ideal.mul_le_right (hBj ▸ Ideal.subset_span rfl)))
  rw [Finset.mem_Ico] at hi hj
  have h𝔭_le_𝔮 : Ideal.span {1 - ζ₀ p} ≤ 𝔮 := by
    rw [← span_one_sub_zeta_pow_i_eq (i := j - i) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
      Ideal.span_singleton_le_iff_mem]
    have h1 : ζ₀ p ^ (p - i) * ζ₀ p ^ i = 1 := by rw [← pow_add, Nat.sub_add_cancel hi.2.le, hζp]
    have h2 : ζ₀ p ^ (p - i) * ζ₀ p ^ j = ζ₀ p ^ (j - i) := by
      rw [← pow_add, show p - i + j = p + (j - i) by omega, pow_add, hζp, one_mul]
    rw [show 1 - ζ₀ p ^ (j - i) = -(ζ₀ p ^ (p - i)) * (ζ₀ p ^ j - ζ₀ p ^ i) by
      linear_combination -h1 + h2]
    exact 𝔮.mul_mem_left _ hdiff_in
  exact h𝔮_max.ne_top (top_unique (Ideal.isCoprime_iff_sup_eq.mp hcop ▸ sup_le hBi_le h𝔭_le_𝔮))

private lemma exists_ideal_pow_of_prod_coprime {R : Type*} [CommRing R] [IsDedekindDomain R]
    {ι : Type*} {s : Finset ι} {B : ι → Ideal R} {U : Ideal R} {q : ℕ}
    (hU : U ≠ ⊥) (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (B i) (B j))
    (hprod : ∏ i ∈ s, B i = U ^ q) {i₀ : ι} (hi₀ : i₀ ∈ s) : ∃ A : Ideal R, B i₀ = A ^ q := by
  classical
  have hBi_ne : ∀ i ∈ s, B i ≠ 0 := fun i hi h0 ↦
    pow_ne_zero q (by rwa [Ideal.zero_eq_bot]) (hprod ▸ Finset.prod_eq_zero hi h0)
  have hnf_prod : ∀ t : Finset ι, (∀ i ∈ t, B i ≠ 0) →
      normalizedFactors (∏ i ∈ t, B i) = ∑ i ∈ t, normalizedFactors (B i) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _; rw [Finset.prod_empty, Finset.sum_empty, normalizedFactors_one]
    | insert a t ha ih =>
      intro ht; have ht0 : ∀ i ∈ t, B i ≠ 0 := fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        normalizedFactors_mul (ht a (Finset.mem_insert_self a t))
          (Finset.prod_ne_zero_iff.mpr ht0), ih ht0]
  have hcount_dvd : ∀ P ∈ normalizedFactors (B i₀),
      q ∣ Multiset.count P (normalizedFactors (B i₀)) := by
    intro P hP; have hPprime : Prime P := prime_of_normalized_factor P hP
    have hP_isPrime : P.IsPrime :=
      (Ideal.prime_iff_isPrime (by rw [← Ideal.zero_eq_bot]; exact hPprime.ne_zero)).mp hPprime
    have hcnt := congrArg (Multiset.count P) (show ∑ i ∈ s, normalizedFactors (B i) =
      q • normalizedFactors U by rw [← hnf_prod s hBi_ne, hprod, normalizedFactors_pow])
    simp only [Multiset.count_sum', Multiset.count_nsmul] at hcnt
    rw [Finset.sum_eq_single i₀] at hcnt
    · exact ⟨Multiset.count P (normalizedFactors U), hcnt⟩
    · intro j hj hne
      refine Multiset.count_eq_zero_of_notMem fun hPj ↦ hP_isPrime.ne_top (top_unique ?_)
      rw [← Ideal.isCoprime_iff_sup_eq.mp (hcop i₀ hi₀ j hj hne.symm)]
      exact sup_le (Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hP))
        (Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hPj))
    · exact fun hni ↦ absurd hi₀ hni
  let M : Multiset (Ideal R) := normalizedFactors (B i₀)
  refine ⟨∏ P ∈ M.toFinset, P ^ (Multiset.count P M / q), ?_⟩
  calc B i₀ = M.prod := (Ideal.prod_normalizedFactors_eq_self (hBi_ne i₀ hi₀)).symm
    _ = ∏ P ∈ M.toFinset, P ^ Multiset.count P M := by
        conv_lhs => rw [← Multiset.toFinset_sum_count_nsmul_eq M]
        rw [Multiset.prod_sum]
        exact Finset.prod_congr rfl fun P _ ↦ by rw [Multiset.prod_nsmul, Multiset.prod_singleton]
    _ = (∏ P ∈ M.toFinset, P ^ (Multiset.count P M / q)) ^ q := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun P hP ↦ by
          rw [← pow_mul, Nat.div_mul_cancel (hcount_dvd P (Multiset.mem_toFinset.mp hP))]

/-- **Cyclotomic ideal factorization for Catalan's equation**: for an odd prime $p \ge 3$,
$q \ge 1$, and integers $x, u$ with $p \mid (x - 1)$, $u \ne 0$, and
$\sum_{i=0}^{p-1} x^i = p u^q$, there exists a nonzero ideal $\mathfrak{A}$ with
$(x - \zeta_p) = (1 - \zeta_p) \mathfrak{A}^q$, coprime to $(p)$ and to $(m)$ whenever
$\gcd(m, u) = 1$. -/
theorem exists_ideal_pow_of_catalan_factor (hp3 : 3 ≤ p) {q : ℕ} (hq : 1 ≤ q)
    {x u : ℤ} (hpx : (p : ℤ) ∣ x - 1) (hu : u ≠ 0)
    (hsum : ∑ i ∈ Finset.range p, x ^ i = p * u ^ q) :
    have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
      CyclotomicField.isCyclotomicExtension p ℚ
    let ζ := (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger
    ∃ 𝔄 : Ideal (𝓞 (CyclotomicField p ℚ)), 𝔄 ≠ ⊥ ∧
      Ideal.span {(x : 𝓞 (CyclotomicField p ℚ)) - ζ} = Ideal.span {1 - ζ} * 𝔄 ^ q ∧
      IsCoprime 𝔄 (Ideal.span {(p : 𝓞 (CyclotomicField p ℚ))}) ∧
      ∀ m : ℤ, IsCoprime m u → IsCoprime 𝔄 (Ideal.span {(m : 𝓞 (CyclotomicField p ℚ))}) := by
  dsimp only; set 𝔭 : Ideal (OK p) := Ideal.span {1 - ζ₀ p}
  have hfactor : ∀ i : ℕ, ∃ B : Ideal (OK p), i ∈ Finset.Ico 1 p →
      Ideal.span {(x : OK p) - ζ₀ p ^ i} = 𝔭 * B ∧ IsCoprime B 𝔭 := fun i ↦ by
    by_cases hi : i ∈ Finset.Ico 1 p
    · obtain ⟨B, h1, h2⟩ := exists_cofactor_sub_zeta_pow hp3 hpx hi; exact ⟨B, fun _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨1, fun h ↦ absurd h hi⟩
  choose B' hB' using hfactor
  have hB'_pair : ∀ i ∈ Finset.Ico 1 p, ∀ j ∈ Finset.Ico 1 p, i ≠ j →
      IsCoprime (B' i) (B' j) := fun i hi j hj hne ↦ (lt_or_gt_of_ne hne).elim
    (fun hij ↦ isCoprime_cofactors_of_lt hi hj hij (hB' i hi).1 (hB' j hj).1 (hB' i hi).2)
    (fun hji ↦ (isCoprime_cofactors_of_lt hj hi hji (hB' j hj).1 (hB' i hi).1 (hB' j hj).2).symm)
  have hprod_B' : ∏ i ∈ Finset.Ico 1 p, B' i = Ideal.span {(u : OK p)} ^ q := by
    refine mul_left_cancel₀ (a := 𝔭 ^ (p - 1))
      (pow_ne_zero (p - 1) (by rw [Ideal.zero_eq_bot]; exact span_one_sub_zeta_ne_bot)) ?_
    calc 𝔭 ^ (p - 1) * ∏ i ∈ Finset.Ico 1 p, B' i
        = ∏ i ∈ Finset.Ico 1 p, (𝔭 * B' i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
      _ = ∏ i ∈ Finset.Ico 1 p, Ideal.span {(x : OK p) - ζ₀ p ^ i} :=
          Finset.prod_congr rfl fun i hi ↦ (hB' i hi).1.symm
      _ = Ideal.span {(p : OK p)} * Ideal.span {(u : OK p)} ^ q := by
          rw [Ideal.prod_span_singleton, prod_sub_zeta_pow, hsum]; push_cast
          rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
      _ = 𝔭 ^ (p - 1) * Ideal.span {(u : OK p)} ^ q := by rw [span_one_sub_zeta_pow_eq_span_p]
  have hu_ne : Ideal.span {(u : OK p)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hu
  have h1_mem : (1 : ℕ) ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  obtain ⟨𝔄, h𝔄⟩ := exists_ideal_pow_of_prod_coprime hu_ne hB'_pair hprod_B' h1_mem
  refine ⟨𝔄, fun hbot ↦ pow_ne_zero q (by rwa [Ideal.zero_eq_bot]) <| hprod_B' ▸
      Finset.prod_eq_zero h1_mem (by rw [h𝔄, hbot, ← Ideal.zero_eq_bot, zero_pow (by omega)]),
    by have h1 := (hB' 1 h1_mem).1; rwa [pow_one, h𝔄] at h1,
    by rw [← span_one_sub_zeta_pow_eq_span_p]
       exact ((IsCoprime.pow_left_iff (by omega)).mp (h𝔄 ▸ (hB' 1 h1_mem).2)).pow_right, ?_⟩
  intro m hmu
  have hcop_prod : IsCoprime (∏ i ∈ Finset.Ico 1 p, B' i) (Ideal.span {(m : OK p)}) :=
    hprod_B' ▸ ((Ideal.isCoprime_span_singleton_iff (u : OK p) (m : OK p)).mpr
      (hmu.symm.map (Int.castRingHom (OK p)))).pow_left
  obtain ⟨C, hC⟩ := Finset.dvd_prod_of_mem B' h1_mem; rw [hC, h𝔄] at hcop_prod
  exact (IsCoprime.pow_left_iff (by omega)).mp (IsCoprime.of_mul_left_left hcop_prod)
end IdealFactorization

/-! ### 3. Stickelberger-Unit Extraction Theorems -/

section StickelbergerExtraction
variable {p : ℕ} [hp : Fact p.Prime]
private lemma smul_span_one_sub_zeta (σ : GalP p) :
    σ • Ideal.span {1 - ζ₀ p} = Ideal.span {1 - ζ₀ p} := by
  have _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  rw [Ideal.pointwise_smul_def, Ideal.map_span, Set.image_singleton]
  change Ideal.span {σ • (1 - ζ₀ p)} = Ideal.span {1 - ζ₀ p}
  rw [smul_sub, show σ • (1 : OK p) = 1 from map_one (MulSemiringAction.toRingHom _ _ σ),
    galEquivZMod_smul_of_pow_eq p _ σ zetaInt_pow_eq_one]
  exact span_one_sub_zeta_pow_i_eq (Finset.mem_Ico.mpr ⟨val_galZMod_pos σ, ZMod.val_lt _⟩)

private lemma cyclotomicComplexConj_smul_zeta :
    conjGal p • ζ₀ p = ζ₀ p ^ (p - 1) := by
  have _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  rw [galEquivZMod_smul_of_pow_eq p _ (conjGal p) zetaInt_pow_eq_one,
    conjGal, galZMod, MulEquiv.apply_symm_apply]
  congr 1; rw [Units.val_neg, Units.val_one, ZMod.neg_val,
    ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, ZMod.val_one]

private lemma cyclotomicComplexConj_mul_self :
    conjGal p * conjGal p = 1 := by
  apply (galZMod p).injective
  rw [map_mul, conjGal, MulEquiv.apply_symm_apply, map_one]; simp

private lemma cyclotomicComplexConj_smul_zeta_pow_mul (r : ℕ) :
    (conjGal p • (ζ₀ p ^ r)) * ζ₀ p ^ r = 1 := by
  rw [gal_smul_pow, cyclotomicComplexConj_smul_zeta, ← mul_pow, ← pow_succ,
    Nat.sub_add_cancel hp.out.pos, zetaInt_pow_eq_one, one_pow]

private lemma cyclotomicComplexConj_smul_maximalRealMap
    (x : 𝓞 (maximalRealSubfield (CyclotomicField p ℚ))) :
    conjGal p • NumberField.RingOfIntegers.mapRingHom
        (maximalRealSubfield (CyclotomicField p ℚ)).subtype x =
      NumberField.RingOfIntegers.mapRingHom
        (maximalRealSubfield (CyclotomicField p ℚ)).subtype x := by
  have _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  apply NumberField.RingOfIntegers.coe_injective
  exact (TauCeti.IsCyclotomicExtension.Rat.galEquivZMod_symm_neg_one_apply_eq_self_iff
    (n := p) ((x : maximalRealSubfield (CyclotomicField p ℚ)) : CyclotomicField p ℚ)).mpr
    (x : maximalRealSubfield (CyclotomicField p ℚ)).2

private lemma exists_unit_mul_of_span_eq {R : Type*} [CommRing R] [IsDomain R] {a b : R}
    (h : Ideal.span {a} = Ideal.span {b}) : ∃ u : Rˣ, a = (u : R) * b := by
  obtain ⟨ε, hε⟩ := Ideal.span_singleton_eq_span_singleton.mp h
  exact ⟨ε⁻¹, by rw [← hε, mul_comm (ε⁻¹ : Rˣ).val, mul_assoc,
    show (ε : R) * (ε⁻¹ : Rˣ).val = 1 from by change ((ε * ε⁻¹ : Rˣ) : R) = 1; simp, mul_one]⟩

private lemma exists_stickelberger_factor (hp3 : 3 ≤ p) {q : ℕ} (hq : 1 ≤ q)
    {x u : ℤ} (hpx : (p : ℤ) ∣ x - 1) (hu : u ≠ 0)
    (hsum : ∑ i ∈ Finset.range p, x ^ i = p * u ^ q) {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p) :
    ∃ β : OK p, β ≠ 0 ∧ IsCoprime (Ideal.span {β}) (Ideal.span {(p : OK p)}) ∧
      (∀ m : ℤ, IsCoprime m u → IsCoprime (Ideal.span {β}) (Ideal.span {(m : OK p)})) ∧
      Ideal.span {galPow (stickelbergerCoeff p c) ((x : OK p) - ζ₀ p)} =
        Ideal.span {1 - ζ₀ p} ^ (∑ τ, stickelbergerCoeff p c τ) * Ideal.span {β} ^ q := by
  obtain ⟨𝔄, h𝔄_ne, h𝔄_fac, h𝔄_p, h𝔄_m⟩ := exists_ideal_pow_of_catalan_factor hp3 hq hpx hu hsum
  obtain ⟨β, hβ_ne, hβ_span⟩ := exists_span_eq_idealGalPow_stickelberger hc1 hcp h𝔄_ne
  refine ⟨β, hβ_ne, hβ_span ▸ idealGalPow_isCoprime_span_intCast _ h𝔄_p,
    fun m hm ↦ hβ_span ▸ idealGalPow_isCoprime_span_intCast _ (h𝔄_m m hm), ?_⟩
  rw [← idealGalPow_span_singleton, h𝔄_fac, idealGalPow_mul, idealGalPow_pow, hβ_span]
  congr 1; rw [idealGalPow_def]; simp_rw [smul_span_one_sub_zeta]; rw [Finset.prod_pow_eq_pow_sum]

/-- **Minus-part Stickelberger unit extraction**: for an odd prime $p \ge 3$, $q \ge 1$,
$1 \le c < p$, and integers $x, u$ with $p \mid (x - 1)$, $u \ne 0$, and
$\sum_{i=0}^{p-1} x^i = p u^q$, there exist $s \in \{1, -1\}$, $r \in \mathbb{N}$, and nonzero
$\beta \in \mathcal{O}_{\mathbb{Q}(\zeta_p)}$, coprime to $p$ and to every $m$ coprime to $u$,
with $(x - \zeta_p)^{\theta_c} (\iota \beta)^q =
  s \zeta_p^r (x - \zeta_p^{p-1})^{\theta_c} \beta^q$. -/
theorem exists_minus_stickelberger_pow_eq (hp3 : 3 ≤ p) {q : ℕ} (hq : 1 ≤ q)
    {x u : ℤ} (hpx : (p : ℤ) ∣ x - 1) (hu : u ≠ 0)
    (hsum : ∑ i ∈ Finset.range p, x ^ i = p * u ^ q) {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p) :
    have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
      CyclotomicField.isCyclotomicExtension p ℚ
    let ζ := (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger
    ∃ (s : ℤ) (r : ℕ) (β : 𝓞 (CyclotomicField p ℚ)), (s = 1 ∨ s = -1) ∧ β ≠ 0 ∧
      IsCoprime (Ideal.span {β}) (Ideal.span {(p : 𝓞 (CyclotomicField p ℚ))}) ∧
      (∀ m : ℤ, IsCoprime m u →
        IsCoprime (Ideal.span {β}) (Ideal.span {(m : 𝓞 (CyclotomicField p ℚ))})) ∧
      galPow (stickelbergerCoeff p c) ((x : 𝓞 (CyclotomicField p ℚ)) - ζ) *
          ((galEquivZMod p (CyclotomicField p ℚ)).symm (-1) • β) ^ q =
        (s : 𝓞 (CyclotomicField p ℚ)) * ζ ^ r *
          galPow (stickelbergerCoeff p c) ((x : 𝓞 (CyclotomicField p ℚ)) - ζ ^ (p - 1)) *
            β ^ q := by
  dsimp only; set 𝔭 : Ideal (OK p) := Ideal.span {1 - ζ₀ p}
  set θ := stickelbergerCoeff p c; set ι := conjGal p
  obtain ⟨β, hβ_ne, hβ_p, hβ_m, hspan_pos⟩ :=
    exists_stickelberger_factor hp3 hq hpx hu hsum hc1 hcp
  have hι_sub : ι • ((x : OK p) - ζ₀ p) = (x : OK p) - ζ₀ p ^ (p - 1) := by
    rw [smul_sub, gal_smul_intCast, cyclotomicComplexConj_smul_zeta]
  have hspan_neg : Ideal.span {galPow θ ((x : OK p) - ζ₀ p ^ (p - 1))} =
      𝔭 ^ (∑ τ, θ τ) * Ideal.span {ι • β} ^ q := by
    rw [← hι_sub, ← smul_galPow]; have h1 := congrArg (fun I : Ideal (OK p) ↦ ι • I) hspan_pos
    have hsm : ∀ z : OK p, ι • Ideal.span {z} = Ideal.span {ι • z} := fun z ↦ by
      rw [Ideal.pointwise_smul_def, Ideal.map_span, Set.image_singleton]; rfl
    rw [hsm, Ideal.pointwise_smul_def, Ideal.map_mul, Ideal.map_pow, Ideal.map_pow,
      ← Ideal.pointwise_smul_def, ← Ideal.pointwise_smul_def, smul_span_one_sub_zeta, hsm] at h1
    exact h1
  obtain ⟨u₀, hu₀_eq⟩ := exists_unit_mul_of_span_eq (show
      Ideal.span {galPow θ ((x : OK p) - ζ₀ p) * (ι • β) ^ q} =
        Ideal.span {galPow θ ((x : OK p) - ζ₀ p ^ (p - 1)) * β ^ q} by
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
      ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow, hspan_pos, hspan_neg]; ring)
  have hι_sq : ∀ z : OK p, ι • (ι • z) = z := fun z ↦ by
    rw [smul_smul, cyclotomicComplexConj_mul_self, one_smul]
  have hrhs_ne : galPow θ ((x : OK p) - ζ₀ p ^ (p - 1)) * β ^ q ≠ 0 := by
    refine mul_ne_zero ?_ (pow_ne_zero q hβ_ne); rw [← hι_sub, ← smul_galPow]; intro h0
    have h1 := congrArg (fun z : OK p ↦ ι • z) h0
    rw [hι_sq, smul_zero, galPow_def, Finset.prod_eq_zero_iff] at h1; obtain ⟨τ, _, hτ⟩ := h1
    have hxζ : (x : OK p) - ζ₀ p = 0 := by
      have h2 := congrArg (fun z : OK p ↦ τ • z) (eq_zero_of_pow_eq_zero hτ)
      rwa [smul_smul, mul_inv_cancel, one_smul, smul_zero] at h2
    have hprod0 : ∏ i ∈ Finset.Ico 1 p, ((x : OK p) - ζ₀ p ^ i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) (by simpa using hxζ)
    rw [prod_sub_zeta_pow, hsum] at hprod0
    exact mul_ne_zero (by omega) (pow_ne_zero q hu) (by exact_mod_cast hprod0 : (p : ℤ) * u ^ q = 0)
  have hu₀_norm : (ι • (u₀ : OK p)) * (u₀ : OK p) = 1 := by
    have h1 := congrArg (fun z : OK p ↦ ι • z) hu₀_eq
    rw [smul_mul', smul_mul', smul_mul', gal_smul_pow, gal_smul_pow, smul_galPow, smul_galPow,
      hι_sub, hι_sq, show ι • ((x : OK p) - ζ₀ p ^ (p - 1)) = (x : OK p) - ζ₀ p by
        rw [← hι_sub, hι_sq], hu₀_eq] at h1
    exact (mul_right_cancel₀ hrhs_ne (by rw [one_mul, mul_assoc]; exact h1)).symm
  obtain ⟨r, w, hu₀_fac⟩ := units_cyclotomic_eq_mul_maximalReal hp3 u₀
  set w' : OK p := NumberField.RingOfIntegers.mapRingHom
    (maximalRealSubfield (CyclotomicField p ℚ)).subtype
    (w : 𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))
  have hw'_sq : w' ^ 2 = 1 := by
    rw [hu₀_fac, smul_mul', cyclotomicComplexConj_smul_maximalRealMap,
      show (ι • ζ₀ p ^ r * w') * (ζ₀ p ^ r * w') = ((ι • ζ₀ p ^ r) * ζ₀ p ^ r) * w' ^ 2 by ring,
      cyclotomicComplexConj_smul_zeta_pow_mul, one_mul] at hu₀_norm; exact hu₀_norm
  rcases mul_eq_zero.mp (by linear_combination hw'_sq : (w' - 1) * (w' + 1) = 0) with h1 | h2
  · exact ⟨1, r, β, Or.inl rfl, hβ_ne, hβ_p, hβ_m,
      by rw [hu₀_eq, hu₀_fac, sub_eq_zero.mp h1]; push_cast; ring⟩
  · exact ⟨-1, r, β, Or.inr rfl, hβ_ne, hβ_p, hβ_m,
      by rw [hu₀_eq, hu₀_fac, eq_neg_of_add_eq_zero_left h2]; push_cast; ring⟩

/-- **Even-weight Stickelberger unit extraction**: for an odd prime $p \ge 3$, odd $q$, and
integers $x, u$ with $p \mid (x - 1)$, $u \ne 0$, and $\sum_{i=0}^{p-1} x^i = p u^q$, there exist
$r \in \mathbb{N}$ and nonzero $\gamma \in \mathcal{O}_{\mathbb{Q}(\zeta_p)}$, coprime to $p$
and to every $m$ coprime to $u$, with $(x - \zeta_p)^{2\theta_2} = \zeta_p^r p \gamma^q$. -/
theorem exists_even_weight_stickelberger_pow_eq (hp3 : 3 ≤ p) {q : ℕ} (hq : Odd q)
    {x u : ℤ} (hpx : (p : ℤ) ∣ x - 1) (hu : u ≠ 0)
    (hsum : ∑ i ∈ Finset.range p, x ^ i = p * u ^ q) :
    have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
      CyclotomicField.isCyclotomicExtension p ℚ
    let ζ := (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger
    ∃ (r : ℕ) (γ : 𝓞 (CyclotomicField p ℚ)), γ ≠ 0 ∧
      IsCoprime (Ideal.span {γ}) (Ideal.span {(p : 𝓞 (CyclotomicField p ℚ))}) ∧
      (∀ m : ℤ, IsCoprime m u →
        IsCoprime (Ideal.span {γ}) (Ideal.span {(m : 𝓞 (CyclotomicField p ℚ))})) ∧
      galPow (fun τ ↦ 2 * stickelbergerCoeff p 2 τ) ((x : 𝓞 (CyclotomicField p ℚ)) - ζ) =
        ζ ^ r * (p : 𝓞 (CyclotomicField p ℚ)) * γ ^ q := by
  dsimp only; set θ₂ := stickelbergerCoeff p 2; set θ := fun τ : GalP p ↦ 2 * θ₂ τ
  set ι := conjGal p; have hq1 : 1 ≤ q := by rcases hq with ⟨k, rfl⟩; omega
  obtain ⟨β, hβ_ne, hβ_p, hβ_m, hspan_θ₂⟩ :=
    exists_stickelberger_factor hp3 hq1 hpx hu hsum (c := 2) (by omega) (by omega)
  set β₂ : OK p := β ^ 2; have hβ₂_ne : β₂ ≠ 0 := pow_ne_zero 2 hβ_ne
  have hsum2 : (∑ τ : GalP p, θ₂ τ) * 2 = p - 1 := by
    rw [sum_stickelbergerCoeff hp3 (by omega) (by omega)]
    rcases hp.out.odd_of_ne_two (by omega) with ⟨m, rfl⟩; omega
  obtain ⟨u₀, hu₀_eq'⟩ := exists_unit_mul_of_span_eq (show
      Ideal.span {galPow θ ((x : OK p) - ζ₀ p)} = Ideal.span {(p : OK p) * β₂ ^ q} by
    rw [show θ = fun τ ↦ 2 * θ₂ τ from rfl, galPow_const_mul, ← Ideal.span_singleton_pow,
      hspan_θ₂, mul_pow, ← pow_mul, hsum2, span_one_sub_zeta_pow_eq_span_p, ← pow_mul,
      mul_comm q 2, pow_mul, Ideal.span_singleton_pow, Ideal.span_singleton_pow,
      Ideal.span_singleton_mul_span_singleton])
  have hu₀_eq : galPow θ ((x : OK p) - ζ₀ p) = (u₀ : OK p) * (p : OK p) * β₂ ^ q := by
    rw [hu₀_eq', mul_assoc]
  obtain ⟨r, w, hu₀_fac⟩ := units_cyclotomic_eq_mul_maximalReal hp3 u₀
  set W : (OK p)ˣ := Units.map (NumberField.RingOfIntegers.mapRingHom
    (maximalRealSubfield (CyclotomicField p ℚ)).subtype).toMonoidHom w
  have hW_real : ι • (W : OK p) = (W : OK p) := cyclotomicComplexConj_smul_maximalRealMap _
  have hu₀_fac' : (u₀ : OK p) = ζ₀ p ^ r * (W : OK p) := hu₀_fac
  have hnorm_lhs : galPow θ ((x : OK p) - ζ₀ p) * (ι • galPow θ ((x : OK p) - ζ₀ p)) =
      (p : OK p) ^ 2 * ((u : OK p) ^ 2) ^ q := by
    rw [smul_galPow_eq_shift, ← galPow_add]
    have hexp : (fun τ : GalP p ↦ θ τ + θ (ι * τ)) = fun _ ↦ 2 * 1 := by
      ext τ; have h := stickelbergerCoeff_add_conj (p := p) (c := 2) (by omega) (by omega) τ
      simp only [θ, θ₂, ι, conjGal, galZMod] at h ⊢; omega
    rw [hexp, galPow_const_mul, galPow_one_sub_zeta, hsum]; push_cast; ring
  have hnorm_rhs : galPow θ ((x : OK p) - ζ₀ p) * (ι • galPow θ ((x : OK p) - ζ₀ p)) =
      (p : OK p) ^ 2 * ((W : OK p) ^ 2 * (β₂ * (ι • β₂)) ^ q) := by
    conv_lhs => rw [hu₀_eq, hu₀_fac']
    rw [smul_mul', smul_mul', smul_mul', gal_smul_pow _ β₂ q, hW_real,
      show ι • (p : OK p) = (p : OK p) from map_natCast (MulSemiringAction.toRingHom _ _ ι) p]
    calc (ζ₀ p ^ r * (W : OK p) * (p : OK p) * β₂ ^ q) *
          ((ι • ζ₀ p ^ r) * (W : OK p) * (p : OK p) * (ι • β₂) ^ q)
        = ((ι • ζ₀ p ^ r) * ζ₀ p ^ r) *
            ((p : OK p) ^ 2 * ((W : OK p) ^ 2 * (β₂ * (ι • β₂)) ^ q)) := by rw [mul_pow]; ring
      _ = _ := by rw [cyclotomicComplexConj_smul_zeta_pow_mul, one_mul]
  have hWsq_eq : (W : OK p) ^ 2 * (β₂ * (ι • β₂)) ^ q = ((u : OK p) ^ 2) ^ q :=
    (mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hp.out.ne_zero))
      (hnorm_lhs.symm.trans hnorm_rhs)).symm
  have hβ₂_conj_ne : ι • β₂ ≠ 0 := fun h0 ↦ hβ₂_ne <| by
    have := congrArg (fun z : OK p ↦ ι • z) h0
    rwa [smul_smul, cyclotomicComplexConj_mul_self, one_smul, smul_zero] at this
  let t : CyclotomicField p ℚ := ((u : OK p) ^ 2 : OK p) / ((β₂ * (ι • β₂) : OK p) : _)
  have ht_pow : t ^ q = (((W : OK p) ^ 2 : OK p) : CyclotomicField p ℚ) := by
    rw [div_pow, div_eq_iff (pow_ne_zero q (by exact_mod_cast mul_ne_zero hβ₂_ne hβ₂_conj_ne))]
    simpa [map_mul, map_pow] using (congrArg (algebraMap (OK p) (CyclotomicField p ℚ)) hWsq_eq).symm
  let η : OK p := ⟨t, IsIntegral.of_pow (by omega : 0 < q) (ht_pow ▸ ((W : OK p) ^ 2).2)⟩
  have hη_pow : η ^ q = (W : OK p) ^ 2 :=
    NumberField.RingOfIntegers.coe_injective (by rw [map_pow]; exact ht_pow)
  obtain ⟨H, hH⟩ : IsUnit η := (isUnit_pow_iff (by omega : q ≠ 0)).mp (hη_pow ▸ (W ^ 2).isUnit)
  have hH_pow : H ^ q = W ^ 2 := Units.ext (by simpa [hH] using hη_pow)
  rcases hq with ⟨k, rfl⟩; let V : (OK p)ˣ := H ^ (k + 1) * W⁻¹
  have hV_pow : V ^ (2 * k + 1) = W := by
    calc V ^ (2 * k + 1)
        = (H ^ (2 * k + 1)) ^ (k + 1) * (W ^ (2 * k + 1))⁻¹ := by
          rw [mul_pow, ← pow_mul, mul_comm (k + 1), pow_mul, inv_pow]
      _ = W ^ (2 * k + 1 + 1) * (W ^ (2 * k + 1))⁻¹ := by
          rw [hH_pow, ← pow_mul, show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
      _ = W := by rw [pow_succ, mul_assoc, mul_comm W, ← mul_assoc, mul_inv_cancel, one_mul]
  set γ : OK p := (V : OK p) * β₂
  have hγ_span : Ideal.span {γ} = Ideal.span {β} ^ 2 := by
    rw [Ideal.span_singleton_pow]
    exact Ideal.span_singleton_eq_span_singleton.mpr
      ⟨V⁻¹, by simp [γ, β₂, mul_comm (V : OK p), mul_assoc]⟩
  refine ⟨r, γ, mul_ne_zero V.ne_zero hβ₂_ne, hγ_span ▸ hβ_p.pow_left,
    fun m hm ↦ hγ_span ▸ (hβ_m m hm).pow_left, ?_⟩
  rw [hu₀_eq, hu₀_fac', ← hV_pow, show ((V ^ (2 * k + 1) : (OK p)ˣ) : OK p) =
    (V : OK p) ^ (2 * k + 1) by push_cast; rfl]
  change ζ₀ p ^ r * (V : OK p) ^ (2 * k + 1) * (p : OK p) * β₂ ^ (2 * k + 1) =
    ζ₀ p ^ r * (p : OK p) * ((V : OK p) * β₂) ^ (2 * k + 1)
  rw [mul_pow]; ring
end StickelbergerExtraction

/-! ### 4. Non-Degenerate Witnesses at $p = 3$ -/

section Witnesses
private instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Explicit Stickelberger coefficient at $p = 3$, $c = 2$, $\tau = 1$. -/
theorem stickelbergerCoeff_three_two_one :
    stickelbergerCoeff 3 2 (1 : Gal(CyclotomicField 3 ℚ / ℚ)) = 0 := by
  have _ : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  rw [stickelbergerCoeff_def, map_one]; decide

/-- Explicit Stickelberger coefficient at $p = 3$, $c = 2$, $\tau = \iota$. -/
theorem stickelbergerCoeff_three_two_conj :
    have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
      CyclotomicField.isCyclotomicExtension 3 ℚ
    stickelbergerCoeff 3 2 ((galEquivZMod 3 (CyclotomicField 3 ℚ)).symm (-1)) = 1 := by
  have h := stickelbergerCoeff_add_conj (p := 3) (c := 2) (by decide) (by decide) 1
  dsimp only at h ⊢; rw [mul_one, stickelbergerCoeff_three_two_one] at h; omega

/-- Explicit total weight $\sum_{\tau} \theta_2(\tau) = 1$ at $p = 3$. -/
theorem sum_stickelbergerCoeff_three_two :
    ∑ τ : Gal(CyclotomicField 3 ℚ / ℚ), stickelbergerCoeff 3 2 τ = 1 := by
  rw [sum_stickelbergerCoeff (p := 3) (by decide) (by decide) (by decide)]

/-- Non-degenerate witness at $(p, q, x, u) = (3, 2, 22, 13)$ for
`exists_ideal_pow_of_catalan_factor` and `exists_minus_stickelberger_pow_eq`. -/
theorem witness_minus_stickelberger_three_two :
    have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
      CyclotomicField.isCyclotomicExtension 3 ℚ
    let ζ := (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger
    ∃ (s : ℤ) (r : ℕ) (β : 𝓞 (CyclotomicField 3 ℚ)), (s = 1 ∨ s = -1) ∧ β ≠ 0 ∧
      IsCoprime (Ideal.span {β}) (Ideal.span {(2 : 𝓞 (CyclotomicField 3 ℚ))}) ∧
      galPow (stickelbergerCoeff 3 2) ((22 : 𝓞 (CyclotomicField 3 ℚ)) - ζ) *
          ((galEquivZMod 3 (CyclotomicField 3 ℚ)).symm (-1) • β) ^ 2 =
        (s : 𝓞 (CyclotomicField 3 ℚ)) * ζ ^ r *
          galPow (stickelbergerCoeff 3 2) ((22 : 𝓞 (CyclotomicField 3 ℚ)) - ζ ^ 2) * β ^ 2 := by
  obtain ⟨s, r, β, hs, hβ_ne, _, hβ_m, heq⟩ :=
    exists_minus_stickelberger_pow_eq (p := 3) (q := 2) (x := 22) (u := 13) (c := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨s, r, β, hs, hβ_ne, hβ_m 2 (by decide), by simpa using heq⟩

/-- Non-degenerate witness at $(p, q, x, u) = (3, 3, -2, 1)$ for
`exists_even_weight_stickelberger_pow_eq`. -/
theorem witness_even_weight_stickelberger_three_three :
    have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
      CyclotomicField.isCyclotomicExtension 3 ℚ
    let ζ := (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger
    ∃ (r : ℕ) (γ : 𝓞 (CyclotomicField 3 ℚ)), γ ≠ 0 ∧
      IsCoprime (Ideal.span {γ}) (Ideal.span {(3 : 𝓞 (CyclotomicField 3 ℚ))}) ∧
      galPow (fun τ ↦ 2 * stickelbergerCoeff 3 2 τ) ((-2 : 𝓞 (CyclotomicField 3 ℚ)) - ζ) =
        ζ ^ r * (3 : 𝓞 (CyclotomicField 3 ℚ)) * γ ^ 3 := by
  obtain ⟨r, γ, hγ_ne, hγ_p, _, heq⟩ :=
    exists_even_weight_stickelberger_pow_eq (p := 3) (q := 3) (x := -2) (u := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨r, γ, hγ_ne, hγ_p, by simpa using heq⟩
end Witnesses

end CatalanFoundation
