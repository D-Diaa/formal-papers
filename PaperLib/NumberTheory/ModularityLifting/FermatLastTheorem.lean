module

public import PaperLib.Meta.Megatheorem
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.NumberTheory.FLT.Basic

import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import PaperLib.AlgebraicGeometry.AbelianVariety.MazurTorsion
import PaperLib.NumberTheory.GaloisDeformation.SemistableTameInertia
import PaperLib.NumberTheory.GaloisDeformation.SemistableWildInertia
import PaperLib.NumberTheory.GaloisDeformation.VeluTorsionDescent
import PaperLib.NumberTheory.ModularForms.HilbertNewformRat
import PaperLib.NumberTheory.ModularForms.RatHilbertBridge
import PaperLib.NumberTheory.ModularityLifting.EllipticModularityCorollaries
import PaperLib.NumberTheory.ModularityLifting.HilbertEllipticModularity
import TauCeti.AlgebraicGeometry.EllipticCurve.FreyCurve.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.FreyCurve.Conductor

/-!
# Fermat's Last Theorem (Wiles–Taylor–Wiles Theorem)

This module proves Fermat's Last Theorem (Wiles 1995; Taylor–Wiles 1995) directly on Mathlib's
`FermatLastTheorem`, `FermatLastTheoremFor`, and `FermatLastTheoremWith` as a
`@[megatheorem_corollary]` derived from conductor-level modularity over $\mathbb{Q}$
(`WeierstrassCurve.isModular_at_conductor`), Hilbert modular level lowering
(`WeierstrassCurve.hilbert_level_lowering`), and Mazur's rational torsion theorem
(`PaperLib.AlgebraicGeometry.AbelianVariety.mazur_torsion_corollaries`), via the
Frey–Hellegouarch elliptic curve, tame and wild inertia triviality, Vélu torsion descent, and
level-two Hilbert newform vanishing:

1. **Main theorem** (`fermatLastTheorem`): for every integer $n \ge 3$, the Fermat equation
   $a^n + b^n = c^n$ has no solution in nonzero natural numbers, proved as a
   `@[megatheorem_corollary]`.
2. **Standard corollaries over $\mathbb{N}$, $\mathbb{Z}$, and $\mathbb{Q}$**
   (`fermatLastTheorem_for`, `fermatLastTheorem_with_int`, `fermatLastTheorem_with_rat`,
   `fermatLastTheorem_int`, `fermatLastTheorem_nat`, `fermatLastTheorem_rat`,
   `fermatLastTheorem_rat_unit_curve`, `fermatLastTheorem_odd_prime`,
   `fermatLastTheorem_int_sum_eq_zero`, `fermatLastTheorem_int_sub`), all tagged
   `@[megatheorem_corollary]`.
3. **Base-case (under standard Lean axioms) witnesses** (`fermatLastTheorem_int_three`,
   `fermatLastTheorem_int_four`,
   `fermatLastTheorem_int_four_sq`, `fermatLastTheorem_int_of_three_dvd`,
   `fermatLastTheorem_int_of_four_dvd`): unconditional integer versions for $n = 3$, $n = 4$
   (including $x^4 + y^4 = z^2$), and their multiples proved directly from Mathlib's
   `fermatLastTheoremThree`, `fermatLastTheoremFour`, and `not_fermat_42`.
4. **Under standard Lean axioms, hypothesis-sharpness counterexamples**
   (`exists_pythagorean_triple_int`,
   `not_fermatLastTheoremWith_int_two`, `exists_linear_fermat_solution_int`,
   `not_fermatLastTheoremWith_int_one`, `not_fermatLastTheoremWith_real`,
   `not_fermatLastTheoremWith_zmod_five_three`): showing necessity of the exponent bound
   $n \ge 3$ and of working over $\mathbb{N}$, $\mathbb{Z}$, or $\mathbb{Q}$ rather than
   $\mathbb{R}$ or $\mathbb{Z}/5\mathbb{Z}$.

## Main declarations

- `fermatLastTheorem`
- `fermatLastTheorem_for`, `fermatLastTheorem_with_int`, `fermatLastTheorem_with_rat`,
  `fermatLastTheorem_int`, `fermatLastTheorem_nat`, `fermatLastTheorem_rat`,
  `fermatLastTheorem_rat_unit_curve`, `fermatLastTheorem_odd_prime`,
  `fermatLastTheorem_int_sum_eq_zero`, `fermatLastTheorem_int_sub`
- `fermatLastTheorem_int_three`, `fermatLastTheorem_int_four`, `fermatLastTheorem_int_four_sq`,
  `fermatLastTheorem_int_of_three_dvd`, `fermatLastTheorem_int_of_four_dvd`
- `exists_pythagorean_triple_int`, `not_fermatLastTheoremWith_int_two`,
  `exists_linear_fermat_solution_int`, `not_fermatLastTheoremWith_int_one`,
  `not_fermatLastTheoremWith_real`, `not_fermatLastTheoremWith_zmod_five_three`

## References

- A. Wiles, *Modular elliptic curves and Fermat's Last Theorem*, Ann. of Math. **141** (1995),
  443–551. DOI: `10.2307/2118559`.
- R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math.
  **141** (1995), 553–572. DOI: `10.2307/2118560`.
- K. A. Ribet, *On modular representations of $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$
  arising from modular forms*, Invent. Math. **100** (1990), 431–476. DOI: `10.1007/BF01231195`.
- B. Mazur, *Modular curves and the Eisenstein ideal*, Publ. Math. IHÉS **47** (1977), 33–186.
-/

public section

open scoped NumberField

private lemma mul_mul_eq_zero_of_fermatLastTheoremWith {R : Type*} [Semiring R] {n : ℕ}
    (hflt : FermatLastTheoremWith R n) {x y z : R} (h : x ^ n + y ^ n = z ^ n) :
    x * y * z = 0 := by
  by_contra hxyz
  exact hflt x y z
    (fun hx ↦ hxyz (by simp [hx]))
    (fun hy ↦ hxyz (by simp [hy]))
    (fun hz ↦ hxyz (by simp [hz])) h

/-! ### Private helpers for the Frey–Ribet–Wiles proof -/

private lemma exists_dvd_four_or_three_or_prime_ge_five {n : ℕ} (hn : 3 ≤ n) :
    4 ∣ n ∨ 3 ∣ n ∨ ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n := by
  by_cases h4 : 4 ∣ n
  · exact Or.inl h4
  by_cases h3 : 3 ∣ n
  · exact Or.inr (Or.inl h3)
  right; right
  by_cases h2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h2
    have hm_odd : ¬ 2 ∣ m := fun ⟨k, hk⟩ ↦ h4 ⟨k, by omega⟩
    have hm1 : m ≠ 1 := by omega
    have hp : m.minFac.Prime := Nat.minFac_prime hm1
    have hdvd : m.minFac ∣ 2 * m := dvd_mul_of_dvd_right (Nat.minFac_dvd m) 2
    have hp2 : m.minFac ≠ 2 := fun h ↦ hm_odd (h ▸ Nat.minFac_dvd m)
    have hp3 : m.minFac ≠ 3 := fun h ↦ h3 (h ▸ hdvd)
    have hp4 : m.minFac ≠ 4 := fun h ↦ by rw [h] at hp; exact absurd hp (by decide)
    have hp_ge : 2 ≤ m.minFac := hp.two_le
    exact ⟨m.minFac, hp, by omega, hdvd⟩
  · have hn1 : n ≠ 1 := by omega
    have hp : n.minFac.Prime := Nat.minFac_prime hn1
    have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hp2 : n.minFac ≠ 2 := fun h ↦ h2 (h ▸ hdvd)
    have hp3 : n.minFac ≠ 3 := fun h ↦ h3 (h ▸ hdvd)
    have hp4 : n.minFac ≠ 4 := fun h ↦ by rw [h] at hp; exact absurd hp (by decide)
    have hp_ge : 2 ≤ n.minFac := hp.two_le
    exact ⟨n.minFac, hp, by omega, hdvd⟩

private lemma isCoprime_third_of_pow_sum_eq_zero {p : ℕ} (hp : 0 < p) {u v w : ℤ}
    (huv : IsCoprime u v) (hsum : u ^ p + v ^ p + w ^ p = 0) : IsCoprime u w := by
  obtain ⟨r, s, hrs⟩ := huv.pow_right (n := p)
  have hv : v ^ p = -(u ^ p) - w ^ p := by linarith
  have hup : u * u ^ (p - 1) = u ^ p := by rw [← pow_succ', Nat.sub_add_cancel hp]
  have hwp : w * w ^ (p - 1) = w ^ p := by rw [← pow_succ', Nat.sub_add_cancel hp]
  refine ⟨r - s * u ^ (p - 1), -(s * w ^ (p - 1)), ?_⟩
  calc
    (r - s * u ^ (p - 1)) * u + -(s * w ^ (p - 1)) * w
        = r * u - s * (u * u ^ (p - 1)) - s * (w * w ^ (p - 1)) := by ring
    _ = r * u + s * (-(u ^ p) - w ^ p) := by rw [hup, hwp]; ring
    _ = r * u + s * v ^ p := by rw [← hv]
    _ = 1 := hrs

private lemma exists_normalized_fermat_triple {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : a ^ p + b ^ p = c ^ p) :
    ∃ a' b' c' : ℤ, a' ≠ 0 ∧ b' ≠ 0 ∧ c' ≠ 0 ∧ IsCoprime a' b' ∧
      a' ^ p + b' ^ p + c' ^ p = 0 ∧ 2 ∣ b' ∧ a' ^ p ≡ -1 [ZMOD 4] := by
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left ha)
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hgc : g ∣ c := (Nat.pow_dvd_pow_iff hp.ne_zero).mp
    (h ▸ dvd_add (pow_dvd_pow_of_dvd hga p) (pow_dvd_pow_of_dvd hgb p))
  let a₀ := a / g
  let b₀ := b / g
  let c₀ := c / g
  have ha₀ : a₀ ≠ 0 := fun h0 ↦ ha (by
    dsimp only [a₀] at h0; rw [← Nat.mul_div_cancel' hga, h0, mul_zero])
  have hb₀ : b₀ ≠ 0 := fun h0 ↦ hb (by
    dsimp only [b₀] at h0; rw [← Nat.mul_div_cancel' hgb, h0, mul_zero])
  have hc₀ : c₀ ≠ 0 := fun h0 ↦ hc (by
    dsimp only [c₀] at h0; rw [← Nat.mul_div_cancel' hgc, h0, mul_zero])
  have hsum₀ : a₀ ^ p + b₀ ^ p = c₀ ^ p := by
    apply mul_left_cancel₀ (pow_ne_zero p hg.ne')
    calc
      g ^ p * (a₀ ^ p + b₀ ^ p) = (g * a₀) ^ p + (g * b₀) ^ p := by rw [mul_add, mul_pow, mul_pow]
      _ = a ^ p + b ^ p := by rw [Nat.mul_div_cancel' hga, Nat.mul_div_cancel' hgb]
      _ = c ^ p := h
      _ = (g * c₀) ^ p := by rw [Nat.mul_div_cancel' hgc]
      _ = g ^ p * c₀ ^ p := mul_pow g c₀ p
  let x : ℤ := a₀
  let y : ℤ := b₀
  let z : ℤ := -(c₀ : ℤ)
  have hx : x ≠ 0 := Int.natCast_ne_zero.mpr ha₀
  have hy : y ≠ 0 := Int.natCast_ne_zero.mpr hb₀
  have hz : z ≠ 0 := neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hc₀)
  have hxy : IsCoprime x y := Int.isCoprime_iff_nat_coprime.mpr (Nat.coprime_div_gcd_div_gcd hg)
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hsum_int : x ^ p + y ^ p + z ^ p = 0 := by
    have hcast : (a₀ : ℤ) ^ p + (b₀ : ℤ) ^ p = (c₀ : ℤ) ^ p := by exact_mod_cast hsum₀
    have hzpow : z ^ p = -((c₀ : ℤ) ^ p) := by simpa [z] using hodd.neg_pow (c₀ : ℤ)
    change (a₀ : ℤ) ^ p + (b₀ : ℤ) ^ p + z ^ p = 0
    linarith
  have hxz : IsCoprime x z := isCoprime_third_of_pow_sum_eq_zero hp.pos hxy hsum_int
  have hyz : IsCoprime y z :=
    isCoprime_third_of_pow_sum_eq_zero hp.pos hxy.symm (by linarith)
  obtain ⟨a', b', c', hperm, h2b', ha'mod⟩ :=
    TauCeti.exists_perm_two_dvd_and_pow_modEq_neg_one (by omega : 2 ≤ p) hxy hsum_int
  have hmem_ne : ∀ t ∈ [a', b', c'], t ≠ 0 := fun t ht ↦ by
    rcases (by simpa using hperm.mem_iff.mp ht : t = x ∨ t = y ∨ t = z) with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  have hsum' : a' ^ p + b' ^ p + c' ^ p = 0 := by
    have hms := (hperm.map (· ^ p)).sum_eq
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hms
    linarith
  have hpw : [a', b', c'].Pairwise IsCoprime :=
    (hperm.pairwise_iff IsCoprime.symm).mpr (by simp [hxy, hxz, hyz])
  have hab' : IsCoprime a' b' := (List.pairwise_cons.mp hpw).1 b' (by simp)
  exact ⟨a', b', c', hmem_ne a' (by simp), hmem_ne b' (by simp), hmem_ne c' (by simp),
    hab', hsum', h2b', ha'mod⟩

private lemma heightOneSpectrum_rat_asIdeal_eq_span
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal = Ideal.span {((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : 𝓞 ℚ)} := by
  have hspan := Rat.HeightOneSpectrum.span_natGenerator v
  let e : 𝓞 ℚ ≃+* ℤ := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have hback : v.asIdeal = (Ideal.map e.toRingHom v.asIdeal).map e.symm.toRingHom := by
    rw [Ideal.map_map]; convert (Ideal.map_id _).symm; ext x; simp
  have hspan' : Ideal.span {(Rat.HeightOneSpectrum.natGenerator v : ℤ)} =
      Ideal.map e.toRingHom v.asIdeal := hspan
  rw [hback, ← hspan', Ideal.map_span, Set.image_singleton]
  change Ideal.span {e.symm (Rat.HeightOneSpectrum.natGenerator v : ℤ)} =
    Ideal.span {(Rat.HeightOneSpectrum.natGenerator v : 𝓞 ℚ)}
  simp

private lemma ogg_and_minDiscVal_eq_of_ringEquiv
    {R₁ R₂ : Type*} [CommRing R₁] [IsDomain R₁] [IsDiscreteValuationRing R₁]
    [CommRing R₂] [IsDomain R₂] [IsDiscreteValuationRing R₂]
    [Algebra R₁ ℚ] [IsFractionRing R₁ ℚ] [PerfectField (IsLocalRing.ResidueField R₁)]
    [Algebra R₂ ℚ] [IsFractionRing R₂ ℚ] [PerfectField (IsLocalRing.ResidueField R₂)]
    (e : R₁ ≃+* R₂) (he : ∀ x : R₁, algebraMap R₂ ℚ (e x) = algebraMap R₁ ℚ x)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    E.algorithmicOggExponent R₁ = E.algorithmicOggExponent R₂ ∧
    E.localMinimalDiscriminantValuation R₁ = E.localMinimalDiscriminantValuation R₂ := by
  obtain ⟨W', D, ϖ, hmin₁, hD, hϖ, hterm₁⟩ :=
    WeierstrassCurve.exists_isTateTerminal_reductionSymbol R₁ E
  have : (W'.baseChange ℚ).IsMinimal R₁ := hmin₁
  have hbc : (W'.map e.toRingHom).baseChange ℚ = W'.baseChange ℚ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]; congr 1; ext x; exact he x
  have hdvd_iff : ∀ (n : ℕ) (x : R₁), e ϖ ^ n ∣ e x ↔ ϖ ^ n ∣ x := fun n x ↦ by
    rw [← map_pow]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, e.injective (by simpa [map_mul] using hy)⟩,
      fun ⟨y, hy⟩ ↦ ⟨e y, by rw [hy, map_mul]⟩⟩
  have hterm₂ : (W'.map e.toRingHom).IsTateTerminal (e ϖ) (E.reductionSymbol R₁) :=
    (WeierstrassCurve.isTateTerminal_map_iff e.toRingHom hdvd_iff).mpr hterm₁
  have hϖ₂ : Irreducible (e ϖ) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hϖ
  have hsym : E.reductionSymbol R₂ = E.reductionSymbol R₁ :=
    WeierstrassCurve.reductionSymbol_eq_of_isTateTerminal D (hD.trans hbc.symm) hϖ₂ hterm₂
  have hΔ_ne : (W'.map e.toRingHom).Δ ≠ 0 := fun h0 ↦ by
    have hE : (D • E).Δ ≠ 0 := ((WeierstrassCurve.isElliptic_iff _).mp inferInstance).ne_zero
    have hbc0 : ((W'.map e.toRingHom).baseChange ℚ).Δ = 0 := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, h0, map_zero]
    rw [hbc, ← hD] at hbc0; exact hE hbc0
  have : ((W'.map e.toRingHom).baseChange ℚ).IsMinimal R₂ :=
    (WeierstrassCurve.isMinimal_baseChange_iff_exists_isTateTerminal hϖ₂ hΔ_ne).mpr
      ⟨1, E.reductionSymbol R₁, by simpa using hterm₂⟩
  have hval₁ := WeierstrassCurve.localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_baseChange
    R₁ E D hD
  have hval₂ := WeierstrassCurve.localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_baseChange
    R₂ E D (hD.trans hbc.symm)
  have hne : W'.Δ ≠ 0 := fun h0 ↦ hΔ_ne (by rw [WeierstrassCurve.map_Δ, h0, map_zero])
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hne hϖ
  have haddVal : IsDiscreteValuationRing.addVal R₂ (W'.map e.toRingHom).Δ =
      IsDiscreteValuationRing.addVal R₁ W'.Δ := by
    rw [WeierstrassCurve.map_Δ]
    have h1 : W'.Δ = (u⁻¹ : R₁ˣ) * ϖ ^ n := by
      have hu' : W'.Δ * (u : R₁) = ϖ ^ n := hu
      calc W'.Δ = W'.Δ * ((u : R₁) * (u⁻¹ : R₁ˣ)) := by simp
        _ = (W'.Δ * (u : R₁)) * (u⁻¹ : R₁ˣ) := by ring
        _ = (u⁻¹ : R₁ˣ) * ϖ ^ n := by rw [hu', mul_comm]
    have h2 : e.toRingHom W'.Δ = (Units.map e.toMonoidHom u⁻¹ : R₂ˣ) * (e ϖ) ^ n := by
      change e W'.Δ = e (u⁻¹ : R₁ˣ) * (e ϖ) ^ n; rw [h1, map_mul, map_pow]
    rw [IsDiscreteValuationRing.addVal_def W'.Δ u⁻¹ hϖ n h1,
      IsDiscreteValuationRing.addVal_def (e.toRingHom W'.Δ) (Units.map e.toMonoidHom u⁻¹) hϖ₂ n h2]
  have hval_eq :
      E.localMinimalDiscriminantValuation R₁ = E.localMinimalDiscriminantValuation R₂ := by
    have : ((E.localMinimalDiscriminantValuation R₁ : ℕ) : ℕ∞) =
        ((E.localMinimalDiscriminantValuation R₂ : ℕ) : ℕ∞) := by rw [hval₁, hval₂, haddVal]
    exact_mod_cast this
  have hcast : (E.algorithmicOggExponent R₁ : ℤ) = (E.algorithmicOggExponent R₂ : ℤ) := by
    rw [WeierstrassCurve.natCast_algorithmicOggExponent,
      WeierstrassCurve.natCast_algorithmicOggExponent, hsym, hval_eq]
  exact ⟨by exact_mod_cast hcast, hval_eq⟩

private noncomputable def intPrimeOfRatPrime
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) : IsDedekindDomain.HeightOneSpectrum ℤ :=
  let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  ⟨Ideal.span {(q : ℤ)},
    (Ideal.span_singleton_prime (by exact_mod_cast q.prop.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp q.prop),
    by simp [q.prop.ne_zero]⟩

private lemma ogg_and_minDiscVal_rat_eq_int
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    E.algorithmicOggExponent (Localization.AtPrime v.asIdeal) =
      E.algorithmicOggExponent (Localization.AtPrime (intPrimeOfRatPrime v).asIdeal) ∧
    E.localMinimalDiscriminantValuation (Localization.AtPrime v.asIdeal) =
      E.localMinimalDiscriminantValuation
        (Localization.AtPrime (intPrimeOfRatPrime v).asIdeal) := by
  let w := intPrimeOfRatPrime v
  let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  have : v.asIdeal.IsPrime := v.isPrime
  have : w.asIdeal.IsPrime := w.isPrime
  have : IsDiscreteValuationRing (Localization.AtPrime v.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 ℚ) v.ne_bot _
  have : IsDiscreteValuationRing (Localization.AtPrime w.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ w.ne_bot _
  have hv_span := heightOneSpectrum_rat_asIdeal_eq_span v
  have hmap_prime : v.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom = w.asIdeal := by
    rw [hv_span, Ideal.map_span, Set.image_singleton]
    change Ideal.span {(Rat.ringOfIntegersEquiv ((q : ℕ) : 𝓞 ℚ))} = Ideal.span {(q : ℤ)}
    simp
  have hprime_map : v.asIdeal.primeCompl.map Rat.ringOfIntegersEquiv.toMonoidHom =
      w.asIdeal.primeCompl := by
    ext x
    change (∃ y, y ∉ v.asIdeal ∧ Rat.ringOfIntegersEquiv y = x) ↔ x ∉ w.asIdeal
    refine ⟨fun ⟨y, hy, hyx⟩ hmem ↦ hy ?_, fun hx ↦ ⟨Rat.ringOfIntegersEquiv.symm x, fun hy ↦
      hx (by rw [← hmap_prime]; simpa using
        Ideal.mem_map_of_mem Rat.ringOfIntegersEquiv.toRingHom hy),
      Rat.ringOfIntegersEquiv.apply_symm_apply x⟩⟩
    rw [← hmap_prime, ← hyx] at hmem
    exact ((Ideal.mem_map_iff_of_surjective _ Rat.ringOfIntegersEquiv.surjective).mp hmem).elim
      fun z ⟨hz, hzy⟩ ↦ (Rat.ringOfIntegersEquiv.injective hzy) ▸ hz
  let eLoc : Localization.AtPrime v.asIdeal ≃+* Localization.AtPrime w.asIdeal :=
    IsLocalization.ringEquivOfRingEquiv _ _ Rat.ringOfIntegersEquiv hprime_map
  have heLoc : ∀ x : Localization.AtPrime v.asIdeal,
      algebraMap (Localization.AtPrime w.asIdeal) ℚ (eLoc x) =
        algebraMap (Localization.AtPrime v.asIdeal) ℚ x := by
    have hhom : (algebraMap (Localization.AtPrime w.asIdeal) ℚ).comp eLoc.toRingHom =
        algebraMap (Localization.AtPrime v.asIdeal) ℚ := by
      apply IsLocalization.ringHom_ext v.asIdeal.primeCompl
      have h : ((algebraMap (Localization.AtPrime w.asIdeal) ℚ).comp eLoc.toRingHom |>.comp
          (algebraMap (𝓞 ℚ) (Localization.AtPrime v.asIdeal))).comp
          Rat.ringOfIntegersEquiv.symm.toRingHom =
          ((algebraMap (Localization.AtPrime v.asIdeal) ℚ).comp
          (algebraMap (𝓞 ℚ) (Localization.AtPrime v.asIdeal))).comp
          Rat.ringOfIntegersEquiv.symm.toRingHom := RingHom.ext_int _ _
      exact RingHom.ext fun x ↦ by
        have hx := RingHom.congr_fun h (Rat.ringOfIntegersEquiv x)
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          RingEquiv.symm_apply_apply] at hx; exact hx
    exact RingHom.congr_fun hhom
  exact ogg_and_minDiscVal_eq_of_ringEquiv eLoc heLoc E

private lemma count_span_int_eq_factorization
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) {n : ℤ} (hn : n ≠ 0) :
    (Associates.mk (intPrimeOfRatPrime v).asIdeal).count
        (Associates.mk (Ideal.span {n})).factors =
      n.natAbs.factorization (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let w := intPrimeOfRatPrime v
  have hne : Associates.mk (Ideal.span {n}) ≠ 0 :=
    Associates.mk_ne_zero.mpr (by simpa [Ideal.span_singleton_eq_bot] using hn)
  have hprime_I : Prime w.asIdeal := Ideal.prime_of_isPrime w.ne_bot w.isPrime
  have hirr : Irreducible (Associates.mk w.asIdeal) :=
    (Associates.prime_mk.mpr hprime_I).irreducible
  have hiff : ∀ k : ℕ,
      k ≤ (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {n})).factors ↔
        k ≤ n.natAbs.factorization (q : ℕ) := fun k ↦ by
    rw [← Associates.prime_pow_dvd_iff_le hne hirr]
    change Associates.mk w.asIdeal ^ k ∣ Associates.mk (Ideal.span {n}) ↔
      k ≤ n.natAbs.factorization (q : ℕ)
    rw [← Associates.mk_pow, Associates.mk_dvd_mk]
    change Ideal.span {(q : ℤ)} ^ k ∣ Ideal.span {n} ↔ k ≤ n.natAbs.factorization (q : ℕ)
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_dvd_span_singleton_iff_dvd,
      show (q : ℤ) ^ k = (((q : ℕ) ^ k : ℕ) : ℤ) by push_cast; rfl, Int.natCast_dvd]
    exact q.prop.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hn)
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

private lemma freyCurve_local_data {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : IsCoprime a b)
    (hsum : a ^ p + b ^ p + c ^ p = 0) (h2b : 2 ∣ b) (hamod : a ^ p ≡ -1 [ZMOD 4])
    [inst : ((TauCeti.freyCurve (a ^ p) (b ^ p)).baseChange ℚ).IsElliptic] :
    let E := (TauCeti.freyCurve (a ^ p) (b ^ p)).baseChange ℚ
    (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
      E.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤ 1) ∧
    E.levelLoweringIdeal ℚ p = Ideal.span {(2 : 𝓞 ℚ)} := by
  intro E
  have hN_ne : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have h2N : (2 : ℤ) ∣ a * b * c := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2b a) c
  have hcond_eq : E.algorithmicConductor ℤ =
      Ideal.span {UniqueFactorizationMonoid.radical (a * b * c)} :=
    TauCeti.algorithmicConductor_freyCurve_pow hp5 hab hsum h2b hamod
  have hdisc_eq : E.minimalDiscriminantIdeal ℤ =
      Ideal.span {(a * b * c) ^ (2 * p) / 2 ^ 8} :=
    TauCeti.minimalDiscriminantIdeal_freyCurve_pow (by omega) hab hsum h2b hamod
  let R : ℤ := UniqueFactorizationMonoid.radical (a * b * c)
  have hR_sqf : Squarefree R := UniqueFactorizationMonoid.squarefree_radical
  have hR_ne : R ≠ 0 := hR_sqf.ne_zero
  let D : ℤ := (a * b * c) ^ (2 * p) / 2 ^ 8
  have h2_8_dvd : (2 : ℤ) ^ 8 ∣ (a * b * c) ^ (2 * p) :=
    (pow_dvd_pow (2 : ℤ) (by omega : 8 ≤ 2 * p)).trans (pow_dvd_pow_of_dvd h2N (2 * p))
  have hD_mul : D * (2 : ℤ) ^ 8 = (a * b * c) ^ (2 * p) := Int.ediv_mul_cancel h2_8_dvd
  have hD_ne : D ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hD_mul
    exact pow_ne_zero (2 * p) hN_ne hD_mul.symm
  have hD_nat : D.natAbs * 2 ^ 8 = (a * b * c).natAbs ^ (2 * p) := by
    have h1 := congrArg Int.natAbs hD_mul
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hogg_eq : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
      E.algorithmicOggExponent (Localization.AtPrime v.asIdeal) =
        R.natAbs.factorization (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := fun v ↦ by
    rw [(ogg_and_minDiscVal_rat_eq_int E v).1,
      ← WeierstrassCurve.count_algorithmicConductor ℤ E (intPrimeOfRatPrime v), hcond_eq]
    exact count_span_int_eq_factorization v hR_ne
  have hval_eq : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
      E.localMinimalDiscriminantValuation (Localization.AtPrime v.asIdeal) =
        D.natAbs.factorization (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := fun v ↦ by
    rw [(ogg_and_minDiscVal_rat_eq_int E v).2,
      ← WeierstrassCurve.count_minimalDiscriminantIdeal_eq_localMinimalDiscriminantValuation
        ℤ E (intPrimeOfRatPrime v), hdisc_eq]
    exact count_span_int_eq_factorization v hD_ne
  have hsemi : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
      E.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤ 1 := fun v ↦ by
    rw [hogg_eq v]
    let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
    by_contra hgt
    have h2le : 2 ≤ R.natAbs.factorization (q : ℕ) := Nat.lt_of_not_ge hgt
    have hq2 : (q : ℕ) ^ 2 ∣ R.natAbs :=
      (q.prop.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hR_ne)).mpr h2le
    have hq2_int : (q : ℤ) * (q : ℤ) ∣ R := by
      rw [← sq]
      exact_mod_cast (Int.natCast_dvd.mpr hq2)
    have hunit : IsUnit (q : ℤ) := hR_sqf (q : ℤ) hq2_int
    exact (Nat.prime_iff_prime_int.mp q.prop).not_isUnit hunit
  have hfact_rel : ∀ q : ℕ,
      D.natAbs.factorization q + 8 * (2 : ℕ).factorization q =
        2 * p * (a * b * c).natAbs.factorization q := fun q ↦ by
    have h1 := congrArg (fun m : ℕ ↦ m.factorization q) hD_nat
    rw [Nat.factorization_mul (Int.natAbs_ne_zero.mpr hD_ne) (by decide),
      Nat.factorization_pow, Nat.factorization_pow] at h1
    simpa using h1
  let v₂ : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) :=
    Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩
  have hv₂_eq : (Rat.HeightOneSpectrum.primesEquiv v₂ : ℕ) = 2 :=
    congrArg Subtype.val
      (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply (⟨2, Nat.prime_two⟩ : Nat.Primes))
  have hv₂_span : v₂.asIdeal = Ideal.span {(2 : 𝓞 ℚ)} := by
    rw [heightOneSpectrum_rat_asIdeal_eq_span v₂, hv₂_eq]
    norm_num
  have haway : ∀ v ∉ ({v₂} : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))),
      E.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤ 1 ∧
        p ∣ E.localMinimalDiscriminantValuation (Localization.AtPrime v.asIdeal) := by
    intro v hv
    refine ⟨hsemi v, ?_⟩
    rw [hval_eq v]
    let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
    have hq_ne2 : (q : ℕ) ≠ 2 := fun hq2 ↦ hv (by
      rw [Finset.mem_singleton]
      exact Rat.HeightOneSpectrum.primesEquiv.injective
        (Subtype.ext (hq2.trans hv₂_eq.symm)))
    have hrel := hfact_rel (q : ℕ)
    have h20 : (2 : ℕ).factorization (q : ℕ) = 0 := by
      rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hq_ne2]
    rw [h20, mul_zero, add_zero] at hrel
    exact ⟨2 * (a * b * c).natAbs.factorization (q : ℕ), by linarith⟩
  have hogg₂ : E.algorithmicOggExponent (Localization.AtPrime v₂.asIdeal) = 1 := by
    apply le_antisymm (hsemi v₂)
    rw [hogg_eq v₂, hv₂_eq]
    have h2R : (2 : ℤ) ∣ R :=
      (UniqueFactorizationMonoid.dvd_radical_iff
        (Nat.prime_iff_prime_int.mp Nat.prime_two).isRadical hN_ne).mpr h2N
    have h2R_nat : 2 ∣ R.natAbs := Int.natCast_dvd.mp h2R
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hR_ne)).mp
      (by simpa using h2R_nat)
  have hndvd₂ : ¬ p ∣ E.localMinimalDiscriminantValuation (Localization.AtPrime v₂.asIdeal) := by
    rw [hval_eq v₂, hv₂_eq]
    intro hpD
    have hrel : D.natAbs.factorization 2 + 8 = 2 * p * (a * b * c).natAbs.factorization 2 := by
      have h := hfact_rel 2
      rw [Nat.Prime.factorization_self Nat.prime_two, mul_one] at h
      exact h
    have hp8 : p ∣ 8 := (Nat.dvd_add_right hpD).mp
      ⟨2 * (a * b * c).natAbs.factorization 2, by linarith⟩
    obtain ⟨k, hk⟩ := hp8
    have hk_le : k ≤ 1 := by nlinarith
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk_le with rfl | rfl
    · simp at hk
    · simp only [mul_one] at hk; exact absurd (hk ▸ hp) (by decide)
  refine ⟨hsemi, ?_⟩
  rw [WeierstrassCurve.levelLoweringIdeal_eq_prod_of_semistable_away_from ℚ E p {v₂} haway,
    Finset.prod_singleton, hogg₂,
    WeierstrassCurve.loweredLevelExp_eq_one_of_one_of_not_dvd hndvd₂, pow_one, hv₂_span]

@[megatheorem_corollary]
private lemma freyCurve_isModPIrreducible [DecidableEq (AlgebraicClosure ℚ)]
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {a b : ℤ} (ha : a ≠ 0)
    [inst : ((TauCeti.freyCurve (a ^ p) (b ^ p)).baseChange ℚ).IsElliptic]
    (hsemi : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
      ((TauCeti.freyCurve (a ^ p) (b ^ p)).baseChange ℚ).algorithmicOggExponent
        (Localization.AtPrime v.asIdeal) ≤ 1) :
    ((TauCeti.freyCurve (a ^ p) (b ^ p)).baseChange ℚ).IsModPIrreducible ℚ p := by
  let E := (TauCeti.freyCurve (a ^ p) (b ^ p)).baseChange ℚ
  have ha₁ : E.a₁ = 0 := by simp [E, TauCeti.freyCurve_a₁]
  have ha₂ : E.a₂ = ((b ^ p : ℤ) : ℚ) - ((a ^ p : ℤ) : ℚ) := by simp [E, TauCeti.freyCurve_a₂]
  have ha₃ : E.a₃ = 0 := by simp [E, TauCeti.freyCurve_a₃]
  have ha₄ : E.a₄ = -(((a ^ p : ℤ) : ℚ) * ((b ^ p : ℤ) : ℚ)) := by simp [E, TauCeti.freyCurve_a₄]
  have ha₆ : E.a₆ = 0 := by simp [E, TauCeti.freyCurve_a₆]
  have hA_ne : ((a ^ p : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast pow_ne_zero p ha
  have heq₁ : E.toAffine.Nonsingular 0 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (by
      rw [WeierstrassCurve.Affine.equation_iff]
      change 0 ^ 2 + E.a₁ * 0 * 0 + E.a₃ * 0 = 0 ^ 3 + E.a₂ * 0 ^ 2 + E.a₄ * 0 + E.a₆
      simp [ha₁, ha₂, ha₃, ha₄, ha₆])
  have heq₂ : E.toAffine.Nonsingular ((a ^ p : ℤ) : ℚ) 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (by
      rw [WeierstrassCurve.Affine.equation_iff]
      change 0 ^ 2 + E.a₁ * ((a ^ p : ℤ) : ℚ) * 0 + E.a₃ * 0 =
        ((a ^ p : ℤ) : ℚ) ^ 3 + E.a₂ * ((a ^ p : ℤ) : ℚ) ^ 2 +
          E.a₄ * ((a ^ p : ℤ) : ℚ) + E.a₆
      rw [ha₁, ha₂, ha₃, ha₄, ha₆]
      ring)
  let P₁ : E.toAffine.Point := .some 0 0 heq₁
  let P₂ : E.toAffine.Point := .some ((a ^ p : ℤ) : ℚ) 0 heq₂
  have hneg : ∀ (x : ℚ) (hx : E.toAffine.Nonsingular x 0),
      -(WeierstrassCurve.Affine.Point.some x 0 hx) =
        WeierstrassCurve.Affine.Point.some x 0 hx := fun x hx ↦ by
    rw [WeierstrassCurve.Affine.Point.neg_some]
    congr 1
    change -0 - E.a₁ * x - E.a₃ = 0
    simp [ha₁, ha₃]
  have hP₁_2 : 2 • P₁ = 0 := by
    rw [two_nsmul]
    nth_rw 2 [show P₁ = -P₁ from (hneg 0 heq₁).symm]
    exact add_neg_cancel P₁
  have hP₂_2 : 2 • P₂ = 0 := by
    rw [two_nsmul]
    nth_rw 2 [show P₂ = -P₂ from (hneg ((a ^ p : ℤ) : ℚ) heq₂).symm]
    exact add_neg_cancel P₂
  have hP₁_ne : P₁ ≠ 0 := by simp [P₁]
  have hP₂_ne : P₂ ≠ 0 := by simp [P₂]
  have hP₁₂ : P₁ ≠ P₂ := fun h ↦ hA_ne (by simpa [P₁, P₂] using h.symm)
  rw [WeierstrassCurve.isModPIrreducible_iff]
  intro H hH_inv
  by_contra hred
  push Not at hred
  obtain ⟨hH_bot, hH_top⟩ := hred
  let vp : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) :=
    Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩
  have hvp_eq : (Rat.HeightOneSpectrum.primesEquiv vp : ℕ) = p :=
    congrArg Subtype.val
      (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply (⟨p, hp⟩ : Nat.Primes))
  have hvp_mem : (p : 𝓞 ℚ) ∈ vp.asIdeal := by
    rw [heightOneSpectrum_rat_asIdeal_eq_span vp, hvp_eq]
    exact Ideal.subset_span rfl
  have hmem_iff : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
      (p : 𝓞 ℚ) ∈ v.asIdeal → v = vp := fun v hv ↦ by
    rw [heightOneSpectrum_rat_asIdeal_eq_span v, Ideal.mem_span_singleton] at hv
    obtain ⟨c, hc⟩ := hv
    have hc_int := congrArg Rat.ringOfIntegersEquiv hc
    simp only [map_natCast, map_mul] at hc_int
    have hdvd : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ∣ p :=
      Int.natCast_dvd_natCast.mp ⟨Rat.ringOfIntegersEquiv c, hc_int⟩
    have heq : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p :=
      (Nat.dvd_prime hp).mp hdvd |>.resolve_left (Rat.HeightOneSpectrum.primesEquiv v).prop.ne_one
    exact Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (heq.trans hvp_eq.symm))
  have hwild := PaperLib.NumberTheory.wild_inertia_trivial_on_sub_or_quot E hp (by omega)
    hH_bot hH_top hH_inv vp hvp_mem (hsemi vp)
  have hinert :
      (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
        ∀ σ : TauCeti.inertiaSubgroup (v.adicCompletion ℚ), ∀ P ∈ H,
          Multiplicative.toAdd
            (E.modPGaloisRep ℚ p (WeierstrassCurve.restrictInertiaHom ℚ v σ)) P = P) ∨
      (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
        ∀ σ : TauCeti.inertiaSubgroup (v.adicCompletion ℚ), ∀ P : E.torsionPoints ℚ p,
          Multiplicative.toAdd
            (E.modPGaloisRep ℚ p (WeierstrassCurve.restrictInertiaHom ℚ v σ)) P - P ∈ H) := by
    rcases hwild with hsub | hquot
    · left
      intro v
      by_cases hv : (p : 𝓞 ℚ) ∈ v.asIdeal
      · obtain rfl := hmem_iff v hv
        exact hsub
      · exact (PaperLib.NumberTheory.tame_inertia_trivial_on_galoisInvariant_subgroup E hp
          hH_bot hH_top hH_inv v hv (hsemi v)).1
    · right
      intro v
      by_cases hv : (p : 𝓞 ℚ) ∈ v.asIdeal
      · obtain rfl := hmem_iff v hv
        exact hquot
      · exact (PaperLib.NumberTheory.tame_inertia_trivial_on_galoisInvariant_subgroup E hp
          hH_bot hH_top hH_inv v hv (hsemi v)).2
  have hglob := PaperLib.NumberTheory.global_trivial_on_sub_or_quot_of_forall_inertia_trivial
    E hp hH_bot hH_top hH_inv hinert
  obtain ⟨E', hE', S, hS_fin, hdvd⟩ :=
    PaperLib.NumberTheory.exists_isogenous_four_mul_prime_dvd_torsion E hp (by omega)
      P₁ P₂ hP₁_ne hP₂_ne hP₁₂ hP₁_2 hP₂_2 hH_bot hH_top hH_inv hglob
  have hmazur := PaperLib.AlgebraicGeometry.AbelianVariety.mazur_torsion_corollaries E'
  have hfin_tors : Finite (AddCommGroup.torsion E'.toAffine.Point) := hmazur.2.1
  have hle16 : Nat.card (AddCommGroup.torsion E'.toAffine.Point) ≤ 16 := hmazur.2.2.2.1
  have hS_pos : 0 < Nat.card S := Nat.card_pos
  have hS_le : Nat.card S ≤ Nat.card (AddCommGroup.torsion E'.toAffine.Point) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have h4p_le : 4 * p ≤ Nat.card S := Nat.le_of_dvd hS_pos hdvd
  omega

@[megatheorem_corollary]
private lemma fermatLastTheoremFor_prime_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    FermatLastTheoremFor p := by
  classical
  intro a b c ha hb hc h
  obtain ⟨a', b', c', ha', hb', hc', hab', hsum', h2b', ha'mod⟩ :=
    exists_normalized_fermat_triple hp hp5 ha hb hc h
  have hne : a' ^ p * b' ^ p * (a' ^ p + b' ^ p) ≠ 0 := by
    have hadd : a' ^ p + b' ^ p = -(c' ^ p) := by linarith
    rw [hadd]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero p ha') (pow_ne_zero p hb'))
      (neg_ne_zero.mpr (pow_ne_zero p hc'))
  let E := (TauCeti.freyCurve (a' ^ p) (b' ^ p)).baseChange ℚ
  have : E.IsElliptic := TauCeti.isElliptic_baseChange_freyCurve hne
  obtain ⟨hsemi, hlevel⟩ := freyCurve_local_data hp hp5 ha' hb' hc' hab' hsum' h2b' ha'mod
  have hirr : E.IsModPIrreducible ℚ p := freyCurve_isModPIrreducible hp hp5 ha' hsemi
  obtain ⟨_, f_cl, hfχ, hf⟩ := E.isModular_at_conductor
  have hmod : E.IsHilbertModular ℚ :=
    PaperLib.HilbertModular.isHilbertModular_rat_of_newform_at_conductor E f_cl hfχ hf
  have hunram : ¬ p ∣ (NumberField.discr ℚ).natAbs := by
    rw [NumberField.discr_rat]
    exact hp.not_dvd_one
  obtain ⟨f, _, _, _⟩ :=
    E.hilbert_level_lowering hmod hp hp5 hunram (fun v _ ↦ hsemi v) hirr
  rw [hlevel] at f
  exact PaperLib.HilbertModular.isEmpty_newform_rat_two.false f

/-! ### 1. Fermat's Last Theorem (Wiles 1995; Taylor–Wiles 1995) -/

/-- **Fermat's Last Theorem** (Wiles 1995; Taylor–Wiles 1995): for every natural number $n \ge 3$,
there are no nonzero natural numbers $a, b, c$ satisfying $a^n + b^n = c^n$. -/
@[megatheorem_corollary]
theorem fermatLastTheorem : FermatLastTheorem := by
  intro n hn
  rcases exists_dvd_four_or_three_or_prime_ge_five hn with h4 | h3 | ⟨p, hp, hp5, hpn⟩
  · exact fermatLastTheoremFour.mono h4
  · exact fermatLastTheoremThree.mono h3
  · exact (fermatLastTheoremFor_prime_ge_five hp hp5).mono hpn

/-! ### 2. Corollaries over `ℕ`, `ℤ`, and `ℚ` -/

/-- Fermat's Last Theorem over $\mathbb{N}$ for any exponent $n \ge 3$. -/
@[megatheorem_corollary]
theorem fermatLastTheorem_for {n : ℕ} (hn : 3 ≤ n) : FermatLastTheoremFor n :=
  fermatLastTheorem n hn

/-- Fermat's Last Theorem over $\mathbb{Z}$ for any exponent $n \ge 3$. -/
@[megatheorem_corollary]
theorem fermatLastTheorem_with_int {n : ℕ} (hn : 3 ≤ n) : FermatLastTheoremWith ℤ n :=
  fermatLastTheoremFor_iff_int.mp (fermatLastTheorem_for hn)

/-- Fermat's Last Theorem over $\mathbb{Q}$ for any exponent $n \ge 3$. -/
@[megatheorem_corollary]
theorem fermatLastTheorem_with_rat {n : ℕ} (hn : 3 ≤ n) : FermatLastTheoremWith ℚ n :=
  fermatLastTheoremFor_iff_rat.mp (fermatLastTheorem_for hn)

/-- Product-vanishing form of Fermat's Last Theorem over $\mathbb{Z}$: if $n \ge 3$ and
$x^n + y^n = z^n$ for integers $x, y, z$, then $xyz = 0$. -/
@[megatheorem_corollary]
theorem fermatLastTheorem_int {n : ℕ} (hn : 3 ≤ n) {x y z : ℤ}
    (h : x ^ n + y ^ n = z ^ n) : x * y * z = 0 :=
  mul_mul_eq_zero_of_fermatLastTheoremWith (fermatLastTheorem_with_int hn) h

/-- Product-vanishing form of Fermat's Last Theorem over $\mathbb{N}$: if $n \ge 3$ and
$a^n + b^n = c^n$ for natural numbers $a, b, c$, then $abc = 0$. -/
@[megatheorem_corollary]
theorem fermatLastTheorem_nat {n : ℕ} (hn : 3 ≤ n) {a b c : ℕ}
    (h : a ^ n + b ^ n = c ^ n) : a * b * c = 0 :=
  mul_mul_eq_zero_of_fermatLastTheoremWith (fermatLastTheorem_for hn) h

/-- Product-vanishing form of Fermat's Last Theorem over $\mathbb{Q}$: if $n \ge 3$ and
$x^n + y^n = z^n$ for rational numbers $x, y, z$, then $xyz = 0$. -/
@[megatheorem_corollary]
theorem fermatLastTheorem_rat {n : ℕ} (hn : 3 ≤ n) {x y z : ℚ}
    (h : x ^ n + y ^ n = z ^ n) : x * y * z = 0 :=
  mul_mul_eq_zero_of_fermatLastTheoremWith (fermatLastTheorem_with_rat hn) h

/-- Affine Fermat curve over $\mathbb{Q}$: if $n \ge 3$ and $x^n + y^n = 1$ for rational numbers
$x, y$, then $x = 0$ or $y = 0$. -/
@[megatheorem_corollary]
theorem fermatLastTheorem_rat_unit_curve {n : ℕ} (hn : 3 ≤ n) {x y : ℚ}
    (h : x ^ n + y ^ n = 1) : x = 0 ∨ y = 0 := by
  have hxyz : x * y * 1 = 0 := fermatLastTheorem_rat hn (by simpa only [one_pow] using h)
  simpa only [mul_one, mul_eq_zero] using hxyz

/-- Fermat's Last Theorem over $\mathbb{Z}$ for an odd prime exponent $p$: if $p$ is prime with
$p \ne 2$ and $x^p + y^p = z^p$ for integers $x, y, z$, then $xyz = 0$. -/
@[megatheorem_corollary]
theorem fermatLastTheorem_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {x y z : ℤ}
    (h : x ^ p + y ^ p = z ^ p) : x * y * z = 0 :=
  fermatLastTheorem_int (by have := hp.two_le; omega) h

/-- Symmetric sum-to-zero form of Fermat's Last Theorem over $\mathbb{Z}$: if $n \ge 3$ and
$x^n + y^n + z^n = 0$ for integers $x, y, z$, then $xyz = 0$. -/
@[megatheorem_corollary]
theorem fermatLastTheorem_int_sum_eq_zero {n : ℕ} (hn : 3 ≤ n) {x y z : ℤ}
    (h : x ^ n + y ^ n + z ^ n = 0) : x * y * z = 0 := by
  rcases Nat.even_or_odd n with heven | hodd
  · have hx : 0 ≤ x ^ n := heven.pow_nonneg x
    have hy : 0 ≤ y ^ n := heven.pow_nonneg y
    have hz : 0 ≤ z ^ n := heven.pow_nonneg z
    have hx0 : x ^ n = 0 := by linarith
    have hx' : x = 0 := pow_eq_zero_iff (by omega) |>.mp hx0
    simp [hx']
  · have h' : x ^ n + y ^ n = (-z) ^ n := by
      rw [hodd.neg_pow]
      linarith
    have hprod : x * y * (-z) = 0 := fermatLastTheorem_int hn h'
    simpa [mul_neg] using hprod

/-- Difference form of Fermat's Last Theorem over $\mathbb{Z}$: if $n \ge 3$ and
$x^n - y^n = z^n$ for integers $x, y, z$, then $xyz = 0$. -/
@[megatheorem_corollary]
theorem fermatLastTheorem_int_sub {n : ℕ} (hn : 3 ≤ n) {x y z : ℤ}
    (h : x ^ n - y ^ n = z ^ n) : x * y * z = 0 :=
  (mul_rotate x y z).trans (fermatLastTheorem_int hn (by linarith))

/-! ### 3. Base-case (under standard Lean axioms) witnesses ($n = 3$, $n = 4$, and their multiples)
-/

/-- Base case (under standard Lean axioms) $n = 3$: if $x^3 + y^3 = z^3$ for integers $x, y, z$,
  then
$xyz = 0$. -/
theorem fermatLastTheorem_int_three {x y z : ℤ} (h : x ^ 3 + y ^ 3 = z ^ 3) : x * y * z = 0 :=
  mul_mul_eq_zero_of_fermatLastTheoremWith
    (fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree) h

/-- Base case (under standard Lean axioms) $n = 4$: if $x^4 + y^4 = z^4$ for integers $x, y, z$,
  then
$xyz = 0$. -/
theorem fermatLastTheorem_int_four {x y z : ℤ} (h : x ^ 4 + y ^ 4 = z ^ 4) : x * y * z = 0 :=
  mul_mul_eq_zero_of_fermatLastTheoremWith
    (fermatLastTheoremFor_iff_int.mp fermatLastTheoremFour) h

/-- Under standard Lean axioms, strengthened exponent-$4$ base case: if $x^4 + y^4 = z^2$ for
integers $x, y, z$,
then $xyz = 0$. -/
theorem fermatLastTheorem_int_four_sq {x y z : ℤ}
    (h : x ^ 4 + y ^ 4 = z ^ 2) : x * y * z = 0 := by
  by_contra hxyz
  exact not_fermat_42
    (fun hx ↦ hxyz (by simp [hx]))
    (fun hy ↦ hxyz (by simp [hy])) h

/-- Under standard Lean axioms, divisibility reduction from $n = 3$: if $3 \mid n$ and $x^n + y^n
= z^n$ for integers
$x, y, z$, then $xyz = 0$. -/
theorem fermatLastTheorem_int_of_three_dvd {n : ℕ} (hn : 3 ∣ n) {x y z : ℤ}
    (h : x ^ n + y ^ n = z ^ n) : x * y * z = 0 :=
  mul_mul_eq_zero_of_fermatLastTheoremWith
    (fermatLastTheoremFor_iff_int.mp (fermatLastTheoremThree.mono hn)) h

/-- Under standard Lean axioms, divisibility reduction from $n = 4$: if $4 \mid n$ and $x^n + y^n
= z^n$ for integers
$x, y, z$, then $xyz = 0$. -/
theorem fermatLastTheorem_int_of_four_dvd {n : ℕ} (hn : 4 ∣ n) {x y z : ℤ}
    (h : x ^ n + y ^ n = z ^ n) : x * y * z = 0 :=
  mul_mul_eq_zero_of_fermatLastTheoremWith
    (fermatLastTheoremFor_iff_int.mp (fermatLastTheoremFour.mono hn)) h

/-! ### 4. Under standard Lean axioms, hypothesis-sharpness counterexamples -/

/-- The classical Pythagorean triple $(3, 4, 5)$ is a nonzero integer solution to
$x^2 + y^2 = z^2$, showing that the hypothesis $n \ge 3$ cannot be relaxed to $n = 2$. -/
theorem exists_pythagorean_triple_int :
    ∃ x y z : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ 2 + y ^ 2 = z ^ 2 :=
  ⟨3, 4, 5, by decide⟩

/-- Fermat's Last Theorem over $\mathbb{Z}$ fails for exponent $n = 2$. -/
theorem not_fermatLastTheoremWith_int_two : ¬ FermatLastTheoremWith ℤ 2 :=
  mt fermatLastTheoremFor_iff_int.mpr not_fermatLastTheoremFor_two

/-- The triple $(1, 1, 2)$ is a nonzero integer solution to $x^1 + y^1 = z^1$, showing that the
hypothesis $n \ge 3$ cannot be relaxed to $n = 1$. -/
theorem exists_linear_fermat_solution_int :
    ∃ x y z : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ 1 + y ^ 1 = z ^ 1 :=
  ⟨1, 1, 2, by decide⟩

/-- Fermat's Last Theorem over $\mathbb{Z}$ fails for exponent $n = 1$. -/
theorem not_fermatLastTheoremWith_int_one : ¬ FermatLastTheoremWith ℤ 1 :=
  mt fermatLastTheoremFor_iff_int.mpr not_fermatLastTheoremFor_one

/-- Over $\mathbb{R}$, the Fermat equation $x^n + y^n = z^n$ has the nonzero solution
$(1, 1, 2^{1/n})$ for every nonzero natural exponent $n \ne 0$. -/
theorem not_fermatLastTheoremWith_real {n : ℕ} (hn : n ≠ 0) :
    ¬ FermatLastTheoremWith ℝ n := by
  intro h
  refine h 1 1 ((2 : ℝ) ^ ((n : ℝ)⁻¹)) one_ne_zero one_ne_zero
    (Real.rpow_pos_of_pos two_pos _).ne' ?_
  rw [one_pow, one_add_one_eq_two, ← Real.rpow_natCast,
    ← Real.rpow_mul zero_le_two, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), Real.rpow_one]

/-- Over $\mathbb{Z}/5\mathbb{Z}$, the Fermat equation $x^3 + y^3 = z^3$ has the nonzero solution
$(1, 2, 4)$, showing that the ring $\mathbb{Z}$ cannot be replaced by an arbitrary finite ring. -/
theorem not_fermatLastTheoremWith_zmod_five_three : ¬ FermatLastTheoremWith (ZMod 5) 3 :=
  fun h ↦ h 1 2 4 (by decide) (by decide) (by decide) (by decide)
