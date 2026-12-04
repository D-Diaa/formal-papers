module

public import PaperLib.NumberTheory.ClassFieldHecke.Grossencharacter.Modulus
public import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.StickelbergerPhi.Basic

import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Stickelberger--Jacobi Ideal Weights and Non-Vacuity Witnesses

When the ring of integers $\mathcal{O}_K$ of a number field $K$ contains a primitive $m$-th root of
unity ($m \ge 2$), `Ideal.stickelbergerPhi` defines a multiplicative ideal weight
`TauCeti.stickelbergerIdealWeight` supported away from the primes dividing $m \mathcal{O}_K$ of
archimedean modulus $N(\mathfrak{a})^{m / 2}$, together with its unitary normalization
`TauCeti.stickelbergerUnitaryWeight`.

This module develops those Stickelberger--Jacobi multiplicative and unitary ideal weights and
provides explicit non-vacuity witnesses for both CM-field purity (on `CyclotomicField 4 ℚ`) and
unitary Stickelberger weights (on `ℚ` at $m = 2$).

## Main declarations

* `TauCeti.absNorm_coprime_iff_ne_bot_and_isCoprime_span_natCast`,
  `TauCeti.not_coprime_absNorm_asIdeal_iff_dvd_span_natCast`,
  `TauCeti.finite_setOf_not_coprime_absNorm`: ideal-coprimality and prime-support criteria.
* `TauCeti.stickelbergerIdealWeight`, `TauCeti.badPrimes_stickelbergerIdealWeight`,
  `TauCeti.badPrimes_stickelbergerIdealWeight_eq_dvd_span`,
  `TauCeti.norm_stickelbergerIdealWeight`, `TauCeti.norm_stickelbergerIdealWeight_of_isCoprime`:
  Stickelberger--Jacobi multiplicative ideal weight and its archimedean absolute value.
* `TauCeti.stickelbergerUnitaryWeight`, `TauCeti.badPrimes_stickelbergerUnitaryWeight`,
  `TauCeti.badPrimes_stickelbergerUnitaryWeight_eq_dvd_span`:
  unitary normalization of `stickelbergerIdealWeight`.
* `TauCeti.exists_cm_purity_cyclotomicFour`,
  `TauCeti.exists_stickelbergerUnitaryWeight_rat_two`: active non-vacuity witnesses.
-/

public section
noncomputable section

open IsDedekindDomain NumberField
open scoped NumberField

namespace TauCeti

/-! ### Stickelberger--Jacobi multiplicative and unitary ideal weights -/

section StickelbergerWeight

variable {K : Type*} [Field K] [NumberField K]

/-- **Equivalence between norm coprimality and ideal coprimality to `m 𝓞_K`**: for any integral
ideal `A` of `𝓞 K` and `m : ℕ` (`m ≠ 1`), `(Ideal.absNorm A).Coprime m` holds if and only if
`A ≠ ⊥` and `IsCoprime A (Ideal.span {(m : 𝓞 K)})`. -/
theorem absNorm_coprime_iff_ne_bot_and_isCoprime_span_natCast {A : Ideal (𝓞 K)} {m : ℕ}
    (hm1 : m ≠ 1) :
    (Ideal.absNorm A).Coprime m ↔ A ≠ ⊥ ∧ IsCoprime A (Ideal.span {(m : 𝓞 K)}) := by
  refine ⟨fun hcop ↦ ?_, fun ⟨hne, hcop⟩ ↦ Ideal.absNorm_coprime_of_isCoprime_span_natCast hcop⟩
  have hne : A ≠ ⊥ := by
    rintro rfl
    rw [Ideal.absNorm_bot, Nat.coprime_zero_left] at hcop
    exact hm1 hcop
  refine ⟨hne, Ideal.isCoprime_iff_sup_eq.mpr ?_⟩
  by_contra hlt
  obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal (A ⊔ Ideal.span {(m : 𝓞 K)}) hlt
  have hAP : A ≤ P := le_sup_left.trans hle
  have hmP : (m : 𝓞 K) ∈ P := (le_sup_right.trans hle) (Ideal.mem_span_singleton_self _)
  have hNP_dvd : Ideal.absNorm P ∣ Ideal.absNorm A := Ideal.absNorm_dvd_absNorm_of_le hAP
  have hcopP : m.Coprime (Ideal.absNorm P) := hcop.symm.coprime_dvd_right hNP_dvd
  exact Ideal.natCast_notMem_of_coprime_absNorm hPmax.ne_top hcopP hmP

/-- **Height-one prime divisibility criterion for `m 𝓞_K`**: for `𝔭 : HeightOneSpectrum (𝓞 K)` and
`m : ℕ`, `¬ (Ideal.absNorm 𝔭.asIdeal).Coprime m` holds if and only if
`𝔭.asIdeal ∣ Ideal.span {(m : 𝓞 K)}`. -/
theorem not_coprime_absNorm_asIdeal_iff_dvd_span_natCast (𝔭 : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
    ¬ (Ideal.absNorm 𝔭.asIdeal).Coprime m ↔ 𝔭.asIdeal ∣ Ideal.span {(m : 𝓞 K)} := by
  refine ⟨fun hnot ↦ ?_, fun hdvd hcop ↦ ?_⟩
  · obtain ⟨p, hp, hpN, k, rfl⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    obtain ⟨P, hPmax, hPunder, hP𝔭⟩ :=
      Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp 𝔭.asIdeal hpN
    have hPeq : P = 𝔭.asIdeal :=
      (𝔭.isMaximal.eq_of_le hPmax.ne_top (Ideal.dvd_iff_le.mp hP𝔭)).symm
    rw [Ideal.dvd_span_singleton, ← hPeq, Nat.cast_mul]
    have hp_mem : (p : 𝓞 K) ∈ P := by
      have h1 : (p : ℤ) ∈ Ideal.comap (algebraMap ℤ (𝓞 K)) P := by
        change (p : ℤ) ∈ P.under ℤ; rw [hPunder, Ideal.mem_span_singleton]
      simpa using h1
    exact P.mul_mem_right _ hp_mem
  · exact Ideal.natCast_notMem_of_coprime_absNorm 𝔭.isMaximal.ne_top hcop.symm
      (Ideal.dvd_span_singleton.mp hdvd)

variable (K) in
/-- Only finitely many height-one primes of `𝓞 K` have absolute norm not coprime to a nonzero
natural number `m`, since every such prime divides `(m : 𝓞 K)`. -/
theorem finite_setOf_not_coprime_absNorm (m : ℕ) [NeZero m] :
    {𝔭 : HeightOneSpectrum (𝓞 K) | ¬ (Ideal.absNorm 𝔭.asIdeal).Coprime m}.Finite := by
  have hm0 : (Ideal.span {(m : 𝓞 K)} : Ideal (𝓞 K)) ≠ 0 := by
    rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
    exact NeZero.ne m
  exact (Ideal.finite_factors hm0).subset fun 𝔭 h𝔭 ↦
    (not_coprime_absNorm_asIdeal_iff_dvd_span_natCast 𝔭 m).mp h𝔭

private lemma stickelberger_ite_mul_of_not_coprime {m : ℕ} [NeZero m]
    [HasEnoughRootsOfUnity (𝓞 K) m] (σ : K →+* ℂ) {A B : Ideal (𝓞 K)}
    (h : ¬ ((Ideal.absNorm A).Coprime m ∧ (Ideal.absNorm B).Coprime m)) :
    (if (Ideal.absNorm (A * B)).Coprime m then σ (Ideal.stickelbergerPhi (A * B) m) else 0) =
      (if (Ideal.absNorm A).Coprime m then σ (Ideal.stickelbergerPhi A m) else 0) *
        (if (Ideal.absNorm B).Coprime m then σ (Ideal.stickelbergerPhi B m) else 0) := by
  have hAB : ¬ (Ideal.absNorm (A * B)).Coprime m := by rwa [map_mul, Nat.coprime_mul_iff_left]
  rw [ite_eq_right hAB]
  rcases not_and_or.mp h with hA | hB
  · rw [ite_eq_right hA, zero_mul]
  · rw [ite_eq_right hB, mul_zero]

private lemma stickelberger_embedding_ne_zero {m : ℕ} [NeZero m] [HasEnoughRootsOfUnity (𝓞 K) m]
    (hm : 2 ≤ m) (σ : K →+* ℂ) {A : Ideal (𝓞 K)} (hA : (Ideal.absNorm A).Coprime m) :
    σ (Ideal.stickelbergerPhi A m) ≠ 0 := fun h0 ↦
  Ideal.stickelbergerPhi_ne_zero hA hm <|
    (map_eq_zero_iff (algebraMap (𝓞 K) K) (IsFractionRing.injective (𝓞 K) K)).mp
      ((map_eq_zero_iff σ σ.injective).mp h0)

/-- **The Stickelberger--Jacobi multiplicative ideal weight**: for a number field `K` whose ring of
integers contains a primitive `m`-th root of unity (`m ≥ 2`) and a complex embedding `σ : K →+* ℂ`,
this weight sends an integral ideal `A` of norm coprime to `m` to `σ (Ideal.stickelbergerPhi A m)`
and vanishes when `¬ (Ideal.absNorm A).Coprime m`. -/
def stickelbergerIdealWeight (m : ℕ) [NeZero m] [HasEnoughRootsOfUnity (𝓞 K) m]
    (hm : 2 ≤ m) (σ : K →+* ℂ) : MultiplicativeIdealWeight K where
  toMonoidWithZeroHom :=
    { toFun A := if (Ideal.absNorm A).Coprime m then σ (Ideal.stickelbergerPhi A m) else 0
      map_zero' := by
        have hm1 : m ≠ 1 := by omega
        simp [hm1]
      map_one' := by simp [Ideal.one_eq_top]
      map_mul' A B := by
        by_cases h : (Ideal.absNorm A).Coprime m ∧ (Ideal.absNorm B).Coprime m
        · obtain ⟨hA, hB⟩ := h
          have hAB : (Ideal.absNorm (A * B)).Coprime m :=
            (map_mul Ideal.absNorm A B).symm ▸ Nat.coprime_mul_iff_left.mpr ⟨hA, hB⟩
          have hne {I : Ideal (𝓞 K)} (hI : (Ideal.absNorm I).Coprime m) : I ≠ ⊥ := by
            rintro rfl; rw [Ideal.absNorm_bot, Nat.coprime_zero_left] at hI; omega
          rw [ite_eq_left hAB, ite_eq_left hA, ite_eq_left hB,
            Ideal.stickelbergerPhi_mul (hne hA) (hne hB)]
          simp
        · exact stickelberger_ite_mul_of_not_coprime σ h }
  finite_setOf_apply_eq_zero :=
    (finite_setOf_not_coprime_absNorm K m).subset fun 𝔭 h𝔭 hcop ↦ by
      rw [Set.mem_ofPred_eq] at h𝔭
      change (if (Ideal.absNorm 𝔭.asIdeal).Coprime m then
        σ (Ideal.stickelbergerPhi 𝔭.asIdeal m) else 0) = 0 at h𝔭
      rw [ite_eq_left hcop] at h𝔭
      exact stickelberger_embedding_ne_zero hm σ hcop h𝔭

/-- Defining evaluation formula of `stickelbergerIdealWeight`. -/
theorem stickelbergerIdealWeight_apply (m : ℕ) [NeZero m] [HasEnoughRootsOfUnity (𝓞 K) m]
    (hm : 2 ≤ m) (σ : K →+* ℂ) (A : Ideal (𝓞 K)) :
    stickelbergerIdealWeight m hm σ A =
      if (Ideal.absNorm A).Coprime m then σ (Ideal.stickelbergerPhi A m) else 0 := (rfl)

/-- On ideals of norm coprime to `m`, `stickelbergerIdealWeight` evaluates to
`σ (Ideal.stickelbergerPhi A m)`. -/
@[grind =]
theorem stickelbergerIdealWeight_apply_of_coprime (m : ℕ) [NeZero m]
    [HasEnoughRootsOfUnity (𝓞 K) m] (hm : 2 ≤ m) (σ : K →+* ℂ) {A : Ideal (𝓞 K)}
    (hA : (Ideal.absNorm A).Coprime m) :
    stickelbergerIdealWeight m hm σ A = σ (Ideal.stickelbergerPhi A m) := ite_eq_left hA

/-- On nonzero ideals coprime to `m 𝓞_K`, `stickelbergerIdealWeight` evaluates to
`σ (Ideal.stickelbergerPhi A m)`. -/
theorem stickelbergerIdealWeight_apply_of_isCoprime (m : ℕ) [NeZero m]
    [HasEnoughRootsOfUnity (𝓞 K) m] (hm : 2 ≤ m) (σ : K →+* ℂ) {A : Ideal (𝓞 K)}
    (hne : A ≠ ⊥) (hA : IsCoprime A (Ideal.span {(m : 𝓞 K)})) :
    stickelbergerIdealWeight m hm σ A = σ (Ideal.stickelbergerPhi A m) :=
  stickelbergerIdealWeight_apply_of_coprime m hm σ
    ((absNorm_coprime_iff_ne_bot_and_isCoprime_span_natCast (by omega)).mpr ⟨hne, hA⟩)

/-- When `(Ideal.absNorm A).Coprime m` fails, `stickelbergerIdealWeight` vanishes. -/
@[simp, grind =]
theorem stickelbergerIdealWeight_apply_of_not_coprime (m : ℕ) [NeZero m]
    [HasEnoughRootsOfUnity (𝓞 K) m] (hm : 2 ≤ m) (σ : K →+* ℂ) {A : Ideal (𝓞 K)}
    (hA : ¬ (Ideal.absNorm A).Coprime m) :
    stickelbergerIdealWeight m hm σ A = 0 := ite_eq_right hA

/-- **The bad primes of `stickelbergerIdealWeight`** are precisely the height-one primes whose
absolute norm is not coprime to `m`. -/
@[simp, grind =]
theorem badPrimes_stickelbergerIdealWeight (m : ℕ) [NeZero m] [HasEnoughRootsOfUnity (𝓞 K) m]
    (hm : 2 ≤ m) (σ : K →+* ℂ) :
    (stickelbergerIdealWeight m hm σ).badPrimes =
      {𝔭 : HeightOneSpectrum (𝓞 K) | ¬ (Ideal.absNorm 𝔭.asIdeal).Coprime m} := by
  ext 𝔭
  rw [MultiplicativeIdealWeight.mem_badPrimes, Set.mem_ofPred_eq, stickelbergerIdealWeight_apply]
  by_cases hcop : (Ideal.absNorm 𝔭.asIdeal).Coprime m
  · rw [ite_eq_left hcop]
    exact ⟨fun h0 ↦ (stickelberger_embedding_ne_zero hm σ hcop h0).elim, fun h ↦ (h hcop).elim⟩
  · simp [hcop]

/-- **Ideal-divisibility formula for the bad primes of `stickelbergerIdealWeight`**: equals the
prime support `{𝔭 : HeightOneSpectrum (𝓞 K) | 𝔭.asIdeal ∣ Ideal.span {(m : 𝓞 K)}}` of `m 𝓞_K`. -/
theorem badPrimes_stickelbergerIdealWeight_eq_dvd_span (m : ℕ) [NeZero m]
    [HasEnoughRootsOfUnity (𝓞 K) m] (hm : 2 ≤ m) (σ : K →+* ℂ) :
    (stickelbergerIdealWeight m hm σ).badPrimes =
      {𝔭 : HeightOneSpectrum (𝓞 K) | 𝔭.asIdeal ∣ Ideal.span {(m : 𝓞 K)}} := by
  ext 𝔭
  rw [badPrimes_stickelbergerIdealWeight, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    not_coprime_absNorm_asIdeal_iff_dvd_span_natCast]

/-- **Archimedean absolute value of `stickelbergerIdealWeight`**: at any ideal `A` of norm coprime
to `m`, `‖stickelbergerIdealWeight m hm σ A‖ = N(A) ^ (m / 2)`. -/
theorem norm_stickelbergerIdealWeight (m : ℕ) [NeZero m] [HasEnoughRootsOfUnity (𝓞 K) m]
    (hm : 2 ≤ m) (σ : K →+* ℂ) {A : Ideal (𝓞 K)} (hA : (Ideal.absNorm A).Coprime m) :
    ‖stickelbergerIdealWeight m hm σ A‖ = (Ideal.absNorm A : ℝ) ^ ((m : ℝ) / 2) := by
  rw [stickelbergerIdealWeight_apply_of_coprime m hm σ hA]
  have hsq := Ideal.stickelbergerPhi_norm_sq hA hm σ
  have hN : 0 ≤ (Ideal.absNorm A : ℝ) := Nat.cast_nonneg _
  have hsq_rhs : ((Ideal.absNorm A : ℝ) ^ ((m : ℝ) / 2)) ^ 2 = (Ideal.absNorm A : ℝ) ^ m := by
    rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hN]
    push_cast; ring_nf
    exact Real.rpow_natCast _ m
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.rpow_nonneg hN _)).mp (hsq.trans hsq_rhs.symm)

/-- **Archimedean absolute value on nonzero ideals coprime to `m 𝓞_K`**: for `A ≠ ⊥` with
`IsCoprime A (Ideal.span {(m : 𝓞 K)})`, `‖σ (Ideal.stickelbergerPhi A m)‖ = N(A) ^ (m / 2)`. -/
theorem norm_stickelbergerIdealWeight_of_isCoprime (m : ℕ) [NeZero m]
    [HasEnoughRootsOfUnity (𝓞 K) m] (hm : 2 ≤ m) (σ : K →+* ℂ) {A : Ideal (𝓞 K)}
    (hne : A ≠ ⊥) (hA : IsCoprime A (Ideal.span {(m : 𝓞 K)})) :
    ‖σ (Ideal.stickelbergerPhi A m)‖ = (Ideal.absNorm A : ℝ) ^ ((m : ℝ) / 2) := by
  have hcop : (Ideal.absNorm A).Coprime m :=
    (absNorm_coprime_iff_ne_bot_and_isCoprime_span_natCast (by omega)).mpr ⟨hne, hA⟩
  rw [← stickelbergerIdealWeight_apply_of_coprime m hm σ hcop,
    norm_stickelbergerIdealWeight m hm σ hcop]

/-- **The unitary Stickelberger--Jacobi ideal weight**: normalizing `stickelbergerIdealWeight` by
`N(A) ^ (-m / 2)` yields a `UnitaryIdealWeight K` of modulus `1` at every prime of norm coprime to
`m`. -/
def stickelbergerUnitaryWeight (m : ℕ) [NeZero m] [HasEnoughRootsOfUnity (𝓞 K) m]
    (hm : 2 ≤ m) (σ : K →+* ℂ) : UnitaryIdealWeight K :=
  ⟨MultiplicativeIdealWeight.normTwist ((m : ℂ) / 2) (stickelbergerIdealWeight m hm σ),
    fun 𝔭 h𝔭 ↦ by
      rw [MultiplicativeIdealWeight.badPrimes_normTwist, badPrimes_stickelbergerIdealWeight,
        Set.mem_ofPred_eq, not_not] at h𝔭
      have hN : 0 < Ideal.absNorm 𝔭.asIdeal :=
        Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr 𝔭.ne_bot)
      rw [MultiplicativeIdealWeight.normTwist_apply, norm_mul,
        norm_stickelbergerIdealWeight m hm σ h𝔭, Complex.norm_natCast_cpow_of_pos hN]
      have hre : (-((m : ℂ) / 2)).re = -((m : ℝ) / 2) := by simp
      rw [hre, ← Real.rpow_add (Nat.cast_pos.mpr hN), add_neg_cancel, Real.rpow_zero]⟩

/-- Underlying multiplicative ideal weight of `stickelbergerUnitaryWeight`. -/
@[simp, grind =]
theorem val_stickelbergerUnitaryWeight (m : ℕ) [NeZero m] [HasEnoughRootsOfUnity (𝓞 K) m]
    (hm : 2 ≤ m) (σ : K →+* ℂ) :
    (stickelbergerUnitaryWeight m hm σ).1 =
      MultiplicativeIdealWeight.normTwist ((m : ℂ) / 2) (stickelbergerIdealWeight m hm σ) := (rfl)

/-- Evaluating `stickelbergerUnitaryWeight` multiplies `stickelbergerIdealWeight` by
`(Ideal.absNorm A : ℂ) ^ (-(m : ℂ) / 2)`. -/
theorem stickelbergerUnitaryWeight_apply (m : ℕ) [NeZero m] [HasEnoughRootsOfUnity (𝓞 K) m]
    (hm : 2 ≤ m) (σ : K →+* ℂ) (A : Ideal (𝓞 K)) :
    (stickelbergerUnitaryWeight m hm σ).1 A =
      stickelbergerIdealWeight m hm σ A * (Ideal.absNorm A : ℂ) ^ (-(m : ℂ) / 2) := by
  rw [val_stickelbergerUnitaryWeight, MultiplicativeIdealWeight.normTwist_apply, neg_div]

/-- On ideals of norm coprime to `m`, `stickelbergerUnitaryWeight` evaluates to
`σ (Ideal.stickelbergerPhi A m) * N(A) ^ (-m / 2)`. -/
@[grind =]
theorem stickelbergerUnitaryWeight_apply_of_coprime (m : ℕ) [NeZero m]
    [HasEnoughRootsOfUnity (𝓞 K) m] (hm : 2 ≤ m) (σ : K →+* ℂ) {A : Ideal (𝓞 K)}
    (hA : (Ideal.absNorm A).Coprime m) :
    (stickelbergerUnitaryWeight m hm σ).1 A =
      σ (Ideal.stickelbergerPhi A m) * (Ideal.absNorm A : ℂ) ^ (-(m : ℂ) / 2) := by
  rw [stickelbergerUnitaryWeight_apply, stickelbergerIdealWeight_apply_of_coprime m hm σ hA]

/-- On nonzero ideals coprime to `m 𝓞_K`, `stickelbergerUnitaryWeight` evaluates to
`σ (Ideal.stickelbergerPhi A m) * N(A) ^ (-m / 2)`. -/
theorem stickelbergerUnitaryWeight_apply_of_isCoprime (m : ℕ) [NeZero m]
    [HasEnoughRootsOfUnity (𝓞 K) m] (hm : 2 ≤ m) (σ : K →+* ℂ) {A : Ideal (𝓞 K)}
    (hne : A ≠ ⊥) (hA : IsCoprime A (Ideal.span {(m : 𝓞 K)})) :
    (stickelbergerUnitaryWeight m hm σ).1 A =
      σ (Ideal.stickelbergerPhi A m) * (Ideal.absNorm A : ℂ) ^ (-(m : ℂ) / 2) :=
  stickelbergerUnitaryWeight_apply_of_coprime m hm σ
    ((absNorm_coprime_iff_ne_bot_and_isCoprime_span_natCast (by omega)).mpr ⟨hne, hA⟩)

/-- When `(Ideal.absNorm A).Coprime m` fails, `stickelbergerUnitaryWeight` vanishes. -/
@[grind =]
theorem stickelbergerUnitaryWeight_apply_of_not_coprime (m : ℕ) [NeZero m]
    [HasEnoughRootsOfUnity (𝓞 K) m] (hm : 2 ≤ m) (σ : K →+* ℂ) {A : Ideal (𝓞 K)}
    (hA : ¬ (Ideal.absNorm A).Coprime m) :
    (stickelbergerUnitaryWeight m hm σ).1 A = 0 := by
  rw [stickelbergerUnitaryWeight_apply, stickelbergerIdealWeight_apply_of_not_coprime m hm σ hA,
    zero_mul]

/-- The bad primes of `stickelbergerUnitaryWeight` coincide with those of
`stickelbergerIdealWeight`: the primes whose absolute norm is not coprime to `m`. -/
@[grind =]
theorem badPrimes_stickelbergerUnitaryWeight (m : ℕ) [NeZero m] [HasEnoughRootsOfUnity (𝓞 K) m]
    (hm : 2 ≤ m) (σ : K →+* ℂ) :
    (stickelbergerUnitaryWeight m hm σ).1.badPrimes =
      {𝔭 : HeightOneSpectrum (𝓞 K) | ¬ (Ideal.absNorm 𝔭.asIdeal).Coprime m} := by
  rw [val_stickelbergerUnitaryWeight, MultiplicativeIdealWeight.badPrimes_normTwist,
    badPrimes_stickelbergerIdealWeight]

/-- **Ideal-divisibility formula for the bad primes of `stickelbergerUnitaryWeight`**: equals the
prime support `{𝔭 : HeightOneSpectrum (𝓞 K) | 𝔭.asIdeal ∣ Ideal.span {(m : 𝓞 K)}}` of `m 𝓞_K`. -/
theorem badPrimes_stickelbergerUnitaryWeight_eq_dvd_span (m : ℕ) [NeZero m]
    [HasEnoughRootsOfUnity (𝓞 K) m] (hm : 2 ≤ m) (σ : K →+* ℂ) :
    (stickelbergerUnitaryWeight m hm σ).1.badPrimes =
      {𝔭 : HeightOneSpectrum (𝓞 K) | 𝔭.asIdeal ∣ Ideal.span {(m : 𝓞 K)}} := by
  rw [badPrimes_stickelbergerUnitaryWeight, ← badPrimes_stickelbergerIdealWeight m hm σ,
    badPrimes_stickelbergerIdealWeight_eq_dvd_span]

end StickelbergerWeight

/-! ### Non-vacuity witnesses for CM-field purity and Stickelberger weights -/

section Witnesses

open GlobalNumberFields LFunctions

/-- **Active CM-field purity witness on `CyclotomicField 4 ℚ`**: `CyclotomicField 4 ℚ` is a CM
number field on which the infinite-order norm-square Grossencharacter
`Grossencharacter.normPowEven (Modulus.one _) even_two` has nonzero purity weight `w = 4` satisfying
`χ.infinityType σ + χ.infinityType (σ ∘ complexConj) = 4` for every complex embedding `σ`. -/
theorem exists_cm_purity_cyclotomicFour :
    ∃ (_ : NumberField.IsCMField (CyclotomicField 4 ℚ))
      (χ : Grossencharacter (CyclotomicField 4 ℚ) (Modulus.one (CyclotomicField 4 ℚ))),
      ¬ χ.toHeckeCharacter.IsFiniteOrder ∧
      (∀ σ : CyclotomicField 4 ℚ →+* ℂ,
        χ.infinityType σ +
          χ.infinityType
            (σ.comp (NumberField.IsCMField.complexConj (CyclotomicField 4 ℚ)).toRingHom) = 4) ∧
      (4 : ℝ) = -2 * χ.idealShift := by
  have : IsCyclotomicExtension ({4} : Set ℕ) ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have hcm : NumberField.IsCMField (CyclotomicField 4 ℚ) :=
    IsCyclotomicExtension.Rat.isCMField (CyclotomicField 4 ℚ) (S := {4}) ⟨4, rfl, by decide⟩
  let χ := Grossencharacter.normPowEven (Modulus.one (CyclotomicField 4 ℚ)) (m := 2) even_two
  refine ⟨hcm, χ, ?_, fun σ ↦ ?_, ?_⟩
  · dsimp only [χ]
    rw [Grossencharacter.normPowEven_def]
    exact Grossencharacter.not_isFiniteOrder_normPowInt _ two_ne_zero (fun _ _ ↦ even_two)
  · simp only [χ, Grossencharacter.infinityType_normPowEven]
    norm_num
  · simp only [χ, Grossencharacter.idealShift_normPowEven, Int.cast_ofNat]
    norm_num

/-- **Active Stickelberger--Jacobi unitary weight witness on `ℚ` (`m = 2`)**: `𝓞 ℚ` contains `-1`
as a primitive quadratic root of unity (`HasEnoughRootsOfUnity (𝓞 ℚ) 2`), and at the rational primes
`𝔭₃` over `3` (coprime to `2 𝓞_ℚ`) and `𝔭₂` over `2` (dividing `2 𝓞_ℚ`), the unitary Stickelberger
weight has norm `1` at `𝔭₃` and vanishes at `𝔭₂`. -/
theorem exists_stickelbergerUnitaryWeight_rat_two :
    ∃ (_ : HasEnoughRootsOfUnity (𝓞 ℚ) 2)
      (W : UnitaryIdealWeight ℚ) (𝔭₃ 𝔭₂ : HeightOneSpectrum (𝓞 ℚ)),
      IsCoprime 𝔭₃.asIdeal (Ideal.span {(2 : 𝓞 ℚ)}) ∧
      ‖W.1 𝔭₃.asIdeal‖ = 1 ∧
      𝔭₂.asIdeal ∣ Ideal.span {(2 : 𝓞 ℚ)} ∧
      W.1 𝔭₂.asIdeal = 0 := by
  have hroot : HasEnoughRootsOfUnity (𝓞 ℚ) 2 :=
    ⟨⟨-1, IsPrimitiveRoot.neg_one 0 (by decide)⟩, inferInstance⟩
  let σ : ℚ →+* ℂ := Rat.castHom ℂ
  let W : UnitaryIdealWeight ℚ := stickelbergerUnitaryWeight 2 le_rfl σ
  let 𝔭₃ : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨3, by decide⟩
  let 𝔭₂ : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩
  have hN₃ : Ideal.absNorm 𝔭₃.asIdeal = 3 := by
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact congrArg Subtype.val
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨3, by decide⟩)
  have hN₂ : Ideal.absNorm 𝔭₂.asIdeal = 2 := by
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact congrArg Subtype.val
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨2, Nat.prime_two⟩)
  have hcop₃ : (Ideal.absNorm 𝔭₃.asIdeal).Coprime 2 := by rw [hN₃]; decide
  have hnot₂ : ¬ (Ideal.absNorm 𝔭₂.asIdeal).Coprime 2 := by rw [hN₂]; decide
  have hisCop₃ : IsCoprime 𝔭₃.asIdeal (Ideal.span {(2 : 𝓞 ℚ)}) :=
    ((absNorm_coprime_iff_ne_bot_and_isCoprime_span_natCast (by decide)).mp hcop₃).2
  have hdvd₂ : 𝔭₂.asIdeal ∣ Ideal.span {(2 : 𝓞 ℚ)} :=
    (not_coprime_absNorm_asIdeal_iff_dvd_span_natCast 𝔭₂ 2).mp hnot₂
  have hgood₃ : 𝔭₃ ∉ W.1.badPrimes := by
    rw [badPrimes_stickelbergerUnitaryWeight 2 le_rfl σ, Set.mem_ofPred_eq, not_not]
    exact hcop₃
  refine ⟨hroot, W, 𝔭₃, 𝔭₂, hisCop₃, W.2 𝔭₃ hgood₃, hdvd₂,
    stickelbergerUnitaryWeight_apply_of_not_coprime 2 le_rfl σ hnot₂⟩

end Witnesses

end TauCeti
