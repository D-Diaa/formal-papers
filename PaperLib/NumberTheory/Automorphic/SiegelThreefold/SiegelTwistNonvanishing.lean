/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.FundamentalDiscriminant
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.Basic
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion
public import TauCeti.NumberTheory.FundamentalDiscriminant
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fundamental-Discriminant Siegel Nonvanishing, Katsurada Series, and Mod-`ℓ` Half-Integral Twists

Formalizes the arithmetic foundations of Garrett--Böcherer / Katsurada / Ono--Skinner mod-`ℓ`
fundamental-discriminant nonvanishing for genus-`2` Siegel modular forms, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Fundamental Positive-Definite Matrices and Katsurada Local Siegel Series**: defines
   `siegelMatContent`, `IsFundamentalPosDefMat` (via Mathlib's `Int.IsFundamentalDiscr`), the
   explicit canonical discriminant realization `canonicalFundMat`, the exact quadratic discriminant
   conductor valuation `quadConductorVal`, and the genus-`2` Katsurada--Kitaoka local correction
   polynomial `katsuradaLocalPoly`. Proves unconditionally that every fundamental matrix `T` is
   primitive (`siegelMatContent T = 1`), has `quadConductorVal p T.disc4 = 0` at every prime `p`,
   has trivial Katsurada correction polynomial `F_p(T, X) = 1`, and reduces the unramified local
   Siegel series at every prime `p ∤ T.disc4` to the exact quadratic-character Euler factor
   `1 - χ_{-D}(p) p X`.
2. **Half-Integral-Weight Kohnen Plus-Space, Quadratic Twists, and Mod-`ℓ` Nonvanishing**: defines
   the pure-data half-integral-weight Fourier expansion carrier `HalfIntWeightQExp`, Kohnen
   plus-space support `IsKohnenPlusSupported`, quadratic twist operators `twistQExp` and
   `quadTwistQExp`, Hecke `U_{p^2}` (`heckeUpSq`), coprime/square/fundamental sifting operators
   (`siftCoprime`, `siftSquare`, `siftFundamentalCoprime`), and mod-`𝔪` reduction. Proves the
   mod-`𝔪` Ono--Skinner fundamental-support unit theorem, square-sifting criterion, and quadratic
   twist unit preservation.
3. **Elementary Coprime Fundamental-Discriminant Existence and Prescribed Legendre Signs**: proves
   Euclid's theorem for infinitely many primes `q ≡ 3 [MOD 4]` above any bound `B`, constructs
   infinitely many (and an effectively bounded minimal) coprime fundamental discriminants and
   matrices `T ∈ Λ₂^{>0}` with `Nat.Coprime T.disc4 (2 * M₀ * ℓ)`, and constructs CRT residue
   classes realizing arbitrary prescribed local Legendre signs at finitely many odd primes.

## Main definitions

* `siegelMatContent`, `IsFundamentalPosDefMat`, `canonicalFundMat`: content `gcd(n, |r|, m)`,
  fundamental positive-definite matrix predicate, and canonical matrix of discriminant `D`.
* `quadConductorVal`, `katsuradaLocalPoly`, `siegelLocalQuadFactor`: exact quadratic conductor
  valuation, genus-`2` Katsurada--Kitaoka local polynomial `F_p(T, X)`, and quadratic Euler factor.
* `HalfIntWeightQExp`, `IsKohnenPlusSupported`, `twistQExp`, `quadTwistQExp`, `heckeUpSq`,
  `siftCoprime`, `siftSquare`, `siftFundamentalCoprime`, `minimalCoprimeFundDiscr`.

## Main results

* `isFundamentalPosDefMat_iff`, `isFundamentalPosDefMat_of_coprime_two_iff`,
  `IsFundamentalPosDefMat.isPrimitive`, `isFundamentalPosDefMat_canonicalFundMat`.
* `quadConductorVal_eq_zero_of_isFundamentalDiscr`,
  `katsuradaLocalPoly_eq_one_of_isFundamentalPosDefMat`,
  `siegelLocalSeries_unramified_factor_of_isFundamentalPosDefMat`.
* `exists_coprime_fundamental_unit_of_mod_ne_zero`,
  `exists_fundamental_unit_of_square_sifted_support`,
  `isUnit_quadTwistQExp_of_coprime_unit`.
* `exists_prime_mod_four_eq_three_gt`, `exists_coprime_fundamental_discr_gt`,
  `exists_infinitely_many_coprime_fundamental_mats`, `minimalCoprimeFundDiscr_spec`,
  `exists_crt_disc_with_prescribed_legendre_signs`.

## References

* S. Böcherer, *Über die Fourier-Jacobi-Entwicklung Siegelscher Eisensteinreihen*, Math. Z.
  **183** (1983), 21--46; *Über die Funktionalgleichung automorpher $L$-Funktionen zur Siegelschen
  Modulgruppe*, J. Reine Angew. Math. **362** (1985), 146--168.
* P. B. Garrett, *Pullbacks of Eisenstein series; applications*, in *Automorphic Forms of Several
  Variables*, Birkhäuser, Boston, 1984, 114--137.
* H. Katsurada, *An explicit formula for Siegel series*, Amer. J. Math. **121** (1999), 415--452.
* K. Ono and C. Skinner, *Fourier coefficients of half-integral weight modular forms modulo $\ell$*,
  Ann. of Math. (2) **147** (1998), 453--470; *Non-vanishing of quadratic twists of modular
  $L$-functions*, Invent. Math. **134** (1998), 651--660.
* C. Skinner and E. Urban, *The Iwasawa main conjectures for $\mathrm{GL}_2$*, Invent. Math.
  **195** (2014), 1--277.
-/

public section

noncomputable section

open IsLocalRing Polynomial
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Fundamental Discriminants, Primitive Matrices, and Katsurada Local Siegel Series -/

section FundamentalMatricesAndKatsurada

/-- Content `gcd(n, |r|, m)` of a half-integral symmetric matrix `T ∈ Λ₂⁺`. -/
@[expose]
def siegelMatContent (T : HalfIntSym2Pos) : ℕ :=
  Nat.gcd T.n (Nat.gcd T.r.natAbs T.m)

@[simp]
theorem siegelMatContent_zero : siegelMatContent (0 : HalfIntSym2Pos) = 0 := rfl

@[simp]
theorem siegelMatContent_mk (n : ℕ) (r : ℤ) (m : ℕ) (h : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ)) :
    siegelMatContent (HalfIntSym2Pos.mk n r m h) = Nat.gcd n (Nat.gcd r.natAbs m) := rfl

/-- Fundamental positive-definite half-integral matrix predicate: `T ∈ Λ₂^{>0}` (`0 < T.disc4`)
such that `-T.disc4` is a fundamental quadratic discriminant (`Int.IsFundamentalDiscr`). -/
@[expose]
def IsFundamentalPosDefMat (T : HalfIntSym2Pos) : Prop :=
  T.IsPosDef ∧ Int.IsFundamentalDiscr (-(T.disc4 : ℤ))

private theorem squarefree_neg_natCast_iff (n : ℕ) : Squarefree (-(n : ℤ)) ↔ Squarefree n := by
  rw [← Int.squarefree_natAbs, Int.natAbs_neg, Int.natAbs_natCast]

/-- Explicit congruence and squarefree characterization of `IsFundamentalPosDefMat T`:
`0 < T.disc4`, and either `T.disc4 ≡ 3 [MOD 4]` is squarefree, or `T.disc4 ≡ 0 [MOD 4]` with
`T.disc4 / 4` squarefree and `T.disc4 % 16 ∈ {4, 8}` (equivalently `16 ∤ T.disc4`,
`T.disc4 % 16 ≠ 12`, and `Squarefree (ordCompl[2] T.disc4)`). -/
theorem isFundamentalPosDefMat_iff (T : HalfIntSym2Pos) :
    IsFundamentalPosDefMat T ↔
      0 < T.disc4 ∧
        ((T.disc4 % 4 = 3 ∧ Squarefree T.disc4) ∨
          (T.disc4 % 4 = 0 ∧ Squarefree (T.disc4 / 4) ∧
            (T.disc4 % 16 = 4 ∨ T.disc4 % 16 = 8))) := by
  rw [IsFundamentalPosDefMat, HalfIntSym2Pos.isPosDef_iff_disc4_pos,
    Int.isFundamentalDiscr_iff_squarefree]
  refine and_congr_right fun _ ↦ ?_
  have hdiv4 : (-(T.disc4 : ℤ)) / 4 = -((T.disc4 / 4 : ℕ) : ℤ) ↔ T.disc4 % 4 = 0 := by
    constructor <;> omega
  constructor
  · rintro (⟨h1, hsf⟩ | ⟨h0, hsf4, hmod4⟩)
    · exact Or.inl ⟨by omega, (squarefree_neg_natCast_iff _).mp hsf⟩
    · have h4 : T.disc4 % 4 = 0 := by omega
      have hq : (-(T.disc4 : ℤ)) / 4 = -((T.disc4 / 4 : ℕ) : ℤ) := hdiv4.mpr h4
      rw [hq, squarefree_neg_natCast_iff] at hsf4
      rw [hq] at hmod4
      exact Or.inr ⟨h4, hsf4, by omega⟩
  · rintro (⟨h3, hsf⟩ | ⟨h4, hsf4, h16⟩)
    · exact Or.inl ⟨by omega, (squarefree_neg_natCast_iff _).mpr hsf⟩
    · have hq : (-(T.disc4 : ℤ)) / 4 = -((T.disc4 / 4 : ℕ) : ℤ) := hdiv4.mpr h4
      refine Or.inr ⟨by omega, ?_, ?_⟩
      · rw [hq, squarefree_neg_natCast_iff]; exact hsf4
      · rw [hq]; omega

/-- For odd `T.disc4` (in particular whenever `Nat.Coprime T.disc4 (2 * N * ℓ)`),
`IsFundamentalPosDefMat T` is equivalent to `0 < T.disc4 ∧ T.disc4 % 4 = 3 ∧ Squarefree T.disc4`. -/
theorem isFundamentalPosDefMat_of_coprime_two_iff {T : HalfIntSym2Pos}
    (hodd : Nat.Coprime T.disc4 2) :
    IsFundamentalPosDefMat T ↔ 0 < T.disc4 ∧ T.disc4 % 4 = 3 ∧ Squarefree T.disc4 := by
  rw [isFundamentalPosDefMat_iff]
  have h2 : T.disc4 % 2 = 1 := by
    have hnd : ¬ (2 ∣ T.disc4) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hodd.symm
    omega
  constructor
  · rintro ⟨hpos, h3 | h0⟩
    · exact ⟨hpos, h3⟩
    · omega
  · rintro ⟨hpos, h3, hsf⟩
    exact ⟨hpos, Or.inl ⟨h3, hsf⟩⟩

/-- Every fundamental positive-definite matrix `T` has `T.disc4 % 16 ≠ 0`, `T.disc4 % 16 ≠ 12`,
and squarefree odd part `Squarefree (ordCompl[2] T.disc4)`. -/
theorem IsFundamentalPosDefMat.mod_sixteen_and_oddPart_squarefree {T : HalfIntSym2Pos}
    (hT : IsFundamentalPosDefMat T) :
    T.disc4 % 16 ≠ 0 ∧ T.disc4 % 16 ≠ 12 ∧ Squarefree (ordCompl[2] T.disc4) := by
  obtain ⟨hpos, h3 | ⟨h4, hsf4, h16⟩⟩ := (isFundamentalPosDefMat_iff T).mp hT
  · refine ⟨by omega, by omega, ?_⟩
    have hnd2 : ¬ 2 ∣ T.disc4 := by omega
    rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd T.disc4 Nat.prime_two).mpr (Or.inr hnd2)]
    exact h3.2
  · refine ⟨by omega, by omega, ?_⟩
    have hdvd : ordCompl[2] T.disc4 ∣ T.disc4 / 4 := by
      have hmul : 4 * (T.disc4 / 4) = T.disc4 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h4)
      have hcop : Nat.Coprime (ordCompl[2] T.disc4) 4 := by
        have hcop2 : Nat.Coprime (ordCompl[2] T.disc4) 2 :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
            (Nat.not_dvd_ordCompl Nat.prime_two hpos.ne') |>.symm
        simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hcop2.pow_right 2
      exact hcop.dvd_of_dvd_mul_left (hmul.symm ▸ Nat.ordCompl_dvd T.disc4 2)
    exact hsf4.squarefree_of_dvd hdvd

/-- **Primitivity of Fundamental Matrices**: every fundamental positive-definite matrix
`T ∈ Λ₂^{>0}` is automatically primitive (`siegelMatContent T = 1`). -/
theorem IsFundamentalPosDefMat.isPrimitive {T : HalfIntSym2Pos}
    (hT : IsFundamentalPosDefMat T) : siegelMatContent T = 1 := by
  set d : ℕ := siegelMatContent T
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
    have h1 := Nat.gcd_eq_zero_iff.mp hd0
    have hpos := HalfIntSym2Pos.pos_of_isPosDef hT.1
    omega
  have hdn : d ∣ T.n := Nat.gcd_dvd_left _ _
  have hdr : (d : ℤ) ∣ T.r :=
    Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  have hdm : d ∣ T.m := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  let T' : HalfIntSym2Pos := divAllMat hd_pos T hdn hdr hdm
  have hmul : d ^ 2 * T'.disc4 = T.disc4 := disc4_divAllMat_mul hd_pos T hdn hdr hdm
  have hmulZ : -(T.disc4 : ℤ) = (d : ℤ) ^ 2 * (-(T'.disc4 : ℤ)) := by
    have h := congrArg (fun k : ℕ ↦ -(k : ℤ)) hmul.symm
    simpa only [Nat.cast_mul, Nat.cast_pow, mul_neg] using h
  have hmod : (-(T'.disc4 : ℤ)) % 4 = 0 ∨ (-(T'.disc4 : ℤ)) % 4 = 1 := by
    rw [HalfIntSym2Pos.disc4_cast]
    have hsq := Int.sq_emod_four T'.r
    have hneg : -(4 * (T'.n : ℤ) * (T'.m : ℤ) - T'.r ^ 2) =
        T'.r ^ 2 - 4 * ((T'.n : ℤ) * (T'.m : ℤ)) := by ring
    rw [hneg]
    omega
  exact hT.2.eq_one_of_eq_sq_mul hmulZ hmod

/-- Canonical half-integral matrix of discriminant `D`: returns `(1, 1, (D + 1) / 4)` for
`D ≡ 3 [MOD 4]` and `(1, 0, D / 4)` otherwise (with exact `disc4 = D` when `D % 4 ∈ {0, 3}`). -/
@[expose]
def canonicalFundMat (D : ℕ) : HalfIntSym2Pos :=
  if h3 : D % 4 = 3 then
    HalfIntSym2Pos.mk 1 1 ((D + 1) / 4) (by omega)
  else
    HalfIntSym2Pos.mk 1 0 (D / 4) (by positivity)

@[simp]
theorem disc4_canonicalFundMat {D : ℕ} (hmod : D % 4 = 3 ∨ D % 4 = 0) :
    (canonicalFundMat D).disc4 = D := by
  dsimp only [canonicalFundMat]
  split_ifs with h3
  · apply Int.natCast_inj.mp
    rw [HalfIntSym2Pos.disc4_cast, HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r, HalfIntSym2Pos.mk_m]
    omega
  · apply Int.natCast_inj.mp
    rw [HalfIntSym2Pos.disc4_cast, HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r, HalfIntSym2Pos.mk_m]
    omega

theorem isPosDef_canonicalFundMat {D : ℕ} (hpos : 0 < D) (hmod : D % 4 = 3 ∨ D % 4 = 0) :
    (canonicalFundMat D).IsPosDef := by
  rw [HalfIntSym2Pos.isPosDef_iff_disc4_pos, disc4_canonicalFundMat hmod]
  exact hpos

theorem isFundamentalPosDefMat_canonicalFundMat {D : ℕ} (hpos : 0 < D)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    IsFundamentalPosDefMat (canonicalFundMat D) := by
  have hmod : D % 4 = 3 ∨ D % 4 = 0 := by
    have h := hD.emod_four_eq_zero_or_one; omega
  refine ⟨isPosDef_canonicalFundMat hpos hmod, ?_⟩
  rw [disc4_canonicalFundMat hmod]
  exact hD

/-- Exact `p`-adic quadratic discriminant conductor valuation `e_p(D)` such that `p^{2 e_p(D)}` is
the maximal power of `p^2` dividing `-D` with quotient still congruent to `0, 1 [MOD 4]`. -/
@[expose]
def quadConductorVal (p D : ℕ) : ℕ :=
  if p = 2 then
    if (D / 4 ^ (multiplicity 2 D / 2)) % 4 = 3 then multiplicity 2 D / 2
    else multiplicity 2 D / 2 - 1
  else
    multiplicity p D / 2

theorem quadConductorVal_of_ne_two {p : ℕ} (hp2 : p ≠ 2) (D : ℕ) :
    quadConductorVal p D = multiplicity p D / 2 := by
  dsimp only [quadConductorVal]
  exact ite_eq_right hp2

/-- For every prime `p` and every fundamental discriminant `-D` (`0 < D`), the quadratic conductor
valuation vanishes: `quadConductorVal p D = 0`. -/
theorem quadConductorVal_eq_zero_of_isFundamentalDiscr {p D : ℕ} (hp : p.Prime) (hpos : 0 < D)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) : quadConductorVal p D = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨_, hsf⟩ | ⟨h0, hsf4, hmod4⟩
  · have hsfN : Squarefree D := (squarefree_neg_natCast_iff D).mp hsf
    have hlt2 : multiplicity p D < 2 := by
      by_contra hge
      have hd2 : p ^ 2 ∣ D := (multiplicity_dvd_iff_le hpos.ne').mpr (by omega)
      exact hp.not_isUnit (hsfN p (by simpa [sq] using hd2))
    have hdiv0 : multiplicity p D / 2 = 0 := Nat.div_eq_of_lt hlt2
    by_cases hp2 : p = 2
    · subst hp2
      dsimp only [quadConductorVal]
      rw [ite_eq_left rfl, hdiv0]
      split_ifs <;> omega
    · dsimp only [quadConductorVal]
      rw [ite_eq_right hp2, hdiv0]
  · have h4 : D % 4 = 0 := by omega
    have hq : (-(D : ℤ)) / 4 = -((D / 4 : ℕ) : ℤ) := by omega
    rw [hq, squarefree_neg_natCast_iff] at hsf4
    rw [hq] at hmod4
    have h16 : D % 16 = 4 ∨ D % 16 = 8 := by omega
    by_cases hp2 : p = 2
    · subst hp2
      have hlt4 : multiplicity 2 D < 4 := by
        by_contra hge
        have hd16 : 2 ^ 4 ∣ D := (multiplicity_dvd_iff_le hpos.ne').mpr (by omega)
        omega
      have hge2 : 2 ≤ multiplicity 2 D := by
        have hd4 : 2 ^ 2 ∣ D := by omega
        exact (multiplicity_dvd_iff_le hpos.ne').mp hd4
      have hhalf : multiplicity 2 D / 2 = 1 := by omega
      have hrem : (D / 4) % 4 ≠ 3 := by omega
      dsimp only [quadConductorVal]
      rw [ite_eq_left rfl, hhalf, pow_one, ite_eq_right hrem]
    · have hlt2 : multiplicity p D < 2 := by
        by_contra hge
        have hd2 : p ^ 2 ∣ D := (multiplicity_dvd_iff_le hpos.ne').mpr (by omega)
        have hcop : Nat.Coprime (p ^ 2) 4 := by
          have hp2' : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
          simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using (hp2'.pow_left 2).pow_right 2
        have hmul : 4 * (D / 4) = D := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h4)
        have hd4' : p ^ 2 ∣ D / 4 := hcop.dvd_of_dvd_mul_left (hmul.symm ▸ hd2)
        exact hp.not_isUnit (hsf4 p (by simpa [sq] using hd4'))
      dsimp only [quadConductorVal]
      rw [ite_eq_right hp2]
      exact Nat.div_eq_of_lt hlt2

/-- Genus-`2` Katsurada--Kitaoka local correction polynomial `F_p(T, X) ∈ R[X]` at content
valuation `a = v_p(c(T))`, quadratic conductor valuation `e = e_p(T.disc4)`, and Kronecker value
`χ = χ_{-D_0}(p) ∈ {-1, 0, 1}`:
`F_p(T, X) = ∑_{i=0}^{a} p^i X^{2i} (∑_{j=0}^{e-i} (p X)^j - χ X ∑_{j=0}^{e-i-1} (p X)^j)`. -/
@[expose]
def katsuradaLocalPoly (R : Type*) [CommRing R] (p a e : ℕ) (χ : ℤ) : R[X] :=
  ∑ i ∈ Finset.range (a + 1),
    C ((p : R) ^ i) * X ^ (2 * i) *
      ((∑ j ∈ Finset.range (e - i + 1), (C (p : R) * X) ^ j) -
        C (χ : R) * X * (∑ j ∈ Finset.range (e - i), (C (p : R) * X) ^ j))

@[simp]
theorem katsuradaLocalPoly_zero_zero (R : Type*) [CommRing R] (p : ℕ) (χ : ℤ) :
    katsuradaLocalPoly R p 0 0 χ = 1 := by
  simp [katsuradaLocalPoly]

/-- At `a = 1, e = 1` (e.g., `T = (p, 0, p)`), `katsuradaLocalPoly R p 1 1 χ` equals
`1 + (p - χ) X + p X^2`. -/
theorem katsuradaLocalPoly_one_one (R : Type*) [CommRing R] (p : ℕ) (χ : ℤ) :
    katsuradaLocalPoly R p 1 1 χ =
      1 + C ((p : R) - (χ : R)) * X + C (p : R) * X ^ 2 := by
  simp only [katsuradaLocalPoly, Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero,
    Nat.sub_self, zero_add, pow_zero, pow_one, mul_zero, mul_one, one_mul, map_one, map_sub]
  ring

/-- Base-change functoriality of `katsuradaLocalPoly` under any ring homomorphism `f : R →+* S`. -/
theorem map_katsuradaLocalPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p a e : ℕ) (χ : ℤ) :
    (katsuradaLocalPoly R p a e χ).map f = katsuradaLocalPoly S p a e χ := by
  simp [katsuradaLocalPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_pow]

/-- Unramified quadratic-character Euler factor `1 - χ_{-D}(p) * p * X` of the genus-`2` local
Siegel series at prime `p` and positive discriminant `D`. -/
@[expose]
def siegelLocalQuadFactor (R : Type*) [CommRing R] (D p : ℕ) (X : R) : R :=
  1 - (TauCeti.kroneckerSym (-(D : ℤ)) (p : ℤ) : R) * (p : R) * X

/-- **Triviality of Katsurada Local Correction Polynomial for Fundamental Matrices**: for EVERY
fundamental positive-definite matrix `T` and EVERY prime `p`, both `v_p(c(T)) = 0` and
`e_p(T.disc4) = 0`, so `katsuradaLocalPoly = 1` identically in `R[X]`. -/
theorem katsuradaLocalPoly_eq_one_of_isFundamentalPosDefMat (R : Type*) [CommRing R]
    {T : HalfIntSym2Pos} (hT : IsFundamentalPosDefMat T) {p : ℕ} (hp : p.Prime) :
    multiplicity p (siegelMatContent T) = 0 ∧
      quadConductorVal p T.disc4 = 0 ∧
      katsuradaLocalPoly R p (multiplicity p (siegelMatContent T))
        (quadConductorVal p T.disc4) (TauCeti.kroneckerSym (-(T.disc4 : ℤ)) (p : ℤ)) = 1 := by
  have hc : siegelMatContent T = 1 := hT.isPrimitive
  have ha : multiplicity p (siegelMatContent T) = 0 := by
    rw [hc]; exact multiplicity_eq_zero_of_not_dvd hp.not_dvd_one
  have hpos : 0 < T.disc4 := (HalfIntSym2Pos.isPosDef_iff_disc4_pos T).mp hT.1
  have he : quadConductorVal p T.disc4 = 0 :=
    quadConductorVal_eq_zero_of_isFundamentalDiscr hp hpos hT.2
  exact ⟨ha, he, by rw [ha, he, katsuradaLocalPoly_zero_zero]⟩

/-- **Unramified Local Siegel Series Reduction at Fundamental Matrices**: for every fundamental
`T ∈ Λ₂^{>0}` and every prime `p ∤ T.disc4` (in particular for `Nat.Coprime T.disc4 (2 * N * ℓ)`
and all `p ∣ 2 * N * ℓ`), the Kronecker symbol `χ_{-T.disc4}(p) ∈ {1, -1}` is a unit in every
commutative ring `R`, the Katsurada correction evaluates to `1`, and the normalized local Siegel
series satisfies `(1 - χ_{-D}(p) p X) * b_p = (1 - X)(1 - p^2 X^2)`. -/
theorem siegelLocalSeries_unramified_factor_of_isFundamentalPosDefMat (R : Type*) [CommRing R]
    {T : HalfIntSym2Pos} (hT : IsFundamentalPosDefMat T) {p : ℕ} (hp : p.Prime)
    (hnd : ¬ p ∣ T.disc4) (x : R) :
    (TauCeti.kroneckerSym (-(T.disc4 : ℤ)) (p : ℤ) = 1 ∨
        TauCeti.kroneckerSym (-(T.disc4 : ℤ)) (p : ℤ) = -1) ∧
      IsUnit (TauCeti.kroneckerSym (-(T.disc4 : ℤ)) (p : ℤ) : R) ∧
      (katsuradaLocalPoly R p (multiplicity p (siegelMatContent T))
        (quadConductorVal p T.disc4) (TauCeti.kroneckerSym (-(T.disc4 : ℤ)) (p : ℤ))).eval x = 1 ∧
      ∀ b_p : R,
        siegelLocalQuadFactor R T.disc4 p x * b_p =
          (1 - x) * (1 - (p : R) ^ 2 * x ^ 2) *
            (katsuradaLocalPoly R p (multiplicity p (siegelMatContent T))
              (quadConductorVal p T.disc4) (TauCeti.kroneckerSym (-(T.disc4 : ℤ)) (p : ℤ))).eval x →
        siegelLocalQuadFactor R T.disc4 p x * b_p = (1 - x) * (1 - (p : R) ^ 2 * x ^ 2) := by
  have hne0 : TauCeti.kroneckerSym (-(T.disc4 : ℤ)) (p : ℤ) ≠ 0 := by
    rw [ne_eq, TauCeti.kroneckerSym_eq_zero_iff, not_not, Int.gcd_eq_natAbs_gcd_natAbs,
      Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast]
    exact ((hp.coprime_iff_not_dvd.mpr hnd).symm).gcd_eq_one
  have hpm : TauCeti.kroneckerSym (-(T.disc4 : ℤ)) (p : ℤ) = 1 ∨
      TauCeti.kroneckerSym (-(T.disc4 : ℤ)) (p : ℤ) = -1 :=
    (TauCeti.kroneckerSym_trichotomy _ _).resolve_left hne0
  have hu : IsUnit (TauCeti.kroneckerSym (-(T.disc4 : ℤ)) (p : ℤ) : R) := by
    rcases hpm with h1 | hm1
    · rw [h1]; simp
    · rw [hm1]; simp
  have hkat := (katsuradaLocalPoly_eq_one_of_isFundamentalPosDefMat R hT hp).2.2
  have hev : (katsuradaLocalPoly R p (multiplicity p (siegelMatContent T))
      (quadConductorVal p T.disc4) (TauCeti.kroneckerSym (-(T.disc4 : ℤ)) (p : ℤ))).eval x = 1 := by
    rw [hkat, Polynomial.eval_one]
  refine ⟨hpm, hu, hev, fun b_p hb ↦ ?_⟩
  rw [hev, mul_one] at hb
  exact hb

end FundamentalMatricesAndKatsurada

/-! ### 2. Half-Integral-Weight Kohnen Plus-Space, Twists, Sifting, and Mod-`ℓ` Nonvanishing -/

section HalfIntWeightModEll

/-- Pure-data carrier of formal half-integral-weight Fourier expansions `∑_{n ≥ 0} c(n) q^n` with
coefficients in `R` (zero `Prop` fields). -/
@[ext]
structure HalfIntWeightQExp (R : Type*) where
  /-- `n`-th Fourier coefficient `c(n) ∈ R`. -/
  coeff : ℕ → R

namespace HalfIntWeightQExp

variable {R S : Type*}

section AddCommGroupInst

variable [CommRing R]

instance instZero : Zero (HalfIntWeightQExp R) := ⟨⟨fun _ ↦ 0⟩⟩

instance instAdd : Add (HalfIntWeightQExp R) := ⟨fun f g ↦ ⟨fun n ↦ f.coeff n + g.coeff n⟩⟩

instance instNeg : Neg (HalfIntWeightQExp R) := ⟨fun f ↦ ⟨fun n ↦ -f.coeff n⟩⟩

instance instSub : Sub (HalfIntWeightQExp R) := ⟨fun f g ↦ ⟨fun n ↦ f.coeff n - g.coeff n⟩⟩

instance instSMul {A : Type*} [SMul A R] : SMul A (HalfIntWeightQExp R) :=
  ⟨fun c f ↦ ⟨fun n ↦ c • f.coeff n⟩⟩

@[simp] theorem coeff_zero (n : ℕ) : (0 : HalfIntWeightQExp R).coeff n = 0 := rfl

@[simp] theorem coeff_add (f g : HalfIntWeightQExp R) (n : ℕ) :
    (f + g).coeff n = f.coeff n + g.coeff n := rfl

@[simp] theorem coeff_neg (f : HalfIntWeightQExp R) (n : ℕ) : (-f).coeff n = -f.coeff n := rfl

@[simp] theorem coeff_sub (f g : HalfIntWeightQExp R) (n : ℕ) :
    (f - g).coeff n = f.coeff n - g.coeff n := rfl

@[simp] theorem coeff_smul (c : R) (f : HalfIntWeightQExp R) (n : ℕ) :
    (c • f).coeff n = c * f.coeff n := rfl

instance instAddCommGroup : AddCommGroup (HalfIntWeightQExp R) where
  add_assoc _ _ _ := by ext n; exact add_assoc _ _ _
  zero_add _ := by ext n; exact zero_add _
  add_zero _ := by ext n; exact add_zero _
  nsmul n f := n • f
  nsmul_zero _ := by ext n; exact zero_nsmul _
  nsmul_succ _ _ := by ext n; exact succ_nsmul _ _
  zsmul z f := z • f
  zsmul_zero' _ := by ext n; exact zero_zsmul _
  zsmul_succ' _ _ := by ext n; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext n; exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext n; exact neg_add_cancel _
  add_comm _ _ := by ext n; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext n; exact sub_eq_add_neg _ _

instance instModule : Module R (HalfIntWeightQExp R) where
  one_smul _ := by ext n; exact one_mul _
  mul_smul _ _ _ := by ext n; exact mul_assoc _ _ _
  smul_zero _ := by ext; exact mul_zero _
  smul_add _ _ _ := by ext n; exact mul_add _ _ _
  add_smul _ _ _ := by ext n; exact add_mul _ _ _
  zero_smul _ := by ext n; exact zero_mul _

/-- Coefficientwise base-change additive homomorphism
`HalfIntWeightQExp R →+ HalfIntWeightQExp S` (in particular mod-`𝔪` reduction). -/
@[expose]
def map [CommRing S] (f : R →+* S) : HalfIntWeightQExp R →+ HalfIntWeightQExp S where
  toFun g := ⟨fun n ↦ f (g.coeff n)⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp]
theorem coeff_map [CommRing S] (f : R →+* S) (g : HalfIntWeightQExp R) (n : ℕ) :
    (map f g).coeff n = f (g.coeff n) := rfl

end AddCommGroupInst

end HalfIntWeightQExp

/-- Kohnen plus-space Fourier support predicate at half-integral weight `k + 1/2`:
`c(n) = 0` unless `(-1)^k * n ≡ 0, 1 [MOD 4]`. For odd `k = 2m + 1` (the Böcherer--Waldspurger
shadow of genus-`2` regular weight `(2m + 2, 3)`), this cuts out `n ≡ 0, 3 [MOD 4]`. -/
@[expose]
def IsKohnenPlusSupported {R : Type*} [Zero R] (k : ℕ) (g : HalfIntWeightQExp R) : Prop :=
  ∀ n : ℕ, ((-1 : ℤ) ^ k * (n : ℤ)) % 4 ≠ 0 → ((-1 : ℤ) ^ k * (n : ℤ)) % 4 ≠ 1 → g.coeff n = 0

/-- For odd `k` (in particular `k = 2 * m + 1`), `IsKohnenPlusSupported k g` is equivalent to
vanishing outside `n ≡ 0, 3 [MOD 4]`. -/
theorem isKohnenPlusSupported_odd_iff {R : Type*} [Zero R] {k : ℕ} (hk : Odd k)
    (g : HalfIntWeightQExp R) :
    IsKohnenPlusSupported k g ↔ ∀ n : ℕ, n % 4 ≠ 0 → n % 4 ≠ 3 → g.coeff n = 0 := by
  have hpow : (-1 : ℤ) ^ k = -1 := hk.neg_one_pow
  simp only [IsKohnenPlusSupported, hpow, neg_one_mul]
  refine forall_congr' fun n ↦ ?_
  have h1 : (-(n : ℤ)) % 4 ≠ 0 ↔ n % 4 ≠ 0 := by omega
  have h2 : (-(n : ℤ)) % 4 ≠ 1 ↔ n % 4 ≠ 3 := by omega
  rw [h1, h2]

/-- Base change preserves Kohnen plus-space support. -/
theorem IsKohnenPlusSupported.map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {k : ℕ}
    {g : HalfIntWeightQExp R} (hg : IsKohnenPlusSupported k g) :
    IsKohnenPlusSupported k (HalfIntWeightQExp.map f g) := fun n h0 h1 ↦ by
  rw [HalfIntWeightQExp.coeff_map, hg n h0 h1, map_zero]

/-- Character-twist operator `g ↦ ∑ χ(n) c(n) q^n` on `HalfIntWeightQExp R`. -/
@[expose]
def twistQExp {R : Type*} [CommRing R] (χ : ℕ → R) :
    HalfIntWeightQExp R →ₗ[R] HalfIntWeightQExp R where
  toFun g := ⟨fun n ↦ χ n * g.coeff n⟩
  map_add' _ _ := by ext n; simp [mul_add]
  map_smul' _ _ := by ext n; simp [mul_left_comm]

@[simp]
theorem coeff_twistQExp {R : Type*} [CommRing R] (χ : ℕ → R) (g : HalfIntWeightQExp R) (n : ℕ) :
    (twistQExp χ g).coeff n = χ n * g.coeff n := rfl

/-- Quadratic Kronecker-symbol twist `g ⊗ χ_Δ` on `HalfIntWeightQExp R`. -/
@[expose]
def quadTwistQExp {R : Type*} [CommRing R] (Δ : ℤ) :
    HalfIntWeightQExp R →ₗ[R] HalfIntWeightQExp R :=
  twistQExp (fun n ↦ (TauCeti.kroneckerSym Δ (n : ℤ) : R))

@[simp]
theorem coeff_quadTwistQExp {R : Type*} [CommRing R] (Δ : ℤ) (g : HalfIntWeightQExp R) (n : ℕ) :
    (quadTwistQExp Δ g).coeff n = (TauCeti.kroneckerSym Δ (n : ℤ) : R) * g.coeff n := rfl

/-- Half-integral-weight Hecke `U_{p^2}` operator `g ↦ ∑ c(p^2 n) q^n`. -/
@[expose]
def heckeUpSq {R : Type*} [CommRing R] (p : ℕ) :
    HalfIntWeightQExp R →ₗ[R] HalfIntWeightQExp R where
  toFun g := ⟨fun n ↦ g.coeff (p ^ 2 * n)⟩
  map_add' _ _ := by ext n; rfl
  map_smul' _ _ := by ext n; rfl

@[simp]
theorem coeff_heckeUpSq {R : Type*} [CommRing R] (p : ℕ) (g : HalfIntWeightQExp R) (n : ℕ) :
    (heckeUpSq p g).coeff n = g.coeff (p ^ 2 * n) := rfl

/-- Coprime-index sifting operator projecting onto `{n | Nat.Coprime n M}`. -/
@[expose]
def siftCoprime {R : Type*} [CommRing R] (M : ℕ) :
    HalfIntWeightQExp R →ₗ[R] HalfIntWeightQExp R where
  toFun g := ⟨fun n ↦ if Nat.Coprime n M then g.coeff n else 0⟩
  map_add' f g := by
    ext n
    change (if Nat.Coprime n M then f.coeff n + g.coeff n else 0) =
      (if Nat.Coprime n M then f.coeff n else 0) + (if Nat.Coprime n M then g.coeff n else 0)
    split_ifs <;> simp
  map_smul' r g := by
    ext n
    change (if Nat.Coprime n M then r * g.coeff n else 0) =
      r * (if Nat.Coprime n M then g.coeff n else 0)
    split_ifs <;> simp

@[simp]
theorem coeff_siftCoprime {R : Type*} [CommRing R] (M : ℕ) (g : HalfIntWeightQExp R) (n : ℕ) :
    (siftCoprime M g).coeff n = if Nat.Coprime n M then g.coeff n else 0 := rfl

/-- Square-sifting operator `(1 - V_{p^2} U_{p^2})` killing all `p^2`-divisible Fourier indices. -/
@[expose]
def siftSquare {R : Type*} [CommRing R] (p : ℕ) :
    HalfIntWeightQExp R →ₗ[R] HalfIntWeightQExp R where
  toFun g := ⟨fun n ↦ if p ^ 2 ∣ n then 0 else g.coeff n⟩
  map_add' f g := by
    ext n
    change (if p ^ 2 ∣ n then 0 else f.coeff n + g.coeff n) =
      (if p ^ 2 ∣ n then 0 else f.coeff n) + (if p ^ 2 ∣ n then 0 else g.coeff n)
    split_ifs <;> simp
  map_smul' r g := by
    ext n
    change (if p ^ 2 ∣ n then 0 else r * g.coeff n) =
      r * (if p ^ 2 ∣ n then 0 else g.coeff n)
    split_ifs <;> simp

@[simp]
theorem coeff_siftSquare {R : Type*} [CommRing R] (p : ℕ) (g : HalfIntWeightQExp R) (n : ℕ) :
    (siftSquare p g).coeff n = if p ^ 2 ∣ n then 0 else g.coeff n := rfl

/-- Coprime fundamental-discriminant sifting projection onto
`{D > 0 | Int.IsFundamentalDiscr (-D) ∧ Nat.Coprime D M}`. -/
@[expose]
def siftFundamentalCoprime {R : Type*} [CommRing R] (M : ℕ) :
    HalfIntWeightQExp R →ₗ[R] HalfIntWeightQExp R where
  toFun g :=
    ⟨fun n ↦ if 0 < n ∧ Int.IsFundamentalDiscr (-(n : ℤ)) ∧ Nat.Coprime n M then g.coeff n else 0⟩
  map_add' f g := by
    ext n
    change (if 0 < n ∧ Int.IsFundamentalDiscr (-(n : ℤ)) ∧ Nat.Coprime n M then
        f.coeff n + g.coeff n else 0) =
      (if 0 < n ∧ Int.IsFundamentalDiscr (-(n : ℤ)) ∧ Nat.Coprime n M then f.coeff n else 0) +
      (if 0 < n ∧ Int.IsFundamentalDiscr (-(n : ℤ)) ∧ Nat.Coprime n M then g.coeff n else 0)
    split_ifs <;> simp
  map_smul' r g := by
    ext n
    change (if 0 < n ∧ Int.IsFundamentalDiscr (-(n : ℤ)) ∧ Nat.Coprime n M then
        r * g.coeff n else 0) =
      r * (if 0 < n ∧ Int.IsFundamentalDiscr (-(n : ℤ)) ∧ Nat.Coprime n M then g.coeff n else 0)
    split_ifs <;> simp

@[simp]
theorem coeff_siftFundamentalCoprime {R : Type*} [CommRing R] (M : ℕ)
    (g : HalfIntWeightQExp R) (n : ℕ) :
    (siftFundamentalCoprime M g).coeff n =
      if 0 < n ∧ Int.IsFundamentalDiscr (-(n : ℤ)) ∧ Nat.Coprime n M then g.coeff n else 0 := rfl

/-- Commutation of base change `HalfIntWeightQExp.map f` with `quadTwistQExp`, `heckeUpSq`,
`siftCoprime`, `siftSquare`, and `siftFundamentalCoprime`. -/
theorem map_halfIntWeight_operators {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (Δ : ℤ) (p M : ℕ) (g : HalfIntWeightQExp R) :
    HalfIntWeightQExp.map f (quadTwistQExp Δ g) = quadTwistQExp Δ (HalfIntWeightQExp.map f g) ∧
      HalfIntWeightQExp.map f (heckeUpSq p g) = heckeUpSq p (HalfIntWeightQExp.map f g) ∧
      HalfIntWeightQExp.map f (siftCoprime M g) = siftCoprime M (HalfIntWeightQExp.map f g) ∧
      HalfIntWeightQExp.map f (siftSquare p g) = siftSquare p (HalfIntWeightQExp.map f g) ∧
      HalfIntWeightQExp.map f (siftFundamentalCoprime M g) =
        siftFundamentalCoprime M (HalfIntWeightQExp.map f g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext n; simp [map_mul, map_intCast]
  · ext n; rfl
  · ext n; simp only [HalfIntWeightQExp.coeff_map, coeff_siftCoprime]; split_ifs <;> simp
  · ext n; simp only [HalfIntWeightQExp.coeff_map, coeff_siftSquare]; split_ifs <;> simp
  · ext n
    simp only [HalfIntWeightQExp.coeff_map, coeff_siftFundamentalCoprime]
    split_ifs <;> simp

/-- **Mod-`ℓ` Ono--Skinner / Serre--Swinnerton-Dyer Fundamental-Support Nonvanishing Theorem**:
let `𝒪` be a local ring with maximal ideal `𝔪 = IsLocalRing.maximalIdeal 𝒪`, `M, N, ℓ : ℕ`, and
`g : HalfIntWeightQExp 𝒪`. Whenever the mod-`𝔪` coprime-fundamental projection of `g` is nonzero,
there exists an explicit minimal fundamental discriminant `D₀ > 0` with
`Nat.Coprime D₀ (2 * M * N * ℓ)` (`D₀ % 4 = 3`, `Squarefree D₀`) and a canonical fundamental
positive-definite matrix `T₀ ∈ Λ₂^{>0}` with `T₀.disc4 = D₀`, `siegelMatContent T₀ = 1`,
`Ideal.Quotient.mk 𝔪 (g.coeff D₀) ≠ 0`, and **`IsUnit (g.coeff D₀)`** in `𝒪ˣ`. -/
theorem exists_coprime_fundamental_unit_of_mod_ne_zero {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    {M N ℓ : ℕ} {g : HalfIntWeightQExp 𝒪}
    (hne : HalfIntWeightQExp.map (Ideal.Quotient.mk (maximalIdeal 𝒪))
      (siftFundamentalCoprime (2 * M * N * ℓ) g) ≠ 0) :
    ∃ D₀ : ℕ, ∃ T₀ : HalfIntSym2Pos,
      0 < D₀ ∧ Int.IsFundamentalDiscr (-(D₀ : ℤ)) ∧ Nat.Coprime D₀ (2 * M * N * ℓ) ∧
      D₀ % 4 = 3 ∧ Squarefree D₀ ∧
      IsFundamentalPosDefMat T₀ ∧ T₀.disc4 = D₀ ∧ siegelMatContent T₀ = 1 ∧
      Ideal.Quotient.mk (maximalIdeal 𝒪) (g.coeff D₀) ≠ 0 ∧
      IsUnit (g.coeff D₀) ∧
      (∀ D < D₀, 0 < D → Int.IsFundamentalDiscr (-(D : ℤ)) → Nat.Coprime D (2 * M * N * ℓ) →
        Ideal.Quotient.mk (maximalIdeal 𝒪) (g.coeff D) = 0) := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ Int.IsFundamentalDiscr (-(n : ℤ)) ∧
      Nat.Coprime n (2 * M * N * ℓ) ∧ Ideal.Quotient.mk (maximalIdeal 𝒪) (g.coeff n) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext n
    simp only [HalfIntWeightQExp.coeff_map, coeff_siftFundamentalCoprime,
      HalfIntWeightQExp.coeff_zero]
    split_ifs with h
    · exact hall n h.1 h.2.1 h.2.2
    · exact map_zero _
  let D₀ : ℕ := Nat.find hex
  obtain ⟨hpos, hD, hcop, hmod_ne⟩ := Nat.find_spec hex
  have hcop2 : Nat.Coprime D₀ 2 :=
    hcop.coprime_dvd_right ⟨M * N * ℓ, by ring⟩
  have hmod4 : D₀ % 4 = 3 ∨ D₀ % 4 = 0 := by
    have h := hD.emod_four_eq_zero_or_one; omega
  let T₀ : HalfIntSym2Pos := canonicalFundMat D₀
  have hT₀_fund : IsFundamentalPosDefMat T₀ := isFundamentalPosDefMat_canonicalFundMat hpos hD
  have hT₀_disc : T₀.disc4 = D₀ := disc4_canonicalFundMat hmod4
  have hcop2' : Nat.Coprime T₀.disc4 2 := by rw [hT₀_disc]; exact hcop2
  have h3sf := (isFundamentalPosDefMat_of_coprime_two_iff hcop2').mp hT₀_fund
  rw [hT₀_disc] at h3sf
  have hunit : IsUnit (g.coeff D₀) := by
    by_contra hnu
    exact hmod_ne (Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_maximalIdeal _).mpr hnu))
  refine ⟨D₀, T₀, hpos, hD, hcop, h3sf.2.1, h3sf.2.2, hT₀_fund, hT₀_disc,
    hT₀_fund.isPrimitive, hmod_ne, hunit, fun D hlt hDp hDf hDc ↦ ?_⟩
  by_contra hne'
  exact Nat.find_min hex hlt ⟨hDp, hDf, hDc, hne'⟩

/-- **Ono--Skinner Square-Sifting Criterion for Kohnen Plus-Space Expansions**: if `g` is Kohnen
plus-supported at odd weight index `2 * m + 1` and its mod-`𝔪` reduction has a nonzero coefficient
at some index `n` coprime to `2 * M * N * ℓ` (`1 ≤ M * N * ℓ`) that survives every square-sifting
operator `siftSquare p` (`p` prime), then `siftFundamentalCoprime (2 * M * N * ℓ) g` is nonzero
mod `𝔪`, forcing an explicit coprime fundamental unit coefficient `IsUnit (g.coeff D₀)`. -/
theorem exists_fundamental_unit_of_square_sifted_support {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    {M N ℓ m : ℕ} (hM : 0 < M) (hN : 0 < N) (hℓ : 0 < ℓ)
    {g : HalfIntWeightQExp 𝒪} (hK : IsKohnenPlusSupported (2 * m + 1) g)
    (hsift : ∃ n : ℕ,
      (HalfIntWeightQExp.map (Ideal.Quotient.mk (maximalIdeal 𝒪))
        (siftCoprime (2 * M * N * ℓ) g)).coeff n ≠ 0 ∧
      ∀ p : ℕ, p.Prime →
        (HalfIntWeightQExp.map (Ideal.Quotient.mk (maximalIdeal 𝒪))
          (siftSquare p g)).coeff n ≠ 0) :
    HalfIntWeightQExp.map (Ideal.Quotient.mk (maximalIdeal 𝒪))
      (siftFundamentalCoprime (2 * M * N * ℓ) g) ≠ 0 := by
  obtain ⟨n, hcop_ne, hsq_ne⟩ := hsift
  simp only [HalfIntWeightQExp.coeff_map, coeff_siftCoprime] at hcop_ne
  have hcop : Nat.Coprime n (2 * M * N * ℓ) := by
    by_contra hnc
    rw [ite_eq_right hnc, map_zero] at hcop_ne
    exact hcop_ne rfl
  rw [ite_eq_left hcop] at hcop_ne
  have hMN : 1 ≤ M * N := Nat.mul_pos hM hN
  have hMNℓ : 1 ≤ M * N * ℓ := Nat.mul_pos hMN hℓ
  have hprod_ge2 : 2 ≤ 2 * M * N * ℓ := by nlinarith
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    rw [hn0, Nat.coprime_zero_left] at hcop
    omega
  have hcop2 : Nat.Coprime n 2 := by
    have hmul : 2 * (M * N * ℓ) = 2 * M * N * ℓ := by ring
    exact (hmul ▸ hcop).coprime_mul_right_right
  have hn_odd : n % 2 = 1 := by
    have hnd : ¬ 2 ∣ n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop2.symm
    omega
  have hn_mod4 : n % 4 = 3 := by
    by_contra hne3
    have h0 : g.coeff n = 0 :=
      (isKohnenPlusSupported_odd_iff ⟨m, rfl⟩ g).mp hK n (by omega) hne3
    rw [h0, map_zero] at hcop_ne
    exact hcop_ne rfl
  have hn_sf : Squarefree n := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hsq
    have hsp := hsq_ne p hp
    simp only [HalfIntWeightQExp.coeff_map, coeff_siftSquare] at hsp
    have hp2 : p ^ 2 ∣ n := by simpa [sq] using hsq
    rw [ite_eq_left hp2, map_zero] at hsp
    exact hsp rfl
  have hD : Int.IsFundamentalDiscr (-(n : ℤ)) := by
    rw [Int.isFundamentalDiscr_iff_squarefree]
    exact Or.inl ⟨by omega, (squarefree_neg_natCast_iff n).mpr hn_sf⟩
  have hcond : 0 < n ∧ Int.IsFundamentalDiscr (-(n : ℤ)) ∧ Nat.Coprime n (2 * M * N * ℓ) :=
    ⟨hn_pos, hD, hcop⟩
  intro hzero
  have hn0 := congrArg (fun h : HalfIntWeightQExp _ ↦ h.coeff n) hzero
  simp only [HalfIntWeightQExp.coeff_map, coeff_siftFundamentalCoprime,
    HalfIntWeightQExp.coeff_zero, ite_eq_left hcond] at hn0
  exact hcop_ne hn0

/-- **Quadratic Twist Unit Preservation**: if `g` has a unit coefficient at index `D` and `Δ : ℤ`
is coprime to `D`, then `quadTwistQExp Δ g` also has a unit coefficient at `D` (since
`kroneckerSym Δ D ∈ {1, -1} ⊆ 𝒪ˣ`). -/
theorem isUnit_quadTwistQExp_of_coprime_unit {𝒪 : Type*} [CommRing 𝒪] {g : HalfIntWeightQExp 𝒪}
    {D : ℕ} {Δ : ℤ} (hcop : Nat.Coprime Δ.natAbs D) (hu : IsUnit (g.coeff D)) :
    IsUnit ((quadTwistQExp Δ g).coeff D) := by
  rw [coeff_quadTwistQExp]
  have hne0 : TauCeti.kroneckerSym Δ (D : ℤ) ≠ 0 := by
    rw [ne_eq, TauCeti.kroneckerSym_eq_zero_iff, not_not, Int.gcd_eq_natAbs_gcd_natAbs,
      Int.natAbs_natCast]
    exact hcop.gcd_eq_one
  rcases (TauCeti.kroneckerSym_trichotomy Δ (D : ℤ)).resolve_left hne0 with h1 | hm1
  · rw [h1]; simpa using hu
  · rw [hm1]; simpa using hu.neg

end HalfIntWeightModEll

/-! ### 3. Elementary Euclid Theorem for Primes `≡ 3 [MOD 4]` and Coprime Fundamental Witnesses -/

section CoprimeFundamentalExistence

private theorem exists_prime_dvd_mod_four_eq_three :
    ∀ n : ℕ, n % 4 = 3 → ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 4 = 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hmod
    by_cases hp : n.Prime
    · exact ⟨n, hp, dvd_rfl, hmod⟩
    · set p := n.minFac
      have hp_prime : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hp_odd : p % 2 = 1 := by
        by_contra hev
        have h2p : 2 ∣ p := by omega
        have h2n : 2 ∣ n := h2p.trans hp_dvd
        omega
      by_cases hp3 : p % 4 = 3
      · exact ⟨p, hp_prime, hp_dvd, hp3⟩
      · have hp1 : p % 4 = 1 := by omega
        set m := n / p
        have hpm : p * m = n := Nat.mul_div_cancel' hp_dvd
        have hm_lt : m < n := Nat.div_lt_self (by omega) hp_prime.one_lt
        have hm3 : m % 4 = 3 := by
          have hmul : (p * m) % 4 = (p % 4 * (m % 4)) % 4 := Nat.mul_mod p m 4
          rw [hpm, hmod, hp1, one_mul, Nat.mod_mod] at hmul
          exact hmul.symm
        obtain ⟨q, hq, hqm, hq3⟩ := ih m hm_lt hm3
        exact ⟨q, hq, hqm.trans (Nat.div_dvd_of_dvd hp_dvd), hq3⟩

/-- **Euclid's Theorem for Primes `q ≡ 3 [MOD 4]`**: for every natural number `B`, there exists a
prime `q > B` with `q ≡ 3 [MOD 4]` (proved completely elementarily from `4 * (max B 1)! - 1`). -/
theorem exists_prime_mod_four_eq_three_gt (B : ℕ) :
    ∃ q : ℕ, B < q ∧ q.Prime ∧ q % 4 = 3 := by
  set M := max B 1
  have hfac_pos : 1 ≤ M.factorial := Nat.factorial_pos M
  set N := 4 * M.factorial - 1
  have hN3 : N % 4 = 3 := by omega
  obtain ⟨q, hq, hqN, hq3⟩ := exists_prime_dvd_mod_four_eq_three N hN3
  have hgt : B < q := by
    by_contra hle
    have hqM : q ≤ M := le_trans (not_lt.mp hle) (le_max_left B 1)
    have hqfac : q ∣ M.factorial := Nat.dvd_factorial hq.pos hqM
    have hq4fac : q ∣ 4 * M.factorial := dvd_mul_of_dvd_right hqfac 4
    have hsub : 4 * M.factorial - N = 1 := by omega
    have hq1 : q ∣ 1 := hsub ▸ Nat.dvd_sub hq4fac hqN
    exact hq.not_dvd_one hq1
  exact ⟨q, hgt, hq, hq3⟩

/-- **Exact Coprime Fundamental-Discriminant Existence**: for any `M₀, ℓ ≥ 1` and any bound `B`,
there exists a prime `D > B` with `D ≡ 3 [MOD 4]`, `Int.IsFundamentalDiscr (-D)`,
`Nat.Coprime D (2 * M₀ * ℓ)`, and explicit fundamental matrix `T ∈ Λ₂^{>0}` with `T.disc4 = D`. -/
theorem exists_coprime_fundamental_discr_gt {M₀ ℓ : ℕ} (hM : 0 < M₀) (hℓ : 0 < ℓ) (B : ℕ) :
    ∃ D : ℕ, ∃ T : HalfIntSym2Pos,
      B < D ∧ D.Prime ∧ D % 4 = 3 ∧ Int.IsFundamentalDiscr (-(D : ℤ)) ∧
      Nat.Coprime D (2 * M₀ * ℓ) ∧
      IsFundamentalPosDefMat T ∧ T.disc4 = D ∧ siegelMatContent T = 1 := by
  set B' := max B (2 * M₀ * ℓ)
  obtain ⟨D, hgt, hDp, hD3⟩ := exists_prime_mod_four_eq_three_gt B'
  have hB : B < D := lt_of_le_of_lt (le_max_left _ _) hgt
  have hMlt : 2 * M₀ * ℓ < D := lt_of_le_of_lt (le_max_right _ _) hgt
  have hprod_pos : 0 < 2 * M₀ * ℓ := by positivity
  have hnd : ¬ D ∣ 2 * M₀ * ℓ := fun hd ↦ by
    have hle := Nat.le_of_dvd hprod_pos hd; omega
  have hcop : Nat.Coprime D (2 * M₀ * ℓ) := hDp.coprime_iff_not_dvd.mpr hnd
  have hfund : Int.IsFundamentalDiscr (-(D : ℤ)) := by
    rw [Int.isFundamentalDiscr_iff_squarefree]
    exact Or.inl ⟨by omega, (squarefree_neg_natCast_iff D).mpr hDp.squarefree⟩
  let T : HalfIntSym2Pos := canonicalFundMat D
  have hT_fund : IsFundamentalPosDefMat T := isFundamentalPosDefMat_canonicalFundMat hDp.pos hfund
  exact ⟨D, T, hB, hDp, hD3, hfund, hcop, hT_fund, disc4_canonicalFundMat (Or.inl hD3),
    hT_fund.isPrimitive⟩

/-- **Infinitely Many Coprime Fundamental Matrices**: for every `M₀, ℓ ≥ 1`, there are infinitely
many positive-definite fundamental matrices `T ∈ Λ₂^{>0}` with prime discriminant
`Nat.Coprime T.disc4 (2 * M₀ * ℓ)`. -/
theorem exists_infinitely_many_coprime_fundamental_mats {M₀ ℓ : ℕ} (hM : 0 < M₀) (hℓ : 0 < ℓ) :
    Set.Infinite { T : HalfIntSym2Pos |
      IsFundamentalPosDefMat T ∧ Nat.Coprime T.disc4 (2 * M₀ * ℓ) ∧ T.disc4.Prime } := by
  intro hfin
  set S : Set HalfIntSym2Pos := { T : HalfIntSym2Pos |
    IsFundamentalPosDefMat T ∧ Nat.Coprime T.disc4 (2 * M₀ * ℓ) ∧ T.disc4.Prime }
  set B : ℕ := hfin.toFinset.sup HalfIntSym2Pos.disc4
  obtain ⟨D, T, hgt, hDp, _, _, hcop, hTf, hTd, _⟩ :=
    exists_coprime_fundamental_discr_gt hM hℓ B
  have hmem : T ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hTf, hTd.symm ▸ hcop, hTd.symm ▸ hDp⟩
  have hle : T.disc4 ≤ B := Finset.le_sup (f := HalfIntSym2Pos.disc4) hmem
  omega

/-- Minimal positive fundamental discriminant `D_min` coprime to `2 * M₀ * ℓ` (`M₀, ℓ ≥ 1`). -/
def minimalCoprimeFundDiscr {M₀ ℓ : ℕ} (hM : 0 < M₀) (hℓ : 0 < ℓ) : ℕ :=
  Nat.find (p := fun D ↦ 0 < D ∧ Int.IsFundamentalDiscr (-(D : ℤ)) ∧
      Nat.Coprime D (2 * M₀ * ℓ)) <| by
    obtain ⟨D, _, _, hDp, _, hDf, hcop, _, _, _⟩ := exists_coprime_fundamental_discr_gt hM hℓ 0
    exact ⟨D, hDp.pos, hDf, hcop⟩

/-- Exact minimality and constructive Euclid upper bound for `minimalCoprimeFundDiscr`. -/
theorem minimalCoprimeFundDiscr_spec {M₀ ℓ : ℕ} (hM : 0 < M₀) (hℓ : 0 < ℓ) :
    let D := minimalCoprimeFundDiscr hM hℓ
    0 < D ∧ Int.IsFundamentalDiscr (-(D : ℤ)) ∧ Nat.Coprime D (2 * M₀ * ℓ) ∧
      D % 4 = 3 ∧ Squarefree D ∧
      D ≤ 4 * (2 * M₀ * ℓ).factorial - 1 ∧
      ∀ D' < D, 0 < D' → Int.IsFundamentalDiscr (-(D' : ℤ)) →
        ¬ Nat.Coprime D' (2 * M₀ * ℓ) := by
  classical
  set P : ℕ → Prop := fun D ↦ 0 < D ∧ Int.IsFundamentalDiscr (-(D : ℤ)) ∧
      Nat.Coprime D (2 * M₀ * ℓ)
  have hex : ∃ D, P D := by
    obtain ⟨D, _, _, hDp, _, hDf, hcop, _, _, _⟩ := exists_coprime_fundamental_discr_gt hM hℓ 0
    exact ⟨D, hDp.pos, hDf, hcop⟩
  have hspec : P (minimalCoprimeFundDiscr hM hℓ) := Nat.find_spec hex
  obtain ⟨hpos, hDf, hcop⟩ := hspec
  have hcop2 : Nat.Coprime (minimalCoprimeFundDiscr hM hℓ) 2 := by
    have hmul : 2 * (M₀ * ℓ) = 2 * M₀ * ℓ := by ring
    exact (hmul ▸ hcop).coprime_mul_right_right
  have h2 : minimalCoprimeFundDiscr hM hℓ % 2 = 1 := by
    have hnd : ¬ 2 ∣ minimalCoprimeFundDiscr hM hℓ :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop2.symm
    omega
  have h3sf : minimalCoprimeFundDiscr hM hℓ % 4 = 3 ∧
      Squarefree (minimalCoprimeFundDiscr hM hℓ) := by
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hDf with ⟨h1, hsf⟩ | ⟨h0, _, _⟩
    · exact ⟨by omega, (squarefree_neg_natCast_iff _).mp hsf⟩
    · omega
  have hbd : minimalCoprimeFundDiscr hM hℓ ≤ 4 * (2 * M₀ * ℓ).factorial - 1 := by
    have hfac : 1 ≤ (2 * M₀ * ℓ).factorial := Nat.factorial_pos _
    set N := 4 * (2 * M₀ * ℓ).factorial - 1
    have hN3 : N % 4 = 3 := by omega
    obtain ⟨q, hq, hqN, hq3⟩ := exists_prime_dvd_mod_four_eq_three N hN3
    have hqgt : 2 * M₀ * ℓ < q := by
      by_contra hle
      have hqfac : q ∣ (2 * M₀ * ℓ).factorial := Nat.dvd_factorial hq.pos (not_lt.mp hle)
      have hq4 : q ∣ 4 * (2 * M₀ * ℓ).factorial := dvd_mul_of_dvd_right hqfac 4
      have hsub : 4 * (2 * M₀ * ℓ).factorial - N = 1 := by omega
      exact hq.not_dvd_one (hsub ▸ Nat.dvd_sub hq4 hqN)
    have hqcop : Nat.Coprime q (2 * M₀ * ℓ) := hq.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by positivity) hd; omega
    have hqfund : Int.IsFundamentalDiscr (-(q : ℤ)) :=
      Int.isFundamentalDiscr_iff_squarefree.mpr
        (Or.inl ⟨by omega, (squarefree_neg_natCast_iff q).mpr hq.squarefree⟩)
    have hqle : q ≤ N := Nat.le_of_dvd (by omega) hqN
    exact le_trans (Nat.find_min' hex ⟨hq.pos, hqfund, hqcop⟩) hqle
  refine ⟨hpos, hDf, hcop, h3sf.1, h3sf.2, hbd, fun D' hlt hD'p hD'f hD'c ↦ ?_⟩
  exact Nat.find_min hex hlt ⟨hD'p, hD'f, hD'c⟩

private theorem exists_nat_kroneckerSym_eq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ε : Bool) :
    ∃ a : ℕ, Nat.Coprime a p ∧ TauCeti.kroneckerSym (-(a : ℤ)) (p : ℤ) = if ε then 1 else -1 := by
  have : Fact p.Prime := ⟨hp⟩
  cases ε
  · obtain ⟨u, hu⟩ :=
      quadraticChar_exists_neg_one' (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
    have hu_ne : -(u : ZMod p) ≠ 0 := neg_ne_zero.mpr u.ne_zero
    have hnsq : ¬ IsSquare (u : ZMod p) := by
      rintro ⟨x, hx⟩
      have h1 := congrArg (quadraticChar (ZMod p)) hx
      rw [hu, map_mul] at h1
      nlinarith [sq_nonneg (quadraticChar (ZMod p) x)]
    refine ⟨(-(u : ZMod p)).val, ?_, ?_⟩
    · rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact isUnit_iff_ne_zero.mpr hu_ne
    · rw [TauCeti.kroneckerSym_eq_legendreSym _ p hp2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [legendreSym.eq_neg_one_iff, Int.cast_neg, Int.cast_natCast,
        ZMod.natCast_zmod_val, neg_neg]
      exact hnsq
  · refine ⟨p - 1, (Nat.coprime_self_sub_left hp.one_le).mpr (Nat.coprime_one_left p), ?_⟩
    rw [TauCeti.kroneckerSym_eq_legendreSym _ p hp2]
    simp only [↓reduceIte]
    have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      have h0 : (((p - 1 : ℕ) + 1 : ℕ) : ZMod p) = 0 := by
        rw [Nat.sub_add_cancel hp.one_le, ZMod.natCast_self]
      push_cast at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hcast : ((-(p - 1 : ℕ) : ℤ) : ZMod p) = 1 := by
      rw [Int.cast_neg, Int.cast_natCast, hp1, neg_neg]
    rw [legendreSym.eq_one_iff p (by rw [hcast]; exact one_ne_zero), hcast]
    exact IsSquare.one

/-- **CRT Construction of Discriminant Classes with Prescribed Local Legendre Signs**: given any
pairwise distinct odd primes `p : Fin r → ℕ` and any target signs `ε : Fin r → Bool` (`true` for
`+1`, `false` for `-1`), there exists `D > 0` with `D ≡ 3 [MOD 4]` such that at every `i : Fin r`,
`Nat.Coprime D (p i)` and `kroneckerSym (-D) (p i) = if ε i then 1 else -1`. -/
theorem exists_crt_disc_with_prescribed_legendre_signs :
    ∀ (r : ℕ) (p : Fin r → ℕ) (_hp : ∀ i, (p i).Prime) (_hodd : ∀ i, p i ≠ 2)
      (_hinj : Function.Injective p) (ε : Fin r → Bool),
      ∃ D : ℕ, 0 < D ∧ D % 4 = 3 ∧
        ∀ i : Fin r, Nat.Coprime D (p i) ∧
          TauCeti.kroneckerSym (-(D : ℤ)) (p i : ℤ) = if ε i then 1 else -1 := by
  intro r
  induction r with
  | zero =>
    intro _ _ _ _ _
    exact ⟨3, by norm_num, rfl, fun i ↦ Fin.elim0 i⟩
  | succ r ih =>
    intro p hp hodd hinj ε
    obtain ⟨D₀, _, hD₀3, hD₀_spec⟩ := ih (fun i : Fin r ↦ p i.castSucc)
      (fun i ↦ hp i.castSucc) (fun i ↦ hodd i.castSucc)
      (fun i j h ↦ Fin.castSucc_inj.mp (hinj h)) (fun i ↦ ε i.castSucc)
    set q := p (Fin.last r)
    have hqp : q.Prime := hp (Fin.last r)
    have hq2 : q ≠ 2 := hodd (Fin.last r)
    obtain ⟨a, ha_cop, ha_leg⟩ := exists_nat_kroneckerSym_eq hqp hq2 (ε (Fin.last r))
    set M : ℕ := 4 * ∏ i : Fin r, p i.castSucc
    have hcop_Mq : Nat.Coprime M q := by
      refine Nat.Coprime.mul_left ?_ ?_
      · have hq_cop2 : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hqp).mpr hq2.symm
        simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hq_cop2.pow_left 2
      · refine Nat.Coprime.prod_left fun i _ ↦ (Nat.coprime_primes (hp i.castSucc) hqp).mpr ?_
        intro heq
        exact Fin.castSucc_ne_last i (hinj heq)
    let x := Nat.chineseRemainder hcop_Mq D₀ a
    set D : ℕ := x.1 + M * q
    have hD_pos : 0 < D := by
      have hM_pos : 0 < M := by
        refine Nat.mul_pos (by norm_num) (Finset.prod_pos fun i _ ↦ (hp i.castSucc).pos)
      have hMq_pos : 0 < M * q := Nat.mul_pos hM_pos hqp.pos
      omega
    have hD_modM : D ≡ D₀ [MOD M] := by
      have h1 : D ≡ x.1 [MOD M] := by
        change (x.1 + M * q) % M = x.1 % M
        rw [Nat.add_mul_mod_self_left]
      exact h1.trans x.2.1
    have hD_modq : D ≡ a [MOD q] := by
      have h1 : D ≡ x.1 [MOD q] := by
        change (x.1 + M * q) % q = x.1 % q
        rw [Nat.add_mul_mod_self_right]
      exact h1.trans x.2.2
    have hD3 : D % 4 = 3 := Eq.trans (hD_modM.of_dvd (dvd_mul_right 4 _)) hD₀3
    refine ⟨D, hD_pos, hD3, fun i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hcop_q : Nat.Coprime D q := by
        rw [Nat.coprime_comm, hqp.coprime_iff_not_dvd]
        intro hqD
        have hqa : q ∣ a :=
          Nat.dvd_of_mod_eq_zero ((Eq.symm hD_modq).trans (Nat.mod_eq_zero_of_dvd hqD))
        exact (hqp.coprime_iff_not_dvd.mp ha_cop.symm) hqa
      have : Fact q.Prime := ⟨hqp⟩
      refine ⟨hcop_q, ?_⟩
      rw [TauCeti.kroneckerSym_eq_legendreSym _ q hq2]
      rw [TauCeti.kroneckerSym_eq_legendreSym _ q hq2] at ha_leg
      have hmodZ : (-(D : ℤ)) % (q : ℤ) = (-(a : ℤ)) % (q : ℤ) :=
        (Int.natCast_modEq_iff.mpr hD_modq).neg
      rw [legendreSym.mod q (-(D : ℤ)), hmodZ, ← legendreSym.mod q (-(a : ℤ))]
      exact ha_leg
    · have hpj_dvd : p j.castSucc ∣ M :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) 4
      have hmod_pj : D ≡ D₀ [MOD p j.castSucc] := hD_modM.of_dvd hpj_dvd
      have hpj : (p j.castSucc).Prime := hp j.castSucc
      have hcop_pj : Nat.Coprime D (p j.castSucc) := by
        rw [Nat.coprime_comm, hpj.coprime_iff_not_dvd]
        intro hd
        have hd0 : p j.castSucc ∣ D₀ :=
          Nat.dvd_of_mod_eq_zero ((Eq.symm hmod_pj).trans (Nat.mod_eq_zero_of_dvd hd))
        exact (hpj.coprime_iff_not_dvd.mp (hD₀_spec j).1.symm) hd0
      have : Fact (p j.castSucc).Prime := ⟨hpj⟩
      refine ⟨hcop_pj, ?_⟩
      have hj_leg := (hD₀_spec j).2
      rw [TauCeti.kroneckerSym_eq_legendreSym _ (p j.castSucc) (hodd j.castSucc)] at hj_leg ⊢
      have hmodZ : (-(D : ℤ)) % (p j.castSucc : ℤ) = (-(D₀ : ℤ)) % (p j.castSucc : ℤ) :=
        (Int.natCast_modEq_iff.mpr hmod_pj).neg
      rw [legendreSym.mod (p j.castSucc) (-(D : ℤ)), hmodZ,
        ← legendreSym.mod (p j.castSucc) (-(D₀ : ℤ))]
      exact hj_leg

end CoprimeFundamentalExistence

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
