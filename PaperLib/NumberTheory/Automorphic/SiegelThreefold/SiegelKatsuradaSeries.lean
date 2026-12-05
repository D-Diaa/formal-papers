/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Katsurada Explicit Local Siegel Series for Fundamental Binary Quadratic Forms

Formalizes the local Kaufhold--Kitaoka--Katsurada Siegel series polynomials, their exact
rationality, $\ell$-adic unit criteria, archimedean bounds and absolute Euler-product convergence,
conductor-divisibility recursion under $p^2$-scaling, and concrete ground realizations and
low-weight sharpness counterexamples for positive-definite binary half-integral quadratic forms
$T \in \Lambda_2^{>0}$:

1. **Binary Quadratic Content, Conductor, and Fundamental Discriminants**:
   defines `katContent`, `katQuadCond`, `katConductor`, `katFundamentalDisc`,
   `IsKatFundamentalPos`, and the Kronecker quadratic character `fundamentalQuadChar`, proving
   $4\det(T) \equiv 0, 3 \pmod{4}$, $\mathrm{katConductor}(T)^2 \mid 4\det(T)$,
   $\mathrm{katContent}(T) \le \mathrm{katConductor}(T)$, and exact scaling
   $\mathrm{katConductor}(p^r T_0) = p^r$ for unramified primes $p \nmid 2 D_0$ at fundamental
   $T_0$.
2. **Explicit Local Katsurada--Kitaoka--Kaufhold Siegel Series Factors and Polynomials**:
   defines the local Euler factor
   `katsuradaLocalFactor p k χ = (1 - p^{-k}) (1 - p^{2 - 2k}) / (1 - χ p^{1 - k})`,
   its cleared integer numerator/denominator polynomials `katsuradaClearedNum`,
   `katsuradaClearedDen`, the normalized local Kaufhold--Kitaoka--Katsurada polynomial
   `katSiegelPoly p a b χ X` of degree $2b$ for $p$-content valuation $a \le b$ and
   $p$-conductor valuation $b$, and the full local Siegel series `katsuradaLocalSiegelSeries`.
   Proves the exact palindromic functional equation
   $(p^3 X^2)^b F_p(a, b, \chi, (p^3 X)^{-1}) = F_p(a, b, \chi, X)$, degree-$0$ reduction
   $F_p(0, 0, \chi, X) = 1$ for fundamental $T_0$, and the Gross--Keating / Katsurada scaling
   recursion for $p$- and $p^2$-scaled matrices.
3. **$\ell$-adic Unit Criterion in $\mathbb{Z}_\ell$ and Nonvanishing in $\mathbb{Q}_\ell$**:
   at regular weight $k = 2m + 2$ ($m \ge 2$) and odd prime $\ell \ge 11$, proves exact
   $\mathbb{Z}_\ell$-unit criteria both for $p \ne \ell$ with
   $\ell \nmid p(p^k - 1)(p^{2k - 2} - 1)(p^{k - 1} - \chi)$ and at $p = \ell$ with
   $\ell \nmid 2 D_0$, showing that the cleared numerator/denominator, positive-exponent
   $\ell$-Euler factors, and $\ell$-power-normalized local factor `katsuradaPadicUnitFactor` are
   exact $\mathbb{Z}_\ell$-units (`IsUnit` in `ℤ_[ℓ]`), while the $\mathbb{Q}_\ell$-factors never
   vanish.
4. **Archimedean Positivity, Tight Bounds, and Absolute Euler-Product Convergence**:
   proves $1/2 < \mathrm{katsuradaLocalFactor}(p, 2m + 2, \varepsilon) < 2$ and
   $|\mathrm{katsuradaLocalFactor}(p, 2m + 2, \varepsilon) - 1| \le 8 p^{-5}$ for every prime
   $p \ge 2$, $m \ge 2$, and $\varepsilon \in \{-1, 0, 1\}$, yielding `Summable`, `Multipliable`,
   and strict positivity of the infinite Euler product
   $\prod'_p \mathrm{katsuradaLocalFactor}(p, 2m + 2, \chi(p)) > 0$.
5. **Ground Realizations and Low-Weight Sharpness**:
   explicit evaluations for $T_0 = \mathrm{diag}(1, 1)$ ($D_0 = 4$) and
   $T_0 = \bigl(\begin{smallmatrix} 1 & 1/2 \\ 1/2 & 1 \end{smallmatrix}\bigr)$ ($D_0 = 3$) at
   $m = 2$ ($k = 6$), $\ell = 11$, and $p \in \{2, 3, 5, 7, 11\}$, together with sharpness at
   $k = 1$ (where $1 - p^{2 - 2k} = 1 - 1 = 0$ collapses the local factor identically) and singular
   weight $k = 2$ (where $1 - p^{2 - k} = 0$ and the $p^{-5}$ Euler-product decay fails).

## Main definitions

* `katContent`, `katQuadCond`, `katConductor`, `katFundamentalDisc`, `IsKatFundamentalPos`,
  `fundamentalQuadChar`: binary quadratic form invariants and Kronecker character.
* `katsuradaLocalFactor`, `katsuradaClearedNum`, `katsuradaClearedDen`,
  `katsuradaPadicUnitFactor`, `katsuradaPadicOtherPrimeFactor`: explicit local Siegel Euler
  factors and their exact $\mathbb{Z}_\ell$-integral realizations.
* `katsuradaPrimPoly`, `katSiegelPoly`, `katsuradaLocalSiegelSeries`: Kaufhold--Kitaoka--
  Katsurada local Siegel polynomials and local Siegel series.
* `stdTriangularMat`: the fundamental binary form
  $\bigl(\begin{smallmatrix} 1 & 1/2 \\ 1/2 & 1 \end{smallmatrix}\bigr)$ of discriminant $3$.

## Main results

* `katConductor_sq_dvd_disc4`, `katContent_le_katConductor`, `matConductor_scaleMat_prime_pow`:
  conductor divisibility and exact conductor scaling under $p^r$-dilation.
* `katsuradaLocalFactor_eq_cleared`, `katsuradaSiegelPoly_fundamental`,
  `katsuradaSiegelPoly_scale_succ`, `katsuradaSiegelPoly_scale_sq`,
  `katSiegelPoly_functional_eq`: rationality, degree-$0$ collapse on fundamental forms,
  conductor-divisibility scaling recursion, and palindromic functional equation.
* `isUnit_katsuradaPadicUnitFactor`, `isUnit_katsuradaPositiveEulerFactors`,
  `isUnit_katsuradaPadicOtherPrimeFactor`: exact $\mathbb{Z}_\ell$-unit criteria at $p = \ell$
  and $p \ne \ell$.
* `katsuradaLocalFactor_bounds`, `abs_katsuradaLocalFactor_sub_one_le`,
  `summable_abs_katsuradaLocalFactor_sub_one`, `multipliable_katsuradaLocalFactor`,
  `tprod_katsuradaLocalFactor_pos`: tight archimedean bounds and absolute Euler-product
  convergence.
* `ground_realization_diagOne_and_triangular`, `sharpness_low_singular_weight`: concrete
  evaluations at $k = 6, \ell = 11$ and low-weight collapse sharpness.

## References

* H. Katsurada, *An explicit formula for Siegel series*, Amer. J. Math. **121** (1999), 415--452.
* G. Kaufhold, *Dirichletsche Reihe mit Funktionalgleichung in der Theorie der Modulfunktion 2.
  Grades*, Math. Ann. **137** (1959), 454--476.
* Y. Kitaoka, *Arithmetic of Quadratic Forms*, Cambridge Tracts in Mathematics **106**, Cambridge
  University Press, Cambridge, 1993.
* H. Maass, *Die Fourierkoeffizienten der Eisensteinreihen zweiten Grades*, Mat.-Fys. Medd. Danske
  Vid. Selsk. **34** (1964), no. 7, 1--25.
-/

public section

noncomputable section

open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelKatsuradaSeries

/-! ### 1. Binary Quadratic Content, Conductor, Fundamental Discriminants, and Kronecker Sign -/

section FundamentalBinaryForms

/-- Standard fundamental binary form
`T₀ = ((1, 1/2), (1/2, 1)) ∈ Λ₂^{>0}` of quadrupled determinant `disc4 = 3`. -/
@[expose]
def stdTriangularMat : HalfIntSym2Pos :=
  HalfIntSym2Pos.mk 1 1 1 (by norm_num)

@[simp] theorem stdTriangularMat_n : stdTriangularMat.n = 1 := rfl

@[simp] theorem stdTriangularMat_r : stdTriangularMat.r = 1 := rfl

@[simp] theorem stdTriangularMat_m : stdTriangularMat.m = 1 := rfl

@[simp] theorem disc4_stdTriangularMat : stdTriangularMat.disc4 = 3 := by
  apply Int.natCast_inj.mp
  rw [HalfIntSym2Pos.disc4_cast]
  norm_num

/-- `stdTriangularMat` is strictly positive-definite. -/
theorem isPosDef_stdTriangularMat : stdTriangularMat.IsPosDef := by
  rw [HalfIntSym2Pos.isPosDef_iff_disc4_pos, disc4_stdTriangularMat]
  norm_num

/-- Content `c(T) = gcd(n, |r|, m)` of a half-integral symmetric matrix `T ∈ Λ₂⁺`. -/
@[expose]
def katContent (T : HalfIntSym2Pos) : ℕ :=
  Nat.gcd T.n (Nat.gcd T.r.natAbs T.m)

@[simp] theorem katContent_zero : katContent (0 : HalfIntSym2Pos) = 0 := rfl

@[simp] theorem katContent_diagOne : katContent HalfIntSym2Pos.diagOne = 1 := by
  simp [katContent]

@[simp] theorem matContent_stdTriangularMat : katContent stdTriangularMat = 1 := by
  simp [katContent]

/-- Scaling `T ↦ q T` multiplies the matrix content by `q`. -/
theorem matContent_scaleMat (q : ℕ) (T : HalfIntSym2Pos) :
    katContent (scaleMat q T) = q * katContent T := by
  dsimp only [katContent]
  rw [scaleMat_n, scaleMat_r, scaleMat_m, Int.natAbs_mul, Int.natAbs_natCast,
    Nat.gcd_mul_left, Nat.gcd_mul_left]

/-- Every divisor `d ∣ katContent T` satisfies `d ^ 2 ∣ T.disc4`. -/
theorem sq_dvd_disc4_of_dvd_katContent {T : HalfIntSym2Pos} {d : ℕ} (hd : d ∣ katContent T) :
    d ^ 2 ∣ T.disc4 := by
  have hdn : d ∣ T.n := hd.trans (Nat.gcd_dvd_left _ _)
  have hdg : d ∣ Nat.gcd T.r.natAbs T.m := hd.trans (Nat.gcd_dvd_right _ _)
  have hdr : d ∣ T.r.natAbs := hdg.trans (Nat.gcd_dvd_left _ _)
  have hdm : d ∣ T.m := hdg.trans (Nat.gcd_dvd_right _ _)
  have hdrZ : (d : ℤ) ∣ T.r := Int.natCast_dvd.mpr hdr
  have hdnZ : (d : ℤ) ∣ (T.n : ℤ) := Int.natCast_dvd_natCast.mpr hdn
  have hdmZ : (d : ℤ) ∣ (T.m : ℤ) := Int.natCast_dvd_natCast.mpr hdm
  have hd2Z : ((d ^ 2 : ℕ) : ℤ) ∣ (T.disc4 : ℤ) := by
    rw [HalfIntSym2Pos.disc4_cast, Nat.cast_pow, sq, sq]
    refine dvd_sub ?_ (mul_dvd_mul hdrZ hdrZ)
    have hmul : (d : ℤ) * (d : ℤ) ∣ (T.n : ℤ) * (T.m : ℤ) := mul_dvd_mul hdnZ hdmZ
    simpa [mul_assoc] using dvd_mul_of_dvd_right hmul 4
  exact Int.natCast_dvd_natCast.mp hd2Z

/-- For every `T ∈ Λ₂⁺`, `4 det(T) = 4 n m - r² ≡ 0` or `3 (mod 4)`. -/
theorem katDisc4_mod4 (T : HalfIntSym2Pos) : T.disc4 % 4 = 0 ∨ T.disc4 % 4 = 3 := by
  have hcast : (T.disc4 : ℤ) = 4 * ((T.n : ℤ) * (T.m : ℤ)) - T.r ^ 2 := by
    rw [HalfIntSym2Pos.disc4_cast]
    ring
  have hr2 : T.r ^ 2 % 4 = 0 ∨ T.r ^ 2 % 4 = 1 := by
    rcases Int.emod_two_eq_zero_or_one T.r with h0 | h1
    · left
      obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0
      rw [hk, show (2 * k) ^ 2 = 4 * k ^ 2 by ring]
      omega
    · right
      have hk : T.r = 2 * (T.r / 2) + 1 := by omega
      rw [hk, show (2 * (T.r / 2) + 1) ^ 2 = 4 * ((T.r / 2) ^ 2 + T.r / 2) + 1 by ring]
      omega
  omega

/-- Finite set of admissible quadratic conductor divisors of `D ∈ ℕ`:
`{f ∈ divisors(D) | f² ∣ D ∧ (D / f² ≡ 0 or 3 (mod 4))}`. -/
@[expose]
def katCondCandidates (D : ℕ) : Finset ℕ :=
  D.divisors.filter fun f ↦ f ^ 2 ∣ D ∧ ((D / f ^ 2) % 4 = 0 ∨ (D / f ^ 2) % 4 = 3)

/-- Quadratic conductor of a positive discriminant `D`: the largest `f` with `f² ∣ D` and
`-D / f² ≡ 0, 1 (mod 4)`. -/
@[expose]
def katQuadCond (D : ℕ) : ℕ :=
  (katCondCandidates D).sup id

/-- Quadratic conductor `f(T)` of `T ∈ Λ₂⁺`, defined as `katQuadCond T.disc4`. -/
@[expose]
def katConductor (T : HalfIntSym2Pos) : ℕ :=
  katQuadCond T.disc4

/-- Fundamental discriminant part `D₀(T) = 4 det(T) / f(T)²` of `T ∈ Λ₂⁺`. -/
@[expose]
def katFundamentalDisc (T : HalfIntSym2Pos) : ℕ :=
  T.disc4 / (katConductor T) ^ 2

/-- Predicate asserting that `T ∈ Λ₂⁺` is strictly positive-definite, primitive
(`katContent T = 1`), and of fundamental discriminant (`katConductor T = 1`). -/
@[expose]
def IsKatFundamentalPos (T : HalfIntSym2Pos) : Prop :=
  T.IsPosDef ∧ katContent T = 1 ∧ katConductor T = 1

/-- Every positive-definite `T ∈ Λ₂⁺` satisfies `1 ≤ katConductor T`, `katConductor T ^ 2 ∣
T.disc4`, `0 < katFundamentalDisc T`, and `katFundamentalDisc T % 4 ∈ {0, 3}`. -/
theorem katConductor_sq_dvd_disc4 {T : HalfIntSym2Pos} (hT : T.IsPosDef) :
    1 ≤ katConductor T ∧
      katConductor T ^ 2 ∣ T.disc4 ∧
      0 < katFundamentalDisc T ∧
      (katFundamentalDisc T % 4 = 0 ∨ katFundamentalDisc T % 4 = 3) := by
  have hDpos : 0 < T.disc4 := (HalfIntSym2Pos.isPosDef_iff_disc4_pos T).mp hT
  have h1mem : 1 ∈ katCondCandidates T.disc4 := by
    simp only [katCondCandidates, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd _, hDpos.ne'⟩, one_dvd _, by simpa using katDisc4_mod4 T⟩
  obtain ⟨f, hf_mem, hf_max⟩ := Finset.exists_max_image (katCondCandidates T.disc4) id
    ⟨1, h1mem⟩
  have hsup_eq : katConductor T = f := le_antisymm
    (Finset.sup_le fun g hg ↦ hf_max g hg) (Finset.le_sup (f := id) hf_mem)
  have h1le : 1 ≤ katConductor T := hsup_eq ▸ hf_max 1 h1mem
  have hf_spec := (Finset.mem_filter.mp hf_mem).2
  have hsq : katConductor T ^ 2 ∣ T.disc4 := hsup_eq ▸ hf_spec.1
  have hmod : katFundamentalDisc T % 4 = 0 ∨ katFundamentalDisc T % 4 = 3 := by
    dsimp only [katFundamentalDisc]
    rw [hsup_eq]
    exact hf_spec.2
  have hfund_pos : 0 < katFundamentalDisc T := by
    dsimp only [katFundamentalDisc]
    exact Nat.div_pos (Nat.le_of_dvd hDpos hsq) (by positivity)
  exact ⟨h1le, hsq, hfund_pos, hmod⟩

/-- For every positive-definite `T ∈ Λ₂⁺`, `katContent T` divides `katConductor T` at every
candidate level and satisfies `katContent T ≤ katConductor T`. -/
theorem katContent_le_katConductor {T : HalfIntSym2Pos} (hT : T.IsPosDef) :
    katContent T ≤ katConductor T := by
  have hDpos : 0 < T.disc4 := (HalfIntSym2Pos.isPosDef_iff_disc4_pos T).mp hT
  set c := katContent T
  have hc_pos : 0 < c := by
    by_contra h0
    have hc0 : c = 0 := Nat.eq_zero_of_not_pos h0
    have h1 := Nat.gcd_eq_zero_iff.mp hc0
    have h2 := Nat.gcd_eq_zero_iff.mp h1.2
    have hr0 : T.r = 0 := Int.natAbs_eq_zero.mp h2.1
    have hT0 : T.disc4 = 0 := by
      have : (T.disc4 : ℤ) = 0 := by rw [HalfIntSym2Pos.disc4_cast, h1.1, hr0, h2.2]; norm_num
      exact Int.natCast_inj.mp this
    omega
  have hcn : c ∣ T.n := Nat.gcd_dvd_left _ _
  have hcg : c ∣ Nat.gcd T.r.natAbs T.m := Nat.gcd_dvd_right _ _
  have hcr : (c : ℤ) ∣ T.r := Int.natCast_dvd.mpr (hcg.trans (Nat.gcd_dvd_left _ _))
  have hcm : c ∣ T.m := hcg.trans (Nat.gcd_dvd_right _ _)
  let T' : HalfIntSym2Pos := divAllMat hc_pos T hcn hcr hcm
  have hdisc_mul : c ^ 2 * T'.disc4 = T.disc4 := disc4_divAllMat_mul hc_pos T hcn hcr hcm
  have hdiv_eq : T.disc4 / c ^ 2 = T'.disc4 := by
    rw [← hdisc_mul, Nat.mul_div_cancel_left _ (by positivity)]
  have hcmem : c ∈ katCondCandidates T.disc4 := by
    simp only [katCondCandidates, Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, hDpos.ne'⟩, ⟨T'.disc4, hdisc_mul.symm⟩, ?_⟩
    · exact dvd_trans ⟨c, by ring⟩ ⟨T'.disc4, hdisc_mul.symm⟩
    · rw [hdiv_eq]
      exact katDisc4_mod4 T'
  exact Finset.le_sup (f := id) hcmem

/-- At a fundamental positive-definite matrix `T₀`, `katFundamentalDisc T₀ = T₀.disc4`. -/
theorem katFundDisc_eq_disc4_of_fund {T₀ : HalfIntSym2Pos}
    (hT₀ : IsKatFundamentalPos T₀) :
    katFundamentalDisc T₀ = T₀.disc4 := by
  simp [katFundamentalDisc, hT₀.2.2]

/-- `diagOne = diag(1, 1)` (`disc4 = 4`) is fundamental positive-definite. -/
theorem isFundamentalPosDef_diagOne : IsKatFundamentalPos HalfIntSym2Pos.diagOne := by
  refine ⟨HalfIntSym2Pos.isPosDef_diagOne, katContent_diagOne, ?_⟩
  have hcand : katCondCandidates HalfIntSym2Pos.diagOne.disc4 = {1} := by
    rw [HalfIntSym2Pos.disc4_diagOne]
    decide
  dsimp only [katConductor, katQuadCond]
  rw [hcand]
  simp

/-- `stdTriangularMat = ((1, 1/2), (1/2, 1))` (`disc4 = 3`) is fundamental positive-definite. -/
theorem isFundamentalPosDef_stdTriangularMat : IsKatFundamentalPos stdTriangularMat := by
  refine ⟨isPosDef_stdTriangularMat, matContent_stdTriangularMat, ?_⟩
  have hcand : katCondCandidates stdTriangularMat.disc4 = {1} := by
    rw [disc4_stdTriangularMat]
    decide
  dsimp only [katConductor, katQuadCond]
  rw [hcand]
  simp

/-- Exact conductor scaling under unramified prime-power dilation: for any fundamental `T₀`,
prime `p` with `¬ p ∣ 2 * T₀.disc4`, and exponent `r : ℕ`, `katConductor (scaleMat (p ^ r) T₀) =
p ^ r` and `katContent (scaleMat (p ^ r) T₀) = p ^ r`. -/
theorem matConductor_scaleMat_prime_pow {T₀ : HalfIntSym2Pos} (hT₀ : IsKatFundamentalPos T₀)
    {p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ 2 * T₀.disc4) (r : ℕ) :
    katConductor (scaleMat (p ^ r) T₀) = p ^ r ∧
      katContent (scaleMat (p ^ r) T₀) = p ^ r := by
  have hcont : katContent (scaleMat (p ^ r) T₀) = p ^ r := by
    rw [matContent_scaleMat, hT₀.2.1, mul_one]
  refine ⟨?_, hcont⟩
  have hDpos : 0 < T₀.disc4 := (HalfIntSym2Pos.isPosDef_iff_disc4_pos T₀).mp hT₀.1
  have hp_ne2 : p ≠ 2 := fun h2 ↦ hnd (h2 ▸ dvd_mul_right 2 T₀.disc4)
  have hndD : ¬ p ∣ T₀.disc4 := fun h ↦ hnd (dvd_mul_of_dvd_right h 2)
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_ne2
  have hp2_mod4 : p ^ 2 % 4 = 1 := by
    have hdec : p = 2 * (p / 2) + 1 := by omega
    rw [hdec, show (2 * (p / 2) + 1) ^ 2 = 4 * ((p / 2) ^ 2 + p / 2) + 1 by ring]
    omega
  have hpow2_mod4 : ∀ k : ℕ, (p ^ k) ^ 2 % 4 = 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hstep : (p ^ (k + 1)) ^ 2 = (p ^ k) ^ 2 * p ^ 2 := by ring
      rw [hstep, Nat.mul_mod, ih, hp2_mod4]
  have hdisc_eq : (scaleMat (p ^ r) T₀).disc4 = (p ^ r) ^ 2 * T₀.disc4 :=
    disc4_scaleMat (p ^ r) T₀
  have hpos_scaled : (scaleMat (p ^ r) T₀).IsPosDef := by
    rw [HalfIntSym2Pos.isPosDef_iff_disc4_pos, hdisc_eq]
    exact mul_pos (pow_pos (pow_pos hp.pos r) 2) hDpos
  have hge : p ^ r ≤ katConductor (scaleMat (p ^ r) T₀) :=
    le_trans hcont.ge (katContent_le_katConductor hpos_scaled)
  have hle : katConductor (scaleMat (p ^ r) T₀) ≤ p ^ r := by
    dsimp only [katConductor, katQuadCond]
    refine Finset.sup_le fun g hg ↦ ?_
    simp only [katCondCandidates, Finset.mem_filter, Nat.mem_divisors] at hg
    obtain ⟨⟨_, hne0⟩, hgsq, hmod⟩ := hg
    rw [hdisc_eq] at hgsq hmod
    have hg0 : g ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero, zero_dvd_iff] at hgsq
      exact hne0 (hdisc_eq ▸ hgsq)
    set e := g.factorization p
    set m := g / p ^ e
    have hpe_dvd : p ^ e ∣ g := Nat.ordProj_dvd g p
    have hg_eq : g = p ^ e * m := (Nat.mul_div_cancel' hpe_dvd).symm
    have hnd_m : ¬ p ∣ m := by
      intro hm
      have hpe1 : p ^ (e + 1) ∣ g := by
        obtain ⟨t, ht⟩ := hm
        exact ⟨t, by rw [hg_eq, ht, pow_succ]; ring⟩
      have hle_e := (hp.pow_dvd_iff_le_factorization hg0).mp hpe1
      omega
    have hcop_pm : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnd_m
    have he_le_r : e ≤ r := by
      have hpe2 : p ^ (2 * e) ∣ (p ^ r) ^ 2 * T₀.disc4 := by
        have h1 : (p ^ e) ^ 2 ∣ g ^ 2 := pow_dvd_pow_of_dvd hpe_dvd 2
        rw [← pow_mul, mul_comm e 2] at h1
        exact h1.trans hgsq
      have h2r : (p ^ r) ^ 2 = p ^ (2 * r) := by rw [← pow_mul, mul_comm r 2]
      rw [h2r] at hpe2
      have hfact_rhs : (p ^ (2 * r) * T₀.disc4).factorization p = 2 * r := by
        rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hDpos.ne', Finsupp.add_apply,
          hp.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hndD, add_zero]
      have hle_2r := (hp.pow_dvd_iff_le_factorization
        (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hDpos.ne')).mp hpe2
      rw [hfact_rhs] at hle_2r
      omega
    have hm2_dvd : m ^ 2 ∣ T₀.disc4 := by
      have hmsq : m ^ 2 ∣ (p ^ r) ^ 2 * T₀.disc4 :=
        (pow_dvd_pow_of_dvd (Nat.div_dvd_of_dvd hpe_dvd) 2).trans hgsq
      have hcop_sq : Nat.Coprime (m ^ 2) ((p ^ r) ^ 2) :=
        ((hcop_pm.symm.pow_right r).pow_left 2).pow_right 2
      exact hcop_sq.dvd_of_dvd_mul_left hmsq
    have hdiv_eq : (p ^ r) ^ 2 * T₀.disc4 / g ^ 2 = (p ^ (r - e)) ^ 2 * (T₀.disc4 / m ^ 2) := by
      have hpr_split : (p ^ r) ^ 2 = (p ^ e) ^ 2 * (p ^ (r - e)) ^ 2 := by
        rw [← mul_pow, ← pow_add, Nat.add_sub_of_le he_le_r]
      have hg2 : g ^ 2 = (p ^ e) ^ 2 * m ^ 2 := by rw [hg_eq, mul_pow]
      have hDsplit : T₀.disc4 = m ^ 2 * (T₀.disc4 / m ^ 2) := (Nat.mul_div_cancel' hm2_dvd).symm
      have hnum : (p ^ r) ^ 2 * T₀.disc4 =
          g ^ 2 * ((p ^ (r - e)) ^ 2 * (T₀.disc4 / m ^ 2)) := by
        rw [hpr_split, hg2]
        conv_lhs => rw [hDsplit]
        ring
      rw [hnum, Nat.mul_div_cancel_left _ (pow_pos (Nat.pos_of_ne_zero hg0) 2)]
    rw [hdiv_eq, Nat.mul_mod, hpow2_mod4 (r - e), one_mul, Nat.mod_mod] at hmod
    have hm_cand : m ∈ katCondCandidates T₀.disc4 := by
      simp only [katCondCandidates, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨dvd_trans ⟨m, by ring⟩ hm2_dvd, hDpos.ne'⟩, hm2_dvd, hmod⟩
    have hm_le1 : m ≤ 1 := by
      have := Finset.le_sup (f := id) hm_cand
      change m ≤ katConductor T₀ at this
      rw [hT₀.2.2] at this
      exact this
    have hm1 : m = 1 := by
      have hm_ne0 : m ≠ 0 := fun h0 ↦ hg0 (by rw [hg_eq, h0, mul_zero])
      exact le_antisymm hm_le1 (Nat.pos_of_ne_zero hm_ne0)
    rw [hg_eq, hm1, mul_one]
    exact Nat.pow_le_pow_right hp.pos he_le_r
  exact le_antisymm hle hge

/-- Kronecker quadratic character `χ_{-D₀}(p) = (-T.disc4 / p) ∈ {-1, 0, 1}` attached to a
half-integral binary quadratic form `T ∈ Λ₂⁺`. -/
@[expose]
def fundamentalQuadChar (T : HalfIntSym2Pos) (p : ℕ) : ℤ :=
  TauCeti.kroneckerSym (-(T.disc4 : ℤ)) (p : ℤ)

/-- `fundamentalQuadChar T p` always takes values in `{-1, 0, 1}`. -/
theorem fundamentalQuadChar_trichotomy (T : HalfIntSym2Pos) (p : ℕ) :
    fundamentalQuadChar T p = -1 ∨ fundamentalQuadChar T p = 0 ∨ fundamentalQuadChar T p = 1 := by
  rcases TauCeti.kroneckerSym_trichotomy (-(T.disc4 : ℤ)) (p : ℤ) with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl h

/-- At any prime `p` not dividing `2 * T.disc4`, `fundamentalQuadChar T p ∈ {-1, 1}` is nonzero. -/
theorem fundamentalQuadChar_sq_eq_one {T : HalfIntSym2Pos} {p : ℕ} (hp : p.Prime)
    (hnd : ¬ p ∣ 2 * T.disc4) :
    fundamentalQuadChar T p = -1 ∨ fundamentalQuadChar T p = 1 := by
  have hndD : ¬ p ∣ T.disc4 := fun h ↦ hnd (dvd_mul_of_dvd_right h 2)
  have hcop : Nat.Coprime T.disc4 p := (hp.coprime_iff_not_dvd.mpr hndD).symm
  have hgcd : (-(T.disc4 : ℤ)).gcd (p : ℤ) = 1 := by
    rw [Int.gcd, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast]
    exact hcop
  have hne0 : fundamentalQuadChar T p ≠ 0 := by
    intro h0
    exact (TauCeti.kroneckerSym_eq_zero_iff.mp h0) hgcd
  rcases fundamentalQuadChar_trichotomy T p with hm1 | h0 | h1
  · exact Or.inl hm1
  · exact absurd h0 hne0
  · exact Or.inr h1

end FundamentalBinaryForms

/-! ### 2. Explicit Local Katsurada--Kitaoka--Kaufhold Siegel Series and Polynomials -/

section KatsuradaPolynomials

/-- Explicit local Katsurada--Kitaoka--Kaufhold Siegel Euler factor for a fundamental binary matrix
at prime `p`, integer weight `k`, and quadratic character value `χ_D0 ∈ {-1, 0, 1}`:
`(1 - p^{-k}) * (1 - p^{2 - 2k}) / (1 - χ_D0 * p^{1 - k})`. -/
@[expose]
def katsuradaLocalFactor (p k : ℕ) (χ_D0 : ℤ) : ℚ :=
  (1 - (p : ℚ) ^ (-(k : ℤ))) * (1 - (p : ℚ) ^ (2 - 2 * (k : ℤ))) /
    (1 - (χ_D0 : ℚ) * (p : ℚ) ^ (1 - (k : ℤ)))

/-- Cleared integer numerator polynomial `(p^k - 1) * (p^{2k - 2} - 1)` of
`katsuradaLocalFactor p k χ_D0`. -/
@[expose]
def katsuradaClearedNum (p k : ℕ) : ℤ :=
  ((p : ℤ) ^ k - 1) * ((p : ℤ) ^ (2 * k - 2) - 1)

/-- Cleared integer denominator factor `p^{k - 1} - χ_D0` of `katsuradaLocalFactor p k χ_D0`. -/
@[expose]
def katsuradaClearedDen (p k : ℕ) (χ_D0 : ℤ) : ℤ :=
  (p : ℤ) ^ (k - 1) - χ_D0

/-- Exact rational cleared-denominator identity for `katsuradaLocalFactor`:
for all `p ≥ 1`, `k ≥ 1`, and `χ_D0 : ℤ`,
`katsuradaLocalFactor p k χ_D0 = katsuradaClearedNum p k / (p^{2k - 1} *
katsuradaClearedDen p k χ_D0)`. -/
theorem katsuradaLocalFactor_eq_cleared {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) (χ_D0 : ℤ) :
    katsuradaLocalFactor p k χ_D0 =
      (katsuradaClearedNum p k : ℚ) /
        ((p : ℚ) ^ (2 * k - 1) * (katsuradaClearedDen p k χ_D0 : ℚ)) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (p : ℚ) ^ k * (p : ℚ) ^ (2 * k - 2) =
      (p : ℚ) ^ (2 * k - 1) * (p : ℚ) ^ (k - 1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have h1 : (p : ℚ) ^ (-(k : ℤ)) = ((p : ℚ) ^ k)⁻¹ := by rw [zpow_neg, zpow_natCast]
  have h2 : (p : ℚ) ^ (2 - 2 * (k : ℤ)) = ((p : ℚ) ^ (2 * k - 2))⁻¹ := by
    rw [show 2 - 2 * (k : ℤ) = -((2 * k - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  have h3 : (p : ℚ) ^ (1 - (k : ℤ)) = ((p : ℚ) ^ (k - 1))⁻¹ := by
    rw [show 1 - (k : ℤ) = -((k - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  dsimp only [katsuradaLocalFactor, katsuradaClearedNum, katsuradaClearedDen]
  rw [h1, h2, h3]
  have hpk1 : (p : ℚ) ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hp0
  by_cases hden : (p : ℚ) ^ (k - 1) - (χ_D0 : ℚ) = 0
  · have hden0 : 1 - (χ_D0 : ℚ) * ((p : ℚ) ^ (k - 1))⁻¹ = 0 := by
      rw [show (χ_D0 : ℚ) = (p : ℚ) ^ (k - 1) by linarith, mul_inv_cancel₀ hpk1, sub_self]
    push_cast; rw [hden0, hden, mul_zero, div_zero, div_zero]
  · have hden0 : 1 - (χ_D0 : ℚ) * ((p : ℚ) ^ (k - 1))⁻¹ ≠ 0 := fun h0 ↦ hden <| by
      have := congrArg (· * (p : ℚ) ^ (k - 1)) h0
      simpa only [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hpk1, mul_one, zero_mul] using this
    push_cast
    rw [div_eq_div_iff hden0 (mul_ne_zero (pow_ne_zero _ hp0) hden)]
    have hA : (1 - ((p : ℚ) ^ k)⁻¹) * (p : ℚ) ^ k = (p : ℚ) ^ k - 1 := by
      rw [sub_mul, one_mul, inv_mul_cancel₀ (pow_ne_zero _ hp0)]
    have hB : (1 - ((p : ℚ) ^ (2 * k - 2))⁻¹) * (p : ℚ) ^ (2 * k - 2) =
        (p : ℚ) ^ (2 * k - 2) - 1 := by
      rw [sub_mul, one_mul, inv_mul_cancel₀ (pow_ne_zero _ hp0)]
    have hC : (1 - (χ_D0 : ℚ) * ((p : ℚ) ^ (k - 1))⁻¹) * (p : ℚ) ^ (k - 1) =
        (p : ℚ) ^ (k - 1) - (χ_D0 : ℚ) := by
      rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hpk1, mul_one]
    apply mul_right_cancel₀ hpk1
    linear_combination ((p : ℚ) ^ (k - 1) - (χ_D0 : ℚ)) * (1 - ((p : ℚ) ^ k)⁻¹) *
        (1 - ((p : ℚ) ^ (2 * k - 2))⁻¹) * (-hpow) +
      ((p : ℚ) ^ (k - 1) - (χ_D0 : ℚ)) * ((1 - ((p : ℚ) ^ (2 * k - 2))⁻¹) * (p : ℚ) ^ (2 * k - 2)) *
        hA +
      ((p : ℚ) ^ (k - 1) - (χ_D0 : ℚ)) * ((p : ℚ) ^ k - 1) * hB -
      (((p : ℚ) ^ k - 1) * ((p : ℚ) ^ (2 * k - 2) - 1)) * hC

/-- Primitive Kaufhold--Kitaoka--Katsurada local polynomial of conductor valuation `b` and
character value `χ`:
`F_p^{prim}(b, χ, X) = ∑_{i=0}^b (p^3 X^2)^i - χ p X ∑_{i=0}^{b-1} (p^3 X^2)^i`. -/
@[expose]
def katsuradaPrimPoly (p b : ℕ) (χ : ℤ) (X : ℚ) : ℚ :=
  (∑ i ∈ Finset.range (b + 1), ((p : ℚ) ^ 3 * X ^ 2) ^ i) -
    (χ : ℚ) * (p : ℚ) * X * ∑ i ∈ Finset.range b, ((p : ℚ) ^ 3 * X ^ 2) ^ i

/-- General genus-$2$ Kaufhold--Kitaoka--Katsurada local Siegel polynomial `F_p(a, b, χ, X)`
for a binary form with `p`-content valuation `a` and `p`-conductor valuation `b` (`a ≤ b`):
`F_p(a, b, χ, X) = ∑_{j=0}^a (p^2 X)^j * F_p^{prim}(b - j, χ, X)`. -/
@[expose]
def katSiegelPoly (p a b : ℕ) (χ : ℤ) (X : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (a + 1), ((p : ℚ) ^ 2 * X) ^ j * katsuradaPrimPoly p (b - j) χ X

/-- Full local genus-$2$ Siegel series `b_p(T, k) = katsuradaLocalFactor p k χ * F_p(T, p^{-k})`
at prime `p`, weight `k`, and positive-definite binary form `T`. -/
@[expose]
def katsuradaLocalSiegelSeries (p k : ℕ) (T : HalfIntSym2Pos) : ℚ :=
  let χ := TauCeti.kroneckerSym (-(katFundamentalDisc T : ℤ)) (p : ℤ)
  katsuradaLocalFactor p k χ *
    katSiegelPoly p ((katContent T).factorization p) ((katConductor T).factorization p)
      χ ((p : ℚ) ^ (-(k : ℤ)))

/-- At conductor valuation `b = 0`, `katsuradaPrimPoly p 0 χ X = 1` (degree `0`). -/
@[simp]
theorem katsuradaPrimPoly_zero (p : ℕ) (χ : ℤ) (X : ℚ) :
    katsuradaPrimPoly p 0 χ X = 1 := by
  simp [katsuradaPrimPoly]

/-- At `a = 0, b = 0` (fundamental binary form), `katSiegelPoly p 0 0 χ X = 1`. -/
@[simp]
theorem katsuradaSiegelPoly_zero (p : ℕ) (χ : ℤ) (X : ℚ) :
    katSiegelPoly p 0 0 χ X = 1 := by
  simp [katSiegelPoly]

/-- For every fundamental positive-definite matrix `T₀` (`IsKatFundamentalPos T₀`), the local
Katsurada polynomial reduces identically to the degree-`0` constant `1`, and the full local
Siegel series equals `katsuradaLocalFactor p k (fundamentalQuadChar T₀ p)`. -/
theorem katsuradaSiegelPoly_fundamental {T₀ : HalfIntSym2Pos} (hT₀ : IsKatFundamentalPos T₀)
    (p k : ℕ) :
    katSiegelPoly p ((katContent T₀).factorization p)
        ((katConductor T₀).factorization p) (fundamentalQuadChar T₀ p) ((p : ℚ) ^ (-(k : ℤ))) = 1 ∧
      katsuradaLocalSiegelSeries p k T₀ =
        katsuradaLocalFactor p k (fundamentalQuadChar T₀ p) := by
  have ha : (katContent T₀).factorization p = 0 := by rw [hT₀.2.1]; simp
  have hb : (katConductor T₀).factorization p = 0 := by rw [hT₀.2.2]; simp
  have hfd : katFundamentalDisc T₀ = T₀.disc4 := katFundDisc_eq_disc4_of_fund hT₀
  refine ⟨by rw [ha, hb, katsuradaSiegelPoly_zero], ?_⟩
  dsimp only [katsuradaLocalSiegelSeries]
  rw [ha, hb, hfd, katsuradaSiegelPoly_zero, mul_one]
  rfl

/-- **Gross--Keating / Katsurada Single-`p` Scaling Recursion**:
scaling `T ↦ p T` increments `(a, b) ↦ (a + 1, b + 1)` and satisfies
`F_p(a + 1, b + 1, χ, X) = (p^2 X) * F_p(a, b, χ, X) + F_p^{prim}(b + 1, χ, X)`. -/
theorem katsuradaSiegelPoly_scale_succ (p a b : ℕ) (χ : ℤ) (X : ℚ) :
    katSiegelPoly p (a + 1) (b + 1) χ X =
      ((p : ℚ) ^ 2 * X) * katSiegelPoly p a b χ X +
        katsuradaPrimPoly p (b + 1) χ X := by
  dsimp only [katSiegelPoly]
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_succ', mul_assoc]

/-- **Gross--Keating / Katsurada `p^2`-Scaling Recursion**:
scaling `T ↦ p^2 T` increments `(a, b) ↦ (a + 2, b + 2)` and acquires explicit positive
`p`-power polynomial terms:
`F_p(a + 2, b + 2, χ, X) = (p^2 X)^2 * F_p(a, b, χ, X) + (p^2 X) * F_p^{prim}(b + 1, χ, X) +
F_p^{prim}(b + 2, χ, X)`. -/
theorem katsuradaSiegelPoly_scale_sq (p a b : ℕ) (χ : ℤ) (X : ℚ) :
    katSiegelPoly p (a + 2) (b + 2) χ X =
      ((p : ℚ) ^ 2 * X) ^ 2 * katSiegelPoly p a b χ X +
        ((p : ℚ) ^ 2 * X) * katsuradaPrimPoly p (b + 1) χ X +
        katsuradaPrimPoly p (b + 2) χ X := by
  rw [katsuradaSiegelPoly_scale_succ p (a + 1) (b + 1), katsuradaSiegelPoly_scale_succ p a b]
  ring

/-- Explicit `p^2`-scaling formula at a fundamental matrix `T₀` (`a = 0, b = 0`): for every prime
`p` with `¬ p ∣ 2 * T₀.disc4`, `scaleMat (p^2) T₀` acquires a non-constant degree-`4` local
Katsurada polynomial whose excess over `1` is strictly positive for `X > 0` and `χ ∈ {-1, 0, 1}`. -/
theorem katsuradaSiegelPoly_scale_sq_fundamental {T₀ : HalfIntSym2Pos}
    (hT₀ : IsKatFundamentalPos T₀) {p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ 2 * T₀.disc4)
    (k : ℕ) :
    let X : ℚ := (p : ℚ) ^ (-(k : ℤ))
    let χ : ℤ := fundamentalQuadChar T₀ p
    let T₂ := scaleMat (p ^ 2) T₀
    (katContent T₂).factorization p = 2 ∧
      (katConductor T₂).factorization p = 2 ∧
      katSiegelPoly p ((katContent T₂).factorization p)
          ((katConductor T₂).factorization p) χ X =
        1 + ((p : ℚ) ^ 2 - (χ : ℚ) * (p : ℚ)) * X +
          ((p : ℚ) ^ 4 - (χ : ℚ) * (p : ℚ) ^ 3 + (p : ℚ) ^ 3) * X ^ 2 +
          ((p : ℚ) ^ 5 - (χ : ℚ) * (p : ℚ) ^ 4) * X ^ 3 +
          (p : ℚ) ^ 6 * X ^ 4 := by
  have hsc := matConductor_scaleMat_prime_pow hT₀ hp hnd 2
  have ha : (katContent (scaleMat (p ^ 2) T₀)).factorization p = 2 := by
    rw [hsc.2, hp.factorization_pow, Finsupp.single_eq_same]
  have hb : (katConductor (scaleMat (p ^ 2) T₀)).factorization p = 2 := by
    rw [hsc.1, hp.factorization_pow, Finsupp.single_eq_same]
  refine ⟨ha, hb, ?_⟩
  rw [ha, hb]
  dsimp only [katSiegelPoly, katsuradaPrimPoly]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- Cleared integer-normalized Katsurada polynomial `p^{b (2k - 3)} * F_p(a, b, χ, p^{-k})`:
for fundamental `T₀` scaled by `p^2`, the denominator-clearing scale factor is the explicit
positive power `p^{4k - 6}` and the cleared value strictly exceeds `p^{4k - 6}` for `k ≥ 2`. -/
theorem katsuradaClearedScaleSq_gt_pow {p k : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k) {χ : ℤ}
    (hχ : χ = -1 ∨ χ = 0 ∨ χ = 1) :
    (p : ℚ) ^ (4 * k - 6) <
      (p : ℚ) ^ (4 * k - 6) * katSiegelPoly p 2 2 χ ((p : ℚ) ^ (-(k : ℤ))) := by
  have hpQ : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  have hX_pos : (0 : ℚ) < (p : ℚ) ^ (-(k : ℤ)) := zpow_pos hp_pos _
  have hexp :
      katSiegelPoly p 2 2 χ ((p : ℚ) ^ (-(k : ℤ))) =
        1 + ((p : ℚ) ^ 2 - (χ : ℚ) * (p : ℚ)) * (p : ℚ) ^ (-(k : ℤ)) +
          ((p : ℚ) ^ 4 - (χ : ℚ) * (p : ℚ) ^ 3 + (p : ℚ) ^ 3) *
            ((p : ℚ) ^ (-(k : ℤ))) ^ 2 +
          ((p : ℚ) ^ 5 - (χ : ℚ) * (p : ℚ) ^ 4) * ((p : ℚ) ^ (-(k : ℤ))) ^ 3 +
          (p : ℚ) ^ 6 * ((p : ℚ) ^ (-(k : ℤ))) ^ 4 := by
    dsimp only [katSiegelPoly, katsuradaPrimPoly]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have hχ_le : (χ : ℚ) ≤ 1 := by rcases hχ with rfl | rfl | rfl <;> norm_num
  have ht1 : 0 < ((p : ℚ) ^ 2 - (χ : ℚ) * (p : ℚ)) * (p : ℚ) ^ (-(k : ℤ)) := by
    have hcoeff : 0 < (p : ℚ) ^ 2 - (χ : ℚ) * (p : ℚ) := by nlinarith
    exact mul_pos hcoeff hX_pos
  have ht2 : 0 ≤ ((p : ℚ) ^ 4 - (χ : ℚ) * (p : ℚ) ^ 3 + (p : ℚ) ^ 3) *
      ((p : ℚ) ^ (-(k : ℤ))) ^ 2 := by
    have hcoeff : 0 ≤ (p : ℚ) ^ 4 - (χ : ℚ) * (p : ℚ) ^ 3 + (p : ℚ) ^ 3 := by
      have hp3 : 0 ≤ (p : ℚ) ^ 3 := by positivity
      have hfactor : (p : ℚ) ^ 4 - (χ : ℚ) * (p : ℚ) ^ 3 + (p : ℚ) ^ 3 =
          (p : ℚ) ^ 3 * ((p : ℚ) + 1 - (χ : ℚ)) := by ring
      rw [hfactor]
      exact mul_nonneg hp3 (by linarith)
    exact mul_nonneg hcoeff (sq_nonneg _)
  have ht3 : 0 ≤ ((p : ℚ) ^ 5 - (χ : ℚ) * (p : ℚ) ^ 4) * ((p : ℚ) ^ (-(k : ℤ))) ^ 3 := by
    have hcoeff : 0 ≤ (p : ℚ) ^ 5 - (χ : ℚ) * (p : ℚ) ^ 4 := by
      have hp4 : 0 ≤ (p : ℚ) ^ 4 := by positivity
      have hfactor : (p : ℚ) ^ 5 - (χ : ℚ) * (p : ℚ) ^ 4 =
          (p : ℚ) ^ 4 * ((p : ℚ) - (χ : ℚ)) := by ring
      rw [hfactor]
      exact mul_nonneg hp4 (by linarith)
    exact mul_nonneg hcoeff (pow_nonneg hX_pos.le 3)
  have ht4 : 0 ≤ (p : ℚ) ^ 6 * ((p : ℚ) ^ (-(k : ℤ))) ^ 4 := by positivity
  have hgt1 : 1 < katSiegelPoly p 2 2 χ ((p : ℚ) ^ (-(k : ℤ))) := by
    rw [hexp]
    linarith
  have hpow_pos : (0 : ℚ) < (p : ℚ) ^ (4 * k - 6) := pow_pos hp_pos _
  have _ := hk
  exact (lt_mul_iff_one_lt_right hpow_pos).mpr hgt1

private theorem sum_range_reverse_pow {u : ℚ} (hu : u ≠ 0) (n : ℕ) :
    u ^ n * ∑ i ∈ Finset.range (n + 1), (u⁻¹) ^ i = ∑ i ∈ Finset.range (n + 1), u ^ i := by
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun i ↦ n - i) (fun j ↦ n - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega
  · intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    have hle : i ≤ n := Nat.lt_succ_iff.mp hi
    calc
      u ^ n * (u⁻¹) ^ i = u ^ (n - i + i) * (u⁻¹) ^ i := by rw [Nat.sub_add_cancel hle]
      _ = u ^ (n - i) * (u ^ i * (u⁻¹) ^ i) := by rw [pow_add, mul_assoc]
      _ = u ^ (n - i) * (u * u⁻¹) ^ i := by rw [mul_pow]
      _ = u ^ (n - i) := by rw [mul_inv_cancel₀ hu, one_pow, mul_one]

/-- Exact palindromic functional equation for the primitive local Katsurada polynomial:
`(p^3 X^2)^b * F_p^{prim}(b, χ, (p^3 X)⁻¹) = F_p^{prim}(b, χ, X)` for `p ≥ 1` and `X ≠ 0`. -/
theorem katsuradaPrimPoly_functional_eq {p : ℕ} (hp : 1 ≤ p) (b : ℕ) (χ : ℤ)
    {X : ℚ} (hX : X ≠ 0) :
    ((p : ℚ) ^ 3 * X ^ 2) ^ b * katsuradaPrimPoly p b χ (((p : ℚ) ^ 3 * X)⁻¹) =
      katsuradaPrimPoly p b χ X := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set u : ℚ := (p : ℚ) ^ 3 * X ^ 2
  have hu : u ≠ 0 := mul_ne_zero (pow_ne_zero 3 hp0) (pow_ne_zero 2 hX)
  have harg : (p : ℚ) ^ 3 * (((p : ℚ) ^ 3 * X)⁻¹) ^ 2 = u⁻¹ := by
    dsimp only [u]
    field_simp
  dsimp only [katsuradaPrimPoly]
  rw [harg, mul_sub]
  congr 1
  · exact sum_range_reverse_pow hu b
  · cases b with
    | zero => simp
    | succ b =>
      have hpref : u ^ (b + 1) * ((χ : ℚ) * (p : ℚ) * ((p : ℚ) ^ 3 * X)⁻¹) =
          (χ : ℚ) * (p : ℚ) * X * u ^ b := by
        dsimp only [u]
        rw [pow_succ]
        field_simp
      calc
        u ^ (b + 1) * ((χ : ℚ) * (p : ℚ) * ((p : ℚ) ^ 3 * X)⁻¹ *
            ∑ i ∈ Finset.range (b + 1), (u⁻¹) ^ i)
          = (u ^ (b + 1) * ((χ : ℚ) * (p : ℚ) * ((p : ℚ) ^ 3 * X)⁻¹)) *
              ∑ i ∈ Finset.range (b + 1), (u⁻¹) ^ i := by ring
        _ = (χ : ℚ) * (p : ℚ) * X * (u ^ b * ∑ i ∈ Finset.range (b + 1), (u⁻¹) ^ i) := by
            rw [hpref]; ring
        _ = (χ : ℚ) * (p : ℚ) * X * ∑ i ∈ Finset.range (b + 1), u ^ i := by
            rw [sum_range_reverse_pow hu b]

/-- **Katsurada Palindromic Functional Equation**: for every `a ≤ b`, `p ≥ 1`, `χ : ℤ`, and
`X ≠ 0`, `(p^3 X^2)^b * F_p(a, b, χ, (p^3 X)⁻¹) = F_p(a, b, χ, X)`. -/
theorem katSiegelPoly_functional_eq {p : ℕ} (hp : 1 ≤ p) {a b : ℕ} (hab : a ≤ b)
    (χ : ℤ) {X : ℚ} (hX : X ≠ 0) :
    ((p : ℚ) ^ 3 * X ^ 2) ^ b * katSiegelPoly p a b χ (((p : ℚ) ^ 3 * X)⁻¹) =
      katSiegelPoly p a b χ X := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction a generalizing b with
  | zero =>
    simpa [katSiegelPoly] using katsuradaPrimPoly_functional_eq hp b χ hX
  | succ a ih =>
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [katsuradaSiegelPoly_scale_succ, katsuradaSiegelPoly_scale_succ, mul_add,
      katsuradaPrimPoly_functional_eq hp (b' + 1) χ hX]
    congr 1
    have hcoeff : ((p : ℚ) ^ 3 * X ^ 2) ^ (b' + 1) *
        ((p : ℚ) ^ 2 * ((p : ℚ) ^ 3 * X)⁻¹) =
        ((p : ℚ) ^ 2 * X) * ((p : ℚ) ^ 3 * X ^ 2) ^ b' := by
      rw [pow_succ]
      field_simp
    calc
      ((p : ℚ) ^ 3 * X ^ 2) ^ (b' + 1) *
          (((p : ℚ) ^ 2 * ((p : ℚ) ^ 3 * X)⁻¹) *
            katSiegelPoly p a b' χ (((p : ℚ) ^ 3 * X)⁻¹))
        = (((p : ℚ) ^ 3 * X ^ 2) ^ (b' + 1) * ((p : ℚ) ^ 2 * ((p : ℚ) ^ 3 * X)⁻¹)) *
            katSiegelPoly p a b' χ (((p : ℚ) ^ 3 * X)⁻¹) := by ring
      _ = ((p : ℚ) ^ 2 * X) * (((p : ℚ) ^ 3 * X ^ 2) ^ b' *
            katSiegelPoly p a b' χ (((p : ℚ) ^ 3 * X)⁻¹)) := by rw [hcoeff]; ring
      _ = ((p : ℚ) ^ 2 * X) * katSiegelPoly p a b' χ X := by
          rw [ih (by omega)]

end KatsuradaPolynomials

/-! ### 3. Local Kitaoka--Katsurada $\ell$-adic Unit Criterion in $\mathbb{Z}_\ell$ -/

section PadicUnitCriterion

/-- An integer not divisible by a prime `ℓ` casts to a unit in `ℤ_[ℓ]`. -/
theorem isUnit_intCast_padicInt_of_not_dvd {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {z : ℤ}
    (hnd : ¬ (ℓ : ℤ) ∣ z) : IsUnit (z : ℤ_[ℓ]) := by
  have hcop : Nat.Coprime ℓ z.natAbs :=
    hℓ.out.coprime_iff_not_dvd.mpr fun hd ↦ hnd (Int.natCast_dvd.mpr hd)
  have huNat : IsUnit (z.natAbs : ℤ_[ℓ]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hcop)
  rcases Int.natAbs_eq z with hpos | hneg
  · have hcast : (z : ℤ_[ℓ]) = (z.natAbs : ℤ_[ℓ]) := by
      conv_lhs => rw [hpos]
      simp
    rwa [hcast]
  · have hcast : (z : ℤ_[ℓ]) = -(z.natAbs : ℤ_[ℓ]) := by
      conv_lhs => rw [hneg]
      simp
    rw [hcast]
    exact huNat.neg

/-- **Positive-Exponent $\ell$-Euler Factors are Exact $\mathbb{Z}_\ell$-Units**:
for any prime `ℓ`, integer `ε : ℤ`, and exponent `r ≥ 1`, `1 - ε * ℓ^r` is an exact unit in
`ℤ_[ℓ]`; in particular at regular weight `k = 2m + 2` (`m ≥ 2`), all four local Euler factors
`1 - ℓ^{2m+2}`, `1 - ℓ^{4m+2}`, `1 - χ * ℓ^{2m+1}`, and `1 - χ * ℓ^{2m}` are `ℤ_[ℓ]`-units. -/
theorem isUnit_one_sub_mul_prime_pow_padicInt {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] (hr : 1 ≤ r)
    (ε : ℤ) : IsUnit (1 - (ε : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ r) := by
  have hcast : (1 - (ε : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ r) = ((1 - ε * (ℓ : ℤ) ^ r : ℤ) : ℤ_[ℓ]) := by
    push_cast
    rfl
  rw [hcast]
  refine isUnit_intCast_padicInt_of_not_dvd fun hdvd ↦ ?_
  have hℓpow : (ℓ : ℤ) ∣ (ℓ : ℤ) ^ r := dvd_pow_self _ (by omega)
  have h1 : (ℓ : ℤ) ∣ 1 := by
    have hadd := dvd_add hdvd (dvd_mul_of_dvd_right hℓpow ε)
    simpa only [sub_add_cancel] using hadd
  exact hℓ.out.not_dvd_one (Int.natCast_dvd_natCast.mp h1)

/-- At regular weight `k = 2m + 2` (`m ≥ 2`), every positive-exponent local `ℓ`-Euler factor
`1 - ℓ^{2m+2}`, `1 - ℓ^{4m+2}`, `1 - χ * ℓ^{2m+1}`, and `1 - χ * ℓ^{2m}` is an exact `ℤ_[ℓ]`-unit,
and the cleared integer numerator `katsuradaClearedNum ℓ (2m + 2)` is an exact `ℤ_[ℓ]`-unit. -/
theorem isUnit_katsuradaPositiveEulerFactors {ℓ m : ℕ} [hℓ : Fact ℓ.Prime] (hm : 2 ≤ m)
    (χ : ℤ) :
    IsUnit (1 - (ℓ : ℤ_[ℓ]) ^ (2 * m + 2)) ∧
      IsUnit (1 - (ℓ : ℤ_[ℓ]) ^ (4 * m + 2)) ∧
      IsUnit (1 - (χ : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ (2 * m + 1)) ∧
      IsUnit (1 - (χ : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ (2 * m)) ∧
      IsUnit (katsuradaClearedNum ℓ (2 * m + 2) : ℤ_[ℓ]) := by
  have h1 : IsUnit (1 - (ℓ : ℤ_[ℓ]) ^ (2 * m + 2)) := by
    simpa using isUnit_one_sub_mul_prime_pow_padicInt (ℓ := ℓ) (by omega : 1 ≤ 2 * m + 2) 1
  have h2 : IsUnit (1 - (ℓ : ℤ_[ℓ]) ^ (4 * m + 2)) := by
    simpa using isUnit_one_sub_mul_prime_pow_padicInt (ℓ := ℓ) (by omega : 1 ≤ 4 * m + 2) 1
  have h3 : IsUnit (1 - (χ : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ (2 * m + 1)) :=
    isUnit_one_sub_mul_prime_pow_padicInt (ℓ := ℓ) (by omega : 1 ≤ 2 * m + 1) χ
  have h4 : IsUnit (1 - (χ : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ (2 * m)) :=
    isUnit_one_sub_mul_prime_pow_padicInt (ℓ := ℓ) (by omega : 1 ≤ 2 * m) χ
  have h5 : IsUnit (katsuradaClearedNum ℓ (2 * m + 2) : ℤ_[ℓ]) := by
    have heq : (katsuradaClearedNum ℓ (2 * m + 2) : ℤ_[ℓ]) =
        (-(1 - (ℓ : ℤ_[ℓ]) ^ (2 * m + 2))) * (-(1 - (ℓ : ℤ_[ℓ]) ^ (4 * m + 2))) := by
      dsimp only [katsuradaClearedNum]
      have hsub : 2 * (2 * m + 2) - 2 = 4 * m + 2 := by omega
      rw [hsub]
      push_cast
      ring
    rw [heq]
    exact h1.neg.mul h2.neg
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Whenever `χ ∈ {-1, 1}` (in particular `χ = fundamentalQuadChar T₀ ℓ` with `¬ ℓ ∣ 2 * T₀.disc4`)
and `k ≥ 2`, the cleared denominator `katsuradaClearedDen ℓ k χ = ℓ^{k - 1} - χ` is an exact
`ℤ_[ℓ]`-unit. -/
theorem isUnit_katsuradaClearedDen_at_ell {ℓ k : ℕ} [hℓ : Fact ℓ.Prime] (hk : 2 ≤ k)
    {χ : ℤ} (hχ : χ = -1 ∨ χ = 1) :
    IsUnit (katsuradaClearedDen ℓ k χ : ℤ_[ℓ]) := by
  refine isUnit_intCast_padicInt_of_not_dvd fun hdvd ↦ ?_
  dsimp only [katsuradaClearedDen] at hdvd
  have hℓpow : (ℓ : ℤ) ∣ (ℓ : ℤ) ^ (k - 1) := dvd_pow_self _ (by omega)
  have hχdvd : (ℓ : ℤ) ∣ χ := by
    have hsub := dvd_sub hℓpow hdvd
    simpa only [sub_sub_cancel] using hsub
  rcases hχ with rfl | rfl
  · exact hℓ.out.not_dvd_one (Int.natCast_dvd_natCast.mp (dvd_neg.mp hχdvd))
  · exact hℓ.out.not_dvd_one (Int.natCast_dvd_natCast.mp hχdvd)

/-- Exact `ℤ_[ℓ]`-integral normalized local Katsurada factor at `p = ℓ` for fundamental
`T₀` unramified at `ℓ` (`χ = ±1`, `k ≥ 2`), realizing
`ℓ^{2k - 1} * katsuradaLocalFactor ℓ k χ = ((ℓ^k - 1)(ℓ^{2k - 2} - 1)) / (ℓ^{k - 1} - χ)`
as an exact unit in `ℤ_[ℓ]`. -/
@[expose]
def katsuradaPadicUnitFactor (ℓ k : ℕ) [Fact ℓ.Prime] (hk : 2 ≤ k)
    (χ : ℤ) (hχ : χ = -1 ∨ χ = 1) : ℤ_[ℓ] :=
  (katsuradaClearedNum ℓ k : ℤ_[ℓ]) *
    (((isUnit_katsuradaClearedDen_at_ell (ℓ := ℓ) hk hχ).unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])

/-- `katsuradaPadicUnitFactor` is an exact `ℤ_[ℓ]`-unit for every prime `ℓ`, weight `k ≥ 2`,
and `χ ∈ {-1, 1}`, and in `ℚ_[ℓ]` it realizes `ℓ^{2k - 1} * katsuradaLocalFactor ℓ k χ`. -/
theorem isUnit_katsuradaPadicUnitFactor {ℓ k : ℕ} [hℓ : Fact ℓ.Prime] (hk : 2 ≤ k)
    {χ : ℤ} (hχ : χ = -1 ∨ χ = 1) :
    IsUnit (katsuradaPadicUnitFactor ℓ k hk χ hχ) ∧
      ((katsuradaPadicUnitFactor ℓ k hk χ hχ : ℤ_[ℓ]) : ℚ_[ℓ]) =
        (ℓ : ℚ_[ℓ]) ^ (2 * k - 1) * (katsuradaLocalFactor ℓ k χ : ℚ_[ℓ]) := by
  have hnum_u : IsUnit (katsuradaClearedNum ℓ k : ℤ_[ℓ]) := by
    have ha : IsUnit (1 - (ℓ : ℤ_[ℓ]) ^ k) := by
      simpa using isUnit_one_sub_mul_prime_pow_padicInt (ℓ := ℓ) (by omega : 1 ≤ k) 1
    have hb : IsUnit (1 - (ℓ : ℤ_[ℓ]) ^ (2 * k - 2)) := by
      simpa using isUnit_one_sub_mul_prime_pow_padicInt (ℓ := ℓ) (by omega : 1 ≤ 2 * k - 2) 1
    have heq : (katsuradaClearedNum ℓ k : ℤ_[ℓ]) =
        (-(1 - (ℓ : ℤ_[ℓ]) ^ k)) * (-(1 - (ℓ : ℤ_[ℓ]) ^ (2 * k - 2))) := by
      dsimp only [katsuradaClearedNum]
      push_cast
      ring
    rw [heq]
    exact ha.neg.mul hb.neg
  have hunit : IsUnit (katsuradaPadicUnitFactor ℓ k hk χ hχ) :=
    hnum_u.mul (Units.isUnit _)
  refine ⟨hunit, ?_⟩
  have hden_u := isUnit_katsuradaClearedDen_at_ell (ℓ := ℓ) hk hχ
  have hinv_cancel :
      ((hden_u.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * (katsuradaClearedDen ℓ k χ : ℤ_[ℓ]) = 1 := by
    have h1 : ((hden_u.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * ((hden_u.unit : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rwa [hden_u.unit_spec] at h1
  have hmulZ : (katsuradaPadicUnitFactor ℓ k hk χ hχ) * (katsuradaClearedDen ℓ k χ : ℤ_[ℓ]) =
      (katsuradaClearedNum ℓ k : ℤ_[ℓ]) := by
    dsimp only [katsuradaPadicUnitFactor]
    rw [mul_assoc, hinv_cancel, mul_one]
  have hmulQ := congrArg (fun x : ℤ_[ℓ] ↦ (x : ℚ_[ℓ])) hmulZ
  simp only [PadicInt.coe_mul, PadicInt.coe_intCast] at hmulQ
  have hden0 : (katsuradaClearedDen ℓ k χ : ℚ_[ℓ]) ≠ 0 := by
    intro h0
    have h0Z : (katsuradaClearedDen ℓ k χ : ℤ_[ℓ]) = 0 := PadicInt.coe_inj.mp h0
    rw [h0Z] at hden_u
    exact not_isUnit_zero hden_u
  have hℓ0 : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.out.ne_zero
  have hcleared : (katsuradaLocalFactor ℓ k χ : ℚ_[ℓ]) =
      (katsuradaClearedNum ℓ k : ℚ_[ℓ]) /
        ((ℓ : ℚ_[ℓ]) ^ (2 * k - 1) * (katsuradaClearedDen ℓ k χ : ℚ_[ℓ])) := by
    have hrat := congrArg (Rat.cast (K := ℚ_[ℓ]))
      (katsuradaLocalFactor_eq_cleared hℓ.out.pos (by omega : 1 ≤ k) χ)
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, Rat.cast_natCast]
      using hrat
  rw [hcleared]
  have hpow0 : (ℓ : ℚ_[ℓ]) ^ (2 * k - 1) ≠ 0 := pow_ne_zero _ hℓ0
  apply mul_right_cancel₀ hden0
  rw [hmulQ]
  field_simp [hpow0, hden0]

private theorem one_sub_mul_zpow_ne_zero_padic {ℓ n : ℕ} [hℓ : Fact ℓ.Prime] {c : ℤ}
    (hu : IsUnit ((ℓ : ℤ_[ℓ]) ^ n - (c : ℤ_[ℓ]))) :
    (1 - (c : ℚ_[ℓ]) * (ℓ : ℚ_[ℓ]) ^ (-(n : ℤ))) ≠ 0 := by
  intro h0
  have hℓ0 : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.out.ne_zero
  have hmul := congrArg (· * (ℓ : ℚ_[ℓ]) ^ n) h0
  rw [sub_mul, one_mul, mul_assoc, zpow_neg, zpow_natCast,
    inv_mul_cancel₀ (pow_ne_zero _ hℓ0), mul_one, zero_mul] at hmul
  have hZ : ((ℓ : ℤ_[ℓ]) ^ n - (c : ℤ_[ℓ])) = 0 := PadicInt.coe_inj.mp (by simpa using hmul)
  rw [hZ] at hu
  exact not_isUnit_zero hu

/-- **Nonvanishing of Local Factors in $\mathbb{Q}_\ell$**:
for every prime `ℓ`, weight `k ≥ 2`, and `χ ∈ {-1, 1}`, the three `ℚ_[ℓ]` Euler factors
`1 - ℓ^{-k}`, `1 - ℓ^{2 - 2k}`, and `1 - χ * ℓ^{1 - k}` are all nonzero in `ℚ_[ℓ]`, and
`katsuradaLocalFactor ℓ k χ ≠ 0` in `ℚ_[ℓ]`. -/
theorem katsuradaLocalFactor_ne_zero_padic {ℓ k : ℕ} [hℓ : Fact ℓ.Prime] (hk : 2 ≤ k)
    {χ : ℤ} (hχ : χ = -1 ∨ χ = 1) :
    (1 - (ℓ : ℚ_[ℓ]) ^ (-(k : ℤ))) ≠ 0 ∧
      (1 - (ℓ : ℚ_[ℓ]) ^ (2 - 2 * (k : ℤ))) ≠ 0 ∧
      (1 - (χ : ℚ_[ℓ]) * (ℓ : ℚ_[ℓ]) ^ (1 - (k : ℤ))) ≠ 0 ∧
      (katsuradaLocalFactor ℓ k χ : ℚ_[ℓ]) ≠ 0 := by
  have hu1 : IsUnit ((ℓ : ℤ_[ℓ]) ^ k - ((1 : ℤ) : ℤ_[ℓ])) := by
    simpa using (isUnit_one_sub_mul_prime_pow_padicInt (ℓ := ℓ) (by omega : 1 ≤ k) 1).neg
  have hu2 : IsUnit ((ℓ : ℤ_[ℓ]) ^ (2 * k - 2) - ((1 : ℤ) : ℤ_[ℓ])) := by
    simpa using (isUnit_one_sub_mul_prime_pow_padicInt (ℓ := ℓ) (by omega : 1 ≤ 2 * k - 2) 1).neg
  have hu3 : IsUnit ((ℓ : ℤ_[ℓ]) ^ (k - 1) - (χ : ℤ_[ℓ])) := by
    simpa [katsuradaClearedDen] using isUnit_katsuradaClearedDen_at_ell (ℓ := ℓ) hk hχ
  have h1 : (1 - (ℓ : ℚ_[ℓ]) ^ (-(k : ℤ))) ≠ 0 := by
    simpa using one_sub_mul_zpow_ne_zero_padic hu1
  have h2 : (1 - (ℓ : ℚ_[ℓ]) ^ (2 - 2 * (k : ℤ))) ≠ 0 := by
    rw [show 2 - 2 * (k : ℤ) = -((2 * k - 2 : ℕ) : ℤ) by omega]
    simpa using one_sub_mul_zpow_ne_zero_padic hu2
  have h3 : (1 - (χ : ℚ_[ℓ]) * (ℓ : ℚ_[ℓ]) ^ (1 - (k : ℤ))) ≠ 0 := by
    rw [show 1 - (k : ℤ) = -((k - 1 : ℕ) : ℤ) by omega]
    exact one_sub_mul_zpow_ne_zero_padic hu3
  have h4 : (katsuradaLocalFactor ℓ k χ : ℚ_[ℓ]) ≠ 0 := by
    obtain ⟨hu, heq⟩ := isUnit_katsuradaPadicUnitFactor (ℓ := ℓ) hk hχ
    intro h0
    rw [h0, mul_zero] at heq
    have hZ : katsuradaPadicUnitFactor ℓ k hk χ hχ = 0 := PadicInt.coe_inj.mp heq
    rw [hZ] at hu
    exact not_isUnit_zero hu
  exact ⟨h1, h2, h3, h4⟩

/-- **Away-from-$\ell$ Local Euler Factor is an Exact $\mathbb{Z}_\ell$-Unit**:
for any prime `p` and prime `ℓ` with `¬ ℓ ∣ p`, `¬ (ℓ : ℤ) ∣ katsuradaClearedNum p k`, and
`¬ (ℓ : ℤ) ∣ katsuradaClearedDen p k χ`, the local Euler factor `katsuradaLocalFactor p k χ`
lifts directly to an exact unit in `ℤ_[ℓ]`, and each individual factor `(1 - p^{-k})`,
`(1 - p^{2 - 2k})`, and `(1 - χ p^{1 - k})` is an exact `ℤ_[ℓ]`-unit. -/
theorem isUnit_katsuradaOtherPrime_padicInt {ℓ p k : ℕ} [hℓ : Fact ℓ.Prime] (hp : 1 ≤ p)
    (hk : 2 ≤ k) (χ : ℤ) (hndp : ¬ ℓ ∣ p)
    (hnd1 : ¬ (ℓ : ℤ) ∣ (p : ℤ) ^ k - 1)
    (hnd2 : ¬ (ℓ : ℤ) ∣ (p : ℤ) ^ (2 * k - 2) - 1)
    (hnd3 : ¬ (ℓ : ℤ) ∣ katsuradaClearedDen p k χ) :
    let up : ℤ_[ℓ]ˣ := (isUnit_intCast_padicInt_of_not_dvd (ℓ := ℓ) (z := (p : ℤ))
      (fun h ↦ hndp (Int.natCast_dvd_natCast.mp h))).unit
    IsUnit (1 - (up⁻¹ : ℤ_[ℓ]ˣ) ^ k : ℤ_[ℓ]) ∧
      IsUnit (1 - (up⁻¹ : ℤ_[ℓ]ˣ) ^ (2 * k - 2) : ℤ_[ℓ]) ∧
      IsUnit (1 - (χ : ℤ_[ℓ]) * ((up⁻¹ : ℤ_[ℓ]ˣ) ^ (k - 1) : ℤ_[ℓ])) ∧
      ∃ u : ℤ_[ℓ], IsUnit u ∧ (u : ℚ_[ℓ]) = (katsuradaLocalFactor p k χ : ℚ_[ℓ]) := by
  have hp_u : IsUnit (p : ℤ_[ℓ]) := by
    simpa using isUnit_intCast_padicInt_of_not_dvd (ℓ := ℓ) (z := (p : ℤ))
      (fun h ↦ hndp (Int.natCast_dvd_natCast.mp h))
  set up : ℤ_[ℓ]ˣ := (isUnit_intCast_padicInt_of_not_dvd (ℓ := ℓ) (z := (p : ℤ))
    (fun h ↦ hndp (Int.natCast_dvd_natCast.mp h))).unit
  have hup_val : (up : ℤ_[ℓ]) = (p : ℤ_[ℓ]) := by
    dsimp only [up]
    simpa only [Int.cast_natCast] using
      (isUnit_intCast_padicInt_of_not_dvd (ℓ := ℓ) (z := (p : ℤ))
        (fun h ↦ hndp (Int.natCast_dvd_natCast.mp h))).unit_spec
  have hf1 : IsUnit (1 - ((up⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ k) := by
    have hmul : (1 - ((up⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ k) =
        (((p : ℤ) ^ k - 1 : ℤ) : ℤ_[ℓ]) * ((up⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ k := by
      push_cast
      rw [sub_mul, one_mul, ← hup_val, ← mul_pow, Units.mul_inv, one_pow]
    rw [hmul]
    exact (isUnit_intCast_padicInt_of_not_dvd hnd1).mul ((Units.isUnit _).pow k)
  have hf2 : IsUnit (1 - ((up⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ (2 * k - 2)) := by
    have hmul : (1 - ((up⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ (2 * k - 2)) =
        (((p : ℤ) ^ (2 * k - 2) - 1 : ℤ) : ℤ_[ℓ]) *
          ((up⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ (2 * k - 2) := by
      push_cast
      rw [sub_mul, one_mul, ← hup_val, ← mul_pow, Units.mul_inv, one_pow]
    rw [hmul]
    exact (isUnit_intCast_padicInt_of_not_dvd hnd2).mul ((Units.isUnit _).pow (2 * k - 2))
  have hf3 : IsUnit (1 - (χ : ℤ_[ℓ]) * ((up⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ (k - 1)) := by
    have hmul : (1 - (χ : ℤ_[ℓ]) * ((up⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ (k - 1)) =
        (katsuradaClearedDen p k χ : ℤ_[ℓ]) * ((up⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ (k - 1) := by
      dsimp only [katsuradaClearedDen]
      push_cast
      rw [sub_mul, ← hup_val, ← mul_pow, Units.mul_inv, one_pow]
    rw [hmul]
    exact (isUnit_intCast_padicInt_of_not_dvd hnd3).mul ((Units.isUnit _).pow (k - 1))
  have hnum_u : IsUnit (katsuradaClearedNum p k : ℤ_[ℓ]) := by
    dsimp only [katsuradaClearedNum]
    rw [Int.cast_mul]
    exact (isUnit_intCast_padicInt_of_not_dvd hnd1).mul (isUnit_intCast_padicInt_of_not_dvd hnd2)
  have hden_u : IsUnit ((p : ℤ_[ℓ]) ^ (2 * k - 1) * (katsuradaClearedDen p k χ : ℤ_[ℓ])) :=
    (hp_u.pow (2 * k - 1)).mul (isUnit_intCast_padicInt_of_not_dvd hnd3)
  refine ⟨by simpa using hf1, by simpa using hf2, by simpa using hf3,
    (katsuradaClearedNum p k : ℤ_[ℓ]) * ((hden_u.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]),
    hnum_u.mul (Units.isUnit _), ?_⟩
  have hinv_cancel : ((hden_u.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) *
      ((p : ℤ_[ℓ]) ^ (2 * k - 1) * (katsuradaClearedDen p k χ : ℤ_[ℓ])) = 1 := by
    have h1 : ((hden_u.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * ((hden_u.unit : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rwa [hden_u.unit_spec] at h1
  have hmulZ :
      ((katsuradaClearedNum p k : ℤ_[ℓ]) * ((hden_u.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) *
        ((p : ℤ_[ℓ]) ^ (2 * k - 1) * (katsuradaClearedDen p k χ : ℤ_[ℓ])) =
      (katsuradaClearedNum p k : ℤ_[ℓ]) := by
    rw [mul_assoc, hinv_cancel, mul_one]
  have hmulQ := congrArg (fun x : ℤ_[ℓ] ↦ (x : ℚ_[ℓ])) hmulZ
  simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
    PadicInt.coe_intCast] at hmulQ
  have hden0 : ((p : ℚ_[ℓ]) ^ (2 * k - 1) * (katsuradaClearedDen p k χ : ℚ_[ℓ])) ≠ 0 := by
    intro h0
    have hZ : ((p : ℤ_[ℓ]) ^ (2 * k - 1) * (katsuradaClearedDen p k χ : ℤ_[ℓ])) = 0 :=
      PadicInt.coe_inj.mp (by simpa using h0)
    rw [hZ] at hden_u
    exact not_isUnit_zero hden_u
  have hcleared : (katsuradaLocalFactor p k χ : ℚ_[ℓ]) =
      (katsuradaClearedNum p k : ℚ_[ℓ]) /
        ((p : ℚ_[ℓ]) ^ (2 * k - 1) * (katsuradaClearedDen p k χ : ℚ_[ℓ])) := by
    have hrat := congrArg (Rat.cast (K := ℚ_[ℓ]))
      (katsuradaLocalFactor_eq_cleared hp (by omega : 1 ≤ k) χ)
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, Rat.cast_natCast]
      using hrat
  rw [hcleared]
  apply mul_right_cancel₀ hden0
  rw [PadicInt.coe_mul, PadicInt.coe_intCast, hmulQ, div_mul_cancel₀ _ hden0]

/-- Specialization of the `ℓ`-adic unit criterion to fundamental binary quadratic forms `T₀` at
regular weight `k = 2m + 2` (`m ≥ 2`) and odd prime `ℓ ≥ 11` with `¬ ℓ ∣ 2 * T₀.disc4`. -/
theorem fundamental_ell_euler_unit_criterion {T₀ : HalfIntSym2Pos}
    (hT₀ : IsKatFundamentalPos T₀) {ℓ m : ℕ} [hℓ : Fact ℓ.Prime] (h11 : 11 ≤ ℓ) (hm : 2 ≤ m)
    (hnd : ¬ ℓ ∣ 2 * T₀.disc4) :
    let χ : ℤ := fundamentalQuadChar T₀ ℓ
    let hχ : χ = -1 ∨ χ = 1 := fundamentalQuadChar_sq_eq_one hℓ.out hnd
    IsUnit (katsuradaPadicUnitFactor ℓ (2 * m + 2) (by omega) χ hχ) ∧
      IsUnit (1 - (χ : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ (2 * m + 1)) ∧
      IsUnit (1 - (ℓ : ℤ_[ℓ]) ^ (2 * m + 2)) ∧
      katsuradaLocalSiegelSeries ℓ (2 * m + 2) T₀ =
        katsuradaLocalFactor ℓ (2 * m + 2) χ := by
  have _ := h11
  have hχ := fundamentalQuadChar_sq_eq_one hℓ.out hnd
  have hpu := (isUnit_katsuradaPadicUnitFactor (ℓ := ℓ) (k := 2 * m + 2) (by omega) hχ).1
  have hpos := isUnit_katsuradaPositiveEulerFactors (ℓ := ℓ) hm (fundamentalQuadChar T₀ ℓ)
  have hser := (katsuradaSiegelPoly_fundamental hT₀ ℓ (2 * m + 2)).2
  exact ⟨hpu, hpos.2.2.1, hpos.1, hser⟩

end PadicUnitCriterion

/-! ### 4. Archimedean Positivity, Tight Bounds, and Absolute Euler-Product Convergence -/

section ArchimedeanEulerProduct

/-- **Tight Archimedean Positivity & Two-Sided Bounds**:
for every integer `p ≥ 2`, `m ≥ 2` (`k = 2m + 2 ≥ 6`), and `ε ∈ {-1, 0, 1}`,
`1 / 2 < katsuradaLocalFactor p (2 * m + 2) ε < 2` (and in particular it is strictly positive). -/
theorem katsuradaLocalFactor_bounds {p m : ℕ} (hp : 2 ≤ p) (hm : 2 ≤ m)
    {ε : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) :
    (1 : ℚ) / 2 < katsuradaLocalFactor p (2 * m + 2) ε ∧
      katsuradaLocalFactor p (2 * m + 2) ε < 2 := by
  have hpQ : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by linarith
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  have h6 : (64 : ℚ) ≤ (p : ℚ) ^ (2 * m + 2) := by
    calc (64 : ℚ) = (2 : ℚ) ^ 6 := by norm_num
      _ ≤ (p : ℚ) ^ 6 := pow_le_pow_left₀ (by norm_num) hpQ 6
      _ ≤ (p : ℚ) ^ (2 * m + 2) := pow_le_pow_right₀ hp1 (by omega)
  have h10 : (1024 : ℚ) ≤ (p : ℚ) ^ (4 * m + 2) := by
    calc (1024 : ℚ) = (2 : ℚ) ^ 10 := by norm_num
      _ ≤ (p : ℚ) ^ 10 := pow_le_pow_left₀ (by norm_num) hpQ 10
      _ ≤ (p : ℚ) ^ (4 * m + 2) := pow_le_pow_right₀ hp1 (by omega)
  have h5 : (32 : ℚ) ≤ (p : ℚ) ^ (2 * m + 1) := by
    calc (32 : ℚ) = (2 : ℚ) ^ 5 := by norm_num
      _ ≤ (p : ℚ) ^ 5 := pow_le_pow_left₀ (by norm_num) hpQ 5
      _ ≤ (p : ℚ) ^ (2 * m + 1) := pow_le_pow_right₀ hp1 (by omega)
  have ha_le : ((p : ℚ) ^ (2 * m + 2))⁻¹ ≤ 1 / 64 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h6
  have ha_pos : 0 < ((p : ℚ) ^ (2 * m + 2))⁻¹ := inv_pos.mpr (pow_pos hp_pos _)
  have hb_le : ((p : ℚ) ^ (4 * m + 2))⁻¹ ≤ 1 / 1024 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h10
  have hb_pos : 0 < ((p : ℚ) ^ (4 * m + 2))⁻¹ := inv_pos.mpr (pow_pos hp_pos _)
  have hc_le : ((p : ℚ) ^ (2 * m + 1))⁻¹ ≤ 1 / 32 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h5
  have hc_pos : 0 < ((p : ℚ) ^ (2 * m + 1))⁻¹ := inv_pos.mpr (pow_pos hp_pos _)
  have hrew : katsuradaLocalFactor p (2 * m + 2) ε =
      (1 - ((p : ℚ) ^ (2 * m + 2))⁻¹) * (1 - ((p : ℚ) ^ (4 * m + 2))⁻¹) /
        (1 - (ε : ℚ) * ((p : ℚ) ^ (2 * m + 1))⁻¹) := by
    dsimp only [katsuradaLocalFactor]
    have e1 : -((2 * m + 2 : ℕ) : ℤ) = -((2 * m + 2 : ℕ) : ℤ) := rfl
    have e2 : 2 - 2 * ((2 * m + 2 : ℕ) : ℤ) = -((4 * m + 2 : ℕ) : ℤ) := by omega
    have e3 : 1 - ((2 * m + 2 : ℕ) : ℤ) = -((2 * m + 1 : ℕ) : ℤ) := by omega
    rw [e1, e2, e3, zpow_neg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast]
  rw [hrew]
  have hε_abs : -(1 : ℚ) ≤ (ε : ℚ) ∧ (ε : ℚ) ≤ 1 := by
    rcases hε with rfl | rfl | rfl <;> norm_num
  have hden_lo : (31 : ℚ) / 32 ≤ 1 - (ε : ℚ) * ((p : ℚ) ^ (2 * m + 1))⁻¹ := by nlinarith
  have hden_hi : 1 - (ε : ℚ) * ((p : ℚ) ^ (2 * m + 1))⁻¹ ≤ 33 / 32 := by nlinarith
  have hden_pos : (0 : ℚ) < 1 - (ε : ℚ) * ((p : ℚ) ^ (2 * m + 1))⁻¹ := by linarith
  have hnum_lo : (63 / 64 : ℚ) * (1023 / 1024) ≤
      (1 - ((p : ℚ) ^ (2 * m + 2))⁻¹) * (1 - ((p : ℚ) ^ (4 * m + 2))⁻¹) := by
    nlinarith
  have hnum_hi :
      (1 - ((p : ℚ) ^ (2 * m + 2))⁻¹) * (1 - ((p : ℚ) ^ (4 * m + 2))⁻¹) ≤ 1 := by
    nlinarith
  constructor
  · rw [lt_div_iff₀ hden_pos]
    linarith
  · rw [div_lt_iff₀ hden_pos]
    linarith

/-- Explicit `p^{-5}` tail estimate: for every `p ≥ 2`, `m ≥ 2`, and `ε ∈ {-1, 0, 1}`,
`|(katsuradaLocalFactor p (2m + 2) ε : ℝ) - 1| ≤ 8 / (p : ℝ) ^ 5`. -/
theorem abs_katsuradaLocalFactor_sub_one_le {p m : ℕ} (hp : 2 ≤ p) (hm : 2 ≤ m)
    {ε : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) :
    |(katsuradaLocalFactor p (2 * m + 2) ε : ℝ) - 1| ≤ 8 / (p : ℝ) ^ 5 := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  set a : ℝ := ((p : ℝ) ^ (2 * m + 2))⁻¹
  set b : ℝ := ((p : ℝ) ^ (4 * m + 2))⁻¹
  set c : ℝ := ((p : ℝ) ^ (2 * m + 1))⁻¹
  have hval : (katsuradaLocalFactor p (2 * m + 2) ε : ℝ) =
      (1 - a) * (1 - b) / (1 - (ε : ℝ) * c) := by
    dsimp only [katsuradaLocalFactor, a, b, c]
    have e2 : 2 - 2 * ((2 * m + 2 : ℕ) : ℤ) = -((4 * m + 2 : ℕ) : ℤ) := by omega
    have e3 : 1 - ((2 * m + 2 : ℕ) : ℤ) = -((2 * m + 1 : ℕ) : ℤ) := by omega
    rw [e2, e3, zpow_neg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast]
    push_cast
    rfl
  have hc_pos : 0 < c := inv_pos.mpr (pow_pos hp_pos _)
  have ha_pos : 0 < a := inv_pos.mpr (pow_pos hp_pos _)
  have hb_pos : 0 < b := inv_pos.mpr (pow_pos hp_pos _)
  have h5_le : (p : ℝ) ^ 5 ≤ (p : ℝ) ^ (2 * m + 1) := pow_le_pow_right₀ hp1 (by omega)
  have hc_le_p5 : c ≤ 1 / (p : ℝ) ^ 5 := by
    rw [one_div]
    exact inv_anti₀ (pow_pos hp_pos 5) h5_le
  have ha_le_c : a ≤ c :=
    inv_anti₀ (pow_pos hp_pos _) (pow_le_pow_right₀ hp1 (by omega))
  have hb_le_c : b ≤ c :=
    inv_anti₀ (pow_pos hp_pos _) (pow_le_pow_right₀ hp1 (by omega))
  have ha_le1 : a ≤ 1 := by
    have : (1 : ℝ) ≤ (p : ℝ) ^ (2 * m + 2) := one_le_pow₀ hp1
    simpa only [inv_one] using inv_anti₀ zero_lt_one this
  have hab_le_c : a * b ≤ c := by nlinarith
  have hc_le_half : c ≤ 1 / 2 := by
    have h25 : (2 : ℝ) ≤ (p : ℝ) ^ 5 := by
      calc (2 : ℝ) ≤ (2 : ℝ) ^ 5 := by norm_num
        _ ≤ (p : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hpR 5
    have hle : 1 / (p : ℝ) ^ 5 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h25
    linarith
  have hε_abs : |(ε : ℝ)| ≤ 1 := by rcases hε with rfl | rfl | rfl <;> norm_num
  have hden_lo : (1 : ℝ) / 2 ≤ 1 - (ε : ℝ) * c := by
    have hmul : (ε : ℝ) * c ≤ 1 / 2 := by
      have : (ε : ℝ) * c ≤ |(ε : ℝ)| * c := by
        exact mul_le_mul_of_nonneg_right (le_abs_self _) hc_pos.le
      nlinarith
    linarith
  have hden_pos : (0 : ℝ) < 1 - (ε : ℝ) * c := by linarith
  have hsub : (katsuradaLocalFactor p (2 * m + 2) ε : ℝ) - 1 =
      ((ε : ℝ) * c - a - b + a * b) / (1 - (ε : ℝ) * c) := by
    rw [hval, div_sub_one hden_pos.ne']
    ring
  rw [hsub, abs_div, abs_of_pos hden_pos]
  have hnum_le : |(ε : ℝ) * c - a - b + a * b| ≤ 4 * c := by
    calc
      |(ε : ℝ) * c - a - b + a * b|
        ≤ |(ε : ℝ) * c - a - b| + |a * b| := abs_add_le _ _
      _ ≤ |(ε : ℝ) * c - a| + |b| + |a * b| := by linarith [abs_sub ((ε : ℝ) * c - a) b]
      _ ≤ |(ε : ℝ) * c| + |a| + |b| + |a * b| := by linarith [abs_sub ((ε : ℝ) * c) a]
      _ = |(ε : ℝ)| * c + a + b + a * b := by
          rw [abs_mul, abs_of_pos hc_pos, abs_of_pos ha_pos, abs_of_pos hb_pos,
            abs_of_pos (mul_pos ha_pos hb_pos)]
      _ ≤ 1 * c + c + c + c := by nlinarith
      _ = 4 * c := by ring
  rw [div_le_iff₀ hden_pos]
  have h4c : 4 * c ≤ 4 / (p : ℝ) ^ 5 := by
    rw [show (4 : ℝ) / (p : ℝ) ^ 5 = 4 * (1 / (p : ℝ) ^ 5) by ring]
    linarith
  have h8 : 4 / (p : ℝ) ^ 5 ≤ 8 / (p : ℝ) ^ 5 * (1 - (ε : ℝ) * c) := by
    have hdiv_pos : (0 : ℝ) < 1 / (p : ℝ) ^ 5 := by positivity
    rw [show (4 : ℝ) / (p : ℝ) ^ 5 = 4 * (1 / (p : ℝ) ^ 5) by ring,
      show (8 : ℝ) / (p : ℝ) ^ 5 = 8 * (1 / (p : ℝ) ^ 5) by ring]
    nlinarith [hdiv_pos]
  linarith

/-- **Absolute Summability of the Katsurada Euler-Product Tail**:
for every `m ≥ 2` and every sign function `χ : ℕ → ℤ` with values in `{-1, 0, 1}`,
`∑_{p prime} |katsuradaLocalFactor p (2m + 2) (χ p) - 1|` converges absolutely by comparison with
`8 ∑ p^{-5}`. -/
theorem summable_abs_katsuradaLocalFactor_sub_one {m : ℕ} (hm : 2 ≤ m) {χ : ℕ → ℤ}
    (hχ : ∀ p : ℕ, χ p = -1 ∨ χ p = 0 ∨ χ p = 1) :
    Summable (fun p : Nat.Primes ↦ |(katsuradaLocalFactor p.1 (2 * m + 2) (χ p.1) : ℝ) - 1|) := by
  have hp5_nat : Summable (fun n : ℕ ↦ (8 : ℝ) * (1 / (n : ℝ) ^ 5)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 5)).mul_left 8
  have hp5_primes : Summable (fun p : Nat.Primes ↦ (8 : ℝ) / (p.1 : ℝ) ^ 5) := by
    have hcomp := hp5_nat.comp_injective (Subtype.val_injective (p := Nat.Prime))
    refine hcomp.congr fun p ↦ ?_
    simp [div_eq_mul_inv]
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun p ↦ ?_) hp5_primes
  exact abs_katsuradaLocalFactor_sub_one_le p.2.two_le hm (hχ p.1)

/-- **Absolute Convergence and Strict Positivity of the Katsurada Euler Product**:
for every `m ≥ 2` and every sign function `χ : ℕ → ℤ` with values in `{-1, 0, 1}`, the infinite
Euler product `∏'_p katsuradaLocalFactor p (2m + 2) (χ p)` over all primes converges
unconditionally (`Multipliable`) to a strictly positive real number. -/
theorem multipliable_and_pos_katsuradaEulerProduct {m : ℕ} (hm : 2 ≤ m) {χ : ℕ → ℤ}
    (hχ : ∀ p : ℕ, χ p = -1 ∨ χ p = 0 ∨ χ p = 1) :
    Multipliable (fun p : Nat.Primes ↦ (katsuradaLocalFactor p.1 (2 * m + 2) (χ p.1) : ℝ)) ∧
      0 < ∏' p : Nat.Primes, (katsuradaLocalFactor p.1 (2 * m + 2) (χ p.1) : ℝ) := by
  have hsum_abs := summable_abs_katsuradaLocalFactor_sub_one hm hχ
  have hsum : Summable (fun p : Nat.Primes ↦
      (katsuradaLocalFactor p.1 (2 * m + 2) (χ p.1) : ℝ) - 1) :=
    Summable.of_abs hsum_abs
  have hmult : Multipliable (fun p : Nat.Primes ↦
      (katsuradaLocalFactor p.1 (2 * m + 2) (χ p.1) : ℝ)) := by
    have h := Real.multipliable_one_add_of_summable hsum
    simpa only [add_sub_cancel] using h
  have hlog : Summable (fun p : Nat.Primes ↦
      Real.log (katsuradaLocalFactor p.1 (2 * m + 2) (χ p.1) : ℝ)) := by
    have h := Real.summable_log_one_add_of_summable hsum
    simpa only [add_sub_cancel] using h
  have hpos_each : ∀ p : Nat.Primes,
      0 < (katsuradaLocalFactor p.1 (2 * m + 2) (χ p.1) : ℝ) := by
    intro p
    have hlo : (1 : ℚ) / 2 < katsuradaLocalFactor p.1 (2 * m + 2) (χ p.1) :=
      (katsuradaLocalFactor_bounds p.2.two_le hm (hχ p.1)).1
    have hloR : (((1 : ℚ) / 2 : ℚ) : ℝ) < (katsuradaLocalFactor p.1 (2 * m + 2) (χ p.1) : ℝ) :=
      Rat.cast_lt.mpr hlo
    norm_num at hloR
    linarith
  have htprod : 0 < ∏' p : Nat.Primes, (katsuradaLocalFactor p.1 (2 * m + 2) (χ p.1) : ℝ) := by
    rw [← Real.rexp_tsum_eq_tprod hpos_each hlog]
    exact Real.exp_pos _
  exact ⟨hmult, htprod⟩

/-- Specialization of absolute Euler-product convergence and strict positivity to any
half-integral binary form `T ∈ Λ₂⁺` and its Kronecker character `fundamentalQuadChar T`. -/
theorem fundamental_katsuradaEulerProduct_converges (T : HalfIntSym2Pos) {m : ℕ} (hm : 2 ≤ m) :
    Summable (fun p : Nat.Primes ↦
        |(katsuradaLocalFactor p.1 (2 * m + 2) (fundamentalQuadChar T p.1) : ℝ) - 1|) ∧
      Multipliable (fun p : Nat.Primes ↦
        (katsuradaLocalFactor p.1 (2 * m + 2) (fundamentalQuadChar T p.1) : ℝ)) ∧
      0 < ∏' p : Nat.Primes,
        (katsuradaLocalFactor p.1 (2 * m + 2) (fundamentalQuadChar T p.1) : ℝ) := by
  have hχ : ∀ p : ℕ, fundamentalQuadChar T p = -1 ∨ fundamentalQuadChar T p = 0 ∨
      fundamentalQuadChar T p = 1 :=
    fundamentalQuadChar_trichotomy T
  exact ⟨summable_abs_katsuradaLocalFactor_sub_one hm hχ,
    multipliable_and_pos_katsuradaEulerProduct hm hχ⟩

end ArchimedeanEulerProduct

/-! ### 5. Ground Realizations (`disc4 = 4, 3`, `k = 6`, `ℓ = 11`) and Low-Weight Sharpness -/

section GroundRealizationsAndSharpness

/-- Exact Kronecker character table of `diagOne` (`disc4 = 4`, `χ_{-4}`) at
`p ∈ {2, 3, 5, 7, 11}`. -/
theorem fundamentalQuadChar_diagOne_small_primes :
    fundamentalQuadChar HalfIntSym2Pos.diagOne 2 = 0 ∧
      fundamentalQuadChar HalfIntSym2Pos.diagOne 3 = -1 ∧
      fundamentalQuadChar HalfIntSym2Pos.diagOne 5 = 1 ∧
      fundamentalQuadChar HalfIntSym2Pos.diagOne 7 = -1 ∧
      fundamentalQuadChar HalfIntSym2Pos.diagOne 11 = -1 := by
  have hneg4 : ∀ (q : ℕ), Odd q → (2 : ℤ).gcd (q : ℤ) = 1 →
      TauCeti.kroneckerSym (-4) (q : ℤ) = ZMod.χ₄ (q : ZMod 4) := by
    intro q hodd hgcd
    have heq : (-4 : ℤ) = (-1) * 2 ^ 2 := by norm_num
    rw [heq, TauCeti.kroneckerSym_mul_sq (by norm_num) hgcd,
      TauCeti.kroneckerSym_eq_jacobiSym (-1) hodd, jacobiSym.at_neg_one hodd]
  dsimp only [fundamentalQuadChar]
  rw [HalfIntSym2Pos.disc4_diagOne]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change TauCeti.kroneckerSym (-4) 2 = 0
    rw [TauCeti.kroneckerSym_two_right]; decide
  · change TauCeti.kroneckerSym (-4) (3 : ℕ) = -1
    rw [hneg4 3 (by decide) (by decide)]; decide
  · change TauCeti.kroneckerSym (-4) (5 : ℕ) = 1
    rw [hneg4 5 (by decide) (by decide)]; decide
  · change TauCeti.kroneckerSym (-4) (7 : ℕ) = -1
    rw [hneg4 7 (by decide) (by decide)]; decide
  · change TauCeti.kroneckerSym (-4) (11 : ℕ) = -1
    rw [hneg4 11 (by decide) (by decide)]; decide

/-- Exact Kronecker character table of `stdTriangularMat` (`disc4 = 3`, `χ_{-3}`) at
`p ∈ {2, 3, 5, 7, 11}`. -/
theorem fundamentalQuadChar_stdTriangularMat_small_primes :
    fundamentalQuadChar stdTriangularMat 2 = -1 ∧
      fundamentalQuadChar stdTriangularMat 3 = 0 ∧
      fundamentalQuadChar stdTriangularMat 5 = -1 ∧
      fundamentalQuadChar stdTriangularMat 7 = 1 ∧
      fundamentalQuadChar stdTriangularMat 11 = -1 := by
  have hneg3 : ∀ n : ℤ, TauCeti.kroneckerSym (-3) n = jacobiSym n 3 := fun n ↦ by
    simpa using TauCeti.kroneckerSym_eq_jacobiSym_natAbs (D := -3) (by decide) n
  have hjac_neg1 : jacobiSym (-1) 3 = -1 := by
    rw [jacobiSym.at_neg_one (by decide)]; decide
  dsimp only [fundamentalQuadChar]
  rw [disc4_stdTriangularMat]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change TauCeti.kroneckerSym (-3) 2 = -1
    rw [TauCeti.kroneckerSym_two_right]; decide
  · change TauCeti.kroneckerSym (-3) 3 = 0
    rw [hneg3, jacobiSym.mod_left]; norm_num [jacobiSym.zero_left]
  · change TauCeti.kroneckerSym (-3) 5 = -1
    rw [hneg3, jacobiSym.mod_left 5 3,
      show (5 : ℤ) % ((3 : ℕ) : ℤ) = (-1 : ℤ) % ((3 : ℕ) : ℤ) by decide,
      ← jacobiSym.mod_left (-1) 3, hjac_neg1]
  · change TauCeti.kroneckerSym (-3) 7 = 1
    rw [hneg3, jacobiSym.mod_left 7 3, show (7 : ℤ) % ((3 : ℕ) : ℤ) = 1 by decide,
      jacobiSym.one_left]
  · change TauCeti.kroneckerSym (-3) 11 = -1
    rw [hneg3, jacobiSym.mod_left 11 3,
      show (11 : ℤ) % ((3 : ℕ) : ℤ) = (-1 : ℤ) % ((3 : ℕ) : ℤ) by decide,
      ← jacobiSym.mod_left (-1) 3, hjac_neg1]

/-- **Concrete Ground Realization for `T₀ = diag(1, 1)` (`disc4 = 4`) at `m = 2` (`k = 6`),
`ℓ = 11`, and `p ∈ {2, 3, 5, 7, 11}`**: exact rational evaluations of `katsuradaLocalSiegelSeries`
and exact `ℤ_[11]`-unit realization at `p = ℓ = 11`. -/
theorem ground_realization_diagOne_weight6_ell11 :
    let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    katsuradaLocalSiegelSeries 2 6 HalfIntSym2Pos.diagOne = 64449 / 65536 ∧
      katsuradaLocalSiegelSeries 3 6 HalfIntSym2Pos.diagOne = 176176 / 177147 ∧
      katsuradaLocalSiegelSeries 5 6 HalfIntSym2Pos.diagOne = 48840624 / 48828125 ∧
      katsuradaLocalSiegelSeries 7 6 HalfIntSym2Pos.diagOne = 1977192288 / 1977326743 ∧
      katsuradaLocalSiegelSeries 11 6 HalfIntSym2Pos.diagOne = 285309738000 / 285311670611 ∧
      IsUnit (katsuradaPadicUnitFactor 11 6 (by norm_num)
        (fundamentalQuadChar HalfIntSym2Pos.diagOne 11)
        (Or.inl fundamentalQuadChar_diagOne_small_primes.2.2.2.2)) := by
  let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hχ := fundamentalQuadChar_diagOne_small_primes
  have hf := fun p ↦ (katsuradaSiegelPoly_fundamental isFundamentalPosDef_diagOne p 6).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf 2, hχ.1]; norm_num [katsuradaLocalFactor]
  · rw [hf 3, hχ.2.1]; norm_num [katsuradaLocalFactor]
  · rw [hf 5, hχ.2.2.1]; norm_num [katsuradaLocalFactor]
  · rw [hf 7, hχ.2.2.2.1]; norm_num [katsuradaLocalFactor]
  · rw [hf 11, hχ.2.2.2.2]; norm_num [katsuradaLocalFactor]
  · exact (isUnit_katsuradaPadicUnitFactor (ℓ := 11) (k := 6) (by norm_num)
      (Or.inl hχ.2.2.2.2)).1

/-- **Concrete Ground Realization for `T₀ = ((1, 1/2), (1/2, 1))` (`disc4 = 3`) at `m = 2`
(`k = 6`), `ℓ = 11`, and `p ∈ {2, 3, 5, 7, 11}`**: exact rational evaluations and exact
`ℤ_[11]`-unit realization at `p = ℓ = 11`. -/
theorem ground_realization_stdTriangularMat_weight6_ell11 :
    let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    katsuradaLocalSiegelSeries 2 6 stdTriangularMat = 1953 / 2048 ∧
      katsuradaLocalSiegelSeries 3 6 stdTriangularMat = 42986944 / 43046721 ∧
      katsuradaLocalSiegelSeries 5 6 stdTriangularMat = 48809376 / 48828125 ∧
      katsuradaLocalSiegelSeries 7 6 stdTriangularMat = 1977427584 / 1977326743 ∧
      katsuradaLocalSiegelSeries 11 6 stdTriangularMat = 285309738000 / 285311670611 ∧
      IsUnit (katsuradaPadicUnitFactor 11 6 (by norm_num)
        (fundamentalQuadChar stdTriangularMat 11)
        (Or.inl fundamentalQuadChar_stdTriangularMat_small_primes.2.2.2.2)) := by
  let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hχ := fundamentalQuadChar_stdTriangularMat_small_primes
  have hf := fun p ↦ (katsuradaSiegelPoly_fundamental isFundamentalPosDef_stdTriangularMat p 6).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf 2, hχ.1]; norm_num [katsuradaLocalFactor]
  · rw [hf 3, hχ.2.1]; norm_num [katsuradaLocalFactor]
  · rw [hf 5, hχ.2.2.1]; norm_num [katsuradaLocalFactor]
  · rw [hf 7, hχ.2.2.2.1]; norm_num [katsuradaLocalFactor]
  · rw [hf 11, hχ.2.2.2.2]; norm_num [katsuradaLocalFactor]
  · exact (isUnit_katsuradaPadicUnitFactor (ℓ := 11) (k := 6) (by norm_num)
      (Or.inl hχ.2.2.2.2)).1

/-- **Sharpness at Low / Singular Weights (`k = 1` and `k = 2`)**:
1. At weight `k = 1`, the Euler factor `1 - p^{2 - 2k} = 1 - p^0 = 1 - 1 = 0` vanishes identically
   for every `p ≥ 1`, collapsing `katsuradaLocalFactor p 1 ε = 0` and `katsuradaClearedNum p 1 = 0`.
2. At singular weight `k = 2`, the genus-$2$ Siegel--Weil convergence factor `1 - p^{2 - k} = 0`
   vanishes identically (`1 - 1 = 0`), and for every split prime `p ≥ 3` (`ε = 1`),
   `katsuradaLocalFactor p 2 1 - 1 = (p^2 - p - 1) / p^3 ≥ 1 / (2 p)`, breaking the regular-weight
   `O(p^{-5})` Euler-product convergence estimate. -/
theorem sharpness_low_singular_weight {p : ℕ} (hp : 3 ≤ p) (ε : ℤ) :
    (1 - (p : ℚ) ^ (2 - 2 * (1 : ℤ)) = 0) ∧
      katsuradaLocalFactor p 1 ε = 0 ∧
      katsuradaClearedNum p 1 = 0 ∧
      (1 - (p : ℚ) ^ (2 - (2 : ℤ)) = 0) ∧
      (1 : ℚ) / (2 * (p : ℚ)) ≤ katsuradaLocalFactor p 2 1 - 1 := by
  have hpQ : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp0 : (p : ℚ) ≠ 0 := by linarith
  have h1 : 1 - (p : ℚ) ^ (2 - 2 * (1 : ℤ)) = 0 := by norm_num
  have hk1 : katsuradaLocalFactor p 1 ε = 0 := by
    dsimp only [katsuradaLocalFactor]
    rw [show (2 : ℤ) - 2 * ((1 : ℕ) : ℤ) = 0 by norm_num, zpow_zero, sub_self, mul_zero, zero_div]
  have hnum1 : katsuradaClearedNum p 1 = 0 := by
    simp [katsuradaClearedNum]
  have h2 : 1 - (p : ℚ) ^ (2 - (2 : ℤ)) = 0 := by norm_num
  have hk2 : (1 : ℚ) / (2 * (p : ℚ)) ≤ katsuradaLocalFactor p 2 1 - 1 := by
    have hcl := katsuradaLocalFactor_eq_cleared (p := p) (k := 2) (by omega) (by norm_num) 1
    have hcl' : katsuradaLocalFactor p 2 1 =
        ((p : ℚ) ^ 2 - 1) * ((p : ℚ) ^ 2 - 1) / ((p : ℚ) ^ 3 * ((p : ℚ) - 1)) := by
      rw [hcl]
      dsimp only [katsuradaClearedNum, katsuradaClearedDen]
      norm_num
    have hpm1 : (p : ℚ) - 1 ≠ 0 := by linarith
    have hid : katsuradaLocalFactor p 2 1 - 1 =
        ((p : ℚ) ^ 2 - (p : ℚ) - 1) / (p : ℚ) ^ 3 := by
      rw [hcl']
      field_simp [hp0, hpm1]
      ring
    rw [hid, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact ⟨h1, hk1, hnum1, h2, hk2⟩

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelKatsuradaSeries

end
