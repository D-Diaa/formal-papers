/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.QuasiSelfDual

import PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import Mathlib.RingTheory.FractionalIdeal.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.ModuleCovolume
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# Quadratic Euler-Product Factorization, Deleted $L$-Values, and Totally Positive Coset Sums

Let $E / F$ be a quadratic extension ($[E : F] = 2$) of number fields with quadratic splitting
character $\chi_{E/F}$ (`cmPrimeChar`, `cmIdealChar`, `cmIdealWeight`). Building on
`QuasiSelfDual`, Hecke's analytic continuation of the Dedekind zeta function
(`HeckeIntegral`), the Euler-product restriction theory of
`TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict`, and Minkowski's convex-body
theorem (`Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody`), following H. Braun
(*Ann. of Math.* (2) **42** (1941), 831–868), G. Shimura (*Euler Products and Eisenstein Series*,
CBMS **93**, AMS, 1997, §17), and W. T. Gan, J. P. Hanke, and J.-K. Yu (*Publ. Math. Inst. Hautes
Études Sci.* **93** (2001), 149–196), this module establishes under standard Lean axioms (`0`
megatheorems):

1. **Quadratic Dedekind zeta Euler-product factorization**:
   `dedekindZeta_eq_mul_LSeries_cmIdealWeight` proves
   $\zeta_E(s) = \zeta_F(s) \cdot L(s, \chi_{E/F})$ on
   $\{s \in \mathbb{C} \mid 1 < \mathrm{Re}(s)\}$ in arbitrary universes `F E : Type*` by comparing
   local Euler factors across ramified, inert, and split primes of $\mathcal{O}_F$.
2. **Evaluation of `cmUnitaryLFunc` and bad-modulus deleted series**:
   `cmUnitaryLFunc_even_of_one_lt_re`, `cmUnitaryLFunc_odd_of_one_lt_re`, and
   `tsum_cmIdealChar_pow_primeTo_badModulus_eq` evaluate the $S_0$-deleted ideal series
   $\sum_{(I, S_0) = 1} \chi_{E/F}(I)^n \mathrm{N}(I)^{-n}$ for $n \ge 2$ in closed form.
3. **Bad-modulus Chinese Remainder cosets and totally positive coset product-disc Riemann sums**:
   `isPrimeTo_badModulusFinset_of_sub_one_mem`, `exists_coset_badModulusIdeal_mul_of_isPrimeTo`,
   `posCosetProductDisc`, `finite_posCosetProductDisc`,
   `tendsto_sum_posCosetProductDisc_div_pow`, and
   `exists_sum_posCosetProductDisc_div_pow_le` establish the archimedean Riemann-sum
   asymptotic and uniform Minkowski inverse-multiplier majorant for totally positive ideal cosets
   in a totally real number field $F$.

## Main declarations

* `norm_cmIdealWeight_le_one`
* `dedekindZeta_eq_mul_LSeries_cmIdealWeight`
* `cmUnitaryLFunc_even_of_one_lt_re`
* `cmUnitaryLFunc_odd_of_one_lt_re`
* `tsum_cmIdealChar_pow_primeTo_badModulus_eq`
* `isPrimeTo_badModulusFinset_of_sub_one_mem`
* `exists_coset_badModulusIdeal_mul_of_isPrimeTo`
* `posCosetProductDisc`
* `finite_posCosetProductDisc`
* `tendsto_sum_posCosetProductDisc_div_pow`
* `exists_sum_posCosetProductDisc_div_pow_le`

-/

public section

noncomputable section

open PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass
open Bornology Complex Filter Finset IsDedekindDomain MeasureTheory NumberField
  NumberField.InfinitePlace NumberField.mixedEmbedding UnitaryShimura PaperLib.UnitaryShimura
  AdicLatticeGluing
  GenusInvariance AdicHermitianGenus HermitianWittHasse LevelGenusMass QuasiSelfDual
open scoped ENNReal NNReal NumberField Pointwise Topology nonZeroDivisors AdicLatticeGluing
  GenusInvariance AdicHermitianGenus HermitianWittHasse LevelGenusMass QuasiSelfDual

namespace PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.QuadraticEulerZeta
/-! ### 2. Evaluation of `cmUnitaryLFunc` and Bad-Modulus Deleted Series -/

section DeletedBadModulusLValue

private theorem meromorphic_dedekindZetaMulSubOne_qez (K : Type*) [Field K] [NumberField K] :
    Meromorphic (NumberField.Hecke.dedekindZetaMulSubOne K) := fun z ↦ by
  have hev : ∀ a : ℂ, ∀ᶠ w in 𝓝[≠] z, w ≠ a := fun a ↦
    if hza : z = a then hza ▸ self_mem_nhdsWithin else nhdsWithin_le_nhds (isOpen_ne.mem_nhds hza)
  have heq : NumberField.Hecke.dedekindZetaMulSubOne K =ᶠ[𝓝[≠] z]
      fun w ↦ (w - 1) * NumberField.Hecke.dedekindZetaCont K w := by
    filter_upwards [hev 0, hev 1] with w hw0 hw1
    exact NumberField.Hecke.dedekindZetaMulSubOne_eq_mul hw0 hw1
  rw [MeromorphicAt.meromorphicAt_congr heq]
  exact ((analyticAt_id.sub analyticAt_const).meromorphicAt).mul
    (NumberField.Hecke.meromorphic_dedekindZetaCont z)

/-- On `{s : ℂ | 1 < s.re}` with `Even k`, `cmUnitaryLFunc F E k s = dedekindZeta F s`. -/
theorem cmUnitaryLFunc_even_of_one_lt_re (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] {k : ℕ} (hk : Even k) {s : ℂ} (hs : 1 < s.re) :
    cmUnitaryLFunc F E k s = dedekindZeta F s := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  rw [cmUnitaryLFunc_even F E hk, NumberField.Hecke.dedekindZetaC_eq_dedekindZetaCont hs0 hs1,
    NumberField.Hecke.dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hs]

/-- On `{s : ℂ | 1 < s.re}` with `Odd k`, `cmUnitaryLFunc F E k s` equals the `LSeries` of
`cmIdealWeight F E`. -/
theorem cmUnitaryLFunc_odd_of_one_lt_re (F E : Type*) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {k : ℕ} (hk : Odd k) {s : ℂ} (hs : 1 < s.re) :
    cmUnitaryLFunc F E k s =
      LSeries (TauCeti.normCoeff F (cmIdealWeight F E).toIdealArithmeticFunction) s := by
  rw [cmUnitaryLFunc_odd F E hk]
  let g : ℂ → ℂ := fun z ↦
    NumberField.Hecke.dedekindZetaMulSubOne E z / NumberField.Hecke.dedekindZetaMulSubOne F z
  have hg_mero : Meromorphic g := fun z ↦
    (meromorphic_dedekindZetaMulSubOne_qez E z).div (meromorphic_dedekindZetaMulSubOne_qez F z)
  have hg_eqOn : Set.EqOn g (fun z ↦ dedekindZeta E z / dedekindZeta F z) {z : ℂ | 1 < z.re} :=
    fun z hz ↦ by
      have hz0 : z ≠ 0 := fun h ↦ by
        simp [h] at hz
        linarith
      have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
      dsimp only [g]
      rw [NumberField.Hecke.dedekindZetaMulSubOne_eq_mul hz0 hz1,
        NumberField.Hecke.dedekindZetaMulSubOne_eq_mul hz0 hz1,
        mul_div_mul_left _ _ (sub_ne_zero.mpr hz1),
        NumberField.Hecke.dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz,
        NumberField.Hecke.dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz]
  have hg_ana : AnalyticOnNhd ℂ g {z : ℂ | 1 < z.re} := fun z hz ↦ by
    have hz_pos : 0 < z.re := zero_lt_one.trans hz
    have hz0 : z ≠ 0 := fun h ↦ by
      simp [h] at hz
      linarith
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    refine (NumberField.Hecke.analyticOnNhd_dedekindZetaMulSubOne z hz_pos).div
      (NumberField.Hecke.analyticOnNhd_dedekindZetaMulSubOne z hz_pos) ?_
    rw [NumberField.Hecke.dedekindZetaMulSubOne_eq_mul hz0 hz1,
      NumberField.Hecke.dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz]
    exact mul_ne_zero (sub_ne_zero.mpr hz1) (TauCeti.dedekindZeta_ne_zero_of_one_lt_re hz)
  rw [TauCeti.meromorphicContinuation_apply hg_mero hg_ana hg_eqOn (hg_ana s hs), hg_eqOn hs]
  dsimp only
  rw [dedekindZeta_eq_mul_LSeries_cmIdealWeight F E hs,
    mul_div_cancel_left₀ _ (TauCeti.dedekindZeta_ne_zero_of_one_lt_re hs)]

private theorem cmIdealChar_pow_even_of_isPrimeTo_ramified {F E : Type*}
    [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {n : ℕ} (hn : Even n) {I : Ideal (𝓞 F)}
    (hI : Ideal.IsPrimeTo I (TauCeti.NumberField.ramifiedSupport F E)) :
    (cmIdealChar F E I : ℂ) ^ n = 1 := by
  obtain ⟨r, rfl⟩ := hn
  refine hI.induction_on ?_ fun 𝔭 J h𝔭 _ ih ↦ ?_
  · rw [← Ideal.one_eq_top, map_one, Int.cast_one, one_pow]
  · rw [map_mul, Int.cast_mul, mul_pow, ih, mul_one, cmIdealChar_asIdeal,
      show r + r = 2 * r by ring, pow_mul]
    rcases unramified_prime_inert_or_split F E 𝔭 h𝔭 with hin | hsp
    · rw [cmPrimeChar_of_inert hin]
      norm_num
    · rw [cmPrimeChar_of_split hsp]
      norm_num

private theorem cmIdealChar_pow_odd_eq_cmIdealWeight {F E : Type*}
    [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {n : ℕ} (hn : Odd n) (I : Ideal (𝓞 F)) :
    (cmIdealChar F E I : ℂ) ^ n = cmIdealWeight F E I := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => rw [cmIdealWeight_apply, map_zero, Int.cast_zero, zero_pow hn0]
  | h₂ x hx =>
    rw [Ideal.isUnit_iff.mp hx, ← Ideal.one_eq_top, map_one, map_one, Int.cast_one, one_pow]
  | h₃ a p _ hp ih =>
    let 𝔭 : HeightOneSpectrum (𝓞 F) := ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
    have hp_eq : p = 𝔭.asIdeal := rfl
    rw [hp_eq, map_mul, map_mul, Int.cast_mul, mul_pow, ih, cmIdealWeight_apply,
      cmIdealChar_asIdeal, cmIdealWeight_apply, cmIdealChar_asIdeal]
    congr 1
    obtain ⟨hlo, hhi⟩ := abs_le.mp (abs_cmPrimeChar_le_one F E 𝔭)
    rcases (by omega :
      cmPrimeChar F E 𝔭 = -1 ∨ cmPrimeChar F E 𝔭 = 0 ∨ cmPrimeChar F E 𝔭 = 1) with h1 | h0 | h1
    · rw [h1, Int.cast_neg, Int.cast_one, hn.neg_one_pow]
    · rw [h0, Int.cast_zero, zero_pow hn0]
    · rw [h1, Int.cast_one, one_pow]

/-- **Deleted Bad-Modulus $L$-Value Evaluation**: for any quadratic extension `E / F` of number
fields, integer `2 ≤ n`, and finite prime set `T`, the `badModulusFinset`-deleted series
`∑' I, χ_{E/F}(I)^n / N(I)^n` equals `cmUnitaryLFunc F E n n` multiplied by the finite Euler
product over `badModulusFinset F E T`. -/
theorem tsum_cmIdealChar_pow_primeTo_badModulus_eq
    (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {n : ℕ} (hn2 : 2 ≤ n) (T : Finset (HeightOneSpectrum (𝓞 F))) :
    (∑' I : {I : (Ideal (𝓞 F))⁰ // Ideal.IsPrimeTo I.1 (badModulusFinset F E T)},
        (cmIdealChar F E I.1 : ℂ) ^ n / (Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℂ) ^ n) =
      cmUnitaryLFunc F E n n *
        ∏ 𝔭 ∈ badModulusFinset F E T,
          if Even n then 1 - (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-(n : ℂ))
          else 1 - (cmPrimeChar F E 𝔭 : ℂ) * (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-(n : ℂ)) := by
  classical
  set S₀ : Finset (HeightOneSpectrum (𝓞 F)) := badModulusFinset F E T
  have hn_re : 1 < (n : ℂ).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast hn2
  have hsub : (TauCeti.NumberField.ramifiedSupport F E : Set (HeightOneSpectrum (𝓞 F))) ⊆
      (S₀ : Set (HeightOneSpectrum (𝓞 F))) := fun 𝔭 h𝔭 ↦ by
    rw [Finset.mem_coe, mem_badModulusFinset]
    exact Or.inl (Or.inl h𝔭)
  change (∑' I : ↑{I : (Ideal (𝓞 F))⁰ | Ideal.IsPrimeTo I.1 (S₀ : Set (HeightOneSpectrum (𝓞 F)))},
      (cmIdealChar F E I.1 : ℂ) ^ n / (Ideal.absNorm (I.1 : Ideal (𝓞 F)) : ℂ) ^ n) = _
  rw [tsum_subtype {I : (Ideal (𝓞 F))⁰ | Ideal.IsPrimeTo I.1 (S₀ : Set (HeightOneSpectrum (𝓞 F)))}
    (fun I : (Ideal (𝓞 F))⁰ ↦
      (cmIdealChar F E I : ℂ) ^ n / (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ^ n)]
  rcases Nat.even_or_odd n with hev | hodd
  · have hterm : (Set.indicator
        {I : (Ideal (𝓞 F))⁰ | Ideal.IsPrimeTo I.1 (S₀ : Set (HeightOneSpectrum (𝓞 F)))}
        (fun I : (Ideal (𝓞 F))⁰ ↦
          (cmIdealChar F E I : ℂ) ^ n / (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ^ n)) =
      TauCeti.idealTerm F (TauCeti.MultiplicativeIdealWeight.ofBadPrimes
        (S₀ : Set (HeightOneSpectrum (𝓞 F))) S₀.finite_toSet).toIdealArithmeticFunction (n : ℂ) :=
      funext fun I ↦ by
        rw [TauCeti.idealTerm_def,
          TauCeti.MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
          TauCeti.MultiplicativeIdealWeight.ofBadPrimes_apply, Complex.cpow_natCast]
        by_cases hI : Ideal.IsPrimeTo I.1 (S₀ : Set (HeightOneSpectrum (𝓞 F)))
        · rw [Set.indicator_of_mem hI, ite_eq_left hI,
            cmIdealChar_pow_even_of_isPrimeTo_ramified hev (hI.mono hsub)]
        · rw [Set.indicator_of_notMem hI, ite_eq_right hI, zero_div]
    have hsum_bad : Summable (TauCeti.idealTerm F
        (TauCeti.MultiplicativeIdealWeight.ofBadPrimes (S₀ : Set (HeightOneSpectrum (𝓞 F)))
          S₀.finite_toSet).toIdealArithmeticFunction (n : ℂ)) :=
      TauCeti.summable_idealTerm_of_bounded_of_one_lt_re (C := 1)
        (fun I ↦ by
          rw [TauCeti.MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
            TauCeti.MultiplicativeIdealWeight.ofBadPrimes_apply]
          split_ifs
          all_goals simp) hn_re
    rw [hterm, ← TauCeti.LSeries_normCoeff F hsum_bad, TauCeti.LSeries_ofBadPrimes S₀ hn_re,
      cmUnitaryLFunc_even_of_one_lt_re F E hev hn_re]
    congr 1
    exact Finset.prod_congr rfl fun 𝔭 _ ↦ (ite_eq_left hev).symm
  · have hnot_ev : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
    have hterm : (Set.indicator
        {I : (Ideal (𝓞 F))⁰ | Ideal.IsPrimeTo I.1 (S₀ : Set (HeightOneSpectrum (𝓞 F)))}
        (fun I : (Ideal (𝓞 F))⁰ ↦
          (cmIdealChar F E I : ℂ) ^ n / (Ideal.absNorm (I : Ideal (𝓞 F)) : ℂ) ^ n)) =
      TauCeti.idealTerm F ((cmIdealWeight F E).restrictAway
        (S₀ : Set (HeightOneSpectrum (𝓞 F))) S₀.finite_toSet).toIdealArithmeticFunction (n : ℂ) :=
      funext fun I ↦ by
        rw [TauCeti.idealTerm_def,
          TauCeti.MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
          TauCeti.MultiplicativeIdealWeight.restrictAway_apply, Complex.cpow_natCast]
        by_cases hI : Ideal.IsPrimeTo I.1 (S₀ : Set (HeightOneSpectrum (𝓞 F)))
        · rw [Set.indicator_of_mem hI, ite_eq_left hI,
            cmIdealChar_pow_odd_eq_cmIdealWeight (F := F) (E := E) hodd (I : Ideal (𝓞 F))]
        · rw [Set.indicator_of_notMem hI, ite_eq_right hI, zero_div]
    have hsum_w := summable_idealTerm_cmIdealWeight F E hn_re
    have hsum_res : Summable (TauCeti.idealTerm F
        ((cmIdealWeight F E).restrictAway (S₀ : Set (HeightOneSpectrum (𝓞 F)))
          S₀.finite_toSet).toIdealArithmeticFunction (n : ℂ)) :=
      TauCeti.summable_idealTerm_of_bounded_of_one_lt_re (C := 1)
        (fun I ↦ by
          rw [TauCeti.MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
            TauCeti.MultiplicativeIdealWeight.restrictAway_apply]
          split_ifs
          · exact norm_cmIdealWeight_le_one F E I.1
          · simp) hn_re
    rw [hterm, ← TauCeti.LSeries_normCoeff F hsum_res,
      (cmIdealWeight F E).LSeries_restrictAway S₀ hsum_w,
      cmUnitaryLFunc_odd_of_one_lt_re F E hodd hn_re]
    congr 1
    refine Finset.prod_congr rfl fun 𝔭 _ ↦ ?_
    rw [ite_eq_right hnot_ev, cmIdealWeight_apply, cmIdealChar_asIdeal, div_eq_mul_inv,
      ← Complex.cpow_neg]

end DeletedBadModulusLValue

/-! ### 3. Bad-Modulus Ideal Cosets and Totally Positive Coset Product-Disc Sums -/

section TotallyPositiveCosetProductDisc

/-- Every nonzero ideal `I` of `𝓞 F` containing an element `t` with `t - 1 ∈ badModulusIdeal F E T`
is prime to `badModulusFinset F E T`. -/
theorem isPrimeTo_badModulusFinset_of_sub_one_mem {F E : Type*}
    [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {T : Finset (HeightOneSpectrum (𝓞 F))} {t : 𝓞 F}
    (ht : t - 1 ∈ badModulusIdeal F E T) (I : (Ideal (𝓞 F))⁰)
    (htI : t ∈ (I : Ideal (𝓞 F))) :
    Ideal.IsPrimeTo (I : Ideal (𝓞 F)) (badModulusFinset F E T) := by
  refine Ideal.isPrimeTo_iff.mpr
    ⟨(Ideal.zero_eq_bot (R := 𝓞 F)) ▸ mem_nonZeroDivisors_iff_ne_zero.mp I.2,
      fun 𝔭 h𝔭 hdvd ↦ 𝔭.isPrime.ne_top ?_⟩
  have h1 : (1 : 𝓞 F) ∈ 𝔭.asIdeal := by
    simpa only [sub_sub_cancel] using 𝔭.asIdeal.sub_mem ((Ideal.dvd_iff_le.mp hdvd) htI)
      (badModulusIdeal_le_of_mem h𝔭 ht)
  exact Ideal.eq_top_of_isUnit_mem 𝔭.asIdeal h1 isUnit_one

/-- Chinese Remainder coset representation: for any ideal `I` prime to `badModulusFinset F E T`,
there exists `t₀ ∈ I` such that `t - 1 ∈ badModulusIdeal F E T ∧ t ∈ I` holds if and only if
`t - t₀ ∈ badModulusIdeal F E T * I`. -/
theorem exists_coset_badModulusIdeal_mul_of_isPrimeTo {F E : Type*}
    [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {T : Finset (HeightOneSpectrum (𝓞 F))} {I : Ideal (𝓞 F)}
    (hI : Ideal.IsPrimeTo I (badModulusFinset F E T)) :
    ∃ t₀ ∈ I, ∀ t : 𝓞 F,
      (t - 1 ∈ badModulusIdeal F E T ∧ t ∈ I) ↔ t - t₀ ∈ badModulusIdeal F E T * I := by
  have hcop : IsCoprime (badModulusIdeal F E T) I := by
    rw [badModulusIdeal_def]
    refine IsCoprime.prod_left fun 𝔭 h𝔭 ↦ Ideal.isCoprime_iff_sup_eq.mpr ?_
    have hnot_le : ¬ I ≤ 𝔭.asIdeal := mt Ideal.dvd_iff_le.mpr (hI.not_dvd h𝔭)
    exact 𝔭.isMaximal.out.2 (𝔭.asIdeal ⊔ I)
      (lt_of_le_of_ne le_sup_left fun h ↦ hnot_le (le_sup_right.trans h.symm.le))
  obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.mp hcop
  refine ⟨b, hb, fun t ↦ ?_⟩
  rw [Ideal.mul_eq_inf_of_isCoprime hcop, Submodule.mem_inf]
  have hb_mod : b - 1 ∈ badModulusIdeal F E T :=
    (show b - 1 = -a by linear_combination hab) ▸ (badModulusIdeal F E T).neg_mem ha
  exact ⟨fun ⟨ht1, htI⟩ ↦ ⟨(show t - b = (t - 1) - (b - 1) by ring) ▸
      (badModulusIdeal F E T).sub_mem ht1 hb_mod, I.sub_mem htI hb⟩,
    fun ⟨htM, htI⟩ ↦ ⟨(show t - 1 = (t - b) + (b - 1) by ring) ▸
      (badModulusIdeal F E T).add_mem htM hb_mod,
      (show t = (t - b) + b by ring) ▸ I.add_mem htI hb⟩⟩

/-- Totally positive algebraic integers `t : 𝓞 F` in the ideal coset `t₀ + J` bounded by `m²` at
every infinite place of `F`. -/
@[expose]
def posCosetProductDisc (F : Type*) [Field F]
    (J : Ideal (𝓞 F)) (t₀ : 𝓞 F) (m : ℕ) : Set (𝓞 F) :=
  {t : 𝓞 F | t - t₀ ∈ J ∧
    IsTotallyPositive (algebraMap (𝓞 F) F t) ∧
    ∀ w : InfinitePlace F, w (algebraMap (𝓞 F) F t) ≤ (m : ℝ) ^ 2}

/-- Definitional unfolding of `posCosetProductDisc`. -/
theorem posCosetProductDisc_def (F : Type*) [Field F]
    (J : Ideal (𝓞 F)) (t₀ : 𝓞 F) (m : ℕ) :
    posCosetProductDisc F J t₀ m =
      {t : 𝓞 F | t - t₀ ∈ J ∧
        IsTotallyPositive (algebraMap (𝓞 F) F t) ∧
        ∀ w : InfinitePlace F, w (algebraMap (𝓞 F) F t) ≤ (m : ℝ) ^ 2} := by rfl

/-- Membership in `posCosetProductDisc F J t₀ m`. -/
@[scoped simp]
theorem mem_posCosetProductDisc {F : Type*} [Field F]
    {J : Ideal (𝓞 F)} {t₀ : 𝓞 F} {m : ℕ} {t : 𝓞 F} :
    t ∈ posCosetProductDisc F J t₀ m ↔
      t - t₀ ∈ J ∧
        IsTotallyPositive (algebraMap (𝓞 F) F t) ∧
        ∀ w : InfinitePlace F, w (algebraMap (𝓞 F) F t) ≤ (m : ℝ) ^ 2 := by rfl

/-- For every `m : ℕ`, `posCosetProductDisc F J t₀ m` is finite in a totally real number
field `F`. -/
theorem finite_posCosetProductDisc (F : Type*) [Field F] [NumberField F] [IsTotallyReal F]
    (J : Ideal (𝓞 F)) (t₀ : 𝓞 F) (m : ℕ) :
    (posCosetProductDisc F J t₀ m).Finite := by
  refine (NumberField.finite_ringOfIntegers_of_forall_realEmbedding_abs_le
    (K := F) ((m : ℝ) ^ 2)).subset fun t ht σ ↦ ?_
  let φ : F →+* ℂ := Complex.ofRealHom.comp σ
  have hφ : ComplexEmbedding.IsReal φ := ComplexEmbedding.isReal_iff.mpr (by ext y
                                                                             simp [φ])
  have hw := ht.2.2 (InfinitePlace.mk φ)
  have hnorm := InfinitePlace.norm_embedding_eq (InfinitePlace.mk φ) (algebraMap (𝓞 F) F t)
  rw [embedding_mk_eq_of_isReal hφ] at hnorm
  simpa [φ, Complex.norm_real] using hnorm.symm.trans_le hw

private theorem finsum_set_eq_sum_toFinset_qez {α β : Type*} [AddCommMonoid β]
    {S : Set α} (hS : S.Finite) (f : α → β) :
    (∑ᶠ x : S, f x.1) = ∑ x ∈ hS.toFinset, f x := by
  have : Fintype S := hS.fintype
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ hS.mem_toFinset.mpr x.2)
    (fun x₁ _ x₂ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, hS.mem_toFinset.mp hy⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private theorem tsum_set_eq_sum_toFinset_qez {α : Type*} {S : Set α} (hS : S.Finite) (f : α → ℝ) :
    (∑' x : S, f x.1) = ∑ x ∈ hS.toFinset, f x := by
  have : Fintype S := hS.fintype
  rw [tsum_fintype]
  exact Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ hS.mem_toFinset.mpr x.2)
    (fun x₁ _ x₂ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, hS.mem_toFinset.mp hy⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private def uncurryContinuousLinearEquiv_qez (α β γ : Type*) [Fintype α] [Fintype β]
    [NormedAddCommGroup γ] [NormedSpace ℝ γ] [FiniteDimensional ℝ γ] :
    ((α × β) → γ) ≃L[ℝ] (α → β → γ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun f i j ↦ f (i, j)
      invFun := fun g p ↦ g p.1 p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private theorem measurePreserving_uncurry_pi_qez (α β γ : Type*) [Fintype α] [Fintype β]
    [NormedAddCommGroup γ] [NormedSpace ℝ γ] [FiniteDimensional ℝ γ]
    [MeasureSpace γ] [SigmaFinite (volume : Measure γ)] :
    MeasurePreserving (uncurryContinuousLinearEquiv_qez α β γ) volume volume := by
  let e : ((α × β) → γ) ≃ᵐ (α → β → γ) :=
    MeasurableEquiv.mk
      (Equiv.mk (fun f i j ↦ f (i, j)) (fun g p ↦ g p.1 p.2) (fun _ ↦ rfl) (fun _ ↦ rfl))
      (Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ measurable_pi_apply (i, j))
      (Measurable.of_eval fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
  suffices hsymm : MeasurePreserving e.symm volume volume by
    convert hsymm.symm using 1
    rfl
  refine ⟨e.symm.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : e.symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i : α ↦ Set.univ.pi (fun j : β ↦ s (i, j))) := by
    ext g
    simp [e, Prod.forall]
  rw [hpre, MeasureTheory.volume_pi, Measure.pi_pi]
  simp_rw [MeasureTheory.volume_pi, Measure.pi_pi]
  exact (Fintype.prod_prod_type fun p ↦ volume (s p)).symm

private theorem absNorm_span_eq_prod_of_isTotallyPositive_qez {F : Type*}
    [Field F] [NumberField F] [IsTotallyReal F] {t : 𝓞 F}
    (htp : IsTotallyPositive (algebraMap (𝓞 F) F t)) :
    t ≠ 0 ∧
      (∀ w : InfinitePlace F,
        embedding_of_isReal (IsTotallyReal.isReal w) (algebraMap (𝓞 F) F t) =
          w (algebraMap (𝓞 F) F t) ∧ 0 < w (algebraMap (𝓞 F) F t)) ∧
      (Ideal.absNorm (Ideal.span {t}) : ℝ) =
        ∏ w : InfinitePlace F, w (algebraMap (𝓞 F) F t) := by
  have ht_ne : t ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at htp
    exact not_isTotallyPositive_zero htp
  have hw_all : ∀ w : InfinitePlace F,
      embedding_of_isReal (IsTotallyReal.isReal w) (algebraMap (𝓞 F) F t) =
        w (algebraMap (𝓞 F) F t) ∧ 0 < w (algebraMap (𝓞 F) F t) := fun w ↦ by
    have hp := isTotallyPositive_iff.mp htp w (IsTotallyReal.isReal w)
    have hn := norm_embedding_of_isReal (IsTotallyReal.isReal w) (algebraMap (𝓞 F) F t)
    rw [Real.norm_of_nonneg hp.le] at hn
    exact ⟨hn, hn ▸ hp⟩
  refine ⟨ht_ne, hw_all, ?_⟩
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, ← Rat.cast_intCast,
    Algebra.coe_norm_int, RingOfIntegers.coe_eq_algebraMap, ← Rat.cast_abs,
    ← InfinitePlace.prod_eq_abs_norm]
  exact Finset.prod_congr rfl fun w _ ↦ by rw [IsTotallyReal.mult_eq w, pow_one]

private def realCanonicalEmbedding_qez (F : Type*) [Field F] [NumberField F] [IsTotallyReal F] :
    𝓞 F →+ (InfinitePlace F → ℝ) where
  toFun x w := embedding_of_isReal (IsTotallyReal.isReal w) (algebraMap (𝓞 F) F x)
  map_zero' := by
    ext w
    simp
  map_add' x y := by
    ext w
    simp

private theorem realCanonicalEmbedding_injective_qez (F : Type*)
    [Field F] [NumberField F] [IsTotallyReal F] :
    Function.Injective (realCanonicalEmbedding_qez F) := fun x y h ↦ by
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact IsFractionRing.injective (𝓞 F) F
    ((embedding_of_isReal (IsTotallyReal.isReal w₀)).injective (congrFun h w₀))

private theorem exists_ideal_zLattice_totallyReal_qez (F : Type*)
    [Field F] [NumberField F] [IsTotallyReal F] {J_id : Ideal (𝓞 F)} (hJ_ne : J_id ≠ ⊥) :
    ∃ LJ : Submodule ℤ (InfinitePlace F → ℝ),
      ∃ (_ : DiscreteTopology LJ) (_ : IsZLattice ℝ LJ),
        (∀ z : InfinitePlace F → ℝ, z ∈ LJ ↔ ∃ x ∈ J_id, realCanonicalEmbedding_qez F x = z) ∧
        ZLattice.covolume LJ =
          (Ideal.absNorm J_id : ℝ) * Real.sqrt ((NumberField.discr F).natAbs : ℝ) := by
  classical
  have : IsEmpty {w : InfinitePlace F // IsComplex w} :=
    ⟨fun ⟨w, hw⟩ ↦ not_isReal_iff_isComplex.mpr hw (IsTotallyReal.isReal w)⟩
  let eRealF : {w : InfinitePlace F // IsReal w} ≃ InfinitePlace F :=
    Equiv.subtypeUnivEquiv IsTotallyReal.isReal
  let ι := {k : ℕ // k = 0}
  let i0 : ι := ⟨0, rfl⟩
  let _ : Unique ι := ⟨⟨i0⟩, fun ⟨k, hk⟩ ↦ Subtype.ext hk⟩
  let _ : Fintype ι := Fintype.ofSubsingleton i0
  let eFin1MixedF : (ι → mixedSpace F) ≃L[ℝ] (InfinitePlace F → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun y w ↦ (y i0).1 (eRealF.symm w)
        invFun := fun g _ ↦ (fun wr ↦ g (eRealF wr), isEmptyElim)
        left_inv := fun y ↦ by
          ext1 i
          rw [Subsingleton.elim i i0]
          exact Prod.ext (funext fun wr ↦ by simp) (funext fun wc ↦ isEmptyElim wc)
        right_inv := fun g ↦ by
          ext w
          simp
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have heFin1_symm_mp : MeasurePreserving eFin1MixedF.symm volume volume := by
    let eCoordF : (InfinitePlace F → ℝ) ≃ᵐ mixedSpace F :=
      (MeasurableEquiv.piCongrLeft (fun _ : InfinitePlace F ↦ ℝ) eRealF).symm.trans
        { toFun := fun r ↦ (r, isEmptyElim)
          invFun := Prod.fst
          left_inv := fun _ ↦ rfl
          right_inv := fun p ↦ Prod.ext rfl (funext fun wc ↦ isEmptyElim wc)
          measurable_toFun := measurable_id.prodMk measurable_const
          measurable_invFun := measurable_fst }
    have hf1 : MeasurePreserving
        (fun p : ({w : InfinitePlace F // IsReal w} → ℝ) ×
            ({w : InfinitePlace F // IsComplex w} → ℂ) ↦ p.1) volume volume := by
      refine ⟨continuous_fst.measurable, Measure.ext fun A hA ↦ ?_⟩
      rw [Measure.map_apply continuous_fst.measurable hA, ← Set.prod_univ,
        Measure.volume_eq_prod, Measure.prod_prod]
      simp [MeasureTheory.volume_pi]
    have heCF_symm : MeasurePreserving eCoordF.symm volume volume :=
      (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) eRealF).comp hf1
    let eU1 := uncurryContinuousLinearEquiv_qez ι (InfinitePlace F) ℝ
    let eUnique : (InfinitePlace F → ℝ) ≃ᵐ (ι → InfinitePlace F → ℝ) :=
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ)
        (Equiv.uniqueProd (InfinitePlace F) ι).symm).trans eU1.toHomeomorph.toMeasurableEquiv
    have heU_mp : MeasurePreserving eUnique volume volume :=
      (measurePreserving_uncurry_pi_qez ι (InfinitePlace F) ℝ).comp
        (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ)
          (Equiv.uniqueProd (InfinitePlace F) ι).symm)
    let eAll : (InfinitePlace F → ℝ) ≃ᵐ (ι → mixedSpace F) :=
      eUnique.trans (MeasurableEquiv.piCongrRight fun _ : ι ↦ eCoordF)
    have heAll_mp : MeasurePreserving eAll volume volume :=
      (MeasureTheory.volume_preserving_pi fun _ : ι ↦ heCF_symm.symm).comp heU_mp
    have heFin1_eq :
        (eFin1MixedF.symm : (InfinitePlace F → ℝ) → (ι → mixedSpace F)) = eAll := by
      ext1 g
      ext1 i
      rw [Subsingleton.elim i i0]
      exact Prod.ext (funext fun _ ↦ rfl) (funext fun wc ↦ isEmptyElim wc)
    rw [heFin1_eq]
    exact heAll_mp
  let ΛJ : Submodule (𝓞 F) (ι → F) :=
    { carrier := {x | x i0 ∈ IsLocalization.coeSubmodule F J_id}
      zero_mem' := Submodule.zero_mem (IsLocalization.coeSubmodule F J_id)
      add_mem' := fun hx hy ↦ Submodule.add_mem (IsLocalization.coeSubmodule F J_id) hx hy
      smul_mem' := fun c _ hx ↦ Submodule.smul_mem (IsLocalization.coeSubmodule F J_id) c hx }
  have hΛJ_mem : ∀ x : ι → F, x ∈ ΛJ ↔
      ∀ i : ι, (Pi.basisFun F ι).repr x i ∈ IsLocalization.coeSubmodule F J_id :=
    fun x ↦ ⟨fun hx i ↦ by
      rw [Subsingleton.elim i i0]
      exact hx, fun h ↦ h i0⟩
  have hΛJ_fg : ΛJ.FG := by
    have : Module.Finite (𝓞 F) J_id := Module.Finite.of_fg J_id.fg_of_isNoetherianRing
    let fJ : J_id →ₗ[𝓞 F] (ι → F) :=
      { toFun := fun x _ ↦ algebraMap (𝓞 F) F x.1
        map_add' := fun x y ↦ by
          ext i
          simp
        map_smul' := fun c x ↦ by
          ext i
          simp [Algebra.smul_def] }
    have hmap : Submodule.map fJ ⊤ = ΛJ := by
      ext x
      simp only [Submodule.mem_map, Submodule.mem_top, true_and]
      exact ⟨fun ⟨a, ha⟩ ↦ by
        rw [← ha]
        exact ⟨a.1, a.2, rfl⟩,
        fun ⟨a, ha, hax⟩ ↦ ⟨⟨a, ha⟩, funext fun i ↦ by
          rw [Subsingleton.elim i i0]
          exact hax⟩⟩
    rw [← hmap]
    exact Module.Finite.fg_top.map fJ
  have hΛJ_span : Submodule.span F (ΛJ : Set (ι → F)) = ⊤ := by
    obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ_ne
    have haF : algebraMap (𝓞 F) F a ≠ 0 :=
      fun h ↦ ha_ne (IsFractionRing.injective (𝓞 F) F (h.trans (map_zero _).symm))
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hx_eq : x = (x i0 * (algebraMap (𝓞 F) F a)⁻¹) • fun _ : ι ↦ algebraMap (𝓞 F) F a := by
      ext i
      rw [Subsingleton.elim i i0]
      simp [mul_assoc, inv_mul_cancel₀ haF]
    rw [hx_eq]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ((IsLocalization.mem_coeSubmodule F J_id).mpr ⟨a, ha_mem, rfl⟩))
  have : DiscreteTopology ΛJ.mixedImage := Submodule.discreteTopology_mixedImage_iff.mpr hΛJ_fg
  have : IsZLattice ℝ ΛJ.mixedImage := Submodule.isZLattice_mixedImage hΛJ_span
  let LJ := ZLattice.comap ℝ ΛJ.mixedImage eFin1MixedF.symm.toLinearMap
  refine ⟨LJ, inferInstance, inferInstance, fun z ↦ ?_, ?_⟩
  · rw [show (z ∈ LJ) = (eFin1MixedF.symm z ∈ ΛJ.mixedImage) from rfl, Submodule.mem_mixedImage]
    constructor
    · rintro ⟨u, hu, huz⟩
      obtain ⟨x, hx, hxu⟩ := (IsLocalization.mem_coeSubmodule F J_id).mp hu
      refine ⟨x, hx, funext fun w ↦ ?_⟩
      have h0 := congrArg (fun m : mixedSpace F ↦ m.1 (eRealF.symm w)) (congrFun huz i0)
      change (mixedEmbedding F (u i0)).1 (eRealF.symm w) =
        (eFin1MixedF.symm z i0).1 (eRealF.symm w) at h0
      rw [← hxu, mixedEmbedding_apply_isReal] at h0
      simpa [eFin1MixedF, eRealF, realCanonicalEmbedding_qez] using h0
    · rintro ⟨x, hx, rfl⟩
      refine ⟨fun _ ↦ algebraMap (𝓞 F) F x,
        (IsLocalization.mem_coeSubmodule F J_id).mpr ⟨x, hx, rfl⟩, ?_⟩
      ext1 i
      rw [Subsingleton.elim i i0]
      refine Prod.ext (funext fun wr ↦ ?_) (funext fun wc ↦ isEmptyElim wc)
      change (mixedEmbedding F (algebraMap (𝓞 F) F x)).1 wr = _
      rw [mixedEmbedding_apply_isReal]
      rfl
  · rw [ZLattice.covolume_comap ΛJ.mixedImage volume volume heFin1_symm_mp,
      Submodule.covolume_mixedImage_of_pseudoBasis (Pi.basisFun F ι)
        (fun _ ↦ hJ_ne) hΛJ_mem]
    have hdet1 : (Matrix.of ⇑(Pi.basisFun F ι)).det = 1 := by
      rw [Matrix.det_unique]
      simp
    rw [hdet1, map_one, Rat.cast_one, abs_one, one_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_unique, pow_one, pow_one, mixedEmbedding.covolume_integerLattice F,
      IsTotallyReal.nrComplexPlaces_eq_zero F, pow_zero, one_mul, Nat.cast_natAbs, Int.cast_abs]

private theorem exists_small_inv_multiplier_qez (F : Type*) [Field F] [NumberField F] :
    ∃ C_M : ℝ, 0 < C_M ∧ ∀ J : (Ideal (𝓞 F))⁰,
      ∃ a : F, a ≠ 0 ∧ (∀ x ∈ (J : Ideal (𝓞 F)), ∃ q : 𝓞 F, algebraMap (𝓞 F) F q =
        algebraMap (𝓞 F) F x * a) ∧
        ∀ w : InfinitePlace F,
          w a ≤ C_M * (Ideal.absNorm (J : Ideal (𝓞 F)) : ℝ) ^
            (-(1 : ℝ) / (Module.finrank ℚ F : ℝ)) := by
  classical
  let d : ℕ := Module.finrank ℚ F
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  let V_F : ℝ := (volume (ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis F)) *
    (2 : ℝ≥0∞) ^ (Module.finrank ℝ (mixedSpace F))).toReal
  let C_M : ℝ := (V_F + 1) ^ (1 / (d : ℝ))
  have hCM_pos : 0 < C_M := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨C_M, hCM_pos, fun J ↦ ?_⟩
  have hJ_ne : (J : Ideal (𝓞 F)) ≠ ⊥ :=
    (Ideal.zero_eq_bot (R := 𝓞 F)) ▸ mem_nonZeroDivisors_iff_ne_zero.mp J.2
  let I_frac : FractionalIdeal (𝓞 F)⁰ F := (J : Ideal (𝓞 F))
  have hI0 : I_frac ≠ 0 := FractionalIdeal.coeIdeal_eq_zero.not.mpr hJ_ne
  let I_inv : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 I_frac⁻¹ (inv_ne_zero hI0)
  have hNJ_pos : (0 : ℝ) < Ideal.absNorm (J : Ideal (𝓞 F)) :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J)
  let r : ℝ := C_M * (Ideal.absNorm (J : Ideal (𝓞 F)) : ℝ) ^ (-(1 : ℝ) / (d : ℝ))
  have hr_nn : 0 ≤ r := by positivity
  let r_nn : ℝ≥0 := ⟨r, hr_nn⟩
  let f : InfinitePlace F → ℝ≥0 := fun _ ↦ r_nn
  have hlt : minkowskiBound F I_inv < volume (convexBodyLT F f) := by
    rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis, mul_assoc,
      convexBodyLT_volume]
    have hnorm_inv : (FractionalIdeal.absNorm I_inv.1 : ℝ) =
        (Ideal.absNorm (J : Ideal (𝓞 F)) : ℝ)⁻¹ := by
      change (FractionalIdeal.absNorm I_frac⁻¹ : ℝ) = _
      rw [map_inv₀, FractionalIdeal.coeIdeal_absNorm, Rat.cast_inv, Rat.cast_natCast]
    have hfin_ne : volume (ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis F)) *
        (2 : ℝ≥0∞) ^ (Module.finrank ℝ (mixedSpace F)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
        (ENNReal.pow_lt_top ENNReal.ofNat_lt_top).ne
    rw [hnorm_inv, ← ENNReal.ofReal_toReal hfin_ne,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hNJ_pos.le)]
    have hprod_f : ((∏ w : InfinitePlace F, f w ^ mult w : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal ((V_F + 1) * (Ideal.absNorm (J : Ideal (𝓞 F)) : ℝ)⁻¹) := by
      have h1 : (∏ w : InfinitePlace F, f w ^ mult w) = r_nn ^ d := by
        dsimp only [f]
        rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq]
      rw [h1, ENNReal.coe_pow, ENNReal.coe_nnreal_eq r_nn, show (r_nn : ℝ) = r from rfl,
        ← ENNReal.ofReal_pow hr_nn, mul_pow]
      congr 1
      have hc1 : C_M ^ d = V_F + 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hd_pos.ne',
          Real.rpow_one]
      have hc2 : ((Ideal.absNorm (J : Ideal (𝓞 F)) : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) ^ d =
          (Ideal.absNorm (J : Ideal (𝓞 F)) : ℝ)⁻¹ := by
        have hexp : (-(1 : ℝ) / (d : ℝ)) * (d : ℝ) = -1 := by
          have := hd_pos.ne'
          field_simp
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNJ_pos.le, hexp, Real.rpow_neg_one]
      rw [hc1, hc2]
    rw [hprod_f]
    calc ENNReal.ofReal ((Ideal.absNorm (J : Ideal (𝓞 F)) : ℝ)⁻¹ * V_F)
        < ENNReal.ofReal ((V_F + 1) * (Ideal.absNorm (J : Ideal (𝓞 F)) : ℝ)⁻¹) :=
          ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by nlinarith [inv_pos.mpr hNJ_pos])
      _ = 1 * ENNReal.ofReal ((V_F + 1) * (Ideal.absNorm (J : Ideal (𝓞 F)) : ℝ)⁻¹) :=
          (one_mul _).symm
      _ ≤ (convexBodyLTFactor F : ℝ≥0∞) *
            ENNReal.ofReal ((V_F + 1) * (Ideal.absNorm (J : Ideal (𝓞 F)) : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast one_le_convexBodyLTFactor F) (by positivity)
  obtain ⟨a, ha_mem, ha_ne, ha_lt⟩ := exists_ne_zero_mem_ideal_lt F I_inv hlt
  refine ⟨a, ha_ne, fun x hx ↦ ?_, fun w ↦ (ha_lt w).le⟩
  have hxa : algebraMap (𝓞 F) F x * a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hmul : I_frac * I_frac⁻¹ = 1 := mul_inv_cancel₀ hI0
    rw [← hmul]
    exact FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_coeIdeal (S := (𝓞 F)⁰)).mpr
      ⟨x, hx, rfl⟩) ha_mem
  obtain ⟨q, hq⟩ := (FractionalIdeal.mem_one_iff _).mp hxa
  exact ⟨q, hq⟩

private theorem tendsto_shifted_riemann_pow_prod_qez {ι : Type*} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {q : ℕ} (hq : 1 ≤ q) (y₀ : ι → ℝ) :
    let sBox : Set (ι → ℝ) := Set.univ.pi fun _ : ι ↦ Set.Ioc (0 : ℝ) 1
    let G : (ι → ℝ) → ℝ := fun z ↦ ∏ i : ι, (max 0 (z i)) ^ q
    Tendsto
      (fun k : ℕ ↦
        (∑' y : ↑((sBox - (k : ℝ)⁻¹ • ({y₀} : Set (ι → ℝ))) ∩ (k : ℝ)⁻¹ • (L : Set (ι → ℝ))),
          G ((y : ι → ℝ) + (k : ℝ)⁻¹ • y₀)) / (k : ℝ) ^ Fintype.card ι)
      atTop
      (𝓝 (((((q + 1 : ℕ) : ℝ) ^ Fintype.card ι)⁻¹) / ZLattice.covolume L)) := by
  classical
  intro sBox G
  have hq0 : q ≠ 0 := by omega
  let bL : Module.Basis ι ℤ L := IsZLattice.basis L
  let eL : (ι → ℝ) ≃L[ℝ] (ι → ℝ) := (bL.ofZLatticeBasis ℝ L).equivFun.symm.toContinuousLinearEquiv
  let eLm : (ι → ℝ) ≃ᵐ (ι → ℝ) := eL.toHomeomorph.toMeasurableEquiv
  let L_std : Submodule ℤ (ι → ℝ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))
  have hdet_eL : |LinearMap.det eL.toLinearMap| = ZLattice.covolume L := by
    change |LinearMap.det ((bL.ofZLatticeBasis ℝ L).equivFun.symm : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))| = _
    rw [← LinearEquiv.coe_det, LinearEquiv.det_symm, map_inv, Units.val_inv_eq_inv_val, abs_inv,
      ← ZLattice.covolume_eq_det_inv L bL]
  have hcov_pos : 0 < ZLattice.covolume L := ZLattice.covolume_pos L volume
  have hdet_ne : LinearMap.det eL.toLinearMap ≠ 0 := by
    rw [← abs_ne_zero, hdet_eL]
    exact hcov_pos.ne'
  have hmap_vol : Measure.map eL volume = ENNReal.ofReal (ZLattice.covolume L)⁻¹ • volume := by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply eL.continuous.measurable hA]
    change volume (eL.toLinearMap ⁻¹' A) = _
    rw [Measure.addHaar_preimage_linearMap volume hdet_ne, abs_inv, hdet_eL, _root_.smul_apply,
      smul_eq_mul]
  have hL_mem : ∀ u : ι → ℝ, u ∈ L_std ↔ eL u ∈ L := fun u ↦ by
    rw [← bL.ofZLatticeBasis_span ℝ L, (Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ u,
      (bL.ofZLatticeBasis ℝ L).mem_span_iff_repr_mem ℤ (eL u)]
    refine forall_congr' fun i ↦ ?_
    have heq : (bL.ofZLatticeBasis ℝ L).repr (eL u) i = u i :=
      congrFun ((bL.ofZLatticeBasis ℝ L).equivFun.apply_symm_apply u) i
    rw [heq]
    rfl
  have hG_cont : Continuous G := by fun_prop
  have hbox_lim : ∀ {a b : ℝ}, a < b → ∀ (c : ℝ),
      let Iab : Set (ι → ℝ) := Set.univ.pi fun _ : ι ↦ Set.Ioc a b
      Tendsto
        (fun k : ℕ ↦
          (∑' u : ↑((eL ⁻¹' Iab) ∩ (k : ℝ)⁻¹ • (L_std : Set (ι → ℝ))), (G (eL u) + c)) /
            (k : ℝ) ^ Fintype.card ι)
        atTop
        (𝓝 ((ZLattice.covolume L)⁻¹ *
          ((∫ x in Set.Ioc a b, (max 0 x) ^ q) ^ Fintype.card ι +
            c * (b - a) ^ Fintype.card ι))) := by
    intro a b hab c Iab
    let Ioo_s : Set (ι → ℝ) := Set.univ.pi fun _ : ι ↦ Set.Ioo a b
    let Icc_s : Set (ι → ℝ) := Set.univ.pi fun _ : ι ↦ Set.Icc a b
    have hsub1 : Ioo_s ⊆ Iab := Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Ioc_self
    have hsub2 : Iab ⊆ Icc_s := Set.pi_mono fun _ _ ↦ Set.Ioc_subset_Icc_self
    have hvol_oo : volume Ioo_s = ENNReal.ofReal (b - a) ^ Fintype.card ι := by
      rw [MeasureTheory.volume_pi, Measure.pi_pi, Real.volume_Ioo, Finset.prod_const,
        Finset.card_univ]
    have hvol_cc : volume Icc_s = ENNReal.ofReal (b - a) ^ Fintype.card ι := by
      rw [MeasureTheory.volume_pi, Measure.pi_pi, Real.volume_Icc, Finset.prod_const,
        Finset.card_univ]
    have hfr_Iab : volume (frontier Iab) = 0 := by
      have hopen : IsOpen Ioo_s := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
      have hclosed : IsClosed Icc_s := isClosed_set_pi fun _ _ ↦ isClosed_Icc
      have hsub_fr : frontier Iab ⊆ Icc_s \ Ioo_s :=
        Set.sdiff_subset_sdiff (closure_minimal hsub2 hclosed) (interior_maximal hsub1 hopen)
      have hfin_cc : volume Icc_s ≠ ⊤ :=
        hvol_cc ▸ (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
      exact measure_mono_null hsub_fr (by
        rw [measure_sdiff (hsub1.trans hsub2) hopen.nullMeasurableSet
          (ne_top_of_le_ne_top hfin_cc (measure_mono (hsub1.trans hsub2))),
          hvol_cc, hvol_oo, tsub_self])
    have hSab_bdd : IsBounded (eL ⁻¹' Iab) := by
      rw [(eL.image_symm_eq_preimage Iab).symm]
      have hb : IsBounded Iab := IsBounded.pi fun _ ↦ Metric.isBounded_Ioc _ _
      rw [← NormedSpace.isVonNBounded_iff ℝ] at hb ⊢
      exact hb.image (eL.symm : (ι → ℝ) →L[ℝ] (ι → ℝ))
    have hSab_meas : MeasurableSet (eL ⁻¹' Iab) :=
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).preimage eL.continuous.measurable
    have hSab_fr : volume (frontier (eL ⁻¹' Iab)) = 0 := by
      change volume (frontier (eL.toHomeomorph ⁻¹' Iab)) = 0
      rw [← eL.toHomeomorph.preimage_frontier]
      change volume (eL.toLinearMap ⁻¹' frontier Iab) = 0
      rw [Measure.addHaar_preimage_linearMap volume hdet_ne, hfr_Iab, mul_zero]
    have ht := tendsto_tsum_div_pow_atTop_integral (eL ⁻¹' Iab) (fun u ↦ G (eL u) + c)
      (by fun_prop) hSab_bdd hSab_meas hSab_fr
    suffices hint_eq : (∫ u in eL ⁻¹' Iab, (G (eL u) + c)) =
        (ZLattice.covolume L)⁻¹ * ((∫ x in Set.Ioc a b, (max 0 x) ^ q) ^ Fintype.card ι +
          c * (b - a) ^ Fintype.card ι) by rwa [hint_eq] at ht
    have hIab_meas : MeasurableSet Iab := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
    have hind : Set.indicator (eL ⁻¹' Iab) (fun u ↦ G (eL u) + c) =
        fun u ↦ Set.indicator Iab (fun z ↦ G z + c) (eLm u) := by
      ext u
      dsimp [eLm, Set.indicator]
      rfl
    rw [← integral_indicator hSab_meas, hind,
      ← integral_map_equiv eLm (Set.indicator Iab fun z ↦ G z + c)]
    have hmap_eq : Measure.map eLm volume = Measure.map eL volume := rfl
    rw [hmap_eq, hmap_vol, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hcov_pos.le), smul_eq_mul, integral_indicator hIab_meas]
    congr 1
    have hG_int : IntegrableOn G Iab volume :=
      (hG_cont.continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set hsub2
    have hc_int : IntegrableOn (fun _ : ι → ℝ ↦ c) Iab volume := by
      rw [integrableOn_const_iff]
      right
      exact lt_of_le_of_lt (measure_mono hsub2)
        (hvol_cc ▸ ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    rw [integral_add hG_int hc_int, setIntegral_const, smul_eq_mul, mul_comm _ c]
    have hvol_Iab : volume.real Iab = (b - a) ^ Fintype.card ι := by
      rw [measureReal_def, MeasureTheory.volume_pi, Measure.pi_pi, Real.volume_Ioc,
        Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow (sub_pos.mpr hab).le,
        ENNReal.toReal_ofReal (pow_nonneg (sub_pos.mpr hab).le _)]
    rw [hvol_Iab]
    congr 1
    have hprod_ind : Set.indicator Iab G =
        fun z : ι → ℝ ↦ ∏ i : ι, Set.indicator (Set.Ioc a b) (fun x ↦ (max 0 x) ^ q) (z i) := by
      ext z
      by_cases hz : z ∈ Iab
      · rw [Set.indicator_of_mem hz]
        exact Finset.prod_congr rfl fun i _ ↦
          (Set.indicator_of_mem (hz i (Set.mem_univ i)) (fun x ↦ (max 0 x) ^ q)).symm
      · rw [Set.indicator_of_notMem hz]
        symm
        obtain ⟨i₀, -, hi₀⟩ : ∃ i ∈ Set.univ, z i ∉ Set.Ioc a b := by
          by_contra! hall
          exact hz hall
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
    rw [← integral_indicator hIab_meas, hprod_ind,
      MeasureTheory.integral_fintype_prod_volume_eq_prod, Finset.prod_const, Finset.card_univ]
    congr 1
    exact integral_indicator measurableSet_Ioc
  set L_val : ℝ := (((q + 1 : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ / ZLattice.covolume L
  rw [Metric.tendsto_atTop]
  intro η hη
  have h1d_lo : ∀ {ε : ℝ}, 0 < ε → ε < 1 / 4 →
      ∫ x in Set.Ioc ε (1 - ε), (max 0 x) ^ q =
        ((1 - ε) ^ (q + 1) - ε ^ (q + 1)) / ((q : ℝ) + 1) := fun {ε} hε1 hε2 ↦ by
    have hcongr : Set.EqOn (fun x : ℝ ↦ (max 0 x) ^ q) (fun x ↦ x ^ q) (Set.Ioc ε (1 - ε)) :=
      fun x hx ↦ by
        dsimp only
        rw [max_eq_right (hε1.trans hx.1).le]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le (by linarith), integral_pow]
  have h1d_hi : ∀ {ε : ℝ}, 0 < ε →
      ∫ x in Set.Ioc (-ε) (1 + ε), (max 0 x) ^ q =
        (1 + ε) ^ (q + 1) / ((q : ℝ) + 1) := fun {ε} hε1 ↦ by
    have hunion : Set.Ioc (-ε) (1 + ε) = Set.Ioc (-ε) 0 ∪ Set.Ioc 0 (1 + ε) :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
    have hdisj : Disjoint (Set.Ioc (-ε) 0) (Set.Ioc 0 (1 + ε)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ lt_irrefl x (hx1.2.trans_lt hx2.1)
    have hcont1d : Continuous (fun x : ℝ ↦ (max 0 x) ^ q) := by fun_prop
    have hint1 : IntegrableOn (fun x : ℝ ↦ (max 0 x) ^ q) (Set.Ioc (-ε) 0) volume :=
      (hcont1d.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have hint2 : IntegrableOn (fun x : ℝ ↦ (max 0 x) ^ q) (Set.Ioc 0 (1 + ε)) volume :=
      (hcont1d.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint1 hint2]
    have hz1 : ∫ x in Set.Ioc (-ε) 0, (max 0 x) ^ q = 0 := by
      have hc0 : Set.EqOn (fun x : ℝ ↦ (max 0 x) ^ q) 0 (Set.Ioc (-ε) 0) := fun x hx ↦ by
        dsimp only
        rw [max_eq_left hx.2, zero_pow hq0]
        rfl
      rw [setIntegral_congr_fun measurableSet_Ioc hc0]
      simp
    have hz2 : ∫ x in Set.Ioc 0 (1 + ε), (max 0 x) ^ q = (1 + ε) ^ (q + 1) / ((q : ℝ) + 1) := by
      have hc2 : Set.EqOn (fun x : ℝ ↦ (max 0 x) ^ q) (fun x ↦ x ^ q) (Set.Ioc 0 (1 + ε)) :=
        fun x hx ↦ by
          dsimp only
          rw [max_eq_right hx.1.le]
      rw [setIntegral_congr_fun measurableSet_Ioc hc2,
        ← intervalIntegral.integral_of_le (by linarith), integral_pow, zero_pow (by omega),
        sub_zero]
    rw [hz1, hz2, zero_add]
  let f_lo : ℝ → ℝ := fun t ↦ (ZLattice.covolume L)⁻¹ *
    ((((1 - t) ^ (q + 1) - t ^ (q + 1)) / ((q : ℝ) + 1)) ^ Fintype.card ι -
      t * (1 - 2 * t) ^ Fintype.card ι)
  let f_hi : ℝ → ℝ := fun t ↦ (ZLattice.covolume L)⁻¹ *
    (((1 + t) ^ (q + 1) / ((q : ℝ) + 1)) ^ Fintype.card ι +
      t * (1 + 2 * t) ^ Fintype.card ι)
  have hflo_cont : Continuous f_lo := by fun_prop
  have hfhi_cont : Continuous f_hi := by fun_prop
  have hq_cast : (q : ℝ) + 1 = (q + 1 : ℕ) := by
    push_cast
    rfl
  have hflo_0 : f_lo 0 = L_val := by
    simp only [f_lo, L_val, sub_zero, one_pow, zero_pow (by omega : q + 1 ≠ 0), zero_mul]
    rw [hq_cast, one_div, inv_pow, div_eq_mul_inv, mul_comm]
  have hfhi_0 : f_hi 0 = L_val := by
    simp only [f_hi, L_val, add_zero, one_pow, zero_mul]
    rw [hq_cast, one_div, inv_pow, div_eq_mul_inv, mul_comm]
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.mp hflo_cont.continuousAt (η / 2) (half_pos hη)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.continuousAt_iff.mp hfhi_cont.continuousAt (η / 2) (half_pos hη)
  let ε : ℝ := min (1 / 8) (min (δ₁ / 2) (δ₂ / 2))
  have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
  have hε_lt8 : ε < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hflo_close : |f_lo ε - L_val| < η / 2 := by
    have hd : dist ε 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁_pos)
    simpa [Real.dist_eq, hflo_0] using hδ₁ hd
  have hfhi_close : |f_hi ε - L_val| < η / 2 := by
    have hd : dist ε 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₂_pos)
    simpa [Real.dist_eq, hfhi_0] using hδ₂ hd
  let K_box : Set (ι → ℝ) := Set.univ.pi fun _ : ι ↦ Set.Icc (-1 : ℝ) 2
  have hK_uc : UniformContinuousOn G K_box :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).uniformContinuousOn_of_continuous hG_cont.continuousOn
  obtain ⟨δ_u, hδu_pos, hδu⟩ := Metric.uniformContinuousOn_iff.mp hK_uc ε hε_pos
  have ht_lo := hbox_lim (a := ε) (b := 1 - ε) (by linarith) (-ε)
  have ht_hi := hbox_lim (a := -ε) (b := 1 + ε) (by linarith) ε
  rw [h1d_lo hε_pos hε_lt8, show (1 - ε) - ε = 1 - 2 * ε by ring,
    show (-ε) * (1 - 2 * ε) ^ Fintype.card ι = -(ε * (1 - 2 * ε) ^ Fintype.card ι) by ring,
    ← sub_eq_add_neg] at ht_lo
  rw [h1d_hi hε_pos, show (1 + ε) - (-ε) = 1 + 2 * ε by ring] at ht_hi
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ht_lo) (η / 2) (half_pos hη)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp ht_hi) (η / 2) (half_pos hη)
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (‖y₀‖ / min ε δ_u)
  refine ⟨max (max (max N₁ N₂) N₃) 1, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hkN₁ : N₁ ≤ k :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hk
  have hkN₂ : N₂ ≤ k :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hk
  have hkN₃ : N₃ ≤ k := ((le_max_right _ _).trans (le_max_left _ _)).trans hk
  have hshift_lt : ‖(k : ℝ)⁻¹ • y₀‖ < min ε δ_u := by
    rw [_root_.norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le), inv_mul_eq_div]
    have hgt : ‖y₀‖ / min ε δ_u < (k : ℝ) := hN₃.trans_le (by exact_mod_cast hkN₃)
    rwa [div_lt_iff₀ (lt_min hε_pos hδu_pos), mul_comm, ← div_lt_iff₀ hk_pos] at hgt
  have hshift_ε : ‖(k : ℝ)⁻¹ • y₀‖ < ε := hshift_lt.trans_le (min_le_left _ _)
  have hshift_δu : ‖(k : ℝ)⁻¹ • y₀‖ < δ_u := hshift_lt.trans_le (min_le_right _ _)
  let S_mid : Set (ι → ℝ) := (eL ⁻¹' (sBox - (k : ℝ)⁻¹ • ({y₀} : Set (ι → ℝ)))) ∩
    (k : ℝ)⁻¹ • (L_std : Set (ι → ℝ))
  let S_lo : Set (ι → ℝ) := (eL ⁻¹' (Set.univ.pi fun _ : ι ↦ Set.Ioc ε (1 - ε))) ∩
    (k : ℝ)⁻¹ • (L_std : Set (ι → ℝ))
  let S_hi : Set (ι → ℝ) := (eL ⁻¹' (Set.univ.pi fun _ : ι ↦ Set.Ioc (-ε) (1 + ε))) ∩
    (k : ℝ)⁻¹ • (L_std : Set (ι → ℝ))
  have hcoord_shift : ∀ i : ι, |((k : ℝ)⁻¹ • y₀) i| < ε := fun i ↦
    (Real.norm_eq_abs _ ▸ norm_le_pi_norm ((k : ℝ)⁻¹ • y₀) i).trans_lt hshift_ε
  have hsub_lo : S_lo ⊆ S_mid := fun u ⟨hu1, hu2⟩ ↦ by
    refine ⟨?_, hu2⟩
    refine ⟨eL u + (k : ℝ)⁻¹ • y₀, fun i _ ↦ ?_, (k : ℝ)⁻¹ • y₀, ⟨y₀, rfl, rfl⟩,
      add_sub_cancel_right _ _⟩
    have hi : ε < eL u i ∧ eL u i ≤ 1 - ε := hu1 i (Set.mem_univ i)
    have hs_i := abs_lt.mp (hcoord_shift i)
    change 0 < eL u i + ((k : ℝ)⁻¹ • y₀) i ∧ eL u i + ((k : ℝ)⁻¹ • y₀) i ≤ 1
    exact ⟨by linarith [hi.1, hs_i.1], by linarith [hi.2, hs_i.2]⟩
  have hsub_hi : S_mid ⊆ S_hi := fun u ⟨hu1, hu2⟩ ↦ by
    refine ⟨?_, hu2⟩
    obtain ⟨z, hz, y', hy', hzy⟩ := hu1
    obtain ⟨w', hw', rfl⟩ := Set.mem_smul_set.mp hy'
    rw [Set.mem_singleton_iff.mp hw'] at hzy
    intro i _
    have hi : 0 < z i ∧ z i ≤ 1 := hz i (Set.mem_univ i)
    have hs_i := abs_lt.mp (hcoord_shift i)
    have heq_i : (eL u) i = z i - ((k : ℝ)⁻¹ • y₀) i := congrFun hzy.symm i
    change -ε < eL u i ∧ eL u i ≤ 1 + ε
    rw [heq_i]
    exact ⟨by linarith [hi.1, hs_i.2], by linarith [hi.2, hs_i.1]⟩
  have hfin_hi : S_hi.Finite := by
    dsimp only [S_hi]
    rw [← Submodule.coe_pointwise_smul, ZSpan.smul _ (inv_ne_zero hk_pos.ne')]
    refine ZSpan.setFinite_inter _ ?_
    rw [(eL.image_symm_eq_preimage _).symm]
    have hb : IsBounded (Set.univ.pi fun _ : ι ↦ Set.Ioc (-ε) (1 + ε)) :=
      IsBounded.pi fun _ ↦ Metric.isBounded_Ioc _ _
    rw [← NormedSpace.isVonNBounded_iff ℝ] at hb ⊢
    exact hb.image (eL.symm : (ι → ℝ) →L[ℝ] (ι → ℝ))
  have hfin_mid : S_mid.Finite := hfin_hi.subset hsub_hi
  have hfin_lo : S_lo.Finite := hfin_mid.subset hsub_lo
  have hbij_mid : (∑' y : ↑((sBox - (k : ℝ)⁻¹ • ({y₀} : Set (ι → ℝ))) ∩
        (k : ℝ)⁻¹ • (L : Set (ι → ℝ))), G ((y : ι → ℝ) + (k : ℝ)⁻¹ • y₀)) =
      ∑ u ∈ hfin_mid.toFinset, G (eL u + (k : ℝ)⁻¹ • y₀) := by
    let T_orig : Set (ι → ℝ) := (sBox - (k : ℝ)⁻¹ • ({y₀} : Set (ι → ℝ))) ∩
      (k : ℝ)⁻¹ • (L : Set (ι → ℝ))
    have hbij : Set.BijOn eL S_mid T_orig := by
      refine ⟨fun u ⟨hu1, hu2⟩ ↦ ⟨hu1, ?_⟩, eL.injective.injOn, fun y ⟨hy1, hy2⟩ ↦ ?_⟩
      · obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.mp hu2
        exact ⟨eL v, (hL_mem v).mp hv, (map_smul eL _ v).symm⟩
      · obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp hy2
        refine ⟨(k : ℝ)⁻¹ • eL.symm x,
          ⟨?_, ⟨eL.symm x, (hL_mem _).mpr (by rw [eL.apply_symm_apply]
                                              exact hx), rfl⟩⟩, ?_⟩
        · change eL ((k : ℝ)⁻¹ • eL.symm x) ∈ sBox - (k : ℝ)⁻¹ • ({y₀} : Set (ι → ℝ))
          rw [map_smul, eL.apply_symm_apply]
          exact hy1
        · rw [map_smul, eL.apply_symm_apply]
    have hT_fin : T_orig.Finite := hfin_mid.image eL |>.subset fun y hy ↦
      let ⟨u, hu, huy⟩ := hbij.surjOn hy
      ⟨u, hu, huy⟩
    exact (tsum_set_eq_sum_toFinset_qez hT_fin (fun y ↦ G (y + (k : ℝ)⁻¹ • y₀))).trans
      (Finset.sum_bij (fun u _ ↦ eL u)
        (fun u hu ↦ hT_fin.mem_toFinset.mpr (hbij.mapsTo (hfin_mid.mem_toFinset.mp hu)))
        (fun _ _ _ _ h ↦ eL.injective h)
        (fun y hy ↦ let ⟨u, hu, huy⟩ := hbij.surjOn (hT_fin.mem_toFinset.mp hy)
          ⟨u, hfin_mid.mem_toFinset.mpr hu, huy⟩)
        (fun _ _ ↦ rfl)).symm
  have htsum_lo : (∑' u : ↑S_lo, (G (eL u) + (-ε))) = ∑ u ∈ hfin_lo.toFinset, (G (eL u) - ε) := by
    rw [tsum_set_eq_sum_toFinset_qez hfin_lo (fun u ↦ G (eL u) + (-ε))]
    exact Finset.sum_congr rfl fun _ _ ↦ (sub_eq_add_neg _ _).symm
  have htsum_hi : (∑' u : ↑S_hi, (G (eL u) + ε)) = ∑ u ∈ hfin_hi.toFinset, (G (eL u) + ε) :=
    tsum_set_eq_sum_toFinset_qez hfin_hi (fun u ↦ G (eL u) + ε)
  have huc_diff : ∀ u ∈ S_hi, |G (eL u + (k : ℝ)⁻¹ • y₀) - G (eL u)| ≤ ε := fun u hu ↦ by
    have hu1 : eL u ∈ K_box := fun i _ ↦ by
      have hi : -ε < eL u i ∧ eL u i ≤ 1 + ε := hu.1 i (Set.mem_univ i)
      exact ⟨by linarith [hi.1, hε_lt8], by linarith [hi.2, hε_lt8]⟩
    have hu2 : eL u + (k : ℝ)⁻¹ • y₀ ∈ K_box := fun i _ ↦ by
      have hi : -ε < eL u i ∧ eL u i ≤ 1 + ε := hu.1 i (Set.mem_univ i)
      have hs_i := abs_lt.mp (hcoord_shift i)
      change -1 ≤ eL u i + ((k : ℝ)⁻¹ • y₀) i ∧ eL u i + ((k : ℝ)⁻¹ • y₀) i ≤ 2
      exact ⟨by linarith [hi.1, hs_i.1, hε_lt8], by linarith [hi.2, hs_i.2, hε_lt8]⟩
    have hd : dist (eL u + (k : ℝ)⁻¹ • y₀) (eL u) < δ_u := by
      simpa [dist_eq_norm] using hshift_δu
    exact (Real.dist_eq _ _ ▸ hδu _ hu2 _ hu1 hd).le
  have hsum_le1 : ∑ u ∈ hfin_lo.toFinset, (G (eL u) - ε) ≤
      ∑ u ∈ hfin_mid.toFinset, G (eL u + (k : ℝ)⁻¹ • y₀) := by
    calc ∑ u ∈ hfin_lo.toFinset, (G (eL u) - ε)
        ≤ ∑ u ∈ hfin_lo.toFinset, G (eL u + (k : ℝ)⁻¹ • y₀) :=
          Finset.sum_le_sum fun u hu ↦ by
            have := abs_le.mp (huc_diff u (hsub_hi (hsub_lo (hfin_lo.mem_toFinset.mp hu))))
            linarith
      _ ≤ ∑ u ∈ hfin_mid.toFinset, G (eL u + (k : ℝ)⁻¹ • y₀) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun u hu ↦ hfin_mid.mem_toFinset.mpr (hsub_lo (hfin_lo.mem_toFinset.mp hu)))
            (fun u _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg (le_max_left _ _) _)
  have hsum_le2 : ∑ u ∈ hfin_mid.toFinset, G (eL u + (k : ℝ)⁻¹ • y₀) ≤
      ∑ u ∈ hfin_hi.toFinset, (G (eL u) + ε) := by
    calc ∑ u ∈ hfin_mid.toFinset, G (eL u + (k : ℝ)⁻¹ • y₀)
        ≤ ∑ u ∈ hfin_mid.toFinset, (G (eL u) + ε) :=
          Finset.sum_le_sum fun u hu ↦ by
            have := abs_le.mp (huc_diff u (hsub_hi (hfin_mid.mem_toFinset.mp hu)))
            linarith
      _ ≤ ∑ u ∈ hfin_hi.toFinset, (G (eL u) + ε) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun u hu ↦ hfin_hi.mem_toFinset.mpr (hsub_hi (hfin_mid.mem_toFinset.mp hu)))
            (fun u _ _ ↦ add_nonneg
              (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (le_max_left _ _) _) hε_pos.le)
  have hdiv1 := div_le_div_of_nonneg_right hsum_le1 (pow_nonneg hk_pos.le (Fintype.card ι))
  have hdiv2 := div_le_div_of_nonneg_right hsum_le2 (pow_nonneg hk_pos.le (Fintype.card ι))
  rw [← hbij_mid, ← htsum_lo] at hdiv1
  rw [← hbij_mid, ← htsum_hi] at hdiv2
  have hb1 := hN₁ k hkN₁
  have hb2 := hN₂ k hkN₂
  rw [Real.dist_eq] at hb1 hb2 ⊢
  rw [abs_lt] at hb1 hb2 hflo_close hfhi_close ⊢
  exact ⟨by linarith, by linarith⟩

/-- **Totally Positive Coset Product-Disc Riemann-Sum Asymptotic**: for any nonzero ideal `J` of `𝓞
F`
in a totally real number field `F`, shift `t₀ : 𝓞 F`, and `1 ≤ q`, the normalized `q`-th norm-power
sum over `posCosetProductDisc F J t₀ m` converges as `m → ∞` to
`((q + 1)^[F : ℚ])⁻¹ / (N(J) * √|discr F|)`. -/
theorem tendsto_sum_posCosetProductDisc_div_pow
    (F : Type*) [Field F] [NumberField F] [IsTotallyReal F]
    {J : Ideal (𝓞 F)} (hJ : J ≠ ⊥) (t₀ : 𝓞 F) {q : ℕ} (hq : 1 ≤ q) :
    Filter.Tendsto
      (fun m : ℕ ↦
        (∑ᶠ t : posCosetProductDisc F J t₀ m,
          (Ideal.absNorm (Ideal.span {t.1}) : ℝ) ^ q) /
          (m : ℝ) ^ (2 * (q + 1) * Module.finrank ℚ F))
      Filter.atTop
      (nhds
        (((((q + 1 : ℕ) : ℝ) ^ Module.finrank ℚ F)⁻¹) /
          ((Ideal.absNorm J : ℝ) * Real.sqrt ((NumberField.discr F).natAbs : ℝ)))) := by
  classical
  let d : ℕ := Module.finrank ℚ F
  have hcard_infF : Fintype.card (InfinitePlace F) = d := by
    have h := sum_mult_eq (K := F)
    simp only [IsTotallyReal.mult_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
    exact h
  let μF := realCanonicalEmbedding_qez F
  have hμF_inj := realCanonicalEmbedding_injective_qez F
  obtain ⟨LJ, hdisc, hlat, hLJ_mem, hLJ_cov⟩ := exists_ideal_zLattice_totallyReal_qez F hJ
  let y₀ : InfinitePlace F → ℝ := μF t₀
  let sBox : Set (InfinitePlace F → ℝ) := Set.univ.pi fun _ ↦ Set.Ioc (0 : ℝ) 1
  let G : (InfinitePlace F → ℝ) → ℝ := fun z ↦ ∏ w : InfinitePlace F, (max 0 (z w)) ^ q
  have hriem := (tendsto_shifted_riemann_pow_prod_qez LJ hq y₀).comp
    (Filter.tendsto_atTop_atTop.mpr
      fun B ↦ ⟨B, fun m hm ↦ hm.trans (Nat.le_self_pow two_ne_zero m)⟩)
  rw [hcard_infF, hLJ_cov] at hriem
  have hsum_eq : ∀ᶠ m : ℕ in atTop,
      (∑ᶠ t : posCosetProductDisc F J t₀ m,
        (Ideal.absNorm (Ideal.span {t.1}) : ℝ) ^ q) / (m : ℝ) ^ (2 * (q + 1) * d) =
      (∑' y : ↑((sBox - ((m ^ 2 : ℕ) : ℝ)⁻¹ • ({y₀} : Set _)) ∩
        ((m ^ 2 : ℕ) : ℝ)⁻¹ • (LJ : Set _)),
          G ((y : InfinitePlace F → ℝ) + ((m ^ 2 : ℕ) : ℝ)⁻¹ • y₀)) /
        ((m ^ 2 : ℕ) : ℝ) ^ d := by
    filter_upwards [eventually_ge_atTop 1] with m hm1
    let k : ℕ := m ^ 2
    have hk_pos : (0 : ℝ) < k := by positivity
    let T_set : Set (InfinitePlace F → ℝ) :=
      (sBox - (k : ℝ)⁻¹ • ({y₀} : Set _)) ∩ (k : ℝ)⁻¹ • (LJ : Set _)
    let bLJ : Module.Basis (InfinitePlace F) ℤ LJ := IsZLattice.basis LJ
    have hT_fin : T_set.Finite := by
      have hLJ_eq : (LJ : Set (InfinitePlace F → ℝ)) =
          (Submodule.span ℤ (Set.range (bLJ.ofZLatticeBasis ℝ LJ)) : Set (InfinitePlace F → ℝ)) :=
        congrArg SetLike.coe (bLJ.ofZLatticeBasis_span ℝ LJ).symm
      dsimp only [T_set]
      rw [hLJ_eq, Set.smul_set_singleton, ← Submodule.coe_pointwise_smul,
        ZSpan.smul _ (inv_ne_zero hk_pos.ne')]
      exact ZSpan.setFinite_inter _
        ((IsBounded.pi fun _ ↦ Metric.isBounded_Ioc _ _).sub isBounded_singleton)
    let P_fin := finite_posCosetProductDisc F J t₀ m
    rw [finsum_set_eq_sum_toFinset_qez P_fin (fun t ↦ (Ideal.absNorm (Ideal.span {t}) : ℝ) ^ q),
      tsum_set_eq_sum_toFinset_qez hT_fin (fun y ↦ G (y + (k : ℝ)⁻¹ • y₀))]
    have hbij : ∑ t ∈ P_fin.toFinset, (Ideal.absNorm (Ideal.span {t}) : ℝ) ^ q =
        (k : ℝ) ^ (q * d) * ∑ y ∈ hT_fin.toFinset, G (y + (k : ℝ)⁻¹ • y₀) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun t _ ↦ (k : ℝ)⁻¹ • μF (t - t₀))
        (fun t ht ↦ hT_fin.mem_toFinset.mpr ?_)
        (fun t₁ _ t₂ _ h ↦ ?_)
        (fun y hy ↦ ?_)
        (fun t ht ↦ ?_)
      · have htP := P_fin.mem_toFinset.mp ht
        obtain ⟨_, hw_pos, _⟩ := absNorm_span_eq_prod_of_isTotallyPositive_qez htP.2.1
        refine ⟨⟨(k : ℝ)⁻¹ • μF t, fun w _ ↦ ?_, (k : ℝ)⁻¹ • y₀, ⟨y₀, rfl, rfl⟩, ?_⟩,
          ⟨μF (t - t₀), (hLJ_mem _).mpr ⟨t - t₀, htP.1, rfl⟩, rfl⟩⟩
        · change 0 < (k : ℝ)⁻¹ * μF t w ∧ (k : ℝ)⁻¹ * μF t w ≤ 1
          have hw_eq : μF t w = w (algebraMap (𝓞 F) F t) := (hw_pos w).1
          rw [hw_eq]
          exact ⟨mul_pos (inv_pos.mpr hk_pos) (hw_pos w).2,
            (inv_mul_le_iff₀ hk_pos).mpr (by simpa [k] using htP.2.2 w)⟩
        · simp only [y₀, map_sub, smul_sub]
      · have h1 := smul_right_injective _ (inv_ne_zero hk_pos.ne') h
        exact sub_left_inj.mp (hμF_inj h1)
      · obtain ⟨⟨z, hz_box, y', hy', hzy⟩, ⟨v, hv_LJ, rfl⟩⟩ := hT_fin.mem_toFinset.mp hy
        obtain ⟨_, hw', rfl⟩ := Set.mem_smul_set.mp hy'
        rw [Set.mem_singleton_iff.mp hw'] at hzy
        obtain ⟨x, hx_J, rfl⟩ := (hLJ_mem v).mp hv_LJ
        let t : 𝓞 F := x + t₀
        have ht_sub : t - t₀ = x := add_sub_cancel_right x t₀
        dsimp only at hzy
        have hz_eq : z = (k : ℝ)⁻¹ • μF t := by
          calc z = (z - (k : ℝ)⁻¹ • y₀) + (k : ℝ)⁻¹ • y₀ := (sub_add_cancel _ _).symm
            _ = (k : ℝ)⁻¹ • μF t := by
                dsimp only [y₀]
                rw [hzy, ← smul_add, ← map_add]
        have ht_pos : IsTotallyPositive (algebraMap (𝓞 F) F t) :=
          isTotallyPositive_iff.mpr fun w hw ↦ by
            have hb := hz_box w (Set.mem_univ w)
            rw [hz_eq] at hb
            have hpos : 0 < (k : ℝ)⁻¹ * μF t w := hb.1
            have hemb : embedding_of_isReal hw (algebraMap (𝓞 F) F t) = μF t w := rfl
            rw [hemb]
            exact pos_of_mul_pos_right hpos (inv_nonneg.mpr hk_pos.le)
        have ht_le : ∀ w : InfinitePlace F, w (algebraMap (𝓞 F) F t) ≤ (m : ℝ) ^ 2 := fun w ↦ by
          have hb := (hz_box w (Set.mem_univ w)).2
          rw [hz_eq] at hb
          obtain ⟨_, hw_pos, _⟩ := absNorm_span_eq_prod_of_isTotallyPositive_qez ht_pos
          have hle : (k : ℝ)⁻¹ * w (algebraMap (𝓞 F) F t) ≤ 1 := by
            simpa [μF, realCanonicalEmbedding_qez, (hw_pos w).1] using hb
          simpa [k] using (inv_mul_le_iff₀ hk_pos).mp hle
        exact ⟨t, P_fin.mem_toFinset.mpr ⟨ht_sub ▸ hx_J, ht_pos, ht_le⟩, by rw [ht_sub]⟩
      · have htP := P_fin.mem_toFinset.mp ht
        obtain ⟨_, hw_pos, hnorm_t⟩ := absNorm_span_eq_prod_of_isTotallyPositive_qez htP.2.1
        have hadd : (k : ℝ)⁻¹ • μF (t - t₀) + (k : ℝ)⁻¹ • y₀ = (k : ℝ)⁻¹ • μF t := by
          simp only [y₀, ← smul_add, ← map_add, sub_add_cancel]
        rw [hnorm_t, ← Finset.prod_pow, hadd,
          show (k : ℝ) ^ (q * d) = ((k : ℝ) ^ q) ^ Fintype.card (InfinitePlace F) by
            rw [hcard_infF, ← pow_mul],
          ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        have hw_eq : μF t w = w (algebraMap (𝓞 F) F t) := (hw_pos w).1
        have hnn : 0 ≤ (k : ℝ)⁻¹ * w (algebraMap (𝓞 F) F t) :=
          mul_nonneg (inv_nonneg.mpr hk_pos.le) (hw_pos w).2.le
        change w (algebraMap (𝓞 F) F t) ^ q = (k : ℝ) ^ q * (max 0 ((k : ℝ)⁻¹ * μF t w)) ^ q
        rw [hw_eq, max_eq_right hnn, ← mul_pow, mul_inv_cancel_left₀ hk_pos.ne']
    rw [hbij]
    have hexp : (m : ℝ) ^ (2 * (q + 1) * d) = (k : ℝ) ^ (q * d) * (k : ℝ) ^ d := by
      have hk_cast : (k : ℝ) = (m : ℝ) ^ 2 := by simp [k]
      rw [hk_cast, ← pow_add, ← pow_mul]
      congr 1
      ring
    rw [hexp, mul_div_mul_left _ _ (pow_ne_zero _ hk_pos.ne')]
  exact hriem.congr' (hsum_eq.mono fun _ h ↦ h.symm)

/-- **Uniform Minkowski Box-Packing Bound on Coset Product-Disc Sums**: for a totally real number
field
`F` and `q : ℕ`, there exists `C_dom ≥ 0` depending only on `F` such that for every `I : (Ideal
(𝓞 F))⁰`, every nonzero subideal `J ≤ I`, every `t₀ ∈ I`, and every `m : ℕ`, the normalized sum over
`posCosetProductDisc F J t₀ m` is bounded by `C_dom * N(I)⁻¹`. -/
theorem exists_sum_posCosetProductDisc_div_pow_le
    (F : Type*) [Field F] [NumberField F] [IsTotallyReal F] (q : ℕ) :
    ∃ C_dom : ℝ, 0 ≤ C_dom ∧
      ∀ (I : (Ideal (𝓞 F))⁰) {J : Ideal (𝓞 F)}, J ≠ ⊥ → J ≤ (I : Ideal (𝓞 F)) →
        ∀ {t₀ : 𝓞 F}, t₀ ∈ (I : Ideal (𝓞 F)) → ∀ (m : ℕ),
          (∑ᶠ t : posCosetProductDisc F J t₀ m,
            (Ideal.absNorm (Ideal.span {t.1}) : ℝ) ^ q) /
            (m : ℝ) ^ (2 * (q + 1) * Module.finrank ℚ F) ≤
              C_dom * (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ)⁻¹ := by
  classical
  let d : ℕ := Module.finrank ℚ F
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hcard_infF : Fintype.card (InfinitePlace F) = d := by
    have h := sum_mult_eq (K := F)
    simp only [IsTotallyReal.mult_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
    exact h
  let μF := realCanonicalEmbedding_qez F
  have hμF_inj := realCanonicalEmbedding_injective_qez F
  obtain ⟨C_M, hCM_pos, hinv_mult⟩ := exists_small_inv_multiplier_qez F
  obtain ⟨L_OF, hdisc_OF, hlat_OF, hLOF_mem, _⟩ :=
    exists_ideal_zLattice_totallyReal_qez F (J_id := ⊤) top_ne_bot
  let bOF : Module.Basis (InfinitePlace F) ℤ L_OF := IsZLattice.basis L_OF
  let F_OF : Set (InfinitePlace F → ℝ) := ZSpan.fundamentalDomain (bOF.ofZLatticeBasis ℝ L_OF)
  have hLOF_span : Submodule.span ℤ (Set.range (bOF.ofZLatticeBasis ℝ L_OF)) = L_OF :=
    bOF.ofZLatticeBasis_span ℝ L_OF
  have hbdd_OF : IsBounded F_OF := ZSpan.fundamentalDomain_isBounded (bOF.ofZLatticeBasis ℝ L_OF)
  obtain ⟨D_OF, hDOF⟩ := isBounded_iff_forall_norm_le.mp hbdd_OF
  let D_pos : ℝ := max D_OF 1
  have hD_pos : 0 < D_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcov_OF_pos : 0 < ZLattice.covolume L_OF := ZLattice.covolume_pos L_OF volume
  have hF_vol : volume.real F_OF = ZLattice.covolume L_OF := by
    have hfund := ZSpan.isAddFundamentalDomain (bOF.ofZLatticeBasis ℝ L_OF) volume
    rw [hLOF_span] at hfund
    exact (ZLattice.covolume_eq_measure_fundamentalDomain L_OF volume hfund).symm
  let C_dom : ℝ := (2 * (C_M + D_pos)) ^ d / ZLattice.covolume L_OF
  refine ⟨C_dom, by positivity, fun I {J} hJ hJI {t₀} ht₀I m ↦ ?_⟩
  let P_fin := finite_posCosetProductDisc F J t₀ m
  let F_lhs := P_fin.toFinset
  rw [finsum_set_eq_sum_toFinset_qez P_fin (fun t ↦ (Ideal.absNorm (Ideal.span {t}) : ℝ) ^ q)]
  by_cases hne : F_lhs.Nonempty
  · obtain ⟨t₁, ht₁_mem⟩ := hne
    have ht₁P := P_fin.mem_toFinset.mp ht₁_mem
    have ht₁I : t₁ ∈ (I : Ideal (𝓞 F)) :=
      (show t₁ = (t₁ - t₀) + t₀ by ring) ▸ (I : Ideal (𝓞 F)).add_mem (hJI ht₁P.1) ht₀I
    obtain ⟨ht₁_ne, hw₁_pos, hnorm_t₁⟩ := absNorm_span_eq_prod_of_isTotallyPositive_qez ht₁P.2.1
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have hm0' : m = 0 := by omega
      obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
      have hle0 := ht₁P.2.2 w₀
      rw [hm0', Nat.cast_zero, zero_pow two_ne_zero] at hle0
      exact not_lt_of_ge hle0 (hw₁_pos w₀).2
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hNI_pos : (0 : ℝ) < Ideal.absNorm (I : Ideal (𝓞 F)) :=
      Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I)
    have hNI_le : (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ≤ (m : ℝ) ^ (2 * d) := by
      obtain ⟨Q, hQ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr ht₁I)
      have hsp_pos : 0 < Ideal.absNorm (Ideal.span {t₁}) :=
        Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
          (Ideal.span_singleton_eq_bot.not.mpr ht₁_ne))
      have hle_n : Ideal.absNorm (I : Ideal (𝓞 F)) ≤ Ideal.absNorm (Ideal.span {t₁}) :=
        Nat.le_of_dvd hsp_pos ⟨Ideal.absNorm Q, by rw [← map_mul Ideal.absNorm, ← hQ]⟩
      calc (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ)
          ≤ (Ideal.absNorm (Ideal.span {t₁}) : ℝ) := by exact_mod_cast hle_n
        _ = ∏ w : InfinitePlace F, w (algebraMap (𝓞 F) F t₁) := hnorm_t₁
        _ ≤ ∏ _w : InfinitePlace F, (m : ℝ) ^ 2 :=
            Finset.prod_le_prod₀ (fun w _ ↦ (hw₁_pos w).2.le) (fun w _ ↦ ht₁P.2.2 w)
        _ = (m : ℝ) ^ (2 * d) := by
            rw [Finset.prod_const, Finset.card_univ, hcard_infF, ← pow_mul]
    let J_nz : (Ideal (𝓞 F))⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩
    obtain ⟨a, ha_ne, ha_mult, ha_le⟩ := hinv_mult J_nz
    have hdiff_J : ∀ t ∈ F_lhs, t - t₁ ∈ (J_nz : Ideal (𝓞 F)) := fun t ht ↦
      (show t - t₁ = (t - t₀) - (t₁ - t₀) by ring) ▸
        J.sub_mem (P_fin.mem_toFinset.mp ht).1 ht₁P.1
    let R_m : ℝ := (m : ℝ) ^ 2 * (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ (-(1 : ℝ) / (d : ℝ))
    have hRm_ge1 : 1 ≤ R_m := by
      have h1 : (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ (1 / (d : ℝ)) ≤ (m : ℝ) ^ 2 := by
        calc (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ (1 / (d : ℝ))
            ≤ ((m : ℝ) ^ (2 * d)) ^ (1 / (d : ℝ)) :=
              Real.rpow_le_rpow hNI_pos.le hNI_le (by positivity)
          _ = (m : ℝ) ^ 2 := by
              have hexp : ((2 * d : ℕ) : ℝ) * (1 / (d : ℝ)) = 2 := by
                have := hd_rpos.ne'
                push_cast
                field_simp
              rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le, hexp, Real.rpow_ofNat]
      have hpos_rpow : 0 < (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ (1 / (d : ℝ)) :=
        Real.rpow_pos_of_pos hNI_pos _
      dsimp only [R_m]
      rw [neg_div, Real.rpow_neg hNI_pos.le, ← div_eq_mul_inv, one_le_div hpos_rpow]
      exact h1
    have hNJ_ge :
        (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ≤ Ideal.absNorm (J_nz : Ideal (𝓞 F)) := by
      obtain ⟨Q, hQ⟩ := Ideal.dvd_iff_le.mpr hJI
      have hJ_pos : 0 < Ideal.absNorm J := Ideal.absNorm_pos_of_nonZeroDivisors J_nz
      have hle_IJ : Ideal.absNorm (I : Ideal (𝓞 F)) ≤ Ideal.absNorm J :=
        Nat.le_of_dvd hJ_pos ⟨Ideal.absNorm Q, by rw [← map_mul Ideal.absNorm, ← hQ]⟩
      exact_mod_cast hle_IJ
    choose q_of hq_of using fun (t : F_lhs) ↦ ha_mult (t.1 - t₁) (hdiff_J t.1 t.2)
    have hq_inj : Function.Injective q_of := fun s₁ s₂ hq_eq ↦ Subtype.ext <| by
      have h1 := (hq_of s₁).symm.trans (hq_eq ▸ hq_of s₂)
      have h2 := mul_right_cancel₀ ha_ne h1
      exact sub_left_inj.mp (IsFractionRing.injective (𝓞 F) F h2)
    have hq_norm : ∀ t : F_lhs, ‖μF (q_of t)‖ ≤ C_M * R_m := fun t ↦ by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w ↦ ?_
      have hnorm_w : ‖μF (q_of t) w‖ = w (algebraMap (𝓞 F) F (q_of t)) :=
        norm_embedding_of_isReal (IsTotallyReal.isReal w) _
      rw [hnorm_w, hq_of t, map_mul]
      have htP' := P_fin.mem_toFinset.mp t.2
      obtain ⟨_, hw_t, _⟩ := absNorm_span_eq_prod_of_isTotallyPositive_qez htP'.2.1
      have hdiff_le : w (algebraMap (𝓞 F) F (t.1 - t₁)) ≤ (m : ℝ) ^ 2 := by
        rw [← norm_embedding_of_isReal (IsTotallyReal.isReal w), map_sub, map_sub,
          (hw_t w).1, (hw₁_pos w).1, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [(hw_t w).2, ht₁P.2.2 w], by linarith [(hw₁_pos w).2, htP'.2.2 w]⟩
      have ha_w : w a ≤
          C_M * (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
        refine (ha_le w).trans (mul_le_mul_of_nonneg_left ?_ hCM_pos.le)
        rw [neg_div, Real.rpow_neg (by positivity), Real.rpow_neg hNI_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hNI_pos _)
          (Real.rpow_le_rpow hNI_pos.le hNJ_ge (by positivity))
      calc w (algebraMap (𝓞 F) F (t.1 - t₁)) * w a
          ≤ (m : ℝ) ^ 2 *
              (C_M * (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) :=
            mul_le_mul hdiff_le ha_w (AbsoluteValue.nonneg _ _) (by positivity)
        _ = C_M * R_m := by ring
    let B_rad : ℝ := (C_M + D_pos) * R_m
    let Box_B : Set (InfinitePlace F → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-B_rad) B_rad
    have hdisj : Set.Pairwise (↑(Finset.univ : Finset F_lhs))
        (Function.onFun Disjoint fun t : F_lhs ↦ (μF (q_of t) +ᵥ F_OF)) := by
      intro s₁ _ s₂ _ hne_s
      refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne_s ?_
      obtain ⟨y₁, hy₁, rfl⟩ := hz₁
      obtain ⟨y₂, hy₂, heq⟩ := hz₂
      have hm₁ : μF (q_of s₁) ∈ Submodule.span ℤ (Set.range (bOF.ofZLatticeBasis ℝ L_OF)) := by
        rw [hLOF_span]
        exact (hLOF_mem _).mpr ⟨q_of s₁, Submodule.mem_top, rfl⟩
      have hm₂ : μF (q_of s₂) ∈ Submodule.span ℤ (Set.range (bOF.ofZLatticeBasis ℝ L_OF)) := by
        rw [hLOF_span]
        exact (hLOF_mem _).mpr ⟨q_of s₂, Submodule.mem_top, rfl⟩
      have hdiff_m : (-(⟨μF (q_of s₁), hm₁⟩ : Submodule.span ℤ _) +
          ⟨μF (q_of s₂), hm₂⟩) +ᵥ y₂ = y₁ := by
        change (-μF (q_of s₁) + μF (q_of s₂)) + y₂ = y₁
        ext w
        have hw := congrFun heq w
        dsimp at hw ⊢
        linarith
      have hu1 := (ZSpan.vadd_mem_fundamentalDomain (bOF.ofZLatticeBasis ℝ L_OF) 0 y₂).mp
        ((zero_vadd (Submodule.span ℤ (Set.range (bOF.ofZLatticeBasis ℝ L_OF))) y₂).symm ▸ hy₂)
      have hu2 := (ZSpan.vadd_mem_fundamentalDomain (bOF.ofZLatticeBasis ℝ L_OF)
        (-(⟨μF (q_of s₁), hm₁⟩ : Submodule.span ℤ _) + ⟨μF (q_of s₂), hm₂⟩) y₂).mp
        (hdiff_m.symm ▸ hy₁)
      have hzero : -μF (q_of s₁) + μF (q_of s₂) = 0 := by
        simpa using congrArg Subtype.val (hu2.trans hu1.symm)
      exact hq_inj (hμF_inj (neg_add_eq_zero.mp hzero))
    have hsub_box : (⋃ t ∈ (Finset.univ : Finset F_lhs), (μF (q_of t) +ᵥ F_OF)) ⊆ Box_B := by
      intro z hz
      obtain ⟨t, -, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hz
      intro w _
      have hzn : ‖μF (q_of t) + y‖ ≤ B_rad :=
        (norm_add_le _ _).trans <| (add_le_add (hq_norm t)
          ((hDOF y hy).trans (le_max_left D_OF 1))).trans (by nlinarith [hRm_ge1, hD_pos])
      exact abs_le.mp (Real.norm_eq_abs _ ▸ (norm_le_pi_norm (μF (q_of t) + y) w).trans hzn)
    have hvol_union : volume (⋃ t ∈ (Finset.univ : Finset F_lhs), (μF (q_of t) +ᵥ F_OF)) =
        (F_lhs.card : ℝ≥0∞) * volume F_OF := by
      rw [measure_biUnion_finset hdisj (fun t _ ↦
        (ZSpan.fundamentalDomain_measurableSet _).const_vadd _)]
      simp [measure_vadd]
    have hvol_box : volume Box_B = ENNReal.ofReal ((2 * B_rad) ^ d) := by
      rw [MeasureTheory.volume_pi, Measure.pi_pi, Real.volume_Icc, Finset.prod_const,
        Finset.card_univ, hcard_infF, sub_neg_eq_add, ← two_mul, ENNReal.ofReal_pow (by positivity)]
    have hcard_le : (F_lhs.card : ℝ) ≤
        C_dom * ((m : ℝ) ^ (2 * d) * (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ)⁻¹) := by
      have hle_enn := (measure_mono hsub_box).trans_eq hvol_box
      rw [hvol_union] at hle_enn
      have hle_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def, hF_vol,
        ENNReal.toReal_ofReal (by positivity)] at hle_real
      have hexp : (-(1 : ℝ) / (d : ℝ)) * (d : ℝ) = -1 := by
        have := hd_rpos.ne'
        field_simp
      have hI_pow : ((Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) ^ d =
          (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNI_pos.le, hexp, Real.rpow_neg_one]
      have hBrad_pow : (2 * B_rad) ^ d = (2 * (C_M + D_pos)) ^ d *
          ((m : ℝ) ^ (2 * d) * (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ)⁻¹) := by
        dsimp only [B_rad, R_m]
        rw [show 2 * ((C_M + D_pos) * ((m : ℝ) ^ 2 *
            (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ (-(1 : ℝ) / (d : ℝ)))) =
            (2 * (C_M + D_pos)) * (m : ℝ) ^ 2 *
              (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) by ring,
          mul_pow, mul_pow, ← pow_mul, hI_pow, mul_assoc]
      rw [hBrad_pow] at hle_real
      exact (le_div_iff₀ hcov_OF_pos).mpr (by simpa [C_dom, div_mul_eq_mul_div] using hle_real) |>
        fun h ↦ by simpa [C_dom, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
    have hterm_each : ∀ t ∈ F_lhs,
        (Ideal.absNorm (Ideal.span {t}) : ℝ) ^ q ≤ (m : ℝ) ^ (2 * q * d) := fun t ht ↦ by
      have htP' := P_fin.mem_toFinset.mp ht
      obtain ⟨_, hw_t, hnorm_t⟩ := absNorm_span_eq_prod_of_isTotallyPositive_qez htP'.2.1
      have h1 : (Ideal.absNorm (Ideal.span {t}) : ℝ) ≤ (m : ℝ) ^ (2 * d) := by
        rw [hnorm_t]
        exact (Finset.prod_le_prod₀ (fun w _ ↦ (hw_t w).2.le) (fun w _ ↦ htP'.2.2 w)).trans_eq
          (by rw [Finset.prod_const, Finset.card_univ, hcard_infF, ← pow_mul])
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _).trans_eq
        (by rw [← pow_mul]
            congr 1
            ring)
    have hsum_le : (∑ t ∈ F_lhs, (Ideal.absNorm (Ideal.span {t}) : ℝ) ^ q) ≤
        (F_lhs.card : ℝ) * (m : ℝ) ^ (2 * q * d) := by
      simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul F_lhs _ _ hterm_each
    have hexp_m : (m : ℝ) ^ (2 * d) * (m : ℝ) ^ (2 * q * d) = (m : ℝ) ^ (2 * (q + 1) * d) := by
      rw [← pow_add]
      congr 1
      ring
    calc (∑ t ∈ F_lhs, (Ideal.absNorm (Ideal.span {t}) : ℝ) ^ q) / (m : ℝ) ^ (2 * (q + 1) * d)
        ≤ (C_dom * ((m : ℝ) ^ (2 * d) * (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ)⁻¹) *
            (m : ℝ) ^ (2 * q * d)) / (m : ℝ) ^ (2 * (q + 1) * d) :=
          div_le_div_of_nonneg_right
            (hsum_le.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity))) (by positivity)
      _ = (C_dom * (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ)⁻¹ *
            ((m : ℝ) ^ (2 * d) * (m : ℝ) ^ (2 * q * d))) / (m : ℝ) ^ (2 * (q + 1) * d) := by ring
      _ = C_dom * (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ)⁻¹ := by
          rw [hexp_m, mul_div_cancel_right₀ _ (pow_ne_zero _ hm_pos.ne')]
  · change (∑ x ∈ F_lhs, _) / _ ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, zero_div]
    positivity

end TotallyPositiveCosetProductDisc

end PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.QuadraticEulerZeta
