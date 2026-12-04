module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ModularForms.SymmetricPower

import TauCeti.NumberTheory.LSeries.Twist

/-!
# General Symmetric-Power Functoriality for Holomorphic Newforms

This module states the general symmetric-power automorphy theorem for holomorphic cuspidal newforms
`f : HeckeRing.GL2.Newform N k` of arbitrary positive level `N ≥ 1`, integer weight `k ≥ 2`, and
arbitrary nebentypus `f.χ`, combining:

- Newton and Thorne (2021, Parts I and II) in the non-CM case;
- Hecke (1920) in the CM case (isobaric sum of unitary `GL_1` and `GL_2` cuspidal representations);
- Jacquet and Shalika (1981, Theorem 5.3) for absolute convergence of the Dirichlet series on
  `Re(s) > 1`; and
- Godement and Jacquet (1972) for meromorphic continuation, functional equation, and growth order
  at most `1`.

This single canonical pillar unifies both:
1. the squarefree-level, even-weight, trivial-nebentypus Newton–Thorne pillar
   (`PaperLib.NumberTheory.ModularForms.SymmetricPowerPillar`), and
2. Deligne's Satake purity theorem (`PaperLib.NumberTheory.ModularForms.DeligneRamanujan`) for
   arbitrary level, weight `k ≥ 2`, and nebentypus, via Langlands's (1970) deduction from the
   abscissa of absolute convergence of `L(s, Sym^m f)` for all `m ≥ 1`.

## Main declarations

- `PaperLib.ModularForm.newform_symmPower_automorphy`: canonical published megatheorem for
  symmetric-power automorphy of holomorphic cuspidal newforms.
- `PaperLib.ModularForm.newform_symmPower_automorphy_one`: unconditional `m = 1` base case for any
  newform with `2 ≤ k` and `f.χ = 1`, proved under standard Lean axioms.
- `PaperLib.ModularForm.not_LSeriesSummable_sigma_unitary`: unconditional cuspidality-sharpness
  counterexample showing the unitarily normalized Eisenstein series `σ_{k-1}(n) / n^((k-1)/2)`
  fails `LSeriesSummable` at `s = 3 / 2` for every `k ≥ 4`.
- `PaperLib.ModularForm.symmPowerLData_zero_polarOrder_one_ne_zero`: unconditional `m = 0`
  polar-order witness showing `1 ≤ m` is needed for entirety.

## References

- J. Newton and J. A. Thorne, *Symmetric power functoriality for holomorphic modular forms*,
  Publ. Math. Inst. Hautes Études Sci. **134** (2021), 1–116,
  DOI `10.1007/s10240-021-00127-3`.
- J. Newton and J. A. Thorne, *Symmetric power functoriality for holomorphic modular forms, II*,
  Publ. Math. Inst. Hautes Études Sci. **134** (2021), 117–152, Theorem A,
  DOI `10.1007/s10240-021-00126-4`.
- H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. **103** (1981), 499–558, Theorem 5.3,
  DOI `10.2307/2374103`.
- R. Godement and H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Math. **260**,
  Springer, Berlin–New York (1972), DOI `10.1007/BFb0070263`.
- E. Hecke, *Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung der Primzahlen.
  Zweite Mitteilung*, Math. Z. **6** (1920), 11–51, DOI `10.1007/BF01202991`.
- R. P. Langlands, *Problems in the theory of automorphic forms*, in *Lectures in Modern Analysis
  and Applications III*, Lecture Notes in Math. **170**, Springer (1970), 18–61,
  DOI `10.1007/BFb0079065`.
-/

public section

noncomputable section

open Complex Filter Topology UpperHalfPlane
open scoped ArithmeticFunction.sigma
open TauCeti.LFunctions

namespace PaperLib.ModularForm

/-! ### 1. Canonical Symmetric-Power Automorphy Megatheorem -/

/-- **Newton–Thorne symmetric-power functoriality and automorphic `L`-function theorem**
(Newton and Thorne, *Publ. Math. Inst. Hautes Études Sci.* **134** (2021), 1–116,
DOI `10.1007/s10240-021-00127-3`, and 117–152, Theorem A, DOI `10.1007/s10240-021-00126-4`;
Hecke, *Math. Z.* **6** (1920), 11–51, DOI `10.1007/BF01202991`;
Godement and Jacquet, *Zeta Functions of Simple Algebras*, LNM **260**, Springer (1972),
DOI `10.1007/BFb0070263`; Jacquet and Shalika, *Amer. J. Math.* **103** (1981), 499–558,
Theorem 5.3, DOI `10.2307/2374103`):

For every level `N ≥ 1`, integer weight `k ≥ 2`, cuspidal newform
`f : HeckeRing.GL2.Newform N k`, and integer `m ≥ 1`, there exists an automorphic `L`-function
record `L : AnalyticLFunctionData` representing `L(s, Sym^m π_f)` whose Dirichlet series converges
absolutely on `1 < s.re`, matches `f.symmPowerCoeff m n` for all `n` coprime to `N`, satisfies
Dirichlet agreement, meromorphic continuation, functional equation, and growth order at most `1` for
its entire completion, and coincides with `f.symmPowerLData m` whenever `N` is squarefree, `k` is
even, and `f.χ = 1`. -/
megatheorem newform_symmPower_automorphy {N : ℕ} [NeZero N] {k : ℤ} (hk : 2 ≤ k)
    (f : HeckeRing.GL2.Newform N k) {m : ℕ} (hm : 1 ≤ m) :
    ∃ L : AnalyticLFunctionData,
      (∀ s : ℂ, 1 < s.re → LSeriesSummable L.coeff s) ∧
      (∀ n : ℕ, n.Coprime N → L.coeff n = f.symmPowerCoeff m n) ∧
      L.HasDirichletAgreement ∧
      L.HasMeromorphicContinuation ∧
      L.HasFunctionalEquation ∧
      TauCeti.OrderLE L.entireCompletion 1 ∧
      (Squarefree N → Even k → f.χ = 1 → L = f.symmPowerLData m)

/-! ### 2. Unconditional Base Case (`m = 1`) and Hypothesis-Sharpness Checks -/

/-- **Unconditional base case at `m = 1` (standard Lean axioms only)**: for every level `N ≥ 1`,
weight `k ≥ 2`, and newform `f : HeckeRing.GL2.Newform N k` with `f.χ = 1`, the full conclusion of
`newform_symmPower_automorphy` holds at `m = 1` with `L = f.symmPowerLData 1`. -/
theorem newform_symmPower_automorphy_one {N : ℕ} [NeZero N] {k : ℤ} (hk : 2 ≤ k)
    (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) :
    ∃ L : AnalyticLFunctionData,
      (∀ s : ℂ, 1 < s.re → LSeriesSummable L.coeff s) ∧
      (∀ n : ℕ, n.Coprime N → L.coeff n = f.symmPowerCoeff 1 n) ∧
      L.HasDirichletAgreement ∧
      L.HasMeromorphicContinuation ∧
      L.HasFunctionalEquation ∧
      TauCeti.OrderLE L.entireCompletion 1 ∧
      (Squarefree N → Even k → f.χ = 1 → L = f.symmPowerLData 1) := by
  have hk0 : 0 < k := by omega
  obtain ⟨hD, hM, hF, hOrd, -, -⟩ := f.symmPowerLData_one_analytic_props hk0 hχ
  refine ⟨f.symmPowerLData 1, ?_, fun n _ ↦ by simp, hD, hM, hF, hOrd, fun _ _ _ ↦ rfl⟩
  intro s hs
  rw [HeckeRing.GL2.Newform.symmPowerLData_coeff]
  have habsc : LSeries.abscissaOfAbsConv (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) ≤
      ((((k : ℝ) + 1) / 2 : ℝ) : EReal) := by
    simpa [CongruenceSubgroup.strictWidthInfty_Gamma1] using
      CuspForm.abscissaOfAbsConv_qExpansion_coeff_le f.toCuspForm
  have hre : ((k : ℝ) + 1) / 2 < (s + ((k : ℂ) - 1) / 2).re := by
    simp only [add_re, div_ofNat_re, sub_re, intCast_re, one_re]
    linarith
  have hsum := LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (habsc.trans_lt (EReal.coe_lt_coe_iff.mpr hre))
  have hc : f.symmPowerCoeff 1 =
      fun n ↦ (qExpansion 1 f.toCuspForm).coeff n * (n : ℂ) ^ (-(((k : ℂ) - 1) / 2)) := by
    ext n
    rw [f.symmPowerCoeff_one_eq_unitary n, Complex.cpow_neg, div_eq_mul_inv]
    congr 2
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast
    rfl
  rw [hc]
  exact (TauCeti.LSeries.LSeriesSummable_mul_natCast_cpow_neg_iff _ _ _).mpr hsum

/-- **Sharpness of cuspidality (standard Lean axioms only)**: for every integer weight `k ≥ 4`,
the unitarily normalized Eisenstein Dirichlet coefficients `σ_{k-1}(n) / n ^ ((k - 1) / 2)` fail
`LSeriesSummable` at `s = 3 / 2` (despite `1 < (3 / 2 : ℂ).re`), since the `n`-th term has norm at
least `1` for every `n ≥ 1`. -/
theorem not_LSeriesSummable_sigma_unitary {k : ℕ} (hk : 4 ≤ k) :
    ¬ LSeriesSummable
        (fun n : ℕ ↦ (σ (k - 1) n : ℂ) / (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ))
        ((3 : ℂ) / 2) := by
  intro hsum
  have h0 : Tendsto
      (LSeries.term
        (fun n : ℕ ↦ (σ (k - 1) n : ℂ) / (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ))
        ((3 : ℂ) / 2))
      atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hnorm0 : Tendsto
      (fun n : ℕ ↦
        ‖LSeries.term
          (fun n : ℕ ↦ (σ (k - 1) n : ℂ) / (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ))
          ((3 : ℂ) / 2) n‖)
      atTop (𝓝 0) := by
    simpa only [norm_zero] using h0.norm
  have hge : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) ≤
        ‖LSeries.term
          (fun n : ℕ ↦ (σ (k - 1) n : ℂ) / (((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ))
          ((3 : ℂ) / 2) n‖ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [LSeries.term_of_ne_zero hn0, norm_div, norm_div, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
      Complex.norm_natCast_cpow_of_pos (by omega)]
    have hre32 : ((3 : ℂ) / 2).re = (3 : ℝ) / 2 := by norm_num
    rw [hre32, div_div, ← Real.rpow_add hn_pos]
    have hσ_ge : (n : ℝ) ^ (k - 1) ≤ (σ (k - 1) n : ℝ) := by
      have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩
      have hle : n ^ (k - 1) ≤ σ (k - 1) n := by
        rw [ArithmeticFunction.sigma_apply]
        exact Finset.single_le_sum (f := fun d ↦ d ^ (k - 1)) (fun _ _ ↦ Nat.zero_le _) hmem
      exact_mod_cast hle
    have hpow_le : (n : ℝ) ^ ((((k : ℝ) - 1) / 2) + (3 : ℝ) / 2) ≤ (n : ℝ) ^ (k - 1) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      rw [Nat.cast_sub (by omega)]
      have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
      push_cast
      linarith
    have hden_pos : 0 < (n : ℝ) ^ ((((k : ℝ) - 1) / 2) + (3 : ℝ) / 2) :=
      Real.rpow_pos_of_pos hn_pos _
    exact (one_le_div hden_pos).mpr (hpow_le.trans hσ_ge)
  have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto hnorm0 hge
  linarith

/-- **Sharpness of `1 ≤ m` (standard Lean axioms only)**: at `m = 0`, the polar divisor of
`f.symmPowerLData 0` is nonzero at `s = 1`, reflecting the simple pole of `ζ(s)`. -/
theorem symmPowerLData_zero_polarOrder_one_ne_zero {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) :
    (f.symmPowerLData 0).polarOrder 1 ≠ 0 := by
  simp

end PaperLib.ModularForm

end
