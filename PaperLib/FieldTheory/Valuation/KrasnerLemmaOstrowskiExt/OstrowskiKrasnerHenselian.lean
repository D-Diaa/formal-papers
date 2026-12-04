/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Valuation.FundamentalInequality
public import Mathlib.Analysis.Normed.Algebra.Ultra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.NumberTheory.Padics.PadicNorm

import PaperLib.RingTheory.Valuation.GaloisDefect
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Analysis.Normed.Algebra.GelfandMazur
import Mathlib.Analysis.Normed.Field.Krasner
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Ostrowski
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Topology.Instances.Rat

/-!
# Ostrowski's Theorem, Henselian and Complete Norm Extensions, and Krasner's Lemma

This module develops three foundational pillars of valuation theory and local fields:

1. **Ostrowski's classification on `ℚ`**: exclusive dichotomy (`Xor`) between Archimedean
   `v q = |(q : ℝ)| ^ c` (`0 < c ≤ 1`) and unique `p`-adic `v q = (padicNorm p q : ℝ) ^ c`
   (`c > 0`, `v p < 1`, ultrametric), deduced from Mathlib's
   `Rat.AbsoluteValue.equiv_real_or_padic`.
2. **Henselian and complete norm formulas**: `OL.valuation x ^ [L : K] = ValueGroup.map O OL
   (O.valuation (Algebra.norm K x))` over Henselian `O`, uniqueness of extending multiplicative
   norms over complete nontrivially normed fields `K`, and `‖x‖ = ‖Algebra.norm K x‖ ^ [L : K]⁻¹`
   in both the ultrametric and Archimedean cases (via Ostrowski and Gelfand–Mazur).
3. **Krasner's lemma and root continuity**: closest-conjugate subextension inclusion in both the
   complete ultrametric normed setting and the rank-free Henselian valuation-ring setting, and local
   root and subextension continuity under coefficientwise perturbation of separable polynomials.

## Main results

* `PaperLib.FieldTheory.Valuation.ostrowski_archimedean_classification`,
  `PaperLib.FieldTheory.Valuation.ostrowski_nonarchimedean_classification`,
  `PaperLib.FieldTheory.Valuation.ostrowskiClassification_rationalValuations`: explicit exponent
  and ultrametricity classification of nontrivial absolute values on `ℚ`.
* `PaperLib.FieldTheory.Valuation.henselian_valuation_pow_finrank_eq_norm`: Henselian
  norm-valuation identity
  `OL.valuation x ^ [L : K] = ValueGroup.map O OL (O.valuation (Algebra.norm K x))`.
* `PaperLib.FieldTheory.Valuation.complete_norm_unique`,
  `PaperLib.FieldTheory.Valuation.complete_norm_eq_norm_rpow_inv_finrank`: uniqueness of extending
  multiplicative norms and `‖x‖ = ‖Algebra.norm K x‖ ^ [L : K]⁻¹` over complete fields.
* `PaperLib.FieldTheory.Valuation.krasnerLemma_closestConjugate_subextension`,
  `PaperLib.FieldTheory.Valuation.krasnerLemma_henselian_subextension`: Krasner's lemma in the
  complete ultrametric normed and rank-free Henselian valuation-ring settings.
* `PaperLib.FieldTheory.Valuation.exists_root_near_of_separable_perturbation`,
  `PaperLib.FieldTheory.Valuation.subextension_eq_of_separable_irred_perturbation`: local root
  and subextension continuity for separable and irreducible polynomial perturbations.

## References

* [A. Ostrowski, *Über einige Lösungen der Funktionalgleichung ψ(x)·ψ(y) = ψ(xy)*][ostrowski1916]
  (1916), Acta Math. 41(1), 271--284, doi:10.1007/BF02422947.
* [J. W. S. Cassels, *Local Fields*][cassels1986local] (1986), London Mathematical Society
  Student Texts, Cambridge University Press, doi:10.1017/CBO9781139171885.
* [S. Bosch, U. Güntzer, R. Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert] (1984),
  Grundlehren der mathematischen Wissenschaften 261, Springer-Verlag, Berlin, ISBN 3-540-12546-9.
* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992] (1999), Grundlehren der mathematischen
  Wissenschaften 322, Ch. II, doi:10.1007/978-3-662-03983-0, ISBN 3-540-65399-6.
* [J.-P. Serre, *Corps locaux*][serre1968] (1968), Publications de l'Université de Nancago VIII,
  Hermann, Paris, MR354618.
-/

public section

open Polynomial IsLocalRing
open scoped IntermediateField Topology Filter

namespace PaperLib.FieldTheory.Valuation

/-! ### 1. Ostrowski's Classification of Absolute Values on `ℚ` -/

section OstrowskiRational

/-- **Ostrowski's theorem (Archimedean branch)**: if an absolute value `v : AbsoluteValue ℚ ℝ`
takes a value `> 1` on some natural number, then `v q = |(q : ℝ)| ^ c` for some `c ∈ (0, 1]`. -/
theorem ostrowski_archimedean_classification (v : AbsoluteValue ℚ ℝ)
    (harch : ∃ n : ℕ, 1 < v n) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ q : ℚ, v q = |(q : ℝ)| ^ c := by
  have hnotbdd : ¬ ∀ n : ℕ, v n ≤ 1 := by
    obtain ⟨n, hn⟩ := harch
    exact fun h ↦ (h n).not_gt hn
  have heqv : Rat.AbsoluteValue.real.IsEquiv v :=
    (Rat.AbsoluteValue.equiv_real_of_unbounded hnotbdd).symm
  obtain ⟨c, hc_pos, hc_eq⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp heqv
  have hval : ∀ q : ℚ, v q = |(q : ℝ)| ^ c := fun q ↦ by
    simpa [Rat.AbsoluteValue.real_eq_abs] using (congrFun hc_eq q).symm
  have hv2_le : v 2 ≤ 2 := by
    simpa [one_add_one_eq_two, map_one] using v.add_le 1 1
  have h2_le : (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (1 : ℝ) := by
    have hv2_eq : v 2 = (2 : ℝ) ^ c := by
      simpa [abs_of_pos (by norm_num : (0 : ℝ) < 2)] using hval 2
    simpa [hv2_eq, Real.rpow_one] using hv2_le
  exact ⟨c, hc_pos, (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h2_le, hval⟩

/-- **Ostrowski's theorem (nonarchimedean branch)**: if an absolute value `v : AbsoluteValue ℚ ℝ`
is nontrivial and bounded by `1` on `ℕ`, then it is ultrametric and equals a positive power of
`padicNorm p` for a unique prime `p` with `v p < 1`. -/
theorem ostrowski_nonarchimedean_classification (v : AbsoluteValue ℚ ℝ)
    (hv_nt : ∃ q : ℚ, q ≠ 0 ∧ v q ≠ 1) (hna : ∀ n : ℕ, v n ≤ 1) :
    (∀ x y : ℚ, v (x + y) ≤ max (v x) (v y)) ∧
      ∃! p : ℕ, p.Prime ∧ v p < 1 ∧ ∃ c : ℝ, 0 < c ∧ ∀ q : ℚ, v q = (padicNorm p q : ℝ) ^ c := by
  have hv_nontriv : v.IsNontrivial := hv_nt
  obtain ⟨p, ⟨hp_inst, hp_eqv⟩, _⟩ := Rat.AbsoluteValue.equiv_padic_of_bounded hv_nontriv hna
  have hp_prime : p.Prime := hp_inst.out
  obtain ⟨c, hc_pos, hc_eq⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp hp_eqv.symm
  have hval : ∀ q : ℚ, v q = (padicNorm p q : ℝ) ^ c := fun q ↦ by
    simpa [Rat.AbsoluteValue.padic_eq_padicNorm] using (congrFun hc_eq q).symm
  have hultra : ∀ x y : ℚ, v (x + y) ≤ max (v x) (v y) := fun x y ↦ by
    rw [hval (x + y), hval x, hval y]
    have hpad : (padicNorm p (x + y) : ℝ) ≤ max (padicNorm p x : ℝ) (padicNorm p y) := by
      exact_mod_cast padicNorm.nonarchimedean (p := p) (q := x) (r := y)
    have hpow := Real.rpow_le_rpow (by exact_mod_cast padicNorm.nonneg _) hpad hc_pos.le
    rcases le_total (padicNorm p x : ℝ) (padicNorm p y) with hxy | hyx
    · rw [max_eq_right hxy] at hpow
      exact hpow.trans (le_max_right _ _)
    · rw [max_eq_left hyx] at hpow
      exact hpow.trans (le_max_left _ _)
  have hvp_lt : v p < 1 := by
    rw [hval p]
    exact Real.rpow_lt_one (by exact_mod_cast padicNorm.nonneg _)
      (by exact_mod_cast padicNorm.padicNorm_p_lt_one_of_prime (p := p)) hc_pos
  refine ⟨hultra, p, ⟨hp_prime, hvp_lt, c, hc_pos, hval⟩, fun q ⟨hq_prime, hq_lt, _⟩ ↦ ?_⟩
  by_contra hne
  have : Fact q.Prime := ⟨hq_prime⟩
  have h1 := hval q
  rw [padicNorm.padicNorm_of_prime_of_ne (p := p) (q := q) (Ne.symm hne), Rat.cast_one,
    Real.one_rpow] at h1
  linarith

/-- **Ostrowski's classification theorem on `ℚ`**: every nontrivial `v : AbsoluteValue ℚ ℝ`
satisfies an exclusive dichotomy (`Xor`) between the Archimedean power family `|q| ^ c`
(`0 < c ≤ 1`) and a unique `p`-adic power family `(padicNorm p q) ^ c` (`c > 0`, `v p < 1`,
ultrametric). -/
theorem ostrowskiClassification_rationalValuations (v : AbsoluteValue ℚ ℝ)
    (hv : ∃ q : ℚ, q ≠ 0 ∧ v q ≠ 1) :
    Xor (∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ q : ℚ, v q = |(q : ℝ)| ^ c)
      ((∀ x y : ℚ, v (x + y) ≤ max (v x) (v y)) ∧
        ∃! p : ℕ, p.Prime ∧ v p < 1 ∧
          ∃ c : ℝ, 0 < c ∧ ∀ q : ℚ, v q = (padicNorm p q : ℝ) ^ c) := by
  by_cases harch : ∃ n : ℕ, 1 < v n
  · refine Or.inl ⟨ostrowski_archimedean_classification v harch, fun ⟨_, p, hp, _⟩ ↦ ?_⟩
    obtain ⟨c, hc_pos, _, hvc⟩ := ostrowski_archimedean_classification v harch
    have hna2 : v (2 : ℚ) ≤ 1 := by
      rcases hp.2.2 with ⟨c', hc', hval⟩
      rw [hval 2]; have : Fact p.Prime := ⟨hp.1⟩
      exact Real.rpow_le_one (by exact_mod_cast padicNorm.nonneg _)
        (by exact_mod_cast padicNorm.of_int (p := p) 2) hc'.le
    have h2 : 1 < v (2 : ℚ) := by rw [hvc 2]; exact Real.one_lt_rpow (by norm_num) hc_pos
    linarith
  · push Not at harch
    refine Or.inr ⟨ostrowski_nonarchimedean_classification v hv harch, fun ⟨c, hc_pos, _, hvc⟩ ↦ ?_⟩
    have h2 : 1 < v (2 : ℚ) := by rw [hvc 2]; exact Real.one_lt_rpow (by norm_num) hc_pos
    exact absurd h2 (not_lt.mpr (harch 2))

end OstrowskiRational

/-! ### 2. Henselian and Complete Valuation Extension Norm Formulas and Uniqueness -/

section HenselianAndCompleteNorm

/-- **Henselian norm-valuation identity**: for any finite extension `L / K` over a Henselian
valuation subring `O` and compatible extension `OL` of `O`,
`OL.valuation x ^ [L : K] = ValueGroup.map O OL (O.valuation (Algebra.norm K x))`. -/
theorem henselian_valuation_pow_finrank_eq_norm {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (O : ValuationSubring K) [HenselianLocalRing O]
    (OL : ValuationSubring L) [O.valuation.HasExtension OL.valuation] (x : L) :
    OL.valuation x ^ Module.finrank K L =
      ValuationSubring.ValueGroup.map O OL (O.valuation (Algebra.norm K x)) := by
  let C := AlgebraicClosure L
  have : Algebra.IsAlgebraic K C := Algebra.IsAlgebraic.trans K L C
  let xC : C := algebraMap L C x
  let N := IntermediateField.normalClosure K K⟮xC⟯ C
  have hx_int : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hxC_int : IsIntegral K xC := Algebra.IsIntegral.isIntegral xC
  have : FiniteDimensional K K⟮xC⟯ := IntermediateField.adjoin.finiteDimensional hxC_int
  have : FiniteDimensional K N := normalClosure.is_finiteDimensional K K⟮xC⟯ C
  have : Normal K N := normalClosure.normal K K⟮xC⟯ C
  let xN : N := ⟨xC, IntermediateField.le_normalClosure K⟮xC⟯
    (IntermediateField.mem_adjoin_simple_self K xC)⟩
  let ON : ValuationSubring N := O.algebraicExtension N
  let OC : ValuationSubring C := O.algebraicExtension C
  -- Step 1: Identify `OL`, `ON`, and `OC` as compatible Henselian extensions.
  have hOL_eq : OL = O.algebraicExtension L :=
    (O.eq_algebraicExtension_iff).mpr
      (ValuationSubring.mem_extensions_iff.mp ((O.hasExtension_valuation_iff OL).mp inferInstance))
  have hOLC : OC.comap (algebraMap L C) = OL := by
    rw [hOL_eq]; refine O.eq_of_comap_eq (by
      ext k; change algebraMap L C (algebraMap K L k) ∈ OC ↔ k ∈ O
      rw [← IsScalarTower.algebraMap_apply K L C, ← ValuationSubring.mem_comap,
        O.comap_algebraicExtension]) O.comap_algebraicExtension
  have hONC : OC.comap (algebraMap N C) = ON := O.eq_of_comap_eq (by
    ext k; change algebraMap N C (algebraMap K N k) ∈ OC ↔ k ∈ O
    rw [← IsScalarTower.algebraMap_apply K N C, ← ValuationSubring.mem_comap,
      O.comap_algebraicExtension]) O.comap_algebraicExtension
  have : OL.valuation.HasExtension OC.valuation :=
    (OL.hasExtension_valuation_iff OC).mpr (ValuationSubring.mem_extensions_iff.mpr hOLC)
  have : ON.valuation.HasExtension OC.valuation :=
    (ON.hasExtension_valuation_iff OC).mpr (ValuationSubring.mem_extensions_iff.mpr hONC)
  -- Step 2: Galois invariance gives equal `ON`-valuation for every root of `minpoly K x` in `N`.
  have hmin_eq : minpoly K xN = minpoly K x :=
    (minpoly.algHom_eq N.val (algebraMap N C).injective xN).symm.trans
      (minpoly.algHom_eq (IsScalarTower.toAlgHom K L C) (algebraMap L C).injective x)
  have hroots_val : ∀ r ∈ (minpoly K x).aroots N, ON.valuation r = ON.valuation xN := fun r hr ↦ by
    have hconj : IsConjRoot K xN r := by
      have hrt : Polynomial.aeval r (minpoly K x) = 0 := (Polynomial.mem_aroots.mp hr).2
      rw [isConjRoot_def, hmin_eq]
      exact minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hx_int) hrt
        (minpoly.monic hx_int)
    obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.mp hconj
    have hONσ : ON.comap (σ : N →+* N) = ON := O.eq_of_comap_eq (by
      ext k; change σ (algebraMap K N k) ∈ ON ↔ k ∈ O
      rw [σ.commutes, ← ValuationSubring.mem_comap, O.comap_algebraicExtension])
      O.comap_algebraicExtension
    rw [← hσ]; exact (ValuationSubring.valuation_algEquiv_eq_of_comap_eq hONσ r).symm
  -- Step 3: Compute `ON.valuation (algebraMap K N (Algebra.norm K x))` and push to `OC`.
  have hsplitsN : ((minpoly K x).map (algebraMap K N)).Splits := by
    rw [← hmin_eq]; exact Normal.splits inferInstance xN
  have hcard_roots : ((minpoly K x).aroots N).card = Module.finrank K K⟮x⟯ := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplitsN,
      (minpoly.monic hx_int).natDegree_map, IntermediateField.adjoin.finrank hx_int]
  have hval_N : ON.valuation (algebraMap K N (Algebra.norm K x)) =
      ON.valuation xN ^ Module.finrank K L := by
    rw [Algebra.norm_eq_prod_roots N hsplitsN, map_pow, map_multiset_prod]
    have hprod_eq : (Multiset.map ON.valuation ((minpoly K x).aroots N)).prod =
        ON.valuation xN ^ Module.finrank K K⟮x⟯ := by
      rw [← hcard_roots, ← Multiset.prod_replicate]
      congr 1
      exact Multiset.eq_replicate.mpr ⟨by simp [hcard_roots], fun g hg ↦
        let ⟨r, hr, hgr⟩ := Multiset.mem_map.mp hg; hgr ▸ hroots_val r hr⟩
    rw [hprod_eq, ← pow_mul, Module.finrank_mul_finrank K K⟮x⟯ L]
  apply (ValuationSubring.ValueGroup.map_strictMono OL OC).injective
  calc ValuationSubring.ValueGroup.map OL OC (OL.valuation x ^ Module.finrank K L)
      = OC.valuation (algebraMap N C xN) ^ Module.finrank K L := by
        rw [map_pow, ValuationSubring.ValueGroup.map_valuation]; rfl
    _ = ValuationSubring.ValueGroup.map ON OC (ON.valuation (algebraMap K N (Algebra.norm K x)))
      := by rw [hval_N, map_pow, ValuationSubring.ValueGroup.map_valuation]
    _ = ValuationSubring.ValueGroup.map OL OC
          (ValuationSubring.ValueGroup.map O OL (O.valuation (Algebra.norm K x))) := by
        rw [ValuationSubring.ValueGroup.map_valuation, ValuationSubring.ValueGroup.map_valuation,
          ValuationSubring.ValueGroup.map_valuation, ← IsScalarTower.algebraMap_apply K N C,
          ← IsScalarTower.algebraMap_apply K L C]

/-- **Uniqueness of extending multiplicative norms over complete normed fields**: any
`AbsoluteValue L ℝ` extending `‖·‖` on `K` coincides with `‖·‖`. -/
theorem complete_norm_unique {K L : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [NormedField L] [NormedAlgebra K L] [Algebra.IsAlgebraic K L]
    (f : AbsoluteValue L ℝ) (hf : ∀ c : K, f (algebraMap K L c) = ‖c‖) (x : L) :
    f x = ‖x‖ := by
  let g₁ : MulAlgebraNorm K L :=
    { toFun := f, map_zero' := f.map_zero, add_le' := f.add_le, neg' := f.map_neg,
      smul' := fun c y ↦ by rw [Algebra.smul_def, f.map_mul, hf c],
      eq_zero_of_map_eq_zero' := fun _ h ↦ f.eq_zero.mp h,
      map_one' := f.map_one, map_mul' := f.map_mul }
  have hx := DFunLike.congr_fun (MulAlgebraNorm.unique g₁ (NormedAlgebra.toMulAlgebraNorm K L)) x
  rwa [NormedAlgebra.toMulAlgebraNorm_apply] at hx

private theorem charZero_of_not_isUltrametricDist {K : Type*} [NontriviallyNormedField K]
    (h : ¬ IsUltrametricDist K) : CharZero K := by
  by_contra hnz
  rcases CharP.exists K with ⟨p, _⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · exact hnz (CharP.charP_to_charZero K)
  · have hp_prime : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right hp_pos.ne'
    have : Fact p.Prime := ⟨hp_prime⟩
    apply h; rw [isUltrametricDist_iff_forall_norm_natCast_le_one]; intro n
    by_cases h0 : (n : K) = 0
    · simp [h0]
    · have hpow : (n : K) ^ p = (n : K) := by
        have hfp := (ZMod.castHom (dvd_refl p) K).map_pow (n : ZMod p) p
        rw [ZMod.pow_card] at hfp; simpa using hfp.symm
      have hnrm : ‖(n : K)‖ ^ p = ‖(n : K)‖ := by rw [← norm_pow, hpow]
      have hpm1 : ‖(n : K)‖ ^ (p - 1) = 1 := mul_right_cancel₀ (norm_pos_iff.mpr h0).ne'
        (by rw [← pow_succ, Nat.sub_add_cancel hp_prime.pos, hnrm, one_mul])
      rcases lt_trichotomy ‖(n : K)‖ 1 with hlt | heq | hgt
      · have := pow_lt_one₀ (norm_nonneg _) hlt (Nat.sub_ne_zero_iff_lt.mpr hp_prime.one_lt)
        linarith
      · exact heq.le
      · have := one_lt_pow₀ hgt (Nat.sub_ne_zero_iff_lt.mpr hp_prime.one_lt)
        linarith

private theorem continuous_rpow_const_ringHom_aux {F : Type*} [NormedField F]
    (ψ : ℝ →+* F) {c : ℝ} (hc : 0 < c) (hnorm : ∀ r : ℝ, ‖ψ r‖ = |r| ^ c) :
    Continuous ψ := by
  rw [Metric.continuous_iff]; intro r ε hε
  refine ⟨ε ^ (1 / c), Real.rpow_pos_of_pos hε _, fun s hs ↦ ?_⟩
  rw [Real.dist_eq] at hs; rw [dist_eq_norm, ← map_sub, hnorm (s - r)]
  calc |s - r| ^ c < (ε ^ (1 / c)) ^ c := Real.rpow_lt_rpow (abs_nonneg _) hs hc
    _ = ε := by rw [← Real.rpow_mul hε.le, one_div_mul_cancel hc.ne', Real.rpow_one]

private theorem norm_eq_of_isMinOn_of_forall_le_aux {X E : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] [SeminormedAddCommGroup E] {f : X → E} {M : ℝ} {x : X} (hM : 0 < M)
    (hx : ‖f x‖ = M) (h : IsMinOn (‖f ·‖) Set.univ x) (hf : Continuous f)
    (H : ∀ {y} z, ‖f y‖ = M → ∀ n > 0, ‖f z‖ ≤ M * (1 + (‖f z - f y‖ / M) ^ n)) (y : X) :
    ‖f y‖ = M := by
  suffices hU : {y | ‖f y‖ = M} = Set.univ from
    (show y ∈ ({y | ‖f y‖ = M} : Set X) from hU.symm ▸ Set.mem_univ y)
  refine IsClopen.eq_univ ⟨isClosed_eq (by fun_prop) (by fun_prop), ?_⟩ ⟨x, hx⟩
  rw [isOpen_iff_eventually]; intro w hw
  filter_upwards [Filter.mem_map.mp <| hf.tendsto w (Metric.ball_mem_nhds (f w) hM)] with u hu
  simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, ← div_lt_one₀ hM] at hu
  refine le_antisymm ?_ (hx ▸ isMinOn_univ_iff.mp h u)
  have ht : Filter.Tendsto (fun n : ℕ ↦ M * (1 + (‖f u - f w‖ / M) ^ n)) Filter.atTop
      (𝓝 (M * (1 + 0))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hu).const_add 1).const_mul M
  refine ge_of_tendsto (by simpa using ht) ?_
  filter_upwards [Filter.Ioi_mem_atTop 0] with n hn; exact H u hw n hn

private theorem tendsto_quadratic_cobounded_of_rpow {F : Type*} [NormedField F]
    (ψ : ℝ →+* F) {c : ℝ} (hc : 0 < c) (hnorm : ∀ r : ℝ, ‖ψ r‖ = |r| ^ c) {x : F} {d : ℝ}
    (hd : 0 < d) (hbd : ∀ r : ℝ, d ≤ ‖x - ψ r‖) :
    Filter.Tendsto (fun u : ℝ × ℝ ↦ x ^ 2 - ψ u.1 * x + ψ u.2)
      (Bornology.cobounded (ℝ × ℝ)) (Bornology.cobounded F) := by
  simp_rw [sub_add]
  refine tendsto_const_sub_cobounded _ |>.comp ?_
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine Filter.Tendsto.coprod_of_prod_top_right (α := ℝ) (fun s hs ↦ ?_) ?_
  · rw [← Bornology.isCobounded_def, ← Bornology.isBounded_compl_iff] at hs
    obtain ⟨M₀, _, hM₀⟩ := hs.exists_pos_norm_le
    have ht2 : Filter.Tendsto (fun y : ℝ × ℝ ↦ ‖ψ y.2‖ - M₀ ^ c * ‖x‖)
        (𝓟 sᶜ ×ˢ Bornology.cobounded ℝ) Filter.atTop := by
      apply Filter.tendsto_atTop_add_const_right; simp_rw [hnorm]
      exact (tendsto_rpow_atTop hc).comp
        (tendsto_norm_atTop_iff_cobounded.mpr Filter.tendsto_snd)
    refine Filter.tendsto_atTop_mono' _ ?_ ht2
    filter_upwards [Filter.prod_mem_prod (Filter.mem_principal_self sᶜ) Filter.univ_mem]
      with w hw
    rw [norm_sub_rev]; refine le_trans ?_ (norm_sub_norm_le _ _)
    have hψ1 : ‖ψ w.1‖ ≤ M₀ ^ c := by
      rw [hnorm]; exact Real.rpow_le_rpow (abs_nonneg _) (hM₀ w.1 hw.1) hc.le
    rw [norm_mul]; gcongr
  · have ht1 : Filter.Tendsto (fun y : ℝ × ℝ ↦ |y.1| ^ c * d)
        (Bornology.cobounded ℝ ×ˢ ⊤) Filter.atTop := by
      rw [Filter.tendsto_mul_const_atTop_of_pos hd]
      exact (tendsto_rpow_atTop hc).comp
        (tendsto_norm_atTop_iff_cobounded.mpr Filter.tendsto_fst)
    refine Filter.tendsto_atTop_mono' _ ?_ ht1
    filter_upwards [Filter.prod_mem_prod (Bornology.isBounded_singleton (x := (0 : ℝ)))
      Filter.univ_mem] with y hy
    have hy0 : y.1 ≠ 0 := by simpa using hy.1
    calc |y.1| ^ c * d = ‖ψ y.1‖ * d := by rw [hnorm]
      _ ≤ ‖ψ y.1‖ * ‖x - ψ (y.1⁻¹ * y.2)‖ := by gcongr; exact hbd _
      _ = ‖ψ y.1 * x - ψ y.2‖ := by
          rw [← norm_mul, mul_sub, ← map_mul, ← mul_assoc, mul_inv_cancel₀ hy0, one_mul]

private theorem exists_isMonicOfDegree_two_eval₂_eq_zero_of_rpow {F : Type*} [NormedField F]
    (ψ : ℝ →+* F) {c : ℝ} (hc : 0 < c) (hnorm : ∀ r : ℝ, ‖ψ r‖ = |r| ^ c) (x : F) :
    ∃ p : ℝ[X], IsMonicOfDegree p 2 ∧ p.eval₂ ψ x = 0 := by
  let φ : ℝ × ℝ → F := fun u ↦ x ^ 2 - ψ u.1 * x + ψ u.2
  have hcont_ψ : Continuous ψ := continuous_rpow_const_ringHom_aux ψ hc hnorm
  have hcont_φ : Continuous φ := by fun_prop
  have heval_φ : ∀ u : ℝ × ℝ, (X ^ 2 - C u.1 * X + C u.2).eval₂ ψ x = φ u := fun u ↦ by
    simp [φ, eval₂_sub, eval₂_add, eval₂_pow, eval₂_mul, eval₂_X, eval₂_C]
  -- Step 1: Attain a global minimum of `‖φ u‖` over `ℝ × ℝ`.
  have hsub_cob : Filter.Tendsto (fun r : ℝ ↦ ‖x - ψ r‖) (Bornology.cobounded ℝ) Filter.atTop := by
    have ht1 : Filter.Tendsto (fun r : ℝ ↦ |r| ^ c) (Bornology.cobounded ℝ) Filter.atTop :=
      (tendsto_rpow_atTop hc).comp (tendsto_norm_atTop_iff_cobounded.mpr Filter.tendsto_id)
    refine Filter.tendsto_atTop_mono (fun r ↦ ?_)
      (Filter.tendsto_atTop_add_const_right _ (-‖x‖) ht1)
    rw [← hnorm r, norm_sub_rev]; exact norm_sub_norm_le (ψ r) x
  have hmin_r : ∃ r₀ : ℝ, IsMinOn (fun r ↦ ‖x - ψ r‖) Set.univ r₀ := by
    simp only [isMinOn_univ_iff]
    refine (show Continuous fun r : ℝ ↦ ‖x - ψ r‖ by fun_prop).exists_forall_le_of_isBounded 0 ?_
    simpa [Bornology.isBounded_def, Set.compl_ofPred, Set.Ioi] using
      hsub_cob (Filter.Ioi_mem_atTop ‖x - ψ 0‖)
  obtain ⟨z, hz⟩ : ∃ z : ℝ × ℝ, IsMinOn (fun u ↦ ‖φ u‖) Set.univ z := by
    obtain ⟨u, hu⟩ := hmin_r
    rcases eq_or_lt_of_le (norm_nonneg (x - ψ u)) with hc0 | hc0
    · rw [eq_comm, norm_eq_zero, sub_eq_zero] at hc0
      exact ⟨(u, 0), fun _ ↦ by simp [φ, hc0, sq, ← map_mul]⟩
    · simp only [isMinOn_univ_iff] at hu ⊢
      refine hcont_φ.norm.exists_forall_le_of_isBounded (0, 0) ?_
      simpa [Bornology.isBounded_def, Set.compl_ofPred, Set.Ioi] using
        tendsto_norm_cobounded_atTop.comp
          (tendsto_quadratic_cobounded_of_rpow ψ hc hnorm hc0 hu) (Filter.Ioi_mem_atTop _)
  -- Step 2: If the minimum `M = ‖φ z‖` were positive, `‖φ w‖` would be constant, contradicting
  -- cobounded growth.
  suffices φ z = 0 from ⟨_, isMonicOfDegree_sub_add_two z.1 z.2, by rwa [heval_φ]⟩
  by_contra hnz; set M : ℝ := ‖φ z‖; have hM_pos : 0 < M := norm_pos_iff.mpr hnz
  have hle_eval : ∀ {M' : ℝ}, 0 ≤ M' → (∀ u : ℝ × ℝ, M' ≤ ‖φ u‖) →
      ∀ {p : ℝ[X]} {n : ℕ}, IsMonicOfDegree p (2 * n) → M' ^ n ≤ ‖p.eval₂ ψ x‖ := by
    intro M' hM' hbd p n hp; induction n generalizing p with
    | zero => simp_all
    | succ n ih =>
      rw [mul_add, mul_one] at hp
      obtain ⟨f₁, f₂, hf₁, hf₂, H⟩ := hp.eq_isMonicOfDegree_two_mul_isMonicOfDegree
      obtain ⟨a, b, hab⟩ := isMonicOfDegree_two_iff'.mp hf₁
      rw [H, eval₂_mul, norm_mul, mul_comm, pow_succ, hab, heval_φ (a, b)]
      exact mul_le_mul (ih hf₂) (hbd (a, b)) hM' (norm_nonneg _)
  have hconst : ∀ w : ℝ × ℝ, ‖φ w‖ = M := fun w ↦ by
    refine norm_eq_of_isMinOn_of_forall_le_aux hM_pos rfl hz hcont_φ (fun {w} u hw n hn ↦ ?_) w
    have HH : M * (1 + (‖φ u - φ w‖ / M) ^ n) = (M ^ n + ‖φ u - φ w‖ ^ n) / M ^ (n - 1) := by
      simp only [field, div_pow, ← pow_succ', Nat.sub_add_cancel hn]
    rw [HH, le_div_iff₀ (by positivity)]
    let q (y : ℝ × ℝ) : ℝ[X] := X ^ 2 - C y.1 * X + C y.2
    have hq (y : ℝ × ℝ) : IsMonicOfDegree (q y) 2 := isMonicOfDegree_sub_add_two ..
    have hsub : q w - q u = (C u.1 - C w.1) * X + C w.2 - C u.2 := by simp only [q]; ring
    have hdvd : q u ∣ q w ^ n - (q w - q u) ^ n := by
      nth_rewrite 1 [← sub_sub_self (q w) (q u)]; exact sub_dvd_pow_sub_pow ..
    have H' : ((q w - q u) ^ n).natDegree < 2 * n := by rw [hsub]; compute_degree; grind
    obtain ⟨p, hp, hrel⟩ := ((hq w).pow n).of_dvd_sub (by grind) (hq u) H' hdvd
    rw [show 2 * n - 2 = 2 * (n - 1) by grind] at hp
    grw [hle_eval hM_pos.le (isMinOn_univ_iff.mp hz) hp]
    rw [← sub_eq_iff_eq_add, eq_comm, mul_comm] at hrel; apply_fun (‖·.eval₂ ψ x‖) at hrel
    rw [eval₂_mul, norm_mul, eval₂_sub, eval₂_pow, eval₂_pow, heval_φ u, heval_φ w,
      eval₂_sub, heval_φ w, heval_φ u] at hrel
    rw [hrel, norm_sub_rev (φ u)]; exact (norm_sub_le _ _).trans <| by simp [hw]
  have hbd_r : ∀ r : ℝ, √M ≤ ‖x - ψ r‖ := fun r ↦ by
    rw [← sq_le_sq₀ M.sqrt_nonneg (norm_nonneg _), Real.sq_sqrt hM_pos.le, ← norm_pow,
      show (x - ψ r) ^ 2 = φ (2 * r, r ^ 2) by simp only [φ, map_mul, map_ofNat, map_pow]; ring]
    exact isMinOn_univ_iff.mp hz (2 * r, r ^ 2)
  have ht : Filter.Tendsto (fun _ : ℝ × ℝ ↦ M) (Bornology.cobounded (ℝ × ℝ)) Filter.atTop :=
    (tendsto_norm_atTop_iff_cobounded.mpr
      (tendsto_quadratic_cobounded_of_rpow ψ hc hnorm (Real.sqrt_pos.mpr hM_pos) hbd_r)).congr
      (fun w ↦ hconst w)
  exact Filter.not_tendsto_const_atTop _ _ ht

private theorem isGalois_of_archimedean_complete {K L : Type*} [NontriviallyNormedField K]
    [CompleteSpace K] [NormedField L] [NormedAlgebra K L] [FiniteDimensional K L]
    (hnot_ultra : ¬ IsUltrametricDist K) : IsGalois K L := by
  have : CharZero K := charZero_of_not_isUltrametricDist hnot_ultra
  -- Step 1: Classify `‖·‖` on `ℚ` via Ostrowski and extend `ℚ →+* K` continuously to `φ : ℝ →+* K`.
  let v : AbsoluteValue ℚ ℝ :=
    { toFun := fun q ↦ ‖(q : K)‖, nonneg' := fun _ ↦ norm_nonneg _,
      eq_zero' := fun _ ↦ by simp,
      add_le' := fun x y ↦ by simpa only [Rat.cast_add] using norm_add_le (x : K) (y : K),
      map_mul' := fun x y ↦ by simp }
  have harch : ∃ n : ℕ, 1 < v n := by
    by_contra! hle
    exact hnot_ultra (isUltrametricDist_iff_forall_norm_natCast_le_one.mpr fun n ↦
      by simpa [v] using hle n)
  obtain ⟨c, hc_pos, _, hvc⟩ := ostrowski_archimedean_classification v harch
  have hunif : UniformContinuous (Rat.castHom K) := by
    rw [Metric.uniformContinuous_iff]; intro ε hε
    refine ⟨ε ^ (1 / c), Real.rpow_pos_of_pos hε _, fun {q₁ q₂} hq ↦ ?_⟩
    rw [Rat.dist_eq] at hq
    rw [dist_eq_norm, ← map_sub (Rat.castHom K),
      show ‖(Rat.castHom K) (q₁ - q₂)‖ = v (q₁ - q₂) from rfl, hvc]
    calc |((q₁ - q₂ : ℚ) : ℝ)| ^ c = |(q₁ : ℝ) - (q₂ : ℝ)| ^ c := by rw [Rat.cast_sub]
      _ < (ε ^ (1 / c)) ^ c := by
          refine Real.rpow_lt_rpow (abs_nonneg _) ?_ hc_pos
          exact_mod_cast hq
      _ = ε := by rw [← Real.rpow_mul hε.le, one_div_mul_cancel hc_pos.ne', Real.rpow_one]
  have hui : IsUniformInducing (Rat.castHom ℝ) := Rat.isUniformEmbedding_coe_real.isUniformInducing
  have hdr : DenseRange (Rat.castHom ℝ) := Rat.denseRange_cast
  let φ : ℝ →+* K := IsDenseInducing.extendRingHom hui hdr hunif
  have hφ_cont : Continuous φ := by
    refine (hui.isDenseInducing hdr).continuous_extend_of_cauchy fun b ↦ ?_
    rw [Metric.cauchy_iff]
    refine ⟨((hui.isDenseInducing hdr).comap_nhds_neBot b).map _, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hqδ⟩ := Metric.uniformContinuous_iff.mp hunif ε hε
    refine ⟨(Rat.castHom K) '' {q : ℚ | dist (q : ℝ) b < δ / 2}, Filter.image_mem_map ?_, ?_⟩
    · exact Filter.mem_comap.mpr ⟨Metric.ball b (δ / 2), Metric.ball_mem_nhds _ (half_pos hδ),
        fun _ h ↦ h⟩
    · rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
      have hd : dist q₁ q₂ < δ := by
        rw [Rat.dist_eq, ← Real.dist_eq]
        have hq₁' : dist (q₁ : ℝ) b < δ / 2 := hq₁
        have hq₂' : dist (q₂ : ℝ) b < δ / 2 := hq₂
        exact ((dist_triangle_right (q₁ : ℝ) (q₂ : ℝ) b).trans_lt
          (add_lt_add hq₁' hq₂')).trans_eq (add_halves δ)
      exact hqδ hd
  have hφ_norm : ∀ r : ℝ, ‖φ r‖ = |r| ^ c := fun r ↦ by
    have heq : Set.EqOn (fun r : ℝ ↦ ‖φ r‖) (fun r : ℝ ↦ |r| ^ c)
        (Set.range (Rat.castHom ℝ)) := by
      rintro _ ⟨q, rfl⟩
      change ‖(hui.isDenseInducing hdr).extend (Rat.castHom K) ((Rat.castHom ℝ) q)‖ = _
      rw [(hui.isDenseInducing hdr).extend_eq hunif.continuous q]
      exact hvc q
    exact congrFun (Continuous.ext_on hdr (by fun_prop) (by fun_prop) heq) r
  -- Step 2: Apply the `c`-power Gelfand–Mazur theorem to bound `[K : ℝ], [L : ℝ] ∈ {1, 2}`.
  let ψ : ℝ →+* L := (algebraMap K L).comp φ
  have hψ_norm : ∀ r : ℝ, ‖ψ r‖ = |r| ^ c := fun r ↦ by
    change ‖algebraMap K L (φ r)‖ = |r| ^ c; rw [norm_algebraMap', hφ_norm]
  let : Algebra ℝ K := φ.toAlgebra; let : Algebra ℝ L := ψ.toAlgebra
  have : IsScalarTower ℝ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic ℝ K := ⟨fun x ↦
    let ⟨p, hp, hpx⟩ := exists_isMonicOfDegree_two_eval₂_eq_zero_of_rpow φ hc_pos hφ_norm x
    ⟨p, hp.ne_zero, hpx⟩⟩
  have : Algebra.IsAlgebraic ℝ L := ⟨fun x ↦
    let ⟨p, hp, hpx⟩ := exists_isMonicOfDegree_two_eval₂_eq_zero_of_rpow ψ hc_pos hψ_norm x
    ⟨p, hp.ne_zero, hpx⟩⟩
  have hK_alg := Real.nonempty_algEquiv_or K; have hL_alg := Real.nonempty_algEquiv_or L
  have hdim_K : Module.finrank ℝ K = 1 ∨ Module.finrank ℝ K = 2 :=
    hK_alg.elim (fun ⟨e⟩ ↦ Or.inl (e.toLinearEquiv.finrank_eq.trans (Module.finrank_self ℝ)))
      (fun ⟨e⟩ ↦ Or.inr (e.toLinearEquiv.finrank_eq.trans Complex.finrank_real_complex))
  have hdim_L : Module.finrank ℝ L = 1 ∨ Module.finrank ℝ L = 2 :=
    hL_alg.elim (fun ⟨e⟩ ↦ Or.inl (e.toLinearEquiv.finrank_eq.trans (Module.finrank_self ℝ)))
      (fun ⟨e⟩ ↦ Or.inr (e.toLinearEquiv.finrank_eq.trans Complex.finrank_real_complex))
  have : FiniteDimensional ℝ K :=
    hK_alg.elim (fun ⟨e⟩ ↦ e.symm.toLinearEquiv.finiteDimensional)
      (fun ⟨e⟩ ↦ e.symm.toLinearEquiv.finiteDimensional)
  have : FiniteDimensional ℝ L :=
    hL_alg.elim (fun ⟨e⟩ ↦ e.symm.toLinearEquiv.finiteDimensional)
      (fun ⟨e⟩ ↦ e.symm.toLinearEquiv.finiteDimensional)
  have hprod := Module.finrank_mul_finrank ℝ K L
  have hpos : 0 < Module.finrank K L := Module.finrank_pos
  have hdeg : Module.finrank K L = 1 ∨ Module.finrank K L = 2 := by
    rcases hdim_K with hK | hK <;> rcases hdim_L with hL | hL <;> rw [hK, hL] at hprod <;> omega
  rcases hdeg with h1 | h2
  · refine IsGalois.of_fixedField_eq_bot K L (eq_bot_iff.mpr fun x _ ↦ ?_)
    have hbot : Subalgebra.toSubmodule (⊥ : Subalgebra K L) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (Subalgebra.finrank_bot.trans h1.symm)
    exact (Submodule.ext_iff.mp hbot x).mpr trivial
  · have : Algebra.IsQuadraticExtension K L := ⟨h2⟩
    exact Algebra.IsQuadraticExtension.isGalois K L

/-- **Complete norm extension formula**: for any finite extension `L / K` of a complete
nontrivially normed field `K` (ultrametric or Archimedean) with `NormedField` and
`NormedAlgebra K L` on `L`, `‖x‖ = ‖Algebra.norm K x‖ ^ ((Module.finrank K L : ℝ)⁻¹)`
for all `x : L`. -/
theorem complete_norm_eq_norm_rpow_inv_finrank {K L : Type*} [NontriviallyNormedField K]
    [CompleteSpace K] [NormedField L] [NormedAlgebra K L] [FiniteDimensional K L] (x : L) :
    ‖x‖ = ‖Algebra.norm K x‖ ^ ((Module.finrank K L : ℝ)⁻¹) := by
  have hfin_pos : 0 < Module.finrank K L := Module.finrank_pos
  have hfin_ne : (Module.finrank K L : ℝ) ≠ 0 := by positivity
  by_cases hultra : IsUltrametricDist K
  · have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
    have hx_int : IsIntegral K x := Algebra.IsIntegral.isIntegral x
    rw [NormedAlgebra.norm_eq_spectralNorm K x,
      spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := K) (L := L) x]
    have hmg : minpoly K (IntermediateField.AdjoinSimple.gen K x) = minpoly K x := by
      rw [← minpoly.algebraMap_eq (algebraMap ↥K⟮x⟯ L).injective,
        IntermediateField.AdjoinSimple.algebraMap_gen]
    have hnorm_eq : Algebra.norm K x =
        ((-1) ^ (minpoly K x).natDegree * (minpoly K x).coeff 0) ^ Module.finrank K⟮x⟯ L := by
      rw [Algebra.norm_eq_norm_adjoin K x, ← IntermediateField.adjoin.powerBasis_gen hx_int,
        Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly
          (IntermediateField.adjoin.powerBasis hx_int),
        IntermediateField.adjoin.powerBasis_dim hx_int,
        IntermediateField.adjoin.powerBasis_gen hx_int, hmg]
    have hnrm : ‖Algebra.norm K x‖ = ‖(minpoly K x).coeff 0‖ ^ Module.finrank K⟮x⟯ L := by
      rw [hnorm_eq, norm_pow, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [hnrm, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), one_div]
    congr 1
    have hmul : ((minpoly K x).natDegree : ℝ) * (Module.finrank K⟮x⟯ L : ℝ) =
        Module.finrank K L := by
      exact_mod_cast (by rw [← IntermediateField.adjoin.finrank hx_int,
        Module.finrank_mul_finrank K K⟮x⟯ L])
    have hd_pos : 0 < (minpoly K x).natDegree := minpoly.natDegree_pos hx_int
    field_simp [hfin_ne, (by positivity : ((minpoly K x).natDegree : ℝ) ≠ 0)]
    linarith
  · have : IsGalois K L := isGalois_of_archimedean_complete hultra
    have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
    have hσ_norm : ∀ σ : Gal(L/K), ‖σ x‖ = ‖x‖ := fun σ ↦ by
      let f : AbsoluteValue L ℝ :=
        { toFun := fun y ↦ ‖σ y‖, nonneg' := fun _ ↦ norm_nonneg _,
          eq_zero' := fun _ ↦ by simp,
          add_le' := fun a b ↦ by simpa only [map_add] using norm_add_le (σ a) (σ b),
          map_mul' := fun _ _ ↦ by simp }
      exact complete_norm_unique f (fun c : K ↦ by simp [f, σ.commutes, norm_algebraMap']) x
    have hgal_card : Fintype.card Gal(L/K) = Module.finrank K L := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    have hnrm : ‖Algebra.norm K x‖ = ‖x‖ ^ Module.finrank K L := by
      calc ‖Algebra.norm K x‖ = ‖algebraMap K L (Algebra.norm K x)‖ := (norm_algebraMap' L _).symm
        _ = ‖∏ σ : Gal(L/K), σ x‖ := by rw [Algebra.norm_eq_prod_automorphisms]
        _ = ∏ σ : Gal(L/K), ‖σ x‖ := by rw [norm_prod]
        _ = ∏ _σ : Gal(L/K), ‖x‖ := Finset.prod_congr rfl fun σ _ ↦ hσ_norm σ
        _ = ‖x‖ ^ Module.finrank K L := by rw [Finset.prod_const, Finset.card_univ, hgal_card]
    rw [hnrm, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hfin_ne,
      Real.rpow_one]

end HenselianAndCompleteNorm

/-! ### 3. Krasner's Lemma and Root Continuity for Separable Polynomials -/

section KrasnerAndRootContinuity

/-- **Krasner's lemma (complete ultrametric normed form)**: if `y` is strictly closer to `x` than
every distinct `K`-conjugate `x'` of `x`, then `K⟮x⟯ ≤ K⟮y⟯`. -/
theorem krasnerLemma_closestConjugate_subextension {K L : Type*} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] [NormedField L] [NormedAlgebra K L]
    [Algebra.IsAlgebraic K L] {x y : L} (hx : (minpoly K x).Separable)
    (hsp : ((minpoly K x).map (algebraMap K L)).Splits) (hy : IsIntegral K y)
    (hkr : ∀ x' : L, IsConjRoot K x x' → x ≠ x' → ‖x - y‖ < ‖x - x'‖) :
    K⟮x⟯ ≤ K⟮y⟯ :=
  IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr (IsKrasner.krasner hx hsp hy hkr))

/-- **Krasner's lemma (Henselian valuation-ring form, without completeness)**: over a Henselian
valuation subring `O` of `K` and a finite Galois extension `M / K` with valuation extension `OM`,
if `OM.valuation (x - y) < OM.valuation (x - x')` for every distinct conjugate `x'` of `x`, then
`K⟮x⟯ ≤ K⟮y⟯`. -/
theorem krasnerLemma_henselian_subextension {K M : Type*} [Field K] [Field M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M] (O : ValuationSubring K) [HenselianLocalRing O]
    (OM : ValuationSubring M) (hOM : OM.comap (algebraMap K M) = O) {x y : M}
    (hkr : ∀ x' : M, IsConjRoot K x x' → x ≠ x' → OM.valuation (x - y) < OM.valuation (x - x')) :
    K⟮x⟯ ≤ K⟮y⟯ := by
  refine IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ?_)
  let z := x - y
  have hy_int : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  have hx_sep : IsSeparable K x := Algebra.IsSeparable.isSeparable K x
  have : FiniteDimensional K K⟮y⟯ := IntermediateField.adjoin.finiteDimensional hy_int
  let y' : K⟮y⟯ := IntermediateField.AdjoinSimple.gen K y
  have hz_sep : IsSeparable K⟮y⟯ z :=
    Field.isSeparable_sub (IsSeparable.tower_top K⟮y⟯ hx_sep) (isSeparable_algebraMap y')
  suffices hz_mem : z ∈ K⟮y⟯ by simpa [z, y'] using add_mem hz_mem y'.2
  rw [show (z ∈ K⟮y⟯ ↔ z ∈ (⊥ : Subalgebra K⟮y⟯ M)) by simp [Algebra.mem_bot]]
  by_contra hz
  obtain ⟨z', hne, hconj⟩ :=
    (notMem_iff_exists_ne_and_isConjRoot hz_sep
      (minpoly_sub_algebraMap_splits y' (IsIntegral.minpoly_splits_tower_top hx_sep.isIntegral
        (Normal.splits inferInstance x)))).mp hz
  obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.mp hconj
  have hσz : σ.symm z = z' := by rw [← hσ, AlgEquiv.symm_apply_apply]
  let σK : M ≃ₐ[K] M := σ.symm.restrictScalars K
  have hOMσ : OM.comap (σK : M →+* M) = OM := O.eq_of_comap_eq (by
    ext k; change σK (algebraMap K M k) ∈ OM ↔ k ∈ O
    rw [σK.commutes, ← ValuationSubring.mem_comap, hOM]) hOM
  have hdiff_le : OM.valuation (z - z') ≤ OM.valuation (x - y) :=
    (OM.valuation.map_sub z z').trans (max_le le_rfl
      (by rw [← hσz]; exact (ValuationSubring.valuation_algEquiv_eq_of_comap_eq hOMσ z).le))
  have hx'_conj : IsConjRoot K x (z' + y) :=
    IsConjRoot.of_isScalarTower (L := K⟮y⟯) hx_sep.isIntegral
      (by simpa [z, y'] using IsConjRoot.add_algebraMap y' hconj)
  have hlt := hkr (z' + y) hx'_conj (by simpa [z, sub_eq_iff_eq_add] using hne)
  rw [show x - (z' + y) = z - z' by simp only [z]; ring] at hlt
  exact not_lt_of_ge hdiff_le hlt

/-- **Local continuity of roots of separable polynomials**: over a complete ultrametric
nontrivially normed field `K` and algebraically closed normed algebraic extension `L / K`, for any
monic separable `f : K[X]` with root `α : L` and `ε > 0`, there exists `δ > 0` such that every
monic `g : K[X]` of the same degree with `‖g.coeff i - f.coeff i‖ < δ` has a root `β : L` with
`‖α - β‖ < ε` and `K⟮α⟯ ≤ K⟮β⟯`. -/
theorem exists_root_near_of_separable_perturbation {K L : Type*} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] [NormedField L] [NormedAlgebra K L]
    [Algebra.IsAlgebraic K L] [IsAlgClosed L] {f : K[X]} (hf_mon : f.Monic)
    (hf_sep : f.Separable) (α : L) (hα : Polynomial.aeval α f = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {g : K[X]}, g.Monic → g.natDegree = f.natDegree →
      (∀ i : ℕ, ‖g.coeff i - f.coeff i‖ < δ) →
      ∃ β : L, Polynomial.aeval β g = 0 ∧ ‖α - β‖ < ε ∧ K⟮α⟯ ≤ K⟮β⟯ := by
  classical
  -- Step 1: Set `r ≤ ε` below every distinct `K`-conjugate distance from `α`.
  let n := f.natDegree
  have hn_pos : 0 < n := natDegree_pos_of_monic_of_aeval_eq_zero hf_mon hα
  let S : Finset L := (f.map (algebraMap K L)).roots.toFinset.erase α
  let r : ℝ := if hS : S.Nonempty then min ε (S.inf' hS fun α' ↦ ‖α - α'‖) else ε
  have hr_pos : 0 < r := by
    by_cases hS : S.Nonempty
    · simp only [r, dite_eq_left hS, lt_min_iff, hε, true_and, Finset.lt_inf'_iff]
      exact fun α' hα' ↦ norm_sub_pos_iff.mpr (Finset.ne_of_mem_erase hα').symm
    · simp only [r, dite_eq_right hS]; exact hε
  have hr_le_ε : r ≤ ε := by
    by_cases hS : S.Nonempty
    · simp only [r, dite_eq_left hS]; exact min_le_left _ _
    · simp only [r, dite_eq_right hS]; exact le_rfl
  have hr_le_conj : ∀ α' : L, IsConjRoot K α α' → α ≠ α' → r ≤ ‖α - α'‖ := by
    intro α' hconj hne
    have hα'_root : α' ∈ S := by
      rw [Finset.mem_erase, Multiset.mem_toFinset, Polynomial.mem_roots (hf_mon.map _).ne_zero,
        IsRoot.def, eval_map, ← aeval_def]
      refine ⟨hne.symm, ?_⟩
      obtain ⟨q, hq⟩ := minpoly.dvd K α hα
      have hα'_min : Polynomial.aeval α' (minpoly K α) = 0 := by
        rw [isConjRoot_def.mp hconj]; exact minpoly.aeval K α'
      rw [hq, map_mul, hα'_min, zero_mul]
    by_cases hS : S.Nonempty
    · simp only [r, dite_eq_left hS]
      exact (min_le_right _ _).trans (Finset.inf'_le (fun z ↦ ‖α - z‖) hα'_root)
    · exact (hS ⟨α', hα'_root⟩).elim
  -- Step 2: Bound `‖g.eval α‖ < r ^ n` from coefficient proximity `δ = r ^ n / (n * M ^ n)`.
  let M : ℝ := max 1 ‖α‖
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := r ^ n / (n * M ^ n)
  refine ⟨δ, by positivity, fun {g} hg_mon hg_deg hg_close ↦ ?_⟩
  have hdiff_deg : ∀ i : ℕ, n ≤ i → (g - f).coeff i = 0 := fun i hi ↦ by
    rw [coeff_sub]; rcases eq_or_lt_of_le hi with rfl | hgt
    · rw [show g.coeff n = 1 from by rw [show n = g.natDegree from hg_deg.symm,
          hg_mon.coeff_natDegree],
        show f.coeff n = 1 from hf_mon.coeff_natDegree, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (hg_deg ▸ hgt), coeff_eq_zero_of_natDegree_lt hgt, sub_self]
  have hdeg_lt : (g - f).natDegree < n := by
    by_cases h0 : g - f = 0
    · simp [h0, hn_pos]
    · by_contra! hle
      exact (Polynomial.leadingCoeff_ne_zero.mpr h0) (hdiff_deg _ hle)
  have hgf_aeval : Polynomial.aeval α g =
    ∑ i ∈ Finset.range n, (g.coeff i - f.coeff i) • α ^ i := by
    rw [show Polynomial.aeval α g = Polynomial.aeval α (g - f) by rw [map_sub, hα, sub_zero],
      aeval_eq_sum_range' hdeg_lt]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [coeff_sub]
  have hnorm_g_lt : ‖Polynomial.aeval α g‖ < r ^ n := by
    rw [hgf_aeval]
    calc ‖∑ i ∈ Finset.range n, (g.coeff i - f.coeff i) • α ^ i‖
        ≤ ∑ i ∈ Finset.range n, ‖(g.coeff i - f.coeff i) • α ^ i‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.range n, ‖g.coeff i - f.coeff i‖ * ‖α‖ ^ i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.smul_def, norm_mul, norm_algebraMap',
            norm_pow]
      _ < ∑ _i ∈ Finset.range n, δ * M ^ n := by
          refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn_pos.ne')
            fun i hi ↦ ?_
          have hαi : ‖α‖ ^ i ≤ M ^ n :=
            (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) i).trans
              (pow_le_pow_right₀ (le_max_left _ _) (Finset.mem_range.mp hi).le)
          exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hg_close i) hαi (norm_nonneg _)
            (pow_pos hM_pos n)
      _ = r ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          simp only [δ]; field_simp [(by positivity : (n : ℝ) ≠ 0), (pow_pos hM_pos n).ne']
  -- Step 3: Extract a root `β` of `g` with `‖α - β‖ < r` and apply Krasner's lemma.
  have hsp_g : (g.map (algebraMap K L)).Splits := IsAlgClosed.splits _
  have hprod_g := hsp_g.eq_prod_roots; rw [hg_mon.map _, C_1, one_mul] at hprod_g
  have hcard_g : (g.map (algebraMap K L)).roots.card = n := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsp_g, hg_mon.natDegree_map, hg_deg]
  have hprod_norm : ‖Polynomial.aeval α g‖ =
      ((g.map (algebraMap K L)).roots.map fun β ↦ ‖α - β‖).prod := by
    have hev : Polynomial.aeval α g = ((g.map (algebraMap K L)).roots.map fun β ↦ α - β).prod := by
      rw [aeval_def, ← eval_map, hprod_g, eval_multiset_prod]; simp [Multiset.map_map]
    let N : L →*₀ ℝ :=
      { toFun := norm, map_zero' := norm_zero, map_one' := norm_one, map_mul' := norm_mul }
    change N (Polynomial.aeval α g) = _
    rw [hev, map_multiset_prod, Multiset.map_map]; rfl
  obtain ⟨β, hβ_mem, hβ_lt⟩ : ∃ β ∈ (g.map (algebraMap K L)).roots, ‖α - β‖ < r := by
    by_contra! hge
    have hge_prod : r ^ n ≤ ((g.map (algebraMap K L)).roots.map fun β ↦ ‖α - β‖).prod := by
      rw [show r ^ n = ((g.map (algebraMap K L)).roots.map fun _ ↦ r).prod by
        rw [Multiset.map_const', Multiset.prod_replicate, hcard_g]]
      exact Multiset.prod_map_le_prod_map₀ (fun _ ↦ r) (fun β ↦ ‖α - β‖)
        (fun _ _ ↦ hr_pos.le) (fun β hβ ↦ hge β hβ)
    linarith [hprod_norm ▸ hnorm_g_lt]
  have hβ_root : Polynomial.aeval β g = 0 := by
    rwa [Polynomial.mem_roots (hg_mon.map _).ne_zero, IsRoot.def, eval_map, ← aeval_def] at hβ_mem
  exact ⟨β, hβ_root, hβ_lt.trans_le hr_le_ε, krasnerLemma_closestConjugate_subextension
    (hf_sep.of_dvd (minpoly.dvd K α hα)) (IsAlgClosed.splits _) (Algebra.IsIntegral.isIntegral β)
    fun α' hconj hne ↦ hβ_lt.trans_le (hr_le_conj α' hconj hne)⟩

/-- **Subextension equality for irreducible perturbations**: if `f, g : K[X]` are both monic
irreducible of the same degree with `f` separable, then for sufficiently small coefficientwise
perturbations `g` of `f`, `g` has a root `β` with `‖α - β‖ < ε` and `K⟮α⟯ = K⟮β⟯`. -/
theorem subextension_eq_of_separable_irred_perturbation {K L : Type*} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] [NormedField L] [NormedAlgebra K L]
    [Algebra.IsAlgebraic K L] [IsAlgClosed L] {f : K[X]} (hf_mon : f.Monic)
    (hf_irred : Irreducible f) (hf_sep : f.Separable) (α : L) (hα : Polynomial.aeval α f = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {g : K[X]}, g.Monic → Irreducible g → g.natDegree = f.natDegree →
      (∀ i : ℕ, ‖g.coeff i - f.coeff i‖ < δ) →
      ∃ β : L, Polynomial.aeval β g = 0 ∧ ‖α - β‖ < ε ∧ K⟮α⟯ = K⟮β⟯ := by
  obtain ⟨δ, hδ_pos, hpert⟩ := exists_root_near_of_separable_perturbation hf_mon hf_sep α hα hε
  refine ⟨δ, hδ_pos, fun {g} hg_mon hg_irred hg_deg hg_close ↦ ?_⟩
  obtain ⟨β, hβ, hdist, hle⟩ := hpert hg_mon hg_deg hg_close
  have hfin_eq : Module.finrank K K⟮α⟯ = Module.finrank K K⟮β⟯ := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α),
      IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral β),
      ← minpoly.eq_of_irreducible_of_monic hf_irred hα hf_mon,
      ← minpoly.eq_of_irreducible_of_monic hg_irred hβ hg_mon, hg_deg]
  have : FiniteDimensional K K⟮β⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral β)
  exact ⟨β, hβ, hdist, IntermediateField.eq_of_le_of_finrank_eq hle hfin_eq⟩

private theorem norm_two_padic5 :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    ‖(2 : ℚ_[5])‖ = 1 := by
  intro _
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  change ‖(((2 : ℕ) : ℚ) : ℚ_[5])‖ = 1
  rw [Padic.eq_padicNorm, padicNorm.padicNorm_of_prime_of_ne (p := 5) (q := 2) (by decide)]
  norm_num

private theorem not_isSquare_two_padic5 :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    ¬ IsSquare (2 : ℚ_[5]) := by
  intro _; rintro ⟨u, hu⟩
  have h2 : ‖(2 : ℚ_[5])‖ = 1 := norm_two_padic5
  have hnorm_u : ‖u‖ = 1 := by
    have : ‖u‖ ^ 2 = 1 := by rw [← norm_pow, sq, ← hu, h2]
    nlinarith [norm_nonneg u]
  let uZ : ℤ_[5] := ⟨u, hnorm_u.le⟩
  have hsq : (uZ ^ 2 : ℤ_[5]) = 2 := Subtype.ext (by change u ^ 2 = 2; linear_combination -hu)
  have hmod : (PadicInt.toZMod uZ) ^ 2 = 2 := by
    simpa only [map_pow, map_ofNat] using congrArg PadicInt.toZMod hsq
  exact (by decide : ∀ z : ZMod 5, z ^ 2 ≠ 2) _ hmod

-- Concrete Krasner check over `ℚ_[5]`: in `L = AlgebraicClosure ℚ_[5]`, adjoining a root of
-- `X ^ 2 - 27` (`27 = 2 + 5 ^ 2`) yields the same quadratic extension `ℚ_[5](√2) = ℚ_[5](√27)`.
example :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let L := AlgebraicClosure ℚ_[5]
    let : NontriviallyNormedField L := spectralNorm.nontriviallyNormedField ℚ_[5] L
    let : NormedAlgebra ℚ_[5] L := spectralNorm.normedAlgebra ℚ_[5] L
    ∃ α β : L, α ^ 2 = 2 ∧ β ^ 2 = 27 ∧ ‖α - β‖ < 1 ∧ ℚ_[5]⟮α⟯ = ℚ_[5]⟮β⟯ := by
  intro _ L _ _
  have : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[5]
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let f : (ℚ_[5])[X] := X ^ 2 - C 2
  have hf_mon : f.Monic := monic_X_pow_sub_C 2 (by decide)
  have hf_deg : f.natDegree = 2 := natDegree_X_pow_sub_C (n := 2) (a := (2 : ℚ_[5]))
  have hf_irred : Irreducible f := by
    rw [Monic.irreducible_iff_natDegree' hf_mon]
    refine ⟨fun h ↦ by have := congrArg natDegree h; rw [hf_deg, natDegree_one] at this; omega,
      fun p q _ hq hpq hmem ↦ ?_⟩
    rw [hf_deg, Finset.mem_Ioc] at hmem
    have hq1 : q.natDegree = 1 := by omega
    have hq_eq : q = X + C (q.coeff 0) := by
      have h1 := eq_X_add_C_of_natDegree_le_one hq1.le
      rwa [← hq1, hq.coeff_natDegree, C_1, one_mul] at h1
    have hsq : (-q.coeff 0) * (-q.coeff 0) = 2 := by
      simpa [f, eval_sub, eval_pow, sub_eq_zero, sq] using
        (show f.eval (-q.coeff 0) = 0 by rw [← hpq, hq_eq]; simp)
    exact not_isSquare_two_padic5 ⟨-q.coeff 0, hsq.symm⟩
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero L f
    (by rw [degree_eq_natDegree hf_mon.ne_zero, hf_deg]; norm_num)
  have hα2 : α ^ 2 = 2 := by simpa [f, map_ofNat, sub_eq_zero] using hα
  let g : (ℚ_[5])[X] := X ^ 2 - C 27
  have hg_mon : g.Monic := monic_X_pow_sub_C 27 (by decide)
  have hg_deg : g.natDegree = 2 := natDegree_X_pow_sub_C (n := 2) (a := (27 : ℚ_[5]))
  obtain ⟨β₀, hβ₀⟩ := IsAlgClosed.exists_aeval_eq_zero L g
    (by rw [degree_eq_natDegree hg_mon.ne_zero, hg_deg]; norm_num)
  have hβ₀2 : β₀ ^ 2 = 27 := by simpa [g, map_ofNat, sub_eq_zero] using hβ₀
  have hnorm2 : ‖(2 : ℚ_[5])‖ = 1 := norm_two_padic5
  have hnorm27 : ‖(27 : ℚ_[5])‖ = 1 := by
    change ‖(((27 : ℤ) : ℚ) : ℚ_[5])‖ = 1
    rw [Padic.eq_padicNorm]; exact_mod_cast (padicNorm.int_eq_one_iff (p := 5) 27).mpr (by decide)
  have hnormα : ‖α‖ = 1 := by
    have : ‖α‖ ^ 2 = 1 := by
      rw [← norm_pow, hα2, ← map_ofNat (algebraMap ℚ_[5] L) 2, norm_algebraMap', hnorm2]
    nlinarith [norm_nonneg α]
  have hnormβ : ‖β₀‖ = 1 := by
    have : ‖β₀‖ ^ 2 = 1 := by
      rw [← norm_pow, hβ₀2, ← map_ofNat (algebraMap ℚ_[5] L) 27, norm_algebraMap', hnorm27]
    nlinarith [norm_nonneg β₀]
  have hnorm5 : ‖(5 : ℚ_[5])‖ = (1 : ℝ) / 5 := by
    change ‖(((5 : ℕ) : ℚ) : ℚ_[5])‖ = (1 : ℝ) / 5
    rw [Padic.eq_padicNorm, padicNorm.padicNorm_p_of_prime]; norm_num
  have hnorm25 : ‖(25 : ℚ_[5])‖ = (1 : ℝ) / 25 := by
    rw [show (25 : ℚ_[5]) = (5 : ℚ_[5]) ^ 2 by norm_num, norm_pow, hnorm5]; norm_num
  have hprod_diff : ‖α - β₀‖ * ‖α + β₀‖ = (1 : ℝ) / 25 := by
    rw [← norm_mul, show (α - β₀) * (α + β₀) = α ^ 2 - β₀ ^ 2 by ring, hα2, hβ₀2,
      show (2 : L) - 27 = algebraMap ℚ_[5] L (-25) by rw [map_neg, map_ofNat]; norm_num,
      norm_algebraMap', norm_neg, hnorm25]
  have hsum_max : max ‖α - β₀‖ ‖α + β₀‖ = 1 := by
    have h2β_norm : ‖2 * β₀‖ = 1 := by
      rw [norm_mul, ← map_ofNat (algebraMap ℚ_[5] L) 2, norm_algebraMap', hnorm2, hnormβ, mul_one]
    have hle1 : ‖α - β₀‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max α (-β₀)).trans_eq
        (by rw [norm_neg, hnormα, hnormβ, max_self])
    have hle2 : ‖α + β₀‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max α β₀).trans_eq (by rw [hnormα, hnormβ, max_self])
    have hge1 : 1 ≤ max ‖α - β₀‖ ‖α + β₀‖ := by
      calc 1 = ‖2 * β₀‖ := h2β_norm.symm
        _ = ‖(α + β₀) + (-(α - β₀))‖ := by congr 1; ring
        _ ≤ max ‖α + β₀‖ ‖-(α - β₀)‖ := IsUltrametricDist.norm_add_le_max _ _
        _ = max ‖α - β₀‖ ‖α + β₀‖ := by rw [norm_neg, max_comm]
    exact le_antisymm (max_le hle1 hle2) hge1
  obtain ⟨β, hβ2, hdist⟩ : ∃ β : L, β ^ 2 = 27 ∧ ‖α - β‖ < 1 := by
    rcases le_or_gt ‖α - β₀‖ ‖α + β₀‖ with h | h
    · rw [(max_eq_right h).symm.trans hsum_max, mul_one] at hprod_diff
      exact ⟨β₀, hβ₀2, hprod_diff.symm ▸ by norm_num⟩
    · rw [(max_eq_left h.le).symm.trans hsum_max, one_mul] at hprod_diff
      exact ⟨-β₀, by rw [neg_sq]; exact hβ₀2,
        by rw [sub_neg_eq_add]; exact hprod_diff.symm ▸ by norm_num⟩
  have hmin_α : minpoly ℚ_[5] α = f := (minpoly.eq_of_irreducible_of_monic hf_irred hα hf_mon).symm
  have hconj : ∀ α' : L, IsConjRoot ℚ_[5] α α' → α ≠ α' → ‖α - β‖ < ‖α - α'‖ := fun α' hc hne ↦ by
    have hr : α' ^ 2 = 2 := by
      have : Polynomial.aeval α' f = 0 := by
        rw [← hmin_α, isConjRoot_def.mp hc]; exact minpoly.aeval _ _
      simpa [f, map_ofNat, sub_eq_zero] using this
    have hneg : α' = -α := by
      rcases mul_eq_zero.mp (show (α' - α) * (α' + α) =
        0 by linear_combination hr - hα2) with h0 | h0
      · exact (hne (sub_eq_zero.mp h0).symm).elim
      · exact eq_neg_of_add_eq_zero_left h0
    rw [hneg, sub_neg_eq_add, ← two_mul, norm_mul,
      ← map_ofNat (algebraMap ℚ_[5] L) 2, norm_algebraMap', hnorm2, hnormα, mul_one]
    exact hdist
  have hle_field : ℚ_[5]⟮α⟯ ≤ ℚ_[5]⟮β⟯ :=
    krasnerLemma_closestConjugate_subextension (hmin_α ▸ hf_irred.separable) (IsAlgClosed.splits _)
      (Algebra.IsIntegral.isIntegral β) hconj
  have hdeg_α : Module.finrank ℚ_[5] ℚ_[5]⟮α⟯ = 2 := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α), hmin_α, hf_deg]
  have hdeg_β : Module.finrank ℚ_[5] ℚ_[5]⟮β⟯ ≤ 2 := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral β)]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ_[5] β (by
      simp [g, map_ofNat, hβ2])) hg_mon.ne_zero).trans_eq hg_deg
  have : FiniteDimensional ℚ_[5] ℚ_[5]⟮β⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral β)
  have hfin_α : Module.finrank ℚ_[5] ℚ_[5]⟮α⟯ ≤ Module.finrank ℚ_[5] ℚ_[5]⟮β⟯ :=
    (IntermediateField.inclusion hle_field).toLinearMap.finrank_le_finrank_of_injective
      (IntermediateField.inclusion hle_field).injective
  exact ⟨α, β, hα2, hβ2, hdist, IntermediateField.eq_of_le_of_finrank_eq hle_field (by omega)⟩

end KrasnerAndRootContinuity

end PaperLib.FieldTheory.Valuation
