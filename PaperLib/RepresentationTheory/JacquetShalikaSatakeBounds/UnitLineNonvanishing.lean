module

public import PaperLib.RepresentationTheory.JacquetShalikaSatakeBounds.IsobaricPositivity

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Meromorphic.Conj
import TauCeti.NumberTheory.LSeries.ThreeFourOne

/-!
# $\mathrm{Re}(s) = 1$ Euler-Product Nonvanishing for Dedekind Zeta, Standard, and Rankin--Selberg
L-Functions

This module establishes the global Jacquet--Shalika nonvanishing theorems on $\mathrm{Re}(s) = 1$:

1. **Unconditional Dedekind zeta nonvanishing and prime norm divergence**:
   the $3$-$4$-$1$ inequality `threeFourOne_partialDedekindZetaHalfPlane_ge_one`, unconditional
   nonvanishing `partialDedekindZetaHalfPlane_ne_zero_of_one_le_re` and
   `partialDedekindZetaRat_ne_zero_of_one_le_re`, and divergence
   `not_summable_inv_absNorm_primes` / `not_summable_inv_absNorm_all_primes` of
   $\sum_{\mathfrak{p} \notin S} \mathrm{N}\mathfrak{p}^{-1}$.
2. **Jacquet--Shalika nonvanishing on $\mathrm{Re}(s) = 1$**:
   abscissa lower bound `inv_rank_le_abscissaOfAbsConv_self_star` ($1/n \le \sigma_a$),
   Landau pole-cancellation impossibility `landau_pole_cancellation_impossibility`,
   Shahidi-style $1$-$4$-$2$-$2$ nonvanishing `jacquetShalika_standardL_ne_zero_on_line_one`,
   general Rankin--Selberg nonvanishing `jacquetShalika_rankinSelbergL_ne_zero_on_line_one` for
   all $t \in \mathbb{R}$, and specializations `jacquetShalika_standardL_ne_zero_at_one` and
   `jacquetShalika_standardL_ne_zero_on_line_one_rat`.

## Scope notes

Self-contained under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace JacquetShalika

open Complex Finset Filter IsDedekindDomain MvPolynomial NumberField
open scoped BigOperators ComplexOrder NNReal Topology nonZeroDivisors

/-! ### Section 1: Unconditional Dedekind Zeta Nonvanishing and Prime Norm Divergence -/

section DedekindZetaNonvanishing

private lemma tendsto_ofReal_nhdsGT_one_nhdsNE_one :
    Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun _ hσ ↦ Set.mem_compl_singleton_iff.mpr
      (Complex.ofReal_ne_one.mpr (ne_of_gt (Set.mem_Ioi.mp hσ))))

private lemma tendsto_sub_one_mul_partialDedekindZeta_nhdsGT_one
    (F : Type*) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Tendsto (fun σ : ℝ ↦ ((σ : ℂ) - 1) * partialDedekindZetaHalfPlane F S (σ : ℂ))
      (𝓝[>] 1) (𝓝 (partialDedekindZetaResidue F S : ℂ)) :=
  (meromorphicAt_partialDedekindZetaHalfPlane_one F S).choose_spec.2.2.2.2.2.comp
    tendsto_ofReal_nhdsGT_one_nhdsNE_one

private lemma abscissaOfAbsConv_one_le_one (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    LSeries.abscissaOfAbsConv (TauCeti.normCoeff F (unramifiedRankinEulerData F
      (fun _ (_ : Fin 1) ↦ (1 : ℂ)) (fun _ (_ : Fin 1) ↦ (1 : ℂ))
      S).toIdealArithmeticFunction) ≤ 1 := by
  let A1 : HeightOneSpectrum (𝓞 F) → Fin 1 → ℂ := fun _ _ ↦ 1
  have hstar : (fun p (j : Fin 1) ↦ star (A1 p j)) = A1 := by ext p j; simp [A1]
  have hA1_bd : ∀ p ∉ S, ∀ i : Fin 1,
      ‖A1 p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ) := by
    intro p _ _
    have hp1 : (1 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by
      exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm p).le
    simpa [A1] using Real.one_le_rpow hp1 (by norm_num)
  have hdiff : DifferentiableOn ℂ (partialDedekindZetaHalfPlane F S) {s : ℂ | 1 < s.re} := by
    refine (differentiableOn_partialDedekindZetaHalfPlane_compl F S).mono fun z hz ↦ ?_
    have hzre : (1 : ℝ) < z.re := hz
    have hfr : (0 : ℝ) < 1 / (Module.finrank ℚ F : ℝ) :=
      one_div_pos.mpr (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))
    refine ⟨?_, fun hz1 ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq]; linarith
    · rw [hz1, Complex.one_re] at hzre; exact lt_irrefl 1 hzre
  have heq : ∀ s : ℂ, 2 < s.re → partialDedekindZetaHalfPlane F S s =
      partialRankinDirichlet F A1 (fun p j ↦ star (A1 p j)) S s := fun s hs ↦ by
    rw [hstar, partialDedekindZetaHalfPlane_eq_partialRankinDirichlet_one F S
      (lt_trans one_lt_two hs)]
  have hres := abscissaOfAbsConv_self_le_one_of_differentiableOn F A1 S hA1_bd hdiff heq
  rw [hstar] at hres
  exact hres

private lemma summable_idealTerm_one_of_one_lt_re (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) {s : ℂ} (hs : 1 < s.re) :
    Summable (TauCeti.idealTerm F (unramifiedRankinEulerData F
      (fun _ (_ : Fin 1) ↦ (1 : ℂ)) (fun _ (_ : Fin 1) ↦ (1 : ℂ))
      S).toIdealArithmeticFunction s) := by
  let A1 : HeightOneSpectrum (𝓞 F) → Fin 1 → ℂ := fun _ _ ↦ 1
  have hstar : (fun p (j : Fin 1) ↦ star (A1 p j)) = A1 := by ext p j; simp [A1]
  have hLS : LSeriesSummable (TauCeti.normCoeff F
      (unramifiedRankinEulerData F A1 A1 S).toIdealArithmeticFunction) s :=
    _root_.LSeriesSummable_of_abscissaOfAbsConv_lt_re
      (lt_of_le_of_lt (abscissaOfAbsConv_one_le_one F S)
        (EReal.coe_lt_coe_iff.mpr (by simpa using hs)))
  have hnn : ∀ I, 0 ≤ (unramifiedRankinEulerData F A1 A1 S).toIdealArithmeticFunction I := by
    have h := unramifiedRankinEulerData_self_star_nonneg F A1 S
    rwa [hstar] at h
  exact TauCeti.summable_idealTerm_of_nonneg F _ hnn hLS

private lemma summable_globalSelfLogRealTerm_one_of_one_lt (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) {σ : ℝ} (hσ : 1 < σ) :
    Summable (globalSelfLogRealTerm F (fun _ (_ : Fin 1) ↦ (1 : ℂ)) S σ) := by
  let A1 : HeightOneSpectrum (𝓞 F) → Fin 1 → ℂ := fun _ _ ↦ 1
  have hstar : (fun p (j : Fin 1) ↦ star (A1 p j)) = A1 := by ext p j; simp [A1]
  have hid := summable_idealTerm_one_of_one_lt_re F S (s := (σ : ℂ)) (by simpa using hσ)
  change Summable (TauCeti.idealTerm F
    (unramifiedRankinEulerData F A1 A1 S).toIdealArithmeticFunction (σ : ℂ)) at hid
  nth_rw 2 [← hstar] at hid
  refine summable_globalSelfLogRealTerm_of_idealTerm_summable F A1 S hid fun p _ _ _ ↦ ?_
  have hp1 : (1 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p
  simpa [A1] using Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)

private lemma exp_tsum_globalRankinLogTerm_one (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (∑' pm, globalRankinLogTerm F (fun _ (_ : Fin 1) ↦ (1 : ℂ))
        (fun _ (_ : Fin 1) ↦ (1 : ℂ)) S s pm) =
      partialDedekindZetaHalfPlane F S s := by
  let A1 : HeightOneSpectrum (𝓞 F) → Fin 1 → ℂ := fun _ _ ↦ 1
  have hlog := summable_globalSelfLogRealTerm_one_of_one_lt F S hs
  have hb : ∀ p ∉ S, ∀ i j : Fin 1,
      ‖A1 p i * A1 p j * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)‖ < 1 := fun p _ _ _ ↦ by
    have hp1 : (1 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p
    have hp0 : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) := zero_lt_one.trans hp1
    rw [show A1 p 0 = 1 from rfl, one_mul, one_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hp0, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  rw [partialDedekindZetaHalfPlane_eq_partialRankinDirichlet_one F S hs]
  exact (exp_tsum_globalRankinLogTerm_eq_partialRankinDirichlet F A1 A1 S
    (summable_idealTerm_one_of_one_lt_re F S hs) hlog hlog hb).1

/-- Classical $3$-$4$-$1$ Mertens inequality for the partial Dedekind zeta function
$\zeta_F^S$: for every $\sigma > 1$ and $t \in \mathbb{R}$,
$1 \le \|\zeta_F^S(\sigma)\|^3 \|\zeta_F^S(\sigma + it)\|^4 \|\zeta_F^S(\sigma + 2it)\|$. -/
theorem threeFourOne_partialDedekindZetaHalfPlane_ge_one (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖partialDedekindZetaHalfPlane F S (σ : ℂ)‖ ^ 3 *
        ‖partialDedekindZetaHalfPlane F S ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 *
        ‖partialDedekindZetaHalfPlane F S ((σ : ℂ) + 2 * (t : ℂ) * Complex.I)‖ := by
  let A1 : HeightOneSpectrum (𝓞 F) → Fin 1 → ℂ := fun _ _ ↦ 1
  have hlogσ := summable_globalSelfLogRealTerm_one_of_one_lt F S hσ
  have hs0 : Summable (globalRankinLogTerm F A1 A1 S (σ : ℂ)) :=
    summable_globalRankinLogTerm_of_self_summable F A1 A1 S (σ : ℂ) hlogσ hlogσ
  have hs1 : Summable (globalRankinLogTerm F A1 A1 S ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    summable_globalRankinLogTerm_of_self_summable F A1 A1 S _
      (by simpa using hlogσ) (by simpa using hlogσ)
  have hs2 : Summable (globalRankinLogTerm F A1 A1 S ((σ : ℂ) + 2 * (t : ℂ) * Complex.I)) :=
    summable_globalRankinLogTerm_of_self_summable F A1 A1 S _
      (by simpa using hlogσ) (by simpa using hlogσ)
  have hcomb_nn : ∀ pm : {p : HeightOneSpectrum (𝓞 F) // p ∉ S} × ℕ+,
      0 ≤ 3 * (globalRankinLogTerm F A1 A1 S (σ : ℂ) pm).re +
          4 * (globalRankinLogTerm F A1 A1 S ((σ : ℂ) + (t : ℂ) * Complex.I) pm).re +
          (globalRankinLogTerm F A1 A1 S ((σ : ℂ) + 2 * (t : ℂ) * Complex.I) pm).re := by
    intro ⟨p, m⟩
    have hp0 : (0 : ℝ) < (Ideal.absNorm p.1.asIdeal : ℝ) :=
      Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm p.1))
    let q : ℝ := (Ideal.absNorm p.1.asIdeal : ℝ)
    let r : ℝ := (m.1 : ℝ)⁻¹ * (q ^ (-σ)) ^ m.1
    let z : ℂ := ((q : ℂ) ^ (-(t : ℂ) * Complex.I)) ^ m.1
    have hr_nn : 0 ≤ r := by positivity
    have hz_norm : ‖z‖ ≤ 1 := by
      rw [norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hp0]
      simp
    have hp1_sum : satakePowerSum (A1 p.1) m.1 = 1 := by simp [satakePowerSum_def, A1]
    have hpow : ∀ k : ℕ, globalRankinLogTerm F A1 A1 S
        ((σ : ℂ) + (k : ℂ) * ((t : ℂ) * Complex.I)) (p, m) = (r : ℂ) * z ^ k := by
      intro k
      rw [globalRankinLogTerm_def, localRankinLogTerm_def, hp1_sum, one_mul, one_div]
      have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
      have hc : ((Ideal.absNorm p.1.asIdeal : ℂ) ^
          (-((σ : ℂ) + (k : ℂ) * ((t : ℂ) * Complex.I)))) ^ m.1 =
          ((q ^ (-σ) : ℝ) : ℂ) ^ m.1 * z ^ k := by
        change ((q : ℂ) ^ (-((σ : ℂ) + (k : ℂ) * ((t : ℂ) * Complex.I)))) ^ (m : ℕ) =
          ((q ^ (-σ) : ℝ) : ℂ) ^ (m : ℕ) * (((q : ℂ) ^ (-(t : ℂ) * Complex.I)) ^ (m : ℕ)) ^ k
        have hq_real : ((q ^ (-σ) : ℝ) : ℂ) = (q : ℂ) ^ (-((σ : ℝ) : ℂ)) := by
          rw [Complex.ofReal_cpow hp0.le, Complex.ofReal_neg]
        rw [hq_real, Complex.cpow_def_of_ne_zero hq_ne, Complex.cpow_def_of_ne_zero hq_ne,
          Complex.cpow_def_of_ne_zero hq_ne]
        simp_rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        ring
      rw [hc]
      dsimp [r]
      push_cast
      ring
    have h0 : (globalRankinLogTerm F A1 A1 S (σ : ℂ) (p, m)).re = r := by
      have := hpow 0
      simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one] at this
      rw [this, Complex.ofReal_re]
    have h1 : (globalRankinLogTerm F A1 A1 S ((σ : ℂ) + (t : ℂ) * Complex.I) (p, m)).re =
        r * z.re := by
      have := hpow 1
      simp only [Nat.cast_one, one_mul, pow_one] at this
      rw [this, Complex.re_ofReal_mul]
    have h2 : (globalRankinLogTerm F A1 A1 S ((σ : ℂ) + 2 * (t : ℂ) * Complex.I) (p, m)).re =
        r * (z ^ 2).re := by
      have harg := hpow 2
      simp only [Nat.cast_ofNat] at harg
      rw [show (σ : ℂ) + 2 * (t : ℂ) * Complex.I = (σ : ℂ) + 2 * ((t : ℂ) * Complex.I) by ring,
        harg, Complex.re_ofReal_mul]
    rw [h0, h1, h2]
    have h341 := TauCeti.LSeries.threeFourOneCombination_nonneg hz_norm
    rw [TauCeti.LSeries.threeFourOneCombination_def] at h341
    calc 0 ≤ r * (3 + 4 * z.re + (z ^ 2).re) := mul_nonneg hr_nn h341
      _ = 3 * r + 4 * (r * z.re) + r * (z ^ 2).re := by ring
  have hs0_re : Summable (fun pm ↦ (globalRankinLogTerm F A1 A1 S (σ : ℂ) pm).re) :=
    Complex.reCLM.summable hs0
  have hs1_re : Summable (fun pm ↦
      (globalRankinLogTerm F A1 A1 S ((σ : ℂ) + (t : ℂ) * Complex.I) pm).re) :=
    Complex.reCLM.summable hs1
  have hs2_re : Summable (fun pm ↦
      (globalRankinLogTerm F A1 A1 S ((σ : ℂ) + 2 * (t : ℂ) * Complex.I) pm).re) :=
    Complex.reCLM.summable hs2
  have hsum_nn : 0 ≤ 3 * (∑' pm, (globalRankinLogTerm F A1 A1 S (σ : ℂ) pm).re) +
      4 * (∑' pm, (globalRankinLogTerm F A1 A1 S ((σ : ℂ) + (t : ℂ) * Complex.I) pm).re) +
      (∑' pm, (globalRankinLogTerm F A1 A1 S ((σ : ℂ) + 2 * (t : ℂ) * Complex.I) pm).re) := by
    have htsum_eq :
        3 * (∑' pm, (globalRankinLogTerm F A1 A1 S (σ : ℂ) pm).re) +
          4 * (∑' pm, (globalRankinLogTerm F A1 A1 S ((σ : ℂ) + (t : ℂ) * Complex.I) pm).re) +
          (∑' pm, (globalRankinLogTerm F A1 A1 S ((σ : ℂ) + 2 * (t : ℂ) * Complex.I) pm).re) =
        ∑' pm, (3 * (globalRankinLogTerm F A1 A1 S (σ : ℂ) pm).re +
          4 * (globalRankinLogTerm F A1 A1 S ((σ : ℂ) + (t : ℂ) * Complex.I) pm).re +
          (globalRankinLogTerm F A1 A1 S ((σ : ℂ) + 2 * (t : ℂ) * Complex.I) pm).re) := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← (hs0_re.mul_left 3).tsum_add (hs1_re.mul_left 4),
        ← ((hs0_re.mul_left 3).add (hs1_re.mul_left 4)).tsum_add hs2_re]
    rw [htsum_eq]
    exact tsum_nonneg hcomb_nn
  have hnorm_exp : ∀ s : ℂ, 1 < s.re →
      ‖partialDedekindZetaHalfPlane F S s‖ =
        Real.exp (∑' pm, (globalRankinLogTerm F A1 A1 S s pm).re) := fun s hs ↦ by
    have hsum : Summable (globalRankinLogTerm F A1 A1 S s) :=
      summable_globalRankinLogTerm_of_self_summable F A1 A1 S s
        (summable_globalSelfLogRealTerm_one_of_one_lt F S hs)
        (summable_globalSelfLogRealTerm_one_of_one_lt F S hs)
    rw [← exp_tsum_globalRankinLogTerm_one F S hs, Complex.norm_exp, ← Complex.reCLM_apply,
      Complex.reCLM.map_tsum hsum]
    rfl
  rw [hnorm_exp (σ : ℂ) (by simpa using hσ),
    hnorm_exp ((σ : ℂ) + (t : ℂ) * Complex.I) (by simpa using hσ),
    hnorm_exp ((σ : ℂ) + 2 * (t : ℂ) * Complex.I) (by simpa using hσ),
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  simpa using Real.one_le_exp hsum_nn

/-- Unconditional nonvanishing of the partial Dedekind zeta function $\zeta_F^S(s)$ on
$\mathrm{Re}(s) \ge 1$ ($s \ne 1$). -/
theorem partialDedekindZetaHalfPlane_ne_zero_of_one_le_re (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) :
    partialDedekindZetaHalfPlane F S s ≠ 0 := by
  rcases lt_or_eq_of_le hs with hs_lt | hs_eq
  · rw [← exp_tsum_globalRankinLogTerm_one F S hs_lt]
    exact Complex.exp_ne_zero _
  · intro hzero
    let t : ℝ := s.im
    have hs_form : s = 1 + (t : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [← hs_eq]
      · simp [t]
    have ht_ne : t ≠ 0 := by
      intro ht0
      apply hs1
      rw [hs_form, ht0]
      simp
    have hs2_ne : (1 : ℂ) + 2 * (t : ℂ) * Complex.I ≠ 1 := by
      intro h
      have him : 2 * t = 0 := by simpa [mul_assoc] using congrArg Complex.im h
      exact ht_ne (by linarith)
    let Ω : Set ℂ := {z : ℂ | 1 - 1 / (Module.finrank ℚ F : ℝ) < z.re} \ {1}
    have hΩ_open : IsOpen Ω :=
      (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
    have hfr : (0 : ℝ) < 1 / (Module.finrank ℚ F : ℝ) :=
      one_div_pos.mpr (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)))
    have hsΩ : s ∈ Ω := ⟨by simp only [Set.mem_ofPred_eq, ← hs_eq]; linarith, hs1⟩
    have hre2 : ((1 : ℂ) + 2 * (t : ℂ) * Complex.I).re = 1 := by simp [mul_assoc]
    have hs2Ω : (1 : ℂ) + 2 * (t : ℂ) * Complex.I ∈ Ω :=
      ⟨by simp only [Set.mem_ofPred_eq, hre2]; linarith, hs2_ne⟩
    have hdiff_s : DifferentiableAt ℂ (partialDedekindZetaHalfPlane F S) s :=
      (differentiableOn_partialDedekindZetaHalfPlane_compl F S s hsΩ).differentiableAt
        (hΩ_open.mem_nhds hsΩ)
    have hcont_s2 : ContinuousAt (partialDedekindZetaHalfPlane F S)
        ((1 : ℂ) + 2 * (t : ℂ) * Complex.I) :=
      ((differentiableOn_partialDedekindZetaHalfPlane_compl F S _ hs2Ω).differentiableAt
        (hΩ_open.mem_nhds hs2Ω)).continuousAt
    have htend_res := tendsto_sub_one_mul_partialDedekindZeta_nhdsGT_one F S
    have htend_deriv : Tendsto (fun σ : ℝ ↦
          partialDedekindZetaHalfPlane F S ((σ : ℂ) + (t : ℂ) * Complex.I) / ((σ : ℂ) - 1))
        (𝓝[>] 1) (𝓝 (deriv (partialDedekindZetaHalfPlane F S) s)) := by
      let g : ℝ → ℂ := fun σ ↦ (σ : ℂ) + (t : ℂ) * Complex.I
      have hg_cont : ContinuousAt g 1 :=
        (Complex.continuous_ofReal.add continuous_const).continuousAt
      have hg_tend : Tendsto g (𝓝[>] (1 : ℝ)) (𝓝 s) := by
        simpa [g, hs_form] using hg_cont.tendsto.mono_left nhdsWithin_le_nhds
      have hg_ne : ∀ᶠ σ : ℝ in 𝓝[>] 1, g σ ∈ ({s}ᶜ : Set ℂ) :=
        eventually_mem_nhdsWithin.mono fun σ hσ heq ↦ by
          have hre := congrArg Complex.re heq
          simp only [g, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, ← hs_eq] at hre
          exact (ne_of_gt (Set.mem_Ioi.mp hσ)) hre
      have hsl := (hdiff_s.hasDerivAt).tendsto_slope.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g hg_tend hg_ne)
      refine hsl.congr' (eventually_mem_nhdsWithin.mono fun σ _ ↦ ?_)
      simp only [Function.comp_apply, slope_def_field, g, hzero, sub_zero]
      congr 1
      rw [hs_form]
      ring
    have htend_s2 : Tendsto (fun σ : ℝ ↦
          partialDedekindZetaHalfPlane F S ((σ : ℂ) + 2 * (t : ℂ) * Complex.I))
        (𝓝[>] 1) (𝓝 (partialDedekindZetaHalfPlane F S ((1 : ℂ) + 2 * (t : ℂ) * Complex.I))) := by
      have hg2 : ContinuousAt (fun σ : ℝ ↦ (σ : ℂ) + 2 * (t : ℂ) * Complex.I) 1 :=
        (Complex.continuous_ofReal.add continuous_const).continuousAt
      exact hcont_s2.tendsto.comp (by simpa using hg2.tendsto.mono_left nhdsWithin_le_nhds)
    have htend_norm : Tendsto (fun σ : ℝ ↦
          ((σ - 1) * ‖partialDedekindZetaHalfPlane F S (σ : ℂ)‖) ^ 3 *
            (‖partialDedekindZetaHalfPlane F S ((σ : ℂ) + (t : ℂ) * Complex.I)‖ / (σ - 1)) ^ 4 *
            ‖partialDedekindZetaHalfPlane F S ((σ : ℂ) + 2 * (t : ℂ) * Complex.I)‖)
        (𝓝[>] 1)
        (𝓝 (‖(partialDedekindZetaResidue F S : ℂ)‖ ^ 3 *
          ‖deriv (partialDedekindZetaHalfPlane F S) s‖ ^ 4 *
          ‖partialDedekindZetaHalfPlane F S ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)‖)) := by
      have h1 : Tendsto (fun σ : ℝ ↦ (σ - 1) * ‖partialDedekindZetaHalfPlane F S (σ : ℂ)‖)
          (𝓝[>] 1) (𝓝 ‖(partialDedekindZetaResidue F S : ℂ)‖) := by
        refine htend_res.norm.congr' (eventually_mem_nhdsWithin.mono fun σ hσ ↦ ?_)
        have hσ1 : 0 ≤ σ - 1 := sub_nonneg.mpr (Set.mem_Ioi.mp hσ).le
        rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg hσ1]
      have h2 : Tendsto (fun σ : ℝ ↦
            ‖partialDedekindZetaHalfPlane F S ((σ : ℂ) + (t : ℂ) * Complex.I)‖ / (σ - 1))
          (𝓝[>] 1) (𝓝 ‖deriv (partialDedekindZetaHalfPlane F S) s‖) := by
        refine htend_deriv.norm.congr' (eventually_mem_nhdsWithin.mono fun σ hσ ↦ ?_)
        have hσ1 : 0 ≤ σ - 1 := sub_nonneg.mpr (Set.mem_Ioi.mp hσ).le
        rw [norm_div, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg hσ1]
      exact ((h1.pow 3).mul (h2.pow 4)).mul htend_s2.norm
    let C : ℝ := ‖(partialDedekindZetaResidue F S : ℂ)‖ ^ 3 *
      ‖deriv (partialDedekindZetaHalfPlane F S) s‖ ^ 4 *
      ‖partialDedekindZetaHalfPlane F S ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)‖
    have hbd : ∀ᶠ σ : ℝ in 𝓝[>] 1,
        ((σ - 1) * ‖partialDedekindZetaHalfPlane F S (σ : ℂ)‖) ^ 3 *
          (‖partialDedekindZetaHalfPlane F S ((σ : ℂ) + (t : ℂ) * Complex.I)‖ / (σ - 1)) ^ 4 *
          ‖partialDedekindZetaHalfPlane F S ((σ : ℂ) + 2 * (t : ℂ) * Complex.I)‖ < C + 1 :=
      htend_norm (Iio_mem_nhds (lt_add_one C))
    have hC0 : 0 ≤ C := by positivity
    have hsmall : ∀ᶠ σ : ℝ in 𝓝[>] 1, σ < 1 + (C + 2)⁻¹ :=
      nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_of_pos_right 1 (by positivity)))
    obtain ⟨σ, hσ_lt_bd, hσ_small, hσ1⟩ := (hbd.and (hsmall.and self_mem_nhdsWithin)).exists
    have hσ_gt : 1 < σ := Set.mem_Ioi.mp hσ1
    have h341 := threeFourOne_partialDedekindZetaHalfPlane_ge_one F S hσ_gt t
    have hσ_pos : 0 < σ - 1 := sub_pos.mpr hσ_gt
    have hid_alg : ((σ - 1) * ‖partialDedekindZetaHalfPlane F S (σ : ℂ)‖) ^ 3 *
        (‖partialDedekindZetaHalfPlane F S ((σ : ℂ) + (t : ℂ) * Complex.I)‖ / (σ - 1)) ^ 4 *
        ‖partialDedekindZetaHalfPlane F S ((σ : ℂ) + 2 * (t : ℂ) * Complex.I)‖ =
        (σ - 1)⁻¹ * (‖partialDedekindZetaHalfPlane F S (σ : ℂ)‖ ^ 3 *
          ‖partialDedekindZetaHalfPlane F S ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 *
          ‖partialDedekindZetaHalfPlane F S ((σ : ℂ) + 2 * (t : ℂ) * Complex.I)‖) := by
      field_simp
    rw [hid_alg] at hσ_lt_bd
    have hinv_le : (σ - 1)⁻¹ < C + 1 := by
      have hle : (σ - 1)⁻¹ ≤ (σ - 1)⁻¹ *
          (‖partialDedekindZetaHalfPlane F S (σ : ℂ)‖ ^ 3 *
            ‖partialDedekindZetaHalfPlane F S ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 *
            ‖partialDedekindZetaHalfPlane F S ((σ : ℂ) + 2 * (t : ℂ) * Complex.I)‖) :=
        le_mul_of_one_le_right (inv_pos.mpr hσ_pos).le h341
      linarith
    have hmul1 : 1 < (C + 1) * (σ - 1) := by
      have h := mul_lt_mul_of_pos_right hinv_le hσ_pos
      rwa [inv_mul_cancel₀ hσ_pos.ne'] at h
    have hmul2 : (C + 2) * (σ - 1) < 1 := by
      have hC2 : 0 < C + 2 := add_pos_of_nonneg_of_pos hC0 (by norm_num)
      have hlt : σ - 1 < (C + 2)⁻¹ := by linarith
      have h := mul_lt_mul_of_pos_left hlt hC2
      rwa [mul_inv_cancel₀ hC2.ne'] at h
    nlinarith

/-- Nonvanishing of the full-plane partial Dedekind zeta specialization `partialDedekindZetaRat`
over $\mathbb{Q}$ on the closed half-plane $\mathrm{Re}(s) \ge 1$. -/
theorem partialDedekindZetaRat_ne_zero_of_one_le_re (S : Finset (HeightOneSpectrum (𝓞 ℚ)))
    {s : ℂ} (hs : 1 ≤ s.re) :
    partialDedekindZetaRat S s ≠ 0 := by
  rw [partialDedekindZetaRat_def]
  refine mul_ne_zero (riemannZeta_ne_zero_of_one_le_re hs)
    (Finset.prod_ne_zero_iff.mpr fun p _ ↦ ?_)
  have hp1 : (1 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p
  have hp0 : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) := zero_lt_one.trans hp1
  intro heq
  have h1 : (Ideal.absNorm p.asIdeal : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp heq).symm
  have hnorm : ‖(Ideal.absNorm p.asIdeal : ℂ) ^ (-s)‖ = 1 := by rw [h1, norm_one]
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp0, Complex.neg_re] at hnorm
  exact ne_of_lt (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)) hnorm

private lemma inv_absNorm_pnat_sum_le (F : Type*) [Field F] [NumberField F]
    (p : HeightOneSpectrum (𝓞 F)) :
    Summable (fun m : ℕ+ ↦ ((Ideal.absNorm p.asIdeal : ℝ)⁻¹) ^ m.1) ∧
      ∑' m : ℕ+, ((Ideal.absNorm p.asIdeal : ℝ)⁻¹) ^ m.1 ≤ 2 * (Ideal.absNorm p.asIdeal : ℝ)⁻¹ := by
  let r : ℝ := (Ideal.absNorm p.asIdeal : ℝ)⁻¹
  have hp2 : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p
  have hr0 : 0 ≤ r := by positivity
  have hr_half : r ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp2
  have hpnat : Summable (fun m : ℕ+ ↦ r ^ m.1) :=
    (summable_geometric_of_lt_one hr0 (by linarith)).comp_injective PNat.coe_injective
  have hts : ∑' m : ℕ+, r ^ m.1 = r * (1 - r)⁻¹ := by
    rw [show (fun m : ℕ+ ↦ r ^ m.1) = (fun m : ℕ+ ↦ r ^ (m : ℕ)) from rfl,
      tsum_pnat_eq_tsum_succ]
    rw [show (fun k : ℕ ↦ r ^ (k + 1)) = (fun k : ℕ ↦ r * r ^ k) from funext fun k ↦ by ring]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 (by linarith)]
  have hle : r * (1 - r)⁻¹ ≤ 2 * r := by
    have h1r : (1 / 2 : ℝ) ≤ 1 - r := by linarith
    have hinv : (1 - r)⁻¹ ≤ 2 := by simpa using inv_anti₀ (by norm_num) h1r
    nlinarith
  exact ⟨hpnat, hts ▸ hle⟩

/-- Divergence of the prime norm reciprocal series
$\sum_{\mathfrak{p} \notin S} \mathrm{N}\mathfrak{p}^{-1}$ away from any finite set $S$ of places of
a number field $F$. -/
theorem not_summable_inv_absNorm_primes (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ¬ Summable (fun p : {p : HeightOneSpectrum (𝓞 F) // p ∉ S} ↦
      (Ideal.absNorm p.1.asIdeal : ℝ)⁻¹) := by
  classical
  intro hsum
  let A1 : HeightOneSpectrum (𝓞 F) → Fin 1 → ℂ := fun _ _ ↦ 1
  let B : ℝ := 2 * ∑' p : {p : HeightOneSpectrum (𝓞 F) // p ∉ S},
    (Ideal.absNorm p.1.asIdeal : ℝ)⁻¹
  have hfin_bd : ∀ J : Finset ({p : HeightOneSpectrum (𝓞 F) // p ∉ S} × ℕ+),
      ∑ pm ∈ J, ((Ideal.absNorm pm.1.1.asIdeal : ℝ)⁻¹) ^ pm.2.1 ≤ B := by
    intro J
    let P0 := J.image Prod.fst
    let M0 := J.image Prod.snd
    have hsub : J ⊆ P0 ×ˢ M0 := fun pm hpm ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hpm, Finset.mem_image_of_mem _ hpm⟩
    calc ∑ pm ∈ J, ((Ideal.absNorm pm.1.1.asIdeal : ℝ)⁻¹) ^ pm.2.1
        ≤ ∑ pm ∈ P0 ×ˢ M0, ((Ideal.absNorm pm.1.1.asIdeal : ℝ)⁻¹) ^ pm.2.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _
      _ = ∑ p ∈ P0, ∑ m ∈ M0, ((Ideal.absNorm p.1.asIdeal : ℝ)⁻¹) ^ m.1 :=
          Finset.sum_product' P0 M0 (fun p m ↦ ((Ideal.absNorm p.1.asIdeal : ℝ)⁻¹) ^ m.1)
      _ ≤ ∑ p ∈ P0, ∑' m : ℕ+, ((Ideal.absNorm p.1.asIdeal : ℝ)⁻¹) ^ m.1 :=
          Finset.sum_le_sum fun p _ ↦ (inv_absNorm_pnat_sum_le F p.1).1.sum_le_tsum M0 fun _ _ ↦
            pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _
      _ ≤ ∑ p ∈ P0, 2 * (Ideal.absNorm p.1.asIdeal : ℝ)⁻¹ :=
          Finset.sum_le_sum fun p _ ↦ (inv_absNorm_pnat_sum_le F p.1).2
      _ = 2 * ∑ p ∈ P0, (Ideal.absNorm p.1.asIdeal : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ B := mul_le_mul_of_nonneg_left (hsum.sum_le_tsum P0 fun _ _ ↦
          inv_nonneg.mpr (Nat.cast_nonneg _)) (by norm_num)
  have hpm_sum : Summable (fun pm : {p : HeightOneSpectrum (𝓞 F) // p ∉ S} × ℕ+ ↦
      ((Ideal.absNorm pm.1.1.asIdeal : ℝ)⁻¹) ^ pm.2.1) :=
    summable_of_sum_le (c := B)
      (fun pm ↦ pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _) hfin_bd
  have hzeta_bd : ∀ σ : ℝ, 1 < σ → ‖partialDedekindZetaHalfPlane F S (σ : ℂ)‖ ≤ Real.exp B := by
    intro σ hσ
    have hlog := summable_globalSelfLogRealTerm_one_of_one_lt F S hσ
    have hterm_le : ∀ pm : {p : HeightOneSpectrum (𝓞 F) // p ∉ S} × ℕ+,
        globalSelfLogRealTerm F A1 S σ pm ≤ ((Ideal.absNorm pm.1.1.asIdeal : ℝ)⁻¹) ^ pm.2.1 := by
      intro ⟨p, m⟩
      rw [globalSelfLogRealTerm_def]
      have hp1 : (1 : ℝ) < (Ideal.absNorm p.1.asIdeal : ℝ) := by
        exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p.1
      have hp0 : (0 : ℝ) < (Ideal.absNorm p.1.asIdeal : ℝ) := zero_lt_one.trans hp1
      have hpow1 : satakePowerSum (A1 p.1) m.1 = 1 := by simp [satakePowerSum_def, A1]
      rw [hpow1, norm_one, one_pow, one_div]
      have hm1 : (m.1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast m.pos)
      have hr_le : (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ) ≤ (Ideal.absNorm p.1.asIdeal : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
      calc (m.1 : ℝ)⁻¹ * ((Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ)) ^ m.1
          ≤ 1 * ((Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ)) ^ m.1 :=
            mul_le_mul_of_nonneg_right hm1 (pow_nonneg (Real.rpow_nonneg hp0.le _) _)
        _ = ((Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ)) ^ m.1 := one_mul _
        _ ≤ ((Ideal.absNorm p.1.asIdeal : ℝ)⁻¹) ^ m.1 :=
            pow_le_pow_left₀ (Real.rpow_nonneg hp0.le _) hr_le m.1
    have hsum_le_B : (∑' pm, globalSelfLogRealTerm F A1 S σ pm) ≤ B :=
      (hlog.tsum_le_tsum hterm_le hpm_sum).trans (hpm_sum.tsum_le_of_sum_le hfin_bd)
    have hlog_eq : (∑' pm, (globalRankinLogTerm F A1 A1 S (σ : ℂ) pm).re) =
        ∑' pm, globalSelfLogRealTerm F A1 S σ pm := by
      refine tsum_congr fun ⟨p, m⟩ ↦ ?_
      rw [globalRankinLogTerm_def, localRankinLogTerm_def, globalSelfLogRealTerm_def]
      dsimp only
      have hpow1 : satakePowerSum (A1 p.1) m.1 = 1 := by simp [satakePowerSum_def, A1]
      have hp0 : (0 : ℝ) < (Ideal.absNorm p.1.asIdeal : ℝ) := Nat.cast_pos.mpr
        (lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm p.1))
      rw [hpow1, mul_one, norm_one, one_pow]
      change (1 / ((m : ℕ) : ℂ) *
          ((Ideal.absNorm p.1.asIdeal : ℂ) ^ (-(σ : ℂ))) ^ (m : ℕ)).re =
        1 / ((m : ℕ) : ℝ) * ((Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ)) ^ (m : ℕ)
      have hterm_eq : 1 / ((m : ℕ) : ℂ) *
            ((Ideal.absNorm p.1.asIdeal : ℂ) ^ (-(σ : ℂ))) ^ (m : ℕ) =
          ((1 / ((m : ℕ) : ℝ) * ((Ideal.absNorm p.1.asIdeal : ℝ) ^ (-σ)) ^ (m : ℕ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
          ← Complex.ofReal_cpow hp0.le]
        push_cast
        ring
      rw [hterm_eq, Complex.ofReal_re]
    have hs_sum : Summable (globalRankinLogTerm F A1 A1 S (σ : ℂ)) :=
      summable_globalRankinLogTerm_of_self_summable F A1 A1 S (σ : ℂ) hlog hlog
    rw [← exp_tsum_globalRankinLogTerm_one F S (by simpa using hσ), Complex.norm_exp,
      ← Complex.reCLM_apply, Complex.reCLM.map_tsum hs_sum]
    change Real.exp (∑' pm, (globalRankinLogTerm F A1 A1 S (σ : ℂ) pm).re) ≤ Real.exp B
    rw [hlog_eq]
    exact Real.exp_le_exp.mpr hsum_le_B
  have htend_res := tendsto_sub_one_mul_partialDedekindZeta_nhdsGT_one F S
  have htend_norm : Tendsto (fun σ : ℝ ↦
      (σ - 1) * ‖partialDedekindZetaHalfPlane F S (σ : ℂ)‖) (𝓝[>] 1)
      (𝓝 (partialDedekindZetaResidue F S)) := by
    have hpos := (partialDedekindZetaResidue_pos F S).le
    refine (htend_res.norm.congr' (eventually_mem_nhdsWithin.mono fun σ hσ ↦ ?_)).trans ?_
    · have hσ1 : 0 ≤ σ - 1 := sub_nonneg.mpr (Set.mem_Ioi.mp hσ).le
      rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg hσ1]
    · rw [Complex.norm_real, Real.norm_of_nonneg hpos]
  have htend_zero : Tendsto (fun σ : ℝ ↦ (σ - 1) * Real.exp B) (𝓝[>] 1) (𝓝 0) := by
    have h1 : Tendsto (fun σ : ℝ ↦ σ - 1) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      simpa using ((continuous_sub_right (1 : ℝ)).continuousAt (x := 1)).tendsto.mono_left
        nhdsWithin_le_nhds
    simpa using h1.mul_const (Real.exp B)
  have hle_zero : partialDedekindZetaResidue F S ≤ 0 :=
    le_of_tendsto_of_tendsto htend_norm htend_zero
      (eventually_mem_nhdsWithin.mono fun σ hσ ↦ mul_le_mul_of_nonneg_left
        (hzeta_bd σ (Set.mem_Ioi.mp hσ)) (sub_nonneg.mpr (Set.mem_Ioi.mp hσ).le))
  linarith [partialDedekindZetaResidue_pos F S]

/-- Divergence of the full prime norm reciprocal series
$\sum_{\mathfrak{p}} \mathrm{N}\mathfrak{p}^{-1}$ over a number field $F$. -/
theorem not_summable_inv_absNorm_all_primes (F : Type*) [Field F] [NumberField F] :
    ¬ Summable (fun p : HeightOneSpectrum (𝓞 F) ↦ (Ideal.absNorm p.asIdeal : ℝ)⁻¹) := by
  intro h
  exact not_summable_inv_absNorm_primes F ∅ (h.comp_injective Subtype.coe_injective)

end DedekindZetaNonvanishing

/-! ### Section 2: Landau Pole Cancellation and $\mathrm{Re}(s) = 1$ Nonvanishing -/

section JacquetShalikaLineOne

private lemma norm_prod_eq_one_of_isHermitianSatakeTuple {n : ℕ} {α : Fin n → ℂ}
    (hHerm : IsHermitianSatakeTuple α) :
    ‖∏ i : Fin n, α i‖ = 1 := by
  have hm := congrArg Multiset.prod hHerm.multiset_eq
  rw [← Finset.prod_eq_multiset_prod, ← Finset.prod_eq_multiset_prod] at hm
  have hm' : (star (∏ i : Fin n, α i))⁻¹ = ∏ i : Fin n, α i := by
    simpa [Finset.prod_inv_distrib, star_prod] using hm
  have hnorm : ‖(star (∏ i : Fin n, α i))⁻¹‖ = ‖∏ i : Fin n, α i‖ := congrArg norm hm'
  rw [norm_inv, norm_star] at hnorm
  have hne : ‖∏ i : Fin n, α i‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hHerm.ne_zero i)
  have hsq : ‖∏ i : Fin n, α i‖ ^ 2 = 1 := by
    calc ‖∏ i : Fin n, α i‖ ^ 2 = ‖∏ i : Fin n, α i‖ * ‖∏ i : Fin n, α i‖ := sq _
      _ = ‖∏ i : Fin n, α i‖ * ‖∏ i : Fin n, α i‖⁻¹ := by rw [hnorm]
      _ = 1 := mul_inv_cancel₀ hne
  nlinarith [norm_nonneg (∏ i : Fin n, α i)]

/-- Abscissa lower bound $\frac{1}{n} \le \sigma_a(L^S(s, A \times \overline{A}))$ for any
rank-$n$ ($n \ge 1$) Satake family satisfying Hermitian symmetry outside $S$. -/
theorem inv_rank_le_abscissaOfAbsConv_self_star (F : Type*) [Field F] [NumberField F]
    {n : ℕ} (hn : 0 < n) (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hHerm : ∀ p ∉ S, IsHermitianSatakeTuple (A p)) :
    (((1 / (n : ℝ)) : ℝ) : EReal) ≤ LSeries.abscissaOfAbsConv (TauCeti.normCoeff F
      (unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction) := by
  classical
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  let a := TauCeti.normCoeff F
    (unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction
  have hne_top : LSeries.abscissaOfAbsConv a ≠ ⊤ :=
    ne_top_of_lt (lt_of_lt_of_le hlt (EReal.coe_lt_top _).le)
  obtain ⟨σ, hσ_gt, hσ_le⟩ : ∃ σ : ℝ, LSeries.abscissaOfAbsConv a < (σ : EReal) ∧
    σ ≤ 1 / (n : ℝ) := by
    by_cases hbot : LSeries.abscissaOfAbsConv a = ⊥
    · refine ⟨0, hbot ▸ EReal.bot_lt_coe 0, by positivity⟩
    · let σa : ℝ := (LSeries.abscissaOfAbsConv a).toReal
      have hcoe : σa < 1 / (n : ℝ) := by
        dsimp only [σa]
        rw [← EReal.coe_toReal hne_top hbot] at hlt
        exact EReal.coe_lt_coe_iff.mp hlt
      refine ⟨(σa + 1 / (n : ℝ)) / 2, ?_, by linarith⟩
      rw [← EReal.coe_toReal hne_top hbot]
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
  have hLS : LSeriesSummable a (σ : ℂ) :=
    _root_.LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hσ_gt)
  have hId : Summable (TauCeti.idealTerm F
      (unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction
      (σ : ℂ)) :=
    TauCeti.summable_idealTerm_of_nonneg F _ (unramifiedRankinEulerData_self_star_nonneg F A S) hLS
  have hinj : Function.Injective
      (fun p : {p : HeightOneSpectrum (𝓞 F) // p ∉ S} ↦ p.1.primeIdealPow n) := by
    intro p₁ p₂ heq
    have hI : p₁.1.asIdeal ^ n = p₂.1.asIdeal ^ n := by
      simpa [HeightOneSpectrum.coe_primeIdealPow] using congrArg Subtype.val heq
    have hord := congrArg (fun I : Ideal (𝓞 F) ↦ idealPrimeOrd I p₁.1) hI
    rw [idealPrimeOrd_prime_pow, idealPrimeOrd_prime_pow, ite_eq_left rfl] at hord
    by_cases hp12 : p₁.1 = p₂.1
    · exact Subtype.ext hp12
    · rw [ite_eq_right hp12] at hord
      exact absurd hord hn.ne'
  have hsub := (Complex.reCLM.summable hId).comp_injective hinj
  have hbound : ∀ p : {p : HeightOneSpectrum (𝓞 F) // p ∉ S},
      (Ideal.absNorm p.1.asIdeal : ℝ)⁻¹ ≤
        (TauCeti.idealTerm F (unramifiedRankinEulerData F A (fun q j ↦ star (A q j))
          S).toIdealArithmeticFunction (σ : ℂ) (p.1.primeIdealPow n)).re := by
    intro p
    have hprimeTo : Ideal.IsPrimeTo (p.1.primeIdealPow n : Ideal (𝓞 F))
        (S : Set (HeightOneSpectrum (𝓞 F))) := by
      rw [Ideal.isPrimeTo_iff, HeightOneSpectrum.coe_primeIdealPow]
      refine ⟨pow_ne_zero n p.1.ne_bot, fun v hv hdvd ↦ ?_⟩
      have hpv : p.1.asIdeal ≤ v.asIdeal := v.isPrime.le_of_pow_le (Ideal.dvd_iff_le.mp hdvd)
      exact p.2 ((HeightOneSpectrum.ext (p.1.isMaximal.eq_of_le v.isPrime.ne_top hpv)) ▸ hv)
    have hdet : ‖∏ i : Fin n, A p.1 i‖ = 1 :=
      norm_prod_eq_one_of_isHermitianSatakeTuple (hHerm p.1 p.2)
    have hc1 : 1 ≤ localRSCauchyCoeff n (A p.1) n := by
      simpa using one_le_localRSCauchyCoeff_mul hn hdet 1
    have hp1 : (1 : ℝ) < (Ideal.absNorm p.1.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p.1
    have hp0 : (0 : ℝ) < (Ideal.absNorm p.1.asIdeal : ℝ) := zero_lt_one.trans hp1
    have hval : (TauCeti.idealTerm F (unramifiedRankinEulerData F A (fun q j ↦ star (A q j))
          S).toIdealArithmeticFunction (σ : ℂ) (p.1.primeIdealPow n)).re =
        localRSCauchyCoeff n (A p.1) n * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-((n : ℝ) * σ)) := by
      rw [TauCeti.idealTerm_def, unramifiedRankinEulerData_apply, ite_eq_left hprimeTo,
        HeightOneSpectrum.coe_primeIdealPow,
        unramifiedRSCoeff_prime_pow A (fun q j ↦ star (A q j)) p.1 n,
        ← coe_localRSCauchyCoeff_eq_aeval_hsymm, map_pow Ideal.absNorm p.1.asIdeal n,
        Nat.cast_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
        ← Complex.ofReal_cpow (pow_nonneg hp0.le n), Complex.div_ofReal_re,
        Complex.ofReal_re, div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le,
        ← Real.rpow_neg hp0.le]
    rw [hval]
    have hns : (n : ℝ) * σ ≤ 1 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      calc (n : ℝ) * σ ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hσ_le hn_pos.le
        _ = 1 := mul_one_div_cancel hn_pos.ne'
    have hr_le : (Ideal.absNorm p.1.asIdeal : ℝ)⁻¹ ≤
        (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-((n : ℝ) * σ)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
    calc (Ideal.absNorm p.1.asIdeal : ℝ)⁻¹
        ≤ 1 * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-((n : ℝ) * σ)) := by simpa using hr_le
      _ ≤ localRSCauchyCoeff n (A p.1) n * (Ideal.absNorm p.1.asIdeal : ℝ) ^ (-((n : ℝ) * σ)) :=
          mul_le_mul_of_nonneg_right hc1 (Real.rpow_nonneg hp0.le _)
  exact not_summable_inv_absNorm_primes F S
    (hsub.of_nonneg_of_le (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) hbound)

/-- **Landau Pole-Cancellation Impossibility**: if a rank-$n$ ($n \ge 1$) Hermitian Satake family
$A$ satisfies $\|A(\mathfrak{p})_i\| \le q_{\mathfrak{p}}^{1/2}$ away from $S$, then its self-dual
Rankin--Selberg $L$-function $L^S(s, A \times \overline{A})$ cannot admit an analytic extension to
any open neighborhood of the real interval $(\sigma_0, 1]$ with $\sigma_0 < 1/n$. -/
theorem landau_pole_cancellation_impossibility (F : Type*) [Field F] [NumberField F]
    {n : ℕ} (hn : 0 < n) (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hHerm : ∀ p ∉ S, IsHermitianSatakeTuple (A p))
    (hA_bd : ∀ p ∉ S, ∀ i : Fin n, ‖A p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ))
    {Fext : ℂ → ℂ} {σ₀ : ℝ} (hσ₀ : σ₀ < 1 / (n : ℝ))
    (hF_diff : DifferentiableOn ℂ Fext {s : ℂ | 1 < s.re})
    (hF_an : ∀ x : ℝ, σ₀ < x → x ≤ 1 → AnalyticAt ℂ Fext (x : ℂ))
    (hF_eq : ∀ s : ℂ, 2 < s.re →
      Fext s = partialRankinDirichlet F A (fun p j ↦ star (A p j)) S s) :
    False := by
  let a := TauCeti.normCoeff F
    (unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction
  have ha : ∀ m : ℕ, 0 ≤ (a : ℕ → ℂ) m :=
    normCoeff_unramifiedRankinEulerData_self_star_nonneg F A S
  have hle1 : LSeries.abscissaOfAbsConv a ≤ 1 :=
    abscissaOfAbsConv_self_le_one_of_differentiableOn F A S hA_bd hF_diff hF_eq
  have hge_n : (((1 / (n : ℝ)) : ℝ) : EReal) ≤ LSeries.abscissaOfAbsConv a :=
    inv_rank_le_abscissaOfAbsConv_self_star F hn A S hHerm
  have hne_top : LSeries.abscissaOfAbsConv a ≠ ⊤ :=
    ne_top_of_lt (lt_of_le_of_lt hle1 (EReal.coe_lt_top 1))
  have hne_bot : LSeries.abscissaOfAbsConv a ≠ ⊥ := fun hbot ↦ by
    rw [hbot] at hge_n
    exact not_lt.mpr hge_n (EReal.bot_lt_coe _)
  let σa : ℝ := (LSeries.abscissaOfAbsConv a).toReal
  have habs : LSeries.abscissaOfAbsConv a = (σa : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
  have hσa_ge : 1 / (n : ℝ) ≤ σa := by rw [habs] at hge_n; exact EReal.coe_le_coe_iff.mp hge_n
  have hσa_le : σa ≤ 1 := by rw [habs] at hle1; exact EReal.coe_le_coe_iff.mp hle1
  let K : Set ℂ := Complex.ofReal '' Set.Icc σa 1
  have hK_comp : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hU_open : IsOpen {z : ℂ | AnalyticAt ℂ Fext z} := isOpen_analyticAt ℂ Fext
  have hKU : K ⊆ {z : ℂ | AnalyticAt ℂ Fext z} := by
    rintro z ⟨x, hx, rfl⟩
    exact hF_an x (lt_of_lt_of_le hσ₀ (hσa_ge.trans hx.1)) hx.2
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK_comp.exists_thickening_subset_open hU_open hKU
  let r : ℝ := min (δ / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (by norm_num)
  let R : Set ℂ := {z : ℂ | σa < z.re ∧ z.re < 1 + δ / 2 ∧ |z.im| < δ / 2}
  let H : Set ℂ := {z : ℂ | 1 < z.re}
  have hR_sub : R ⊆ Metric.thickening δ K := by
    intro z hz
    rcases hz with ⟨hz_gt, hz_lt, hz_im⟩
    let x : ℝ := min z.re 1
    have hx_mem : x ∈ Set.Icc σa 1 := ⟨le_min hz_gt.le hσa_le, min_le_right _ _⟩
    have hx_re : |z.re - x| < δ / 2 := by
      rcases le_total z.re 1 with hle | hge
      · dsimp only [x]; rw [min_eq_left hle, sub_self, abs_zero]; linarith
      · dsimp only [x]; rw [min_eq_right hge, abs_of_nonneg (sub_nonneg.mpr hge)]; linarith
    have hdist : dist z (x : ℂ) < δ := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (z - (x : ℂ))
      rw [Complex.dist_eq]
      calc ‖z - (x : ℂ)‖ ≤ |(z - (x : ℂ)).re| + |(z - (x : ℂ)).im| := h1
        _ = |z.re - x| + |z.im| := by simp
        _ < δ / 2 + δ / 2 := add_lt_add hx_re hz_im
        _ = δ := add_halves δ
    exact Metric.mem_thickening_iff.mpr ⟨(x : ℂ), ⟨x, hx_mem, rfl⟩, hdist⟩
  have hR_open : IsOpen R :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
  have hH_open : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hR_conv : Convex ℝ R := by
    intro x hx y hy a₁ b₁ ha₁ hb₁ hab
    rcases hx with ⟨hx1, hx2, hx3⟩
    rcases hy with ⟨hy1, hy2, hy3⟩
    have hcomb_re : (a₁ • x + b₁ • y).re = a₁ * x.re + b₁ * y.re := by simp
    have hcomb_im : (a₁ • x + b₁ • y).im = a₁ * x.im + b₁ * y.im := by simp
    refine ⟨?_, ?_, ?_⟩
    · rw [hcomb_re]
      calc σa = a₁ * σa + b₁ * σa := by rw [← add_mul, hab, one_mul]
        _ < a₁ * x.re + b₁ * y.re := by
            rcases eq_or_lt_of_le ha₁ with rfl | ha1_pos
            · simp only [zero_mul, zero_add] at hab ⊢; subst hab; simpa using hy1
            · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx1 ha1_pos)
                (mul_le_mul_of_nonneg_left hy1.le hb₁)
    · rw [hcomb_re]
      calc a₁ * x.re + b₁ * y.re < a₁ * (1 + δ / 2) + b₁ * (1 + δ / 2) := by
            rcases eq_or_lt_of_le ha₁ with rfl | ha1_pos
            · simp only [zero_mul, zero_add] at hab ⊢; subst hab; simpa using hy2
            · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx2 ha1_pos)
                (mul_le_mul_of_nonneg_left hy2.le hb₁)
        _ = 1 + δ / 2 := by rw [← add_mul, hab, one_mul]
    · rw [hcomb_im, abs_lt]
      have hx3' := abs_lt.mp hx3
      have hy3' := abs_lt.mp hy3
      rcases eq_or_lt_of_le ha₁ with rfl | ha1_pos
      · simp only [zero_mul, zero_add] at hab ⊢; subst hab; simpa using hy3'
      · constructor <;> nlinarith
  have hH_conv : Convex ℝ H := convex_halfSpace_gt (Complex.reCLM.isLinear) _
  let mid : ℂ := ((1 + r / 2 : ℝ) : ℂ)
  have hmid_H : mid ∈ H := by simp only [H, mid, Set.mem_ofPred_eq, Complex.ofReal_re]; linarith
  have hmid_R : mid ∈ R := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [mid, Complex.ofReal_re, Complex.ofReal_im, abs_zero] <;>
      linarith [min_le_left (δ / 2) (1 / 2 : ℝ)]
  let U : Set ℂ := H ∪ R
  have hU_open : IsOpen U := hH_open.union hR_open
  have hU_conn : IsPreconnected U :=
    hH_conv.isPreconnected.union' ⟨mid, hmid_H, hmid_R⟩ hR_conv.isPreconnected
  have hF_an_U : AnalyticOnNhd ℂ Fext U := by
    intro z hz
    rcases hz with hzH | hzR
    · exact (hF_diff.analyticOnNhd hH_open) z hzH
    · exact hδ_sub (hR_sub hzR)
  have ha_an_U : AnalyticOnNhd ℂ (LSeries a) U := by
    have hU_sub : U ⊆ {z : ℂ | LSeries.abscissaOfAbsConv a < (z.re : EReal)} := by
      intro z hz
      have hz_gt : σa < z.re := by
        rcases hz with hzH | hzR
        · exact lt_of_le_of_lt hσa_le hzH
        · exact hzR.1
      rw [habs]
      exact EReal.coe_lt_coe_iff.mpr hz_gt
    exact ((LSeries_differentiableOn a).mono hU_sub).analyticOnNhd hU_open
  have h3_U : (3 : ℂ) ∈ U := Or.inl (by simp [H])
  have hev3 : Fext =ᶠ[𝓝 (3 : ℂ)] LSeries a := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℝ) < (3 : ℂ).re)] with z hz
    rw [hF_eq z hz, partialRankinDirichlet_def]
  have hEqOn : Set.EqOn Fext (LSeries a) U :=
    hF_an_U.eqOn_of_preconnected_of_eventuallyEq ha_an_U hU_conn h3_U hev3
  have hball_sub : Metric.ball (σa : ℂ) r ⊆ Metric.thickening δ K := fun z hz ↦ by
    refine Metric.mem_thickening_iff.mpr ⟨(σa : ℂ), ⟨σa, ⟨le_rfl, hσa_le⟩, rfl⟩, ?_⟩
    calc dist z (σa : ℂ) < r := Metric.mem_ball.mp hz
      _ ≤ δ / 2 := min_le_left _ _
      _ < δ := half_lt_self hδ_pos
  have hF_an_σa : AnalyticAt ℂ Fext (σa : ℂ) :=
    hδ_sub (hball_sub (Metric.mem_ball_self hr_pos))
  have hord_lt : meromorphicOrderAt Fext (σa : ℂ) < 0 := by
    refine TauCeti.LSeries.meromorphicOrderAt_lt_zero_of_eq_LSeries ha habs hr_pos
      hF_an_σa.meromorphicAt fun z hz hgt ↦ ?_
    have hz_ball : ‖z - (σa : ℂ)‖ < r := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
    have hre_lt : z.re < 1 + δ / 2 := by
      have := (Complex.abs_re_le_norm (z - (σa : ℂ))).trans_lt hz_ball
      have hlt' := (abs_lt.mp this).2
      simp only [Complex.sub_re, Complex.ofReal_re] at hlt'
      have hr : r ≤ δ / 2 := min_le_left _ _
      linarith
    have him_lt : |z.im| < δ / 2 := by
      have := (Complex.abs_im_le_norm (z - (σa : ℂ))).trans_lt hz_ball
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
      linarith [min_le_left (δ / 2) (1 / 2 : ℝ)]
    exact hEqOn (Or.inr ⟨hgt, hre_lt, him_lt⟩)
  exact not_lt_of_ge hF_an_σa.meromorphicOrderAt_nonneg hord_lt

private lemma analyticAt_conj_conj_shift {f : ℂ → ℂ} {t : ℝ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f (starRingEnd ℂ z₀ + (t : ℂ) * Complex.I)) :
    AnalyticAt ℂ (fun s : ℂ ↦ star (f (starRingEnd ℂ s + (t : ℂ) * Complex.I))) z₀ := by
  have hg : AnalyticAt ℂ (starRingEnd ℂ ∘ f ∘ starRingEnd ℂ)
      (starRingEnd ℂ (starRingEnd ℂ z₀ + (t : ℂ) * Complex.I)) :=
    _root_.AnalyticAt.conj_conj hf
  have hpt : starRingEnd ℂ (starRingEnd ℂ z₀ + (t : ℂ) * Complex.I) =
      z₀ - (t : ℂ) * Complex.I := by
    simp [map_add, map_mul, sub_eq_add_neg]
  rw [hpt] at hg
  have hsub : AnalyticAt ℂ (fun s : ℂ ↦ s - (t : ℂ) * Complex.I) z₀ :=
    analyticAt_id.sub analyticAt_const
  have hcomp : AnalyticAt ℂ ((starRingEnd ℂ ∘ f ∘ starRingEnd ℂ) ∘
      fun s : ℂ ↦ s - (t : ℂ) * Complex.I) z₀ :=
    AnalyticAt.comp (f := fun s : ℂ ↦ s - (t : ℂ) * Complex.I) (x := z₀) hg hsub
  refine hcomp.congr (Eventually.of_forall fun s ↦ ?_)
  simp [map_mul, sub_eq_add_neg, RCLike.star_def]

private lemma differentiableOn_conj_conj_shift {f : ℂ → ℂ} {t : ℝ}
    (hf : DifferentiableOn ℂ f {s : ℂ | 1 < s.re}) :
    DifferentiableOn ℂ (fun s : ℂ ↦ star (f (starRingEnd ℂ s + (t : ℂ) * Complex.I)))
      {s : ℂ | 1 < s.re} := fun s hs ↦ by
  have hs_re : 1 < s.re := hs
  have hw_re : (starRingEnd ℂ s + (t : ℂ) * Complex.I).re = s.re := by simp
  have hw : starRingEnd ℂ s + (t : ℂ) * Complex.I ∈ {z : ℂ | (1 : ℝ) < z.re} := by
    simp only [Set.mem_ofPred_eq, hw_re]
    exact hs_re
  have han : AnalyticAt ℂ f (starRingEnd ℂ s + (t : ℂ) * Complex.I) :=
    hf.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw)
  exact (analyticAt_conj_conj_shift han).differentiableAt.differentiableWithinAt

private lemma star_satakeTwist (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ) (w : ℂ) (p : HeightOneSpectrum (𝓞 F))
    (i : Fin n) :
    star (satakeTwist F A w p i) =
      satakeTwist F (fun q j ↦ star (A q j)) (starRingEnd ℂ w) p i := by
  rw [satakeTwist_def, satakeTwist_def, RCLike.star_def, map_mul]
  congr 1
  have hp_pos : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) :=
    Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm p))
  have harg : ((Ideal.absNorm p.asIdeal : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hp_pos.le]
    exact Real.pi_ne_zero.symm
  have h := (Complex.cpow_conj ((Ideal.absNorm p.asIdeal : ℝ) : ℂ) (-w) harg).symm
  simp only [Complex.conj_ofReal, map_neg] at h
  rw [← Complex.ofReal_natCast]
  exact h

private lemma partialRankinDirichlet_comm (F : Type*) [Field F] [NumberField F] {n₁ n₂ : ℕ}
    (A : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (B : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℂ) :
    partialRankinDirichlet F A B S s = partialRankinDirichlet F B A S s := by
  rw [partialRankinDirichlet_def, partialRankinDirichlet_def]
  congr 1
  ext m
  simp only [TauCeti.normCoeff_eq_sum_normFiber]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [unramifiedRankinEulerData_apply, unramifiedRankinEulerData_apply]
  by_cases hI : Ideal.IsPrimeTo (I : Ideal (𝓞 F)) (S : Set (HeightOneSpectrum (𝓞 F)))
  · rw [ite_eq_left hI, ite_eq_left hI, unramifiedRSCoeff_eq_sum_schur,
      unramifiedRSCoeff_eq_sum_schur]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · rw [ite_eq_right hI, ite_eq_right hI]

/-- **Jacquet--Shalika $1$-$4$-$2$-$2$ Standard $L$-Function Nonvanishing on $\mathrm{Re}(s) = 1$**:
if $L^S(s, A)$ extends holomorphically to $\{\mathrm{Re}(s) > 1\}$ and across $1 + it$,
$L^S(s, A \times \overline{A})$ extends to $\{\mathrm{Re}(s) > 1\}$ with at most a simple pole at
$s = 1$, and $L^S(s, A \times A)$ extends across $1 + 2it$, then $L^S(1 + it, A) \ne 0$. -/
theorem jacquetShalika_standardL_ne_zero_on_line_one (F : Type*) [Field F] [NumberField F]
    {n : ℕ} (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (t : ℝ)
    (hA_bd : ∀ p ∉ S, ∀ i : Fin n, ‖A p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ))
    {L₁ LA LAA : ℂ → ℂ}
    (hL₁_diff : DifferentiableOn ℂ L₁ {s : ℂ | 1 < s.re})
    (hL₁_an : AnalyticAt ℂ L₁ (1 + (t : ℂ) * Complex.I))
    (hL₁_eq : ∀ s : ℂ, 2 < s.re →
      L₁ s = partialRankinDirichlet F A (fun _ (_ : Fin 1) ↦ (1 : ℂ)) S s)
    (hLA_diff : DifferentiableOn ℂ LA {s : ℂ | 1 < s.re})
    (hLA_pole : ∃ FA : ℂ → ℂ, AnalyticAt ℂ FA 1 ∧ ∀ᶠ s in 𝓝[≠] 1, (s - 1) * LA s = FA s)
    (hLA_eq : ∀ s : ℂ, 2 < s.re →
      LA s = partialRankinDirichlet F A (fun p j ↦ star (A p j)) S s)
    (hLAA_diff : DifferentiableOn ℂ LAA {s : ℂ | 1 < s.re})
    (hLAA_an : AnalyticAt ℂ LAA (1 + 2 * (t : ℂ) * Complex.I))
    (hLAA_eq : ∀ s : ℂ, 2 < s.re → LAA s = partialRankinDirichlet F A A S s) :
    L₁ (1 + (t : ℂ) * Complex.I) ≠ 0 := by
  intro hzero
  let A1 : HeightOneSpectrum (𝓞 F) → Fin 1 → ℂ := fun _ _ ↦ 1
  let d : Fin 3 → ℕ := Fin.cases 1 (Fin.cases n (fun _ ↦ n))
  let A' : ∀ j : Fin 3, HeightOneSpectrum (𝓞 F) → Fin (d j) → ℂ :=
    Fin.cases A1 (Fin.cases (satakeTwist F A ((t : ℂ) * Complex.I))
      (fun _ ↦ satakeTwist F (fun p j ↦ star (A p j)) (-(t : ℂ) * Complex.I)))
  have hA'_bd : ∀ j p, p ∉ S → ∀ i : Fin (d j),
      ‖A' j p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ) := by
    intro j
    induction j using Fin.cases with
    | zero =>
      change ∀ p ∉ S, ∀ i : Fin 1, ‖A1 p i‖ ≤ _
      intro p _ _
      have hp1 : (1 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by
        exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm p).le
      have h1 : (1 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow hp1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      simpa [A1] using h1
    | succ j =>
      induction j using Fin.cases with
      | zero =>
        change ∀ p ∉ S, ∀ i : Fin n, ‖satakeTwist F A ((t : ℂ) * Complex.I) p i‖ ≤ _
        intro p hp i
        rw [norm_satakeTwist]
        simpa using hA_bd p hp i
      | succ j =>
        have hj0 : j = 0 := Subsingleton.elim j 0
        subst hj0
        change ∀ p ∉ S, ∀ i : Fin n,
          ‖satakeTwist F (fun p j ↦ star (A p j)) (-(t : ℂ) * Complex.I) p i‖ ≤ _
        intro p hp i
        rw [norm_satakeTwist]
        simpa using hA_bd p hp i
  let L₁p : ℂ → ℂ := fun s ↦ L₁ (s + (t : ℂ) * Complex.I)
  let L₁m : ℂ → ℂ := fun s ↦ star (L₁ (starRingEnd ℂ s + (t : ℂ) * Complex.I))
  let L₂p : ℂ → ℂ := fun s ↦ LAA (s + 2 * (t : ℂ) * Complex.I)
  let L₂m : ℂ → ℂ := fun s ↦ star (LAA (starRingEnd ℂ s + 2 * (t : ℂ) * Complex.I))
  let L : Fin 3 → Fin 3 → ℂ → ℂ :=
    Fin.cases (Fin.cases (partialDedekindZetaHalfPlane F S) (Fin.cases L₁m (fun _ ↦ L₁p)))
      (Fin.cases (Fin.cases L₁p (Fin.cases LA (fun _ ↦ L₂p)))
        (fun _ ↦ Fin.cases L₁m (Fin.cases L₂m (fun _ ↦ LA))))
  have hL_diff : ∀ j₁ j₂ : Fin 3, DifferentiableOn ℂ (L j₁ j₂) {s : ℂ | 1 < s.re} := by
    have hZ_diff : DifferentiableOn ℂ (partialDedekindZetaHalfPlane F S) {s : ℂ | 1 < s.re} := by
      refine (differentiableOn_partialDedekindZetaHalfPlane_compl F S).mono fun z hz ↦ ?_
      have hzre : (1 : ℝ) < z.re := hz
      have hfr : (0 : ℝ) < 1 / (Module.finrank ℚ F : ℝ) :=
        one_div_pos.mpr (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)))
      exact ⟨by simp only [Set.mem_ofPred_eq]; linarith, fun hz1 ↦ by
        rw [hz1, Complex.one_re] at hzre; exact lt_irrefl 1 hzre⟩
    have hL₁p_diff : DifferentiableOn ℂ L₁p {s : ℂ | 1 < s.re} := fun s hs ↦
      (hL₁_diff.comp (differentiable_id.add_const _).differentiableOn
        (fun z hz ↦ by simpa using hz)) s hs
    have hL₁m_diff : DifferentiableOn ℂ L₁m {s : ℂ | 1 < s.re} :=
      differentiableOn_conj_conj_shift hL₁_diff
    have hL₂p_diff : DifferentiableOn ℂ L₂p {s : ℂ | 1 < s.re} := fun s hs ↦
      (hLAA_diff.comp (differentiable_id.add_const _).differentiableOn
        (fun z hz ↦ by simpa using hz)) s hs
    have hL₂m_diff : DifferentiableOn ℂ L₂m {s : ℂ | 1 < s.re} := by
      simpa [L₂m, mul_assoc] using differentiableOn_conj_conj_shift (t := 2 * t) hLAA_diff
    intro j₁ j₂
    fin_cases j₁ <;> fin_cases j₂
    all_goals first | exact hZ_diff | exact hL₁m_diff | exact hL₁p_diff | exact hLA_diff |
      exact hL₂p_diff | exact hL₂m_diff
  have hL_eq : ∀ j₁ j₂ : Fin 3, ∀ s : ℂ, 2 < s.re →
      L j₁ j₂ s = partialRankinDirichlet F (A' j₁) (fun p l ↦ star (A' j₂ p l)) S s := by
    have hstarA1 : (fun p (l : Fin 1) ↦ star (A1 p l)) = A1 := by ext p l; simp [A1]
    have hstar1 : (fun p (l : Fin n) ↦ star (satakeTwist F A ((t : ℂ) * Complex.I) p l)) =
        satakeTwist F (fun p j ↦ star (A p j)) (-(t : ℂ) * Complex.I) := by
      ext p i
      rw [star_satakeTwist]
      simp [map_mul]
    have hstar2 : (fun p (l : Fin n) ↦
        star (satakeTwist F (fun p j ↦ star (A p j)) (-(t : ℂ) * Complex.I) p l)) =
        satakeTwist F A ((t : ℂ) * Complex.I) := by
      ext p i
      rw [star_satakeTwist]
      simp [map_mul]
    intro j₁ j₂ s hs
    fin_cases j₁ <;> fin_cases j₂
    · change partialDedekindZetaHalfPlane F S s =
        partialRankinDirichlet F A1 (fun p (l : Fin 1) ↦ star (A1 p l)) S s
      rw [hstarA1]
      exact partialDedekindZetaHalfPlane_eq_partialRankinDirichlet_one F S (lt_trans one_lt_two hs)
    · change L₁m s = partialRankinDirichlet F A1
        (fun p (l : Fin n) ↦ star (satakeTwist F A ((t : ℂ) * Complex.I) p l)) S s
      rw [hstar1, partialRankinDirichlet_twist_right, partialRankinDirichlet_comm]
      have hre : 2 < (starRingEnd ℂ s + (t : ℂ) * Complex.I).re := by simpa using hs
      dsimp only [L₁m]
      rw [hL₁_eq _ hre, ← partialRankinDirichlet_star, hstarA1]
      congr 1
      simp [map_add, map_mul]
    · change L₁p s = partialRankinDirichlet F A1
        (fun p (l : Fin n) ↦
          star (satakeTwist F (fun p j ↦ star (A p j)) (-(t : ℂ) * Complex.I) p l)) S s
      rw [hstar2, partialRankinDirichlet_twist_right, partialRankinDirichlet_comm]
      exact hL₁_eq _ (by simpa using hs)
    · change L₁p s = partialRankinDirichlet F (satakeTwist F A ((t : ℂ) * Complex.I))
        (fun p (l : Fin 1) ↦ star (A1 p l)) S s
      rw [hstarA1, partialRankinDirichlet_twist_left]
      exact hL₁_eq _ (by simpa using hs)
    · change LA s = partialRankinDirichlet F (satakeTwist F A ((t : ℂ) * Complex.I))
        (fun p (l : Fin n) ↦ star (satakeTwist F A ((t : ℂ) * Complex.I) p l)) S s
      rw [hstar1, partialRankinDirichlet_twist_left, partialRankinDirichlet_twist_right]
      have harg : s + (t : ℂ) * Complex.I + (-(t : ℂ) * Complex.I) = s := by ring
      rw [harg]
      exact hLA_eq s hs
    · change L₂p s = partialRankinDirichlet F (satakeTwist F A ((t : ℂ) * Complex.I))
        (fun p (l : Fin n) ↦
          star (satakeTwist F (fun p j ↦ star (A p j)) (-(t : ℂ) * Complex.I) p l)) S s
      rw [hstar2, partialRankinDirichlet_twist_left, partialRankinDirichlet_twist_right]
      have harg : s + (t : ℂ) * Complex.I + (t : ℂ) * Complex.I = s + 2 * (t : ℂ) * Complex.I := by
        ring
      rw [harg]
      exact hLAA_eq _ (by simpa using hs)
    · change L₁m s = partialRankinDirichlet F
        (satakeTwist F (fun p j ↦ star (A p j)) (-(t : ℂ) * Complex.I))
        (fun p (l : Fin 1) ↦ star (A1 p l)) S s
      dsimp only [L₁m]
      rw [hstarA1, partialRankinDirichlet_twist_left, hL₁_eq _ (by simpa using hs),
        ← partialRankinDirichlet_star, hstarA1]
      congr 1
      simp [map_add, map_mul]
    · change L₂m s = partialRankinDirichlet F
        (satakeTwist F (fun p j ↦ star (A p j)) (-(t : ℂ) * Complex.I))
        (fun p (l : Fin n) ↦ star (satakeTwist F A ((t : ℂ) * Complex.I) p l)) S s
      dsimp only [L₂m]
      rw [hstar1, partialRankinDirichlet_twist_left, partialRankinDirichlet_twist_right,
        hLAA_eq _ (by simpa using hs), ← partialRankinDirichlet_star]
      congr 1
      simp [map_add, map_mul, map_ofNat]
      ring
    · change LA s = partialRankinDirichlet F
        (satakeTwist F (fun p j ↦ star (A p j)) (-(t : ℂ) * Complex.I))
        (fun p (l : Fin n) ↦
          star (satakeTwist F (fun p j ↦ star (A p j)) (-(t : ℂ) * Complex.I) p l)) S s
      rw [hstar2, partialRankinDirichlet_twist_left, partialRankinDirichlet_twist_right,
        partialRankinDirichlet_comm]
      have harg : s + (-(t : ℂ) * Complex.I) + (t : ℂ) * Complex.I = s := by ring
      rw [harg]
      exact hLA_eq s hs
  have hpos := (partialRankinDirichlet_isobaric_of_differentiableOn F A' S hA'_bd L hL_diff
    hL_eq).2.2
  obtain ⟨FA, hFA_an, hFA_eq⟩ := hLA_pole
  have hadd1 : AnalyticAt ℂ (fun s : ℂ ↦ s + (t : ℂ) * Complex.I) 1 :=
    analyticAt_id.add analyticAt_const
  have hadd2 : AnalyticAt ℂ (fun s : ℂ ↦ s + 2 * (t : ℂ) * Complex.I) 1 :=
    analyticAt_id.add analyticAt_const
  have hL₁p_an : AnalyticAt ℂ L₁p 1 :=
    AnalyticAt.comp (f := fun s : ℂ ↦ s + (t : ℂ) * Complex.I) (x := (1 : ℂ)) hL₁_an hadd1
  have hL₁m_an : AnalyticAt ℂ L₁m 1 := analyticAt_conj_conj_shift (by simpa using hL₁_an)
  have hL₂p_an : AnalyticAt ℂ L₂p 1 :=
    AnalyticAt.comp (f := fun s : ℂ ↦ s + 2 * (t : ℂ) * Complex.I) (x := (1 : ℂ)) hLAA_an hadd2
  have hL₂m_an : AnalyticAt ℂ L₂m 1 := by
    simpa [L₂m, mul_assoc] using
      analyticAt_conj_conj_shift (t := 2 * t) (by simpa [mul_assoc] using hLAA_an)
  have hL₁p_0 : L₁p 1 = 0 := by simpa [L₁p] using hzero
  have hL₁m_0 : L₁m 1 = 0 := by simp [L₁m, hzero]
  have htend_resZ : Tendsto (fun s : ℂ ↦ (s - 1) * partialDedekindZetaHalfPlane F S s)
      (𝓝[≠] 1) (𝓝 (partialDedekindZetaResidue F S : ℂ)) :=
    (meromorphicAt_partialDedekindZetaHalfPlane_one F S).choose_spec.2.2.2.2.2
  have htend_FA : Tendsto (fun s : ℂ ↦ (s - 1) * LA s) (𝓝[≠] 1) (𝓝 (FA 1)) :=
    (hFA_an.continuousAt.continuousWithinAt.tendsto).congr' (hFA_eq.mono fun _ h ↦ h.symm)
  have htend_L₁p : Tendsto (fun s : ℂ ↦ L₁p s / (s - 1)) (𝓝[≠] 1) (𝓝 (deriv L₁p 1)) := by
    have hsl := hL₁p_an.differentiableAt.hasDerivAt.tendsto_slope
    refine hsl.congr' (eventually_mem_nhdsWithin.mono fun s hs ↦ ?_)
    simp [slope_def_field, hL₁p_0]
  have htend_L₁m : Tendsto (fun s : ℂ ↦ L₁m s / (s - 1)) (𝓝[≠] 1) (𝓝 (deriv L₁m 1)) := by
    have hsl := hL₁m_an.differentiableAt.hasDerivAt.tendsto_slope
    refine hsl.congr' (eventually_mem_nhdsWithin.mono fun s hs ↦ ?_)
    simp [slope_def_field, hL₁m_0]
  have htend_sub1 : Tendsto (fun s : ℂ ↦ s - 1) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    simpa using ((continuous_sub_right (1 : ℂ)).continuousAt (x := (1 : ℂ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have htend_prod : Tendsto (fun s : ℂ ↦ ∏ j₁ : Fin 3, ∏ j₂ : Fin 3, L j₁ j₂ s)
      (𝓝[≠] 1) (𝓝 0) := by
    have hmul : Tendsto (fun s : ℂ ↦
        (s - 1) * ((s - 1) * partialDedekindZetaHalfPlane F S s) *
          ((s - 1) * LA s) * ((s - 1) * LA s) *
          (L₁p s / (s - 1)) * (L₁p s / (s - 1)) *
          (L₁m s / (s - 1)) * (L₁m s / (s - 1)) * L₂p s * L₂m s) (𝓝[≠] 1) (𝓝 0) := by
      have hlim := ((((((((htend_sub1.mul htend_resZ).mul htend_FA).mul htend_FA).mul
        htend_L₁p).mul htend_L₁p).mul htend_L₁m).mul htend_L₁m).mul
        hL₂p_an.continuousAt.continuousWithinAt.tendsto).mul
        hL₂m_an.continuousAt.continuousWithinAt.tendsto
      simpa using hlim
    refine hmul.congr' (eventually_mem_nhdsWithin.mono fun s hs ↦ ?_)
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    have hLprod : ∏ j₁ : Fin 3, ∏ j₂ : Fin 3, L j₁ j₂ s =
        partialDedekindZetaHalfPlane F S s * LA s ^ 2 * L₁p s ^ 2 * L₁m s ^ 2 * L₂p s * L₂m s := by
      rw [Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three]
      change partialDedekindZetaHalfPlane F S s * L₁m s * L₁p s *
        (L₁p s * LA s * L₂p s) * (L₁m s * L₂m s * LA s) = _
      ring
    dsimp only
    rw [hLprod]
    field_simp
  have htend_re : Tendsto (fun σ : ℝ ↦ (∏ j₁ : Fin 3, ∏ j₂ : Fin 3, L j₁ j₂ (σ : ℂ)).re)
      (𝓝[>] 1) (𝓝 0) :=
    (Complex.continuous_re.continuousAt (x := (0 : ℂ))).tendsto.comp
      (htend_prod.comp tendsto_ofReal_nhdsGT_one_nhdsNE_one)
  have hge1 : (1 : ℝ) ≤ 0 := ge_of_tendsto htend_re
    (eventually_mem_nhdsWithin.mono fun σ hσ ↦ (hpos σ (Set.mem_Ioi.mp hσ)).1)
  linarith

/-- **Jacquet--Shalika Rankin--Selberg Nonvanishing on $\mathrm{Re}(s) = 1$** (for all
$t \in \mathbb{R}$): if $A_1, A_2$ are Hermitian Satake families of ranks $n_1, n_2$
($n_1 + n_2 > 0$) satisfying $\|A_k(\mathfrak{p})_i\| \le q_{\mathfrak{p}}^{1/2}$ outside $S$,
$L^S(s, A_k \times \overline{A}_k)$ extend meromorphically past $\sigma_0 < 1/(n_1+n_2)$ on the
real line with at most a simple pole at $s = 1$, and $L^S(s, A_1 \times \overline{A}_2)$ extends
holomorphically along $(\sigma_0, 1] + it$, then $L^S(1 + it, A_1 \times \overline{A}_2) \ne 0$. -/
theorem jacquetShalika_rankinSelbergL_ne_zero_on_line_one (F : Type*) [Field F] [NumberField F]
    {n₁ n₂ : ℕ} (hn : 0 < n₁ + n₂)
    (A₁ : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (A₂ : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (t : ℝ)
    (hHerm₁ : ∀ p ∉ S, IsHermitianSatakeTuple (A₁ p))
    (hHerm₂ : ∀ p ∉ S, IsHermitianSatakeTuple (A₂ p))
    (hA₁_bd : ∀ p ∉ S, ∀ i : Fin n₁, ‖A₁ p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ))
    (hA₂_bd : ∀ p ∉ S, ∀ j : Fin n₂, ‖A₂ p j‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ))
    {σ₀ : ℝ} (hσ₀ : σ₀ < 1 / ((n₁ + n₂ : ℕ) : ℝ))
    {L₁₁ L₂₂ L₁₂ : ℂ → ℂ}
    (hL₁₁_diff : DifferentiableOn ℂ L₁₁ {s : ℂ | 1 < s.re})
    (hL₁₁_an : ∀ x : ℝ, σ₀ < x → x < 1 → AnalyticAt ℂ L₁₁ (x : ℂ))
    (hL₁₁_pole : ∃ F₁ : ℂ → ℂ, AnalyticAt ℂ F₁ 1 ∧ ∀ᶠ s in 𝓝[≠] 1, (s - 1) * L₁₁ s = F₁ s)
    (hL₁₁_eq : ∀ s : ℂ, 2 < s.re →
      L₁₁ s = partialRankinDirichlet F A₁ (fun p i ↦ star (A₁ p i)) S s)
    (hL₂₂_diff : DifferentiableOn ℂ L₂₂ {s : ℂ | 1 < s.re})
    (hL₂₂_an : ∀ x : ℝ, σ₀ < x → x < 1 → AnalyticAt ℂ L₂₂ (x : ℂ))
    (hL₂₂_pole : ∃ F₂ : ℂ → ℂ, AnalyticAt ℂ F₂ 1 ∧ ∀ᶠ s in 𝓝[≠] 1, (s - 1) * L₂₂ s = F₂ s)
    (hL₂₂_eq : ∀ s : ℂ, 2 < s.re →
      L₂₂ s = partialRankinDirichlet F A₂ (fun p j ↦ star (A₂ p j)) S s)
    (hL₁₂_diff : DifferentiableOn ℂ L₁₂ {s : ℂ | 1 < s.re})
    (hL₁₂_an : ∀ x : ℝ, σ₀ < x → x ≤ 1 → AnalyticAt ℂ L₁₂ ((x : ℂ) + (t : ℂ) * Complex.I))
    (hL₁₂_eq : ∀ s : ℂ, 2 < s.re →
      L₁₂ s = partialRankinDirichlet F A₁ (fun p j ↦ star (A₂ p j)) S s) :
    L₁₂ (1 + (t : ℂ) * Complex.I) ≠ 0 := by
  intro hzero
  let d : Fin 2 → ℕ := Fin.cases n₁ (fun _ ↦ n₂)
  let A' : ∀ j : Fin 2, HeightOneSpectrum (𝓞 F) → Fin (d j) → ℂ :=
    Fin.cases A₁ (fun _ ↦ satakeTwist F A₂ (-(t : ℂ) * Complex.I))
  let Sfam := isobaricSatake A'
  have hsum_d : ∑ j : Fin 2, d j = n₁ + n₂ := by
    simp only [Fin.sum_univ_two, d, Fin.cases_zero]
    rfl
  have hn' : 0 < ∑ j : Fin 2, d j := hsum_d ▸ hn
  have hσ₀' : σ₀ < 1 / ((∑ j : Fin 2, d j : ℕ) : ℝ) := hsum_d ▸ hσ₀
  have hSfam_herm : ∀ p ∉ S, IsHermitianSatakeTuple (Sfam p) := fun p hp ↦ by
    refine isHermitianSatakeTuple_isobaric fun j ↦ ?_
    fin_cases j
    · exact hHerm₁ p hp
    · exact isHermitianSatakeTuple_twist F (hHerm₂ p hp) (by simp)
  have hA'_bd : ∀ j p, p ∉ S → ∀ i : Fin (d j),
      ‖A' j p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ) := by
    intro j
    induction j using Fin.cases with
    | zero =>
      change ∀ p ∉ S, ∀ i : Fin n₁, ‖A₁ p i‖ ≤ _
      exact hA₁_bd
    | succ j =>
      have hj0 : j = 0 := Subsingleton.elim j 0
      subst hj0
      change ∀ p ∉ S, ∀ i : Fin n₂, ‖satakeTwist F A₂ (-(t : ℂ) * Complex.I) p i‖ ≤ _
      intro p hp i
      rw [norm_satakeTwist]
      simpa using hA₂_bd p hp i
  have hSfam_bd : ∀ p ∉ S, ∀ i : Fin (∑ j, d j),
      ‖Sfam p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ) :=
    fun p hp i ↦ by simpa [Sfam, isobaricSatake_def] using hA'_bd _ p hp _
  let L₁₂p : ℂ → ℂ := fun s ↦ L₁₂ (s + (t : ℂ) * Complex.I)
  let L₂₁m : ℂ → ℂ := fun s ↦ star (L₁₂ (starRingEnd ℂ s + (t : ℂ) * Complex.I))
  let L : Fin 2 → Fin 2 → ℂ → ℂ :=
    Fin.cases (Fin.cases L₁₁ (fun _ ↦ L₁₂p)) (fun _ ↦ Fin.cases L₂₁m (fun _ ↦ L₂₂))
  have hL_diff : ∀ j₁ j₂ : Fin 2, DifferentiableOn ℂ (L j₁ j₂) {s : ℂ | 1 < s.re} := by
    have h12_diff : DifferentiableOn ℂ L₁₂p {s : ℂ | 1 < s.re} := fun s hs ↦
      (hL₁₂_diff.comp (differentiable_id.add_const _).differentiableOn
        (fun z hz ↦ by simpa using hz)) s hs
    have h21_diff : DifferentiableOn ℂ L₂₁m {s : ℂ | 1 < s.re} :=
      differentiableOn_conj_conj_shift hL₁₂_diff
    intro j₁ j₂
    fin_cases j₁ <;> fin_cases j₂
    · exact hL₁₁_diff
    · exact h12_diff
    · exact h21_diff
    · exact hL₂₂_diff
  have hL_eq : ∀ j₁ j₂ : Fin 2, ∀ s : ℂ, 2 < s.re →
      L j₁ j₂ s = partialRankinDirichlet F (A' j₁) (fun p l ↦ star (A' j₂ p l)) S s := by
    have hstar1 : (fun p (l : Fin n₂) ↦ star (satakeTwist F A₂ (-(t : ℂ) * Complex.I) p l)) =
        satakeTwist F (fun p j ↦ star (A₂ p j)) ((t : ℂ) * Complex.I) := by
      ext p j
      rw [star_satakeTwist]
      simp [map_mul]
    intro j₁ j₂ s hs
    fin_cases j₁ <;> fin_cases j₂
    · exact hL₁₁_eq s hs
    · change L₁₂ (s + (t : ℂ) * Complex.I) =
        partialRankinDirichlet F A₁
          (fun p (l : Fin n₂) ↦ star (satakeTwist F A₂ (-(t : ℂ) * Complex.I) p l)) S s
      rw [hstar1, partialRankinDirichlet_twist_right]
      exact hL₁₂_eq _ (by simpa using hs)
    · change star (L₁₂ (starRingEnd ℂ s + (t : ℂ) * Complex.I)) =
        partialRankinDirichlet F (satakeTwist F A₂ (-(t : ℂ) * Complex.I))
          (fun p l ↦ star (A₁ p l)) S s
      rw [partialRankinDirichlet_twist_left, hL₁₂_eq _ (by simpa using hs),
        ← partialRankinDirichlet_star, partialRankinDirichlet_comm]
      have hss : (fun p j ↦ star (star (A₂ p j))) = A₂ := by ext p j; simp
      rw [hss]
      congr 1
      simp [map_add, map_mul]
    · change L₂₂ s = partialRankinDirichlet F (satakeTwist F A₂ (-(t : ℂ) * Complex.I))
        (fun p (l : Fin n₂) ↦ star (satakeTwist F A₂ (-(t : ℂ) * Complex.I) p l)) S s
      rw [hstar1, partialRankinDirichlet_twist_left, partialRankinDirichlet_twist_right]
      have harg : s + (-(t : ℂ) * Complex.I) + (t : ℂ) * Complex.I = s := by ring
      rw [harg]
      exact hL₂₂_eq s hs
  have hiso := (partialRankinDirichlet_isobaric_of_differentiableOn F A' S hA'_bd L hL_diff
    hL_eq).2.1
  obtain ⟨F₁, hF₁_an, hF₁_eq⟩ := hL₁₁_pole
  obtain ⟨F₂, hF₂_an, hF₂_eq⟩ := hL₂₂_pole
  let G₁₂ : ℂ → ℂ := dslope L₁₂p 1
  let G₂₁ : ℂ → ℂ := dslope L₂₁m 1
  have hn_le1 : 1 / ((n₁ + n₂ : ℕ) : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity)
  have hadd1 : AnalyticAt ℂ (fun s : ℂ ↦ s + (t : ℂ) * Complex.I) 1 :=
    analyticAt_id.add analyticAt_const
  have h12_an1 : AnalyticAt ℂ L₁₂p 1 :=
    AnalyticAt.comp (f := fun s : ℂ ↦ s + (t : ℂ) * Complex.I) (x := (1 : ℂ))
      (hL₁₂_an 1 (lt_of_lt_of_le hσ₀ hn_le1) le_rfl) hadd1
  have h21_an1 : AnalyticAt ℂ L₂₁m 1 :=
    analyticAt_conj_conj_shift (by simpa using hL₁₂_an 1 (lt_of_lt_of_le hσ₀ hn_le1) le_rfl)
  have hG₁₂_an : AnalyticAt ℂ G₁₂ 1 := h12_an1.dslope 1
  have hG₂₁_an : AnalyticAt ℂ G₂₁ 1 := h21_an1.dslope 1
  let Fext : ℂ → ℂ := fun s ↦
    if s = 1 then F₁ 1 * F₂ 1 * G₁₂ 1 * G₂₁ 1
    else L₁₁ s * L₂₂ s * L₁₂p s * L₂₁m s
  have hFext_diff : DifferentiableOn ℂ Fext {s : ℂ | 1 < s.re} := by
    intro s hs
    have hprod : DifferentiableWithinAt ℂ (fun z ↦ L₁₁ z * L₂₂ z * L₁₂p z * L₂₁m z)
        {z : ℂ | 1 < z.re} s := by
      have h12d := hL_diff 0 1 s hs
      have h21d := hL_diff 1 0 s hs
      exact ((hL₁₁_diff s hs).mul (hL₂₂_diff s hs)).mul h12d |>.mul h21d
    have hne1 : s ≠ 1 := fun h1 ↦ by
      have hre : 1 < s.re := hs
      rw [h1, Complex.one_re] at hre
      exact lt_irrefl 1 hre
    have hev : Fext =ᶠ[𝓝 s] fun z ↦ L₁₁ z * L₂₂ z * L₁₂p z * L₂₁m z := by
      filter_upwards [(isOpen_ne (x := (1 : ℂ))).mem_nhds hne1] with z hz
      simp [Fext, hz]
    exact hprod.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) (by simp [Fext, hne1])
  have hFext_an : ∀ x : ℝ, σ₀ < x → x ≤ 1 → AnalyticAt ℂ Fext (x : ℂ) := by
    intro x hxσ hx1
    rcases lt_or_eq_of_le hx1 with hx_lt | rfl
    · have hx_ne : (x : ℂ) ≠ 1 := Complex.ofReal_ne_one.mpr hx_lt.ne
      have haddx : AnalyticAt ℂ (fun s : ℂ ↦ s + (t : ℂ) * Complex.I) (x : ℂ) :=
        analyticAt_id.add analyticAt_const
      have h12_anx : AnalyticAt ℂ L₁₂p (x : ℂ) :=
        AnalyticAt.comp (f := fun s : ℂ ↦ s + (t : ℂ) * Complex.I) (x := (x : ℂ))
          (hL₁₂_an x hxσ hx1) haddx
      have h21_anx : AnalyticAt ℂ L₂₁m (x : ℂ) := by
        have hx' := hL₁₂_an x hxσ hx1
        have heq : starRingEnd ℂ (x : ℂ) + (t : ℂ) * Complex.I = (x : ℂ) + (t : ℂ) * Complex.I := by
          simp
        exact analyticAt_conj_conj_shift (heq ▸ hx')
      have hprod_an : AnalyticAt ℂ (fun z ↦ L₁₁ z * L₂₂ z * L₁₂p z * L₂₁m z) (x : ℂ) :=
        (((hL₁₁_an x hxσ hx_lt).mul (hL₂₂_an x hxσ hx_lt)).mul h12_anx).mul h21_anx
      have hev : Fext =ᶠ[𝓝 (x : ℂ)] fun z ↦ L₁₁ z * L₂₂ z * L₁₂p z * L₂₁m z := by
        filter_upwards [(isOpen_ne (x := (1 : ℂ))).mem_nhds hx_ne] with z hz
        simp [Fext, hz]
      exact hprod_an.congr hev.symm
    · have hprod_an1 : AnalyticAt ℂ (fun z ↦ F₁ z * F₂ z * G₁₂ z * G₂₁ z) 1 :=
        (((hF₁_an.mul hF₂_an).mul hG₁₂_an).mul hG₂₁_an)
      have hL₁₂p_0 : L₁₂p 1 = 0 := by simpa [L₁₂p] using hzero
      have hL₂₁m_0 : L₂₁m 1 = 0 := by simp [L₂₁m, hzero]
      have hev1 : (fun z ↦ F₁ z * F₂ z * G₁₂ z * G₂₁ z) =ᶠ[𝓝 (1 : ℂ)] Fext := by
        have hF₁' : ∀ᶠ z in 𝓝[≠] (1 : ℂ), (z - 1) * L₁₁ z = F₁ z := hF₁_eq
        have hF₂' : ∀ᶠ z in 𝓝[≠] (1 : ℂ), (z - 1) * L₂₂ z = F₂ z := hF₂_eq
        rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hF₁'.and hF₂') with ⟨V, hV, hVeq⟩
        filter_upwards [hV] with z hz
        by_cases hz1 : z = 1
        · subst hz1; simp [Fext]
        · obtain ⟨h1z, h2z⟩ := hVeq ⟨hz, hz1⟩
          have hg12 : (z - 1) * G₁₂ z = L₁₂p z := by
            have := sub_smul_dslope L₁₂p 1 z
            rw [smul_eq_mul, hL₁₂p_0, sub_zero] at this
            exact this
          have hg21 : (z - 1) * G₂₁ z = L₂₁m z := by
            have := sub_smul_dslope L₂₁m 1 z
            rw [smul_eq_mul, hL₂₁m_0, sub_zero] at this
            exact this
          simp only [Fext, hz1, ↓reduceIte]
          calc F₁ z * F₂ z * G₁₂ z * G₂₁ z
              = ((z - 1) * L₁₁ z) * ((z - 1) * L₂₂ z) * G₁₂ z * G₂₁ z := by rw [h1z, h2z]
            _ = L₁₁ z * L₂₂ z * ((z - 1) * G₁₂ z) * ((z - 1) * G₂₁ z) := by ring
            _ = L₁₁ z * L₂₂ z * L₁₂p z * L₂₁m z := by rw [hg12, hg21]
      exact hprod_an1.congr hev1
  have hFext_eq : ∀ s : ℂ, 2 < s.re →
      Fext s = partialRankinDirichlet F Sfam (fun p j ↦ star (Sfam p j)) S s := by
    intro s hs
    have hs1 : s ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hs; linarith
    have heq := (hiso s (lt_trans one_lt_two hs)).2
    have hprod : ∏ j₁ : Fin 2, ∏ j₂ : Fin 2, L j₁ j₂ s =
        L₁₁ s * L₂₂ s * L₁₂p s * L₂₁m s := by
      rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
      change L₁₁ s * L₁₂p s * (L₂₁m s * L₂₂ s) = _
      ring
    rw [← heq] at hprod
    simp only [Fext, hs1, ↓reduceIte]
    exact hprod.symm
  exact landau_pole_cancellation_impossibility F hn' Sfam S hSfam_herm hSfam_bd hσ₀' hFext_diff
    hFext_an hFext_eq

/-- **Jacquet--Shalika Standard $L$-Function Nonvanishing at $s = 1$ (and on $\mathrm{Re}(s) = 1$)**
via Rankin--Selberg with the trivial character $\mathbf{1}$: if $A$ is Hermitian away from $S$,
$\|A(\mathfrak{p})_i\| \le q_{\mathfrak{p}}^{1/2}$, $L^S(s, A \times \overline{A})$ and
$\zeta_F^S(s)$ extend meromorphically past $\sigma_0 < 1/(n+1)$ with at most simple poles at $1$,
and $L^S(s, A)$ extends holomorphically along $(\sigma_0, 1] + it$, then $L^S(1 + it, A) \ne 0$. -/
theorem jacquetShalika_standardL_ne_zero_at_one (F : Type*) [Field F] [NumberField F]
    {n : ℕ} (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (t : ℝ)
    (hHerm : ∀ p ∉ S, IsHermitianSatakeTuple (A p))
    (hA_bd : ∀ p ∉ S, ∀ i : Fin n, ‖A p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ))
    {σ₀ : ℝ} (hσ₀ : σ₀ < 1 / ((n + 1 : ℕ) : ℝ))
    {L₁ LA Z : ℂ → ℂ}
    (hLA_diff : DifferentiableOn ℂ LA {s : ℂ | 1 < s.re})
    (hLA_an : ∀ x : ℝ, σ₀ < x → x < 1 → AnalyticAt ℂ LA (x : ℂ))
    (hLA_pole : ∃ FA : ℂ → ℂ, AnalyticAt ℂ FA 1 ∧ ∀ᶠ s in 𝓝[≠] 1, (s - 1) * LA s = FA s)
    (hLA_eq : ∀ s : ℂ, 2 < s.re →
      LA s = partialRankinDirichlet F A (fun p i ↦ star (A p i)) S s)
    (hZ_diff : DifferentiableOn ℂ Z {s : ℂ | 1 < s.re})
    (hZ_an : ∀ x : ℝ, σ₀ < x → x < 1 → AnalyticAt ℂ Z (x : ℂ))
    (hZ_pole : ∃ FZ : ℂ → ℂ, AnalyticAt ℂ FZ 1 ∧ ∀ᶠ s in 𝓝[≠] 1, (s - 1) * Z s = FZ s)
    (hZ_eq : ∀ s : ℂ, 2 < s.re → Z s = partialRankinDirichlet F
      (fun _ (_ : Fin 1) ↦ (1 : ℂ)) (fun _ (_ : Fin 1) ↦ (1 : ℂ)) S s)
    (hL₁_diff : DifferentiableOn ℂ L₁ {s : ℂ | 1 < s.re})
    (hL₁_an : ∀ x : ℝ, σ₀ < x → x ≤ 1 → AnalyticAt ℂ L₁ ((x : ℂ) + (t : ℂ) * Complex.I))
    (hL₁_eq : ∀ s : ℂ, 2 < s.re →
      L₁ s = partialRankinDirichlet F A (fun _ (_ : Fin 1) ↦ (1 : ℂ)) S s) :
    L₁ (1 + (t : ℂ) * Complex.I) ≠ 0 := by
  let A1 : HeightOneSpectrum (𝓞 F) → Fin 1 → ℂ := fun _ _ ↦ 1
  have hstar1 : (fun p (j : Fin 1) ↦ star (A1 p j)) = fun _ _ ↦ (1 : ℂ) := by
    ext p j; simp [A1]
  have hHerm1 : ∀ p ∉ S, IsHermitianSatakeTuple (A1 p) := fun p _ ↦ by
    rw [isHermitianSatakeTuple_iff]
    exact ⟨fun _ ↦ one_ne_zero, by simp [A1]⟩
  have hA1_bd : ∀ p ∉ S, ∀ j : Fin 1, ‖A1 p j‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ) := by
    intro p _ _
    have hp1 : (1 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by
      exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm p).le
    simpa [A1] using Real.one_le_rpow hp1 (by norm_num)
  exact jacquetShalika_rankinSelbergL_ne_zero_on_line_one F (by omega : 0 < n + 1) A A1 S t
    hHerm hHerm1 hA_bd hA1_bd hσ₀ hLA_diff hLA_an hLA_pole hLA_eq hZ_diff hZ_an hZ_pole
    (fun s hs ↦ by rw [hstar1]; exact hZ_eq s hs) hL₁_diff hL₁_an
    (fun s hs ↦ by rw [hstar1]; exact hL₁_eq s hs)

/-- Unconditional specialization over $\mathbb{Q}$ using `partialDedekindZetaHalfPlane ℚ S`:
for every $t \in \mathbb{R}$, $L^S(1 + it, A) \ne 0$ whenever $L^S(s, A \times \overline{A})$
and $L^S(s, A)$ continue across $(0, 1]$ / $(0, 1] + it$. -/
theorem jacquetShalika_standardL_ne_zero_on_line_one_rat {n : ℕ}
    (A : HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (t : ℝ)
    (hHerm : ∀ p ∉ S, IsHermitianSatakeTuple (A p))
    (hA_bd : ∀ p ∉ S, ∀ i : Fin n, ‖A p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ))
    {L₁ LA : ℂ → ℂ}
    (hLA_diff : DifferentiableOn ℂ LA {s : ℂ | 1 < s.re})
    (hLA_an : ∀ x : ℝ, 0 < x → x < 1 → AnalyticAt ℂ LA (x : ℂ))
    (hLA_pole : ∃ FA : ℂ → ℂ, AnalyticAt ℂ FA 1 ∧ ∀ᶠ s in 𝓝[≠] 1, (s - 1) * LA s = FA s)
    (hLA_eq : ∀ s : ℂ, 2 < s.re →
      LA s = partialRankinDirichlet ℚ A (fun p i ↦ star (A p i)) S s)
    (hL₁_diff : DifferentiableOn ℂ L₁ {s : ℂ | 1 < s.re})
    (hL₁_an : ∀ x : ℝ, 0 < x → x ≤ 1 → AnalyticAt ℂ L₁ ((x : ℂ) + (t : ℂ) * Complex.I))
    (hL₁_eq : ∀ s : ℂ, 2 < s.re →
      L₁ s = partialRankinDirichlet ℚ A (fun _ (_ : Fin 1) ↦ (1 : ℂ)) S s) :
    L₁ (1 + (t : ℂ) * Complex.I) ≠ 0 := by
  let Z := partialDedekindZetaHalfPlane ℚ S
  have hΩ_open : IsOpen {z : ℂ | (0 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hfr1 : (1 - 1 / (Module.finrank ℚ ℚ : ℝ) : ℝ) = 0 := by simp
  have hZ_diff : DifferentiableOn ℂ Z {s : ℂ | 1 < s.re} := by
    refine (differentiableOn_partialDedekindZetaHalfPlane_compl ℚ S).mono fun z hz ↦ ?_
    have hzre : (1 : ℝ) < z.re := hz
    exact ⟨by simp only [Set.mem_ofPred_eq, hfr1]; linarith,
      fun hz1 ↦ by rw [hz1, Complex.one_re] at hzre; exact lt_irrefl 1 hzre⟩
  have hZ_an : ∀ x : ℝ, 0 < x → x < 1 → AnalyticAt ℂ Z (x : ℂ) := by
    intro x hx0 hx1
    have hcomp_diff : DifferentiableOn ℂ Z ({z : ℂ | (0 : ℝ) < z.re} \ {1}) := by
      simpa only [hfr1] using differentiableOn_partialDedekindZetaHalfPlane_compl ℚ S
    have hopen : IsOpen ({z : ℂ | (0 : ℝ) < z.re} \ {1}) := hΩ_open.sdiff isClosed_singleton
    have hx_mem : (x : ℂ) ∈ {z : ℂ | (0 : ℝ) < z.re} \ {1} :=
      ⟨by simpa using hx0, Complex.ofReal_ne_one.mpr hx1.ne⟩
    exact hcomp_diff.analyticAt (hopen.mem_nhds hx_mem)
  obtain ⟨GZ, _, hGZ_an, hZ_hev, _, _, _⟩ := meromorphicAt_partialDedekindZetaHalfPlane_one ℚ S
  have hZ_pole : ∃ FZ : ℂ → ℂ, AnalyticAt ℂ FZ 1 ∧ ∀ᶠ s in 𝓝[≠] 1, (s - 1) * Z s = FZ s := by
    refine ⟨fun s ↦ (partialDedekindZetaResidue ℚ S : ℂ) + (s - 1) * GZ s,
      analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hGZ_an), ?_⟩
    filter_upwards [hZ_hev, self_mem_nhdsWithin] with s hs hs1
    have hs_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    change (s - 1) * partialDedekindZetaHalfPlane ℚ S s = _
    rw [hs, mul_add, mul_div_cancel₀ _ hs_ne]
  exact jacquetShalika_standardL_ne_zero_at_one ℚ A S t hHerm hA_bd
    (by positivity : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ))
    hLA_diff hLA_an hLA_pole hLA_eq hZ_diff hZ_an hZ_pole
    (fun s hs ↦ partialDedekindZetaHalfPlane_eq_partialRankinDirichlet_one ℚ S
      (lt_trans one_lt_two hs))
    hL₁_diff hL₁_an hL₁_eq

end JacquetShalikaLineOne

end JacquetShalika

