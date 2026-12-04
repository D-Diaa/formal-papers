module

public import PaperLib.Dynamics.LocalHolomorphicDynamics.BrjunoMajorant
public import PaperLib.Dynamics.LocalHolomorphicDynamics.BrjunoMultiplier.FormalSchroeder
public import PaperLib.Dynamics.LocalHolomorphicDynamics.BrjunoMultiplier.Witnesses
public import PaperLib.Dynamics.LocalHolomorphicDynamics.SiegelDisk

import Mathlib.Analysis.Analytic.Order
import TauCeti.Analysis.Analytic.Inverse

/-!
# Siegel–Brjuno Analytic Linearization Theorem

This module formalizes the **Siegel–Brjuno analytic linearization theorem** for one-dimensional
holomorphic germs over `ℂ`. Given an analytic germ `f : ℂ → ℂ` fixing `z₀ ∈ ℂ` whose multiplier
`λ = deriv f z₀` satisfies the Brjuno small-divisor condition `Dynamics.IsBrjunoMultiplier` (and in
particular whenever `λ` satisfies `Dynamics.IsDiophantineMultiplier` or
`Dynamics.IsDiophantineMultiplierWith`), the unique normalized formal Schröder conjugacy power
series `PowerSeries.formalSchroederConj` converges on an open disc around `0`, producing a
normalized local analytic rotation disk (Siegel disk) `Dynamics.IsLocalRotationDisk` and a
normalized Koenigs linearizer `Dynamics.IsKoenigsLinearizer` at `z₀` (and `z₀ ∈ fatouSet f` when
`f` is entire).

We also provide the domain-authentic quadratic Diophantine/Brjuno positive witness
`q_{λ_*}(z) = exp(2πi√2) z + z ^ 2` at `0`, complementing the Cremer non-linearizability witness
`q_{λ_2}(z) = λ_2 z + z ^ 2` in the companion module.

## Main declarations

- `Dynamics.smallDivisorMin_eq_seqMinScale`: identification of `Dynamics.smallDivisorMin μ m` with
  `Dynamics.seqMinScale (fun r ↦ ‖μ ^ r - 1‖) m` for all `m : ℕ`.
- `Dynamics.IsBrjunoMultiplier.exists_pow_bound_norm_coeff_formalSchroederConj`: exponential growth
  bound `‖coeff n (formalSchroederConj F μ)‖ ≤ M ^ n` (`n ≥ 1`) when `μ` is Brjuno and
  `‖coeff k F‖ ≤ 1` for `k ≥ 2`.
- `Dynamics.IsBrjunoMultiplier.isIrrationallyIndifferentFixedPt`,
  `Dynamics.IsBrjunoMultiplier.exists_isLocalRotationDisk`,
  `Dynamics.IsBrjunoMultiplier.exists_isKoenigsLinearizer`,
  `Dynamics.IsBrjunoMultiplier.mem_fatouSet`: Siegel–Brjuno analytic linearization theorem for
  Brjuno multipliers.
- `Dynamics.IsDiophantineMultiplierWith.isIrrationallyIndifferentFixedPt`,
  `Dynamics.IsDiophantineMultiplierWith.exists_isLocalRotationDisk`,
  `Dynamics.IsDiophantineMultiplierWith.exists_isKoenigsLinearizer`,
  `Dynamics.IsDiophantineMultiplierWith.mem_fatouSet`,
  `Dynamics.IsDiophantineMultiplier.isIrrationallyIndifferentFixedPt`,
  `Dynamics.IsDiophantineMultiplier.exists_isLocalRotationDisk`,
  `Dynamics.IsDiophantineMultiplier.exists_isKoenigsLinearizer`,
  `Dynamics.IsDiophantineMultiplier.mem_fatouSet`: Siegel's Diophantine analytic linearization
  theorem.
- `Dynamics.isIrrationallyIndifferentFixedPt_sqrtTwoMultiplier_quadratic_zero`,
  `Dynamics.exists_isLocalRotationDisk_sqrtTwoMultiplier_quadratic_zero`,
  `Dynamics.exists_isKoenigsLinearizer_sqrtTwoMultiplier_quadratic_zero`,
  `Dynamics.zero_mem_fatouSet_sqrtTwoMultiplier_quadratic`: positive nonlinear quadratic witness
  `z ↦ sqrtTwoMultiplier * z + z ^ 2` at `0`.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped Polynomial PowerSeries NNReal ENNReal

namespace Dynamics

/-! ### Small-divisor scale bridge and formal Schröder coefficient bounds -/

/-- Identification of the multiplier small-divisor minimum `Dynamics.smallDivisorMin μ m` with the
abstract sequence minimum scale `Dynamics.seqMinScale (fun r ↦ ‖μ ^ r - 1‖) m` for every `m : ℕ`
(including `m = 0`, where both take the value `0`). -/
theorem smallDivisorMin_eq_seqMinScale (μ : ℂ) (m : ℕ) :
    smallDivisorMin μ m = seqMinScale (fun r ↦ ‖μ ^ r - 1‖) m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    apply le_antisymm
    · rw [le_seqMinScale_iff hm]
      exact fun k hk hkm ↦ smallDivisorMin_le_norm_pow_sub_one μ hk hkm
    · rw [le_smallDivisorMin_iff μ hm]
      exact fun k hk hkm ↦ seqMinScale_le hk hkm

/-- **Brjuno exponential bound on formal Schröder conjugacy coefficients**: if `μ : ℂ` is a Brjuno
multiplier and `F : ℂ⟦X⟧` satisfies `‖PowerSeries.coeff k F‖ ≤ 1` for all `k ≥ 2`, then there exists
`M ≥ 1` such that `‖PowerSeries.coeff n (PowerSeries.formalSchroederConj F μ)‖ ≤ M ^ n` for every
`n ≥ 1`. -/
theorem IsBrjunoMultiplier.exists_pow_bound_norm_coeff_formalSchroederConj {F : ℂ⟦X⟧} {μ : ℂ}
    (hb : IsBrjunoMultiplier μ) (hFk : ∀ k : ℕ, 2 ≤ k → ‖PowerSeries.coeff k F‖ ≤ 1) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ, 1 ≤ n →
      ‖PowerSeries.coeff n (PowerSeries.formalSchroederConj F μ)‖ ≤ M ^ n := by
  obtain ⟨hμ_norm, hμ_ne, hμ_sum⟩ := isBrjunoMultiplier_iff.mp hb
  let d : ℕ → ℝ := fun r ↦ ‖μ ^ r - 1‖
  have hd : IsSubadditiveDivisorSeq d := isSubadditiveDivisorSeq_norm_pow_sub_one hμ_norm hμ_ne
  have hd_sum : Summable (fun j : ℕ ↦
      (1 / 2 : ℝ) ^ j * Real.log (2 / seqMinScale d (2 ^ (j + 1)))) :=
    hμ_sum.congr fun j ↦ by rw [smallDivisorMin_eq_seqMinScale]
  let H : ℂ⟦X⟧ := PowerSeries.formalSchroederConj F μ
  let c : ℕ → ℝ := fun n ↦ ‖PowerSeries.coeff n H‖
  have hc0 : c 0 = 0 := by simp [c, H]
  have hc1 : c 1 ≤ 1 := by simp [c, H]
  have hcnonneg : ∀ n : ℕ, 0 ≤ c n := fun n ↦ norm_nonneg _
  refine exists_pow_bound_of_brjuno_recurrence hd hd_sum hc0 hcnonneg hc1 fun n hn ↦ ?_
  have hrec := PowerSeries.coeff_formalSchroederConj_of_two_le F μ hn
  have hdenom : ‖(μ ^ n - μ)⁻¹‖ = (d (n - 1))⁻¹ := by
    rw [norm_inv, show μ ^ n - μ = μ * (μ ^ (n - 1) - 1) by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [show r + 2 - 1 = r + 1 by omega]; ring,
      norm_mul, hμ_norm, one_mul]
  change ‖PowerSeries.coeff n H‖ ≤ _
  rw [show H = PowerSeries.formalSchroederConj F μ from rfl, hrec, norm_mul, hdenom]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg _))
  rw [map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [PowerSeries.coeff_C_mul, norm_mul]
  set T : ℂ⟦X⟧ := ∑ m ∈ Finset.Ico 1 n, PowerSeries.C (PowerSeries.coeff m H) * PowerSeries.X ^ m
  have hT_coeff : ∀ j : ℕ, j < n → PowerSeries.coeff j T = PowerSeries.coeff j H := fun j hj ↦ by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [T, map_sum]
      rw [PowerSeries.coeff_formalSchroederConj_zero, Finset.sum_eq_zero]
      intro m hm
      have hm0 : m ≠ 0 := by have := (Finset.mem_Ico.mp hm).1; omega
      simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hm0.symm]
    · have hj_mem : j ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, hj⟩
      simp only [T, map_sum]
      rw [Finset.sum_eq_single j
        (fun m _ hmj ↦ by simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hmj.symm])
        (fun hnot ↦ absurd hj_mem hnot)]
      simp [PowerSeries.coeff_C_mul]
  have hpow_le : ‖PowerSeries.coeff n (T ^ k)‖ ≤ PowerSeries.coeff n ((PowerSeries.mk c) ^ k) := by
    rw [PowerSeries.coeff_pow, PowerSeries.coeff_pow]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl ↦ ?_)
    rw [norm_prod]
    by_cases hpos : ∀ i ∈ Finset.range k, 1 ≤ l i
    · refine le_of_eq (Finset.prod_congr rfl fun i hi ↦ ?_)
      have hli_lt : l i < n := by
        have hsum : ∑ j ∈ Finset.range k, l j = n := (Finset.mem_finsuppAntidiag.mp hl).1
        have hmem0 : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
        have hmem1 : 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
        by_cases hi0 : i = 0
        · subst hi0
          have hle : l 0 + l 1 ≤ ∑ j ∈ Finset.range k, l j := by
            simpa using Finset.add_le_sum (fun j _ ↦ Nat.zero_le (l j)) hmem0 hmem1 (by decide)
          have h1 := hpos 1 hmem1; omega
        · have hle : l i + l 0 ≤ ∑ j ∈ Finset.range k, l j := by
            simpa using Finset.add_le_sum (fun j _ ↦ Nat.zero_le (l j)) hi hmem0 hi0
          have h0 := hpos 0 hmem0; omega
      rw [hT_coeff (l i) hli_lt, PowerSeries.coeff_mk]
    · push Not at hpos
      obtain ⟨i, hi, hli⟩ := hpos
      have hli0 : l i = 0 := by omega
      rw [Finset.prod_eq_zero hi (by rw [hli0, hT_coeff 0 (by omega)]; simp [H]),
        Finset.prod_eq_zero hi (by simp [hli0, hc0])]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hFk k hk2)).trans hpow_le

/-! ### Truncated polynomial composition and analytic power-series realization -/

private lemma coeff_comp_trunc_sub_eq_zero {R : Type*} [CommRing R] {F H : R⟦X⟧} {μ : R}
    (hH0 : PowerSeries.constantCoeff H = 0)
    (hconj : F.subst H = H.subst (PowerSeries.C μ * PowerSeries.X)) (N : ℕ) :
    let F_N : R[X] :=
      ∑ k ∈ Finset.range (N + 1), Polynomial.C (PowerSeries.coeff k F) * Polynomial.X ^ k
    let H_N : R[X] :=
      ∑ n ∈ Finset.range (N + 1), Polynomial.C (PowerSeries.coeff n H) * Polynomial.X ^ n
    let Q_N : R[X] := F_N.comp H_N - H_N.comp (Polynomial.C μ * Polynomial.X)
    Polynomial.X ^ (N + 1) ∣ Q_N := by
  intro F_N H_N Q_N
  rw [Polynomial.X_pow_dvd_iff]
  intro m hm
  have htrunc_coeff : ∀ (G : R⟦X⟧) (k : ℕ), k ≤ N →
      PowerSeries.coeff k
        ((∑ j ∈ Finset.range (N + 1),
          Polynomial.C (PowerSeries.coeff j G) * Polynomial.X ^ j : R[X]) : R⟦X⟧) =
        PowerSeries.coeff k G := fun G k hk ↦ by
    have hk_mem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff, Finset.sum_eq_single k
      (fun j _ hjk ↦ by simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hjk.symm])
      (fun hnot ↦ absurd hk_mem hnot)]
    simp [Polynomial.coeff_C_mul]
  have hFN_coeff : ∀ k ≤ N, PowerSeries.coeff k (F_N : R⟦X⟧) = PowerSeries.coeff k F :=
    htrunc_coeff F
  have hHN_coeff : ∀ n ≤ N, PowerSeries.coeff n (H_N : R⟦X⟧) = PowerSeries.coeff n H :=
    htrunc_coeff H
  have hHN0 : PowerSeries.constantCoeff (H_N : R⟦X⟧) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hHN_coeff 0 (Nat.zero_le N),
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hH0]
  have hH_dvd : PowerSeries.X ^ (N + 1) ∣ H - (H_N : R⟦X⟧) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    rw [map_sub, hHN_coeff k (by omega), sub_self]
  have hHs : PowerSeries.HasSubst H := .of_constantCoeff_zero' hH0
  have hHNs : PowerSeries.HasSubst (H_N : R⟦X⟧) := .of_constantCoeff_zero' hHN0
  have hμs : PowerSeries.HasSubst (PowerSeries.C μ * PowerSeries.X : R⟦X⟧) :=
    .of_constantCoeff_zero' (by simp)
  have hcoe_comp : ∀ P Q : R[X], PowerSeries.HasSubst (Q : R⟦X⟧) →
      ((P.comp Q : R[X]) : R⟦X⟧) = (P : R⟦X⟧).subst (Q : R⟦X⟧) := fun P Q hQs ↦ by
    rw [PowerSeries.subst_coe hQs, Polynomial.aeval_eq_sum_range,
      P.comp_eq_sum_left,
      P.sum_over_range' (fun _ ↦ by simp) (P.natDegree + 1) (Nat.lt_succ_self _)]
    change (Polynomial.coeToPowerSeries.ringHom (R := R)) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (((Polynomial.C (P.coeff i) * Q ^ i : R[X]) : R⟦X⟧)) = P.coeff i • (Q : R⟦X⟧) ^ i
    rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Algebra.smul_def,
      PowerSeries.algebraMap_eq]
  have hcomp1 : ((F_N.comp H_N : R[X]) : R⟦X⟧) = (F_N : R⟦X⟧).subst (H_N : R⟦X⟧) :=
    hcoe_comp F_N H_N hHNs
  have hμ_coe : ((Polynomial.C μ * Polynomial.X : R[X]) : R⟦X⟧) =
      PowerSeries.C μ * PowerSeries.X := by
    rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
  have hcomp2 : ((H_N.comp (Polynomial.C μ * Polynomial.X) : R[X]) : R⟦X⟧) =
      (H_N : R⟦X⟧).subst (PowerSeries.C μ * PowerSeries.X) := by
    rw [hcoe_comp H_N (Polynomial.C μ * Polynomial.X) (hμ_coe.symm ▸ hμs), hμ_coe]
  have hpow_dvd : ∀ d : ℕ, PowerSeries.X ^ (N + 1) ∣ H ^ d - (H_N : R⟦X⟧) ^ d := fun d ↦ by
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
      rw [← geom_sum₂_mul H (H_N : R⟦X⟧) (d' + 1)]
      exact dvd_mul_of_dvd_right hH_dvd _
  have h1 : PowerSeries.coeff m (F.subst H) =
      PowerSeries.coeff m ((F_N : R⟦X⟧).subst (H_N : R⟦X⟧)) := by
    rw [PowerSeries.coeff_subst' hHs F m, PowerSeries.coeff_subst' hHNs (F_N : R⟦X⟧) m]
    have hsupp : ∀ (G₁ G₂ : R⟦X⟧), PowerSeries.constantCoeff G₂ = 0 →
        Function.support (fun d ↦ PowerSeries.coeff d G₁ • PowerSeries.coeff m (G₂ ^ d)) ⊆
          ↑(Finset.range (N + 1)) := fun G₁ G₂ hG₂0 d hd ↦ by
      simp only [Function.mem_support, smul_eq_mul, ne_eq] at hd
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      obtain ⟨U, hU⟩ := PowerSeries.X_dvd_iff.mpr hG₂0
      have hc0 : PowerSeries.coeff m (G₂ ^ d) = 0 := by
        rw [hU, mul_pow, PowerSeries.coeff_X_pow_mul']
        exact ite_eq_right (by omega)
      exact hd (by rw [hc0, mul_zero])
    rw [finsum_eq_sum_of_support_subset _ (hsupp F H hH0),
      finsum_eq_sum_of_support_subset _ (hsupp (F_N : R⟦X⟧) (H_N : R⟦X⟧) hHN0)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_le : d ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have hpow_m : PowerSeries.coeff m (H ^ d) = PowerSeries.coeff m ((H_N : R⟦X⟧) ^ d) := by
      have hsub0 := (PowerSeries.X_pow_dvd_iff.mp (hpow_dvd d)) m hm
      rwa [map_sub, sub_eq_zero] at hsub0
    rw [smul_eq_mul, smul_eq_mul, hFN_coeff d hd_le, hpow_m]
  have hrescale_eq : ∀ G : R⟦X⟧,
      G.subst (PowerSeries.C μ * PowerSeries.X) = PowerSeries.rescale μ G := fun G ↦ by
    rw [PowerSeries.rescale_eq_subst, Algebra.smul_def, PowerSeries.algebraMap_eq]
  have h2 : PowerSeries.coeff m (H.subst (PowerSeries.C μ * PowerSeries.X)) =
      PowerSeries.coeff m ((H_N : R⟦X⟧).subst (PowerSeries.C μ * PowerSeries.X)) := by
    rw [hrescale_eq H, hrescale_eq (H_N : R⟦X⟧), PowerSeries.coeff_rescale,
      PowerSeries.coeff_rescale, hHN_coeff m (by omega)]
  have hQ_coe : (Q_N : R⟦X⟧) =
      ((F_N.comp H_N : R[X]) : R⟦X⟧) - ((H_N.comp (Polynomial.C μ * Polynomial.X) : R[X]) : R⟦X⟧) :=
    Polynomial.coe_sub _ _
  rw [← Polynomial.coeff_coe, hQ_coe, map_sub, hcomp1, hcomp2, ← h1, ← h2, hconj, sub_self]

private lemma eval_finset_sum_monomial (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    (∑ k ∈ Finset.range n, Polynomial.C (a k) * Polynomial.X ^ k).eval z =
      ∑ k ∈ Finset.range n, a k * z ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.eval_add, ih]
    simp

private lemma eval_sub_eval_eq_sub_mul_geom {P : ℂ[X]} (u v : ℂ) :
    P.eval u - P.eval v =
      (u - v) * ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * ∑ i ∈ Finset.range k, u ^ i * v ^ (k - 1 - i) := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc
    P.coeff k * u ^ k - P.coeff k * v ^ k
      = P.coeff k * (u ^ k - v ^ k) := by ring
    _ = P.coeff k * ((∑ i ∈ Finset.range k, u ^ i * v ^ (k - 1 - i)) * (u - v)) := by
          rw [geom_sum₂_mul u v k]
    _ = (u - v) * (P.coeff k * ∑ i ∈ Finset.range k, u ^ i * v ^ (k - 1 - i)) := by ring

private lemma hasFPowerSeriesAt_taylor_decomp {g : ℂ → ℂ} {a : ℕ → ℂ}
    (hg : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ a) 0) (N : ℕ) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧ ∀ᶠ w in 𝓝 (0 : ℂ),
      g w = (∑ k ∈ Finset.range (N + 1), a k * w ^ k) + w ^ (N + 1) * R w := by
  induction N generalizing g a with
  | zero =>
    have hg0 : g 0 = a 0 := by
      have h0 := hg.coeff_zero 1
      simpa using h0.symm
    refine ⟨dslope g 0, hg.analyticAt.dslope 0, Eventually.of_forall fun w ↦ ?_⟩
    have hsl : w * dslope g 0 w = g w - a 0 := by
      simpa [hg0] using sub_smul_dslope g 0 w
    rw [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one]
    linear_combination -hsl
  | succ N ih =>
    have hg0 : g 0 = a 0 := by
      have h0 := hg.coeff_zero 1
      simpa using h0.symm
    have hd : HasFPowerSeriesAt (dslope g 0)
        (FormalMultilinearSeries.ofScalars ℂ (fun k ↦ a (k + 1))) 0 := by
      convert hg.dslope_fslope using 1
      ext k
      simp [FormalMultilinearSeries.apply_eq_prod_smul_coeff]
    obtain ⟨R, hR_an, hR_ev⟩ := ih hd
    refine ⟨R, hR_an, ?_⟩
    filter_upwards [hR_ev] with w hw
    have hsl : w * dslope g 0 w = g w - a 0 := by
      simpa [hg0] using sub_smul_dslope g 0 w
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one]
    have hsum : w * ∑ k ∈ Finset.range (N + 1), a (k + 1) * w ^ k =
        ∑ k ∈ Finset.range (N + 1), a (k + 1) * w ^ (k + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring
    calc
      g w = a 0 + w * dslope g 0 w := by linear_combination -hsl
      _ = a 0 + w * ((∑ k ∈ Finset.range (N + 1), a (k + 1) * w ^ k) + w ^ (N + 1) * R w) := by
          rw [hw]
      _ = (∑ k ∈ Finset.range (N + 1), a (k + 1) * w ^ (k + 1) + a 0) + w ^ (N + 2) * R w := by
          rw [mul_add, hsum, ← mul_assoc, ← pow_succ']; ring

private lemma eventuallyEq_comp_of_formal_conj {f₀ ψ₀ : ℂ → ℂ} {b s : ℕ → ℂ} {μ : ℂ}
    (hf₀ : HasFPowerSeriesAt f₀ (FormalMultilinearSeries.ofScalars ℂ b) 0)
    (hψ₀ : HasFPowerSeriesAt ψ₀ (FormalMultilinearSeries.ofScalars ℂ s) 0)
    (hs0 : s 0 = 0)
    (hconj : (PowerSeries.mk b).subst (PowerSeries.mk s) =
      (PowerSeries.mk s).subst (PowerSeries.C μ * PowerSeries.X)) :
    (f₀ ∘ ψ₀) =ᶠ[𝓝 (0 : ℂ)] fun w ↦ ψ₀ (μ * w) := by
  have hψ0_val : ψ₀ 0 = 0 := (hψ₀.coeff_zero 1).symm.trans (by simpa using hs0)
  let D : ℂ → ℂ := fun w ↦ f₀ (ψ₀ w) - ψ₀ (μ * w)
  have hμ_an : AnalyticAt ℂ (fun w : ℂ ↦ μ * w) 0 := analyticAt_const.fun_mul analyticAt_id
  have hD_an : AnalyticAt ℂ D 0 :=
    (hf₀.analyticAt.comp_of_eq hψ₀.analyticAt hψ0_val).fun_sub
      (hψ₀.analyticAt.comp_of_eq hμ_an (mul_zero μ))
  suffices htop : analyticOrderAt D 0 = ⊤ by
    filter_upwards [analyticOrderAt_eq_top.mp htop] with w hw
    exact sub_eq_zero.mp hw
  rw [ENat.eq_top_iff_forall_ge]
  intro m
  refine le_trans (Nat.cast_le.mpr (Nat.le_succ m)) ?_
  rw [natCast_le_analyticOrderAt hD_an]
  obtain ⟨R_f, hRf_an, hRf_ev⟩ := hasFPowerSeriesAt_taylor_decomp hf₀ m
  obtain ⟨R_ψ, hRψ_an, hRψ_ev⟩ := hasFPowerSeriesAt_taylor_decomp hψ₀ m
  let A : ℂ → ℂ := dslope ψ₀ 0
  have hA_an : AnalyticAt ℂ A 0 := hψ₀.analyticAt.dslope 0
  have hA_eq : ∀ w : ℂ, ψ₀ w = w * A w := fun w ↦ by
    simpa [A, hψ0_val] using (sub_smul_dslope ψ₀ 0 w).symm
  let F_m : ℂ[X] := ∑ k ∈ Finset.range (m + 1), Polynomial.C (b k) * Polynomial.X ^ k
  let H_m : ℂ[X] := ∑ n ∈ Finset.range (m + 1), Polynomial.C (s n) * Polynomial.X ^ n
  have hH0_ps : PowerSeries.constantCoeff (PowerSeries.mk s) = 0 := by simp [hs0]
  have hdvd : Polynomial.X ^ (m + 1) ∣ F_m.comp H_m - H_m.comp (Polynomial.C μ * Polynomial.X) := by
    simpa [F_m, H_m] using coeff_comp_trunc_sub_eq_zero hH0_ps hconj m
  obtain ⟨P_rem, hP_rem⟩ := hdvd
  let S_poly : ℂ → ℂ := fun w ↦
    ∑ k ∈ Finset.range (F_m.natDegree + 1),
      F_m.coeff k * ∑ i ∈ Finset.range k, (ψ₀ w) ^ i * (H_m.eval w) ^ (k - 1 - i)
  have hS_an : AnalyticAt ℂ S_poly 0 := by
    refine Finset.analyticAt_fun_sum _ fun k _ ↦ analyticAt_const.fun_mul ?_
    refine Finset.analyticAt_fun_sum _ fun i _ ↦ ?_
    exact (hψ₀.analyticAt.fun_pow i).fun_mul
      ((H_m.differentiable.differentiableOn.analyticAt Filter.univ_mem).fun_pow _)
  let K : ℂ → ℂ := fun w ↦
    (A w) ^ (m + 1) * R_f (ψ₀ w) + R_ψ w * S_poly w + P_rem.eval w - μ ^ (m + 1) * R_ψ (μ * w)
  have hK_an : AnalyticAt ℂ K 0 :=
    ((((hA_an.fun_pow (m + 1)).fun_mul (hRf_an.comp_of_eq hψ₀.analyticAt hψ0_val)).fun_add
      (hRψ_an.fun_mul hS_an)).fun_add
        (P_rem.differentiable.differentiableOn.analyticAt Filter.univ_mem)).fun_sub
      (analyticAt_const.fun_mul (hRψ_an.comp_of_eq hμ_an (mul_zero μ)))
  refine ⟨K, hK_an, ?_⟩
  have hψ_tends : Tendsto ψ₀ (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa [hψ0_val] using hψ₀.analyticAt.continuousAt.tendsto
  have hμ_tends : Tendsto (fun w : ℂ ↦ μ * w) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa using hμ_an.continuousAt.tendsto
  filter_upwards [hψ_tends.eventually hRf_ev, hRψ_ev, hμ_tends.eventually hRψ_ev]
    with w hfw hψw hψμw
  have hFm_ψ : ∑ k ∈ Finset.range (m + 1), b k * (ψ₀ w) ^ k = F_m.eval (ψ₀ w) :=
    (eval_finset_sum_monomial b (m + 1) (ψ₀ w)).symm
  have hHm_w : ∑ n ∈ Finset.range (m + 1), s n * w ^ n = H_m.eval w :=
    (eval_finset_sum_monomial s (m + 1) w).symm
  have hHm_μw : ∑ n ∈ Finset.range (m + 1), s n * (μ * w) ^ n = H_m.eval (μ * w) :=
    (eval_finset_sum_monomial s (m + 1) (μ * w)).symm
  have hψ_sub : ψ₀ w - H_m.eval w = w ^ (m + 1) * R_ψ w := by
    rw [← hHm_w]; linear_combination hψw
  have hFm_diff : F_m.eval (ψ₀ w) - F_m.eval (H_m.eval w) = w ^ (m + 1) * (R_ψ w * S_poly w) := by
    rw [eval_sub_eval_eq_sub_mul_geom, hψ_sub]; ring
  have hQ_eval : F_m.eval (H_m.eval w) - H_m.eval (μ * w) = w ^ (m + 1) * P_rem.eval w := by
    have hev := congr_arg (Polynomial.eval w) hP_rem
    simpa [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] using hev
  have hψ_pow : (ψ₀ w) ^ (m + 1) = w ^ (m + 1) * (A w) ^ (m + 1) := by
    rw [hA_eq w, mul_pow]
  have hμ_pow : (μ * w) ^ (m + 1) = w ^ (m + 1) * μ ^ (m + 1) := by
    rw [mul_pow, mul_comm]
  rw [hFm_ψ, hψ_pow] at hfw
  rw [hHm_μw, hμ_pow] at hψμw
  change D w = (w - 0) ^ (m + 1) * K w
  rw [sub_zero]
  dsimp only [D, K]
  linear_combination hfw - hψμw + hFm_diff + hQ_eval

private lemma exists_rescaled_germ {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hfix : IsFixedPt f z₀) :
    ∃ (η : ℝ) (f₀ : ℂ → ℂ) (b : ℕ → ℂ),
      0 < η ∧ b 0 = 0 ∧ b 1 = deriv f z₀ ∧ (∀ k : ℕ, 2 ≤ k → ‖b k‖ ≤ 1) ∧
      HasFPowerSeriesAt f₀ (FormalMultilinearSeries.ofScalars ℂ b) 0 ∧
      ∀ w : ℂ, f (z₀ + (η : ℂ) * w) = z₀ + (η : ℂ) * f₀ w := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨C, r, hC, hr, hp_le⟩ := p.le_mul_pow_of_radius_pos hp.radius_pos
  let η : ℝ := (max 1 (max r (C * r ^ 2)))⁻¹
  have hmax_ge1 : 1 ≤ max 1 (max r (C * r ^ 2)) := le_max_left _ _
  have hmax_pos : 0 < max 1 (max r (C * r ^ 2)) := zero_lt_one.trans_le hmax_ge1
  have hη_pos : 0 < η := inv_pos.mpr hmax_pos
  have hη_ne : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη_pos.ne'
  have hrη_le1 : r * η ≤ 1 := by
    have hr_le : r ≤ max 1 (max r (C * r ^ 2)) := (le_max_left _ _).trans (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_right hr_le hη_pos.le).trans_eq (mul_inv_cancel₀ hmax_pos.ne')
  have hCr2η_le1 : (C * r ^ 2) * η ≤ 1 := by
    have hCr_le : C * r ^ 2 ≤ max 1 (max r (C * r ^ 2)) :=
      (le_max_right _ _).trans (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_right hCr_le hη_pos.le).trans_eq (mul_inv_cancel₀ hmax_pos.ne')
  let f₀ : ℂ → ℂ := fun w ↦ (η : ℂ)⁻¹ * (f (z₀ + (η : ℂ) * w) - z₀)
  let b : ℕ → ℂ := fun k ↦ if k = 0 then 0 else (η : ℂ) ^ (k - 1) * p.coeff k
  have hp0 : p.coeff 0 = z₀ := (hp.coeff_zero 1).trans hfix.eq
  have hp1 : p.coeff 1 = deriv f z₀ := by rw [hp.deriv]; rfl
  have hb0 : b 0 = 0 := by simp [b]
  have hb1 : b 1 = deriv f z₀ := by simp [b, hp1]
  have hbk_le : ∀ k : ℕ, 2 ≤ k → ‖b k‖ ≤ 1 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hbk_eq : b (m + 2) = (η : ℂ) ^ (m + 1) * p.coeff (m + 2) := by simp [b]
    have hp_coeff : ‖p.coeff (m + 2)‖ ≤ C * r ^ (m + 2) := by simpa using hp_le (m + 2)
    rw [hbk_eq, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hη_pos.le]
    calc
      η ^ (m + 1) * ‖p.coeff (m + 2)‖
        ≤ η ^ (m + 1) * (C * r ^ (m + 2)) :=
          mul_le_mul_of_nonneg_left hp_coeff (by positivity)
      _ = ((C * r ^ 2) * η) * (r * η) ^ m := by
          rw [pow_succ, pow_add, mul_pow]; ring
      _ ≤ 1 * 1 ^ m :=
          mul_le_mul hCr2η_le1 (pow_le_pow_left₀ (by positivity) hrη_le1 m)
            (by positivity) zero_le_one
      _ = 1 := by simp
  have hf₀_ps : HasFPowerSeriesAt f₀ (FormalMultilinearSeries.ofScalars ℂ b) 0 := by
    rw [hasFPowerSeriesAt_iff]
    have hmul_an : AnalyticAt ℂ (fun w : ℂ ↦ (η : ℂ) * w) 0 :=
      analyticAt_const.fun_mul analyticAt_id
    have hmul_tends : Tendsto (fun w : ℂ ↦ (η : ℂ) * w) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
      simpa using hmul_an.continuousAt.tendsto
    filter_upwards [hmul_tends.eventually (hasFPowerSeriesAt_iff.mp hp)] with w hw
    rw [zero_add]
    have hshift := (hasSum_nat_add_iff' 1).mpr hw
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_smul, hp0] at hshift
    have hsmul := hshift.const_smul (η : ℂ)⁻¹
    rw [smul_eq_mul] at hsmul
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero,
      FormalMultilinearSeries.coeff_ofScalars, hb0, smul_zero, sub_zero]
    refine hsmul.congr_fun fun m ↦ ?_
    simp only [b, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, smul_eq_mul]
    rw [mul_pow, pow_succ (η : ℂ) m]
    field_simp [hη_ne]
  refine ⟨η, f₀, b, hη_pos, hb0, hb1, hbk_le, hf₀_ps, fun w ↦ ?_⟩
  dsimp only [f₀]
  rw [← mul_assoc, mul_inv_cancel₀ hη_ne, one_mul]
  ring

private lemma hasFPowerSeriesAt_of_pow_bound {s : ℕ → ℂ} {M : ℝ}
    (hM : 1 ≤ M) (hs0 : s 0 = 0) (hs : ∀ n : ℕ, 1 ≤ n → ‖s n‖ ≤ M ^ n) :
    ∃ ψ₀ : ℂ → ℂ, HasFPowerSeriesAt ψ₀ (FormalMultilinearSeries.ofScalars ℂ s) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ s
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  let r : ℝ≥0 := ⟨M⁻¹, inv_nonneg.mpr hM_pos.le⟩
  have hr_pos : (0 : ℝ≥0∞) < (r : ℝ≥0∞) := by
    rw [ENNReal.coe_pos, ← NNReal.coe_pos]
    exact inv_pos.mpr hM_pos
  have hr_le : (r : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound 1 fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [hs0]
    · calc
        ‖s n‖ * (r : ℝ) ^ n ≤ M ^ n * (M⁻¹) ^ n :=
          mul_le_mul_of_nonneg_right (hs n (Nat.one_le_iff_ne_zero.mpr hn0)) (by positivity)
        _ = (M * M⁻¹) ^ n := (mul_pow _ _ _).symm
        _ = 1 := by rw [mul_inv_cancel₀ hM_pos.ne', one_pow]
  have hrad_pos : 0 < p.radius := hr_pos.trans_le hr_le
  exact ⟨p.sum, (p.hasFPowerSeriesOnBall hrad_pos).hasFPowerSeriesAt⟩

private lemma exists_isLocalRotationDisk_of_univalent_rescaled {f f₀ ψ₀ : ℂ → ℂ} {z₀ : ℂ} {η : ℝ}
    (hη : 0 < η)
    (hrescale : ∀ w : ℂ, f (z₀ + (η : ℂ) * w) = z₀ + (η : ℂ) * f₀ w)
    (hψ₀_an : AnalyticAt ℂ ψ₀ 0) (hψ₀_zero : ψ₀ 0 = 0) (hψ₀_deriv : deriv ψ₀ 0 = 1)
    (hconj₀ : (f₀ ∘ ψ₀) =ᶠ[𝓝 (0 : ℂ)] fun w ↦ ψ₀ (deriv f z₀ * w)) :
    ∃ (r₀ : ℝ) (ψ : ℂ → ℂ), IsLocalRotationDisk f ψ z₀ r₀ := by
  have hη_ne : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  have hψ₀_ne : deriv ψ₀ 0 ≠ 0 := by rw [hψ₀_deriv]; exact one_ne_zero
  obtain ⟨Θ, hΘ_coe, h0_src, -, hΘ_an, -⟩ :=
    hψ₀_an.exists_openPartialHomeomorph
      (hψ₀_an.hasStrictDerivAt.hasStrictFDerivAt_equiv hψ₀_ne).hasFDerivAt.fderiv univ_mem
  have hnhds : {u : ℂ | u ∈ Θ.source ∧ f₀ (ψ₀ u) = ψ₀ (deriv f z₀ * u)} ∈ 𝓝 (0 : ℂ) := by
    filter_upwards [Θ.open_source.mem_nhds h0_src, hconj₀] with u hu hcu
    exact ⟨hu, hcu⟩
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hnhds
  let r₀ : ℝ := η * r₁
  have hr₀ : 0 < r₀ := mul_pos hη hr₁
  let ψ : ℂ → ℂ := fun w ↦ z₀ + (η : ℂ) * ψ₀ ((η : ℂ)⁻¹ * w)
  have hscale_mem : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) r₀ →
      (η : ℂ)⁻¹ * w ∈ Metric.ball (0 : ℂ) r₁ := fun {w} hw ↦ by
    have hnorm : ‖w‖ < η * r₁ := by simpa [r₀] using hw
    rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hη.le]
    exact (inv_mul_lt_iff₀ hη).mpr hnorm
  have hψ_an : AnalyticOnNhd ℂ ψ (Metric.ball 0 r₀) := fun w hw ↦ by
    have hu_src : (η : ℂ)⁻¹ * w ∈ Θ.source := (hball₁ (hscale_mem hw)).1
    exact analyticAt_const.fun_add
      (analyticAt_const.fun_mul ((hΘ_an _ hu_src).comp (analyticAt_const.fun_mul analyticAt_id)))
  have hψ_inj : Set.InjOn ψ (Metric.ball 0 r₀) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
    have hmul_eq : (η : ℂ) * ψ₀ ((η : ℂ)⁻¹ * w₁) = (η : ℂ) * ψ₀ ((η : ℂ)⁻¹ * w₂) :=
      add_left_cancel heq
    have hψ₀_eq : ψ₀ ((η : ℂ)⁻¹ * w₁) = ψ₀ ((η : ℂ)⁻¹ * w₂) :=
      mul_left_cancel₀ hη_ne hmul_eq
    have hu_eq : (η : ℂ)⁻¹ * w₁ = (η : ℂ)⁻¹ * w₂ :=
      Θ.injOn (hball₁ (hscale_mem hw₁)).1 (hball₁ (hscale_mem hw₂)).1
        (by simpa [hΘ_coe] using hψ₀_eq)
    exact mul_left_cancel₀ (inv_ne_zero hη_ne) hu_eq
  have hψ0 : ψ 0 = z₀ := by simp [ψ, hψ₀_zero]
  have hψ_deriv : deriv ψ 0 = 1 := by
    have h1 : HasDerivAt (fun w : ℂ ↦ (η : ℂ)⁻¹ * w) (η : ℂ)⁻¹ 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (η : ℂ)⁻¹
    have h2 : HasDerivAt ψ₀ 1 ((η : ℂ)⁻¹ * (0 : ℂ)) := by
      rw [mul_zero, ← hψ₀_deriv]
      exact hψ₀_an.differentiableAt.hasDerivAt
    have h3 : HasDerivAt ψ ((η : ℂ) * ((1 : ℂ) * (η : ℂ)⁻¹)) 0 := by
      simpa [ψ] using ((h2.comp (0 : ℂ) h1).const_mul (η : ℂ)).const_add z₀
    rw [one_mul, mul_inv_cancel₀ hη_ne] at h3
    exact h3.deriv
  refine ⟨r₀, ψ, hr₀, hψ_an, hψ_inj, hψ0, hψ_deriv, fun w hw ↦ ?_⟩
  have hu := (hball₁ (hscale_mem hw)).2
  dsimp only [ψ]
  rw [hrescale, hu, mul_left_comm]

/-! ### Siegel–Brjuno and Siegel–Diophantine analytic linearization theorems -/

/-- At a differentiable fixed point `z₀` whose multiplier `deriv f z₀` is a Brjuno multiplier, `z₀`
is an irrationally indifferent fixed point of `f`. -/
theorem IsBrjunoMultiplier.isIrrationallyIndifferentFixedPt {f : ℂ → ℂ} {z₀ : ℂ}
    (hfix : IsFixedPt f z₀) (hd : DifferentiableAt ℂ f z₀) (hb : IsBrjunoMultiplier (deriv f z₀)) :
    IsIrrationallyIndifferentFixedPt f z₀ := by
  obtain ⟨hnorm, hroot, -⟩ := isBrjunoMultiplier_iff.mp hb
  exact isIrrationallyIndifferentFixedPt_iff_explicit.mpr ⟨hfix, hd, hnorm, hroot⟩

/-- **Siegel–Brjuno analytic rotation-disk theorem**: if `f : ℂ → ℂ` is analytic at a fixed point
`z₀` and `deriv f z₀` is a Brjuno multiplier, then `f` admits a normalized local analytic rotation
disk (Siegel disk) around `z₀`. -/
theorem IsBrjunoMultiplier.exists_isLocalRotationDisk {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hfix : IsFixedPt f z₀) (hb : IsBrjunoMultiplier (deriv f z₀)) :
    ∃ (r₀ : ℝ) (ψ : ℂ → ℂ), IsLocalRotationDisk f ψ z₀ r₀ := by
  set μ : ℂ := deriv f z₀
  obtain ⟨hμ_norm, hμ_ne, -⟩ := isBrjunoMultiplier_iff.mp hb
  have hμ0 : μ ≠ 0 := norm_pos_iff.mp (by rw [hμ_norm]; exact zero_lt_one)
  obtain ⟨η, f₀, b, hη, hb0, hb1, hbk_le, hf₀_ps, hrescale⟩ := exists_rescaled_germ hf hfix
  let F : ℂ⟦X⟧ := PowerSeries.mk b
  have hF0 : PowerSeries.constantCoeff F = 0 := by simp [F, hb0]
  have hF1 : PowerSeries.coeff 1 F = μ := by simp [F, hb1, μ]
  let H : ℂ⟦X⟧ := PowerSeries.formalSchroederConj F μ
  have hH_conj : PowerSeries.IsFormalSchroederConj F μ H :=
    PowerSeries.isFormalSchroederConj_formalSchroederConj hF0 hF1 hμ0 hμ_ne
  obtain ⟨M, hM, hM_bound⟩ :=
    hb.exists_pow_bound_norm_coeff_formalSchroederConj (F := F)
      (fun k hk ↦ by simpa [F] using hbk_le k hk)
  let s : ℕ → ℂ := fun n ↦ PowerSeries.coeff n H
  have hs0 : s 0 = 0 := by simp [s, H]
  have hs1 : s 1 = 1 := by simp [s, H]
  obtain ⟨ψ₀, hψ₀_ps⟩ := hasFPowerSeriesAt_of_pow_bound hM hs0 hM_bound
  have hH_mk : PowerSeries.mk s = H := by ext n; simp [s]
  have hconj_ps : (PowerSeries.mk b).subst (PowerSeries.mk s) =
      (PowerSeries.mk s).subst (PowerSeries.C μ * PowerSeries.X) := by
    rw [hH_mk]; exact (PowerSeries.isFormalSchroederConj_iff.mp hH_conj).2.2
  have hconj₀ : (f₀ ∘ ψ₀) =ᶠ[𝓝 (0 : ℂ)] fun w ↦ ψ₀ (μ * w) :=
    eventuallyEq_comp_of_formal_conj hf₀_ps hψ₀_ps hs0 hconj_ps
  have hψ₀_zero : ψ₀ 0 = 0 := (hψ₀_ps.coeff_zero 1).symm.trans (by simpa using hs0)
  have hψ₀_deriv : deriv ψ₀ 0 = 1 := by
    rw [hψ₀_ps.deriv]
    simpa [FormalMultilinearSeries.ofScalars_apply_eq] using hs1
  exact exists_isLocalRotationDisk_of_univalent_rescaled hη hrescale
    hψ₀_ps.analyticAt hψ₀_zero hψ₀_deriv hconj₀

/-- **Siegel–Brjuno Koenigs linearization theorem**: if `f : ℂ → ℂ` is analytic at a fixed point
`z₀` and `deriv f z₀` is a Brjuno multiplier, then `f` admits a normalized Koenigs linearizer at
`z₀`. -/
theorem IsBrjunoMultiplier.exists_isKoenigsLinearizer {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hfix : IsFixedPt f z₀) (hb : IsBrjunoMultiplier (deriv f z₀)) :
    ∃ φ : ℂ → ℂ, IsKoenigsLinearizer f φ z₀ := by
  have hind := (hb.isIrrationallyIndifferentFixedPt hfix hf.differentiableAt).isIndifferentFixedPt
  exact (hind.exists_isKoenigsLinearizer_iff_exists_isLocalRotationDisk hf).mpr
    (hb.exists_isLocalRotationDisk hf hfix)

/-- **Siegel–Brjuno Fatou membership theorem**: if `f : ℂ → ℂ` is an entire complex-differentiable
map fixing `z₀` and `deriv f z₀` is a Brjuno multiplier, then `z₀ ∈ fatouSet f`. -/
theorem IsBrjunoMultiplier.mem_fatouSet {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : Differentiable ℂ f) (hfix : IsFixedPt f z₀) (hb : IsBrjunoMultiplier (deriv f z₀)) :
    z₀ ∈ fatouSet f := by
  have hf_an : AnalyticAt ℂ f z₀ :=
    (hf.differentiableOn.analyticOnNhd isOpen_univ) z₀ (Set.mem_univ z₀)
  have hind := (hb.isIrrationallyIndifferentFixedPt hfix hf.differentiableAt).isIndifferentFixedPt
  exact (hind.exists_isKoenigsLinearizer_iff_mem_fatouSet hf).mp
    (hb.exists_isKoenigsLinearizer hf_an hfix)

/-- At a differentiable fixed point `z₀` whose multiplier `deriv f z₀` is `(C, τ)`-Diophantine,
`z₀` is an irrationally indifferent fixed point of `f`. -/
theorem IsDiophantineMultiplierWith.isIrrationallyIndifferentFixedPt {f : ℂ → ℂ} {z₀ : ℂ} {C τ : ℝ}
    (hfix : IsFixedPt f z₀) (hd : DifferentiableAt ℂ f z₀)
    (hdio : IsDiophantineMultiplierWith (deriv f z₀) C τ) :
    IsIrrationallyIndifferentFixedPt f z₀ :=
  hdio.isBrjunoMultiplier.isIrrationallyIndifferentFixedPt hfix hd

/-- **Siegel's analytic rotation-disk theorem** (`(C, τ)`-Diophantine form): if `f : ℂ → ℂ` is
analytic at a fixed point `z₀` and `deriv f z₀` is `(C, τ)`-Diophantine, then `f` admits a
normalized local analytic rotation disk around `z₀`. -/
theorem IsDiophantineMultiplierWith.exists_isLocalRotationDisk {f : ℂ → ℂ} {z₀ : ℂ} {C τ : ℝ}
    (hf : AnalyticAt ℂ f z₀) (hfix : IsFixedPt f z₀)
    (hdio : IsDiophantineMultiplierWith (deriv f z₀) C τ) :
    ∃ (r₀ : ℝ) (ψ : ℂ → ℂ), IsLocalRotationDisk f ψ z₀ r₀ :=
  hdio.isBrjunoMultiplier.exists_isLocalRotationDisk hf hfix

/-- **Siegel's Koenigs linearization theorem** (`(C, τ)`-Diophantine form): if `f : ℂ → ℂ` is
analytic at a fixed point `z₀` and `deriv f z₀` is `(C, τ)`-Diophantine, then `f` admits a
normalized Koenigs linearizer at `z₀`. -/
theorem IsDiophantineMultiplierWith.exists_isKoenigsLinearizer {f : ℂ → ℂ} {z₀ : ℂ} {C τ : ℝ}
    (hf : AnalyticAt ℂ f z₀) (hfix : IsFixedPt f z₀)
    (hdio : IsDiophantineMultiplierWith (deriv f z₀) C τ) :
    ∃ φ : ℂ → ℂ, IsKoenigsLinearizer f φ z₀ :=
  hdio.isBrjunoMultiplier.exists_isKoenigsLinearizer hf hfix

/-- **Siegel's Fatou membership theorem** (`(C, τ)`-Diophantine form): if `f : ℂ → ℂ` is entire,
fixes `z₀`, and `deriv f z₀` is `(C, τ)`-Diophantine, then `z₀ ∈ fatouSet f`. -/
theorem IsDiophantineMultiplierWith.mem_fatouSet {f : ℂ → ℂ} {z₀ : ℂ} {C τ : ℝ}
    (hf : Differentiable ℂ f) (hfix : IsFixedPt f z₀)
    (hdio : IsDiophantineMultiplierWith (deriv f z₀) C τ) :
    z₀ ∈ fatouSet f :=
  hdio.isBrjunoMultiplier.mem_fatouSet hf hfix

/-- At a differentiable fixed point `z₀` whose multiplier `deriv f z₀` is Diophantine, `z₀` is an
irrationally indifferent fixed point of `f`. -/
theorem IsDiophantineMultiplier.isIrrationallyIndifferentFixedPt {f : ℂ → ℂ} {z₀ : ℂ}
    (hfix : IsFixedPt f z₀) (hd : DifferentiableAt ℂ f z₀)
    (hdio : IsDiophantineMultiplier (deriv f z₀)) :
    IsIrrationallyIndifferentFixedPt f z₀ :=
  hdio.isBrjunoMultiplier.isIrrationallyIndifferentFixedPt hfix hd

/-- **Siegel's analytic rotation-disk theorem**: if `f : ℂ → ℂ` is analytic at a fixed point `z₀`
and `deriv f z₀` is a Diophantine multiplier, then `f` admits a normalized local analytic rotation
disk around `z₀`. -/
theorem IsDiophantineMultiplier.exists_isLocalRotationDisk {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hfix : IsFixedPt f z₀)
    (hdio : IsDiophantineMultiplier (deriv f z₀)) :
    ∃ (r₀ : ℝ) (ψ : ℂ → ℂ), IsLocalRotationDisk f ψ z₀ r₀ :=
  hdio.isBrjunoMultiplier.exists_isLocalRotationDisk hf hfix

/-- **Siegel's Koenigs linearization theorem**: if `f : ℂ → ℂ` is analytic at a fixed point `z₀`
and `deriv f z₀` is a Diophantine multiplier, then `f` admits a normalized Koenigs linearizer at
`z₀`. -/
theorem IsDiophantineMultiplier.exists_isKoenigsLinearizer {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hfix : IsFixedPt f z₀)
    (hdio : IsDiophantineMultiplier (deriv f z₀)) :
    ∃ φ : ℂ → ℂ, IsKoenigsLinearizer f φ z₀ :=
  hdio.isBrjunoMultiplier.exists_isKoenigsLinearizer hf hfix

/-- **Siegel's Fatou membership theorem**: if `f : ℂ → ℂ` is entire, fixes `z₀`, and `deriv f z₀`
is a Diophantine multiplier, then `z₀ ∈ fatouSet f`. -/
theorem IsDiophantineMultiplier.mem_fatouSet {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : Differentiable ℂ f) (hfix : IsFixedPt f z₀)
    (hdio : IsDiophantineMultiplier (deriv f z₀)) :
    z₀ ∈ fatouSet f :=
  hdio.isBrjunoMultiplier.mem_fatouSet hf hfix

/-! ### Quadratic Diophantine/Brjuno positive witness `q_{λ_*}(z) = exp(2πi√2) z + z ^ 2` -/

private lemma hasDerivAt_sqrtTwoMultiplier_quadratic_zero :
    HasDerivAt (fun z : ℂ ↦ sqrtTwoMultiplier * z + z ^ 2) sqrtTwoMultiplier 0 := by
  have h1 : HasDerivAt (fun z : ℂ ↦ sqrtTwoMultiplier * z) (sqrtTwoMultiplier * 1) 0 :=
    (hasDerivAt_id (0 : ℂ)).const_mul sqrtTwoMultiplier
  have h2 : HasDerivAt (fun z : ℂ ↦ z ^ 2) ((2 : ℂ) * (0 : ℂ) ^ (2 - 1)) 0 :=
    hasDerivAt_pow 2 (0 : ℂ)
  simpa using h1.fun_add h2

private lemma isFixedPt_sqrtTwoMultiplier_quadratic_zero :
    IsFixedPt (fun z : ℂ ↦ sqrtTwoMultiplier * z + z ^ 2) 0 := by
  simp [IsFixedPt]

private lemma analyticAt_sqrtTwoMultiplier_quadratic_zero :
    AnalyticAt ℂ (fun z : ℂ ↦ sqrtTwoMultiplier * z + z ^ 2) 0 :=
  (analyticAt_const.fun_mul analyticAt_id).fun_add (analyticAt_id.fun_pow 2)

private lemma isBrjunoMultiplier_deriv_sqrtTwoMultiplier_quadratic_zero :
    IsBrjunoMultiplier (deriv (fun z : ℂ ↦ sqrtTwoMultiplier * z + z ^ 2) 0) := by
  rw [hasDerivAt_sqrtTwoMultiplier_quadratic_zero.deriv]
  exact isBrjunoMultiplier_sqrtTwoMultiplier

/-- For the quadratic polynomial `z ↦ sqrtTwoMultiplier * z + z ^ 2` with multiplier
`exp(2πi√2)`, the origin `0` is an irrationally indifferent fixed point. -/
theorem isIrrationallyIndifferentFixedPt_sqrtTwoMultiplier_quadratic_zero :
    IsIrrationallyIndifferentFixedPt (fun z : ℂ ↦ sqrtTwoMultiplier * z + z ^ 2) 0 :=
  isBrjunoMultiplier_deriv_sqrtTwoMultiplier_quadratic_zero.isIrrationallyIndifferentFixedPt
    isFixedPt_sqrtTwoMultiplier_quadratic_zero
    hasDerivAt_sqrtTwoMultiplier_quadratic_zero.differentiableAt

/-- For the quadratic polynomial `z ↦ sqrtTwoMultiplier * z + z ^ 2` with multiplier
`exp(2πi√2)`, the origin `0` admits a normalized local analytic rotation disk (Siegel disk). -/
theorem exists_isLocalRotationDisk_sqrtTwoMultiplier_quadratic_zero :
    ∃ (r₀ : ℝ) (ψ : ℂ → ℂ),
      IsLocalRotationDisk (fun z : ℂ ↦ sqrtTwoMultiplier * z + z ^ 2) ψ 0 r₀ :=
  isBrjunoMultiplier_deriv_sqrtTwoMultiplier_quadratic_zero.exists_isLocalRotationDisk
    analyticAt_sqrtTwoMultiplier_quadratic_zero isFixedPt_sqrtTwoMultiplier_quadratic_zero

/-- For the quadratic polynomial `z ↦ sqrtTwoMultiplier * z + z ^ 2` with multiplier
`exp(2πi√2)`, the origin `0` admits a normalized Koenigs linearizer. -/
theorem exists_isKoenigsLinearizer_sqrtTwoMultiplier_quadratic_zero :
    ∃ φ : ℂ → ℂ, IsKoenigsLinearizer (fun z : ℂ ↦ sqrtTwoMultiplier * z + z ^ 2) φ 0 :=
  isBrjunoMultiplier_deriv_sqrtTwoMultiplier_quadratic_zero.exists_isKoenigsLinearizer
    analyticAt_sqrtTwoMultiplier_quadratic_zero isFixedPt_sqrtTwoMultiplier_quadratic_zero

/-- For the quadratic polynomial `z ↦ sqrtTwoMultiplier * z + z ^ 2` with multiplier
`exp(2πi√2)`, the origin belongs to the Fatou set:
`(0 : ℂ) ∈ fatouSet (fun z ↦ sqrtTwoMultiplier * z + z ^ 2)`. -/
theorem zero_mem_fatouSet_sqrtTwoMultiplier_quadratic :
    (0 : ℂ) ∈ fatouSet (fun z : ℂ ↦ sqrtTwoMultiplier * z + z ^ 2) :=
  isBrjunoMultiplier_deriv_sqrtTwoMultiplier_quadratic_zero.mem_fatouSet
    ((differentiable_id.const_mul sqrtTwoMultiplier).add (differentiable_id.pow 2))
    isFixedPt_sqrtTwoMultiplier_quadratic_zero

end Dynamics
