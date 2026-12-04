module

public import PaperLib.Analysis.OperatorIdeal.HomogeneousAsymptotics.BandLimitedShell

import Mathlib.Data.Nat.Find

/-!
# All-Order Weak Schatten Bounds for Spatially Localized Fourier Multipliers

On $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`, $d \ge 1$), we establish weak-Schatten bounds of
**arbitrary** order $\tau > 0$ ($p = d / \tau \in (0, \infty)$, including trace-class and
sub-trace-class regimes $0 < p \le 2$) for spatially localized scalar and operator-valued $L^2$
Fourier multipliers by summing the single band-limited shell bound
(`MeasureTheory.Lp.exists_singularValue_indicator_fourierMultiplierCLM_shell_le`) over $4^j$-dyadic
frequency shells:

1. **$4^j$-Dyadic shell summation**: choosing Sobolev order $l = 2 d (2 \lceil \tau \rceil + 1)$ and
   decomposing any symbol satisfying $\|m(\eta)\| \le M (1 + \|\eta\|^2)^{-\tau / 2}$ into shells
   $B(0, 4^j) \setminus B(0, 4^{j-1})$ ($0 \le j \le J$) plus the high-frequency tail $B(0, 4^J)^c$,
   the singular-value budget $k_j = 4^{j d} 2^{J - j}$ cancels all factors of $4^j$ identically and
   sums geometrically to give $\mathbf{1}_S \circ T_m \in \mathcal{S}_{d/\tau, \infty}$ for **all**
   $\tau > 0$ and **all** $d \ge 1$.
2. **Asymptotic cobounded big-$O$, little-$o$, collar, and operator-valued corollaries**:
   - Big-$O$ decay $\|m(\eta)\| \le M_0 \|\eta\|^{-\tau}$ on $\{\|\eta\| \ge R\}$ implies
     $\mathbf{1}_S \circ T_m \in \mathcal{S}_{d/\tau, \infty}$.
   - Little-$o$ decay $\|m(\eta)\| \cdot \|\eta\|^\tau \to 0$ as $\|\eta\| \to \infty$ implies
     $\mathbf{1}_S \circ T_m \in \mathcal{S}_{d/\tau, \infty}^0$.
   - Factorization $\mathbf{1}_S \circ T_m \circ \mathbf{1}_{Q'} =
     (\mathbf{1}_S \circ \langle D \rangle^{-s}) \circ (T_{\langle \cdot \rangle^s m} \circ
     \mathbf{1}_{Q'})$ with $s = \min(\tau / 2, d / 4) < d / 2$ combines Cwikel's small-volume
     factor $(\mathrm{vol}\;S)^{s / d}$ with the all-order bound on $Q'$.
   - Matrix-entry expansion lifts all three bounds to `operatorFourierMultiplierCLM` between
     finite-dimensional Hilbert fibers.

## Main declarations

- `MeasureTheory.Lp.exists_weakSchattenENorm_indicator_fourierMultiplierCLM_japanese_le`: all-order
  $\mathcal{S}_{d/\tau, \infty}$ bound under Japanese-bracket symbol decay.
- `MeasureTheory.Lp.exists_weakSchattenENorm_indicator_fourierMultiplierCLM_le`,
  `MeasureTheory.Lp.exists_weakSchattenENorm_fourierMultiplierCLM_indicator_le`: all-order
  $\mathcal{S}_{d/\tau, \infty}$ bounds under large-frequency homogeneous decay.
- `MeasureTheory.Lp.memWeakSchattenZero_indicator_fourierMultiplierCLM_of_cobounded`,
  `MeasureTheory.Lp.memWeakSchattenZero_fourierMultiplierCLM_indicator_of_cobounded`:
  $\mathcal{S}_{d/\tau, \infty}^0$ membership for $o(\|\eta\|^{-\tau})$ symbols.
- `MeasureTheory.Lp.exists_collar_weakSchattenENorm_indicator_fourierMultiplierCLM_japanese_le`,
  `MeasureTheory.Lp.exists_collar_weakSchattenENorm_indicator_fourierMultiplierCLM_le`: all-order
  two-sided bounds with small-volume factor $(\mathrm{vol}\;S)^{\min(\tau / 2, d / 4) / d}$.
- `MeasureTheory.Lp.exists_weakSchattenENorm_indicator_operatorFourierMultiplierCLM_le`,
  `MeasureTheory.Lp.memWeakSchattenZero_indicator_operatorFourierMultiplierCLM_of_cobounded`,
  `MeasureTheory.Lp.exists_collar_weakSchattenENorm_indicator_operatorFourierMultiplierCLM_le`:
  operator-valued lifts for finite-dimensional Hilbert fibers.
-/

public section

noncomputable section

open ContinuousLinearMap Filter FourierTransform MeasureTheory Metric Set
open scoped BigOperators ComplexConjugate ComplexInnerProductSpace ENNReal
  FourierTransform InnerProduct InnerProductSpace NNReal Pointwise RealInnerProductSpace
  Topology

namespace MeasureTheory.Lp

section AllOrderWeakSchatten

private def dyadicShell (d : ℕ) : ℕ → Set (EuclideanSpace ℝ (Fin d))
  | 0 => ball 0 1
  | j + 1 => ball 0 ((4 : ℝ) ^ (j + 1)) \ ball 0 ((4 : ℝ) ^ j)

private theorem measurableSet_dyadicShell (d : ℕ) (j : ℕ) : MeasurableSet (dyadicShell d j) := by
  cases j with
  | zero => exact measurableSet_ball
  | succ j => exact measurableSet_ball.diff measurableSet_ball

private theorem sum_indicator_dyadicShell {d : ℕ} (J : ℕ) (η : EuclideanSpace ℝ (Fin d)) :
    (∑ j ∈ Finset.range (J + 1), (dyadicShell d j).indicator (1 : EuclideanSpace ℝ (Fin d) → ℂ) η) +
        (ball (0 : EuclideanSpace ℝ (Fin d)) ((4 : ℝ) ^ J))ᶜ.indicator
          (1 : EuclideanSpace ℝ (Fin d) → ℂ) η = 1 := by
  have hpart : ∀ K : ℕ,
      ∑ j ∈ Finset.range (K + 1),
        (dyadicShell d j).indicator (1 : EuclideanSpace ℝ (Fin d) → ℂ) η =
        (ball 0 ((4 : ℝ) ^ K)).indicator (1 : EuclideanSpace ℝ (Fin d) → ℂ) η := fun K ↦ by
    induction K with
    | zero => simp [dyadicShell]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hsub : ball (0 : EuclideanSpace ℝ (Fin d)) ((4 : ℝ) ^ k) ⊆ ball 0 ((4 : ℝ) ^ (k + 1)) :=
        ball_subset_ball (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
      by_cases h1 : η ∈ ball 0 ((4 : ℝ) ^ k)
      · have h2 : η ∈ ball 0 ((4 : ℝ) ^ (k + 1)) := hsub h1
        have hnot : η ∉ dyadicShell d (k + 1) := fun h ↦ h.2 h1
        simp [h1, h2, hnot]
      · by_cases h2 : η ∈ ball 0 ((4 : ℝ) ^ (k + 1))
        · have hmem : η ∈ dyadicShell d (k + 1) := ⟨h2, h1⟩
          simp [h1, h2, hmem]
        · have hnot : η ∉ dyadicShell d (k + 1) := fun h ↦ h2 h.1
          simp [h1, h2, hnot]
  rw [hpart J]
  by_cases h : η ∈ ball 0 ((4 : ℝ) ^ J) <;> simp [h]

private def restrictLp {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) (hA : MeasurableSet A)
    (m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (Complex.ofRealCLM.compLp (TauCeti.linftyIndicator volume A hA)) • m

private theorem coeFn_restrictLp {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (restrictLp A hA m : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] A.indicator m := by
  filter_upwards [coeFn_lpSMul (r := ∞)
      (Complex.ofRealCLM.compLp (TauCeti.linftyIndicator volume A hA)) m,
    Complex.ofRealCLM.coeFn_compLp (TauCeti.linftyIndicator volume A hA),
    TauCeti.coeFn_linftyIndicator (μ := volume) hA] with η h1 h2 h3
  rw [restrictLp, h1, Pi.smul_apply', h2, Complex.ofRealCLM_apply, h3, smul_eq_mul]
  by_cases hη : η ∈ A <;> simp [hη]

private theorem sum_geom_half_le (J : ℕ) :
    ∑ m ∈ Finset.range (J + 1), ((1 / 2 : ℝ) ^ m) ≤ 2 := by
  rw [geom_sum_eq (by norm_num)]
  have hpos : 0 ≤ (1 / 2 : ℝ) ^ (J + 1) := by positivity
  have heq : ((1 / 2 : ℝ) ^ (J + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (J + 1) := by ring
  linarith

/-- **Japanese-bracket all-order weak-Schatten bound** ($d \ge 1$, $\tau > 0$): for every bounded
measurable set $S \subseteq \mathbb{R}^d$, there exists $C_{S, \tau} > 0$ such that for every
$M \ge 0$ and every $m \in L^\infty(\mathbb{R}^d)$ satisfying
$\|m(\eta)\| \le M (1 + \|\eta\|^2)^{-\tau/2}$ a.e.,
$$\|\mathbf{1}_S \circ T_m\|_{d / \tau, \infty} \le C_{S, \tau} M.$$ -/
theorem exists_weakSchattenENorm_indicator_fourierMultiplierCLM_japanese_le
    {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS_bdd : Bornology.IsBounded S) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ}, 0 ≤ M →
      ∀ m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ᵐ η ∂volume, ‖m η‖ ≤ M * (1 + ‖η‖ ^ 2) ^ (-τ / 2)) →
      (indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m).weakSchattenENorm
        ((d : ℝ) / τ) ≤ ENNReal.ofReal (C * M) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd))
  let l : ℕ := 2 * d * (2 * ⌈τ⌉₊ + 1)
  obtain ⟨C_sh, hC_sh_pos, hC_sh⟩ :=
    exists_singularValue_indicator_fourierMultiplierCLM_shell_le hd l hS hS_bdd
  let C_tot : ℝ := (8 * (4 : ℝ) ^ d) ^ (τ / (d : ℝ)) * (1 + 2 * C_sh * (4 : ℝ) ^ τ)
  have hC_tot_pos : 0 < C_tot :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (add_pos_of_pos_of_nonneg one_pos
        (mul_nonneg (mul_nonneg zero_le_two hC_sh_pos.le) (Real.rpow_nonneg (by norm_num) _)))
  refine ⟨C_tot, hC_tot_pos, fun {M} hM m hm ↦ ?_⟩
  have hp_pos : 0 < (d : ℝ) / τ := div_pos hd_pos hτ
  have hp_inv : 1 / ((d : ℝ) / τ) = τ / (d : ℝ) := one_div_div _ _
  have hm_norm : ‖m‖ ≤ M := by
    refine Lp.norm_top_le_of_ae_bound hM (hm.mono fun η hη ↦ hη.trans ?_)
    have hbase : (1 : ℝ) ≤ 1 + ‖η‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    exact mul_le_of_le_one_right hM (Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith))
  rw [ContinuousLinearMap.weakSchattenENorm_le_iff hp_pos]
  intro n
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  suffices hsv : ((indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m).singularValue n : ℝ) ≤
      C_tot * M * ((n + 1 : ℕ) : ℝ) ^ (-(τ / (d : ℝ))) by
    have hmul : ((n + 1 : ℕ) : ℝ) ^ (τ / (d : ℝ)) *
        ((indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m).singularValue n : ℝ) ≤
        C_tot * M := by
      calc ((n + 1 : ℕ) : ℝ) ^ (τ / (d : ℝ)) *
            ((indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m).singularValue n : ℝ)
          ≤ ((n + 1 : ℕ) : ℝ) ^ (τ / (d : ℝ)) *
              (C_tot * M * ((n + 1 : ℕ) : ℝ) ^ (-(τ / (d : ℝ)))) :=
            mul_le_mul_of_nonneg_left hsv (Real.rpow_nonneg hn1_pos.le _)
        _ = C_tot * M := by
            rw [mul_comm (C_tot * M), ← mul_assoc, ← Real.rpow_add hn1_pos, add_neg_cancel,
              Real.rpow_zero, one_mul]
    have hconv : ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / ((d : ℝ) / τ)) *
        ((indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m).singularValue n : ℝ≥0∞) =
        ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ (τ / (d : ℝ)) *
          ((indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m).singularValue n : ℝ)) := by
      rw [hp_inv, ENNReal.ofReal_mul (Real.rpow_nonneg hn1_pos.le _), ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_rpow_of_pos hn1_pos, ENNReal.ofReal_natCast]
    rw [hconv]
    exact ENNReal.ofReal_le_ofReal hmul
  by_cases hn8 : n < 8
  · have hsv0 : ((indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m).singularValue n : ℝ) ≤
        M := by
      have hanti : ((indicatorMulCLM S hS ∘L fourierMultiplierCLM ℂ m).singularValue n : ℝ) ≤
          ‖indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m‖ := by
        simpa [ContinuousLinearMap.singularValue_zero] using
          NNReal.coe_le_coe.mpr
            ((indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m).antitone_singularValue
              (Nat.zero_le n))
      refine hanti.trans ((opNorm_comp_le _ _).trans ?_)
      exact (mul_le_mul (norm_indicatorMulCLM_le hS) (norm_fourierMultiplierCLM_le m)
        (norm_nonneg _) zero_le_one).trans (by simpa using hm_norm)
    have hn_le : ((n + 1 : ℕ) : ℝ) ≤ 8 * (4 : ℝ) ^ d := by
      have h1 : ((n + 1 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast hn8
      have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      linarith
    have hrp : (1 : ℝ) ≤ (8 * (4 : ℝ) ^ d) ^ (τ / (d : ℝ)) *
        ((n + 1 : ℕ) : ℝ) ^ (-(τ / (d : ℝ))) := by
      rw [Real.rpow_neg hn1_pos.le, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) hn1_pos.le]
      exact Real.one_le_rpow ((one_le_div hn1_pos).mpr hn_le) (div_nonneg hτ.le hd_pos.le)
    have h1le : (1 : ℝ) ≤ 1 + 2 * C_sh * (4 : ℝ) ^ τ :=
      le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two hC_sh_pos.le)
        (Real.rpow_nonneg (by norm_num) _))
    calc ((indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m).singularValue n : ℝ)
        ≤ M * 1 := (mul_one M).symm ▸ hsv0
      _ ≤ M * ((8 * (4 : ℝ) ^ d) ^ (τ / (d : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(τ / (d : ℝ))) *
            (1 + 2 * C_sh * (4 : ℝ) ^ τ)) :=
          mul_le_mul_of_nonneg_left
            ((le_mul_of_one_le_right (by positivity) h1le).trans' hrp) hM
      _ = C_tot * M * ((n + 1 : ℕ) : ℝ) ^ (-(τ / (d : ℝ))) := by dsimp only [C_tot]; ring
  · have hn8' : 8 ≤ n := Nat.le_of_not_lt hn8
    let P : ℕ → Prop := fun j ↦ 8 * 4 ^ (j * d) ≤ n + 1
    let _ : DecidablePred P := fun j ↦ inferInstanceAs (Decidable (8 * 4 ^ (j * d) ≤ n + 1))
    let J : ℕ := Nat.findGreatest P (n + 1)
    have hP0 : P 0 := by change 8 * 4 ^ (0 * d) ≤ n + 1; simp; omega
    have hPJ : 8 * 4 ^ (J * d) ≤ n + 1 := Nat.findGreatest_spec (Nat.zero_le _) hP0
    have hJ1_gt : n + 1 < 8 * 4 ^ ((J + 1) * d) := by
      by_cases hle : J + 1 ≤ n + 1
      · exact Nat.lt_of_not_ge (Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self J) hle)
      · have hgt : n + 1 < J + 1 := Nat.lt_of_not_ge hle
        have hpow : J + 1 ≤ 8 * 4 ^ ((J + 1) * d) := by
          have hd1 : J + 1 ≤ (J + 1) * d := Nat.le_mul_of_pos_right _ (by omega)
          have h4 : J + 1 < 4 ^ (J + 1) := Nat.lt_pow_self (by norm_num)
          have h4m : 4 ^ (J + 1) ≤ 4 ^ ((J + 1) * d) := Nat.pow_le_pow_right (by norm_num) hd1
          omega
        omega
    let m_sh : ℕ → Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      fun j ↦ restrictLp (dyadicShell d j) (measurableSet_dyadicShell d j) m
    let m_hi : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      restrictLp (ball (0 : EuclideanSpace ℝ (Fin d)) ((4 : ℝ) ^ J))ᶜ measurableSet_ball.compl m
    have hm_decomp : m = (∑ j ∈ Finset.range (J + 1), m_sh j) + m_hi := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_add (∑ j ∈ Finset.range (J + 1), m_sh j) m_hi,
        Lp.coeFn_fun_finsetSum (Finset.range (J + 1)) m_sh,
        eventually_all.mpr fun j : Fin (J + 1) ↦
          coeFn_restrictLp (measurableSet_dyadicShell d j.1) m,
        coeFn_restrictLp (A := (ball (0 : EuclideanSpace ℝ (Fin d)) ((4 : ℝ) ^ J))ᶜ)
          measurableSet_ball.compl m] with η hadd hsum hsh hhi
      rw [hadd, Pi.add_apply, hsum, hhi]
      have hsum_eq : (∑ j ∈ Finset.range (J + 1), (m_sh j : _ → ℂ) η) =
          ∑ j ∈ Finset.range (J + 1), (dyadicShell d j).indicator m η :=
        Finset.sum_congr rfl fun j hj ↦ hsh ⟨j, Finset.mem_range.mp hj⟩
      rw [hsum_eq]
      have hind_mul : ∀ A : Set (EuclideanSpace ℝ (Fin d)),
          A.indicator (m : _ → ℂ) η =
            A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℂ) η * m η := fun A ↦ by
        by_cases hA : η ∈ A <;> simp [hA]
      simp_rw [hind_mul, ← Finset.sum_mul, ← add_mul, sum_indicator_dyadicShell J η, one_mul]
    let T_sh (j : ℕ) := indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ (m_sh j)
    let T_hi := indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m_hi
    have hT_decomp : indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m =
        (∑ j ∈ Finset.range (J + 1), T_sh j) + T_hi := by
      rw [hm_decomp, fourierMultiplierCLM_add, comp_add, fourierMultiplierCLM_sum]
      congr 1
      induction (Finset.range (J + 1)) using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, comp_add, ih]
    have hhi_norm : (T_hi.singularValue 0 : ℝ) ≤ M * (4 : ℝ) ^ (-(J : ℝ) * τ) := by
      rw [ContinuousLinearMap.singularValue_zero, coe_nnNorm]
      have hMhi_nonneg : 0 ≤ M * (4 : ℝ) ^ (-(J : ℝ) * τ) :=
        mul_nonneg hM (Real.rpow_nonneg (by norm_num) _)
      have hm_hi_le : ‖m_hi‖ ≤ M * (4 : ℝ) ^ (-(J : ℝ) * τ) := by
        refine Lp.norm_top_le_of_ae_bound hMhi_nonneg ?_
        filter_upwards [coeFn_restrictLp
          (A := (ball (0 : EuclideanSpace ℝ (Fin d)) ((4 : ℝ) ^ J))ᶜ)
          measurableSet_ball.compl m, hm] with η h1 h2
        rw [h1]
        by_cases hη : η ∈ (ball (0 : EuclideanSpace ℝ (Fin d)) ((4 : ℝ) ^ J))ᶜ
        · rw [Set.indicator_of_mem hη]
          have hnorm_ge : (4 : ℝ) ^ J ≤ ‖η‖ := by
            simpa [mem_ball_zero_iff] using hη
          have hsq : ((4 : ℝ) ^ J) ^ 2 ≤ 1 + ‖η‖ ^ 2 := by
            have h := pow_le_pow_left₀ (by positivity) hnorm_ge 2
            linarith
          refine (h2.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)) hM)).trans_eq ?_
          rw [← Real.rpow_natCast (4 : ℝ) J, ← Real.rpow_natCast (_ ^ _) 2,
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
          congr 2; push_cast; ring
        · simp only [Set.indicator_of_notMem hη, _root_.norm_zero]; exact hMhi_nonneg
      refine (opNorm_comp_le _ _).trans
        ((mul_le_mul (norm_indicatorMulCLM_le hS) (norm_fourierMultiplierCLM_le m_hi)
          (norm_nonneg _) zero_le_one).trans (by simpa using hm_hi_le))
    let k_bud : ℕ → ℕ := fun j ↦ 4 ^ (j * d) * 2 ^ (J - j)
    have hk_sum_le : ∑ j ∈ Finset.range (J + 1), k_bud j ≤ n := by
      suffices hreal : ((∑ j ∈ Finset.range (J + 1), k_bud j : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) by
        have hlt : ∑ j ∈ Finset.range (J + 1), k_bud j < n + 1 := Nat.cast_lt.mp hreal
        omega
      have hterm : ∀ j ∈ Finset.range (J + 1),
          (k_bud j : ℝ) ≤ (4 : ℝ) ^ (J * d) * (1 / 2 : ℝ) ^ (J - j) := fun j hj ↦ by
        have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsplit : J * d = j * d + (J - j) * d := by rw [← Nat.add_mul, Nat.add_sub_of_le hjJ]
        have h4d : (4 : ℝ) ≤ (4 : ℝ) ^ d := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hd
        have h24 : (2 / (4 : ℝ) ^ d) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        calc (k_bud j : ℝ)
            = (4 : ℝ) ^ (j * d) * (2 : ℝ) ^ (J - j) := by dsimp [k_bud]; push_cast; rfl
          _ = (4 : ℝ) ^ (J * d) * (2 / (4 : ℝ) ^ d) ^ (J - j) := by
              rw [hsplit, pow_add, mul_assoc, div_pow, ← pow_mul',
                mul_div_cancel₀ _ (by positivity)]
          _ ≤ (4 : ℝ) ^ (J * d) * (1 / 2 : ℝ) ^ (J - j) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h24 _) (by positivity)
      have hflip : ∑ j ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ (J - j) =
          ∑ m ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ m :=
        Finset.sum_range_reflect (fun m ↦ (1 / 2 : ℝ) ^ m) (J + 1)
      rw [Nat.cast_sum]
      calc ∑ j ∈ Finset.range (J + 1), (k_bud j : ℝ)
          ≤ ∑ j ∈ Finset.range (J + 1), (4 : ℝ) ^ (J * d) * (1 / 2 : ℝ) ^ (J - j) :=
            Finset.sum_le_sum hterm
        _ = (4 : ℝ) ^ (J * d) * ∑ m ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ m := by
            rw [← Finset.mul_sum, hflip]
        _ ≤ (4 : ℝ) ^ (J * d) * 2 :=
            mul_le_mul_of_nonneg_left (sum_geom_half_le J) (by positivity)
        _ < 8 * (4 : ℝ) ^ (J * d) := by
            have : (0 : ℝ) < (4 : ℝ) ^ (J * d) := by positivity
            linarith
        _ ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hPJ
    have hsh_bound : ∀ j ∈ Finset.range (J + 1),
        ((T_sh j).singularValue (k_bud j) : ℝ) ≤
          C_sh * (4 : ℝ) ^ τ * M * (4 : ℝ) ^ (-(J : ℝ) * τ) * (1 / 2 : ℝ) ^ (J - j) := by
      intro j hj
      have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hΛj : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hMj_nonneg : 0 ≤ (4 : ℝ) ^ τ * M * (4 : ℝ) ^ (-(j : ℝ) * τ) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hM)
          (Real.rpow_nonneg (by norm_num) _)
      have hsupp_j : ∀ᵐ η ∂volume,
          η ∉ ball (0 : EuclideanSpace ℝ (Fin d)) ((4 : ℝ) ^ j) → m_sh j η = 0 := by
        filter_upwards [coeFn_restrictLp (measurableSet_dyadicShell d j) m] with η h1 hnot
        rw [h1, Set.indicator_of_notMem]
        cases j with
        | zero => simpa [dyadicShell] using hnot
        | succ j' => exact fun hmem ↦ hnot hmem.1
      have hbdd_j : ∀ᵐ η ∂volume, ‖m_sh j η‖ ≤ (4 : ℝ) ^ τ * M * (4 : ℝ) ^ (-(j : ℝ) * τ) := by
        filter_upwards [coeFn_restrictLp (measurableSet_dyadicShell d j) m, hm] with η h1 h2
        rw [h1]
        by_cases hmem : η ∈ dyadicShell d j
        · rw [Set.indicator_of_mem hmem]
          cases j with
          | zero =>
            have hbase : (1 : ℝ) ≤ 1 + ‖η‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
            have hm_le : ‖m η‖ ≤ M :=
              h2.trans (mul_le_of_le_one_right hM
                (Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith)))
            have h4ge : (1 : ℝ) ≤ (4 : ℝ) ^ τ := Real.one_le_rpow (by norm_num) hτ.le
            simpa using hm_le.trans (le_mul_of_one_le_left hM h4ge)
          | succ j' =>
            have hnorm_ge : (4 : ℝ) ^ j' ≤ ‖η‖ := by simpa [mem_ball_zero_iff] using hmem.2
            have hsq : ((4 : ℝ) ^ j') ^ 2 ≤ 1 + ‖η‖ ^ 2 := by
              have h := pow_le_pow_left₀ (by positivity) hnorm_ge 2
              linarith
            refine (h2.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)) hM)).trans_eq ?_
            rw [← Real.rpow_natCast (4 : ℝ) j', ← Real.rpow_natCast (_ ^ _) 2,
              ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
              mul_comm ((4 : ℝ) ^ τ) M, mul_assoc, ← Real.rpow_add (by norm_num)]
            congr 2; push_cast; ring
        · simp only [Set.indicator_of_notMem hmem, _root_.norm_zero]; exact hMj_nonneg
      have hkj_pos : 1 ≤ k_bud j :=
        Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))
      have hsv_j := hC_sh hΛj hMj_nonneg (m_sh j) hsupp_j hbdd_j hkj_pos
      let α : ℝ := (1 / 4 : ℝ) + (l : ℝ) / (2 * (d : ℝ))
      have hα_pos : 0 ≤ α := by positivity
      have hα_ge : 2 * τ + 1 ≤ α := by
        have hl_div : (l : ℝ) / (2 * (d : ℝ)) = 2 * (⌈τ⌉₊ : ℝ) + 1 := by
          dsimp [l]; push_cast; field_simp [hd_pos.ne']
        have hceil : τ ≤ (⌈τ⌉₊ : ℝ) := Nat.le_ceil τ
        dsimp [α]; rw [hl_div]; linarith
      have hkj_ge : (4 : ℝ) ^ (j * d) * (2 : ℝ) ^ (J - j) ≤ ((k_bud j + 1 : ℕ) : ℝ) := by
        have hle : k_bud j ≤ k_bud j + 1 := Nat.le_succ _
        exact (by dsimp [k_bud]; push_cast; rfl :
          (4 : ℝ) ^ (j * d) * (2 : ℝ) ^ (J - j) = (k_bud j : ℝ)).trans_le (by exact_mod_cast hle)
      have hrp_kj : ((k_bud j + 1 : ℕ) : ℝ) ^ (-α) ≤
          ((4 : ℝ) ^ (j * d) * (2 : ℝ) ^ (J - j)) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hkj_ge (by linarith)
      have hcancel : ((4 : ℝ) ^ j) ^ ((l : ℝ) / 2 + (d : ℝ) / 4) *
          ((4 : ℝ) ^ (j * d) * (2 : ℝ) ^ (J - j)) ^ (-α) =
          (2 : ℝ) ^ (-((J - j : ℕ) : ℝ) * α) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (4 : ℝ) j, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (4 : ℝ) (j * d), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (2 : ℝ) (J - j), ← Real.rpow_mul (by norm_num),
          ← mul_assoc, ← Real.rpow_add (by norm_num)]
        have hexp0 : (j : ℝ) * ((l : ℝ) / 2 + (d : ℝ) / 4) + ((j * d : ℕ) : ℝ) * -α = 0 := by
          dsimp [α]; push_cast; field_simp [hd_pos.ne']; ring
        rw [hexp0, Real.rpow_zero, one_mul]; congr 1; ring
      have hbase2 : (4 : ℝ) ^ (-(j : ℝ) * τ) * (2 : ℝ) ^ (-((J - j : ℕ) : ℝ) * α) ≤
          (4 : ℝ) ^ (-(J : ℝ) * τ) * (1 / 2 : ℝ) ^ (J - j) := by
        have h4eq : ∀ x : ℝ, (4 : ℝ) ^ x = (2 : ℝ) ^ (2 * x) := fun x ↦ by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
        have hhalf : (1 / 2 : ℝ) ^ (J - j) = (2 : ℝ) ^ (-((J - j : ℕ) : ℝ)) := by
          rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) (J - j), Real.rpow_neg zero_le_two]
        rw [h4eq, h4eq, hhalf, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hsub : ((J - j : ℕ) : ℝ) = (J : ℝ) - (j : ℝ) := Nat.cast_sub hjJ
        rw [hsub]
        have hnonneg : 0 ≤ (J : ℝ) - (j : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hjJ)
        have hmul_le : ((J : ℝ) - (j : ℝ)) * (2 * τ + 1) ≤ ((J : ℝ) - (j : ℝ)) * α :=
          mul_le_mul_of_nonneg_left hα_ge hnonneg
        linarith
      calc ((T_sh j).singularValue (k_bud j) : ℝ)
          ≤ C_sh * ((4 : ℝ) ^ τ * M * (4 : ℝ) ^ (-(j : ℝ) * τ)) *
              ((4 : ℝ) ^ j) ^ ((l : ℝ) / 2 + (d : ℝ) / 4) *
              ((k_bud j + 1 : ℕ) : ℝ) ^ (-α) := hsv_j
        _ ≤ C_sh * ((4 : ℝ) ^ τ * M * (4 : ℝ) ^ (-(j : ℝ) * τ)) *
              ((4 : ℝ) ^ j) ^ ((l : ℝ) / 2 + (d : ℝ) / 4) *
              ((4 : ℝ) ^ (j * d) * (2 : ℝ) ^ (J - j)) ^ (-α) :=
            mul_le_mul_of_nonneg_left hrp_kj
              (mul_nonneg (mul_nonneg hC_sh_pos.le hMj_nonneg) (by positivity))
        _ = C_sh * (4 : ℝ) ^ τ * M *
              ((4 : ℝ) ^ (-(j : ℝ) * τ) * (2 : ℝ) ^ (-((J - j : ℕ) : ℝ) * α)) := by
            have hassoc : C_sh * ((4 : ℝ) ^ τ * M * (4 : ℝ) ^ (-(j : ℝ) * τ)) *
                ((4 : ℝ) ^ j) ^ ((l : ℝ) / 2 + (d : ℝ) / 4) *
                ((4 : ℝ) ^ (j * d) * (2 : ℝ) ^ (J - j)) ^ (-α) =
                C_sh * (4 : ℝ) ^ τ * M * (4 : ℝ) ^ (-(j : ℝ) * τ) *
                  (((4 : ℝ) ^ j) ^ ((l : ℝ) / 2 + (d : ℝ) / 4) *
                    ((4 : ℝ) ^ (j * d) * (2 : ℝ) ^ (J - j)) ^ (-α)) := by ring
            rw [hassoc, hcancel]; ring
        _ ≤ C_sh * (4 : ℝ) ^ τ * M *
              ((4 : ℝ) ^ (-(J : ℝ) * τ) * (1 / 2 : ℝ) ^ (J - j)) :=
            mul_le_mul_of_nonneg_left hbase2
              (mul_nonneg (mul_nonneg hC_sh_pos.le (Real.rpow_nonneg (by norm_num) _)) hM)
        _ = C_sh * (4 : ℝ) ^ τ * M * (4 : ℝ) ^ (-(J : ℝ) * τ) * (1 / 2 : ℝ) ^ (J - j) := by ring
    have hsv_sum : ((∑ j ∈ Finset.range (J + 1), T_sh j).singularValue n : ℝ) ≤
        2 * C_sh * (4 : ℝ) ^ τ * M * (4 : ℝ) ^ (-(J : ℝ) * τ) := by
      have hsub :=
        ContinuousLinearMap.singularValue_sum_le (Finset.range (J + 1)) T_sh k_bud hk_sum_le
      have hflip : ∑ j ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ (J - j) =
          ∑ m ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ m :=
        Finset.sum_range_reflect (fun m ↦ (1 / 2 : ℝ) ^ m) (J + 1)
      calc ((∑ j ∈ Finset.range (J + 1), T_sh j).singularValue n : ℝ)
          ≤ ∑ j ∈ Finset.range (J + 1), ((T_sh j).singularValue (k_bud j) : ℝ) := hsub
        _ ≤ ∑ j ∈ Finset.range (J + 1),
              C_sh * (4 : ℝ) ^ τ * M * (4 : ℝ) ^ (-(J : ℝ) * τ) * (1 / 2 : ℝ) ^ (J - j) :=
            Finset.sum_le_sum hsh_bound
        _ = C_sh * (4 : ℝ) ^ τ * M * (4 : ℝ) ^ (-(J : ℝ) * τ) *
              ∑ m ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ m := by
            rw [← Finset.mul_sum, hflip]
        _ ≤ C_sh * (4 : ℝ) ^ τ * M * (4 : ℝ) ^ (-(J : ℝ) * τ) * 2 :=
            mul_le_mul_of_nonneg_left (sum_geom_half_le J)
              (mul_nonneg (mul_nonneg (mul_nonneg hC_sh_pos.le
                (Real.rpow_nonneg (by norm_num) _)) hM) (Real.rpow_nonneg (by norm_num) _))
        _ = 2 * C_sh * (4 : ℝ) ^ τ * M * (4 : ℝ) ^ (-(J : ℝ) * τ) := by ring
    have h4J_le : (4 : ℝ) ^ (-(J : ℝ) * τ) ≤
        (8 * (4 : ℝ) ^ d) ^ (τ / (d : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(τ / (d : ℝ))) := by
      have hn_lt : ((n + 1 : ℕ) : ℝ) ≤ (8 * (4 : ℝ) ^ d) * (4 : ℝ) ^ (J * d) := by
        have hcast : ((n + 1 : ℕ) : ℝ) ≤ ((8 * 4 ^ ((J + 1) * d) : ℕ) : ℝ) := by
          exact_mod_cast hJ1_gt.le
        refine hcast.trans_eq ?_
        push_cast; rw [Nat.add_mul, one_mul, pow_add]; ring
      have hdiv : ((n + 1 : ℕ) : ℝ) / (8 * (4 : ℝ) ^ d) ≤ (4 : ℝ) ^ (J * d) :=
        (div_le_iff₀' (by positivity)).mpr hn_lt
      have hrp := Real.rpow_le_rpow_of_nonpos
        (div_pos hn1_pos (by positivity)) hdiv (neg_nonpos.mpr (div_nonneg hτ.le hd_pos.le))
      rw [Real.div_rpow hn1_pos.le (by positivity),
        Real.rpow_neg (by positivity : 0 ≤ 8 * (4 : ℝ) ^ d), div_inv_eq_mul,
        mul_comm (((n + 1 : ℕ) : ℝ) ^ _)] at hrp
      refine hrp.trans_eq' ?_
      rw [← Real.rpow_natCast (4 : ℝ) (J * d), ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; field_simp [hd_pos.ne']
    have hadd_sv : (((∑ j ∈ Finset.range (J + 1), T_sh j) + T_hi).singularValue (n + 0) : ℝ) ≤
        ((∑ j ∈ Finset.range (J + 1), T_sh j).singularValue n : ℝ) +
          (T_hi.singularValue 0 : ℝ) := by
      exact_mod_cast ContinuousLinearMap.singularValue_add_index_le _ _ n 0
    rw [hT_decomp]
    calc (((∑ j ∈ Finset.range (J + 1), T_sh j) + T_hi).singularValue n : ℝ)
        ≤ 2 * C_sh * (4 : ℝ) ^ τ * M * (4 : ℝ) ^ (-(J : ℝ) * τ) +
            M * (4 : ℝ) ^ (-(J : ℝ) * τ) := by
          simpa using hadd_sv.trans (add_le_add hsv_sum hhi_norm)
      _ = (1 + 2 * C_sh * (4 : ℝ) ^ τ) * M * (4 : ℝ) ^ (-(J : ℝ) * τ) := by ring
      _ ≤ (1 + 2 * C_sh * (4 : ℝ) ^ τ) * M *
            ((8 * (4 : ℝ) ^ d) ^ (τ / (d : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(τ / (d : ℝ)))) :=
          mul_le_mul_of_nonneg_left h4J_le
            (mul_nonneg (add_nonneg zero_le_one (mul_nonneg
              (mul_nonneg zero_le_two hC_sh_pos.le) (Real.rpow_nonneg (by norm_num) _))) hM)
      _ = C_tot * M * ((n + 1 : ℕ) : ℝ) ^ (-(τ / (d : ℝ))) := by dsimp [C_tot]; ring

/-- **All-order weak-Schatten bound under large-frequency homogeneous decay** ($d \ge 1$,
$\tau > 0$): for every bounded measurable set $S \subseteq \mathbb{R}^d$, there exists $C > 0$ such
that for every $R > 0$, $M_0 \ge 0$, and $m \in L^\infty(\mathbb{R}^d)$ with
$\|m(\eta)\| \le M_0 \|\eta\|^{-\tau}$ for a.e. $\eta$ with $\|\eta\| \ge R$,
$$\|\mathbf{1}_S \circ T_m\|_{d / \tau, \infty} \le
  C \bigl(M_0 (1 + R^{-2})^{\tau / 2} + \|m\|_\infty (1 + R^2)^{\tau / 2}\bigr).$$ -/
theorem exists_weakSchattenENorm_indicator_fourierMultiplierCLM_le
    {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS_bdd : Bornology.IsBounded S) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R M₀ : ℝ}, 0 < R → 0 ≤ M₀ →
      ∀ m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ᵐ η ∂volume, R ≤ ‖η‖ → ‖m η‖ ≤ M₀ * ‖η‖ ^ (-τ)) →
      (indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m).weakSchattenENorm
        ((d : ℝ) / τ) ≤
        ENNReal.ofReal (C * (M₀ * (1 + R⁻¹ ^ 2) ^ (τ / 2) + ‖m‖ * (1 + R ^ 2) ^ (τ / 2))) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_weakSchattenENorm_indicator_fourierMultiplierCLM_japanese_le hd hτ hS hS_bdd
  refine ⟨C, hC_pos, fun {R M₀} hR hM₀ m hm ↦ ?_⟩
  let M_eff : ℝ := M₀ * (1 + R⁻¹ ^ 2) ^ (τ / 2) + ‖m‖ * (1 + R ^ 2) ^ (τ / 2)
  have hMeff_nonneg : 0 ≤ M_eff :=
    add_nonneg (mul_nonneg hM₀ (Real.rpow_nonneg (by positivity) _))
      (mul_nonneg (norm_nonneg m) (Real.rpow_nonneg (by positivity) _))
  refine hC hMeff_nonneg m ?_
  filter_upwards [hm, Lp.ae_norm_le_norm_top m] with η hη_hi hη_norm
  by_cases hη : R ≤ ‖η‖
  · have hη_pos : 0 < ‖η‖ := hR.trans_le hη
    have hsq : R ^ 2 ≤ ‖η‖ ^ 2 := pow_le_pow_left₀ hR.le hη 2
    have h1 : (1 : ℝ) ≤ R⁻¹ ^ 2 * ‖η‖ ^ 2 := by
      rw [inv_pow, inv_mul_eq_div, one_le_div (pow_pos hR 2)]; exact hsq
    have h3 : 1 + ‖η‖ ^ 2 ≤ (1 + R⁻¹ ^ 2) * ‖η‖ ^ 2 := by linarith
    have hrp := Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith : -τ / 2 ≤ 0)
    have hpow_η : ((1 + R⁻¹ ^ 2) * ‖η‖ ^ 2) ^ (-τ / 2) =
        (1 + R⁻¹ ^ 2) ^ (-τ / 2) * ‖η‖ ^ (-τ) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast ‖η‖ 2, ← Real.rpow_mul hη_pos.le]
      congr 2; push_cast; ring
    have hmul_pos : 0 < (1 + R⁻¹ ^ 2) ^ (τ / 2) := Real.rpow_pos_of_pos (by positivity) _
    have hbound : ‖η‖ ^ (-τ) ≤ (1 + R⁻¹ ^ 2) ^ (τ / 2) * (1 + ‖η‖ ^ 2) ^ (-τ / 2) := by
      have hprod := mul_le_mul_of_nonneg_left hrp hmul_pos.le
      rw [hpow_η, ← mul_assoc, ← Real.rpow_add (by positivity),
        show τ / 2 + -τ / 2 = 0 by ring, Real.rpow_zero, one_mul] at hprod
      exact hprod
    calc ‖m η‖ ≤ M₀ * ‖η‖ ^ (-τ) := hη_hi hη
      _ ≤ M₀ * ((1 + R⁻¹ ^ 2) ^ (τ / 2) * (1 + ‖η‖ ^ 2) ^ (-τ / 2)) :=
          mul_le_mul_of_nonneg_left hbound hM₀
      _ = (M₀ * (1 + R⁻¹ ^ 2) ^ (τ / 2)) * (1 + ‖η‖ ^ 2) ^ (-τ / 2) := by ring
      _ ≤ M_eff * (1 + ‖η‖ ^ 2) ^ (-τ / 2) :=
          mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (mul_nonneg (norm_nonneg m)
              (Real.rpow_nonneg (by positivity) _)))
            (Real.rpow_nonneg (by positivity) _)
  · have hη_lt : ‖η‖ < R := not_le.mp hη
    have hsq : 1 + ‖η‖ ^ 2 ≤ 1 + R ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg η) hη_lt.le 2; linarith
    have hrp : (1 + R ^ 2) ^ (-τ / 2) ≤ (1 + ‖η‖ ^ 2) ^ (-τ / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)
    have h1 : (1 : ℝ) ≤ (1 + R ^ 2) ^ (τ / 2) * (1 + ‖η‖ ^ 2) ^ (-τ / 2) := by
      calc (1 : ℝ) = (1 + R ^ 2) ^ (τ / 2) * (1 + R ^ 2) ^ (-τ / 2) := by
            rw [← Real.rpow_add (by positivity), show τ / 2 + -τ / 2 = 0 by ring, Real.rpow_zero]
        _ ≤ (1 + R ^ 2) ^ (τ / 2) * (1 + ‖η‖ ^ 2) ^ (-τ / 2) :=
            mul_le_mul_of_nonneg_left hrp (Real.rpow_nonneg (by positivity) _)
    calc ‖m η‖ ≤ ‖m‖ * 1 := (mul_one ‖m‖).symm ▸ hη_norm
      _ ≤ ‖m‖ * ((1 + R ^ 2) ^ (τ / 2) * (1 + ‖η‖ ^ 2) ^ (-τ / 2)) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg m)
      _ = (‖m‖ * (1 + R ^ 2) ^ (τ / 2)) * (1 + ‖η‖ ^ 2) ^ (-τ / 2) := by ring
      _ ≤ M_eff * (1 + ‖η‖ ^ 2) ^ (-τ / 2) :=
          mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left (mul_nonneg hM₀ (Real.rpow_nonneg (by positivity) _)))
            (Real.rpow_nonneg (by positivity) _)

/-- Adjoint all-order weak-Schatten bound: $\|T_m \circ \mathbf{1}_S\|_{d / \tau, \infty}$ under
large-frequency homogeneous decay. -/
theorem exists_weakSchattenENorm_fourierMultiplierCLM_indicator_le
    {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS_bdd : Bornology.IsBounded S) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R M₀ : ℝ}, 0 < R → 0 ≤ M₀ →
      ∀ m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ᵐ η ∂volume, R ≤ ‖η‖ → ‖m η‖ ≤ M₀ * ‖η‖ ^ (-τ)) →
      (fourierMultiplierCLM ℂ m ∘L indicatorMulCLM (F := ℂ) S hS).weakSchattenENorm
        ((d : ℝ) / τ) ≤
        ENNReal.ofReal (C * (M₀ * (1 + R⁻¹ ^ 2) ^ (τ / 2) + ‖m‖ * (1 + R ^ 2) ^ (τ / 2))) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_weakSchattenENorm_indicator_fourierMultiplierCLM_le hd hτ hS hS_bdd
  refine ⟨C, hC_pos, fun {R M₀} hR hM₀ m hm ↦ ?_⟩
  have hadj : (fourierMultiplierCLM ℂ m ∘L indicatorMulCLM (F := ℂ) S hS)† =
      indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ (star m) := by
    rw [adjoint_comp, adjoint_indicatorMulCLM hS, adjoint_fourierMultiplierCLM]
  rw [← ContinuousLinearMap.weakSchattenENorm_adjoint, hadj, ← norm_star m]
  refine hC hR hM₀ (star m) ?_
  filter_upwards [Lp.coeFn_star m, hm] with η hstar hη hRη
  rw [hstar, Pi.star_apply, norm_star]
  exact hη hRη

/-- **Little-$o$ cobounded weak-Schatten membership** ($\mathcal{S}_{d / \tau, \infty}^0$): if
$S \subseteq \mathbb{R}^d$ is bounded measurable and for every $\varepsilon > 0$ there exists
$R_0$ such that $\|m(\eta)\| \cdot \|\eta\|^\tau \le \varepsilon$ for a.e. $\eta$ with
$\|\eta\| \ge R_0$ (in particular whenever $\|m(\eta)\| \cdot \|\eta\|^\tau \to 0$ as
$\|\eta\| \to \infty$), then $\mathbf{1}_S \circ T_m \in \mathcal{S}_{d / \tau, \infty}^0$. -/
theorem memWeakSchattenZero_indicator_fourierMultiplierCLM_of_ae_cobounded
    {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS_bdd : Bornology.IsBounded S)
    (m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hm_o : ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, ∀ᵐ η ∂volume, R₀ ≤ ‖η‖ → ‖m η‖ * ‖η‖ ^ τ ≤ ε) :
    (indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m).MemWeakSchattenZero
      ((d : ℝ) / τ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd))
  have hp_pos : 0 < (d : ℝ) / τ := div_pos hd_pos hτ
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_weakSchattenENorm_indicator_fourierMultiplierCLM_japanese_le hd hτ hS hS_bdd
  obtain ⟨C₁, _, hC₁⟩ :=
    exists_weakSchattenENorm_indicator_fourierMultiplierCLM_japanese_le hd
      (add_pos hτ one_pos) hS hS_bdd
  rw [ContinuousLinearMap.memWeakSchattenZero_iff, and_iff_right hp_pos, ← nonpos_iff_eq_zero]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rw [zero_add]
  let δ₀ : ℝ := (min δ 1).toReal
  have hδ₀_pos : 0 < δ₀ :=
    ENNReal.toReal_pos (lt_min hδ zero_lt_one).ne'
      ((min_le_right δ 1).trans_lt ENNReal.one_lt_top).ne
  have h2pow_pos : 0 < (2 : ℝ) ^ (τ / 2) := Real.rpow_pos_of_pos two_pos _
  let ε : ℝ := δ₀ / (C * (2 : ℝ) ^ (τ / 2))
  have hε_pos : 0 < ε := div_pos hδ₀_pos (mul_pos hC_pos h2pow_pos)
  obtain ⟨R₀, hR₀⟩ := hm_o ε hε_pos
  let K : ℝ := max R₀ 1
  have hK_ge1 : 1 ≤ K := le_max_right R₀ 1
  let m_lo := restrictLp (ball (0 : EuclideanSpace ℝ (Fin d)) K) measurableSet_ball m
  let m_hi := restrictLp (ball (0 : EuclideanSpace ℝ (Fin d)) K)ᶜ measurableSet_ball.compl m
  have hm_eq : m = m_hi + m_lo := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add m_hi m_lo,
      coeFn_restrictLp (A := (ball 0 K)ᶜ) measurableSet_ball.compl m,
      coeFn_restrictLp (A := ball 0 K) measurableSet_ball m] with η hadd hhi hlo
    rw [hadd, Pi.add_apply, hhi, hlo]
    by_cases hη : η ∈ ball 0 K <;> simp [hη]
  let T_lo := indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m_lo
  let T_hi := indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m_hi
  have hT_eq : indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m = T_hi + T_lo := by
    rw [hm_eq, fourierMultiplierCLM_add, comp_add]
  have hTlo_zero : T_lo.MemWeakSchattenZero ((d : ℝ) / τ) := by
    have hqp : (d : ℝ) / (τ + 1) < (d : ℝ) / τ :=
      div_lt_div_of_pos_left hd_pos hτ (by linarith)
    refine ContinuousLinearMap.MemWeakSchatten.memWeakSchattenZero_of_lt hqp ?_
    rw [ContinuousLinearMap.memWeakSchatten_iff_weakSchattenENorm_lt_top]
    let M_lo : ℝ := ‖m‖ * (1 + K ^ 2) ^ ((τ + 1) / 2)
    have hMlo_nonneg : 0 ≤ M_lo :=
      mul_nonneg (norm_nonneg m) (Real.rpow_nonneg (by positivity) _)
    refine (hC₁ hMlo_nonneg m_lo ?_).trans_lt ENNReal.ofReal_lt_top
    filter_upwards [coeFn_restrictLp (A := ball 0 K) measurableSet_ball m,
      Lp.ae_norm_le_norm_top m] with η h1 hnorm
    rw [h1]
    by_cases hη : η ∈ ball 0 K
    · rw [Set.indicator_of_mem hη]
      have hlt : ‖η‖ < K := mem_ball_zero_iff.mp hη
      have hsq : 1 + ‖η‖ ^ 2 ≤ 1 + K ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg η) hlt.le 2; linarith
      have hrp : (1 + K ^ 2) ^ (-(τ + 1) / 2) ≤ (1 + ‖η‖ ^ 2) ^ (-(τ + 1) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)
      have h1le : (1 : ℝ) ≤ (1 + K ^ 2) ^ ((τ + 1) / 2) * (1 + ‖η‖ ^ 2) ^ (-(τ + 1) / 2) := by
        calc (1 : ℝ) = (1 + K ^ 2) ^ ((τ + 1) / 2) * (1 + K ^ 2) ^ (-(τ + 1) / 2) := by
              rw [← Real.rpow_add (by positivity),
                show (τ + 1) / 2 + -(τ + 1) / 2 = 0 by ring, Real.rpow_zero]
          _ ≤ (1 + K ^ 2) ^ ((τ + 1) / 2) * (1 + ‖η‖ ^ 2) ^ (-(τ + 1) / 2) :=
              mul_le_mul_of_nonneg_left hrp (Real.rpow_nonneg (by positivity) _)
      calc ‖m η‖ ≤ ‖m‖ * 1 := (mul_one ‖m‖).symm ▸ hnorm
        _ ≤ ‖m‖ * ((1 + K ^ 2) ^ ((τ + 1) / 2) * (1 + ‖η‖ ^ 2) ^ (-(τ + 1) / 2)) :=
            mul_le_mul_of_nonneg_left h1le (norm_nonneg m)
        _ = M_lo * (1 + ‖η‖ ^ 2) ^ (-(τ + 1) / 2) := by dsimp [M_lo]; ring
    · simp only [Set.indicator_of_notMem hη, _root_.norm_zero]
      exact mul_nonneg hMlo_nonneg (Real.rpow_nonneg (by positivity) _)
  have hThi_le : T_hi.weakSchattenENorm ((d : ℝ) / τ) ≤ ENNReal.ofReal δ₀ := by
    have hMhi_nonneg : 0 ≤ (2 : ℝ) ^ (τ / 2) * ε := mul_nonneg h2pow_pos.le hε_pos.le
    have h1 := hC hMhi_nonneg m_hi ?_
    · have hprod : C * ((2 : ℝ) ^ (τ / 2) * ε) = δ₀ := by
        dsimp [ε]; field_simp [hC_pos.ne', h2pow_pos.ne']
      rwa [hprod] at h1
    · filter_upwards [coeFn_restrictLp (A := (ball 0 K)ᶜ) measurableSet_ball.compl m, hR₀]
        with η h1 hRη
      rw [h1]
      by_cases hη : η ∈ (ball 0 K)ᶜ
      · rw [Set.indicator_of_mem hη]
        have hnorm_ge : K ≤ ‖η‖ := by simpa [mem_ball_zero_iff] using hη
        have hη_ge1 : 1 ≤ ‖η‖ := hK_ge1.trans hnorm_ge
        have hη_pos : 0 < ‖η‖ := zero_lt_one.trans_le hη_ge1
        have hball : ‖m η‖ * ‖η‖ ^ τ ≤ ε := hRη ((le_max_left R₀ 1).trans hnorm_ge)
        have hm_le : ‖m η‖ ≤ ε * ‖η‖ ^ (-τ) := by
          have := mul_le_mul_of_nonneg_right hball (Real.rpow_nonneg hη_pos.le (-τ))
          rwa [mul_assoc, ← Real.rpow_add hη_pos, add_neg_cancel, Real.rpow_zero, mul_one] at this
        have hsq : 1 + ‖η‖ ^ 2 ≤ 2 * ‖η‖ ^ 2 := by
          have : 1 ≤ ‖η‖ ^ 2 := one_le_pow₀ hη_ge1; linarith
        have hrp := Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith : -τ / 2 ≤ 0)
        have h2η : (2 * ‖η‖ ^ 2) ^ (-τ / 2) = (2 : ℝ) ^ (-τ / 2) * ‖η‖ ^ (-τ) := by
          rw [Real.mul_rpow zero_le_two (sq_nonneg _),
            ← Real.rpow_natCast ‖η‖ 2, ← Real.rpow_mul hη_pos.le]
          congr 2; push_cast; ring
        have hbound : ‖η‖ ^ (-τ) ≤ (2 : ℝ) ^ (τ / 2) * (1 + ‖η‖ ^ 2) ^ (-τ / 2) := by
          have hprod := mul_le_mul_of_nonneg_left hrp h2pow_pos.le
          rw [h2η, ← mul_assoc, ← Real.rpow_add two_pos,
            show τ / 2 + -τ / 2 = 0 by ring, Real.rpow_zero, one_mul] at hprod
          exact hprod
        calc ‖m η‖ ≤ ε * ‖η‖ ^ (-τ) := hm_le
          _ ≤ ε * ((2 : ℝ) ^ (τ / 2) * (1 + ‖η‖ ^ 2) ^ (-τ / 2)) :=
              mul_le_mul_of_nonneg_left hbound hε_pos.le
          _ = ((2 : ℝ) ^ (τ / 2) * ε) * (1 + ‖η‖ ^ 2) ^ (-τ / 2) := by ring
      · simp only [Set.indicator_of_notMem hη, _root_.norm_zero]
        exact mul_nonneg hMhi_nonneg (Real.rpow_nonneg (by positivity) _)
  rw [hT_eq, ContinuousLinearMap.limsupWeakSchattenENorm_add_of_memWeakSchattenZero T_hi hTlo_zero]
  exact (T_hi.limsupWeakSchattenENorm_le_weakSchattenENorm _).trans
    (hThi_le.trans
      ((ENNReal.ofReal_toReal ((min_le_right δ 1).trans_lt ENNReal.one_lt_top).ne).le.trans
        (min_le_left δ 1)))

private theorem exists_cobounded_norm_le {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ}
    (hf : Tendsto f (Bornology.cobounded E) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ η : E, R₀ ≤ ‖η‖ → f η ≤ ε := by
  obtain ⟨R₀, -, hR₀⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp
    (hf.eventually (Metric.ball_mem_nhds 0 hε))
  refine ⟨R₀, fun η hη ↦ ?_⟩
  have hmem := hR₀ hη
  rw [Real.dist_eq, sub_zero] at hmem
  exact (le_abs_self _).trans hmem.le

/-- **Little-$o$ cobounded weak-Schatten membership** under `Tendsto` along `Bornology.cobounded`:
$\mathbf{1}_S \circ T_m \in \mathcal{S}_{d / \tau, \infty}^0$. -/
theorem memWeakSchattenZero_indicator_fourierMultiplierCLM_of_cobounded
    {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS_bdd : Bornology.IsBounded S)
    (m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hm_o : Tendsto (fun η : EuclideanSpace ℝ (Fin d) ↦ ‖m η‖ * ‖η‖ ^ τ)
      (Bornology.cobounded _) (𝓝 0)) :
    (indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m).MemWeakSchattenZero
      ((d : ℝ) / τ) := by
  refine memWeakSchattenZero_indicator_fourierMultiplierCLM_of_ae_cobounded hd hτ hS hS_bdd m
    fun ε hε ↦ ?_
  obtain ⟨R₀, hR₀⟩ := exists_cobounded_norm_le hm_o hε
  exact ⟨R₀, .of_forall hR₀⟩

/-- Adjoint little-$o$ cobounded weak-Schatten membership:
$T_m \circ \mathbf{1}_S \in \mathcal{S}_{d / \tau, \infty}^0$. -/
theorem memWeakSchattenZero_fourierMultiplierCLM_indicator_of_cobounded
    {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS_bdd : Bornology.IsBounded S)
    (m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hm_o : Tendsto (fun η : EuclideanSpace ℝ (Fin d) ↦ ‖m η‖ * ‖η‖ ^ τ)
      (Bornology.cobounded _) (𝓝 0)) :
    (fourierMultiplierCLM ℂ m ∘L indicatorMulCLM (F := ℂ) S hS).MemWeakSchattenZero
      ((d : ℝ) / τ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd))
  have hp_pos : 0 < (d : ℝ) / τ := div_pos hd_pos hτ
  have hadj : (fourierMultiplierCLM ℂ m ∘L indicatorMulCLM (F := ℂ) S hS)† =
      indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ (star m) := by
    rw [adjoint_comp, adjoint_indicatorMulCLM hS, adjoint_fourierMultiplierCLM]
  have hstar_zero : (indicatorMulCLM (F := ℂ) S hS ∘L
      fourierMultiplierCLM ℂ (star m)).MemWeakSchattenZero ((d : ℝ) / τ) := by
    refine memWeakSchattenZero_indicator_fourierMultiplierCLM_of_ae_cobounded hd hτ hS hS_bdd
      (star m) fun ε hε ↦ ?_
    obtain ⟨R₀, hR₀⟩ := exists_cobounded_norm_le hm_o hε
    refine ⟨R₀, (Lp.coeFn_star m).mono fun η hstar hη ↦ ?_⟩
    rw [hstar, Pi.star_apply, norm_star]
    exact hR₀ η hη
  rw [ContinuousLinearMap.memWeakSchattenZero_iff, and_iff_right hp_pos,
    ← ContinuousLinearMap.limsupWeakSchattenENorm_adjoint, hadj]
  exact hstar_zero.limsupWeakSchattenENorm_eq_zero

/-- **All-order small-volume collar weak-Schatten bound** under Japanese-bracket decay
($d \ge 1$, $\tau > 0$): for every bounded measurable set $Q' \subseteq \mathbb{R}^d$, there exists
$C > 0$ such that for every measurable set $S \subseteq \mathbb{R}^d$ with
$\mathrm{vol}\;S < \infty$ and every $M \ge 0$ and $m \in L^\infty(\mathbb{R}^d)$ satisfying
$\|m(\eta)\| \le M (1 + \|\eta\|^2)^{-\tau / 2}$ a.e.,
$$\|\mathbf{1}_S \circ T_m \circ \mathbf{1}_{Q'}\|_{d / \tau, \infty} \le
  C M (\mathrm{vol}\;S)^{\min(\tau / 2, d / 4) / d}.$$ -/
theorem exists_collar_weakSchattenENorm_indicator_fourierMultiplierCLM_japanese_le
    {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {Q' : Set (EuclideanSpace ℝ (Fin d))} (hQ' : MeasurableSet Q')
    (hQ'_bdd : Bornology.IsBounded Q') :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S),
      volume S ≠ ⊤ → ∀ {M : ℝ}, 0 ≤ M →
      ∀ m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ᵐ η ∂volume, ‖m η‖ ≤ M * (1 + ‖η‖ ^ 2) ^ (-τ / 2)) →
      (indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m ∘L
        indicatorMulCLM (F := ℂ) Q' hQ').weakSchattenENorm ((d : ℝ) / τ) ≤
        ENNReal.ofReal (C * M * (volume.real S) ^ (min (τ / 2) ((d : ℝ) / 4) / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd))
  let _ : NeZero d := ⟨Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd) |>.ne'⟩
  let s : ℝ := min (τ / 2) ((d : ℝ) / 4)
  have hs_pos : 0 < s := lt_min (half_pos hτ) (by positivity)
  have hs_lt_tau : s < τ := (min_le_left _ _).trans_lt (half_lt_self hτ)
  have htau_s_pos : 0 < τ - s := sub_pos.mpr hs_lt_tau
  have hs_lt_d2 : s < (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2 := by
    rw [finrank_euclideanSpace_fin]
    exact (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    exists_weakSchattenENorm_indicator_fourierMultiplierCLM_japanese_le hd htau_s_pos hQ' hQ'_bdd
  let cw : ℝ := max (cwikelConstant (EuclideanSpace ℝ (Fin d)) s) 0 + 1
  have hcw_pos : 0 < cw := by positivity
  let C_tot : ℝ := (2 : ℝ) ^ (τ / (d : ℝ)) * cw * C₂
  have hC_tot_pos : 0 < C_tot :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) hcw_pos) hC₂_pos
  refine ⟨C_tot, hC_tot_pos, fun {S} hS hS_fin {M} hM m hm ↦ ?_⟩
  let m_tilde_fun : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun η ↦ (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * m η
  have hm_tilde_meas : AEStronglyMeasurable m_tilde_fun volume := by
    have hcont : Continuous fun η : EuclideanSpace ℝ (Fin d) ↦
        (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow_const
        fun x ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne')
    exact hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable m)
  have hm_tilde_bound : ∀ᵐ η ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ‖m_tilde_fun η‖ ≤ M * (1 + ‖η‖ ^ 2) ^ (-(τ - s) / 2) :=
    hm.mono fun η hη ↦ by
      have h1pos : 0 < 1 + ‖η‖ ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
      have hs_nonneg : 0 ≤ (1 + ‖η‖ ^ 2) ^ (s / 2) := Real.rpow_nonneg h1pos.le _
      dsimp only [m_tilde_fun]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_nonneg]
      calc (1 + ‖η‖ ^ 2) ^ (s / 2) * ‖m η‖
          ≤ (1 + ‖η‖ ^ 2) ^ (s / 2) * (M * (1 + ‖η‖ ^ 2) ^ (-τ / 2)) :=
            mul_le_mul_of_nonneg_left hη hs_nonneg
        _ = M * ((1 + ‖η‖ ^ 2) ^ (s / 2) * (1 + ‖η‖ ^ 2) ^ (-τ / 2)) := by ring
        _ = M * (1 + ‖η‖ ^ 2) ^ (-(τ - s) / 2) := by
            rw [← Real.rpow_add h1pos]; congr 2; ring
  have hm_tilde_top : MemLp m_tilde_fun ∞ volume :=
    memLp_top_of_bound hm_tilde_meas M (hm_tilde_bound.mono fun η hη ↦ by
      have h1le : (1 : ℝ) ≤ 1 + ‖η‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      have hrp : (1 + ‖η‖ ^ 2) ^ (-(τ - s) / 2) ≤ 1 := by
        calc (1 + ‖η‖ ^ 2) ^ (-(τ - s) / 2) ≤ (1 : ℝ) ^ (-(τ - s) / 2) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one h1le (by linarith)
          _ = 1 := Real.one_rpow _
      exact hη.trans ((mul_le_mul_of_nonneg_left hrp hM).trans_eq (mul_one M)))
  let m_tilde : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    hm_tilde_top.toLp m_tilde_fun
  have hm_prod : besselSymbol (EuclideanSpace ℝ (Fin d)) s • m_tilde = m := by
    refine Lp.ext ?_
    filter_upwards [coeFn_lpSMul (r := ∞) (besselSymbol (EuclideanSpace ℝ (Fin d)) s) m_tilde,
      coeFn_besselSymbol_of_nonneg (E := EuclideanSpace ℝ (Fin d)) hs_pos.le,
      hm_tilde_top.coeFn_toLp] with η hsmul hbess htld
    rw [hsmul, Pi.smul_apply', smul_eq_mul, hbess, htld]
    dsimp only [m_tilde_fun]
    have h1pos : 0 < 1 + ‖η‖ ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add h1pos,
      show -s / 2 + s / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]
  have hfac_mult : besselMultiplierCLM ℂ s ∘L fourierMultiplierCLM ℂ m_tilde =
      fourierMultiplierCLM ℂ m := by
    rw [besselMultiplierCLM_def, fourierMultiplierCLM_compL_fourierMultiplierCLM, hm_prod]
  have hfac_op : indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m ∘L
      indicatorMulCLM (F := ℂ) Q' hQ' =
      (indicatorMulCLM (F := ℂ) S hS ∘L besselMultiplierCLM ℂ s) ∘L
        (fourierMultiplierCLM ℂ m_tilde ∘L indicatorMulCLM (F := ℂ) Q' hQ') := by
    rw [← hfac_mult]
    ext1 u; simp only [comp_apply]
  have hp_pos : 0 < (d : ℝ) / τ := div_pos hd_pos hτ
  have hp1_pos : 0 < (d : ℝ) / s := div_pos hd_pos hs_pos
  have hp2_pos : 0 < (d : ℝ) / (τ - s) := div_pos hd_pos htau_s_pos
  have hinv : 1 / ((d : ℝ) / τ) = 1 / ((d : ℝ) / s) + 1 / ((d : ℝ) / (τ - s)) := by
    rw [one_div_div, one_div_div, one_div_div, ← add_div, add_sub_cancel]
  have hb1 : (indicatorMulCLM (F := ℂ) S hS ∘L besselMultiplierCLM ℂ s).weakSchattenENorm
      ((d : ℝ) / s) ≤ ENNReal.ofReal (cw * (volume.real S) ^ (s / (d : ℝ))) := by
    have hraw := weakSchattenENorm_indicatorMulCLM_comp_besselMultiplierCLM_le
      (E := EuclideanSpace ℝ (Fin d)) hs_pos hs_lt_d2 hS hS_fin
    rw [finrank_euclideanSpace_fin] at hraw
    refine hraw.trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg measureReal_nonneg _)
    exact (le_max_left _ 0).trans (by dsimp [cw]; linarith)
  have hb2 : (fourierMultiplierCLM ℂ m_tilde ∘L
      indicatorMulCLM (F := ℂ) Q' hQ').weakSchattenENorm ((d : ℝ) / (τ - s)) ≤
      ENNReal.ofReal (C₂ * M) := by
    have hadj : (fourierMultiplierCLM ℂ m_tilde ∘L indicatorMulCLM (F := ℂ) Q' hQ')† =
        indicatorMulCLM (F := ℂ) Q' hQ' ∘L fourierMultiplierCLM ℂ (star m_tilde) := by
      rw [adjoint_comp, adjoint_indicatorMulCLM hQ', adjoint_fourierMultiplierCLM]
    rw [← ContinuousLinearMap.weakSchattenENorm_adjoint, hadj]
    refine hC₂ hM (star m_tilde) ?_
    filter_upwards [Lp.coeFn_star m_tilde, hm_tilde_top.coeFn_toLp, hm_tilde_bound]
      with η hstar htld hbnd
    rw [hstar, Pi.star_apply, norm_star, htld]
    exact hbnd
  have h2pow : ((2 : ℝ≥0∞) ^ (1 / ((d : ℝ) / τ))) = ENNReal.ofReal ((2 : ℝ) ^ (τ / (d : ℝ))) := by
    rw [one_div_div, ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [hfac_op]
  refine (ContinuousLinearMap.weakSchattenENorm_comp_le_mul hp_pos hp1_pos hp2_pos hinv _ _).trans
    ?_
  calc (2 : ℝ≥0∞) ^ (1 / ((d : ℝ) / τ)) *
        (indicatorMulCLM (F := ℂ) S hS ∘L besselMultiplierCLM ℂ s).weakSchattenENorm ((d : ℝ) / s) *
        (fourierMultiplierCLM ℂ m_tilde ∘L indicatorMulCLM (F := ℂ) Q' hQ').weakSchattenENorm
          ((d : ℝ) / (τ - s))
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (τ / (d : ℝ))) *
          ENNReal.ofReal (cw * (volume.real S) ^ (s / (d : ℝ))) *
          ENNReal.ofReal (C₂ * M) := by
        rw [h2pow]
        exact mul_le_mul' (mul_le_mul_right hb1 _) hb2
    _ = ENNReal.ofReal (C_tot * M * (volume.real S) ^ (s / (d : ℝ))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [C_tot]; ring

/-- **All-order small-volume collar weak-Schatten bound** under large-frequency homogeneous decay
($R > 0$, $\|m(\eta)\| \le M_0 \|\eta\|^{-\tau}$ for a.e. $\|\eta\| \ge R$). -/
theorem exists_collar_weakSchattenENorm_indicator_fourierMultiplierCLM_le
    {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {Q' : Set (EuclideanSpace ℝ (Fin d))} (hQ' : MeasurableSet Q')
    (hQ'_bdd : Bornology.IsBounded Q') :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S),
      volume S ≠ ⊤ → ∀ {R M₀ : ℝ}, 0 < R → 0 ≤ M₀ →
      ∀ m : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ᵐ η ∂volume, R ≤ ‖η‖ → ‖m η‖ ≤ M₀ * ‖η‖ ^ (-τ)) →
      (indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m ∘L
        indicatorMulCLM (F := ℂ) Q' hQ').weakSchattenENorm ((d : ℝ) / τ) ≤
        ENNReal.ofReal (C * (M₀ * (1 + R⁻¹ ^ 2) ^ (τ / 2) + ‖m‖ * (1 + R ^ 2) ^ (τ / 2)) *
          (volume.real S) ^ (min (τ / 2) ((d : ℝ) / 4) / (d : ℝ))) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_collar_weakSchattenENorm_indicator_fourierMultiplierCLM_japanese_le hd hτ hQ' hQ'_bdd
  refine ⟨C, hC_pos, fun {S} hS hS_fin {R M₀} hR hM₀ m hm ↦ ?_⟩
  let M_eff : ℝ := M₀ * (1 + R⁻¹ ^ 2) ^ (τ / 2) + ‖m‖ * (1 + R ^ 2) ^ (τ / 2)
  have hMeff_nonneg : 0 ≤ M_eff :=
    add_nonneg (mul_nonneg hM₀ (Real.rpow_nonneg (by positivity) _))
      (mul_nonneg (norm_nonneg m) (Real.rpow_nonneg (by positivity) _))
  refine hC hS hS_fin hMeff_nonneg m ?_
  filter_upwards [hm, Lp.ae_norm_le_norm_top m] with η hη_hi hη_norm
  by_cases hη : R ≤ ‖η‖
  · have hη_pos : 0 < ‖η‖ := hR.trans_le hη
    have h1 : (1 : ℝ) ≤ R⁻¹ ^ 2 * ‖η‖ ^ 2 := by
      rw [inv_pow, inv_mul_eq_div, one_le_div (pow_pos hR 2)]
      exact pow_le_pow_left₀ hR.le hη 2
    have hrp := Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith : 1 + ‖η‖ ^ 2 ≤ (1 + R⁻¹ ^ 2) * ‖η‖ ^ 2) (by linarith : -τ / 2 ≤ 0)
    have hpow_η : ((1 + R⁻¹ ^ 2) * ‖η‖ ^ 2) ^ (-τ / 2) =
        (1 + R⁻¹ ^ 2) ^ (-τ / 2) * ‖η‖ ^ (-τ) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast ‖η‖ 2, ← Real.rpow_mul hη_pos.le]
      congr 2; push_cast; ring
    have hbound : ‖η‖ ^ (-τ) ≤ (1 + R⁻¹ ^ 2) ^ (τ / 2) * (1 + ‖η‖ ^ 2) ^ (-τ / 2) := by
      have hprod := mul_le_mul_of_nonneg_left hrp
        (Real.rpow_pos_of_pos (by positivity : 0 < 1 + R⁻¹ ^ 2) (τ / 2)).le
      rw [hpow_η, ← mul_assoc, ← Real.rpow_add (by positivity),
        show τ / 2 + -τ / 2 = 0 by ring, Real.rpow_zero, one_mul] at hprod
      exact hprod
    calc ‖m η‖ ≤ M₀ * ‖η‖ ^ (-τ) := hη_hi hη
      _ ≤ M₀ * ((1 + R⁻¹ ^ 2) ^ (τ / 2) * (1 + ‖η‖ ^ 2) ^ (-τ / 2)) :=
          mul_le_mul_of_nonneg_left hbound hM₀
      _ = (M₀ * (1 + R⁻¹ ^ 2) ^ (τ / 2)) * (1 + ‖η‖ ^ 2) ^ (-τ / 2) := by ring
      _ ≤ M_eff * (1 + ‖η‖ ^ 2) ^ (-τ / 2) :=
          mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (mul_nonneg (norm_nonneg m)
              (Real.rpow_nonneg (by positivity) _)))
            (Real.rpow_nonneg (by positivity) _)
  · have hη_lt : ‖η‖ < R := not_le.mp hη
    have hsq : 1 + ‖η‖ ^ 2 ≤ 1 + R ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg η) hη_lt.le 2; linarith
    have hrp : (1 + R ^ 2) ^ (-τ / 2) ≤ (1 + ‖η‖ ^ 2) ^ (-τ / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)
    have h1 : (1 : ℝ) ≤ (1 + R ^ 2) ^ (τ / 2) * (1 + ‖η‖ ^ 2) ^ (-τ / 2) := by
      calc (1 : ℝ) = (1 + R ^ 2) ^ (τ / 2) * (1 + R ^ 2) ^ (-τ / 2) := by
            rw [← Real.rpow_add (by positivity), show τ / 2 + -τ / 2 = 0 by ring, Real.rpow_zero]
        _ ≤ (1 + R ^ 2) ^ (τ / 2) * (1 + ‖η‖ ^ 2) ^ (-τ / 2) :=
            mul_le_mul_of_nonneg_left hrp (Real.rpow_nonneg (by positivity) _)
    calc ‖m η‖ ≤ ‖m‖ * 1 := (mul_one ‖m‖).symm ▸ hη_norm
      _ ≤ ‖m‖ * ((1 + R ^ 2) ^ (τ / 2) * (1 + ‖η‖ ^ 2) ^ (-τ / 2)) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg m)
      _ = (‖m‖ * (1 + R ^ 2) ^ (τ / 2)) * (1 + ‖η‖ ^ 2) ^ (-τ / 2) := by ring
      _ ≤ M_eff * (1 + ‖η‖ ^ 2) ^ (-τ / 2) :=
          mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left (mul_nonneg hM₀ (Real.rpow_nonneg (by positivity) _)))
            (Real.rpow_nonneg (by positivity) _)

/-! ### Operator-Valued Lifts for Finite-Dimensional Hilbert Fibers -/

private theorem indicatorMulCLM_comp_compLpL {α F₁ F₂ : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    {S : Set α} (hS : MeasurableSet S) (L : F₁ →L[ℂ] F₂) :
    indicatorMulCLM (μ := μ) (F := F₂) S hS ∘L L.compLpL 2 μ =
      L.compLpL 2 μ ∘L indicatorMulCLM (μ := μ) (F := F₁) S hS := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [coeFn_indicatorMulCLM hS (L.compLpL 2 μ u),
    L.coeFn_compLp u,
    L.coeFn_compLpL (indicatorMulCLM S hS u),
    coeFn_indicatorMulCLM hS u] with x hx1 hx2 hx3 hx4
  simp only [comp_apply]
  rw [hx1, hx3]
  by_cases hxS : x ∈ S <;> simp [hxS, hx2, hx4]

private theorem weakSchattenENorm_sum_le_of_le {ι E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    {p : ℝ} (hp : 0 < p) (s : Finset ι) (X : ι → E →L[ℂ] F) {B : ℝ≥0∞}
    (hX : ∀ i ∈ s, (X i).weakSchattenENorm p ≤ B) :
    (∑ i ∈ s, X i).weakSchattenENorm p ≤ (s.card : ℝ≥0∞) ^ ((p + 1) / p) * B := by
  have hr_pos : 0 < p / (p + 1) := div_pos hp (by linarith)
  have hrinv_pos : 0 < (p + 1) / p := div_pos (by linarith) hp
  have hcancel : (p / (p + 1)) * ((p + 1) / p) = 1 := by
    field_simp [hp.ne', (by linarith : p + 1 ≠ 0)]
  have hle_sum : (∑ i ∈ s, X i).weakSchattenENorm p ^ (p / (p + 1)) ≤
      (s.card : ℝ≥0∞) * B ^ (p / (p + 1)) := by
    calc (∑ i ∈ s, X i).weakSchattenENorm p ^ (p / (p + 1))
        ≤ ∑ i ∈ s, (X i).weakSchattenENorm p ^ (p / (p + 1)) :=
          ContinuousLinearMap.weakSchattenENorm_sum_rpow_le hp s X
      _ ≤ ∑ _i ∈ s, B ^ (p / (p + 1)) :=
          Finset.sum_le_sum fun i hi ↦ ENNReal.rpow_le_rpow (hX i hi) hr_pos.le
      _ = (s.card : ℝ≥0∞) * B ^ (p / (p + 1)) := by simp [Finset.sum_const]
  have hrpow := ENNReal.rpow_le_rpow hle_sum hrinv_pos.le
  rw [← ENNReal.rpow_mul, hcancel, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hrinv_pos.le, ← ENNReal.rpow_mul, hcancel,
    ENNReal.rpow_one] at hrpow
  exact hrpow

private theorem weakSchattenENorm_comp_comp_le_of_norm_le_one {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup H] [NormedSpace ℂ H]
    {p : ℝ} (hp : 0 < p) {A : G →L[ℂ] H} (hA : ‖A‖ ≤ 1) (T : F →L[ℂ] G) {B : E →L[ℂ] F}
    (hB : ‖B‖ ≤ 1) :
    (A ∘L T ∘L B).weakSchattenENorm p ≤ T.weakSchattenENorm p := by
  have hAe : ‖A‖ₑ ≤ 1 := by
    rw [eNorm_eq_nnNorm, ← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]
    exact hA
  have hBe : ‖B‖ₑ ≤ 1 := by
    rw [eNorm_eq_nnNorm, ← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]
    exact hB
  calc (A ∘L T ∘L B).weakSchattenENorm p
      ≤ ‖A‖ₑ * T.weakSchattenENorm p * ‖B‖ₑ :=
        ContinuousLinearMap.weakSchattenENorm_comp_comp_le hp A T B
    _ ≤ 1 * T.weakSchattenENorm p * 1 := by gcongr
    _ = T.weakSchattenENorm p := by rw [one_mul, mul_one]

private def matrixEntryCLM {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    (p : Fin (Module.finrank ℂ H₁) × Fin (Module.finrank ℂ H₂)) : (H₁ →L[ℂ] H₂) →L[ℂ] ℂ :=
  (innerSL ℂ (stdOrthonormalBasis ℂ H₂ p.2)).comp
    ((ContinuousLinearMap.apply ℂ H₂) (stdOrthonormalBasis ℂ H₁ p.1))

private theorem norm_matrixEntryCLM_le_one {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    (p : Fin (Module.finrank ℂ H₁) × Fin (Module.finrank ℂ H₂)) :
    ‖matrixEntryCLM p‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by
    simp only [matrixEntryCLM, comp_apply, innerSL_apply_apply, apply_apply, one_mul]
    calc ‖⟪stdOrthonormalBasis ℂ H₂ p.2, A (stdOrthonormalBasis ℂ H₁ p.1)⟫_ℂ‖
        ≤ ‖stdOrthonormalBasis ℂ H₂ p.2‖ * ‖A (stdOrthonormalBasis ℂ H₁ p.1)‖ :=
          norm_inner_le_norm _ _
      _ ≤ 1 * (‖A‖ * ‖stdOrthonormalBasis ℂ H₁ p.1‖) := by
          rw [(stdOrthonormalBasis ℂ H₂).norm_eq_one p.2]
          exact mul_le_mul_of_nonneg_left (A.le_opNorm _) zero_le_one
      _ = ‖A‖ := by rw [(stdOrthonormalBasis ℂ H₁).norm_eq_one p.1, one_mul, mul_one]

private theorem norm_matrixEntryCompLp_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    {d : ℕ} (p : Fin (Module.finrank ℂ H₁) × Fin (Module.finrank ℂ H₂))
    (M : Lp (H₁ →L[ℂ] H₂) ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖(matrixEntryCLM p).compLp M‖ ≤ ‖M‖ :=
  ((matrixEntryCLM p).norm_compLp_le M).trans
    ((mul_le_mul_of_nonneg_right (norm_matrixEntryCLM_le_one p) (norm_nonneg M)).trans_eq
      (one_mul ‖M‖))

private theorem ae_norm_matrixEntryCompLp_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    {d : ℕ} (p : Fin (Module.finrank ℂ H₁) × Fin (Module.finrank ℂ H₂))
    (M : Lp (H₁ →L[ℂ] H₂) ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ η ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ‖((matrixEntryCLM p).compLp M) η‖ ≤ ‖M η‖ :=
  ((matrixEntryCLM p).coeFn_compLp M).mono fun η hcoe ↦ by
    have hcoe' : (((matrixEntryCLM p).compLp M : Lp ℂ ∞ volume) :
        EuclideanSpace ℝ (Fin d) → ℂ) η = matrixEntryCLM p (M η) := hcoe
    rw [hcoe']
    exact ((matrixEntryCLM p).le_opNorm (M η)).trans
      ((mul_le_mul_of_nonneg_right (norm_matrixEntryCLM_le_one p) (norm_nonneg _)).trans_eq
        (one_mul _))

private theorem norm_toSpanSingleton_basis_compLpL_le_one {H₂ : Type*}
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    {d : ℕ} (j : Fin (Module.finrank ℂ H₂)) :
    ‖(ContinuousLinearMap.toSpanSingleton ℂ (stdOrthonormalBasis ℂ H₂ j)).compLpL 2
      (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ ≤ 1 :=
  (ContinuousLinearMap.norm_compLpL_le _).trans
    ((ContinuousLinearMap.norm_toSpanSingleton _).trans_le
      ((stdOrthonormalBasis ℂ H₂).norm_eq_one j).le)

private theorem norm_innerSL_basis_compLpL_le_one {H₁ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    {d : ℕ} (i : Fin (Module.finrank ℂ H₁)) :
    ‖(innerSL ℂ (stdOrthonormalBasis ℂ H₁ i)).compLpL 2
      (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ ≤ 1 :=
  (ContinuousLinearMap.norm_compLpL_le _).trans
    ((innerSL_apply_norm ℂ (stdOrthonormalBasis ℂ H₁ i)).trans_le
      ((stdOrthonormalBasis ℂ H₁).norm_eq_one i).le)

private theorem indicatorMulCLM_comp_operatorFourierMultiplierCLM_eq_sum {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (M : Lp (H₁ →L[ℂ] H₂) ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    indicatorMulCLM (F := H₂) S hS ∘L operatorFourierMultiplierCLM M =
      ∑ p : Fin (Module.finrank ℂ H₁) × Fin (Module.finrank ℂ H₂),
        ((ContinuousLinearMap.toSpanSingleton ℂ (stdOrthonormalBasis ℂ H₂ p.2)).compLpL 2 volume ∘L
          (indicatorMulCLM (F := ℂ) S hS ∘L
            fourierMultiplierCLM ℂ ((matrixEntryCLM p).compLp M)) ∘L
          (innerSL ℂ (stdOrthonormalBasis ℂ H₁ p.1)).compLpL 2 volume) := by
  ext1 u
  rw [operatorFourierMultiplierCLM_eq_sum_fourierMultiplierCLM M, comp_apply, sum_apply,
    map_sum, sum_apply, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomm := indicatorMulCLM_comp_compLpL (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    hS (ContinuousLinearMap.toSpanSingleton ℂ (stdOrthonormalBasis ℂ H₂ j))
  simpa only [matrixEntryCLM, comp_apply] using DFunLike.congr_fun hcomm
    (fourierMultiplierCLM ℂ ((matrixEntryCLM (i, j)).compLp M)
      ((innerSL ℂ (stdOrthonormalBasis ℂ H₁ i)).compLpL 2 volume u))

private theorem indicatorMulCLM_comp_operatorFourierMultiplierCLM_comp_eq_sum {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    {d : ℕ} {S Q' : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hQ' : MeasurableSet Q')
    (M : Lp (H₁ →L[ℂ] H₂) ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    indicatorMulCLM (F := H₂) S hS ∘L operatorFourierMultiplierCLM M ∘L
        indicatorMulCLM (F := H₁) Q' hQ' =
      ∑ p : Fin (Module.finrank ℂ H₁) × Fin (Module.finrank ℂ H₂),
        ((ContinuousLinearMap.toSpanSingleton ℂ (stdOrthonormalBasis ℂ H₂ p.2)).compLpL 2 volume ∘L
          (indicatorMulCLM (F := ℂ) S hS ∘L
            fourierMultiplierCLM ℂ ((matrixEntryCLM p).compLp M) ∘L
            indicatorMulCLM (F := ℂ) Q' hQ') ∘L
          (innerSL ℂ (stdOrthonormalBasis ℂ H₁ p.1)).compLpL 2 volume) := by
  ext1 u
  rw [operatorFourierMultiplierCLM_eq_sum_fourierMultiplierCLM M, comp_apply, comp_apply,
    sum_apply, map_sum, sum_apply, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomm₁ := indicatorMulCLM_comp_compLpL (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    hS (ContinuousLinearMap.toSpanSingleton ℂ (stdOrthonormalBasis ℂ H₂ j))
  have hcomm₂ := (indicatorMulCLM_comp_compLpL
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hQ'
    (innerSL ℂ (stdOrthonormalBasis ℂ H₁ i))).symm
  have hu₂ := DFunLike.congr_fun hcomm₂ u
  have hu₁ := DFunLike.congr_fun hcomm₁
    (fourierMultiplierCLM ℂ ((matrixEntryCLM (i, j)).compLp M)
      ((innerSL ℂ (stdOrthonormalBasis ℂ H₁ i)).compLpL 2 volume
        (indicatorMulCLM (F := H₁) Q' hQ' u)))
  simp only [matrixEntryCLM, comp_apply] at hu₁ hu₂ ⊢
  rw [hu₁, hu₂]

/-- **Operator-valued all-order weak-Schatten bound** ($d \ge 1$, $\tau > 0$): for
finite-dimensional complex Hilbert spaces $H_1, H_2$ and bounded measurable $S \subseteq
\mathbb{R}^d$, there exists $C > 0$ such that every $M \in L^\infty(\mathbb{R}^d, \mathcal{L}(H_1,
H_2))$ with $\|M(\eta)\| \le M_0 \|\eta\|^{-\tau}$ for a.e. $\|\eta\| \ge R$ satisfies
$$\|\mathbf{1}_S \circ T_M\|_{d / \tau, \infty} \le
  C \bigl(M_0 (1 + R^{-2})^{\tau / 2} + \|M\|_{L^\infty} (1 + R^2)^{\tau / 2}\bigr).$$ -/
theorem exists_weakSchattenENorm_indicator_operatorFourierMultiplierCLM_le
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS_bdd : Bornology.IsBounded S) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R M₀ : ℝ}, 0 < R → 0 ≤ M₀ →
      ∀ M : Lp (H₁ →L[ℂ] H₂) ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ᵐ η ∂volume, R ≤ ‖η‖ → ‖M η‖ ≤ M₀ * ‖η‖ ^ (-τ)) →
      (indicatorMulCLM (F := H₂) S hS ∘L operatorFourierMultiplierCLM M).weakSchattenENorm
        ((d : ℝ) / τ) ≤
        ENNReal.ofReal (C * (M₀ * (1 + R⁻¹ ^ 2) ^ (τ / 2) + ‖M‖ * (1 + R ^ 2) ^ (τ / 2))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd))
  have hp_pos : 0 < (d : ℝ) / τ := div_pos hd_pos hτ
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    exists_weakSchattenENorm_indicator_fourierMultiplierCLM_le hd hτ hS hS_bdd
  let N_card : ℕ := Module.finrank ℂ H₁ * Module.finrank ℂ H₂
  let K_factor : ℝ := ((N_card + 1 : ℕ) : ℝ) ^ ((((d : ℝ) / τ) + 1) / ((d : ℝ) / τ))
  have hK_pos : 0 < K_factor := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨K_factor * C₀, mul_pos hK_pos hC₀_pos, fun {R M₀} hR hM₀ M hM ↦ ?_⟩
  let B_val : ℝ := C₀ * (M₀ * (1 + R⁻¹ ^ 2) ^ (τ / 2) + ‖M‖ * (1 + R ^ 2) ^ (τ / 2))
  rw [indicatorMulCLM_comp_operatorFourierMultiplierCLM_eq_sum hS M]
  refine (weakSchattenENorm_sum_le_of_le (B := ENNReal.ofReal B_val) hp_pos Finset.univ _
    fun p _ ↦ ?_).trans ?_
  · calc _ ≤ (indicatorMulCLM (F := ℂ) S hS ∘L
          fourierMultiplierCLM ℂ ((matrixEntryCLM p).compLp M)).weakSchattenENorm ((d : ℝ) / τ) :=
        weakSchattenENorm_comp_comp_le_of_norm_le_one hp_pos
          (norm_toSpanSingleton_basis_compLpL_le_one p.2) _
          (norm_innerSL_basis_compLpL_le_one p.1)
      _ ≤ ENNReal.ofReal (C₀ * (M₀ * (1 + R⁻¹ ^ 2) ^ (τ / 2) +
            ‖(matrixEntryCLM p).compLp M‖ * (1 + R ^ 2) ^ (τ / 2))) :=
        hC₀ hR hM₀ _ ((ae_norm_matrixEntryCompLp_le p M).and hM |>.mono fun _ ⟨h1, h2⟩ hRη ↦
          h1.trans (h2 hRη))
      _ ≤ ENNReal.ofReal B_val :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_mul_of_nonneg_right (norm_matrixEntryCompLp_le p M)
            (by positivity)) _) hC₀_pos.le)
  · have hcard_le : ((Finset.univ : Finset (Fin (Module.finrank ℂ H₁) ×
        Fin (Module.finrank ℂ H₂))).card : ℝ≥0∞) ≤ ((N_card + 1 : ℕ) : ℝ≥0∞) := by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      exact Nat.cast_le.mpr (Nat.le_succ N_card)
    have hexp_pos : 0 < (((d : ℝ) / τ) + 1) / ((d : ℝ) / τ) := div_pos (by linarith) hp_pos
    calc ((Finset.univ : Finset (Fin (Module.finrank ℂ H₁) ×
            Fin (Module.finrank ℂ H₂))).card : ℝ≥0∞) ^ ((((d : ℝ) / τ) + 1) / ((d : ℝ) / τ)) *
          ENNReal.ofReal B_val
        ≤ (((N_card + 1 : ℕ) : ℝ≥0∞) ^ ((((d : ℝ) / τ) + 1) / ((d : ℝ) / τ))) *
            ENNReal.ofReal B_val := by gcongr
      _ = ENNReal.ofReal K_factor * ENNReal.ofReal B_val := by
          congr 1
          rw [← ENNReal.ofReal_rpow_of_pos (by positivity : (0 : ℝ) < ((N_card + 1 : ℕ) : ℝ)),
            ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal (K_factor * C₀ *
            (M₀ * (1 + R⁻¹ ^ 2) ^ (τ / 2) + ‖M‖ * (1 + R ^ 2) ^ (τ / 2))) := by
          rw [← ENNReal.ofReal_mul hK_pos.le]
          congr 1; dsimp [B_val]; ring

/-- **Operator-valued little-$o$ cobounded weak-Schatten membership**: if
$\|M(\eta)\| \cdot \|\eta\|^\tau \to 0$ as $\|\eta\| \to \infty$, then
$\mathbf{1}_S \circ T_M \in \mathcal{S}_{d / \tau, \infty}^0$. -/
theorem memWeakSchattenZero_indicator_operatorFourierMultiplierCLM_of_cobounded
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS_bdd : Bornology.IsBounded S)
    (M : Lp (H₁ →L[ℂ] H₂) ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hM_o : Tendsto (fun η : EuclideanSpace ℝ (Fin d) ↦ ‖M η‖ * ‖η‖ ^ τ)
      (Bornology.cobounded _) (𝓝 0)) :
    (indicatorMulCLM (F := H₂) S hS ∘L operatorFourierMultiplierCLM M).MemWeakSchattenZero
      ((d : ℝ) / τ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd))
  have hp_pos : 0 < (d : ℝ) / τ := div_pos hd_pos hτ
  rw [indicatorMulCLM_comp_operatorFourierMultiplierCLM_eq_sum hS M]
  refine ContinuousLinearMap.MemWeakSchattenZero.sum hp_pos fun p _ ↦ ?_
  refine ContinuousLinearMap.MemWeakSchattenZero.comp_comp _ ?_ _
  refine memWeakSchattenZero_indicator_fourierMultiplierCLM_of_ae_cobounded hd hτ hS hS_bdd
    ((matrixEntryCLM p).compLp M) fun ε hε ↦ ?_
  obtain ⟨R₀, hR₀⟩ := exists_cobounded_norm_le hM_o hε
  refine ⟨max R₀ 1, (ae_norm_matrixEntryCompLp_le p M).mono fun η hle hη ↦ ?_⟩
  have hpos : 0 < ‖η‖ := zero_lt_one.trans_le ((le_max_right R₀ 1).trans hη)
  exact (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hpos.le τ)).trans
    (hR₀ η ((le_max_left R₀ 1).trans hη))

/-- **Operator-valued all-order small-volume collar weak-Schatten bound**: for finite-dimensional
complex Hilbert spaces $H_1, H_2$ and bounded measurable $Q' \subseteq \mathbb{R}^d$, there exists
$C > 0$ such that for every finite-volume measurable $S \subseteq \mathbb{R}^d$ and every
$M \in L^\infty(\mathbb{R}^d, \mathcal{L}(H_1, H_2))$ with $\|M(\eta)\| \le M_0 \|\eta\|^{-\tau}$
for a.e. $\|\eta\| \ge R$,
$$\|\mathbf{1}_S \circ T_M \circ \mathbf{1}_{Q'}\|_{d / \tau, \infty} \le
  C \bigl(M_0 (1 + R^{-2})^{\tau / 2} + \|M\|_{L^\infty} (1 + R^2)^{\tau / 2}\bigr)
  (\mathrm{vol}\;S)^{\min(\tau / 2, d / 4) / d}.$$ -/
theorem exists_collar_weakSchattenENorm_indicator_operatorFourierMultiplierCLM_le
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {Q' : Set (EuclideanSpace ℝ (Fin d))} (hQ' : MeasurableSet Q')
    (hQ'_bdd : Bornology.IsBounded Q') :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S),
      volume S ≠ ⊤ → ∀ {R M₀ : ℝ}, 0 < R → 0 ≤ M₀ →
      ∀ M : Lp (H₁ →L[ℂ] H₂) ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ᵐ η ∂volume, R ≤ ‖η‖ → ‖M η‖ ≤ M₀ * ‖η‖ ^ (-τ)) →
      (indicatorMulCLM (F := H₂) S hS ∘L operatorFourierMultiplierCLM M ∘L
        indicatorMulCLM (F := H₁) Q' hQ').weakSchattenENorm ((d : ℝ) / τ) ≤
        ENNReal.ofReal (C * (M₀ * (1 + R⁻¹ ^ 2) ^ (τ / 2) + ‖M‖ * (1 + R ^ 2) ^ (τ / 2)) *
          (volume.real S) ^ (min (τ / 2) ((d : ℝ) / 4) / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd))
  have hp_pos : 0 < (d : ℝ) / τ := div_pos hd_pos hτ
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    exists_collar_weakSchattenENorm_indicator_fourierMultiplierCLM_le hd hτ hQ' hQ'_bdd
  let N_card : ℕ := Module.finrank ℂ H₁ * Module.finrank ℂ H₂
  let K_factor : ℝ := ((N_card + 1 : ℕ) : ℝ) ^ ((((d : ℝ) / τ) + 1) / ((d : ℝ) / τ))
  have hK_pos : 0 < K_factor := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨K_factor * C₀, mul_pos hK_pos hC₀_pos, fun {S} hS hS_fin {R M₀} hR hM₀ M hM ↦ ?_⟩
  let exp_col : ℝ := min (τ / 2) ((d : ℝ) / 4) / (d : ℝ)
  let B_val : ℝ := C₀ * (M₀ * (1 + R⁻¹ ^ 2) ^ (τ / 2) + ‖M‖ * (1 + R ^ 2) ^ (τ / 2)) *
    (volume.real S) ^ exp_col
  rw [indicatorMulCLM_comp_operatorFourierMultiplierCLM_comp_eq_sum hS hQ' M]
  refine (weakSchattenENorm_sum_le_of_le (B := ENNReal.ofReal B_val) hp_pos Finset.univ _
    fun p _ ↦ ?_).trans ?_
  · calc _ ≤ (indicatorMulCLM (F := ℂ) S hS ∘L
          fourierMultiplierCLM ℂ ((matrixEntryCLM p).compLp M) ∘L
          indicatorMulCLM (F := ℂ) Q' hQ').weakSchattenENorm ((d : ℝ) / τ) :=
        weakSchattenENorm_comp_comp_le_of_norm_le_one hp_pos
          (norm_toSpanSingleton_basis_compLpL_le_one p.2) _
          (norm_innerSL_basis_compLpL_le_one p.1)
      _ ≤ ENNReal.ofReal (C₀ * (M₀ * (1 + R⁻¹ ^ 2) ^ (τ / 2) +
            ‖(matrixEntryCLM p).compLp M‖ * (1 + R ^ 2) ^ (τ / 2)) *
            (volume.real S) ^ exp_col) :=
        hC₀ hS hS_fin hR hM₀ _ ((ae_norm_matrixEntryCompLp_le p M).and hM |>.mono
          fun _ ⟨h1, h2⟩ hRη ↦ h1.trans (h2 hRη))
      _ ≤ ENNReal.ofReal B_val :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add_right
            (mul_le_mul_of_nonneg_right (norm_matrixEntryCompLp_le p M) (by positivity)) _)
            hC₀_pos.le) (Real.rpow_nonneg measureReal_nonneg _))
  · have hcard_le : ((Finset.univ : Finset (Fin (Module.finrank ℂ H₁) ×
        Fin (Module.finrank ℂ H₂))).card : ℝ≥0∞) ≤ ((N_card + 1 : ℕ) : ℝ≥0∞) := by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      exact Nat.cast_le.mpr (Nat.le_succ N_card)
    have hexp_pos : 0 < (((d : ℝ) / τ) + 1) / ((d : ℝ) / τ) := div_pos (by linarith) hp_pos
    calc ((Finset.univ : Finset (Fin (Module.finrank ℂ H₁) ×
            Fin (Module.finrank ℂ H₂))).card : ℝ≥0∞) ^ ((((d : ℝ) / τ) + 1) / ((d : ℝ) / τ)) *
          ENNReal.ofReal B_val
        ≤ (((N_card + 1 : ℕ) : ℝ≥0∞) ^ ((((d : ℝ) / τ) + 1) / ((d : ℝ) / τ))) *
            ENNReal.ofReal B_val := by gcongr
      _ = ENNReal.ofReal K_factor * ENNReal.ofReal B_val := by
          congr 1
          rw [← ENNReal.ofReal_rpow_of_pos (by positivity : (0 : ℝ) < ((N_card + 1 : ℕ) : ℝ)),
            ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal (K_factor * C₀ *
            (M₀ * (1 + R⁻¹ ^ 2) ^ (τ / 2) + ‖M‖ * (1 + R ^ 2) ^ (τ / 2)) *
            (volume.real S) ^ exp_col) := by
          rw [← ENNReal.ofReal_mul hK_pos.le]
          congr 1; dsimp [B_val]; ring

end AllOrderWeakSchatten

end MeasureTheory.Lp

end
