module

public import PaperLib.Probability.Martingale.BurkholderDavisGundy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration

/-!
# Marcinkiewicz–Zygmund $L^p$ Inequalities and Finite-Dimensional $\ell^p$ Norm Comparisons

This module establishes the classical Marcinkiewicz–Zygmund $L^p$ inequalities for finite sums and
sample averages of independent centered random variables, finite-dimensional $\ell^p$–$\ell^q$
norm comparisons on `PiLp` and `EuclideanSpace`, multivariate extensions in $\mathbb{R}^m$, and
non-vacuity and sharpness witnesses on finite Bernoulli product spaces:

1. **Explicit Marcinkiewicz–Zygmund constant**: `ProbabilityTheory.marcinkiewiczZygmundConst`
   inherited from `MeasureTheory.discreteBdgConst` ($C_p > 0$ for all $p \in \mathbb{R}$, with
   $C_2 = 4$).
2. **Univariate Marcinkiewicz–Zygmund inequalities ($p \ge 1$)**: embedding independent centered
   random variables $X_0, \dots, X_{n-1} \in L^p(\mu)$ into a zero-initial martingale $M_k =
   \sum_{i < k} X'_i$ with respect to the natural filtration $\mathcal{F}_k = \bigsqcup_{i < k}
   \sigma(X'_i)$ and quadratic variation $[M]_n = \sum_{i < n} |X'_i|^2$, discrete upper BDG
   yields both the terminal and maximal Marcinkiewicz–Zygmund inequalities
   $\mathbb{E}[|\sum_i X_i|^p] \le C_p\,\mathbb{E}[(\sum_i |X_i|^2)^{p/2}]$ (`Fin n` and general
   `Finset ι`), together with the $n^{-p/2}$ sample-average bounds for $p \ge 2$.
3. **Finite-dimensional $\ell^p$–$\ell^q$ comparisons**: Hölder and normalization bounds
   $\|x\|_{\ell^p} \le m^{1/p - 1/q} \|x\|_{\ell^q}$ and $\|x\|_{\ell^q} \le \|x\|_{\ell^p}$
   for $0 < p \le q$ (and $q = \infty$) on `PiLp`, `EuclideanSpace`, and finite sums.
4. **Multivariate Marcinkiewicz–Zygmund bounds ($p \ge 2$)**: coordinatewise $\ell^p$
   sample-average moment bounds on `κ → ℝ` and Euclidean-norm bounds on
   `EuclideanSpace ℝ (Fin m)` with factor $C_p\,m^{p/2 - 1}\,n^{-p/2}$.
5. **Non-vacuity and sharpness witnesses**: positive Rademacher witness on `Fin 2 → Bool`,
   sharpness of the mean-zero assumption via constant random variables on `Bool`, and exact
   equality on `(1, 1)` for the dimensional factor $m^{1/p - 1/q}$.

## Main declarations

* `ProbabilityTheory.marcinkiewiczZygmundConst`,
  `ProbabilityTheory.marcinkiewiczZygmundConst_def`,
  `ProbabilityTheory.marcinkiewiczZygmundConst_two`,
  `ProbabilityTheory.marcinkiewiczZygmundConst_pos`.
* `ProbabilityTheory.integral_abs_sum_rpow_le_sum_sq`,
  `ProbabilityTheory.integral_partialSups_abs_sum_rpow_le_sum_sq`,
  `ProbabilityTheory.iIndepFun.integral_abs_sum_rpow_le_sum_sq`.
* `ProbabilityTheory.integral_abs_sampleAvg_rpow_le_avg`,
  `ProbabilityTheory.integral_abs_sampleAvg_rpow_le_of_le`,
  `ProbabilityTheory.integral_abs_sampleAvg_rpow_le`.
* `ProbabilityTheory.rpow_sum_rpow_le_card_rpow_mul_of_nonneg`,
  `ProbabilityTheory.rpow_sum_abs_rpow_le_card_rpow_mul`,
  `ProbabilityTheory.rpow_sum_rpow_le_of_le`,
  `ProbabilityTheory.norm_toLp_le_card_rpow_mul_norm_toLp`,
  `ProbabilityTheory.norm_toLp_le_card_rpow_mul_norm_toLp_top`,
  `ProbabilityTheory.norm_toLp_le_norm_toLp_of_le`,
  `ProbabilityTheory.norm_euclideanSpace_rpow_le_card_rpow_mul_sum_abs_rpow`,
  `ProbabilityTheory.sum_abs_rpow_le_norm_euclideanSpace_rpow`.
* `ProbabilityTheory.integral_sum_abs_sampleAvg_rpow_le_avg`,
  `ProbabilityTheory.integral_sum_abs_sampleAvg_rpow_le`,
  `ProbabilityTheory.integral_norm_euclideanSpace_sampleAvg_rpow_le_avg`,
  `ProbabilityTheory.integral_norm_euclideanSpace_sampleAvg_rpow_le`.
* `ProbabilityTheory.exists_nontrivial_marcinkiewiczZygmund`,
  `ProbabilityTheory.exists_counterexample_marcinkiewiczZygmund_without_mean_zero`,
  `ProbabilityTheory.exists_sharp_norm_toLp_comparison`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Explicit Marcinkiewicz–Zygmund constant -/

section Constant

/-- Explicit strictly positive constant $C_p$ in the Marcinkiewicz–Zygmund $L^p$ inequality,
inherited from the discrete upper Burkholder–Davis–Gundy constant `MeasureTheory.discreteBdgConst`
(so $C_2 = 4$). -/
@[expose]
noncomputable def marcinkiewiczZygmundConst (p : ℝ) : ℝ :=
  MeasureTheory.discreteBdgConst p

/-- Definitional formula for `ProbabilityTheory.marcinkiewiczZygmundConst`. -/
theorem marcinkiewiczZygmundConst_def (p : ℝ) :
    marcinkiewiczZygmundConst p = MeasureTheory.discreteBdgConst p :=
  (rfl)

/-- At exponent $p = 2$, the Marcinkiewicz–Zygmund constant equals $4$. -/
@[simp, grind =]
theorem marcinkiewiczZygmundConst_two : marcinkiewiczZygmundConst 2 = 4 := by
  simp [marcinkiewiczZygmundConst_def]

/-- The explicit Marcinkiewicz–Zygmund constant is strictly positive for every exponent $p$. -/
theorem marcinkiewiczZygmundConst_pos (p : ℝ) : 0 < marcinkiewiczZygmundConst p :=
  MeasureTheory.discreteBdgConst_pos p

end Constant

/-! ### Univariate Marcinkiewicz–Zygmund $L^p$ inequalities -/

section Univariate

private lemma rpow_sum_le_sum_rpow_of_nonneg_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∑ i ∈ s, f i) ^ r ≤ ∑ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp [Real.zero_rpow hr0.ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Real.rpow_add_le_add_rpow (hf a (Finset.mem_insert_self a s))
      (Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hr0.le hr1).trans
      (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma rpow_sum_le_max_card_mul_sum_rpow {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {r : ℝ} (hr : 0 < r) :
    (∑ i ∈ s, f i) ^ r ≤ max ((s.card : ℝ) ^ (r - 1)) 1 * ∑ i ∈ s, f i ^ r := by
  have hsum_nn : 0 ≤ ∑ i ∈ s, f i ^ r :=
    Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) r
  rcases le_or_gt 1 r with hr1 | hr1
  · exact (Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg s hr1 hf).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hsum_nn)
  · calc (∑ i ∈ s, f i) ^ r
        ≤ ∑ i ∈ s, f i ^ r := rpow_sum_le_sum_rpow_of_nonneg_le_one s hf hr hr1.le
      _ = 1 * ∑ i ∈ s, f i ^ r := (one_mul _).symm
      _ ≤ max ((s.card : ℝ) ^ (r - 1)) 1 * ∑ i ∈ s, f i ^ r :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hsum_nn

private lemma integrable_sum_sq_rpow_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {Y : Fin n → Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_mem : ∀ i, MemLp (Y i) (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ (∑ i : Fin n, |Y i ω| ^ 2) ^ (p / 2)) μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp2 : 0 < p / 2 := half_pos hp0
  have haesm : AEStronglyMeasurable (fun ω ↦ (∑ i : Fin n, |Y i ω| ^ 2) ^ (p / 2)) μ :=
    ((Finset.measurable_sum Finset.univ fun i _ ↦
      (continuous_abs.measurable.comp (hY_meas i)).pow_const 2).pow_const
      (p / 2)).aestronglyMeasurable
  have hterm_int : ∀ i : Fin n, Integrable (fun ω ↦ |Y i ω| ^ p) μ := fun i ↦ by
    simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
      (hY_mem i).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hsum_int : Integrable (fun ω ↦ ∑ i : Fin n, |Y i ω| ^ p) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i
  refine (hsum_int.const_mul (max ((n : ℝ) ^ (p / 2 - 1)) 1)).mono' haesm (.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ ∑ i : Fin n, |Y i ω| ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _)]
  have hbound := rpow_sum_le_max_card_mul_sum_rpow Finset.univ
    (f := fun i : Fin n ↦ |Y i ω| ^ 2) (fun _ _ ↦ sq_nonneg _) hp2
  simp only [Finset.card_univ, Fintype.card_fin] at hbound
  refine hbound.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Real.rpow_natCast (|Y i ω|) 2, ← Real.rpow_mul (abs_nonneg _)]
  congr 1; push_cast; ring

private lemma martingales_marcinkiewicz_zygmund_core {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hX_mem : ∀ i, MemLp (X i) (ENNReal.ofReal p) μ) (hindep : iIndepFun X μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) :
    ∫ ω, partialSups (fun k ω' ↦ |∑ i : Fin n, if (i : ℕ) < k then X i ω' else 0|) n ω ^ p ∂μ ≤
        marcinkiewiczZygmundConst p * ∫ ω, (∑ i : Fin n, |X i ω| ^ 2) ^ (p / 2) ∂μ ∧
      ∫ ω, |∑ i : Fin n, X i ω| ^ p ∂μ ≤
        marcinkiewiczZygmundConst p * ∫ ω, (∑ i : Fin n, |X i ω| ^ 2) ^ (p / 2) ∂μ := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp
  let X' : Fin n → Ω → ℝ := fun i ↦ (hX_mem i).aestronglyMeasurable.mk (X i)
  have hX'_ae : ∀ i, X i =ᵐ[μ] X' i := fun i ↦ (hX_mem i).aestronglyMeasurable.ae_eq_mk
  have hX'_meas : ∀ i, Measurable (X' i) :=
    fun i ↦ (hX_mem i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hX'_mem : ∀ i, MemLp (X' i) (ENNReal.ofReal p) μ :=
    fun i ↦ (hX_mem i).ae_eq (hX'_ae i)
  have hX'_int : ∀ i, Integrable (X' i) μ := fun i ↦ (hX'_mem i).integrable h1p
  have hX'_indep : iIndepFun X' μ := hindep.congr hX'_ae
  have hX'_mean : ∀ i, ∫ ω, X' i ω ∂μ = 0 :=
    fun i ↦ (integral_congr_ae (hX'_ae i)).symm.trans (hmean i)
  let ℱ : Filtration ℕ inferInstance :=
    { seq := fun k ↦ ⨆ i ∈ {i : Fin n | (i : ℕ) < k}, MeasurableSpace.comap (X' i) inferInstance
      mono' := fun a b hab ↦
        iSup_le fun i ↦ iSup_le fun hi ↦ le_iSup_of_le i (le_iSup_of_le (hi.trans_le hab) le_rfl)
      le' := fun _ ↦ iSup_le fun i ↦ iSup_le fun _ ↦ (hX'_meas i).comap_le }
  let M : ℕ → Ω → ℝ := fun k ω ↦ ∑ i : Fin n, if (i : ℕ) < k then X' i ω else 0
  have hM0 : ∀ ω, M 0 ω = 0 := fun _ ↦ by simp [M]
  have hM_adp : StronglyAdapted ℱ M := fun k ↦ by
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    by_cases hi : (i : ℕ) < k
    · simp only [hi, ↓reduceIte]
      exact (comap_measurable (X' i)).stronglyMeasurable.mono
        (le_iSup_of_le i (le_iSup_of_le hi le_rfl))
    · simp only [hi, ↓reduceIte]
      exact stronglyMeasurable_const
  have hM_int : ∀ k, Integrable (M k) μ := fun k ↦
    integrable_finsetSum Finset.univ fun i _ ↦ by
      by_cases hi : (i : ℕ) < k
      · simp only [hi, ↓reduceIte]; exact hX'_int i
      · simp only [hi, ↓reduceIte]; exact integrable_zero Ω ℝ μ
  have hM_step : ∀ k (hk : k < n), ∀ ω, M (k + 1) ω - M k ω = X' ⟨k, hk⟩ ω := fun k hk ω ↦ by
    have hsub : ∀ i : Fin n,
        (if (i : ℕ) < k + 1 then X' i ω else 0) - (if (i : ℕ) < k then X' i ω else 0) =
          if i = ⟨k, hk⟩ then X' ⟨k, hk⟩ ω else 0 := fun i ↦ by
      by_cases hi : (i : ℕ) < k
      · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ by subst h; simp at hi
        simp [hi, hi.trans (Nat.lt_succ_self k), hne]
      · by_cases heq : (i : ℕ) = k
        · have hieq : i = ⟨k, hk⟩ := Fin.ext heq
          subst hieq; simp
        · have hnot : ¬ (i : ℕ) < k + 1 := by omega
          have hne : i ≠ ⟨k, hk⟩ := fun h ↦ heq (congrArg Fin.val h)
          simp [hi, hnot, hne]
    simp only [M, ← Finset.sum_sub_distrib, hsub, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hM_mg : Martingale M ℱ μ := by
    refine martingale_of_condExp_sub_eq_zero_nat hM_adp hM_int fun k ↦ ?_
    by_cases hk : k < n
    · let j : Fin n := ⟨k, hk⟩
      have hdiff : M (k + 1) - M k = X' j := funext fun ω ↦ hM_step k hk ω
      have hind_j : Indep (MeasurableSpace.comap (X' j) inferInstance) (ℱ k) μ := by
        dsimp only [ℱ]
        suffices Indep (⨆ i ∈ ({j} : Set (Fin n)), MeasurableSpace.comap (X' i) inferInstance)
            (⨆ i ∈ {i : Fin n | (i : ℕ) < k}, MeasurableSpace.comap (X' i) inferInstance) μ by
          rwa [_root_.iSup_singleton] at this
        refine indep_iSup_of_disjoint (fun i ↦ (hX'_meas i).comap_le) hX'_indep ?_
        rw [Set.disjoint_singleton_left]
        simp [j]
      rw [hdiff]
      refine (condExp_indep_eq (hX'_meas j).comap_le (ℱ.le k)
        (comap_measurable (X' j)).stronglyMeasurable hind_j).trans (.of_forall fun ω ↦ ?_)
      exact hX'_mean j
    · have hzero : M (k + 1) - M k = 0 := funext fun ω ↦ by
        simp only [Pi.sub_apply, Pi.zero_apply, M, sub_eq_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (i : ℕ) < k := lt_of_lt_of_le i.isLt (Nat.le_of_not_lt hk)
        simp [hi, hi.trans (Nat.lt_succ_self k)]
      rw [hzero, condExp_zero]
  have hqv_eq : ∀ ω, MeasureTheory.quadraticVariation M n ω = ∑ i : Fin n, |X' i ω| ^ 2 :=
    fun ω ↦ by
    rw [MeasureTheory.quadraticVariation_def]
    have hrange : ∑ k ∈ Finset.range n, ‖M (k + 1) ω - M k ω‖ ^ 2 =
        ∑ i : Fin n, |X' i ω| ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ‖M (k + 1) ω - M k ω‖ ^ 2)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hM_step i.1 i.2 ω, Real.norm_eq_abs, Fin.eta]
    exact hrange
  have hquad_int : Integrable (fun ω ↦ MeasureTheory.quadraticVariation M n ω ^ (p / 2)) μ := by
    simpa only [hqv_eq] using integrable_sum_sq_rpow_of_measurable hp hX'_meas hX'_mem
  have hbdg_sup :=
    hM_mg.integral_partialSups_abs_rpow_le_quadraticVariation (.of_forall hM0) hp n hquad_int
  have hbdg_end := hM_mg.integral_abs_rpow_le_quadraticVariation (.of_forall hM0) hp n hquad_int
  have hMn_eq : ∀ ω, M n ω = ∑ i : Fin n, X' i ω := fun ω ↦ by
    simp only [M]; exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  have hae_all : ∀ᵐ ω ∂μ, ∀ i : Fin n, X i ω = X' i ω := ae_all_iff.mpr hX'_ae
  have hsup_ae :
      (fun ω ↦ partialSups (fun k ω' ↦ |∑ i : Fin n, if (i : ℕ) < k then X i ω' else 0|) n ω ^ p)
        =ᵐ[μ] fun ω ↦ partialSups (fun k ω' ↦ |M k ω'|) n ω ^ p :=
    hae_all.mono fun ω hω ↦ congrArg (· ^ p) (by
      simp only [Pi.partialSups_apply, partialSups_apply]
      refine Finset.sup'_congr Finset.nonempty_Iic rfl fun k _ ↦ congrArg abs ?_
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : (i : ℕ) < k <;> simp [hi, hω i])
  have hend_ae : (fun ω ↦ |∑ i : Fin n, X i ω| ^ p) =ᵐ[μ] fun ω ↦ |M n ω| ^ p :=
    hae_all.mono fun ω hω ↦ by
      dsimp only; rw [hMn_eq]
      exact congrArg (fun z ↦ |z| ^ p) (Finset.sum_congr rfl fun i _ ↦ hω i)
  have hqv_ae : (fun ω ↦ (∑ i : Fin n, |X i ω| ^ 2) ^ (p / 2)) =ᵐ[μ]
      fun ω ↦ MeasureTheory.quadraticVariation M n ω ^ (p / 2) :=
    hae_all.mono fun ω hω ↦ by
      dsimp only; rw [hqv_eq]
      exact congrArg (· ^ (p / 2)) (Finset.sum_congr rfl fun i _ ↦ by rw [hω i])
  rw [integral_congr_ae hsup_ae, integral_congr_ae hend_ae, integral_congr_ae hqv_ae]
  exact ⟨hbdg_sup, hbdg_end⟩

/-- **Maximal Marcinkiewicz–Zygmund $L^p$ inequality ($p \ge 1$)**: for mutually independent
centered real random variables $X_0, \dots, X_{n-1} \in L^p(\mu)$,
$\int_\Omega (\sup_{k \le n} |\sum_{i < k} X_i|)^p\,d\mu \le
C_p \int_\Omega (\sum_{i=0}^{n-1} |X_i|^2)^{p/2}\,d\mu$. -/
theorem integral_partialSups_abs_sum_rpow_le_sum_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hX_mem : ∀ i, MemLp (X i) (ENNReal.ofReal p) μ) (hindep : iIndepFun X μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) :
    ∫ ω, partialSups (fun k ω' ↦ |∑ i : Fin n, if (i : ℕ) < k then X i ω' else 0|) n ω ^ p ∂μ ≤
      marcinkiewiczZygmundConst p * ∫ ω, (∑ i : Fin n, |X i ω| ^ 2) ^ (p / 2) ∂μ :=
  (martingales_marcinkiewicz_zygmund_core hp hX_mem hindep hmean).1

/-- **Classical Marcinkiewicz–Zygmund $L^p$ inequality ($p \ge 1$)**: for mutually independent
centered real random variables $X_0, \dots, X_{n-1} \in L^p(\mu)$,
$\int_\Omega |\sum_{i=0}^{n-1} X_i|^p\,d\mu \le
C_p \int_\Omega (\sum_{i=0}^{n-1} |X_i|^2)^{p/2}\,d\mu$. -/
theorem integral_abs_sum_rpow_le_sum_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hX_mem : ∀ i, MemLp (X i) (ENNReal.ofReal p) μ) (hindep : iIndepFun X μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) :
    ∫ ω, |∑ i : Fin n, X i ω| ^ p ∂μ ≤
      marcinkiewiczZygmundConst p * ∫ ω, (∑ i : Fin n, |X i ω| ^ 2) ^ (p / 2) ∂μ :=
  (martingales_marcinkiewicz_zygmund_core hp hX_mem hindep hmean).2

/-- **Finite-set Marcinkiewicz–Zygmund $L^p$ inequality ($p \ge 1$)**: for any finite subset
$s \subseteq \iota$ of mutually independent centered random variables $X_i \in L^p(\mu)$,
$\int_\Omega |\sum_{i \in s} X_i|^p\,d\mu \le
C_p \int_\Omega (\sum_{i \in s} |X_i|^2)^{p/2}\,d\mu$. -/
theorem iIndepFun.integral_abs_sum_rpow_le_sum_sq {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ι → Ω → ℝ} (hindep : iIndepFun X μ) {s : Finset ι} {p : ℝ}
    (hp : 1 ≤ p) (hX_mem : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) μ)
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) :
    ∫ ω, |∑ i ∈ s, X i ω| ^ p ∂μ ≤
      marcinkiewiczZygmundConst p * ∫ ω, (∑ i ∈ s, |X i ω| ^ 2) ^ (p / 2) ∂μ := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let e : s ≃ Fin s.card := s.equivFin
  let Y : Fin s.card → Ω → ℝ := fun k ω ↦ X (e.symm k).1 ω
  have hinj : Function.Injective (fun k : Fin s.card ↦ (e.symm k).1) :=
    Subtype.val_injective.comp e.symm.injective
  have hY_mem : ∀ k, MemLp (Y k) (ENNReal.ofReal p) μ :=
    fun k ↦ hX_mem (e.symm k).1 (e.symm k).2
  have hY_indep : iIndepFun Y μ := hindep.precomp hinj
  have hY_mean : ∀ k, ∫ ω, Y k ω ∂μ = 0 := fun k ↦ hmean (e.symm k).1 (e.symm k).2
  have hmz := ProbabilityTheory.integral_abs_sum_rpow_le_sum_sq hp hY_mem hY_indep hY_mean
  have hsum_eq : ∀ ω, ∑ k : Fin s.card, Y k ω = ∑ i ∈ s, X i ω := fun ω ↦ by
    rw [← Finset.sum_coe_sort s (fun i ↦ X i ω)]
    exact Fintype.sum_equiv e.symm (fun k ↦ X (e.symm k).1 ω) (fun i : s ↦ X i.1 ω) fun _ ↦ rfl
  have hsq_eq : ∀ ω, ∑ k : Fin s.card, |Y k ω| ^ 2 = ∑ i ∈ s, |X i ω| ^ 2 := fun ω ↦ by
    rw [← Finset.sum_coe_sort s (fun i ↦ |X i ω| ^ 2)]
    exact Fintype.sum_equiv e.symm (fun k ↦ |X (e.symm k).1 ω| ^ 2) (fun i : s ↦ |X i.1 ω| ^ 2)
      fun _ ↦ rfl
  simpa only [hsum_eq, hsq_eq] using hmz

end Univariate

/-! ### Univariate sample-average Marcinkiewicz–Zygmund bounds ($p \ge 2$) -/

section SampleAverage

/-- **Sample-average Marcinkiewicz–Zygmund $L^p$ inequality ($p \ge 2$, general moments)**: for
$n \ge 1$ and independent centered random variables $X_0, \dots, X_{n-1} \in L^p(\mu)$,
$\int_\Omega |n^{-1} \sum_{i=0}^{n-1} X_i|^p\,d\mu \le
C_p\,n^{-p/2}\,\bigl(n^{-1} \sum_{i=0}^{n-1} \int_\Omega |X_i|^p\,d\mu\bigr)$. -/
theorem integral_abs_sampleAvg_rpow_le_avg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ} {p : ℝ} (hp : 2 ≤ p)
    (hX_mem : ∀ i, MemLp (X i) (ENNReal.ofReal p) μ) (hindep : iIndepFun X μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) :
    ∫ ω, |(n : ℝ)⁻¹ * ∑ i : Fin n, X i ω| ^ p ∂μ ≤
      marcinkiewiczZygmundConst p * (n : ℝ) ^ (-(p / 2)) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, |X i ω| ^ p ∂μ) := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hp2 : 1 ≤ p / 2 := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let Y : Fin n → Ω → ℝ := fun i ω ↦ (n : ℝ)⁻¹ * X i ω
  have hY_mem : ∀ i, MemLp (Y i) (ENNReal.ofReal p) μ := fun i ↦ (hX_mem i).const_mul (n : ℝ)⁻¹
  have hY_indep : iIndepFun Y μ :=
    hindep.comp (fun _ x ↦ (n : ℝ)⁻¹ * x) (fun _ ↦ measurable_const_mul _)
  have hY_mean : ∀ i, ∫ ω, Y i ω ∂μ = 0 := fun i ↦ by
    simp only [Y, integral_const_mul, hmean i, mul_zero]
  have hmz := integral_abs_sum_rpow_le_sum_sq hp1 hY_mem hY_indep hY_mean
  have hsum_Y : ∀ ω, ∑ i : Fin n, Y i ω = (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω := fun ω ↦ by
    simp only [Y, Finset.mul_sum]
  simp_rw [hsum_Y] at hmz
  have hterm_int : ∀ i : Fin n, Integrable (fun ω ↦ |X i ω| ^ p) μ := fun i ↦ by
    simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
      (hX_mem i).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hquad_int : Integrable (fun ω ↦ (∑ i : Fin n, |Y i ω| ^ 2) ^ (p / 2)) μ := by
    let Y' : Fin n → Ω → ℝ := fun i ↦ (hY_mem i).aestronglyMeasurable.mk (Y i)
    have hY'_ae : ∀ i, Y i =ᵐ[μ] Y' i := fun i ↦ (hY_mem i).aestronglyMeasurable.ae_eq_mk
    have hY'_meas : ∀ i, Measurable (Y' i) :=
      fun i ↦ (hY_mem i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hY'_mem : ∀ i, MemLp (Y' i) (ENNReal.ofReal p) μ := fun i ↦ (hY_mem i).ae_eq (hY'_ae i)
    have h_int := integrable_sum_sq_rpow_of_measurable hp1 hY'_meas hY'_mem
    refine h_int.congr ((ae_all_iff.mpr hY'_ae).mono fun ω hω ↦ ?_)
    exact congrArg (· ^ (p / 2)) (Finset.sum_congr rfl fun i _ ↦ by rw [hω i])
  have hrhs_int :
      Integrable (fun ω ↦ (n : ℝ) ^ (-(p / 2)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, |X i ω| ^ p)) μ :=
    ((integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i).const_mul _).const_mul _
  have hpt : ∀ ω, (∑ i : Fin n, |Y i ω| ^ 2) ^ (p / 2) ≤
      (n : ℝ) ^ (-(p / 2)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, |X i ω| ^ p) := fun ω ↦ by
    have hY_sq : ∑ i : Fin n, |Y i ω| ^ 2 = (n : ℝ) ^ (-2 : ℝ) * ∑ i : Fin n, |X i ω| ^ 2 := by
      have hsq : ∀ i : Fin n, |Y i ω| ^ 2 = ((n : ℝ)⁻¹) ^ 2 * |X i ω| ^ 2 := fun i ↦ by
        simp only [Y, abs_mul, abs_of_pos (inv_pos.mpr hn_pos), mul_pow]
      simp_rw [hsq, ← Finset.mul_sum, ← Real.rpow_neg_one,
        ← Real.rpow_natCast ((n : ℝ) ^ (-1 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
      norm_num
    have hconv := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (Finset.univ : Finset (Fin n)) hp2
      (f := fun i : Fin n ↦ |X i ω| ^ 2) (fun _ _ ↦ sq_nonneg _)
    simp only [Finset.card_univ, Fintype.card_fin] at hconv
    have hpow_simp : ∑ i : Fin n, (|X i ω| ^ 2) ^ (p / 2) = ∑ i : Fin n, |X i ω| ^ p :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← Real.rpow_natCast (|X i ω|) 2, ← Real.rpow_mul (abs_nonneg _)]
        congr 1; push_cast; ring
    have hcoeff : ((n : ℝ) ^ (-2 : ℝ)) ^ (p / 2) * (n : ℝ) ^ (p / 2 - 1) =
        (n : ℝ) ^ (-(p / 2)) * (n : ℝ)⁻¹ := by
      rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos, ← Real.rpow_neg_one,
        ← Real.rpow_add hn_pos]
      congr 1; ring
    calc (∑ i : Fin n, |Y i ω| ^ 2) ^ (p / 2)
        = ((n : ℝ) ^ (-2 : ℝ) * ∑ i : Fin n, |X i ω| ^ 2) ^ (p / 2) := by rw [hY_sq]
      _ = ((n : ℝ) ^ (-2 : ℝ)) ^ (p / 2) * (∑ i : Fin n, |X i ω| ^ 2) ^ (p / 2) :=
          Real.mul_rpow (Real.rpow_nonneg hn_pos.le _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ ≤ ((n : ℝ) ^ (-2 : ℝ)) ^ (p / 2) *
            ((n : ℝ) ^ (p / 2 - 1) * ∑ i : Fin n, |X i ω| ^ p) := by
          rw [← hpow_simp]
          exact mul_le_mul_of_nonneg_left hconv
            (Real.rpow_nonneg (Real.rpow_nonneg hn_pos.le _) _)
      _ = (n : ℝ) ^ (-(p / 2)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, |X i ω| ^ p) := by
          rw [← mul_assoc, hcoeff, mul_assoc]
  have hint_le := integral_mono hquad_int hrhs_int hpt
  rw [integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ hterm_int i] at hint_le
  exact (hmz.trans (mul_le_mul_of_nonneg_left hint_le
    (marcinkiewiczZygmundConst_pos p).le)).trans_eq (by ring)

/-- **Sample-average Marcinkiewicz–Zygmund $L^p$ inequality ($p \ge 2$, uniform bound)**: for
$n \ge 1$ and independent centered random variables $X_0, \dots, X_{n-1} \in L^p(\mu)$ with
$\int_\Omega |X_i|^p\,d\mu \le M_p$,
$\int_\Omega |n^{-1} \sum_{i=0}^{n-1} X_i|^p\,d\mu \le C_p\,n^{-p/2}\,M_p$. -/
theorem integral_abs_sampleAvg_rpow_le_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ} {p M_p : ℝ}
    (hp : 2 ≤ p) (hX_mem : ∀ i, MemLp (X i) (ENNReal.ofReal p) μ) (hindep : iIndepFun X μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hmom : ∀ i, ∫ ω, |X i ω| ^ p ∂μ ≤ M_p) :
    ∫ ω, |(n : ℝ)⁻¹ * ∑ i : Fin n, X i ω| ^ p ∂μ ≤
      marcinkiewiczZygmundConst p * (n : ℝ) ^ (-(p / 2)) * M_p := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have havg_le : (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, |X i ω| ^ p ∂μ ≤ M_p := by
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, |X i ω| ^ p ∂μ
        ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, M_p :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hmom i)
            (inv_nonneg.mpr hn_pos.le)
      _ = M_p := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [inv_mul_cancel_left₀ hn_pos.ne']
  have hbase := integral_abs_sampleAvg_rpow_le_avg hn hp hX_mem hindep hmean
  exact hbase.trans (mul_le_mul_of_nonneg_left havg_le
    (mul_nonneg (marcinkiewiczZygmundConst_pos p).le (Real.rpow_nonneg hn_pos.le _)))

/-- **Sample-average Marcinkiewicz–Zygmund $L^p$ inequality ($p \ge 2$, common $p$-th moment)**:
for $n \ge 1$ and independent centered random variables $X_0, \dots, X_{n-1} \in L^p(\mu)$
sharing a common $p$-th moment $\int_\Omega |X_i|^p\,d\mu = \int_\Omega |X_0|^p\,d\mu$,
$\int_\Omega |n^{-1} \sum_{i=0}^{n-1} X_i|^p\,d\mu \le
C_p\,n^{-p/2} \int_\Omega |X_0|^p\,d\mu$. -/
theorem integral_abs_sampleAvg_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ} {p : ℝ} (hp : 2 ≤ p)
    (hX_mem : ∀ i, MemLp (X i) (ENNReal.ofReal p) μ) (hindep : iIndepFun X μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hmom : ∀ i, ∫ ω, |X i ω| ^ p ∂μ = ∫ ω, |X ⟨0, hn⟩ ω| ^ p ∂μ) :
    ∫ ω, |(n : ℝ)⁻¹ * ∑ i : Fin n, X i ω| ^ p ∂μ ≤
      marcinkiewiczZygmundConst p * (n : ℝ) ^ (-(p / 2)) * ∫ ω, |X ⟨0, hn⟩ ω| ^ p ∂μ :=
  integral_abs_sampleAvg_rpow_le_of_le hn hp hX_mem hindep hmean fun i ↦ (hmom i).le

end SampleAverage

/-! ### Finite-dimensional $\ell^p$–$\ell^q$ norm comparisons -/

section FiniteLpComparison

/-- **Hölder $\ell^p$–$\ell^q$ sum comparison** for nonnegative vectors: for any finite set
$s \subseteq \iota$, $f_i \ge 0$, and $0 < p \le q$,
$(\sum_{i \in s} f_i^p)^{1/p} \le |s|^{1/p - 1/q} (\sum_{i \in s} f_i^q)^{1/q}$. -/
theorem rpow_sum_rpow_le_card_rpow_mul_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (∑ i ∈ s, f i ^ p) ^ (1 / p) ≤
      (s.card : ℝ) ^ (1 / p - 1 / q) * (∑ i ∈ s, f i ^ q) ^ (1 / q) := by
  have hq : 0 < q := hp.trans_le hpq
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · simp
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [Real.zero_rpow (inv_pos.mpr hp).ne', Real.zero_rpow (inv_pos.mpr hq).ne']
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hne.card_pos
  have hqp : 1 < q / p := (one_lt_div hp).mpr hlt
  have hqp' : 0 < q - p := sub_pos.mpr hlt
  have hconj : (q / p).HolderConjugate (q / (q - p)) :=
    Real.holderConjugate_iff.mpr ⟨hqp, by field_simp [hp.ne', hq.ne', hqp'.ne']; ring⟩
  have hholder := Real.inner_le_Lp_mul_Lq s (fun i ↦ f i ^ p) (fun _ ↦ 1) hconj
  have hlhs : ∑ i ∈ s, f i ^ p * (1 : ℝ) = ∑ i ∈ s, f i ^ p := by simp
  have hf_abs : ∑ i ∈ s, |f i ^ p| ^ (q / p) = ∑ i ∈ s, f i ^ q :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (hf i hi) p), ← Real.rpow_mul (hf i hi)]
      congr 1; field_simp [hp.ne']
  have hone_abs : ∑ _i ∈ s, |(1 : ℝ)| ^ (q / (q - p)) = (s.card : ℝ) := by simp
  rw [hlhs, hf_abs, hone_abs] at hholder
  have hsum_p_nn : 0 ≤ ∑ i ∈ s, f i ^ p :=
    Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) p
  have hsum_q_nn : 0 ≤ ∑ i ∈ s, f i ^ q :=
    Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) q
  have hrpow := Real.rpow_le_rpow hsum_p_nn hholder (one_div_pos.mpr hp).le
  rw [Real.mul_rpow (Real.rpow_nonneg hsum_q_nn _) (Real.rpow_nonneg hcard_pos.le _),
    ← Real.rpow_mul hsum_q_nn, ← Real.rpow_mul hcard_pos.le] at hrpow
  have hexp1 : 1 / (q / p) * (1 / p) = 1 / q := by field_simp [hp.ne', hq.ne']
  have hexp2 : 1 / (q / (q - p)) * (1 / p) = 1 / p - 1 / q := by
    field_simp [hp.ne', hq.ne', hqp'.ne']
  rw [hexp1, hexp2] at hrpow
  linarith [mul_comm ((∑ i ∈ s, f i ^ q) ^ (1 / q)) ((s.card : ℝ) ^ (1 / p - 1 / q))]

/-- **Hölder $\ell^p$–$\ell^q$ sum comparison** for real vectors: for any finite set
$s \subseteq \iota$, $x : \iota \to \mathbb{R}$, and $0 < p \le q$,
$(\sum_{i \in s} |x_i|^p)^{1/p} \le |s|^{1/p - 1/q} (\sum_{i \in s} |x_i|^q)^{1/q}$. -/
theorem rpow_sum_abs_rpow_le_card_rpow_mul {ι : Type*} (s : Finset ι) (x : ι → ℝ) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) :
    (∑ i ∈ s, |x i| ^ p) ^ (1 / p) ≤
      (s.card : ℝ) ^ (1 / p - 1 / q) * (∑ i ∈ s, |x i| ^ q) ^ (1 / q) :=
  rpow_sum_rpow_le_card_rpow_mul_of_nonneg s (fun i ↦ |x i|) (fun _ _ ↦ abs_nonneg _) hp hpq

/-- **Monotonicity of finite $\ell^p$ sums**: for any finite set $s \subseteq \iota$,
$f_i \ge 0$, and $0 < p \le q$,
$(\sum_{i \in s} f_i^q)^{1/q} \le (\sum_{i \in s} f_i^p)^{1/p}$. -/
theorem rpow_sum_rpow_le_of_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (∑ i ∈ s, f i ^ q) ^ (1 / q) ≤ (∑ i ∈ s, f i ^ p) ^ (1 / p) := by
  have hq : 0 < q := hp.trans_le hpq
  set S : ℝ := (∑ i ∈ s, f i ^ p) ^ (1 / p)
  have hS_nn : 0 ≤ S :=
    Real.rpow_nonneg (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) p) _
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hsum0 : ∑ i ∈ s, f i ^ p = 0 := by
      have hp_ne : (∑ i ∈ s, f i ^ p) = S ^ p := by
        rw [← Real.rpow_mul (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) p),
          one_div_mul_cancel hp.ne', Real.rpow_one]
      rw [hp_ne, ← hS0, Real.zero_rpow hp.ne']
    have hfi0 : ∀ i ∈ s, f i = 0 := fun i hi ↦ by
      have hle : f i ^ p ≤ ∑ j ∈ s, f j ^ p :=
        Finset.single_le_sum (fun j hj ↦ Real.rpow_nonneg (hf j hj) p) hi
      have hfp0 : f i ^ p = 0 :=
        le_antisymm (hle.trans_eq hsum0) (Real.rpow_nonneg (hf i hi) p)
      exact (Real.rpow_eq_zero (hf i hi) hp.ne').mp hfp0
    have hq0 : ∑ i ∈ s, f i ^ q = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hfi0 i hi, Real.zero_rpow hq.ne']
    rw [hq0, Real.zero_rpow (one_div_pos.mpr hq).ne', ← hS0]
  · have hterm_le : ∀ i ∈ s, (f i / S) ^ q ≤ (f i / S) ^ p := fun i hi ↦ by
      have hfi_nn : 0 ≤ f i := hf i hi
      have hpow_le : (f i / S) ^ p ≤ 1 := by
        rw [Real.div_rpow hfi_nn hS_nn]
        refine div_le_one_of_le₀ ?_ (Real.rpow_nonneg hS_nn p)
        have hSp : S ^ p = ∑ j ∈ s, f j ^ p := by
          dsimp only [S]
          rw [← Real.rpow_mul (Finset.sum_nonneg fun j hj ↦ Real.rpow_nonneg (hf j hj) p),
            one_div_mul_cancel hp.ne', Real.rpow_one]
        rw [hSp]
        exact Finset.single_le_sum (fun j hj ↦ Real.rpow_nonneg (hf j hj) p) hi
      have hdiv_le : f i / S ≤ 1 := by
        calc f i / S = ((f i / S) ^ p) ^ (1 / p) := by
              rw [← Real.rpow_mul (div_nonneg hfi_nn hS_nn), mul_one_div_cancel hp.ne',
                Real.rpow_one]
          _ ≤ (1 : ℝ) ^ (1 / p) := Real.rpow_le_rpow
              (Real.rpow_nonneg (div_nonneg hfi_nn hS_nn) p) hpow_le (one_div_pos.mpr hp).le
          _ = 1 := Real.one_rpow _
      exact Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hfi_nn hS_nn) hdiv_le hp.le hpq
    have hsum_div : ∑ i ∈ s, f i ^ q / S ^ q ≤ 1 := by
      have hsum_p : ∑ i ∈ s, f i ^ p / S ^ p = 1 := by
        rw [← Finset.sum_div]
        have hSp : S ^ p = ∑ i ∈ s, f i ^ p := by
          dsimp only [S]
          rw [← Real.rpow_mul (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) p),
            one_div_mul_cancel hp.ne', Real.rpow_one]
        rw [← hSp, div_self (Real.rpow_pos_of_pos hS_pos p).ne']
      calc ∑ i ∈ s, f i ^ q / S ^ q
          = ∑ i ∈ s, (f i / S) ^ q := Finset.sum_congr rfl fun i hi ↦
            (Real.div_rpow (hf i hi) hS_nn q).symm
        _ ≤ ∑ i ∈ s, (f i / S) ^ p := Finset.sum_le_sum hterm_le
        _ = ∑ i ∈ s, f i ^ p / S ^ p := Finset.sum_congr rfl fun i hi ↦
            Real.div_rpow (hf i hi) hS_nn p
        _ = 1 := hsum_p
    rw [← Finset.sum_div, div_le_one (Real.rpow_pos_of_pos hS_pos q)] at hsum_div
    calc (∑ i ∈ s, f i ^ q) ^ (1 / q)
        ≤ (S ^ q) ^ (1 / q) := Real.rpow_le_rpow
          (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) q) hsum_div
          (one_div_pos.mpr hq).le
      _ = S := by rw [← Real.rpow_mul hS_nn, mul_one_div_cancel hq.ne', Real.rpow_one]

/-- **Finite-dimensional `PiLp` norm comparison** ($0 < p \le q$):
$\|x\|_{\ell^p} \le |\iota|^{1/p - 1/q}\,\|x\|_{\ell^q}$. -/
theorem norm_toLp_le_card_rpow_mul_norm_toLp {ι E : Type*} [Fintype ι]
    [SeminormedAddCommGroup E] (x : ι → E) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    ‖WithLp.toLp (ENNReal.ofReal p) x‖ ≤
      (Fintype.card ι : ℝ) ^ (1 / p - 1 / q) * ‖WithLp.toLp (ENNReal.ofReal q) x‖ := by
  have hq : 0 < q := hp.trans_le hpq
  have hp_real : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hq_real : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  rw [PiLp.norm_eq_sum (by rw [hp_real]; exact hp), PiLp.norm_eq_sum (by rw [hq_real]; exact hq)]
  simp only [hp_real, hq_real, ← Finset.card_univ (α := ι)]
  exact rpow_sum_rpow_le_card_rpow_mul_of_nonneg Finset.univ (fun i ↦ ‖x i‖)
    (fun _ _ ↦ norm_nonneg _) hp hpq

/-- **Finite-dimensional `PiLp` to `ℓ^∞` norm comparison** ($0 < p$):
$\|x\|_{\ell^p} \le |\iota|^{1/p}\,\|x\|_{\ell^\infty}$. -/
theorem norm_toLp_le_card_rpow_mul_norm_toLp_top {ι E : Type*} [Fintype ι]
    [SeminormedAddCommGroup E] (x : ι → E) {p : ℝ} (hp : 0 < p) :
    ‖WithLp.toLp (ENNReal.ofReal p) x‖ ≤
      (Fintype.card ι : ℝ) ^ (1 / p) * ‖WithLp.toLp ⊤ x‖ := by
  have hp_real : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [PiLp.norm_eq_sum (by rw [hp_real]; exact hp), PiLp.norm_eq_ciSup]
  simp only [hp_real]
  have hbdd : BddAbove (Set.range fun i : ι ↦ ‖x i‖) := Set.Finite.bddAbove (Set.finite_range _)
  have hsum : ∑ i : ι, ‖x i‖ ^ p ≤ (Fintype.card ι : ℝ) * (⨆ i : ι, ‖x i‖) ^ p := by
    calc ∑ i : ι, ‖x i‖ ^ p
        ≤ ∑ _i : ι, (⨆ j : ι, ‖x j‖) ^ p :=
          Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (le_ciSup hbdd i) hp.le
      _ = (Fintype.card ι : ℝ) * (⨆ i : ι, ‖x i‖) ^ p := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsup_nn : 0 ≤ ⨆ i : ι, ‖x i‖ := Real.iSup_nonneg fun i ↦ norm_nonneg (x i)
  calc (∑ i : ι, ‖x i‖ ^ p) ^ (1 / p)
      ≤ ((Fintype.card ι : ℝ) * (⨆ i : ι, ‖x i‖) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum
          (one_div_pos.mpr hp).le
    _ = (Fintype.card ι : ℝ) ^ (1 / p) * ⨆ i : ι, ‖x i‖ := by
        rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hsup_nn p),
          ← Real.rpow_mul hsup_nn, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- **Monotonicity of finite-dimensional `PiLp` norms** ($0 < p \le q$):
$\|x\|_{\ell^q} \le \|x\|_{\ell^p}$. -/
theorem norm_toLp_le_norm_toLp_of_le {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (x : ι → E) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    ‖WithLp.toLp (ENNReal.ofReal q) x‖ ≤ ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  have hq : 0 < q := hp.trans_le hpq
  have hp_real : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hq_real : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  rw [PiLp.norm_eq_sum (by rw [hq_real]; exact hq), PiLp.norm_eq_sum (by rw [hp_real]; exact hp)]
  simp only [hp_real, hq_real]
  exact rpow_sum_rpow_le_of_le Finset.univ (fun i ↦ ‖x i‖) (fun _ _ ↦ norm_nonneg _) hp hpq

/-- **Euclidean-to-$\ell^p$ $p$-th power comparison** ($p \ge 2$): for $x \in \mathbb{R}^m$,
$\|x\|_2^p \le m^{p/2 - 1} \sum_{j=0}^{m-1} |x_j|^p$. -/
theorem norm_euclideanSpace_rpow_le_card_rpow_mul_sum_abs_rpow {m : ℕ}
    (x : EuclideanSpace ℝ (Fin m)) {p : ℝ} (hp : 2 ≤ p) :
    ‖x‖ ^ p ≤ (m : ℝ) ^ (p / 2 - 1) * ∑ j : Fin m, |x j| ^ p := by
  have hp0 : 0 < p := by linarith
  have h2_eq : ‖x‖ = ‖WithLp.toLp (ENNReal.ofReal 2) (WithLp.ofLp x)‖ := by
    rw [EuclideanSpace.norm_eq,
      PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (ENNReal.ofReal 2).toReal)]
    simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs,
      ← Real.sqrt_eq_rpow, Real.rpow_two, sq_abs]
  have hcomp :=
    norm_toLp_le_card_rpow_mul_norm_toLp (WithLp.ofLp x) (by norm_num : (0 : ℝ) < 2) hp
  rw [← h2_eq] at hcomp
  have hp_real : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hnorm_p : ‖WithLp.toLp (ENNReal.ofReal p) (WithLp.ofLp x)‖ =
      (∑ j : Fin m, |x j| ^ p) ^ (1 / p) := by
    rw [PiLp.norm_eq_sum (by rw [hp_real]; exact hp0)]
    simp only [hp_real, Real.norm_eq_abs]
  rw [hnorm_p, Fintype.card_fin] at hcomp
  have hrpow := Real.rpow_le_rpow (norm_nonneg x) hcomp hp0.le
  have hsum_nn : 0 ≤ ∑ j : Fin m, |x j| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg m) _) (Real.rpow_nonneg hsum_nn _),
    ← Real.rpow_mul (Nat.cast_nonneg m), ← Real.rpow_mul hsum_nn,
    one_div_mul_cancel hp0.ne', Real.rpow_one] at hrpow
  refine hrpow.trans_eq ?_
  congr 2; field_simp [hp0.ne']

/-- **$\ell^p$-to-Euclidean $p$-th power comparison** ($p \ge 2$): for $x \in \mathbb{R}^m$,
$\sum_{j=0}^{m-1} |x_j|^p \le \|x\|_2^p$. -/
theorem sum_abs_rpow_le_norm_euclideanSpace_rpow {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) {p : ℝ}
    (hp : 2 ≤ p) :
    ∑ j : Fin m, |x j| ^ p ≤ ‖x‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have h2_eq : ‖x‖ = (∑ j : Fin m, |x j| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, Real.rpow_two]
  have hmono := rpow_sum_rpow_le_of_le (s := Finset.univ) (f := fun j : Fin m ↦ |x j|)
    (fun _ _ ↦ abs_nonneg _) zero_lt_two hp
  rw [← h2_eq] at hmono
  have hsum_nn : 0 ≤ ∑ j : Fin m, |x j| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn _) hmono hp0.le
  rwa [← Real.rpow_mul hsum_nn, one_div_mul_cancel hp0.ne', Real.rpow_one] at hrpow

end FiniteLpComparison

/-! ### Multivariate Marcinkiewicz–Zygmund bounds ($p \ge 2$) -/

section Multivariate

/-- **Multivariate Marcinkiewicz–Zygmund $L^p$ sample-average inequality ($p \ge 2$, general
moments)**: for $n \ge 1$, a finite coordinate index type $\kappa$, and $\kappa \to \mathbb{R}$
random variables $X_0, \dots, X_{n-1}$ whose coordinates are independent, centered, and in
$L^p(\mu)$,
$\int_\Omega \sum_{j \in \kappa} |n^{-1} \sum_{i=0}^{n-1} X_{i,j}|^p\,d\mu \le
C_p\,n^{-p/2} (n^{-1} \sum_{i=0}^{n-1} \int_\Omega \sum_{j \in \kappa} |X_{i,j}|^p\,d\mu)$. -/
theorem integral_sum_abs_sampleAvg_rpow_le_avg {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → κ → ℝ}
    {p : ℝ} (hp : 2 ≤ p) (hX_mem : ∀ i j, MemLp (fun ω ↦ X i ω j) (ENNReal.ofReal p) μ)
    (hindep : ∀ j, iIndepFun (fun i ω ↦ X i ω j) μ)
    (hmean : ∀ i j, ∫ ω, X i ω j ∂μ = 0) :
    ∫ ω, (∑ j : κ, |(n : ℝ)⁻¹ * ∑ i : Fin n, X i ω j| ^ p) ∂μ ≤
      marcinkiewiczZygmundConst p * (n : ℝ) ^ (-(p / 2)) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (∑ j : κ, |X i ω j| ^ p) ∂μ) := by
  have hp0 : 0 < p := by linarith
  have hterm_avg_int : ∀ j : κ,
      Integrable (fun ω ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, X i ω j| ^ p) μ := fun j ↦ by
    have hsumLp : MemLp (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω j) (ENNReal.ofReal p) μ :=
      (memLp_finsetSum Finset.univ fun i _ ↦ hX_mem i j).const_mul (n : ℝ)⁻¹
    simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
      hsumLp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hterm_X_int : ∀ (i : Fin n) (j : κ), Integrable (fun ω ↦ |X i ω j| ^ p) μ := fun i j ↦ by
    simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
      (hX_mem i j).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hcoord : ∀ j : κ, ∫ ω, |(n : ℝ)⁻¹ * ∑ i : Fin n, X i ω j| ^ p ∂μ ≤
      marcinkiewiczZygmundConst p * (n : ℝ) ^ (-(p / 2)) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, |X i ω j| ^ p ∂μ) := fun j ↦
    integral_abs_sampleAvg_rpow_le_avg hn hp (fun i ↦ hX_mem i j) (hindep j) (fun i ↦ hmean i j)
  calc ∫ ω, (∑ j : κ, |(n : ℝ)⁻¹ * ∑ i : Fin n, X i ω j| ^ p) ∂μ
      = ∑ j : κ, ∫ ω, |(n : ℝ)⁻¹ * ∑ i : Fin n, X i ω j| ^ p ∂μ :=
        integral_finsetSum Finset.univ fun j _ ↦ hterm_avg_int j
    _ ≤ ∑ j : κ, marcinkiewiczZygmundConst p * (n : ℝ) ^ (-(p / 2)) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, |X i ω j| ^ p ∂μ) :=
        Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = marcinkiewiczZygmundConst p * (n : ℝ) ^ (-(p / 2)) *
          ((n : ℝ)⁻¹ * ∑ j : κ, ∑ i : Fin n, ∫ ω, |X i ω j| ^ p ∂μ) := by
        simp only [← Finset.mul_sum]
    _ = marcinkiewiczZygmundConst p * (n : ℝ) ^ (-(p / 2)) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (∑ j : κ, |X i ω j| ^ p) ∂μ) := by
        rw [Finset.sum_comm]
        congr 2
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (integral_finsetSum Finset.univ fun j _ ↦ hterm_X_int i j).symm

/-- **Multivariate Marcinkiewicz–Zygmund $L^p$ sample-average inequality ($p \ge 2$, common
$\ell^p$ moment)**: for $n \ge 1$ and coordinatewise independent centered $\kappa \to \mathbb{R}$
variables $X_0, \dots, X_{n-1} \in L^p(\mu)$ sharing a common total $\ell^p$-moment
$\int_\Omega \sum_j |X_{i,j}|^p\,d\mu = \int_\Omega \sum_j |X_{0,j}|^p\,d\mu$,
$\int_\Omega \sum_{j \in \kappa} |n^{-1} \sum_{i=0}^{n-1} X_{i,j}|^p\,d\mu \le
C_p\,n^{-p/2} \int_\Omega \sum_{j \in \kappa} |X_{0,j}|^p\,d\mu$. -/
theorem integral_sum_abs_sampleAvg_rpow_le {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → κ → ℝ}
    {p : ℝ} (hp : 2 ≤ p) (hX_mem : ∀ i j, MemLp (fun ω ↦ X i ω j) (ENNReal.ofReal p) μ)
    (hindep : ∀ j, iIndepFun (fun i ω ↦ X i ω j) μ)
    (hmean : ∀ i j, ∫ ω, X i ω j ∂μ = 0)
    (hmom : ∀ i, ∫ ω, (∑ j : κ, |X i ω j| ^ p) ∂μ = ∫ ω, (∑ j : κ, |X ⟨0, hn⟩ ω j| ^ p) ∂μ) :
    ∫ ω, (∑ j : κ, |(n : ℝ)⁻¹ * ∑ i : Fin n, X i ω j| ^ p) ∂μ ≤
      marcinkiewiczZygmundConst p * (n : ℝ) ^ (-(p / 2)) *
        ∫ ω, (∑ j : κ, |X ⟨0, hn⟩ ω j| ^ p) ∂μ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbase := integral_sum_abs_sampleAvg_rpow_le_avg hn hp hX_mem hindep hmean
  have havg_eq :
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (∑ j : κ, |X i ω j| ^ p) ∂μ =
        ∫ ω, (∑ j : κ, |X ⟨0, hn⟩ ω j| ^ p) ∂μ := by
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (∑ j : κ, |X i ω j| ^ p) ∂μ
        = (n : ℝ)⁻¹ * ∑ _i : Fin n, ∫ ω, (∑ j : κ, |X ⟨0, hn⟩ ω j| ^ p) ∂μ := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ hmom i
      _ = ∫ ω, (∑ j : κ, |X ⟨0, hn⟩ ω j| ^ p) ∂μ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [inv_mul_cancel_left₀ hn_pos.ne']
  simpa only [havg_eq] using hbase

/-- **Euclidean-space Marcinkiewicz–Zygmund $L^p$ sample-average inequality ($p \ge 2$, general
moments)**: for $n \ge 1$ and independent centered random vectors $X_0, \dots, X_{n-1} \in
L^p(\mu; \mathbb{R}^m)$,
$\int_\Omega \|n^{-1} \sum_{i=0}^{n-1} X_i\|_2^p\,d\mu \le
C_p\,m^{p/2 - 1}\,n^{-p/2}\,\bigl(n^{-1} \sum_{i=0}^{n-1} \int_\Omega \|X_i\|_2^p\,d\mu\bigr)$. -/
theorem integral_norm_euclideanSpace_sampleAvg_rpow_le_avg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n m : ℕ} (hn : 1 ≤ n)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {p : ℝ} (hp : 2 ≤ p)
    (hX_mem : ∀ i, MemLp (X i) (ENNReal.ofReal p) μ) (hindep : iIndepFun X μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) :
    ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖ ^ p ∂μ ≤
      marcinkiewiczZygmundConst p * (m : ℝ) ^ (p / 2 - 1) * (n : ℝ) ^ (-(p / 2)) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖X i ω‖ ^ p ∂μ) := by
  have hp0 : 0 < p := by linarith
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hX_coord_mem : ∀ (i : Fin n) (j : Fin m),
      MemLp (fun ω ↦ X i ω j) (ENNReal.ofReal p) μ := fun i j ↦
    (hX_mem i).of_le
      ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).comp_aestronglyMeasurable
        (hX_mem i).aestronglyMeasurable)
      (.of_forall fun ω ↦ PiLp.norm_apply_le (X i ω) j)
  have hX_coord_indep : ∀ j : Fin m, iIndepFun (fun i ω ↦ X i ω j) μ := fun j ↦
    hindep.comp (fun _ v ↦ v j)
      (fun _ ↦ (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).measurable)
  have hX_coord_mean : ∀ (i : Fin n) (j : Fin m), ∫ ω, X i ω j ∂μ = 0 := fun i j ↦ by
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm ((hX_mem i).integrable h1p)
    rw [hmean i, map_zero] at hproj
    simpa only [EuclideanSpace.coe_proj] using hproj
  have hcoord := integral_sum_abs_sampleAvg_rpow_le_avg hn hp hX_coord_mem hX_coord_indep
    hX_coord_mean
  have havg_apply : ∀ (ω : Ω) (j : Fin m),
      ((n : ℝ)⁻¹ • ∑ i : Fin n, X i ω) j = (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω j := fun ω j ↦ by
    rw [PiLp.smul_apply, smul_eq_mul]
    congr 1
    exact map_sum (EuclideanSpace.projₗ (𝕜 := ℝ) j) (fun i ↦ X i ω) Finset.univ
  have havg_Lp : MemLp (fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, X i ω) (ENNReal.ofReal p) μ :=
    (memLp_finsetSum Finset.univ fun i _ ↦ hX_mem i).const_smul (n : ℝ)⁻¹
  have hlhs_int : Integrable (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      havg_Lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hsum_avg_int :
      Integrable (fun ω ↦ ∑ j : Fin m, |(n : ℝ)⁻¹ * ∑ i : Fin n, X i ω j| ^ p) μ :=
    integrable_finsetSum Finset.univ fun j _ ↦ by
      have hcoord_Lp : MemLp (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω j) (ENNReal.ofReal p) μ :=
        (memLp_finsetSum Finset.univ fun i _ ↦ hX_coord_mem i j).const_mul (n : ℝ)⁻¹
      simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
        hcoord_Lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hlhs_le : ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖ ^ p ∂μ ≤
      (m : ℝ) ^ (p / 2 - 1) *
        ∫ ω, (∑ j : Fin m, |(n : ℝ)⁻¹ * ∑ i : Fin n, X i ω j| ^ p) ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono hlhs_int (hsum_avg_int.const_mul _) fun ω ↦ ?_
    have hcomp := norm_euclideanSpace_rpow_le_card_rpow_mul_sum_abs_rpow
      ((n : ℝ)⁻¹ • ∑ i : Fin n, X i ω) hp
    simpa only [havg_apply] using hcomp
  have hrhs_le : ∀ i : Fin n,
      ∫ ω, (∑ j : Fin m, |X i ω j| ^ p) ∂μ ≤ ∫ ω, ‖X i ω‖ ^ p ∂μ := fun i ↦ by
    have hsum_Xi_int : Integrable (fun ω ↦ ∑ j : Fin m, |X i ω j| ^ p) μ :=
      integrable_finsetSum Finset.univ fun j _ ↦ by
        simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
          (hX_coord_mem i j).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
            ENNReal.ofReal_ne_top
    have hXi_int : Integrable (fun ω ↦ ‖X i ω‖ ^ p) μ := by
      simpa only [ENNReal.toReal_ofReal hp0.le] using
        (hX_mem i).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    exact integral_mono hsum_Xi_int hXi_int fun ω ↦
      sum_abs_rpow_le_norm_euclideanSpace_rpow (X i ω) hp
  have hm_nn : 0 ≤ (m : ℝ) ^ (p / 2 - 1) := Real.rpow_nonneg (Nat.cast_nonneg m) _
  have hc_nn : 0 ≤ marcinkiewiczZygmundConst p * (n : ℝ) ^ (-(p / 2)) :=
    mul_nonneg (marcinkiewiczZygmundConst_pos p).le (Real.rpow_nonneg hn_pos.le _)
  calc ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖ ^ p ∂μ
      ≤ (m : ℝ) ^ (p / 2 - 1) *
          ∫ ω, (∑ j : Fin m, |(n : ℝ)⁻¹ * ∑ i : Fin n, X i ω j| ^ p) ∂μ := hlhs_le
    _ ≤ (m : ℝ) ^ (p / 2 - 1) *
          (marcinkiewiczZygmundConst p * (n : ℝ) ^ (-(p / 2)) *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (∑ j : Fin m, |X i ω j| ^ p) ∂μ)) := by
        exact mul_le_mul_of_nonneg_left hcoord hm_nn
    _ ≤ (m : ℝ) ^ (p / 2 - 1) *
          (marcinkiewiczZygmundConst p * (n : ℝ) ^ (-(p / 2)) *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖X i ω‖ ^ p ∂μ)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc_nn) hm_nn
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hrhs_le i)
          (inv_nonneg.mpr hn_pos.le)
    _ = marcinkiewiczZygmundConst p * (m : ℝ) ^ (p / 2 - 1) * (n : ℝ) ^ (-(p / 2)) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖X i ω‖ ^ p ∂μ) := by ring

/-- **Euclidean-space Marcinkiewicz–Zygmund $L^p$ sample-average inequality ($p \ge 2$, common
$p$-th moment)**: for $n \ge 1$ and independent centered random vectors $X_0, \dots, X_{n-1} \in
L^p(\mu; \mathbb{R}^m)$ with common norm moment $\int_\Omega \|X_i\|_2^p\,d\mu =
\int_\Omega \|X_0\|_2^p\,d\mu$,
$\int_\Omega \|n^{-1} \sum_{i=0}^{n-1} X_i\|_2^p\,d\mu \le
C_p\,m^{p/2 - 1}\,n^{-p/2} \int_\Omega \|X_0\|_2^p\,d\mu$. -/
theorem integral_norm_euclideanSpace_sampleAvg_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n m : ℕ} (hn : 1 ≤ n)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {p : ℝ} (hp : 2 ≤ p)
    (hX_mem : ∀ i, MemLp (X i) (ENNReal.ofReal p) μ) (hindep : iIndepFun X μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hmom : ∀ i, ∫ ω, ‖X i ω‖ ^ p ∂μ = ∫ ω, ‖X ⟨0, hn⟩ ω‖ ^ p ∂μ) :
    ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, X i ω‖ ^ p ∂μ ≤
      marcinkiewiczZygmundConst p * (m : ℝ) ^ (p / 2 - 1) * (n : ℝ) ^ (-(p / 2)) *
        ∫ ω, ‖X ⟨0, hn⟩ ω‖ ^ p ∂μ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbase := integral_norm_euclideanSpace_sampleAvg_rpow_le_avg hn hp hX_mem hindep hmean
  have havg_eq :
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖X i ω‖ ^ p ∂μ = ∫ ω, ‖X ⟨0, hn⟩ ω‖ ^ p ∂μ := by
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖X i ω‖ ^ p ∂μ
        = (n : ℝ)⁻¹ * ∑ _i : Fin n, ∫ ω, ‖X ⟨0, hn⟩ ω‖ ^ p ∂μ := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ hmom i
      _ = ∫ ω, ‖X ⟨0, hn⟩ ω‖ ^ p ∂μ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [inv_mul_cancel_left₀ hn_pos.ne']
  simpa only [havg_eq] using hbase

end Multivariate

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Non-vacuity witness** on the nontrivial product fair-coin probability space `Fin 2 → Bool`:
for every exponent $p \ge 1$, two independent symmetric Rademacher variables satisfy the
hypotheses of `ProbabilityTheory.integral_abs_sum_rpow_le_sum_sq` with strictly positive moment
$\mathbb{E}[|X_0 + X_1|^p] = 2^{p - 1} > 0$. -/
theorem exists_nontrivial_marcinkiewiczZygmund :
    ∃ (μ : Measure (Fin 2 → Bool)) (X : Fin 2 → (Fin 2 → Bool) → ℝ),
      Nontrivial (Fin 2 → Bool) ∧ IsProbabilityMeasure μ ∧ iIndepFun X μ ∧
      (∀ i, ∫ ω, X i ω ∂μ = 0) ∧
      ∀ p : ℝ, 1 ≤ p →
        (∀ i, MemLp (X i) (ENNReal.ofReal p) μ) ∧
        0 < ∫ ω, |∑ i : Fin 2, X i ω| ^ p ∂μ ∧
        ∫ ω, |∑ i : Fin 2, X i ω| ^ p ∂μ ≤
          marcinkiewiczZygmundConst p * ∫ ω, (∑ i : Fin 2, |X i ω| ^ 2) ^ (p / 2) ∂μ := by
  let pHalf : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let μ0 : Measure Bool := bernoulliMeasure true false pHalf
  let μ : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ μ0)
  let r : Bool → ℝ := fun b ↦ if b then 1 else -1
  let X : Fin 2 → (Fin 2 → Bool) → ℝ := fun i ω ↦ r (ω i)
  have hX_meas : ∀ i : Fin 2, Measurable (X i) :=
    fun i ↦ (measurable_of_finite r).comp (measurable_pi_apply i)
  have hindep : iIndepFun X μ :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ μ0) (X := fun _ b ↦ r b)
      fun _ ↦ (measurable_of_finite r).aemeasurable
  have hmean : ∀ i : Fin 2, ∫ ω, X i ω ∂μ = 0 := fun i ↦ by
    rw [show ∫ ω, X i ω ∂μ = ∫ b, r b ∂μ0 by
      change ∫ ω, r (ω i) ∂μ = ∫ b, r b ∂μ0
      rw [← integral_map (measurable_pi_apply i).aemeasurable
          (measurable_of_finite r).aestronglyMeasurable,
        (measurePreserving_eval (fun _ : Fin 2 ↦ μ0) i).map_eq],
      integral_bernoulliMeasure]
    simp [r, pHalf]; norm_num
  refine ⟨μ, X, inferInstance, inferInstance, hindep, hmean, fun p hp ↦ ?_⟩
  have hX_mem : ∀ i : Fin 2, MemLp (X i) (ENNReal.ofReal p) μ := fun i ↦
    MemLp.of_bound (hX_meas i).aestronglyMeasurable 1 <| ae_of_all μ fun ω ↦ by
      cases h : ω i <;> simp [X, r, h]
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpt : ∀ ω : Fin 2 → Bool, μ.real {ω} = 1 / 4 := fun ω ↦ by
    rw [Measure.real_def, Measure.pi_singleton, Fin.prod_univ_two, ENNReal.toReal_mul,
      ← Measure.real_def, ← Measure.real_def]
    have hμ0 : ∀ b : Bool, μ0.real {b} = 1 / 2 := fun b ↦ by
      cases b
      · have hval : μ0.real {false} = 1 - (pHalf : ℝ) :=
          bernoulliMeasure_real_apply_of_notMem_of_mem (x := true) (y := false) pHalf
            (measurableSet_singleton false) (by decide) rfl
        norm_num [pHalf] at hval; exact hval
      · have hval : μ0.real {true} = (pHalf : ℝ) :=
          bernoulliMeasure_real_apply_of_mem_of_notMem (x := true) (y := false) pHalf
            (measurableSet_singleton true) rfl (by decide)
        norm_num [pHalf] at hval; exact hval
    rw [hμ0 (ω 0), hμ0 (ω 1)]; norm_num
  have hlhs_pos : 0 < ∫ ω, |∑ i : Fin 2, X i ω| ^ p ∂μ := by
    rw [integral_fintype Integrable.of_finite]
    let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
      { toFun := fun q ↦ ![q.1, q.2]
        invFun := fun ω ↦ (ω 0, ω 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ω ↦ by ext i; fin_cases i <;> rfl }
    simp_rw [hpt, smul_eq_mul, Fin.sum_univ_two]
    rw [← Fintype.sum_equiv e
      (fun q : Bool × Bool ↦ (1 / 4 : ℝ) * |X 0 (e q) + X 1 (e q)| ^ p)
      (fun ω : Fin 2 → Bool ↦ (1 / 4 : ℝ) * |X 0 ω + X 1 ω| ^ p)
      fun _ ↦ rfl]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, X, r, e, Equiv.coe_fn_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num [Real.zero_rpow hp0.ne']
    positivity
  exact ⟨hX_mem, hlhs_pos, integral_abs_sum_rpow_le_sum_sq (by linarith) hX_mem hindep hmean⟩

/-- **Sharpness witness for the mean-zero assumption**: on the fair Bernoulli space `Bool`,
the independent constant variables $X_i \equiv 1$ satisfy `iIndepFun` and `MemLp` for every
$p \ge 1$, yet for sufficiently large horizon $n \in \mathbb{N}$ their sum violates the
Marcinkiewicz–Zygmund bound $C_p n^{p/2} < n^p$. -/
theorem exists_counterexample_marcinkiewiczZygmund_without_mean_zero :
    ∃ (μ : Measure Bool),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧
      ∀ p : ℝ, 1 ≤ p → ∃ n : ℕ,
        let X : Fin n → Bool → ℝ := fun _ _ ↦ 1
        (∀ i, MemLp (X i) (ENNReal.ofReal p) μ) ∧ iIndepFun X μ ∧
        marcinkiewiczZygmundConst p * ∫ ω, (∑ i : Fin n, |X i ω| ^ 2) ^ (p / 2) ∂μ <
          ∫ ω, |∑ i : Fin n, X i ω| ^ p ∂μ := by
  let pHalf : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let μ : Measure Bool := bernoulliMeasure true false pHalf
  refine ⟨μ, inferInstance, inferInstance, fun p hp ↦ ?_⟩
  have hp2_pos : 0 < p / 2 := by linarith
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (p / 2)) atTop atTop :=
    (tendsto_rpow_atTop hp2_pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn_gt, hn_pos⟩ :=
    ((htend.eventually (eventually_gt_atTop (marcinkiewiczZygmundConst p))).and
      (Filter.eventually_ge_atTop (1 : ℕ))).exists
  have hind_const : iIndepFun (fun (_ : Fin n) (_ : Bool) ↦ (1 : ℝ)) μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases h1 : ∀ i ∈ S, (1 : ℝ) ∈ sets i
    · have hpre : ∀ i ∈ S, (fun _ : Bool ↦ (1 : ℝ)) ⁻¹' sets i = Set.univ := fun i hi ↦ by
        ext b; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; exact h1 i hi
      have hinter : (⋂ i ∈ S, (fun _ : Bool ↦ (1 : ℝ)) ⁻¹' sets i) = Set.univ := by
        ext b; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
        exact fun i hi ↦ h1 i hi
      have hterm : ∀ i ∈ S, μ ((fun _ : Bool ↦ (1 : ℝ)) ⁻¹' sets i) = 1 :=
        fun i hi ↦ by rw [hpre i hi, measure_univ]
      rw [hinter, measure_univ, Finset.prod_eq_one hterm]
    · push Not at h1
      rcases h1 with ⟨i₀, hi₀, hnot⟩
      have hinter : (⋂ i ∈ S, (fun _ : Bool ↦ (1 : ℝ)) ⁻¹' sets i) = ∅ := by
        ext b; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
          not_forall]
        exact ⟨i₀, hi₀, hnot⟩
      have hi₀_pre : (fun _ : Bool ↦ (1 : ℝ)) ⁻¹' sets i₀ = ∅ := by
        ext b; simp [hnot]
      have hi₀_eq : μ ((fun _ : Bool ↦ (1 : ℝ)) ⁻¹' sets i₀) = 0 := by
        rw [hi₀_pre, measure_empty]
      rw [hinter, measure_empty, Finset.prod_eq_zero hi₀ hi₀_eq]
  refine ⟨n, fun _ ↦ memLp_const 1, hind_const, ?_⟩
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hlhs : ∫ _ω : Bool, |∑ _i : Fin n, (1 : ℝ)| ^ p ∂μ = (n : ℝ) ^ p := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]; simp
  have hrhs : ∫ _ω : Bool, (∑ _i : Fin n, |(1 : ℝ)| ^ 2) ^ (p / 2) ∂μ = (n : ℝ) ^ (p / 2) := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]; simp
  rw [hlhs, hrhs]
  have hmul := mul_lt_mul_of_pos_right hn_gt (Real.rpow_pos_of_pos hn_r (p / 2))
  rwa [← Real.rpow_add hn_r, add_halves] at hmul

/-- **Sharpness witness for the finite-dimensional $\ell^p$–$\ell^q$ comparison**: on the vector
$(1, 1) \in \mathbb{R}^2$, `ProbabilityTheory.norm_toLp_le_card_rpow_mul_norm_toLp` achieves exact
equality $\|x\|_{\ell^p} = 2^{1/p - 1/q} \|x\|_{\ell^q}$ for every $0 < p \le q$, and when
$p < q$ the strict inequality $\|x\|_{\ell^q} < \|x\|_{\ell^p}$ shows that no smaller power of $2$
suffices. -/
theorem exists_sharp_norm_toLp_comparison :
    ∃ x : Fin 2 → ℝ, ∀ p q : ℝ, 0 < p → p < q →
      ‖WithLp.toLp (ENNReal.ofReal p) x‖ =
        ((2 : ℝ) ^ (1 / p - 1 / q)) * ‖WithLp.toLp (ENNReal.ofReal q) x‖ ∧
      ‖WithLp.toLp (ENNReal.ofReal q) x‖ < ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  refine ⟨fun _ ↦ 1, fun p q hp hpq ↦ ?_⟩
  have hq : 0 < q := hp.trans hpq
  have hp_real : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hq_real : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  have hnp : ‖WithLp.toLp (ENNReal.ofReal p) (fun _ : Fin 2 ↦ (1 : ℝ))‖ = (2 : ℝ) ^ (1 / p) := by
    rw [PiLp.norm_eq_sum (by rw [hp_real]; exact hp)]
    simp [hp_real]
  have hnq : ‖WithLp.toLp (ENNReal.ofReal q) (fun _ : Fin 2 ↦ (1 : ℝ))‖ = (2 : ℝ) ^ (1 / q) := by
    rw [PiLp.norm_eq_sum (by rw [hq_real]; exact hq)]
    simp [hq_real]
  rw [hnp, hnq, ← Real.rpow_add two_pos, sub_add_cancel]
  exact ⟨rfl, Real.rpow_lt_rpow_of_exponent_lt one_lt_two (one_div_lt_one_div_of_lt hp hpq)⟩

end Witnesses

end ProbabilityTheory
