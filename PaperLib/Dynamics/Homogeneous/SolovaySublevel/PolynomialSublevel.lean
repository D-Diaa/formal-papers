module

public import PaperLib.Dynamics.Homogeneous.SolovaySublevel.Intervals
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Polynomial Sublevel Sets, Component Counts, and Effective-Gap Coefficient Bounds

This module develops the quantitative polynomial sublevel theory paired with Solovay interval
partitions (`PaperLib.Dynamics.Homogeneous.SolovaySublevel.Intervals`):

1. **Polynomial sublevel sets and first-interval lower bounds**: `polySublevelThreshold`,
   `IsInPolySublevel`, and `polyFirstIntervalLowerBound`, together with monotonicity, divergence
   to $+\infty$ as the maximum coefficient bound tends to $0^+$, and `[Nontrivial]` witnesses.
2. **Sharp connected-component count bounds and degree-1 counterexample**: using the auxiliary
   derivative polynomial `polySublevelAuxDerivPoly p η = X * p.derivative - C (1 - η) * p` and
   Rolle/Fermat local-extremum analysis on gaps, we prove:
   - `sublevel_interval_count_le_natDegree_of_eta_eq_one`: at constant threshold $\eta = 1$, a
     polynomial of degree $\le k$ ($k \ge 1$) has at most $m \le k$ separated sublevel intervals;
   - `sublevel_interval_count_le_natDegree_add_one`: for $\eta \le 1$ with
     $\epsilon \le \bar{l}_0^{1-\eta}$, at most $m \le k + 1$ intervals;
   - `sublevel_interval_count_le_natDegree_of_eval_zero_eq_zero`: when additionally $p(0) = 0$
     and $k \ge 1$, the sharp bound $m \le k$ holds;
   - `counterexample_sublevel_two_intervals_deg_one`: machine-checked degree-$1$ counterexample
     ($k = 1, \eta = 1/2, \epsilon = 1/4, C_0 = 1, p(t) = 1/5 + t$) with $m = 2 = k + 1$
     separated intervals $[0, 1/20]$ and $[(3 - \sqrt{5})/10, (3 + \sqrt{5})/10]$.
3. **Weighted Vandermonde system and Lagrange interpolation coefficient bounds**:
   `polyRescaledAuxFun`, `weightedVandermondeMatrix`, positivity of its determinant
   (`det_weightedVandermondeMatrix_pos`), the linear system identity
   (`weightedVandermondeMatrix_mulVec_eq_polyRescaledAuxFun`), equispaced nodes in $[2/3, 1]$
   (`lagrangeNode`, `lagrangeCoeffBoundConst`), and explicit polynomial coefficient bounds on
   $[\frac{2}{3}\bar{l}, \bar{l}]$ and $[0, \bar{l}_1]$.
4. **Effective-gap merging chain**: `solovayPolyExponent`, `solovayPolyCoeffConst`, and
   `abs_coeff_le_rpow_of_no_effective_gaps`, propagating coefficient decay across consecutive
   sublevel intervals lacking $\rho$-effective gaps from zero.

## Main definitions

- `PaperLib.Dynamics.polySublevelThreshold`, `PaperLib.Dynamics.IsInPolySublevel`,
  `PaperLib.Dynamics.polyFirstIntervalLowerBound`
- `PaperLib.Dynamics.polySublevelAuxDerivPoly`
- `PaperLib.Dynamics.polyRescaledAuxFun`, `PaperLib.Dynamics.weightedVandermondeMatrix`,
  `PaperLib.Dynamics.lagrangeNode`, `PaperLib.Dynamics.lagrangeCoeffBoundConst`
- `PaperLib.Dynamics.solovayPolyExponent`, `PaperLib.Dynamics.solovayPolyCoeffConst`

## Main results

- `PaperLib.Dynamics.exists_isInPolySublevel`, `PaperLib.Dynamics.exists_not_isInPolySublevel`,
  `PaperLib.Dynamics.le_first_interval_of_max_coeff_lt`,
  `PaperLib.Dynamics.polyFirstIntervalLowerBound_anti`,
  `PaperLib.Dynamics.tendsto_polyFirstIntervalLowerBound_atTop`
- `PaperLib.Dynamics.sublevel_interval_count_le_natDegree_of_eta_eq_one`,
  `PaperLib.Dynamics.sublevel_interval_count_le_natDegree_add_one`,
  `PaperLib.Dynamics.sublevel_interval_count_le_natDegree_of_eval_zero_eq_zero`,
  `PaperLib.Dynamics.one_twentieth_lt_three_sub_sqrt_five_div_ten`,
  `PaperLib.Dynamics.counterexample_sublevel_two_intervals_deg_one`
- `PaperLib.Dynamics.weightedVandermondeMatrix_eq_diagonal_mul_vandermonde`,
  `PaperLib.Dynamics.det_weightedVandermondeMatrix_pos`,
  `PaperLib.Dynamics.weightedVandermondeMatrix_mulVec_eq_polyRescaledAuxFun`
- `PaperLib.Dynamics.abs_coeff_le_of_eval_le_on_two_thirds_Icc`,
  `PaperLib.Dynamics.abs_coeff_le_of_sublevel_first_interval`,
  `PaperLib.Dynamics.abs_coeff_le_rpow_of_sublevel_first_interval`
- `PaperLib.Dynamics.solovayPolyExponent_mem_Ioo`,
  `PaperLib.Dynamics.tendsto_solovayPolyExponent_nhds_zero`,
  `PaperLib.Dynamics.abs_coeff_le_rpow_of_no_effective_gaps_step`,
  `PaperLib.Dynamics.abs_coeff_le_rpow_of_no_effective_gaps`

## References

- D. Y. Kleinbock and G. A. Margulis, *Flows on homogeneous spaces and Diophantine approximation
  on manifolds*, Ann. of Math. (2) 148 (1998), 339–360, doi:10.2307/120997.
- M. Ratner, *On measure rigidity of unipotent subgroups of semisimple groups*, Acta Math. 165
  (1990), 229–309, doi:10.1007/bf02391906.
- M. Einsiedler and T. Ward, *Ergodic Theory with a View towards Number Theory*, GTM 259,
  Springer-Verlag, London, 2011, doi:10.1007/978-0-85729-021-2.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, Cambridge, 1995, doi:10.1017/cbo9780511809187.
-/

public section

namespace PaperLib.Dynamics

open Polynomial Finset

section PolySublevelDefs

/-- The polynomial sublevel threshold $C_0 \max(\epsilon, t^{1 - \eta})$. -/
noncomputable def polySublevelThreshold (ε η C₀ t : ℝ) : ℝ :=
  C₀ * max ε (t ^ (1 - η))

/-- Definitional unfolding of `polySublevelThreshold`. -/
lemma polySublevelThreshold_def (ε η C₀ t : ℝ) :
    polySublevelThreshold ε η C₀ t = C₀ * max ε (t ^ (1 - η)) := by rfl

/-- Evaluation formula for `polySublevelThreshold`. -/
@[grind =]
lemma polySublevelThreshold_apply (ε η C₀ t : ℝ) :
    polySublevelThreshold ε η C₀ t = C₀ * max ε (t ^ (1 - η)) := by rfl

/-- Nonnegativity of `polySublevelThreshold` for $C_0 \ge 0$ and $t \ge 0$. -/
lemma polySublevelThreshold_nonneg {ε η C₀ t : ℝ} (hC₀ : 0 ≤ C₀) (ht : 0 ≤ t) :
    0 ≤ polySublevelThreshold ε η C₀ t := by
  rw [polySublevelThreshold_apply]
  exact mul_nonneg hC₀ (le_max_of_le_right (Real.rpow_nonneg ht (1 - η)))

/-- Monotonicity of `polySublevelThreshold` in $t \ge 0$ when $\eta \le 1$ and $C_0 \ge 0$. -/
lemma polySublevelThreshold_mono {ε η C₀ t₁ t₂ : ℝ} (hη : η ≤ 1) (hC₀ : 0 ≤ C₀)
    (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    polySublevelThreshold ε η C₀ t₁ ≤ polySublevelThreshold ε η C₀ t₂ := by
  rw [polySublevelThreshold_apply, polySublevelThreshold_apply]
  exact mul_le_mul_of_nonneg_left
    (max_le_max_left ε (Real.rpow_le_rpow ht₁ hle (sub_nonneg.mpr hη))) hC₀

/-- Membership of a nonnegative real $t$ in the $(\epsilon, \eta, C_0)$-sublevel set of a real
polynomial $p \in \mathbb{R}[X]$: $t \ge 0$ and $|p(t)| \le C_0 \max(\epsilon, t^{1 - \eta})$. -/
def IsInPolySublevel (p : ℝ[X]) (ε η C₀ t : ℝ) : Prop :=
  0 ≤ t ∧ |p.eval t| ≤ polySublevelThreshold ε η C₀ t

/-- Definitional unfolding of `IsInPolySublevel`. -/
lemma isInPolySublevel_def (p : ℝ[X]) (ε η C₀ t : ℝ) :
    IsInPolySublevel p ε η C₀ t =
      (0 ≤ t ∧ |p.eval t| ≤ polySublevelThreshold ε η C₀ t) := by rfl

/-- Characterization of `IsInPolySublevel` in terms of $C_0 \max(\epsilon, t^{1 - \eta})$. -/
@[grind =]
lemma isInPolySublevel_iff (p : ℝ[X]) (ε η C₀ t : ℝ) :
    IsInPolySublevel p ε η C₀ t ↔
      0 ≤ t ∧ |p.eval t| ≤ C₀ * max ε (t ^ (1 - η)) := by rfl

/-- Positive `[Nontrivial]` witness for `IsInPolySublevel` on `ℝ[X]`. -/
theorem exists_isInPolySublevel :
    ∃ (p : ℝ[X]) (ε η C₀ t : ℝ),
      0 < ε ∧ 0 < η ∧ η ≤ 1 ∧ 0 < C₀ ∧ 0 < t ∧ p ≠ 0 ∧ IsInPolySublevel p ε η C₀ t := by
  refine ⟨X, 1, 1 / 2, 2, 1, zero_lt_one, by norm_num, by norm_num, by norm_num, zero_lt_one,
    X_ne_zero, ?_⟩
  rw [isInPolySublevel_iff, eval_X]
  norm_num

/-- Negative `[Nontrivial]` witness for `IsInPolySublevel` on `ℝ[X]`. -/
theorem exists_not_isInPolySublevel :
    ∃ (p : ℝ[X]) (ε η C₀ t : ℝ),
      0 < ε ∧ 0 < η ∧ η ≤ 1 ∧ 0 < C₀ ∧ 0 < t ∧ p ≠ 0 ∧ ¬ IsInPolySublevel p ε η C₀ t := by
  refine ⟨C 3 * X, 1, 1 / 2, 1, 1, zero_lt_one, by norm_num, by norm_num, zero_lt_one, zero_lt_one,
    mul_ne_zero (C_ne_zero.mpr (by norm_num)) X_ne_zero, ?_⟩
  rw [isInPolySublevel_iff, eval_mul, eval_C, eval_X]
  norm_num

/-- Explicit lower bound
$l(M, \epsilon, C_0, k) = \left(\frac{C_0 \epsilon}{(k + 1) M}\right)^{1/k}$
for the right endpoint $\bar{l}_1$ of the initial sublevel interval of a polynomial of degree
$\le k$ whose coefficients are bounded in absolute value by $M$. -/
noncomputable def polyFirstIntervalLowerBound (M ε C₀ : ℝ) (k : ℕ) : ℝ :=
  (C₀ * ε / (((k : ℝ) + 1) * M)) ^ ((1 : ℝ) / (k : ℝ))

/-- Definitional unfolding of `polyFirstIntervalLowerBound`. -/
lemma polyFirstIntervalLowerBound_def (M ε C₀ : ℝ) (k : ℕ) :
    polyFirstIntervalLowerBound M ε C₀ k =
      (C₀ * ε / (((k : ℝ) + 1) * M)) ^ ((1 : ℝ) / (k : ℝ)) := by rfl

/-- Evaluation formula for `polyFirstIntervalLowerBound`. -/
@[grind =]
lemma polyFirstIntervalLowerBound_apply (M ε C₀ : ℝ) (k : ℕ) :
    polyFirstIntervalLowerBound M ε C₀ k =
      (C₀ * ε / (((k : ℝ) + 1) * M)) ^ ((1 : ℝ) / (k : ℝ)) := by rfl

/-- Strict lower bound $1 < l(M, \epsilon, C_0, k)$ whenever $k > 0$ and
$0 < M < C_0 \epsilon / (k + 1)$. -/
lemma one_lt_polyFirstIntervalLowerBound {M ε C₀ : ℝ} {k : ℕ}
    (hk : 0 < k) (hM : 0 < M) (hM_lt : M < C₀ * ε / ((k : ℝ) + 1)) :
    1 < polyFirstIntervalLowerBound M ε C₀ k := by
  rw [polyFirstIntervalLowerBound_apply]
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hgt1 : 1 < C₀ * ε / (((k : ℝ) + 1) * M) := by
    rw [one_lt_div (by positivity)]
    have hmul := (lt_div_iff₀ hk1_pos).mp hM_lt
    linarith
  exact Real.one_lt_rpow hgt1 (by positivity)

/-- Pointwise sublevel membership on
$[0, \mathrm{polyFirstIntervalLowerBound}(M, \epsilon, C_0, k)]$ for any polynomial of degree
$\le k$ ($k > 0$) with coefficient bound $|p_i| \le M$ when $0 < M < C_0 \epsilon / (k + 1)$ and
$C_0 \ge 0$. -/
theorem isInPolySublevel_of_le_polyFirstIntervalLowerBound {p : ℝ[X]} {k : ℕ}
    {M ε η C₀ t : ℝ} (hk : 0 < k) (hdeg : p.natDegree ≤ k) (hC₀ : 0 ≤ C₀)
    (hM : 0 < M) (hM_lt : M < C₀ * ε / ((k : ℝ) + 1))
    (hcoeff : ∀ i ≤ k, |p.coeff i| ≤ M)
    (ht0 : 0 ≤ t) (ht_le : t ≤ polyFirstIntervalLowerBound M ε C₀ k) :
    IsInPolySublevel p ε η C₀ t := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hL_gt : 1 < polyFirstIntervalLowerBound M ε C₀ k :=
    one_lt_polyFirstIntervalLowerBound hk hM hM_lt
  have hL_pow : (polyFirstIntervalLowerBound M ε C₀ k) ^ k =
      C₀ * ε / (((k : ℝ) + 1) * M) := by
    have hbase_nonneg : 0 ≤ C₀ * ε / (((k : ℝ) + 1) * M) := by
      have hmul := (lt_div_iff₀ hk1_pos).mp hM_lt
      have hnum : 0 < C₀ * ε := by nlinarith
      positivity
    rw [polyFirstIntervalLowerBound_apply, ← Real.rpow_natCast, ← Real.rpow_mul hbase_nonneg,
      one_div_mul_cancel (ne_of_gt hk_pos), Real.rpow_one]
  have ht_pow_le : ∀ i ≤ k, t ^ i ≤ (polyFirstIntervalLowerBound M ε C₀ k) ^ k := by
    intro i hi
    calc t ^ i ≤ (polyFirstIntervalLowerBound M ε C₀ k) ^ i :=
          pow_le_pow_left₀ ht0 ht_le i
      _ ≤ (polyFirstIntervalLowerBound M ε C₀ k) ^ k :=
          pow_le_pow_right₀ hL_gt.le hi
  rw [isInPolySublevel_iff]
  refine ⟨ht0, ?_⟩
  have heval : p.eval t = ∑ i ∈ Finset.range (k + 1), p.coeff i * t ^ i :=
    eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) t
  have habs_le : |p.eval t| ≤ C₀ * ε := by
    rw [heval]
    calc |∑ i ∈ Finset.range (k + 1), p.coeff i * t ^ i|
        ≤ ∑ i ∈ Finset.range (k + 1), |p.coeff i * t ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range (k + 1), |p.coeff i| * t ^ i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg ht0 i)]
      _ ≤ ∑ _i ∈ Finset.range (k + 1), M * (polyFirstIntervalLowerBound M ε C₀ k) ^ k := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact mul_le_mul (hcoeff i hi_le) (ht_pow_le i hi_le)
            (pow_nonneg ht0 i) hM.le
      _ = ((k : ℝ) + 1) * (M * (polyFirstIntervalLowerBound M ε C₀ k) ^ k) := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ((k : ℝ) + 1) * M * (C₀ * ε / (((k : ℝ) + 1) * M)) := by rw [hL_pow]; ring
      _ = C₀ * ε := mul_div_cancel₀ _ (by positivity)
  exact habs_le.trans (mul_le_mul_of_nonneg_left (le_max_left ε _) hC₀)

/-- Lower bound on the first sublevel interval endpoint $\bar{l}_0$: if the sublevel set of $p$
($\deg p \le k$, $k > 0$) is the union of $m > 0$ strictly separated closed intervals
$[l_j, \bar{l}_j]$ and every coefficient satisfies $|p_i| \le M < C_0 \epsilon / (k + 1)$, then
$\mathrm{polyFirstIntervalLowerBound}(M, \epsilon, C_0, k) \le \bar{l}_0$. -/
theorem le_first_interval_of_max_coeff_lt {p : ℝ[X]} {k m : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hdeg : p.natDegree ≤ k) {l lBar : Fin m → ℝ} {M ε η C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hM : 0 < M) (hM_lt : M < C₀ * ε / ((k : ℝ) + 1))
    (hcoeff : ∀ i ≤ k, |p.coeff i| ≤ M)
    (hl_le : ∀ j : Fin m, l j ≤ lBar j)
    (hsep : ∀ j₁ j₂ : Fin m, j₁ < j₂ → lBar j₁ < l j₂)
    (hsub : ∀ t : ℝ, IsInPolySublevel p ε η C₀ t ↔ ∃ j : Fin m, t ∈ Set.Icc (l j) (lBar j)) :
    polyFirstIntervalLowerBound M ε C₀ k ≤ lBar ⟨0, hm⟩ := by
  by_contra hlt
  push Not at hlt
  let L := polyFirstIntervalLowerBound M ε C₀ k
  let t₀ := min L (if h2 : 1 < m then (lBar ⟨0, hm⟩ + l ⟨1, h2⟩) / 2 else L)
  have ht₀_gt : lBar ⟨0, hm⟩ < t₀ := by
    simp only [t₀, lt_min_iff]
    refine ⟨hlt, ?_⟩
    split_ifs with h2
    · have h01 := hsep ⟨0, hm⟩ ⟨1, h2⟩ (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
      linarith
    · exact hlt
  have ht₀_le_L : t₀ ≤ L := min_le_left _ _
  have hbar0_nonneg : 0 ≤ lBar ⟨0, hm⟩ :=
    ((hsub (lBar ⟨0, hm⟩)).mpr ⟨⟨0, hm⟩, hl_le ⟨0, hm⟩, le_rfl⟩).1
  have ht₀_sub : IsInPolySublevel p ε η C₀ t₀ :=
    isInPolySublevel_of_le_polyFirstIntervalLowerBound hk hdeg hC₀ hM hM_lt hcoeff
      (by linarith) ht₀_le_L
  obtain ⟨j, hj_mem⟩ := (hsub t₀).mp ht₀_sub
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
  · have hj_eq : j = ⟨0, hm⟩ := Fin.ext hj0
    rw [hj_eq] at hj_mem
    linarith [hj_mem.2]
  · have h2 : 1 < m := lt_of_le_of_lt hj_pos j.2
    have ht₀_le_mid : t₀ ≤ (lBar ⟨0, hm⟩ + l ⟨1, h2⟩) / 2 := by
      refine (min_le_right _ _).trans ?_
      simp only [h2, ↓reduceDIte, le_rfl]
    have h1j : l ⟨1, h2⟩ ≤ l j := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj_pos) with h_eq | h_lt
      · have hj_eq : j = ⟨1, h2⟩ := Fin.ext h_eq.symm
        rw [hj_eq]
      · exact (hl_le ⟨1, h2⟩).trans (hsep ⟨1, h2⟩ j (Fin.mk_lt_mk.mpr h_lt)).le
    linarith [hj_mem.1]

/-- Monotonicity of `polyFirstIntervalLowerBound` in the coefficient bound $M$: for $k > 0$,
$\epsilon \ge 0$, $C_0 \ge 0$, and $0 < M_1 \le M_2$, we have
$\mathrm{polyFirstIntervalLowerBound}(M_2, \epsilon, C_0, k) \le
\mathrm{polyFirstIntervalLowerBound}(M_1, \epsilon, C_0, k)$. -/
theorem polyFirstIntervalLowerBound_anti {M₁ M₂ ε C₀ : ℝ} {k : ℕ}
    (hk : 0 < k) (hε : 0 ≤ ε) (hC₀ : 0 ≤ C₀) (hM₁ : 0 < M₁) (hle : M₁ ≤ M₂) :
    polyFirstIntervalLowerBound M₂ ε C₀ k ≤ polyFirstIntervalLowerBound M₁ ε C₀ k := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hM₂ : 0 < M₂ := lt_of_lt_of_le hM₁ hle
  rw [polyFirstIntervalLowerBound_apply, polyFirstIntervalLowerBound_apply]
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  exact div_le_div_of_nonneg_left (mul_nonneg hC₀ hε) (by positivity)
    (mul_le_mul_of_nonneg_left hle hk1_pos.le)

/-- Divergence of `polyFirstIntervalLowerBound` to $+\infty$ as $M \searrow 0^+$ for fixed
$\epsilon > 0$, $C_0 > 0$, and $k > 0$. -/
theorem tendsto_polyFirstIntervalLowerBound_atTop {ε C₀ : ℝ} {k : ℕ}
    (hk : 0 < k) (hε : 0 < ε) (hC₀ : 0 < C₀) :
    Filter.Tendsto (fun M ↦ polyFirstIntervalLowerBound M ε C₀ k)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [Filter.tendsto_atTop]
  intro b
  let B := max 1 b
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 b)
  let δ := C₀ * ε / (((k : ℝ) + 1) * B ^ k)
  have hδ_pos : 0 < δ := by positivity
  rw [eventually_nhdsWithin_iff]
  filter_upwards [gt_mem_nhds hδ_pos] with M hM_lt hM_pos
  have hM_pos' : 0 < M := hM_pos
  have hB_pow : B ^ k < C₀ * ε / (((k : ℝ) + 1) * M) := by
    rw [lt_div_iff₀ (by positivity)]
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < ((k : ℝ) + 1) * B ^ k)).mp hM_lt
    linarith
  have hrpow : (B ^ k) ^ ((1 : ℝ) / (k : ℝ)) <
      (C₀ * ε / (((k : ℝ) + 1) * M)) ^ ((1 : ℝ) / (k : ℝ)) :=
    Real.rpow_lt_rpow (by positivity) hB_pow (by positivity)
  rw [← Real.rpow_natCast B k, ← Real.rpow_mul hB_pos.le,
    mul_one_div_cancel (ne_of_gt hk_pos), Real.rpow_one] at hrpow
  rw [polyFirstIntervalLowerBound_apply]
  exact (le_max_right 1 b).trans hrpow.le

end PolySublevelDefs

section ComponentCountBounds

/-- Auxiliary derivative polynomial $Q_{p,\eta}(X) = X p'(X) - (1 - \eta) p(X)$ governing the
critical points of $t \mapsto t^{\eta - 1} p(t)$ on $(0, \infty)$:
$\frac{d}{dt}(t^{\eta - 1} p(t)) = t^{\eta - 2} Q_{p,\eta}(t)$. -/
noncomputable def polySublevelAuxDerivPoly (p : ℝ[X]) (η : ℝ) : ℝ[X] :=
  X * p.derivative - C (1 - η) * p

/-- Definitional unfolding of `polySublevelAuxDerivPoly`. -/
lemma polySublevelAuxDerivPoly_def (p : ℝ[X]) (η : ℝ) :
    polySublevelAuxDerivPoly p η = X * p.derivative - C (1 - η) * p := by rfl

/-- Evaluation of `polySublevelAuxDerivPoly p η` at $t \in \mathbb{R}$. -/
@[simp, grind =]
lemma polySublevelAuxDerivPoly_eval (p : ℝ[X]) (η t : ℝ) :
    (polySublevelAuxDerivPoly p η).eval t = t * p.derivative.eval t - (1 - η) * p.eval t := by
  simp [polySublevelAuxDerivPoly_def]

/-- Degree bound $\deg Q_{p, \eta} \le \deg p$ for `polySublevelAuxDerivPoly`. -/
lemma natDegree_polySublevelAuxDerivPoly_le (p : ℝ[X]) (η : ℝ) :
    (polySublevelAuxDerivPoly p η).natDegree ≤ p.natDegree := by
  rw [polySublevelAuxDerivPoly_def]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · by_cases h0 : p.derivative = 0
    · simp [h0]
    · refine (natDegree_mul_le).trans ?_
      rw [natDegree_X]
      have hdeg := natDegree_derivative_le p
      have hp_pos : 1 ≤ p.natDegree := by
        by_contra hlt
        have hp0 : p.natDegree = 0 := by omega
        have hpc : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hp0
        rw [hpc, derivative_C] at h0
        exact h0 rfl
      omega
  · exact natDegree_C_mul_le (1 - η) p

/-- If $p(0) = 0$, then `polySublevelAuxDerivPoly p η` also vanishes at $0$. -/
lemma polySublevelAuxDerivPoly_eval_zero_of_eval_zero {p : ℝ[X]} (hp0 : p.eval 0 = 0) (η : ℝ) :
    (polySublevelAuxDerivPoly p η).eval 0 = 0 := by
  simp [hp0]

/-- Fermat interior-extremum helper: if `g` is continuous on `[a, b]` (`a < b`), bounded by
`|g a|, |g b| ≤ R` (`0 ≤ R`), and strictly exceeds `R` on `(a, b)`, then `deriv g` vanishes at
some interior point `c ∈ (a, b)`. -/
private lemma exists_interior_deriv_zero_of_gap {g : ℝ → ℝ} {a b R : ℝ}
    (hab : a < b) (hR : 0 ≤ R)
    (hcont : ContinuousOn g (Set.Icc a b))
    (ha : |g a| ≤ R) (hb : |g b| ≤ R)
    (hgt : ∀ t ∈ Set.Ioo a b, R < |g t|) :
    ∃ c ∈ Set.Ioo a b, deriv g c = 0 := by
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab.le
  obtain ⟨c, hc_mem, hc_max⟩ :=
    isCompact_Icc.exists_isMaxOn hne hcont.abs
  have hmid_mem : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hgc_gt : R < |g c| :=
    (hgt _ hmid_mem).trans_le (hc_max ⟨hmid_mem.1.le, hmid_mem.2.le⟩)
  have hca : c ≠ a := fun heq ↦ by rw [heq] at hgc_gt; linarith
  have hcb : c ≠ b := fun heq ↦ by rw [heq] at hgc_gt; linarith
  have hc_ioo : c ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hc_mem.1 hca.symm, lt_of_le_of_ne hc_mem.2 hcb⟩
  have hIoo_nhds : Set.Ioo a b ∈ nhds c := Ioo_mem_nhds hc_ioo.1 hc_ioo.2
  rcases lt_or_gt_of_ne (abs_pos.mp (lt_of_le_of_lt hR hgc_gt)) with hneg | hpos
  · refine ⟨c, hc_ioo, IsLocalMin.deriv_eq_zero ?_⟩
    filter_upwards [hIoo_nhds] with t ht
    have hle : |g t| ≤ |g c| := hc_max ⟨ht.1.le, ht.2.le⟩
    rw [abs_of_neg hneg] at hle
    linarith [neg_le_abs (g t)]
  · refine ⟨c, hc_ioo, IsLocalMax.deriv_eq_zero ?_⟩
    filter_upwards [hIoo_nhds] with t ht
    have hle : |g t| ≤ |g c| := hc_max ⟨ht.1.le, ht.2.le⟩
    rw [abs_of_pos hpos] at hle
    linarith [le_abs_self (g t)]

/-- Derivative formula for $t \mapsto t^{\eta - 1} p(t)$ on $(0, \infty)$. -/
private lemma hasDerivAt_rpow_mul_eval (p : ℝ[X]) (η : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x ↦ x ^ (η - 1) * p.eval x)
      (t ^ (η - 2) * (polySublevelAuxDerivPoly p η).eval t) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (η - 1)) ((η - 1) * t ^ (η - 1 - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have h2 : HasDerivAt (fun x : ℝ ↦ p.eval x) (p.derivative.eval t) t := p.hasDerivAt t
  have hmul := h1.mul h2
  have hpow : t ^ (η - 1) = t ^ (η - 2) * t := by
    calc t ^ (η - 1) = t ^ ((η - 2) + 1) := by ring_nf
      _ = t ^ (η - 2) * t ^ (1 : ℝ) := Real.rpow_add ht (η - 2) 1
      _ = t ^ (η - 2) * t := by rw [Real.rpow_one]
  convert hmul using 1
  rw [polySublevelAuxDerivPoly_eval, hpow]
  have hsub : η - 1 - 1 = η - 2 := by ring
  rw [hsub]
  ring

/-- On a gap `(a, b)` with `0 < a < b` where `ε ≤ a^(1-η)` (`η ≤ 1`, `C₀ ≥ 0`), if `a` and `b`
lie in the sublevel set of `p` while no point of `(a, b)` does, then `polySublevelAuxDerivPoly p η`
has a root in `(a, b)`. -/
private lemma exists_root_auxDerivPoly_in_gap {p : ℝ[X]} {ε η C₀ a b : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hη : η ≤ 1) (hC₀ : 0 ≤ C₀)
    (hε_le : ε ≤ a ^ (1 - η))
    (ha_sub : IsInPolySublevel p ε η C₀ a) (hb_sub : IsInPolySublevel p ε η C₀ b)
    (hgap : ∀ t ∈ Set.Ioo a b, ¬ IsInPolySublevel p ε η C₀ t) :
    ∃ c ∈ Set.Ioo a b, (polySublevelAuxDerivPoly p η).eval c = 0 := by
  let g : ℝ → ℝ := fun x ↦ x ^ (η - 1) * p.eval x
  have hcont : ContinuousOn g (Set.Icc a b) := by
    intro x hx
    exact (hasDerivAt_rpow_mul_eval p η (lt_of_lt_of_le ha0 hx.1)).continuousAt.continuousWithinAt
  have hmax_eq : ∀ t : ℝ, a ≤ t → max ε (t ^ (1 - η)) = t ^ (1 - η) := fun t ht ↦
    max_eq_right (hε_le.trans (Real.rpow_le_rpow ha0.le ht (sub_nonneg.mpr hη)))
  have hrpow_mul : ∀ t : ℝ, 0 < t → t ^ (η - 1) * t ^ (1 - η) = 1 := fun t ht ↦ by
    rw [← Real.rpow_add ht]
    have : η - 1 + (1 - η) = 0 := by ring
    rw [this, Real.rpow_zero]
  have hbound : ∀ t : ℝ, a ≤ t → (|p.eval t| ≤ C₀ * t ^ (1 - η) ↔ |g t| ≤ C₀) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha0 ht
    have hpow_pos : 0 < t ^ (η - 1) := Real.rpow_pos_of_pos ht_pos _
    have hpow'_pos : 0 < t ^ (1 - η) := Real.rpow_pos_of_pos ht_pos _
    have habs_g : |g t| = t ^ (η - 1) * |p.eval t| := by
      dsimp only [g]
      rw [abs_mul, abs_of_pos hpow_pos]
    rw [habs_g]
    constructor
    · intro hle
      calc t ^ (η - 1) * |p.eval t|
          ≤ t ^ (η - 1) * (C₀ * t ^ (1 - η)) := mul_le_mul_of_nonneg_left hle hpow_pos.le
        _ = C₀ * (t ^ (η - 1) * t ^ (1 - η)) := by ring
        _ = C₀ := by rw [hrpow_mul t ht_pos, mul_one]
    · intro hle
      calc |p.eval t| = (t ^ (η - 1) * |p.eval t|) * t ^ (1 - η) := by
            rw [mul_right_comm, hrpow_mul t ht_pos, one_mul]
        _ ≤ C₀ * t ^ (1 - η) := mul_le_mul_of_nonneg_right hle hpow'_pos.le
  have hga : |g a| ≤ C₀ := by
    rw [← hbound a le_rfl]
    have h := (isInPolySublevel_iff _ _ _ _ _).mp ha_sub |>.2
    rwa [hmax_eq a le_rfl] at h
  have hgb : |g b| ≤ C₀ := by
    rw [← hbound b hab.le]
    have h := (isInPolySublevel_iff _ _ _ _ _).mp hb_sub |>.2
    rwa [hmax_eq b hab.le] at h
  have hgt : ∀ t ∈ Set.Ioo a b, C₀ < |g t| := by
    intro t ht
    by_contra hle
    push Not at hle
    have hsub_t : IsInPolySublevel p ε η C₀ t := by
      rw [isInPolySublevel_iff, hmax_eq t ht.1.le]
      exact ⟨(ha0.trans ht.1).le, (hbound t ht.1.le).mpr hle⟩
    exact hgap t ht hsub_t
  obtain ⟨c, hc_mem, hc_deriv⟩ := exists_interior_deriv_zero_of_gap hab hC₀ hcont hga hgb hgt
  have hc_pos : 0 < c := ha0.trans hc_mem.1
  have hd := (hasDerivAt_rpow_mul_eval p η hc_pos).deriv
  rw [hc_deriv] at hd
  have hpow_ne : c ^ (η - 2) ≠ 0 := (Real.rpow_pos_of_pos hc_pos _).ne'
  exact ⟨c, hc_mem, (mul_eq_zero.mp hd.symm).resolve_left hpow_ne⟩

/-- Counting strictly separated interior roots of a nonzero real polynomial. -/
private lemma card_le_natDegree_of_strictly_separated_roots {q : ℝ[X]} {n : ℕ}
    (hq : q ≠ 0) {c : Fin n → ℝ} (hc_mono : StrictMono c) (hroot : ∀ j : Fin n, q.eval (c j) = 0) :
    n ≤ q.natDegree := by
  have hsub : (Finset.univ.image c) ⊆ q.roots.toFinset := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq, IsRoot.def]
    exact hroot j
  have hcard_img : (Finset.univ.image c).card = n := by
    rw [Finset.card_image_of_injective _ hc_mono.injective, Finset.card_fin]
  calc n = (Finset.univ.image c).card := hcard_img.symm
    _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ q.roots.card := Multiset.toFinset_card_le _
    _ ≤ q.natDegree := Polynomial.card_roots' q

/-- Every open gap `(lBar j, l (j + 1))` between consecutive strictly separated intervals of a
sublevel decomposition contains no sublevel points. -/
private lemma not_isInPolySublevel_in_gap {p : ℝ[X]} {m : ℕ} {l lBar : Fin m → ℝ} {ε η C₀ : ℝ}
    (hl_le : ∀ j : Fin m, l j ≤ lBar j)
    (hsep : ∀ j₁ j₂ : Fin m, j₁ < j₂ → lBar j₁ < l j₂)
    (hsub : ∀ t : ℝ, IsInPolySublevel p ε η C₀ t ↔ ∃ j : Fin m, t ∈ Set.Icc (l j) (lBar j))
    (r : Fin (m - 1)) :
    ∀ t ∈ Set.Ioo (lBar ⟨r.1, by omega⟩) (l ⟨r.1 + 1, by omega⟩),
      ¬ IsInPolySublevel p ε η C₀ t := by
  intro t ht hsub_t
  obtain ⟨j, hj⟩ := (hsub t).mp hsub_t
  rcases le_or_gt j.1 r.1 with hle | hgt
  · have hbar_le : lBar j ≤ lBar ⟨r.1, by omega⟩ := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact le_of_eq (congrArg lBar (Fin.ext heq))
      · exact (hsep j ⟨r.1, by omega⟩ (Fin.mk_lt_mk.mpr hlt)).le.trans (hl_le _)
    linarith [ht.1, hj.2]
  · have hl_ge : l ⟨r.1 + 1, by omega⟩ ≤ l j := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt
      · exact le_of_eq (congrArg l (Fin.ext heq))
      · exact (hl_le _).trans (hsep ⟨r.1 + 1, by omega⟩ j (Fin.mk_lt_mk.mpr hlt)).le
    linarith [ht.2, hj.1]

/-- Sharp component bound at constant threshold $\eta = 1$: if $\deg p \le k$ ($k \ge 1$) and the
$(\epsilon, 1, C_0)$-sublevel set of $p$ ($C_0 \ge 0$) is the union of $m$ strictly separated closed
intervals, then $m \le k$. -/
theorem sublevel_interval_count_le_natDegree_of_eta_eq_one {p : ℝ[X]} {k m : ℕ}
    (hk : 1 ≤ k) (hdeg : p.natDegree ≤ k) {l lBar : Fin m → ℝ} {ε C₀ : ℝ}
    (hC₀ : 0 ≤ C₀)
    (hl_le : ∀ j : Fin m, l j ≤ lBar j)
    (hsep : ∀ j₁ j₂ : Fin m, j₁ < j₂ → lBar j₁ < l j₂)
    (hsub : ∀ t : ℝ, IsInPolySublevel p ε 1 C₀ t ↔ ∃ j : Fin m, t ∈ Set.Icc (l j) (lBar j)) :
    m ≤ k := by
  by_cases hm1 : m ≤ 1
  · omega
  · have hR_nonneg : 0 ≤ C₀ * max ε 1 := mul_nonneg hC₀ (le_max_of_le_right zero_le_one)
    have hthresh : ∀ t : ℝ, polySublevelThreshold ε 1 C₀ t = C₀ * max ε 1 := fun t ↦ by
      simp [polySublevelThreshold_apply]
    have hgap_root : ∀ r : Fin (m - 1),
        ∃ c ∈ Set.Ioo (lBar ⟨r.1, by omega⟩) (l ⟨r.1 + 1, by omega⟩),
          p.derivative.eval c = 0 := by
      intro r
      let a := lBar ⟨r.1, by omega⟩
      let b := l ⟨r.1 + 1, by omega⟩
      have hab : a < b := hsep ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      have ha_sub : IsInPolySublevel p ε 1 C₀ a :=
        (hsub a).mpr ⟨⟨r.1, by omega⟩, hl_le _, le_rfl⟩
      have hb_sub : IsInPolySublevel p ε 1 C₀ b :=
        (hsub b).mpr ⟨⟨r.1 + 1, by omega⟩, le_rfl, hl_le _⟩
      have ha_le : |p.eval a| ≤ C₀ * max ε 1 := by
        simpa [hthresh] using ha_sub.2
      have hb_le : |p.eval b| ≤ C₀ * max ε 1 := by
        simpa [hthresh] using hb_sub.2
      have hgt : ∀ t ∈ Set.Ioo a b, C₀ * max ε 1 < |p.eval t| := by
        intro t ht
        by_contra hle
        push Not at hle
        have ht_sub : IsInPolySublevel p ε 1 C₀ t := by
          rw [isInPolySublevel_def, hthresh]
          exact ⟨ha_sub.1.trans ht.1.le, hle⟩
        exact not_isInPolySublevel_in_gap hl_le hsep hsub r t ht ht_sub
      have hcont : ContinuousOn (fun x ↦ p.eval x) (Set.Icc a b) :=
        fun x _ ↦ (p.hasDerivAt x).continuousAt.continuousWithinAt
      obtain ⟨c, hc_mem, hc_d⟩ := exists_interior_deriv_zero_of_gap hab hR_nonneg
        hcont ha_le hb_le hgt
      rw [(p.hasDerivAt c).deriv] at hc_d
      exact ⟨c, hc_mem, hc_d⟩
    choose c hc_mem hc_root using hgap_root
    have hc_mono : StrictMono c := by
      intro r₁ r₂ hr
      have h1 := (hc_mem r₁).2
      have h2 := (hc_mem r₂).1
      have hmid : l ⟨r₁.1 + 1, by omega⟩ ≤ lBar ⟨r₂.1, by omega⟩ := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with heq | hlt
        · have : (⟨r₁.1 + 1, by omega⟩ : Fin m) = ⟨r₂.1, by omega⟩ := Fin.ext heq
          rw [this]; exact hl_le _
        · exact (hl_le _).trans ((hsep ⟨r₁.1 + 1, by omega⟩ ⟨r₂.1, by omega⟩
            (Fin.mk_lt_mk.mpr hlt)).le.trans (hl_le _))
      linarith
    by_cases hpd0 : p.derivative = 0
    · have hp_deg0 : p.natDegree = 0 := by
        by_contra hne
        have hpos : 0 < p.natDegree := Nat.pos_of_ne_zero hne
        have hlead := Polynomial.coeff_derivative p (p.natDegree - 1)
        rw [hpd0, coeff_zero, Nat.sub_add_cancel hpos] at hlead
        have hcast : ((p.natDegree - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        have hlz : p.coeff p.natDegree = 0 := (mul_eq_zero.mp hlead.symm).resolve_right hcast
        exact Polynomial.leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hpos) hlz
      have hp_const : ∀ x : ℝ, p.eval x = p.coeff 0 := fun x ↦ by
        conv_lhs => rw [eq_C_of_natDegree_eq_zero hp_deg0]
        exact eval_C
      have ha_sub : IsInPolySublevel p ε 1 C₀ (lBar ⟨0, by omega⟩) :=
        (hsub _).mpr ⟨⟨0, by omega⟩, hl_le _, le_rfl⟩
      have hmid : (lBar ⟨0, by omega⟩ + l ⟨1, by omega⟩) / 2 ∈
          Set.Ioo (lBar ⟨0, by omega⟩) (l ⟨1, by omega⟩) := by
        have h01 := hsep ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
        exact ⟨by linarith, by linarith⟩
      have hnot := not_isInPolySublevel_in_gap hl_le hsep hsub ⟨0, by omega⟩ _ hmid
      apply absurd _ hnot
      rw [isInPolySublevel_def, hthresh, hp_const]
      refine ⟨ha_sub.1.trans hmid.1.le, ?_⟩
      have hev := ha_sub.2
      rw [hthresh, hp_const] at hev
      exact hev
    · have hcard := card_le_natDegree_of_strictly_separated_roots hpd0 hc_mono hc_root
      have hdeg_d : p.derivative.natDegree ≤ k - 1 :=
        (natDegree_derivative_le p).trans (Nat.sub_le_sub_right hdeg 1)
      omega

/-- Common extraction helper for `η ≤ 1` with `ε ≤ lBar_0^(1 - η)`: whenever `2 ≤ m`, the
auxiliary derivative polynomial `polySublevelAuxDerivPoly p η` is nonzero and admits a strictly
increasing family of `m - 1` strictly positive roots in the gaps. -/
private lemma exists_auxDerivPoly_pos_roots_of_sublevel {p : ℝ[X]} {m : ℕ}
    (hm2 : 2 ≤ m) {l lBar : Fin m → ℝ} {ε η C₀ : ℝ}
    (hη : η ≤ 1) (hC₀ : 0 ≤ C₀)
    (hbar0_pos : 0 < lBar ⟨0, by omega⟩) (hε_le : ε ≤ (lBar ⟨0, by omega⟩) ^ (1 - η))
    (hl_le : ∀ j : Fin m, l j ≤ lBar j)
    (hsep : ∀ j₁ j₂ : Fin m, j₁ < j₂ → lBar j₁ < l j₂)
    (hsub : ∀ t : ℝ, IsInPolySublevel p ε η C₀ t ↔ ∃ j : Fin m, t ∈ Set.Icc (l j) (lBar j)) :
    polySublevelAuxDerivPoly p η ≠ 0 ∧
      ∃ c : Fin (m - 1) → ℝ, StrictMono c ∧ (∀ r, 0 < c r) ∧
        ∀ r, (polySublevelAuxDerivPoly p η).eval (c r) = 0 := by
  have hm : 0 < m := by omega
  have hbar_ge : ∀ j : Fin m, lBar ⟨0, hm⟩ ≤ lBar j := by
    intro j
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
    · exact le_of_eq (congrArg lBar (Fin.ext hj0.symm))
    · exact (hsep ⟨0, hm⟩ j (Fin.mk_lt_mk.mpr hj_pos)).le.trans (hl_le j)
  have hgap_root : ∀ r : Fin (m - 1),
      ∃ c ∈ Set.Ioo (lBar ⟨r.1, by omega⟩) (l ⟨r.1 + 1, by omega⟩),
        (polySublevelAuxDerivPoly p η).eval c = 0 := by
    intro r
    have ha_ge : lBar ⟨0, hm⟩ ≤ lBar ⟨r.1, by omega⟩ := hbar_ge _
    have ha_pos : 0 < lBar ⟨r.1, by omega⟩ := lt_of_lt_of_le hbar0_pos ha_ge
    have hε_r : ε ≤ (lBar ⟨r.1, by omega⟩) ^ (1 - η) :=
      hε_le.trans (Real.rpow_le_rpow hbar0_pos.le ha_ge (sub_nonneg.mpr hη))
    exact exists_root_auxDerivPoly_in_gap ha_pos
      (hsep ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
      hη hC₀ hε_r
      ((hsub _).mpr ⟨⟨r.1, by omega⟩, hl_le _, le_rfl⟩)
      ((hsub _).mpr ⟨⟨r.1 + 1, by omega⟩, le_rfl, hl_le _⟩)
      (not_isInPolySublevel_in_gap hl_le hsep hsub r)
  choose c hc_mem hc_root using hgap_root
  have hc_pos : ∀ r : Fin (m - 1), 0 < c r := fun r ↦
    lt_of_lt_of_le hbar0_pos ((hbar_ge _).trans (hc_mem r).1.le)
  have hc_mono : StrictMono c := by
    intro r₁ r₂ hr
    have h1 := (hc_mem r₁).2
    have h2 := (hc_mem r₂).1
    have hmid : l ⟨r₁.1 + 1, by omega⟩ ≤ lBar ⟨r₂.1, by omega⟩ := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with heq | hlt
      · have : (⟨r₁.1 + 1, by omega⟩ : Fin m) = ⟨r₂.1, by omega⟩ := Fin.ext heq
        rw [this]; exact hl_le _
      · exact (hl_le _).trans ((hsep ⟨r₁.1 + 1, by omega⟩ ⟨r₂.1, by omega⟩
          (Fin.mk_lt_mk.mpr hlt)).le.trans (hl_le _))
    linarith
  have hq_ne : polySublevelAuxDerivPoly p η ≠ 0 := by
    intro hq0
    let a := lBar ⟨0, hm⟩
    let b := l ⟨1, by omega⟩
    have h01 : a < b := hsep ⟨0, hm⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
    let t := (a + b) / 2
    have ht_mem : t ∈ Set.Ioo a b := ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
    have ht_pos : 0 < t := hbar0_pos.trans ht_mem.1
    let g : ℝ → ℝ := fun x ↦ x ^ (η - 1) * p.eval x
    obtain ⟨ξ, _, hξ_slope⟩ := exists_hasDerivAt_eq_slope g
      (fun x ↦ x ^ (η - 2) * (polySublevelAuxDerivPoly p η).eval x) ht_mem.1
      (fun x hx ↦
        (hasDerivAt_rpow_mul_eval p η (lt_of_lt_of_le hbar0_pos hx.1)).continuousAt
          |>.continuousWithinAt)
      (fun x hx ↦ hasDerivAt_rpow_mul_eval p η (hbar0_pos.trans hx.1))
    rw [hq0, eval_zero, mul_zero] at hξ_slope
    have hgt_eq : g t = g a := by
      have hne : t - a ≠ 0 := sub_ne_zero.mpr ht_mem.1.ne'
      have hsub0 : g t - g a = 0 := (div_eq_zero_iff.mp hξ_slope.symm).resolve_right hne
      linarith
    have ha_sub : IsInPolySublevel p ε η C₀ a := (hsub a).mpr ⟨⟨0, hm⟩, hl_le _, le_rfl⟩
    have ha_le : |p.eval a| ≤ C₀ * a ^ (1 - η) := by
      have h := ha_sub.2
      rwa [polySublevelThreshold_apply, max_eq_right hε_le] at h
    have hpow_t : t ^ (η - 1) * t ^ (1 - η) = 1 := by
      rw [← Real.rpow_add ht_pos]; ring_nf; exact Real.rpow_zero t
    have hpow_a : a ^ (η - 1) * a ^ (1 - η) = 1 := by
      rw [← Real.rpow_add hbar0_pos]; ring_nf; exact Real.rpow_zero a
    have hga_le : |g a| ≤ C₀ := by
      dsimp only [g]
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hbar0_pos _)]
      calc a ^ (η - 1) * |p.eval a|
          ≤ a ^ (η - 1) * (C₀ * a ^ (1 - η)) :=
            mul_le_mul_of_nonneg_left ha_le (Real.rpow_pos_of_pos hbar0_pos _).le
        _ = C₀ * (a ^ (η - 1) * a ^ (1 - η)) := by ring
        _ = C₀ := by rw [hpow_a, mul_one]
    have hgt_le : t ^ (η - 1) * |p.eval t| ≤ C₀ := by
      have h1 : |g t| ≤ C₀ := hgt_eq ▸ hga_le
      dsimp only [g] at h1
      rwa [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)] at h1
    have ht_sub : IsInPolySublevel p ε η C₀ t := by
      rw [isInPolySublevel_iff,
        max_eq_right (hε_le.trans (Real.rpow_le_rpow hbar0_pos.le ht_mem.1.le
          (sub_nonneg.mpr hη)))]
      refine ⟨ht_pos.le, ?_⟩
      calc |p.eval t| = (t ^ (η - 1) * |p.eval t|) * t ^ (1 - η) := by
            rw [mul_right_comm, hpow_t, one_mul]
        _ ≤ C₀ * t ^ (1 - η) :=
            mul_le_mul_of_nonneg_right hgt_le (Real.rpow_pos_of_pos ht_pos _).le
    exact not_isInPolySublevel_in_gap hl_le hsep hsub ⟨0, by omega⟩ t ht_mem ht_sub
  exact ⟨hq_ne, c, hc_mono, hc_pos, hc_root⟩

/-- Sharp general component bound $m \le k + 1$ for $\eta \le 1$: if $\deg p \le k$, $C_0 \ge 0$,
$0 < \bar{l}_0$, $\epsilon \le \bar{l}_0^{1 - \eta}$, and the $(\epsilon, \eta, C_0)$-sublevel set
of $p$ is the union of $m > 0$ strictly separated closed intervals, then $m \le k + 1$. -/
theorem sublevel_interval_count_le_natDegree_add_one {p : ℝ[X]} {k m : ℕ}
    (hm : 0 < m) (hdeg : p.natDegree ≤ k) {l lBar : Fin m → ℝ} {ε η C₀ : ℝ}
    (hη : η ≤ 1) (hC₀ : 0 ≤ C₀)
    (hbar0_pos : 0 < lBar ⟨0, hm⟩) (hε_le : ε ≤ (lBar ⟨0, hm⟩) ^ (1 - η))
    (hl_le : ∀ j : Fin m, l j ≤ lBar j)
    (hsep : ∀ j₁ j₂ : Fin m, j₁ < j₂ → lBar j₁ < l j₂)
    (hsub : ∀ t : ℝ, IsInPolySublevel p ε η C₀ t ↔ ∃ j : Fin m, t ∈ Set.Icc (l j) (lBar j)) :
    m ≤ k + 1 := by
  by_cases hm1 : m ≤ 1
  · omega
  · obtain ⟨hq_ne, c, hc_mono, _, hc_root⟩ :=
      exists_auxDerivPoly_pos_roots_of_sublevel (by omega) hη hC₀ hbar0_pos hε_le hl_le hsep hsub
    have hcard := card_le_natDegree_of_strictly_separated_roots hq_ne hc_mono hc_root
    have hq_deg := (natDegree_polySublevelAuxDerivPoly_le p η).trans hdeg
    omega

/-- Sharp component bound $m \le k$ when $p(0) = 0$: if $\deg p \le k$ ($k > 0$), $p(0) = 0$,
$\eta \le 1$, $C_0 \ge 0$, $0 < \bar{l}_0$, $\epsilon \le \bar{l}_0^{1 - \eta}$, and the
$(\epsilon, \eta, C_0)$-sublevel set of $p$ is the union of $m > 0$ strictly separated closed
intervals, then $m \le k$. -/
theorem sublevel_interval_count_le_natDegree_of_eval_zero_eq_zero {p : ℝ[X]} {k m : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hdeg : p.natDegree ≤ k) {l lBar : Fin m → ℝ} {ε η C₀ : ℝ}
    (hη : η ≤ 1) (hC₀ : 0 ≤ C₀) (hp0 : p.eval 0 = 0)
    (hbar0_pos : 0 < lBar ⟨0, hm⟩) (hε_le : ε ≤ (lBar ⟨0, hm⟩) ^ (1 - η))
    (hl_le : ∀ j : Fin m, l j ≤ lBar j)
    (hsep : ∀ j₁ j₂ : Fin m, j₁ < j₂ → lBar j₁ < l j₂)
    (hsub : ∀ t : ℝ, IsInPolySublevel p ε η C₀ t ↔ ∃ j : Fin m, t ∈ Set.Icc (l j) (lBar j)) :
    m ≤ k := by
  by_cases hm1 : m ≤ 1
  · omega
  · obtain ⟨hq_ne, c, hc_mono, hc_pos, hc_root⟩ :=
      exists_auxDerivPoly_pos_roots_of_sublevel (by omega) hη hC₀ hbar0_pos hε_le hl_le hsep hsub
    let cExt : Fin ((m - 1) + 1) → ℝ := Fin.cases 0 c
    have hcExt_mono : StrictMono cExt := by
      intro r₁ r₂ hr
      induction r₁ using Fin.cases with
      | zero =>
        induction r₂ using Fin.cases with
        | zero => exact absurd hr (lt_irrefl _)
        | succ r₂' => simpa [cExt] using hc_pos r₂'
      | succ r₁' =>
        induction r₂ using Fin.cases with
        | zero => exact absurd hr (Fin.not_lt_zero _)
        | succ r₂' =>
          simpa [cExt] using hc_mono (Fin.succ_lt_succ_iff.mp hr)
    have hcExt_root : ∀ r : Fin ((m - 1) + 1),
        (polySublevelAuxDerivPoly p η).eval (cExt r) = 0 := by
      intro r
      induction r using Fin.cases with
      | zero => exact polySublevelAuxDerivPoly_eval_zero_of_eval_zero hp0 η
      | succ r' => exact hc_root r'
    have hcard := card_le_natDegree_of_strictly_separated_roots hq_ne hcExt_mono hcExt_root
    have hq_deg := (natDegree_polySublevelAuxDerivPoly_le p η).trans hdeg
    omega

/-- Elementary separation inequality $\frac{1}{20} < \frac{3 - \sqrt{5}}{10}$ separating the two
sublevel intervals of $p(t) = \frac{1}{5} + t$ at $\eta = \frac{1}{2}, \epsilon = \frac{1}{4},
C_0 = 1$. -/
theorem one_twentieth_lt_three_sub_sqrt_five_div_ten :
    (1 / 20 : ℝ) < (3 - Real.sqrt 5) / 10 := by
  have hsqrt : Real.sqrt 5 < 5 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Sharpness counterexample in degree $k = 1$: for $p(t) = \frac{1}{5} + t$ ($\deg p = 1$),
$\epsilon = \frac{1}{4}$, $\eta = \frac{1}{2}$, and $C_0 = 1$, the sublevel set
$\{t \ge 0 : |p(t)| \le \max(\frac{1}{4}, t^{1/2})\}$ is the disjoint union of $m = 2 = k + 1$
strictly separated closed intervals $[0, \frac{1}{20}]$ and
$[\frac{3 - \sqrt{5}}{10}, \frac{3 + \sqrt{5}}{10}]$. -/
theorem counterexample_sublevel_two_intervals_deg_one :
    let p : ℝ[X] := C (1 / 5 : ℝ) + X
    p.natDegree = 1 ∧
      (0 : ℝ) ≤ 1 / 20 ∧
      (1 / 20 : ℝ) < (3 - Real.sqrt 5) / 10 ∧
      (3 - Real.sqrt 5) / 10 ≤ (3 + Real.sqrt 5) / 10 ∧
      ∀ t : ℝ,
        IsInPolySublevel p (1 / 4) (1 / 2) 1 t ↔
          t ∈ Set.Icc (0 : ℝ) (1 / 20) ∨
            t ∈ Set.Icc ((3 - Real.sqrt 5) / 10) ((3 + Real.sqrt 5) / 10) := by
  intro p
  have hdeg : p.natDegree = 1 := by
    dsimp only [p]
    rw [add_comm]
    exact natDegree_X_add_C (1 / 5 : ℝ)
  have hsep := one_twentieth_lt_three_sub_sqrt_five_div_ten
  have hsqrt_nonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  refine ⟨hdeg, by norm_num, hsep, by linarith, fun t ↦ ?_⟩
  rw [isInPolySublevel_iff]
  have heval : p.eval t = 1 / 5 + t := by simp [p]
  have hexp : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [heval, hexp, one_mul]
  constructor
  · rintro ⟨ht0, hle⟩
    rw [abs_of_nonneg (by linarith), le_max_iff] at hle
    rcases hle with h1 | h2
    · left; exact ⟨ht0, by linarith⟩
    · right
      rw [← Real.sqrt_eq_rpow] at h2
      have hsq : (1 / 5 + t) ^ 2 ≤ t := by
        have h := mul_self_le_mul_self (by linarith) h2
        rw [Real.mul_self_sqrt ht0] at h
        linarith
      have hquad : (t - 3 / 10) ^ 2 ≤ (Real.sqrt 5 / 10) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        nlinarith
      have habs : |t - 3 / 10| ≤ Real.sqrt 5 / 10 :=
        abs_le_of_sq_le_sq hquad (by positivity)
      rw [abs_le] at habs
      exact ⟨by linarith, by linarith⟩
  · rintro (⟨ht0, ht_le⟩ | ⟨ht_lo, ht_hi⟩)
    · refine ⟨ht0, ?_⟩
      rw [abs_of_nonneg (by linarith), le_max_iff]
      left; linarith
    · have ht0 : 0 ≤ t := by linarith
      refine ⟨ht0, ?_⟩
      rw [abs_of_nonneg (by linarith), le_max_iff]
      right
      rw [← Real.sqrt_eq_rpow]
      have hquad : (1 / 5 + t) ^ 2 ≤ t := by
        have h1 : (t - 3 / 10) ^ 2 ≤ (Real.sqrt 5 / 10) ^ 2 := by
          have habs : |t - 3 / 10| ≤ Real.sqrt 5 / 10 := abs_le.mpr ⟨by linarith, by linarith⟩
          have h := mul_self_le_mul_self (abs_nonneg _) habs
          simpa [sq, sq_abs] using h
        rw [div_pow, Real.sq_sqrt (by norm_num)] at h1
        nlinarith
      exact (Real.le_sqrt (by linarith) ht0).mpr hquad

end ComponentCountBounds

section VandermondeAndLagrangeBounds

/-- Rescaled auxiliary function $F_p(\bar{l}_1, \eta, x) = \sum_{i=1}^{k} v_i
(\bar{l}_1 x)^{i - 1 + \eta}$ used in the weighted Vandermonde linear system for polynomial
coefficient bounds. -/
noncomputable def polyRescaledAuxFun (p : ℝ[X]) (k : ℕ) (lBar η x : ℝ) : ℝ :=
  ∑ i : Fin k, p.coeff (i.1 + 1) * (lBar * x) ^ ((i.1 : ℝ) + η)

/-- Definitional unfolding of `polyRescaledAuxFun`. -/
lemma polyRescaledAuxFun_def (p : ℝ[X]) (k : ℕ) (lBar η x : ℝ) :
    polyRescaledAuxFun p k lBar η x =
      ∑ i : Fin k, p.coeff (i.1 + 1) * (lBar * x) ^ ((i.1 : ℝ) + η) := by rfl

/-- Evaluation formula for `polyRescaledAuxFun`. -/
@[grind =]
lemma polyRescaledAuxFun_apply (p : ℝ[X]) (k : ℕ) (lBar η x : ℝ) :
    polyRescaledAuxFun p k lBar η x =
      ∑ i : Fin k, p.coeff (i.1 + 1) * (lBar * x) ^ ((i.1 : ℝ) + η) := by rfl

/-- The $k \times k$ weighted Vandermonde matrix $M_{r, i}(k, \eta) = ((r + 1) / k)^{i + \eta}$
for $0 \le r, i < k$. -/
noncomputable def weightedVandermondeMatrix (k : ℕ) (η : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun r i ↦ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) ^ ((i.1 : ℝ) + η)

/-- Definitional unfolding of `weightedVandermondeMatrix`. -/
lemma weightedVandermondeMatrix_def (k : ℕ) (η : ℝ) :
    weightedVandermondeMatrix k η =
      Matrix.of fun r i ↦ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) ^ ((i.1 : ℝ) + η) := by rfl

/-- Entry formula for `weightedVandermondeMatrix`. -/
@[grind =]
lemma weightedVandermondeMatrix_apply (k : ℕ) (η : ℝ) (r i : Fin k) :
    weightedVandermondeMatrix k η r i =
      (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) ^ ((i.1 : ℝ) + η) := by rfl

/-- Factorization of `weightedVandermondeMatrix k η` as a positive diagonal matrix times the
standard Vandermonde matrix on the nodes $x_r = (r + 1)/k$. -/
theorem weightedVandermondeMatrix_eq_diagonal_mul_vandermonde (k : ℕ) (η : ℝ) :
    weightedVandermondeMatrix k η =
      Matrix.diagonal (fun r : Fin k ↦ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) ^ η) *
        Matrix.vandermonde (fun r : Fin k ↦ ((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) := by
  ext r i
  simp only [weightedVandermondeMatrix_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ Fin.elim0 (h ▸ r))
  have hx_pos : 0 < ((r.1 + 1 : ℕ) : ℝ) / (k : ℝ) := by positivity
  rw [add_comm (i.1 : ℝ) η, Real.rpow_add hx_pos, Real.rpow_natCast]

/-- Strict positivity of the weighted Vandermonde determinant $\det M(k, \eta) > 0$ for every
$k \in \mathbb{N}$ and $\eta \in \mathbb{R}$. -/
theorem det_weightedVandermondeMatrix_pos (k : ℕ) (η : ℝ) :
    0 < (weightedVandermondeMatrix k η).det := by
  rw [weightedVandermondeMatrix_eq_diagonal_mul_vandermonde, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_vandermonde]
  refine mul_pos (Finset.prod_pos fun r _ ↦ ?_) (Finset.prod_pos fun r₁ _ ↦
    Finset.prod_pos fun r₂ hr₂ ↦ ?_)
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ Fin.elim0 (h ▸ r))
    exact Real.rpow_pos_of_pos (by positivity) η
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ Fin.elim0 (h ▸ r₁))
    have hlt_fin : r₁ < r₂ := Finset.mem_Ioi.mp hr₂
    have hlt : (r₁.1 : ℝ) < (r₂.1 : ℝ) := Nat.cast_lt.mpr hlt_fin
    have hdiv : ((r₁.1 + 1 : ℕ) : ℝ) / (k : ℝ) < ((r₂.1 + 1 : ℕ) : ℝ) / (k : ℝ) := by
      refine div_lt_div_of_pos_right ?_ hk_pos
      push_cast; linarith
    linarith

/-- Matrix-vector identity connecting `weightedVandermondeMatrix` to `polyRescaledAuxFun`:
$M(k, \eta) \cdot (v_{i+1} \bar{l}_1^{i + \eta})_i = (F_p(\bar{l}_1, \eta, (r + 1)/k))_r$
for any $\bar{l}_1 > 0$. -/
theorem weightedVandermondeMatrix_mulVec_eq_polyRescaledAuxFun (p : ℝ[X]) (k : ℕ)
    {lBar : ℝ} (hlBar : 0 < lBar) (η : ℝ) (r : Fin k) :
    (weightedVandermondeMatrix k η).mulVec
      (fun i : Fin k ↦ p.coeff (i.1 + 1) * lBar ^ ((i.1 : ℝ) + η)) r =
      polyRescaledAuxFun p k lBar η (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) := by
  simp only [Matrix.mulVec, dotProduct, weightedVandermondeMatrix_apply, polyRescaledAuxFun_apply]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ Fin.elim0 (h ▸ r))
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.mul_rpow hlBar.le (by positivity : (0 : ℝ) ≤ ((r.1 + 1 : ℕ) : ℝ) / (k : ℝ))]
  ring

/-- Equispaced Lagrange interpolation nodes $x_r = \frac{2}{3} + \frac{r}{3(k + 1)} \in
[\frac{2}{3}, 1]$ for $0 \le r \le k$. -/
noncomputable def lagrangeNode (k : ℕ) (r : Fin (k + 1)) : ℝ :=
  2 / 3 + (r.1 : ℝ) / (3 * ((k : ℝ) + 1))

/-- Definitional unfolding of `lagrangeNode`. -/
lemma lagrangeNode_def (k : ℕ) (r : Fin (k + 1)) :
    lagrangeNode k r = 2 / 3 + (r.1 : ℝ) / (3 * ((k : ℝ) + 1)) := by rfl

/-- Evaluation formula for `lagrangeNode`. -/
@[grind =]
lemma lagrangeNode_apply (k : ℕ) (r : Fin (k + 1)) :
    lagrangeNode k r = 2 / 3 + (r.1 : ℝ) / (3 * ((k : ℝ) + 1)) := by rfl

/-- The equispaced nodes `lagrangeNode k` are strictly increasing in their index. -/
lemma lagrangeNode_strictMono (k : ℕ) : StrictMono (lagrangeNode k) := by
  intro r₁ r₂ hr
  rw [lagrangeNode_apply, lagrangeNode_apply]
  have hden : (0 : ℝ) < 3 * ((k : ℝ) + 1) := by positivity
  have hlt : (r₁.1 : ℝ) < (r₂.1 : ℝ) := Nat.cast_lt.mpr hr
  linarith [div_lt_div_of_pos_right hlt hden]

/-- Every equispaced node `lagrangeNode k r` lies in the closed interval $[2/3, 1]$. -/
lemma lagrangeNode_mem_Icc (k : ℕ) (r : Fin (k + 1)) :
    lagrangeNode k r ∈ Set.Icc (2 / 3 : ℝ) 1 := by
  rw [lagrangeNode_apply, Set.mem_Icc]
  have hden : (0 : ℝ) < 3 * ((k : ℝ) + 1) := by positivity
  have hr_le : (r.1 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (Nat.le_of_lt r.2)
  refine ⟨by linarith [div_nonneg (Nat.cast_nonneg r.1) hden.le], ?_⟩
  have hdiv : (r.1 : ℝ) / (3 * ((k : ℝ) + 1)) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 3)]
    linarith
  linarith

/-- Explicit Lagrange coefficient bound constant
$C_1(k) = \sum_{i=0}^{k} \sum_{r=0}^{k} |(\ell_{k,r})_i|$, where $\ell_{k,r}$ are the Lagrange
basis polynomials on the nodes `lagrangeNode k` in $[\frac{2}{3}, 1]$. -/
noncomputable def lagrangeCoeffBoundConst (k : ℕ) : ℝ :=
  ∑ i : Fin (k + 1), ∑ r : Fin (k + 1),
    |(Lagrange.basis Finset.univ (lagrangeNode k) r).coeff i.1|

/-- Definitional unfolding of `lagrangeCoeffBoundConst`. -/
lemma lagrangeCoeffBoundConst_def (k : ℕ) :
    lagrangeCoeffBoundConst k =
      ∑ i : Fin (k + 1), ∑ r : Fin (k + 1),
        |(Lagrange.basis Finset.univ (lagrangeNode k) r).coeff i.1| := by rfl

/-- Evaluation formula for `lagrangeCoeffBoundConst`. -/
@[grind =]
lemma lagrangeCoeffBoundConst_apply (k : ℕ) :
    lagrangeCoeffBoundConst k =
      ∑ i : Fin (k + 1), ∑ r : Fin (k + 1),
        |(Lagrange.basis Finset.univ (lagrangeNode k) r).coeff i.1| := by rfl

/-- The Lagrange coefficient bound constant satisfies $1 \le C_1(k)$ for all $k \in \mathbb{N}$. -/
lemma one_le_lagrangeCoeffBoundConst (k : ℕ) : 1 ≤ lagrangeCoeffBoundConst k := by
  rw [lagrangeCoeffBoundConst_apply]
  have hsum : ∑ r : Fin (k + 1), Lagrange.basis Finset.univ (lagrangeNode k) r = 1 :=
    Lagrange.sum_basis (lagrangeNode_strictMono k).injective.injOn Finset.univ_nonempty
  have h0 : (1 : ℝ) ≤ ∑ r : Fin (k + 1),
      |(Lagrange.basis Finset.univ (lagrangeNode k) r).coeff 0| := by
    calc (1 : ℝ) = |(1 : ℝ[X]).coeff 0| := by simp
      _ = |(∑ r : Fin (k + 1), Lagrange.basis Finset.univ (lagrangeNode k) r).coeff 0| := by
          rw [hsum]
      _ = |∑ r : Fin (k + 1), (Lagrange.basis Finset.univ (lagrangeNode k) r).coeff 0| := by
          rw [finsetSum_coeff]
      _ ≤ ∑ r : Fin (k + 1), |(Lagrange.basis Finset.univ (lagrangeNode k) r).coeff 0| :=
          Finset.abs_sum_le_sum_abs _ _
  refine h0.trans ?_
  exact Finset.single_le_sum
    (f := fun i : Fin (k + 1) ↦
      ∑ r : Fin (k + 1), |(Lagrange.basis Finset.univ (lagrangeNode k) r).coeff i.1|)
    (fun i _ ↦ Finset.sum_nonneg fun r _ ↦ abs_nonneg _)
    (Finset.mem_univ (0 : Fin (k + 1)))

/-- Strict positivity $0 < C_1(k)$ of the Lagrange coefficient bound constant. -/
lemma lagrangeCoeffBoundConst_pos (k : ℕ) : 0 < lagrangeCoeffBoundConst k :=
  lt_of_lt_of_le zero_lt_one (one_le_lagrangeCoeffBoundConst k)

/-- Rescaled Lagrange coefficient bound on $[\frac{2}{3}\bar{l}, \bar{l}]$: if $\deg p \le k$,
$\bar{l} > 0$, $B \ge 0$, and $|p(t)| \le B$ for all $t \in [\frac{2}{3}\bar{l}, \bar{l}]$, then
$|p_i| \le C_1(k) \cdot B \cdot \bar{l}^{-i}$ for all $0 \le i \le k$. -/
theorem abs_coeff_le_of_eval_le_on_two_thirds_Icc {p : ℝ[X]} {k i : ℕ} {lBar B : ℝ}
    (hdeg : p.natDegree ≤ k) (hi : i ≤ k) (hlBar : 0 < lBar) (hB : 0 ≤ B)
    (heval : ∀ t ∈ Set.Icc (2 / 3 * lBar) lBar, |p.eval t| ≤ B) :
    |p.coeff i| ≤ lagrangeCoeffBoundConst k * B * lBar ^ (-(i : ℝ)) := by
  let q : ℝ[X] := p.comp (C lBar * X)
  have hq_deg : q.degree < (Finset.univ : Finset (Fin (k + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hnat : q.natDegree ≤ k := by
      calc q.natDegree ≤ p.natDegree * (C lBar * X).natDegree := natDegree_comp_le
        _ ≤ k * 1 := Nat.mul_le_mul hdeg (by
            refine (natDegree_mul_le).trans ?_
            simp)
        _ = k := mul_one k
    exact (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hnat)).trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self k))
  have hq_interp : q = Lagrange.interpolate Finset.univ (lagrangeNode k)
      (fun r ↦ q.eval (lagrangeNode k r)) :=
    Lagrange.eq_interpolate (lagrangeNode_strictMono k).injective.injOn hq_deg
  have hq_coeff : q.coeff i = p.coeff i * lBar ^ i := by
    dsimp only [q]
    have hq_eq : p.comp (C lBar * X) =
        ∑ j ∈ Finset.range (k + 1), C (p.coeff j * lBar ^ j) * X ^ j := by
      have hp_eq : p = ∑ j ∈ Finset.range (k + 1), C (p.coeff j) * X ^ j :=
        as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hdeg)
      conv_lhs => rw [hp_eq]
      rw [Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
    rw [hq_eq, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      exact ite_eq_right_iff.mpr fun hij ↦ absurd hij.symm hji
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) h
  have hq_eval_le : ∀ r : Fin (k + 1), |q.eval (lagrangeNode k r)| ≤ B := by
    intro r
    have hr := lagrangeNode_mem_Icc k r
    have hmem : lBar * lagrangeNode k r ∈ Set.Icc (2 / 3 * lBar) lBar :=
      ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
    have hq_ev : q.eval (lagrangeNode k r) = p.eval (lBar * lagrangeNode k r) := by
      simp [q, eval_comp]
    rw [hq_ev]
    exact heval _ hmem
  have hq_i_le : |q.coeff i| ≤ lagrangeCoeffBoundConst k * B := by
    rw [hq_interp, Lagrange.interpolate_apply, finsetSum_coeff]
    calc |∑ r : Fin (k + 1),
            (C (q.eval (lagrangeNode k r)) *
              Lagrange.basis Finset.univ (lagrangeNode k) r).coeff i|
        ≤ ∑ r : Fin (k + 1),
            |(C (q.eval (lagrangeNode k r)) *
              Lagrange.basis Finset.univ (lagrangeNode k) r).coeff i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r : Fin (k + 1),
            |q.eval (lagrangeNode k r)| *
              |(Lagrange.basis Finset.univ (lagrangeNode k) r).coeff i| := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [coeff_C_mul, abs_mul]
      _ ≤ ∑ r : Fin (k + 1),
            B * |(Lagrange.basis Finset.univ (lagrangeNode k) r).coeff i| :=
          Finset.sum_le_sum fun r _ ↦
            mul_le_mul_of_nonneg_right (hq_eval_le r) (abs_nonneg _)
      _ = (∑ r : Fin (k + 1), |(Lagrange.basis Finset.univ (lagrangeNode k) r).coeff i|) * B := by
          rw [← Finset.mul_sum, mul_comm]
      _ ≤ lagrangeCoeffBoundConst k * B := by
          refine mul_le_mul_of_nonneg_right ?_ hB
          rw [lagrangeCoeffBoundConst_apply]
          exact Finset.single_le_sum
            (f := fun j : Fin (k + 1) ↦
              ∑ r : Fin (k + 1), |(Lagrange.basis Finset.univ (lagrangeNode k) r).coeff j.1|)
            (fun j _ ↦ Finset.sum_nonneg fun r _ ↦ abs_nonneg _)
            (Finset.mem_univ (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (k + 1)))
  rw [hq_coeff, abs_mul, abs_of_pos (pow_pos hlBar i)] at hq_i_le
  have hrpow_inv : lBar ^ (-(i : ℝ)) = (lBar ^ i)⁻¹ := by
    rw [Real.rpow_neg hlBar.le, Real.rpow_natCast]
  rw [hrpow_inv]
  calc |p.coeff i| = (|p.coeff i| * lBar ^ i) * (lBar ^ i)⁻¹ := by
        rw [mul_inv_cancel_right₀ (pow_pos hlBar i).ne']
    _ ≤ (lagrangeCoeffBoundConst k * B) * (lBar ^ i)⁻¹ :=
        mul_le_mul_of_nonneg_right hq_i_le (inv_nonneg.mpr (pow_nonneg hlBar.le i))

/-- First-interval coefficient bound with general threshold: if $\deg p \le k$, $\eta \le 1$,
$C_0 \ge 0$, $\bar{l}_1 > 0$, and $[0, \bar{l}_1]$ lies in the $(\epsilon, \eta, C_0)$-sublevel set
of $p$, then $|p_i| \le C_1(k) C_0 \max(\epsilon, \bar{l}_1^{1 - \eta}) \bar{l}_1^{-i}$ for all
$0 \le i \le k$. -/
theorem abs_coeff_le_of_sublevel_first_interval {p : ℝ[X]} {k i : ℕ} {ε η C₀ lBar : ℝ}
    (hdeg : p.natDegree ≤ k) (hi : i ≤ k) (hη : η ≤ 1) (hC₀ : 0 ≤ C₀) (hlBar : 0 < lBar)
    (hsub : ∀ t ∈ Set.Icc 0 lBar, IsInPolySublevel p ε η C₀ t) :
    |p.coeff i| ≤
      lagrangeCoeffBoundConst k * (C₀ * max ε (lBar ^ (1 - η))) * lBar ^ (-(i : ℝ)) := by
  have hB : 0 ≤ C₀ * max ε (lBar ^ (1 - η)) :=
    polySublevelThreshold_nonneg hC₀ hlBar.le
  refine abs_coeff_le_of_eval_le_on_two_thirds_Icc hdeg hi hlBar hB fun t ht ↦ ?_
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have hmem : t ∈ Set.Icc 0 lBar := ⟨ht0, ht.2⟩
  exact (hsub t hmem).2.trans (polySublevelThreshold_mono hη hC₀ ht0 ht.2)

/-- First-interval power-law coefficient bound: if $\deg p \le k$, $\eta \le 1$, $C_0 \ge 0$,
$\bar{l}_1 > 0$, $\epsilon \le \bar{l}_1^{1 - \eta}$, and $[0, \bar{l}_1]$ lies in the
$(\epsilon, \eta, C_0)$-sublevel set of $p$, then
$|p_i| \le C_1(k) C_0 \bar{l}_1^{1 - i - \eta}$ for all $0 \le i \le k$. -/
theorem abs_coeff_le_rpow_of_sublevel_first_interval {p : ℝ[X]} {k i : ℕ} {ε η C₀ lBar : ℝ}
    (hdeg : p.natDegree ≤ k) (hi : i ≤ k) (hη : η ≤ 1) (hC₀ : 0 ≤ C₀) (hlBar : 0 < lBar)
    (hε_le : ε ≤ lBar ^ (1 - η))
    (hsub : ∀ t ∈ Set.Icc 0 lBar, IsInPolySublevel p ε η C₀ t) :
    |p.coeff i| ≤ lagrangeCoeffBoundConst k * C₀ * lBar ^ (1 - (i : ℝ) - η) := by
  have h := abs_coeff_le_of_sublevel_first_interval hdeg hi hη hC₀ hlBar hsub
  rw [max_eq_right hε_le] at h
  have hrpow : lBar ^ (1 - η) * lBar ^ (-(i : ℝ)) = lBar ^ (1 - (i : ℝ) - η) := by
    rw [← Real.rpow_add hlBar]
    congr 1; ring
  calc |p.coeff i|
      ≤ lagrangeCoeffBoundConst k * (C₀ * lBar ^ (1 - η)) * lBar ^ (-(i : ℝ)) := h
    _ = lagrangeCoeffBoundConst k * C₀ * (lBar ^ (1 - η) * lBar ^ (-(i : ℝ))) := by ring
    _ = lagrangeCoeffBoundConst k * C₀ * lBar ^ (1 - (i : ℝ) - η) := by rw [hrpow]

end VandermondeAndLagrangeBounds

section EffectiveGapMerging

/-- The iterated decay exponent $\xi(\rho, k) = (1 + \rho)^{-k}$ arising from merging $k$
consecutive sublevel intervals without $\rho$-effective gaps. -/
noncomputable def solovayPolyExponent (ρ : ℝ) (k : ℕ) : ℝ :=
  (1 + ρ) ^ (-(k : ℝ))

/-- Definitional unfolding of `solovayPolyExponent`. -/
lemma solovayPolyExponent_def (ρ : ℝ) (k : ℕ) :
    solovayPolyExponent ρ k = (1 + ρ) ^ (-(k : ℝ)) := by rfl

/-- Evaluation formula for `solovayPolyExponent`. -/
@[grind =]
lemma solovayPolyExponent_apply (ρ : ℝ) (k : ℕ) :
    solovayPolyExponent ρ k = (1 + ρ) ^ (-(k : ℝ)) := by rfl

/-- Strict positivity of `solovayPolyExponent ρ k` for $\rho \ge 0$. -/
lemma solovayPolyExponent_pos {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) :
    0 < solovayPolyExponent ρ k := by
  rw [solovayPolyExponent_apply]
  exact Real.rpow_pos_of_pos (by linarith) _

/-- Upper bound `solovayPolyExponent ρ k ≤ 1` for $\rho \ge 0$. -/
lemma solovayPolyExponent_le_one {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) :
    solovayPolyExponent ρ k ≤ 1 := by
  rw [solovayPolyExponent_apply]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg k))

/-- For $\rho > 0$ and $k \ge 1$, the Solovay polynomial exponent satisfies
$\xi(\rho, k) \in (0, 1)$. -/
theorem solovayPolyExponent_mem_Ioo {ρ : ℝ} {k : ℕ} (hρ : 0 < ρ) (hk : 1 ≤ k) :
    solovayPolyExponent ρ k ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨solovayPolyExponent_pos hρ.le k, ?_⟩
  rw [solovayPolyExponent_apply]
  have hk_neg : -(k : ℝ) < 0 := by
    have : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    linarith
  exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) hk_neg

/-- Antitonicity of `solovayPolyExponent ρ` in the step index $k$ for $\rho \ge 0$. -/
lemma solovayPolyExponent_anti_nat {ρ : ℝ} (hρ : 0 ≤ ρ) {j k : ℕ} (hjk : j ≤ k) :
    solovayPolyExponent ρ k ≤ solovayPolyExponent ρ j := by
  rw [solovayPolyExponent_apply, solovayPolyExponent_apply]
  refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
  have : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
  linarith

/-- As $\rho \to 0$, $\xi(\rho, k) = (1 + \rho)^{-k} \to 1$ for every $k \in \mathbb{N}$. -/
theorem tendsto_solovayPolyExponent_nhds_zero (k : ℕ) :
    Filter.Tendsto (fun ρ ↦ solovayPolyExponent ρ k) (nhds 0) (nhds 1) := by
  have hcont : ContinuousAt (fun ρ : ℝ ↦ (1 + ρ) ^ (-(k : ℝ))) 0 :=
    (ContinuousAt.rpow_const (continuousAt_const.add continuousAt_id)
      (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0)))
  have hval : ((1 : ℝ) + 0) ^ (-(k : ℝ)) = 1 := by simp
  rw [← hval]
  exact hcont.tendsto

/-- Explicit coefficient constant $C(k, j) = C_1(k) \cdot 3^{k j}$ for the $j$-step effective-gap
merging chain of a degree-$\le k$ polynomial. -/
noncomputable def solovayPolyCoeffConst (k j : ℕ) : ℝ :=
  lagrangeCoeffBoundConst k * (3 : ℝ) ^ (k * j)

/-- Definitional unfolding of `solovayPolyCoeffConst`. -/
lemma solovayPolyCoeffConst_def (k j : ℕ) :
    solovayPolyCoeffConst k j = lagrangeCoeffBoundConst k * (3 : ℝ) ^ (k * j) := by rfl

/-- Evaluation formula for `solovayPolyCoeffConst`. -/
@[grind =]
lemma solovayPolyCoeffConst_apply (k j : ℕ) :
    solovayPolyCoeffConst k j = lagrangeCoeffBoundConst k * (3 : ℝ) ^ (k * j) := by rfl

/-- Strict positivity $0 < C(k, j)$ of the Solovay coefficient constant. -/
lemma solovayPolyCoeffConst_pos (k j : ℕ) : 0 < solovayPolyCoeffConst k j := by
  rw [solovayPolyCoeffConst_apply]
  exact mul_pos (lagrangeCoeffBoundConst_pos k) (by positivity)

/-- Monotonicity of `solovayPolyCoeffConst k` in the second argument $j$. -/
lemma solovayPolyCoeffConst_mono_right (k : ℕ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    solovayPolyCoeffConst k j₁ ≤ solovayPolyCoeffConst k j₂ := by
  rw [solovayPolyCoeffConst_apply, solovayPolyCoeffConst_apply]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left k h))
    (lagrangeCoeffBoundConst_pos k).le

/-- Step-$j$ effective-gap merging induction: if $[l_0, \bar{l}_0], \ldots, [l_j, \bar{l}_j]$ are
ordered intervals in the $(\epsilon, \eta, C_0)$-sublevel set of $p$ ($\deg p \le k$) with
$l_0 = 0$, $\bar{l}_0 \ge 1$, $\epsilon \le 1$, and no $\rho$-effective gaps from zero between
consecutive steps, then for every $1 \le i \le k$,
$|p_i| \le C(k, j) C_0 \bar{l}_j^{\xi(\rho, j)(1 - i - \eta)}$. -/
theorem abs_coeff_le_rpow_of_no_effective_gaps_step {p : ℝ[X]} {k i j : ℕ}
    {l lBar : ℕ → ℝ} {ε η C₀ ρ : ℝ}
    (hdeg : p.natDegree ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k)
    (hη0 : 0 ≤ η) (hη : η ≤ 1) (hC₀ : 0 ≤ C₀) (hρ : 0 ≤ ρ) (hε : ε ≤ 1)
    (hl0 : l 0 = 0) (hbar0 : 1 ≤ lBar 0)
    (hle : ∀ s ≤ j, l s ≤ lBar s)
    (hord : ∀ s < j, lBar s ≤ l (s + 1))
    (hgap : ∀ s < j, HasNoEffectiveGapFromZero ρ (lBar s) (l (s + 1)) (lBar (s + 1)))
    (hsub : ∀ s ≤ j, ∀ t ∈ Set.Icc (l s) (lBar s), IsInPolySublevel p ε η C₀ t) :
    |p.coeff i| ≤
      solovayPolyCoeffConst k j * C₀ *
        (lBar j) ^ (solovayPolyExponent ρ j * (1 - (i : ℝ) - η)) := by
  have he_nonpos : 1 - (i : ℝ) - η ≤ 0 := by
    have : (1 : ℝ) ≤ i := Nat.one_le_cast.mpr hi1
    linarith
  have hneg_e_le : -(1 - (i : ℝ) - η) ≤ (k : ℝ) := by
    have : (i : ℝ) ≤ k := Nat.cast_le.mpr hik
    linarith
  have hbar_ge_one : ∀ s ≤ j, 1 ≤ lBar s := by
    intro s hs
    induction s with
    | zero => exact hbar0
    | succ s ih =>
      have hs_lt : s < j := Nat.lt_of_succ_le hs
      exact (ih hs_lt.le).trans ((hord s hs_lt).trans (hle (s + 1) hs))
  induction j with
  | zero =>
    have hε_rpow : ε ≤ (lBar 0) ^ (1 - η) :=
      hε.trans (Real.one_le_rpow hbar0 (sub_nonneg.mpr hη))
    have h0 := abs_coeff_le_rpow_of_sublevel_first_interval hdeg hik hη hC₀
      (lt_of_lt_of_le zero_lt_one hbar0) hε_rpow
      (fun t ht ↦ hsub 0 le_rfl t (hl0.symm ▸ ht))
    simpa [solovayPolyCoeffConst_apply, solovayPolyExponent_apply] using h0
  | succ s ih =>
    have hih := ih (fun r hr ↦ hle r (hr.trans (Nat.le_succ s)))
      (fun r hr ↦ hord r (hr.trans (Nat.lt_succ_self s)))
      (fun r hr ↦ hgap r (hr.trans (Nat.lt_succ_self s)))
      (fun r hr ↦ hsub r (hr.trans (Nat.le_succ s)))
      (fun r hr ↦ hbar_ge_one r (hr.trans (Nat.le_succ s)))
    have hbar_s : 1 ≤ lBar s := hbar_ge_one s (Nat.le_succ s)
    have hbar_s_pos : 0 < lBar s := lt_of_lt_of_le zero_lt_one hbar_s
    have hbar_s1 : 1 ≤ lBar (s + 1) := hbar_ge_one (s + 1) le_rfl
    have hbar_s1_pos : 0 < lBar (s + 1) := lt_of_lt_of_le zero_lt_one hbar_s1
    have hxi_step : solovayPolyExponent ρ (s + 1) * (1 + ρ) = solovayPolyExponent ρ s := by
      rw [solovayPolyExponent_apply, solovayPolyExponent_apply]
      conv_lhs => rhs; rw [← Real.rpow_one (1 + ρ)]
      rw [← Real.rpow_add (by linarith : (0 : ℝ) < 1 + ρ)]
      congr 1; push_cast; ring
    by_cases hspan : lBar (s + 1) ≤ 3 * (lBar s) ^ (1 + ρ)
    · have hxi_pos : 0 < solovayPolyExponent ρ (s + 1) := solovayPolyExponent_pos hρ (s + 1)
      have hxi_le1 : solovayPolyExponent ρ (s + 1) ≤ 1 := solovayPolyExponent_le_one hρ (s + 1)
      have hexp_nonpos : solovayPolyExponent ρ (s + 1) * (1 - (i : ℝ) - η) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hxi_pos.le he_nonpos
      have hrpow_le : (3 * (lBar s) ^ (1 + ρ)) ^
          (solovayPolyExponent ρ (s + 1) * (1 - (i : ℝ) - η)) ≤
          (lBar (s + 1)) ^ (solovayPolyExponent ρ (s + 1) * (1 - (i : ℝ) - η)) :=
        Real.rpow_le_rpow_of_nonpos hbar_s1_pos hspan hexp_nonpos
      have hsplit : (3 * (lBar s) ^ (1 + ρ)) ^
            (solovayPolyExponent ρ (s + 1) * (1 - (i : ℝ) - η)) =
          (3 : ℝ) ^ (solovayPolyExponent ρ (s + 1) * (1 - (i : ℝ) - η)) *
            (lBar s) ^ (solovayPolyExponent ρ s * (1 - (i : ℝ) - η)) := by
        rw [Real.mul_rpow (by norm_num) (Real.rpow_pos_of_pos hbar_s_pos _).le,
          ← Real.rpow_mul hbar_s_pos.le]
        congr 2
        rw [← mul_assoc, mul_comm (1 + ρ), hxi_step]
      have hthree : (3 : ℝ) ^ (-(k : ℝ)) ≤
          (3 : ℝ) ^ (solovayPolyExponent ρ (s + 1) * (1 - (i : ℝ) - η)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have h1 : solovayPolyExponent ρ (s + 1) * (-(1 - (i : ℝ) - η)) ≤ (k : ℝ) := by
          calc solovayPolyExponent ρ (s + 1) * (-(1 - (i : ℝ) - η))
              ≤ 1 * (k : ℝ) := mul_le_mul hxi_le1 hneg_e_le (by linarith) zero_le_one
            _ = (k : ℝ) := one_mul _
        linarith
      have hbar_cmp : (lBar s) ^ (solovayPolyExponent ρ s * (1 - (i : ℝ) - η)) ≤
          (3 : ℝ) ^ k * (lBar (s + 1)) ^ (solovayPolyExponent ρ (s + 1) * (1 - (i : ℝ) - η)) := by
        have h1 : (3 : ℝ) ^ (-(k : ℝ)) *
            (lBar s) ^ (solovayPolyExponent ρ s * (1 - (i : ℝ) - η)) ≤
            (lBar (s + 1)) ^ (solovayPolyExponent ρ (s + 1) * (1 - (i : ℝ) - η)) := by
          calc (3 : ℝ) ^ (-(k : ℝ)) *
                (lBar s) ^ (solovayPolyExponent ρ s * (1 - (i : ℝ) - η))
              ≤ (3 : ℝ) ^ (solovayPolyExponent ρ (s + 1) * (1 - (i : ℝ) - η)) *
                  (lBar s) ^ (solovayPolyExponent ρ s * (1 - (i : ℝ) - η)) :=
                mul_le_mul_of_nonneg_right hthree (Real.rpow_pos_of_pos hbar_s_pos _).le
            _ = (3 * (lBar s) ^ (1 + ρ)) ^
                  (solovayPolyExponent ρ (s + 1) * (1 - (i : ℝ) - η)) := hsplit.symm
            _ ≤ (lBar (s + 1)) ^
                  (solovayPolyExponent ρ (s + 1) * (1 - (i : ℝ) - η)) := hrpow_le
        have h3_mul : (3 : ℝ) ^ k * (3 : ℝ) ^ (-(k : ℝ)) = 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
        calc (lBar s) ^ (solovayPolyExponent ρ s * (1 - (i : ℝ) - η))
            = (3 : ℝ) ^ k * ((3 : ℝ) ^ (-(k : ℝ)) *
                (lBar s) ^ (solovayPolyExponent ρ s * (1 - (i : ℝ) - η))) := by
              rw [← mul_assoc, h3_mul, one_mul]
          _ ≤ (3 : ℝ) ^ k *
                (lBar (s + 1)) ^ (solovayPolyExponent ρ (s + 1) * (1 - (i : ℝ) - η)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
      have hconst_eq : solovayPolyCoeffConst k (s + 1) =
          solovayPolyCoeffConst k s * (3 : ℝ) ^ k := by
        rw [solovayPolyCoeffConst_apply, solovayPolyCoeffConst_apply, Nat.mul_succ, pow_add]
        ring
      calc |p.coeff i|
          ≤ solovayPolyCoeffConst k s * C₀ *
              (lBar s) ^ (solovayPolyExponent ρ s * (1 - (i : ℝ) - η)) := hih
        _ ≤ solovayPolyCoeffConst k s * C₀ *
              ((3 : ℝ) ^ k *
                (lBar (s + 1)) ^ (solovayPolyExponent ρ (s + 1) * (1 - (i : ℝ) - η))) :=
            mul_le_mul_of_nonneg_left hbar_cmp
              (mul_nonneg (solovayPolyCoeffConst_pos k s).le hC₀)
        _ = solovayPolyCoeffConst k (s + 1) * C₀ *
              (lBar (s + 1)) ^ (solovayPolyExponent ρ (s + 1) * (1 - (i : ℝ) - η)) := by
            rw [hconst_eq]; ring
    · push Not at hspan
      have hlen_gt : l (s + 1) - lBar s < lBar (s + 1) - l (s + 1) := by
        by_contra hle_len
        push Not at hle_len
        have h3 := bar_l_succ_le_three_mul_rpow_of_no_effective_gap hρ hbar_s
          (hle (s + 1) le_rfl) hle_len (hgap s (Nat.lt_succ_self s))
        linarith
      have hbar_le_rpow : lBar s ≤ (lBar s) ^ (1 + ρ) := by
        calc lBar s = (lBar s) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (lBar s) ^ (1 + ρ) := Real.rpow_le_rpow_of_exponent_le hbar_s (by linarith)
      have hε_rpow : ε ≤ (lBar (s + 1)) ^ (1 - η) :=
        hε.trans (Real.one_le_rpow hbar_s1 (sub_nonneg.mpr hη))
      have heval_le : ∀ t ∈ Set.Icc (2 / 3 * lBar (s + 1)) (lBar (s + 1)),
          |p.eval t| ≤ C₀ * (lBar (s + 1)) ^ (1 - η) := by
        intro t ht
        have ht_in : t ∈ Set.Icc (l (s + 1)) (lBar (s + 1)) := ⟨by linarith [ht.1], ht.2⟩
        have hsub_t := hsub (s + 1) le_rfl t ht_in
        have ht0 : 0 ≤ t := hsub_t.1
        have hmono := hsub_t.2.trans (polySublevelThreshold_mono (ε := ε) hη hC₀ ht0 ht.2)
        rwa [polySublevelThreshold_apply, max_eq_right hε_rpow] at hmono
      have hlag := abs_coeff_le_of_eval_le_on_two_thirds_Icc hdeg hik hbar_s1_pos
        (mul_nonneg hC₀ (Real.rpow_pos_of_pos hbar_s1_pos _).le) heval_le
      have hrpow_comb : (lBar (s + 1)) ^ (1 - η) * (lBar (s + 1)) ^ (-(i : ℝ)) =
          (lBar (s + 1)) ^ (1 - (i : ℝ) - η) := by
        rw [← Real.rpow_add hbar_s1_pos]; congr 1; ring
      have hxi_le1 : solovayPolyExponent ρ (s + 1) ≤ 1 := solovayPolyExponent_le_one hρ (s + 1)
      have hexp_le : 1 - (i : ℝ) - η ≤ solovayPolyExponent ρ (s + 1) * (1 - (i : ℝ) - η) := by
        nlinarith
      have hpow_le : (lBar (s + 1)) ^ (1 - (i : ℝ) - η) ≤
          (lBar (s + 1)) ^ (solovayPolyExponent ρ (s + 1) * (1 - (i : ℝ) - η)) :=
        Real.rpow_le_rpow_of_exponent_le hbar_s1 hexp_le
      have hconst_le : lagrangeCoeffBoundConst k ≤ solovayPolyCoeffConst k (s + 1) := by
        rw [solovayPolyCoeffConst_apply]
        exact le_mul_of_one_le_right (lagrangeCoeffBoundConst_pos k).le
          (one_le_pow₀ (by norm_num))
      calc |p.coeff i|
          ≤ lagrangeCoeffBoundConst k * (C₀ * (lBar (s + 1)) ^ (1 - η)) *
              (lBar (s + 1)) ^ (-(i : ℝ)) := hlag
        _ = lagrangeCoeffBoundConst k * C₀ * (lBar (s + 1)) ^ (1 - (i : ℝ) - η) := by
            rw [← hrpow_comb]; ring
        _ ≤ solovayPolyCoeffConst k (s + 1) * C₀ *
              (lBar (s + 1)) ^ (solovayPolyExponent ρ (s + 1) * (1 - (i : ℝ) - η)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hconst_le hC₀) hpow_le
              (Real.rpow_pos_of_pos hbar_s1_pos _).le
              (mul_nonneg (solovayPolyCoeffConst_pos k (s + 1)).le hC₀)

/-- Uniform effective-gap coefficient bound for $j \le k$: under the hypotheses of
`abs_coeff_le_rpow_of_no_effective_gaps_step` with $j \le k$, we obtain the uniform bound
$|p_i| \le C(k, k) C_0 \bar{l}_j^{\xi(\rho, k)(1 - i - \eta)}$ for every $1 \le i \le k$. -/
theorem abs_coeff_le_rpow_of_no_effective_gaps {p : ℝ[X]} {k i j : ℕ}
    {l lBar : ℕ → ℝ} {ε η C₀ ρ : ℝ}
    (hdeg : p.natDegree ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k) (hj : j ≤ k)
    (hη0 : 0 ≤ η) (hη : η ≤ 1) (hC₀ : 0 ≤ C₀) (hρ : 0 ≤ ρ) (hε : ε ≤ 1)
    (hl0 : l 0 = 0) (hbar0 : 1 ≤ lBar 0)
    (hle : ∀ s ≤ j, l s ≤ lBar s)
    (hord : ∀ s < j, lBar s ≤ l (s + 1))
    (hgap : ∀ s < j, HasNoEffectiveGapFromZero ρ (lBar s) (l (s + 1)) (lBar (s + 1)))
    (hsub : ∀ s ≤ j, ∀ t ∈ Set.Icc (l s) (lBar s), IsInPolySublevel p ε η C₀ t) :
    |p.coeff i| ≤
      solovayPolyCoeffConst k k * C₀ *
        (lBar j) ^ (solovayPolyExponent ρ k * (1 - (i : ℝ) - η)) := by
  have hstep := abs_coeff_le_rpow_of_no_effective_gaps_step hdeg hi1 hik hη0 hη hC₀ hρ hε
    hl0 hbar0 hle hord hgap hsub
  have hbar_j : 1 ≤ lBar j := by
    have hall : ∀ s ≤ j, 1 ≤ lBar s := by
      intro s hs
      induction s with
      | zero => exact hbar0
      | succ s ih =>
        have hs_lt : s < j := Nat.lt_of_succ_le hs
        exact (ih hs_lt.le).trans ((hord s hs_lt).trans (hle (s + 1) hs))
    exact hall j le_rfl
  have he_nonpos : 1 - (i : ℝ) - η ≤ 0 := by
    have : (1 : ℝ) ≤ i := Nat.one_le_cast.mpr hi1
    linarith
  have hxi_le : solovayPolyExponent ρ k ≤ solovayPolyExponent ρ j :=
    solovayPolyExponent_anti_nat hρ hj
  have hexp_le : solovayPolyExponent ρ j * (1 - (i : ℝ) - η) ≤
      solovayPolyExponent ρ k * (1 - (i : ℝ) - η) :=
    mul_le_mul_of_nonpos_right hxi_le he_nonpos
  have hpow_le : (lBar j) ^ (solovayPolyExponent ρ j * (1 - (i : ℝ) - η)) ≤
      (lBar j) ^ (solovayPolyExponent ρ k * (1 - (i : ℝ) - η)) :=
    Real.rpow_le_rpow_of_exponent_le hbar_j hexp_le
  have hconst_le := solovayPolyCoeffConst_mono_right k hj
  exact hstep.trans (mul_le_mul (mul_le_mul_of_nonneg_right hconst_le hC₀) hpow_le
    (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hbar_j) _).le
    (mul_nonneg (solovayPolyCoeffConst_pos k k).le hC₀))

end EffectiveGapMerging

end PaperLib.Dynamics
