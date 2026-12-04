module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Pathwise Picard ODE Solver and Carathéodory Adaptedness

This module establishes the deterministic and filtration-adapted pathwise Picard ODE solver used
to construct closed-loop Cole–Hopf feedback controls on finite time intervals `[a, b]`:

1. **Deterministic Picard iteration** (`PaperLib.picardIter`, `PaperLib.picardSol`,
   `PaperLib.tendsto_picardIter`, `PaperLib.picardSol_zero`, `PaperLib.picardSol_lipschitz`,
   `PaperLib.continuousOn_picardSol`, `PaperLib.picardSol_eq_integral`): given a uniformly bounded
   (`≤ K`), globally Lipschitz (`L`) vector field $F(r, x)$ continuous in $r \in [a, b]$, Picard
   iteration converges uniformly to a $K$-Lipschitz solution
   $z(s) = \int_a^s F(r, z(r))\,\mathrm{d}r$.
2. **Carathéodory and Riemann-sum measurability** (`PaperLib.measurable_caratheodory_of_lipschitz`,
   `PaperLib.tendsto_riemannSum_intervalIntegral`,
   `PaperLib.measurable_intervalIntegral_of_continuousOn`) and **adaptedness of `picardSol`**
   (`PaperLib.measurable_picardSol`).

## Main definitions

* `PaperLib.picardIter`, `PaperLib.picardSol`

## Main results

* `PaperLib.continuousOn_comp_lipschitz`
* `PaperLib.tendsto_picardIter`, `PaperLib.picardSol_zero`, `PaperLib.picardSol_lipschitz`
* `PaperLib.continuousOn_picardSol`, `PaperLib.picardSol_eq_integral`
* `PaperLib.measurable_caratheodory_of_lipschitz`
* `PaperLib.tendsto_riemannSum_intervalIntegral`
* `PaperLib.measurable_intervalIntegral_of_continuousOn`
* `PaperLib.measurable_picardSol`

## References

* M. Boué and P. Dupuis, *A variational representation for certain functionals of Brownian motion*,
  Ann. Probab. **26** (1998), no. 4, 1641–1659, doi:10.1214/aop/1022855876.
* A. Budhiraja and P. Dupuis, *A variational representation for positive functionals of infinite
  dimensional Brownian motion*, Probab. Math. Statist. **20** (2000), no. 1, 39–61.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace PaperLib

/-! ### 1. Deterministic Pathwise Picard ODE Solver on `[a, b]` -/

/-- `p`-th Picard iterate for the integral equation `z(s) = ∫_a^s F(r, z(r)) dr`. -/
noncomputable def picardIter {m : ℕ} (a : ℝ) (F : ℝ → (Fin m → ℝ) → (Fin m → ℝ)) :
    ℕ → ℝ → (Fin m → ℝ)
  | 0, _, _ => 0
  | p + 1, s, k => ∫ r in a..s, F r (picardIter a F p r) k

/-- Pathwise Picard ODE solution defined as the coordinatewise limit of `picardIter`. -/
noncomputable def picardSol {m : ℕ} (a : ℝ) (F : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (s : ℝ) (k : Fin m) : ℝ :=
  limUnder atTop (fun p ↦ picardIter a F p s k)

lemma picardIter_zero {m : ℕ} (a : ℝ) (F : ℝ → (Fin m → ℝ) → (Fin m → ℝ)) (s : ℝ) (k : Fin m) :
    picardIter a F 0 s k = 0 := by rfl

lemma picardIter_succ {m : ℕ} (a : ℝ) (F : ℝ → (Fin m → ℝ) → (Fin m → ℝ)) (p : ℕ)
    (s : ℝ) (k : Fin m) :
    picardIter a F (p + 1) s k = ∫ r in a..s, F r (picardIter a F p r) k := by rfl

lemma picardSol_def {m : ℕ} (a : ℝ) (F : ℝ → (Fin m → ℝ) → (Fin m → ℝ)) (s : ℝ) (k : Fin m) :
    picardSol a F s k = limUnder atTop (fun p ↦ picardIter a F p s k) := by rfl

/-- Composition `r ↦ F r (z r)` is continuous on `[a, b]` when `F` is continuous in `r` and
uniformly `L`-Lipschitz in `x`, and `z` is continuous on `[a, b]`. -/
theorem continuousOn_comp_lipschitz {m : ℕ} {a b L : ℝ} (hL : 0 ≤ L)
    {F : ℝ → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF_cont : ∀ x, ContinuousOn (fun r ↦ F r x) (Set.Icc a b))
    (hF_lip : ∀ r ∈ Set.Icc a b, ∀ x y k, |F r x k - F r y k| ≤ L * ∑ i : Fin m, |x i - y i|)
    {z : ℝ → (Fin m → ℝ)} (hz : ContinuousOn z (Set.Icc a b)) :
    ContinuousOn (fun r ↦ F r (z r)) (Set.Icc a b) := by
  rw [continuousOn_pi]
  intro k
  rw [Metric.continuousOn_iff]
  intro r₀ hr₀ ε hε
  have h1 := (Metric.continuousOn_iff.mp ((continuousOn_pi.mp (hF_cont (z r₀))) k))
    r₀ hr₀ (ε / 2) (half_pos hε)
  obtain ⟨δ₁, hδ₁, hF₁⟩ := h1
  have h2 (i : Fin m) := (Metric.continuousOn_iff.mp ((continuousOn_pi.mp hz) i))
    r₀ hr₀ (ε / (2 * ((m : ℝ) * L + 1))) (by positivity)
  choose δz hδz_pos hδz_bd using h2
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨k, Finset.mem_univ k⟩
  let δ : ℝ := min δ₁ (Finset.univ.inf' hne δz)
  have hδ_pos : 0 < δ := by
    refine lt_min hδ₁ ?_
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hδz_pos i
  refine ⟨δ, hδ_pos, fun r hr hdist ↦ ?_⟩
  rw [Real.dist_eq]
  have hpart1 : |F r (z r) k - F r (z r₀) k| ≤ ε / 2 := by
    calc |F r (z r) k - F r (z r₀) k|
        ≤ L * ∑ i : Fin m, |z r i - z r₀ i| := hF_lip r hr (z r) (z r₀) k
      _ ≤ L * ∑ _i : Fin m, (ε / (2 * ((m : ℝ) * L + 1))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hL
          have hdi : dist r r₀ < δz i :=
            hdist.trans_le ((min_le_right _ _).trans (Finset.inf'_le δz (Finset.mem_univ i)))
          exact (Real.dist_eq _ _ ▸ hδz_bd i r hr hdi).le
      _ = ((m : ℝ) * L) / ((m : ℝ) * L + 1) * (ε / 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [show (m : ℝ) * L + 1 ≠ 0 by positivity]
      _ ≤ 1 * (ε / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (half_pos hε).le
          rw [div_le_one (by positivity)]
          linarith
      _ = ε / 2 := one_mul _
  have hpart2 : |F r (z r₀) k - F r₀ (z r₀) k| < ε / 2 := by
    have hd1 : dist r r₀ < δ₁ := hdist.trans_le (min_le_left _ _)
    simpa only [Real.dist_eq] using hF₁ r hr hd1
  calc |F r (z r) k - F r₀ (z r₀) k|
      = |(F r (z r) k - F r (z r₀) k) + (F r (z r₀) k - F r₀ (z r₀) k)| := by ring_nf
    _ ≤ |F r (z r) k - F r (z r₀) k| + |F r (z r₀) k - F r₀ (z r₀) k| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hpart1 hpart2
    _ = ε := add_halves ε

private lemma continuousOn_and_lip_picardIter {m : ℕ} {a b K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    {F : ℝ → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF_cont : ∀ x, ContinuousOn (fun r ↦ F r x) (Set.Icc a b))
    (hF_bdd : ∀ r ∈ Set.Icc a b, ∀ x k, |F r x k| ≤ K)
    (hF_lip : ∀ r ∈ Set.Icc a b, ∀ x y k, |F r x k - F r y k| ≤ L * ∑ i : Fin m, |x i - y i|) :
    ∀ p : ℕ, ContinuousOn (picardIter a F p) (Set.Icc a b) ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ k : Fin m,
        |picardIter a F p s k - picardIter a F p t k| ≤ K * |s - t| := by
  intro p
  induction p with
  | zero =>
    refine ⟨continuousOn_const, fun s _ t _ k ↦ ?_⟩
    simp only [picardIter_zero, sub_self, abs_zero]
    positivity
  | succ p ih =>
    have hcomp : ContinuousOn (fun r ↦ F r (picardIter a F p r)) (Set.Icc a b) :=
      continuousOn_comp_lipschitz hL hF_cont hF_lip ih.1
    have hint (u v : ℝ) (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) (k : Fin m) :
        IntervalIntegrable (fun r ↦ F r (picardIter a F p r) k) volume u v :=
      ((continuousOn_pi.mp hcomp k).mono (Set.uIcc_subset_Icc hu hv)).intervalIntegrable
    have hlip : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ k : Fin m,
        |picardIter a F (p + 1) s k - picardIter a F (p + 1) t k| ≤ K * |s - t| := by
      intro s hs t ht k
      have ha : a ∈ Set.Icc a b := ⟨le_rfl, hs.1.trans hs.2⟩
      have hsub_eq : picardIter a F (p + 1) s k - picardIter a F (p + 1) t k =
          ∫ r in t..s, F r (picardIter a F p r) k := by
        rw [picardIter_succ, picardIter_succ, sub_eq_add_neg,
          ← intervalIntegral.integral_symm a t, add_comm,
          intervalIntegral.integral_add_adjacent_intervals (hint t a ht ha k) (hint a s ha hs k)]
      rw [hsub_eq]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := K)
        (f := fun r ↦ F r (picardIter a F p r) k) (a := t) (b := s) fun r hr ↦ by
          have hrI : r ∈ Set.Icc a b :=
            Set.uIcc_subset_Icc ht hs (Set.Ioc_subset_Icc_self hr)
          simpa only [Real.norm_eq_abs] using hF_bdd r hrI (picardIter a F p r) k
      simpa only [Real.norm_eq_abs, mul_comm K] using hbd
    refine ⟨?_, hlip⟩
    rw [continuousOn_pi]
    intro k
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    refine ⟨ε / (K + 1), by positivity, fun t ht hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    calc |picardIter a F (p + 1) t k - picardIter a F (p + 1) s k|
        ≤ K * |t - s| := hlip t ht s hs k
      _ ≤ (K + 1) * |t - s| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma picardIter_sub_bound {m : ℕ} {a b K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    {F : ℝ → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF_cont : ∀ x, ContinuousOn (fun r ↦ F r x) (Set.Icc a b))
    (hF_bdd : ∀ r ∈ Set.Icc a b, ∀ x k, |F r x k| ≤ K)
    (hF_lip : ∀ r ∈ Set.Icc a b, ∀ x y k, |F r x k - F r y k| ≤ L * ∑ i : Fin m, |x i - y i|) :
    ∀ p : ℕ, ∀ s ∈ Set.Icc a b, ∀ k : Fin m,
      |picardIter a F (p + 1) s k - picardIter a F p s k| ≤
        K * ((m : ℝ) * L) ^ p * (s - a) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ) := by
  have hci := continuousOn_and_lip_picardIter hK hL hF_cont hF_bdd hF_lip
  intro p
  induction p with
  | zero =>
    intro s hs k
    rw [picardIter_succ, picardIter_zero, sub_zero, pow_zero, mul_one, pow_one,
      Nat.factorial_one, Nat.cast_one, div_one]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := K)
      (f := fun r ↦ F r (picardIter a F 0 r) k) (a := a) (b := s) fun r hr ↦ by
        have hrI : r ∈ Set.Icc a b :=
          Set.uIcc_subset_Icc ⟨le_rfl, hs.1.trans hs.2⟩ hs (Set.Ioc_subset_Icc_self hr)
        simpa only [Real.norm_eq_abs] using hF_bdd r hrI _ k
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)] at hbd
    linarith
  | succ p ih =>
    intro s hs k
    have ha : a ∈ Set.Icc a b := ⟨le_rfl, hs.1.trans hs.2⟩
    have hcomp1 : ContinuousOn (fun r ↦ F r (picardIter a F (p + 1) r) k) (Set.Icc a b) :=
      continuousOn_pi.mp (continuousOn_comp_lipschitz hL hF_cont hF_lip (hci (p + 1)).1) k
    have hcomp0 : ContinuousOn (fun r ↦ F r (picardIter a F p r) k) (Set.Icc a b) :=
      continuousOn_pi.mp (continuousOn_comp_lipschitz hL hF_cont hF_lip (hci p).1) k
    have hi1 : IntervalIntegrable (fun r ↦ F r (picardIter a F (p + 1) r) k) volume a s :=
      (hcomp1.mono (Set.uIcc_subset_Icc ha hs)).intervalIntegrable
    have hi0 : IntervalIntegrable (fun r ↦ F r (picardIter a F p r) k) volume a s :=
      (hcomp0.mono (Set.uIcc_subset_Icc ha hs)).intervalIntegrable
    rw [picardIter_succ, picardIter_succ, ← intervalIntegral.integral_sub hi1 hi0]
    let c : ℝ := (m : ℝ) * L * (K * ((m : ℝ) * L) ^ p / (Nat.factorial (p + 1) : ℝ))
    have hdom_int : IntervalIntegrable (fun r : ℝ ↦ c * (r - a) ^ (p + 1)) volume a s :=
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow (p + 1))).intervalIntegrable
        a s)
    have hle := intervalIntegral.norm_integral_le_of_norm_le hs.1
      (g := fun r ↦ c * (r - a) ^ (p + 1))
      (Filter.Eventually.of_forall fun r hr ↦ by
        have hrI : r ∈ Set.Icc a b := ⟨hr.1.le, hr.2.trans hs.2⟩
        rw [Real.norm_eq_abs]
        calc |F r (picardIter a F (p + 1) r) k - F r (picardIter a F p r) k|
            ≤ L * ∑ i : Fin m, |picardIter a F (p + 1) r i - picardIter a F p r i| :=
              hF_lip r hrI _ _ k
          _ ≤ L * ∑ _i : Fin m,
                (K * ((m : ℝ) * L) ^ p * (r - a) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ih r hrI i) hL
          _ = c * (r - a) ^ (p + 1) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, c]
              ring) hdom_int
    have hint_pow : ∫ r in a..s, c * (r - a) ^ (p + 1) =
        c * ((s - a) ^ (p + 2) / ((p + 2 : ℕ) : ℝ)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (p + 1)) a,
        sub_self, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
      push_cast
      ring
    rw [Real.norm_eq_abs, hint_pow] at hle
    calc |∫ r in a..s, (F r (picardIter a F (p + 1) r) k - F r (picardIter a F p r) k)|
        ≤ c * ((s - a) ^ (p + 2) / ((p + 2 : ℕ) : ℝ)) := hle
      _ = K * ((m : ℝ) * L) ^ (p + 1) * (s - a) ^ (p + 2) / (Nat.factorial (p + 2) : ℝ) := by
          dsimp only [c]
          rw [Nat.factorial_succ (p + 1), Nat.cast_mul, pow_succ]
          have hfac : (Nat.factorial (p + 1) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hp2 : ((p + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hfac, hp2]
          ring

/-- Uniform convergence of Picard iterates on `[a, b]` with explicit exponential tail bound. -/
theorem tendsto_picardIter {m : ℕ} {a b K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    {F : ℝ → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF_cont : ∀ x, ContinuousOn (fun r ↦ F r x) (Set.Icc a b))
    (hF_bdd : ∀ r ∈ Set.Icc a b, ∀ x k, |F r x k| ≤ K)
    (hF_lip : ∀ r ∈ Set.Icc a b, ∀ x y k, |F r x k - F r y k| ≤ L * ∑ i : Fin m, |x i - y i|)
    {s : ℝ} (hs : s ∈ Set.Icc a b) (k : Fin m) :
    Tendsto (fun p ↦ picardIter a F p s k) atTop (𝓝 (picardSol a F s k)) := by
  have hab : 0 ≤ b - a := sub_nonneg.mpr (hs.1.trans hs.2)
  let M : ℝ := (m : ℝ) * L + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  let u : ℕ → ℝ := fun p ↦ K * (b - a) * (M * (b - a)) ^ p / (Nat.factorial p : ℝ)
  have hu_sum : Summable u := by
    have h1 := (Real.summable_pow_div_factorial (M * (b - a))).mul_left (K * (b - a))
    refine h1.congr fun p ↦ ?_
    dsimp only [u]; ring
  have hdist (p : ℕ) : dist (picardIter a F p s k) (picardIter a F (p + 1) s k) ≤ u p := by
    rw [Real.dist_eq, abs_sub_comm]
    have hbd := picardIter_sub_bound hK hL hF_cont hF_bdd hF_lip p s hs k
    have hsa : s - a ≤ b - a := sub_le_sub_right hs.2 a
    have hsa_nn : 0 ≤ s - a := sub_nonneg.mpr hs.1
    have hml : (m : ℝ) * L ≤ M := by dsimp only [M]; linarith
    have hfac_le : (Nat.factorial p : ℝ) ≤ (Nat.factorial (p + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ p)
    calc |picardIter a F (p + 1) s k - picardIter a F p s k|
        ≤ K * ((m : ℝ) * L) ^ p * (s - a) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ) := hbd
      _ ≤ K * M ^ p * (b - a) ^ (p + 1) / (Nat.factorial p : ℝ) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) hfac_le
          refine mul_le_mul (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hml p) hK)
            (pow_le_pow_left₀ hsa_nn hsa (p + 1)) (by positivity) (by positivity)
      _ = u p := by dsimp only [u]; rw [pow_succ, mul_pow]; ring
  exact (cauchySeq_of_summable_dist
    (hu_sum.of_nonneg_of_le (fun _ ↦ dist_nonneg) hdist)).tendsto_limUnder

/-- `picardSol a F a k = 0`. -/
theorem picardSol_zero {m : ℕ} {a b K L : ℝ} (hab : a ≤ b) (hK : 0 ≤ K) (hL : 0 ≤ L)
    {F : ℝ → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF_cont : ∀ x, ContinuousOn (fun r ↦ F r x) (Set.Icc a b))
    (hF_bdd : ∀ r ∈ Set.Icc a b, ∀ x k, |F r x k| ≤ K)
    (hF_lip : ∀ r ∈ Set.Icc a b, ∀ x y k, |F r x k - F r y k| ≤ L * ∑ i : Fin m, |x i - y i|)
    (k : Fin m) :
    picardSol a F a k = 0 := by
  have ht := tendsto_picardIter hK hL hF_cont hF_bdd hF_lip (Set.left_mem_Icc.mpr hab) k
  have hzero : (fun p ↦ picardIter a F p a k) = fun _ ↦ 0 := by
    ext p; cases p with
    | zero => rfl
    | succ p => simp [picardIter_succ]
  rw [hzero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- `picardSol` is `K`-Lipschitz on `[a, b]` (hence continuous). -/
theorem picardSol_lipschitz {m : ℕ} {a b K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    {F : ℝ → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF_cont : ∀ x, ContinuousOn (fun r ↦ F r x) (Set.Icc a b))
    (hF_bdd : ∀ r ∈ Set.Icc a b, ∀ x k, |F r x k| ≤ K)
    (hF_lip : ∀ r ∈ Set.Icc a b, ∀ x y k, |F r x k - F r y k| ≤ L * ∑ i : Fin m, |x i - y i|)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (k : Fin m) :
    |picardSol a F s k - picardSol a F t k| ≤ K * |s - t| := by
  have hts := tendsto_picardIter hK hL hF_cont hF_bdd hF_lip hs k
  have htt := tendsto_picardIter hK hL hF_cont hF_bdd hF_lip ht k
  have hlip := continuousOn_and_lip_picardIter hK hL hF_cont hF_bdd hF_lip
  exact le_of_tendsto ((hts.sub htt).abs) (.of_forall fun p ↦ (hlip p).2 s hs t ht k)

/-- `picardSol` is continuous on `[a, b]`. -/
theorem continuousOn_picardSol {m : ℕ} {a b K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    {F : ℝ → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF_cont : ∀ x, ContinuousOn (fun r ↦ F r x) (Set.Icc a b))
    (hF_bdd : ∀ r ∈ Set.Icc a b, ∀ x k, |F r x k| ≤ K)
    (hF_lip : ∀ r ∈ Set.Icc a b, ∀ x y k, |F r x k - F r y k| ≤ L * ∑ i : Fin m, |x i - y i|) :
    ContinuousOn (picardSol a F) (Set.Icc a b) := by
  rw [continuousOn_pi]
  intro k
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  refine ⟨ε / (K + 1), by positivity, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |picardSol a F t k - picardSol a F s k|
      ≤ K * |t - s| := picardSol_lipschitz hK hL hF_cont hF_bdd hF_lip ht hs k
    _ ≤ (K + 1) * |t - s| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- `picardSol` satisfies the integral equation `z(s) = ∫_a^s F(r, z(r)) dr` on `[a, b]`. -/
theorem picardSol_eq_integral {m : ℕ} {a b K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    {F : ℝ → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF_cont : ∀ x, ContinuousOn (fun r ↦ F r x) (Set.Icc a b))
    (hF_bdd : ∀ r ∈ Set.Icc a b, ∀ x k, |F r x k| ≤ K)
    (hF_lip : ∀ r ∈ Set.Icc a b, ∀ x y k, |F r x k - F r y k| ≤ L * ∑ i : Fin m, |x i - y i|)
    {s : ℝ} (hs : s ∈ Set.Icc a b) (k : Fin m) :
    picardSol a F s k = ∫ r in a..s, F r (picardSol a F r) k := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hs.1.trans hs.2⟩
  have hab : 0 ≤ b - a := sub_nonneg.mpr (hs.1.trans hs.2)
  have hsol_c := continuousOn_picardSol hK hL hF_cont hF_bdd hF_lip
  have hci := continuousOn_and_lip_picardIter hK hL hF_cont hF_bdd hF_lip
  have hcomp_sol : ContinuousOn (fun r ↦ F r (picardSol a F r) k) (Set.Icc a b) :=
    continuousOn_pi.mp (continuousOn_comp_lipschitz hL hF_cont hF_lip hsol_c) k
  have hcomp_p (p : ℕ) : ContinuousOn (fun r ↦ F r (picardIter a F p r) k) (Set.Icc a b) :=
    continuousOn_pi.mp (continuousOn_comp_lipschitz hL hF_cont hF_lip (hci p).1) k
  have htail : ∀ ε > 0, ∃ N : ℕ, ∀ p ≥ N, ∀ r ∈ Set.Icc a b, ∀ i : Fin m,
      |picardIter a F p r i - picardSol a F r i| ≤ ε := by
    intro ε hε
    let M : ℝ := (m : ℝ) * L + 1
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    let u : ℕ → ℝ := fun q ↦ K * (b - a) * (M * (b - a)) ^ q / (Nat.factorial q : ℝ)
    have hu_nn (q : ℕ) : 0 ≤ u q := by dsimp only [u]; positivity
    have hu_sum : Summable u := by
      have h1 := (Real.summable_pow_div_factorial (M * (b - a))).mul_left (K * (b - a))
      exact h1.congr fun q ↦ by dsimp only [u]; ring
    have ht0 : Tendsto (fun N ↦ ∑' q : ℕ, u (N + q)) atTop (𝓝 0) := by
      have hsub := hu_sum.tendsto_sum_tsum_nat
      have heq (N : ℕ) : (∑' q : ℕ, u (N + q)) = (∑' q, u q) - ∑ q ∈ Finset.range N, u q := by
        have h := hu_sum.sum_add_tsum_nat_add N
        simp_rw [add_comm _ N] at h
        linarith
      simp_rw [heq]
      simpa only [sub_self] using (tendsto_const_nhds (x := ∑' q, u q)).sub hsub
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht0) ε hε
    refine ⟨N, fun p hp r hr i ↦ ?_⟩
    have hstep (q : ℕ) : |picardIter a F (q + 1) r i - picardIter a F q r i| ≤ u q := by
      have hbd := picardIter_sub_bound hK hL hF_cont hF_bdd hF_lip q r hr i
      have hra : r - a ≤ b - a := sub_le_sub_right hr.2 a
      have hra_nn : 0 ≤ r - a := sub_nonneg.mpr hr.1
      have hml : (m : ℝ) * L ≤ M := by dsimp only [M]; linarith
      have hfac_le : (Nat.factorial q : ℝ) ≤ (Nat.factorial (q + 1) : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ q)
      calc |picardIter a F (q + 1) r i - picardIter a F q r i|
          ≤ K * ((m : ℝ) * L) ^ q * (r - a) ^ (q + 1) / (Nat.factorial (q + 1) : ℝ) := hbd
        _ ≤ K * M ^ q * (b - a) ^ (q + 1) / (Nat.factorial q : ℝ) := by
            refine div_le_div₀ (by positivity) ?_ (by positivity) hfac_le
            refine mul_le_mul (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) hml q) hK)
              (pow_le_pow_left₀ hra_nn hra (q + 1)) (by positivity) (by positivity)
        _ = u q := by dsimp only [u]; rw [pow_succ, mul_pow]; ring
    have htele (n : ℕ) :
        |picardIter a F (p + n) r i - picardIter a F p r i| ≤
          ∑ j ∈ Finset.range n, u (p + j) := by
      induction n with
      | zero => simp
      | succ n ihn =>
        calc |picardIter a F (p + (n + 1)) r i - picardIter a F p r i|
            = |(picardIter a F (p + n + 1) r i - picardIter a F (p + n) r i) +
                (picardIter a F (p + n) r i - picardIter a F p r i)| := by ring_nf
          _ ≤ |picardIter a F (p + n + 1) r i - picardIter a F (p + n) r i| +
                |picardIter a F (p + n) r i - picardIter a F p r i| := abs_add_le _ _
          _ ≤ u (p + n) + ∑ j ∈ Finset.range n, u (p + j) := add_le_add (hstep (p + n)) ihn
          _ = ∑ j ∈ Finset.range (n + 1), u (p + j) := by rw [Finset.sum_range_succ, add_comm]
    have ht_lim : Tendsto (fun n ↦ |picardIter a F (p + n) r i - picardIter a F p r i|)
        atTop (𝓝 |picardSol a F r i - picardIter a F p r i|) := by
      have h1 := (((tendsto_picardIter hK hL hF_cont hF_bdd hF_lip hr i).comp
        (tendsto_add_atTop_nat p)).sub (tendsto_const_nhds (x := picardIter a F p r i))).abs
      exact h1.congr fun n ↦ by simp only [Function.comp_def, add_comm n p]
    have hsum_le : |picardSol a F r i - picardIter a F p r i| ≤ ∑' j : ℕ, u (p + j) := by
      have htsum : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, u (p + j)) atTop
          (𝓝 (∑' j : ℕ, u (p + j))) := by
        have hs' : Summable (fun j ↦ u (p + j)) := by
          simpa only [add_comm p] using (summable_nat_add_iff p).mpr hu_sum
        exact hs'.hasSum.tendsto_sum_nat
      exact le_of_tendsto_of_tendsto ht_lim htsum (.of_forall htele)
    rw [abs_sub_comm]
    have hN' := hN p hp
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun j ↦ hu_nn (p + j))] at hN'
    exact hsum_le.trans hN'.le
  have ht_lhs : Tendsto (fun p ↦ picardIter a F (p + 1) s k) atTop (𝓝 (picardSol a F s k)) :=
    (tendsto_picardIter hK hL hF_cont hF_bdd hF_lip hs k).comp (tendsto_add_atTop_nat 1)
  have ht_rhs : Tendsto (fun p ↦ picardIter a F (p + 1) s k) atTop
      (𝓝 (∫ r in a..s, F r (picardSol a F r) k)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let D : ℝ := L * (m : ℝ) * (s - a) + 1
    have hD_pos : 0 < D := by
      have : 0 ≤ s - a := sub_nonneg.mpr hs.1
      dsimp only [D]; positivity
    obtain ⟨N, hN⟩ := htail (ε / (2 * D)) (by positivity)
    refine ⟨N, fun p hp ↦ ?_⟩
    rw [Real.dist_eq, picardIter_succ,
      ← intervalIntegral.integral_sub
        ((hcomp_p p).mono (Set.uIcc_subset_Icc ha hs)).intervalIntegrable
        (hcomp_sol.mono (Set.uIcc_subset_Icc ha hs)).intervalIntegrable]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := L * (m : ℝ) * (ε / (2 * D)))
      (f := fun r ↦ F r (picardIter a F p r) k - F r (picardSol a F r) k) (a := a) (b := s)
      fun r hr ↦ by
        have hrI : r ∈ Set.Icc a b := Set.uIcc_subset_Icc ha hs (Set.Ioc_subset_Icc_self hr)
        rw [Real.norm_eq_abs]
        calc |F r (picardIter a F p r) k - F r (picardSol a F r) k|
            ≤ L * ∑ i : Fin m, |picardIter a F p r i - picardSol a F r i| :=
              hF_lip r hrI _ _ k
          _ ≤ L * ∑ _i : Fin m, (ε / (2 * D)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hN p hp r hrI i) hL
          _ = L * (m : ℝ) * (ε / (2 * D)) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)] at hbd
    calc |∫ r in a..s, (F r (picardIter a F p r) k - F r (picardSol a F r) k)|
        ≤ L * (m : ℝ) * (ε / (2 * D)) * (s - a) := hbd
      _ = (L * (m : ℝ) * (s - a)) / D * (ε / 2) := by field_simp [hD_pos.ne']
      _ ≤ 1 * (ε / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (half_pos hε).le
          rw [div_le_one hD_pos]; dsimp only [D]; linarith
      _ < ε := by linarith
  exact tendsto_nhds_unique ht_lhs ht_rhs

/-! ### 2. Carathéodory Measurability, Riemann-Sum Measurability, and Adaptedness of `picardSol` -/

/-- **Carathéodory measurability**: if `f : Ω → (Fin m → ℝ) → ℝ` is `m₀`-measurable in `ω` for
every fixed `x` and `L`-Lipschitz in `x` for every `ω`, then `ω ↦ f ω (X ω)` is `m₀`-measurable
for any `m₀`-measurable `X : Ω → (Fin m → ℝ)`. -/
theorem measurable_caratheodory_of_lipschitz {Ω : Type*} {m₀ : MeasurableSpace Ω} {m : ℕ} {L : ℝ}
    (hL : 0 ≤ L) {f : Ω → (Fin m → ℝ) → ℝ}
    (hf_meas : ∀ x : Fin m → ℝ, Measurable[m₀] (fun ω ↦ f ω x))
    (hf_lip : ∀ ω x y, |f ω x - f ω y| ≤ L * ∑ i : Fin m, |x i - y i|)
    {X : Ω → Fin m → ℝ} (hX : Measurable[m₀] X) :
    Measurable[m₀] (fun ω ↦ f ω (X ω)) := by
  let _ : MeasurableSpace Ω := m₀
  let q (N : ℕ) (x : Fin m → ℝ) (i : Fin m) : ℝ :=
    ((⌊((N + 1 : ℕ) : ℝ) * x i⌋ : ℤ) : ℝ) / ((N + 1 : ℕ) : ℝ)
  have hq_meas (N : ℕ) : Measurable (fun ω ↦ f ω (q N (X ω))) := by
    let idx (ω : Ω) (i : Fin m) : ℤ := ⌊((N + 1 : ℕ) : ℝ) * X ω i⌋
    have hfloor_m : Measurable (Int.floor : ℝ → ℤ) := by
      refine measurable_to_countable' fun k ↦ ?_
      have heq : (Int.floor : ℝ → ℤ) ⁻¹' {k} = Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
        ext x; simp
      rw [heq]
      exact measurableSet_Ico
    have hidx_m : Measurable idx :=
      measurable_pi_iff.mpr fun i ↦
        hfloor_m.comp ((measurable_const.mul ((measurable_pi_apply i).comp hX)))
    let hval (c : Fin m → ℤ) : Fin m → ℝ := fun i ↦ (c i : ℝ) / ((N + 1 : ℕ) : ℝ)
    intro U hU
    have hpre : (fun ω ↦ f ω (q N (X ω))) ⁻¹' U =
        ⋃ c : Fin m → ℤ, (idx ⁻¹' {c}) ∩ ((fun ω ↦ f ω (hval c)) ⁻¹' U) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · intro hω
        refine ⟨idx ω, rfl, hω⟩
      · rintro ⟨c, rfl, hω⟩
        exact hω
    rw [hpre]
    exact MeasurableSet.iUnion fun c ↦
      (hidx_m (MeasurableSet.singleton c)).inter (hf_meas (hval c) hU)
  refine measurable_of_tendsto_metrizable hq_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (L * (m : ℝ) / ε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq]
  have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hq_dist (i : Fin m) : |q N (X ω) i - X ω i| ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
    dsimp only [q]
    have h1 := Int.floor_le (((N + 1 : ℕ) : ℝ) * X ω i)
    have h2 := Int.lt_floor_add_one (((N + 1 : ℕ) : ℝ) * X ω i)
    have hsub : (⌊((N + 1 : ℕ) : ℝ) * X ω i⌋ : ℝ) / ((N + 1 : ℕ) : ℝ) - X ω i =
        ((⌊((N + 1 : ℕ) : ℝ) * X ω i⌋ : ℝ) - ((N + 1 : ℕ) : ℝ) * X ω i) /
          ((N + 1 : ℕ) : ℝ) := by field_simp [hNpos.ne']
    rw [hsub, abs_div, abs_of_pos hNpos]
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    rw [abs_le]
    constructor <;> linarith
  calc |f ω (q N (X ω)) - f ω (X ω)|
      ≤ L * ∑ i : Fin m, |q N (X ω) i - X ω i| := hf_lip ω (q N (X ω)) (X ω)
    _ ≤ L * ∑ _i : Fin m, (1 / ((N + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hq_dist i) hL
    _ = L * (m : ℝ) / ((N + 1 : ℕ) : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ < ε := by
        rw [div_lt_iff₀ hNpos]
        have hlt : L * (m : ℝ) / ε < ((N + 1 : ℕ) : ℝ) := by
          calc L * (m : ℝ) / ε < (N₀ : ℝ) := hN₀
            _ ≤ (N : ℝ) := by exact_mod_cast hN
            _ < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact (div_lt_iff₀ hε).mp hlt |>.trans_eq (mul_comm _ _)

/-- Pointwise convergence of uniform left-endpoint Riemann sums for a continuous function on
`[a, s]`. -/
theorem tendsto_riemannSum_intervalIntegral {a s : ℝ} (has : a ≤ s) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc a s)) :
    Tendsto (fun N : ℕ ↦ ((s - a) / ((N + 1 : ℕ) : ℝ)) *
        ∑ i : Fin (N + 1), φ (a + ((i : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) * (s - a)))
      atTop (𝓝 (∫ r in a..s, φ r)) := by
  rcases eq_or_lt_of_le has with rfl | hlt
  · simp
  have huc : UniformContinuousOn φ (Set.Icc a s) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / (2 * (s - a))) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((s - a) / δ)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  let M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let step : ℝ := (s - a) / (M : ℝ)
  have hstep_pos : 0 < step := by dsimp only [step]; positivity
  let pt (i : ℕ) : ℝ := a + (i : ℝ) / (M : ℝ) * (s - a)
  have hpt_mem (i : ℕ) (hi : i ≤ M) : pt i ∈ Set.Icc a s := by
    have hi' : (i : ℝ) ≤ (M : ℝ) := by exact_mod_cast hi
    have hdiv_le : (i : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hi'
    dsimp only [pt]
    constructor
    · linarith [mul_nonneg (div_nonneg (Nat.cast_nonneg i) hM_pos.le) (sub_nonneg.mpr has)]
    · nlinarith
  have hpt_sub (i : ℕ) : pt (i + 1) - pt i = step := by
    dsimp only [pt, step]; push_cast; field_simp [hM_pos.ne']; ring
  have hpt_le (i : ℕ) : pt i ≤ pt (i + 1) := by linarith [hpt_sub i, hstep_pos]
  have hstep_lt : step < δ := by
    dsimp only [step]
    rw [div_lt_iff₀ hM_pos]
    have h1 : (s - a) / δ < (M : ℝ) := by
      calc (s - a) / δ < (N₀ : ℝ) := hN₀
        _ ≤ (N : ℝ) := by exact_mod_cast hN
        _ < (M : ℝ) := by dsimp only [M]; push_cast; linarith
    exact ((div_lt_iff₀ hδ).mp h1).trans_eq (mul_comm _ _)
  have hint_split : ∫ r in a..s, φ r = ∑ i ∈ Finset.range M, ∫ r in pt i..pt (i + 1), φ r := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := pt) (n := M)
      (f := φ) fun i hi ↦ (hφ.mono (Set.uIcc_subset_Icc (hpt_mem i (le_of_lt hi))
        (hpt_mem (i + 1) hi))).intervalIntegrable
    have hpt0 : pt 0 = a := by simp [pt]
    have hptM : pt M = s := by dsimp only [pt]; field_simp [hM_pos.ne']; ring
    rw [hpt0, hptM] at hsum
    exact hsum.symm
  have hriem_eq : step * ∑ i : Fin M, φ (pt i) =
      ∑ i ∈ Finset.range M, ∫ _r in pt i..pt (i + 1), φ (pt i) := by
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ step * φ (pt i)) M]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, hpt_sub i]
  rw [Real.dist_eq]
  change |step * ∑ i : Fin M, φ (pt i) - ∫ r in a..s, φ r| < ε
  rw [hriem_eq, hint_split, ← Finset.sum_sub_distrib]
  have hterm (i : ℕ) (hi : i ∈ Finset.range M) :
      |(∫ _r in pt i..pt (i + 1), φ (pt i)) - ∫ r in pt i..pt (i + 1), φ r| ≤
        (ε / (2 * (s - a))) * step := by
    have hiM : i < M := Finset.mem_range.mp hi
    rw [← intervalIntegral.integral_sub intervalIntegrable_const
      ((hφ.mono (Set.uIcc_subset_Icc (hpt_mem i hiM.le) (hpt_mem (i + 1) hiM))).intervalIntegrable)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * (s - a)))
      (f := fun r ↦ φ (pt i) - φ r) (a := pt i) (b := pt (i + 1)) fun r hr ↦ by
        rw [Set.uIoc_of_le (hpt_le i)] at hr
        have hrI : r ∈ Set.Icc a s :=
          ⟨(hpt_mem i hiM.le).1.trans hr.1.le, hr.2.trans (hpt_mem (i + 1) hiM).2⟩
        have hdist_r : dist (pt i) r < δ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hr.1)]
          calc r - pt i ≤ pt (i + 1) - pt i := sub_le_sub_right hr.2 _
            _ = step := hpt_sub i
            _ < δ := hstep_lt
        exact (Real.dist_eq _ _ ▸ hδ_uc (pt i) (hpt_mem i hiM.le) r hrI hdist_r).le
    rw [Real.norm_eq_abs, hpt_sub i, abs_of_pos hstep_pos] at hbd
    exact hbd
  calc |∑ i ∈ Finset.range M,
          ((∫ _r in pt i..pt (i + 1), φ (pt i)) - ∫ r in pt i..pt (i + 1), φ r)|
      ≤ ∑ i ∈ Finset.range M,
          |(∫ _r in pt i..pt (i + 1), φ (pt i)) - ∫ r in pt i..pt (i + 1), φ r| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range M, ((ε / (2 * (s - a))) * step) := Finset.sum_le_sum hterm
    _ = (M : ℝ) * ((ε / (2 * (s - a))) * step) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ε / 2 := by dsimp only [step]; field_simp [hM_pos.ne', (sub_pos.mpr hlt).ne']
    _ < ε := half_lt_self hε

/-- **Riemann-sum measurability**: if `g : ℝ → Ω → ℝ` is continuous on `[a, s]` for every `ω` and
`m₀`-measurable in `ω` for every `r ∈ [a, s]`, then `ω ↦ ∫ r in a..s, g r ω` is `m₀`-measurable. -/
theorem measurable_intervalIntegral_of_continuousOn {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {a s : ℝ} (has : a ≤ s) {g : ℝ → Ω → ℝ}
    (hg_cont : ∀ ω, ContinuousOn (fun r ↦ g r ω) (Set.Icc a s))
    (hg_meas : ∀ r ∈ Set.Icc a s, Measurable[m₀] (fun ω ↦ g r ω)) :
    Measurable[m₀] (fun ω ↦ ∫ r in a..s, g r ω) := by
  let _ : MeasurableSpace Ω := m₀
  let S (N : ℕ) (ω : Ω) : ℝ :=
    ((s - a) / ((N + 1 : ℕ) : ℝ)) *
      ∑ i : Fin (N + 1), g (a + ((i : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) * (s - a)) ω
  have hS_meas (N : ℕ) : Measurable (S N) := by
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    have hmem : a + ((i : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) * (s - a) ∈ Set.Icc a s := by
      have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hle : ((i : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one hpos).mpr (by exact_mod_cast i.isLt.le)
      constructor
      · linarith [mul_nonneg (div_nonneg (Nat.cast_nonneg i.1) hpos.le) (sub_nonneg.mpr has)]
      · nlinarith
    exact hg_meas _ hmem
  exact measurable_of_tendsto_metrizable hS_meas
    (tendsto_pi_nhds.mpr fun ω ↦ tendsto_riemannSum_intervalIntegral has (hg_cont ω))

/-- **Adaptedness of the Picard ODE solution**: if `F : ℝ≥0 → Ω → (Fin m → ℝ) → (Fin m → ℝ)` is
uniformly bounded (`≤ K`), globally Lipschitz (`L`), continuous on `[a, b]` for each `(ω, x)`, and
`ℱ r`-measurable at each `r ∈ [a, b]`, then `picardSol` is `ℱ s`-measurable at every `s ∈ [a, b]`.
-/
theorem measurable_picardSol {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {m : ℕ} {a b : ℝ≥0} {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    {F : ℝ≥0 → Ω → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF_cont : ∀ ω x, ContinuousOn (fun r : ℝ ↦ F r.toNNReal ω x) (Set.Icc (a : ℝ) (b : ℝ)))
    (hF_bdd : ∀ ω, ∀ r ∈ Set.Icc (a : ℝ) (b : ℝ), ∀ x k, |F r.toNNReal ω x k| ≤ K)
    (hF_lip : ∀ ω, ∀ r ∈ Set.Icc (a : ℝ) (b : ℝ), ∀ x y k,
      |F r.toNNReal ω x k - F r.toNNReal ω y k| ≤ L * ∑ i : Fin m, |x i - y i|)
    (hF_meas : ∀ r ∈ Set.Icc a b, ∀ x k, Measurable[ℱ r] (fun ω ↦ F r ω x k))
    {s : ℝ≥0} (hs : s ∈ Set.Icc a b) :
    Measurable[ℱ s] (fun ω ↦ picardSol (a : ℝ) (fun r x ↦ F r.toNNReal ω x) (s : ℝ)) := by
  have hiter_m : ∀ p : ℕ, ∀ t ∈ Set.Icc a b,
      Measurable[ℱ t] (fun ω ↦ picardIter (a : ℝ) (fun r x ↦ F r.toNNReal ω x) p (t : ℝ)) := by
    intro p
    induction p with
    | zero =>
      intro t _
      exact @measurable_const _ _ _ (ℱ t) _
    | succ p ih =>
      intro t ht
      let _ : MeasurableSpace Ω := ℱ t
      refine measurable_pi_iff.mpr fun k ↦ ?_
      have hgt_cont (ω : Ω) :
          ContinuousOn (fun r : ℝ ↦ F r.toNNReal ω
              (picardIter (a : ℝ) (fun u x ↦ F u.toNNReal ω x) p r) k)
            (Set.Icc (a : ℝ) (t : ℝ)) := by
        have hci := (continuousOn_and_lip_picardIter hK hL (hF_cont ω) (hF_bdd ω) (hF_lip ω) p).1
        have hcomp := continuousOn_comp_lipschitz hL (hF_cont ω) (hF_lip ω) hci
        exact (continuousOn_pi.mp hcomp k).mono (Set.Icc_subset_Icc_right ht.2)
      have hgt_meas (r : ℝ) (hr : r ∈ Set.Icc (a : ℝ) (t : ℝ)) :
          Measurable[ℱ t] (fun ω ↦ F r.toNNReal ω
            (picardIter (a : ℝ) (fun u x ↦ F u.toNNReal ω x) p r) k) := by
        have hr_nn : 0 ≤ r := le_trans a.coe_nonneg hr.1
        have hr_eq : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr_nn
        have hr_mem_at : r.toNNReal ∈ Set.Icc a t := by
          constructor
          · exact_mod_cast (by rw [hr_eq]; exact hr.1 : (a : ℝ) ≤ (r.toNNReal : ℝ))
          · exact_mod_cast (by rw [hr_eq]; exact hr.2 : (r.toNNReal : ℝ) ≤ (t : ℝ))
        have hr_mem_ab : r.toNNReal ∈ Set.Icc a b := ⟨hr_mem_at.1, hr_mem_at.2.trans ht.2⟩
        have hXr : Measurable[ℱ t]
            (fun ω ↦ picardIter (a : ℝ) (fun u x ↦ F u.toNNReal ω x) p r) := by
          rw [← hr_eq]
          exact (ih r.toNNReal hr_mem_ab).mono (ℱ.mono hr_mem_at.2) le_rfl
        exact measurable_caratheodory_of_lipschitz (m₀ := ℱ t) hL
          (fun x ↦ (hF_meas r.toNNReal hr_mem_ab x k).mono (ℱ.mono hr_mem_at.2) le_rfl)
          (fun ω x y ↦ hF_lip ω r ⟨hr.1, hr.2.trans ht.2⟩ x y k) hXr
      exact measurable_intervalIntegral_of_continuousOn (m₀ := ℱ t)
        (by exact_mod_cast ht.1) hgt_cont hgt_meas
  let _ : MeasurableSpace Ω := ℱ s
  refine measurable_pi_iff.mpr fun k ↦ ?_
  exact measurable_of_tendsto_metrizable
    (fun p ↦ (measurable_pi_apply k).comp (hiter_m p s hs))
    (tendsto_pi_nhds.mpr fun ω ↦
      tendsto_picardIter hK hL (hF_cont ω) (hF_bdd ω) (hF_lip ω)
        ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩ k)

end PaperLib
