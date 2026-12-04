/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SPDE.NuclearOUKernel
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperLib.Probability.SPDE.SkorokhodRiemannL2
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Martingale Increment Moments for Nuclear Ornstein–Uhlenbeck Processes

Second-moment orthogonality and quadratic-variation increment identity for martingale increments of
continuous centered processes whose covariance is given by
`PaperLib.ProbabilityTheory.nuclearOUKernel`.

## Main declarations

- `PaperLib.ProbabilityTheory.nuclearOU_increment_moments`: $L^2$ integrability, zero mean, past
  orthogonality, and variance $(t - s) B(x, x)$ of the martingale increment $\Delta M$ for a
  continuous centered process with covariance `nuclearOUKernel`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

section GridHelpers

private noncomputable abbrev leftGridPt {T : ℝ} {a b : Set.Icc (0 : ℝ) T} (hab : a ≤ b)
    (n : ℕ) (k : Fin (n + 1)) : Set.Icc (0 : ℝ) T :=
  ⟨(a : ℝ) + ((k : ℕ) : ℝ) * ((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ),
    a.2.1.trans (by
      have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr hab
      have hdiv : 0 ≤ ((k : ℕ) : ℝ) * ((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ) := by positivity
      linarith),
    (by
      have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr hab
      have hk : ((k : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast k.isLt.le
      have hdiv : ((k : ℕ) : ℝ) * ((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith [b.2.2])⟩

private lemma leftGridPt_ge {T : ℝ} {a b : Set.Icc (0 : ℝ) T} (hab : a ≤ b)
    (n : ℕ) (k : Fin (n + 1)) : a ≤ leftGridPt hab n k := by
  change (a : ℝ) ≤ (a : ℝ) + ((k : ℕ) : ℝ) * ((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ)
  have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr hab
  have hdiv : 0 ≤ ((k : ℕ) : ℝ) * ((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ) := by positivity
  linarith

private lemma leftGridPt_le {T : ℝ} {a b : Set.Icc (0 : ℝ) T} (hab : a ≤ b)
    (n : ℕ) (k : Fin (n + 1)) : leftGridPt hab n k ≤ b := by
  change (a : ℝ) + ((k : ℕ) : ℝ) * ((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ) ≤ (b : ℝ)
  have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr hab
  have hk : ((k : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast k.isLt.le
  have hdiv : ((k : ℕ) : ℝ) * ((b : ℝ) - (a : ℝ)) / ((n + 1 : ℕ) : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

private lemma memLp_finset_sum_real {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset κ) {f : κ → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_real {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset κ) {f : κ → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset κ) {f : κ → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self _ _))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end GridHelpers

section MomentHelpers

private lemma nuclearOU_increment_cov_Z'
    {N Ω : Type*} [AddCommGroup N] [Module ℝ N] [TopologicalSpace N]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {T : ℝ} (hT : 0 < T) {A : N →L[ℝ] N} {S : ℝ → N →L[ℝ] N}
    {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ}
    {p₀ h₀ : Seminorm ℝ N}
    (hp₀Q : ∀ x y : N, |Q₀ x y| ≤ p₀ x * p₀ y) (hp₀B : ∀ x y : N, |B x y| ≤ p₀ x * p₀ y)
    (hSdom : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x : N, p₀ (S r x) ≤ h₀ x)
    (Z' : Set.Icc (0 : ℝ) T → N → Ω → ℝ)
    (hZ'_mem : ∀ t x, MemLp (Z' t x) 2 P)
    (hZ'_cov : ∀ s t x y, ∫ ω, Z' s x ω * Z' t y ω ∂P = nuclearOUKernel S B Q₀ s t x y)
    (hZ'_inc : ∀ x s t, ∫ ω, (Z' s x ω - Z' t x ω) ^ 2 ∂P ≤
      (1 + T + T ^ 2) * h₀ x ^ 2 * |(s : ℝ) - (t : ℝ)|)
    (x : N) (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t)
    {ΔM : Ω → ℝ} (hΔM_mem : MemLp ΔM 2 P)
    (hΔM_tend : Tendsto (fun n ↦ eLpNorm (fun ω ↦
      (Z' t x ω - Z' s x ω - (((t : ℝ) - (s : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
        ∑ k : Fin (n + 1), Z' (leftGridPt hst n k) (A x) ω) - ΔM ω) 2 P) atTop (𝓝 0))
    (u : Set.Icc (0 : ℝ) T) (y : N) :
    ∫ ω, Z' u y ω * ΔM ω ∂P =
      nuclearOUKernel S B Q₀ t u x y - nuclearOUKernel S B Q₀ s u x y -
        ∫ r in (s : ℝ)..(t : ℝ), nuclearOUKernel S B Q₀ r u (A x) y := by
  have hC₀ : 0 ≤ 1 + T := by linarith
  have hC₁ : 0 ≤ 1 + T + T ^ 2 := by nlinarith
  let ΔM_n : ℕ → Ω → ℝ := fun n ω ↦ Z' t x ω - Z' s x ω -
    (((t : ℝ) - (s : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
      ∑ k : Fin (n + 1), Z' (leftGridPt hst n k) (A x) ω
  have hΔM_n_mem : ∀ n, MemLp (ΔM_n n) 2 P := fun n ↦
    ((hZ'_mem t x).sub (hZ'_mem s x)).sub
      ((memLp_finset_sum_real Finset.univ fun k _ ↦
        hZ'_mem (leftGridPt hst n k) (A x)).const_mul _)
  have htend_int := SkorokhodRiemann.tendsto_integral_mul_of_tendsto_L2 (fun _ ↦ hZ'_mem u y)
    hΔM_n_mem (hZ'_mem u y) hΔM_mem (by simp) hΔM_tend
  have hfin : ∀ n, ∫ ω, Z' u y ω * ΔM_n n ω ∂P =
      nuclearOUKernel S B Q₀ t u x y - nuclearOUKernel S B Q₀ s u x y -
        (((t : ℝ) - (s : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
          ∑ k : Fin (n + 1), nuclearOUKernel S B Q₀ (leftGridPt hst n k) u (A x) y := by
    intro n
    have hrew : ∀ ω, Z' u y ω * ΔM_n n ω =
        Z' t x ω * Z' u y ω - Z' s x ω * Z' u y ω -
          (((t : ℝ) - (s : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
            ∑ k : Fin (n + 1), (Z' (leftGridPt hst n k) (A x) ω * Z' u y ω) := by
      intro ω; dsimp only [ΔM_n]
      have hmul_sum : Z' u y ω * ∑ k : Fin (n + 1), Z' (leftGridPt hst n k) (A x) ω =
          ∑ k : Fin (n + 1), Z' (leftGridPt hst n k) (A x) ω * Z' u y ω := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      linear_combination -(((t : ℝ) - (s : ℝ)) / ((n + 1 : ℕ) : ℝ)) * hmul_sum
    simp_rw [hrew]
    have ht_int : Integrable (fun ω ↦ Z' t x ω * Z' u y ω) P :=
      (hZ'_mem t x).integrable_mul (hZ'_mem u y)
    have hs_int : Integrable (fun ω ↦ Z' s x ω * Z' u y ω) P :=
      (hZ'_mem s x).integrable_mul (hZ'_mem u y)
    have hk_int : ∀ k : Fin (n + 1),
        Integrable (fun ω ↦ Z' (leftGridPt hst n k) (A x) ω * Z' u y ω) P :=
      fun k ↦ (hZ'_mem (leftGridPt hst n k) (A x)).integrable_mul (hZ'_mem u y)
    have hdiff_int : Integrable (fun ω ↦ Z' t x ω * Z' u y ω - Z' s x ω * Z' u y ω) P :=
      ht_int.sub hs_int
    have hsum_int : Integrable (fun ω ↦ (((t : ℝ) - (s : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
        ∑ k : Fin (n + 1), (Z' (leftGridPt hst n k) (A x) ω * Z' u y ω)) P :=
      (integrable_finset_sum_real Finset.univ fun k _ ↦ hk_int k).const_mul _
    rw [integral_sub hdiff_int hsum_int, integral_sub ht_int hs_int, integral_const_mul,
      integral_finset_sum_real Finset.univ fun k _ ↦ hk_int k]
    simp_rw [hZ'_cov]
  have hker_cont : ContinuousOn (fun r : ℝ ↦ nuclearOUKernel S B Q₀ r u (A x) y)
      (Set.Icc (s : ℝ) (t : ℝ)) := by
    have hlip : ∀ r₁ r₂ : Set.Icc (0 : ℝ) T,
        |nuclearOUKernel S B Q₀ r₁ u (A x) y - nuclearOUKernel S B Q₀ r₂ u (A x) y| ≤
          √(1 + T) * h₀ y * √((1 + T + T ^ 2) * h₀ (A x) ^ 2 * |(r₁ : ℝ) - (r₂ : ℝ)|) := by
      intro r₁ r₂
      have hdiff : nuclearOUKernel S B Q₀ r₁ u (A x) y - nuclearOUKernel S B Q₀ r₂ u (A x) y =
          ∫ ω, (Z' r₁ (A x) ω - Z' r₂ (A x) ω) * Z' u y ω ∂P := by
        have hr1_int : Integrable (fun ω ↦ Z' r₁ (A x) ω * Z' u y ω) P :=
          (hZ'_mem r₁ (A x)).integrable_mul (hZ'_mem u y)
        have hr2_int : Integrable (fun ω ↦ Z' r₂ (A x) ω * Z' u y ω) P :=
          (hZ'_mem r₂ (A x)).integrable_mul (hZ'_mem u y)
        rw [← hZ'_cov r₁ u (A x) y, ← hZ'_cov r₂ u (A x) y, ← integral_sub hr1_int hr2_int]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
      rw [hdiff]
      have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (by simpa [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] using
          (hZ'_mem r₁ (A x)).sub (hZ'_mem r₂ (A x)))
        (by simpa [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] using hZ'_mem u y)
      have h1 : |∫ ω, (Z' r₁ (A x) ω - Z' r₂ (A x) ω) * Z' u y ω ∂P| ≤
          ∫ ω, ‖Z' r₁ (A x) ω - Z' r₂ (A x) ω‖ * ‖Z' u y ω‖ ∂P := by
        calc |∫ ω, (Z' r₁ (A x) ω - Z' r₂ (A x) ω) * Z' u y ω ∂P|
            = ‖∫ ω, (Z' r₁ (A x) ω - Z' r₂ (A x) ω) * Z' u y ω ∂P‖ := rfl
          _ ≤ ∫ ω, ‖(Z' r₁ (A x) ω - Z' r₂ (A x) ω) * Z' u y ω‖ ∂P :=
              norm_integral_le_integral_norm _
          _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ norm_mul _ _)
      have h2 : (∫ ω, ‖Z' r₁ (A x) ω - Z' r₂ (A x) ω‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) ≤
          √((1 + T + T ^ 2) * h₀ (A x) ^ 2 * |(r₁ : ℝ) - (r₂ : ℝ)|) := by
        rw [Real.sqrt_eq_rpow]
        refine Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) ?_ (by positivity)
        simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hZ'_inc (A x) r₁ r₂
      have h3 : (∫ ω, ‖Z' u y ω‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) ≤ √(1 + T) * h₀ y := by
        have hvar_u : ∫ ω, (Z' u y ω) ^ 2 ∂P ≤ (1 + T) * h₀ y ^ 2 := by
          have hsq : ∫ ω, (Z' u y ω) ^ 2 ∂P = nuclearOUKernel S B Q₀ u u y y := by
            simp_rw [sq]; exact hZ'_cov u u y y
          rw [hsq]
          have hbd := (le_abs_self _).trans
            (abs_nuclearOUKernel_le hp₀Q hp₀B hSdom u.2 u.2 y y)
          linarith [sq (h₀ y)]
        have hrhs : √(1 + T) * h₀ y = √((1 + T) * h₀ y ^ 2) := by
          rw [Real.sqrt_mul hC₀, Real.sqrt_sq (apply_nonneg _ _)]
        rw [hrhs, Real.sqrt_eq_rpow]
        refine Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) ?_ (by positivity)
        simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hvar_u
      calc |∫ ω, (Z' r₁ (A x) ω - Z' r₂ (A x) ω) * Z' u y ω ∂P|
          ≤ (∫ ω, ‖Z' r₁ (A x) ω - Z' r₂ (A x) ω‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) *
              (∫ ω, ‖Z' u y ω‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) := h1.trans hcs
        _ ≤ √((1 + T + T ^ 2) * h₀ (A x) ^ 2 * |(r₁ : ℝ) - (r₂ : ℝ)|) *
              (√(1 + T) * h₀ y) :=
            mul_le_mul h2 h3 (by positivity) (Real.sqrt_nonneg _)
        _ = _ := mul_comm _ _
    rw [Metric.continuousOn_iff]
    intro r hr ε hε
    let K₀ : ℝ := √(1 + T) * h₀ y * √((1 + T + T ^ 2) * h₀ (A x) ^ 2)
    have hK₀ : 0 ≤ K₀ := by positivity
    refine ⟨(ε / (K₀ + 1)) ^ 2, by positivity, fun r' hr' hdist ↦ ?_⟩
    have hr_T : r ∈ Set.Icc (0 : ℝ) T := ⟨s.2.1.trans hr.1, hr.2.trans t.2.2⟩
    have hr'_T : r' ∈ Set.Icc (0 : ℝ) T := ⟨s.2.1.trans hr'.1, hr'.2.trans t.2.2⟩
    have h1 := hlip ⟨r', hr'_T⟩ ⟨r, hr_T⟩
    rw [Real.dist_eq] at hdist ⊢
    calc |nuclearOUKernel S B Q₀ r' u (A x) y - nuclearOUKernel S B Q₀ r u (A x) y|
        ≤ √(1 + T) * h₀ y * √((1 + T + T ^ 2) * h₀ (A x) ^ 2 * |r' - r|) := h1
      _ = K₀ * √|r' - r| := by
          rw [Real.sqrt_mul (mul_nonneg hC₁ (sq_nonneg _))]; dsimp only [K₀]; ring
      _ ≤ K₀ * (ε / (K₀ + 1)) := by
          gcongr
          calc √|r' - r| ≤ √((ε / (K₀ + 1)) ^ 2) := Real.sqrt_le_sqrt hdist.le
            _ = ε / (K₀ + 1) := Real.sqrt_sq (by positivity)
      _ < ε := by
          have hpos1 : 0 < K₀ + 1 := by linarith
          rw [mul_div_assoc', div_lt_iff₀ hpos1]; nlinarith
  have hriem := SkorokhodRiemann.tendsto_leftRiemannSum_continuousOn hst hker_cont
  have hrhs_tend := (tendsto_const_nhds (x :=
    nuclearOUKernel S B Q₀ t u x y - nuclearOUKernel S B Q₀ s u x y)).sub hriem
  simp_rw [hfin] at htend_int
  exact tendsto_nhds_unique htend_int hrhs_tend

private lemma continuousOn_bilinear_semigroup_int
    {N : Type*} [AddCommGroup N] [Module ℝ N] [TopologicalSpace N]
    {A : N →L[ℝ] N} {S : ℝ → N →L[ℝ] N}
    (hScont : ∀ x : N, ContinuousOn (fun t : ℝ ↦ S t x) (Set.Ici 0))
    {B : N →L[ℝ] N →L[ℝ] ℝ} (x : N) {s t : ℝ} :
    ContinuousOn (fun u : ℝ ↦ ∫ q in s..u, B x (S (u - q) (A x))) (Set.Icc s t) := by
  have hsub_cont : ContinuousOn (fun v : ℝ ↦ B x (S v (A x))) (Set.Icc 0 (t - s)) :=
    (B x).continuous.comp_continuousOn ((hScont (A x)).mono fun _ hv ↦ hv.1)
  have hprim : ContinuousOn (fun v : ℝ ↦ ∫ r in (0 : ℝ)..v, B x (S r (A x)))
      (Set.Icc 0 (t - s)) := by
    have hint : ∀ v ∈ Set.Icc 0 (t - s),
        IntervalIntegrable (fun r ↦ B x (S r (A x))) volume 0 v := fun v hv ↦
      (hsub_cont.mono (Set.Icc_subset_Icc_right hv.2)).intervalIntegrable_of_Icc hv.1
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hsub_cont
    let M₁ : ℝ := max M₀ 0
    have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
    have hM₁_bd : ∀ r ∈ Set.Icc 0 (t - s), |B x (S r (A x))| ≤ M₁ := fun r hr ↦
      (show |B x (S r (A x))| ≤ M₀ by simpa [Real.norm_eq_abs] using hM₀ r hr).trans
        (le_max_left _ _)
    rw [Metric.continuousOn_iff]
    intro v hv ε hε
    refine ⟨ε / (M₁ + 1), by positivity, fun v' hv' hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hsub_int : (∫ r in (0 : ℝ)..v', B x (S r (A x))) -
        (∫ r in (0 : ℝ)..v, B x (S r (A x))) = ∫ r in v..v', B x (S r (A x)) := by
      have hvv' : IntervalIntegrable (fun r ↦ B x (S r (A x))) volume v v' :=
        (hsub_cont.mono (Set.uIcc_subset_Icc hv hv')).intervalIntegrable
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hint v hv) hvv'
      linarith
    rw [hsub_int]
    have hbd : |∫ r in v..v', B x (S r (A x))| ≤ M₁ * |v' - v| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_of_norm_le_const (f := fun r ↦ B x (S r (A x)))
          (a := v) (b := v') (C := M₁) fun r hr ↦ by
            rw [Real.norm_eq_abs]
            exact hM₁_bd r ((Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hv hv')) hr)
    calc |∫ r in v..v', B x (S r (A x))| ≤ M₁ * |v' - v| := hbd
      _ ≤ M₁ * (ε / (M₁ + 1)) := mul_le_mul_of_nonneg_left hdist.le hM₁_nn
      _ < ε := by
          have hpos1 : 0 < M₁ + 1 := by linarith
          rw [mul_div_assoc', div_lt_iff₀ hpos1]; nlinarith
  have hcomp : ContinuousOn (fun u : ℝ ↦ ∫ r in (0 : ℝ)..(u - s), B x (S r (A x)))
      (Set.Icc s t) :=
    hprim.comp (continuous_id.sub continuous_const).continuousOn fun u hu ↦
      ⟨sub_nonneg.mpr hu.1, sub_le_sub_right hu.2 s⟩
  refine hcomp.congr fun u _ ↦ ?_
  simpa using intervalIntegral.integral_comp_sub_left
    (f := fun r ↦ B x (S r (A x))) (d := u) (a := s) (b := u)

/-- Second-moment properties of the martingale increment `ΔM` for a continuous centered Gaussian
process whose covariance is `nuclearOUKernel`: both `Ms` and `ΔM` lie in `L²`, `ΔM` has mean `0`,
is orthogonal to all past evaluations `Z' u y` (`u ≤ s`) and to `Ms`, and has second moment
`(t - s) * B x x`. -/
theorem nuclearOU_increment_moments
    {N Ω : Type*} [AddCommGroup N] [Module ℝ N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ} (hT : 0 < T) {A : N →L[ℝ] N} {S : ℝ → N →L[ℝ] N}
    (hS0 : S 0 = ContinuousLinearMap.id ℝ N)
    (hScont : ∀ x : N, ContinuousOn (fun t : ℝ ↦ S t x) (Set.Ici 0))
    (hSduhamel : ∀ (x : N) (φ : StrongDual ℝ N) (t : ℝ), 0 ≤ t →
      φ (S t x) - φ x = ∫ r in (0 : ℝ)..t, φ (S r (A x)))
    {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ}
    (hB_symm : ∀ x y : N, B x y = B y x) (hQ₀_symm : ∀ x y : N, Q₀ x y = Q₀ y x)
    {p₀ h₀ : Seminorm ℝ N} (hp₀_cont : Continuous p₀)
    (hp₀Q : ∀ x y : N, |Q₀ x y| ≤ p₀ x * p₀ y) (hp₀B : ∀ x y : N, |B x y| ≤ p₀ x * p₀ y)
    (hSdom : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x : N, p₀ (S r x) ≤ h₀ x)
    (Z' : Set.Icc (0 : ℝ) T → N → Ω → ℝ)
    (hZ'_cont : ∀ x ω, Continuous (fun t ↦ Z' t x ω))
    (hZ'_joint : ∀ x, Measurable (Function.uncurry fun t ω ↦ Z' t x ω))
    (hZ'_mem : ∀ t x, MemLp (Z' t x) 2 P)
    (hZ'_mean : ∀ t x, ∫ ω, Z' t x ω ∂P = 0)
    (hZ'_cov : ∀ s t x y, ∫ ω, Z' s x ω * Z' t y ω ∂P = nuclearOUKernel S B Q₀ s t x y)
    (hZ'_inc : ∀ x s t, ∫ ω, (Z' s x ω - Z' t x ω) ^ 2 ∂P ≤
      (1 + T + T ^ 2) * h₀ x ^ 2 * |(s : ℝ) - (t : ℝ)|)
    (x : N) (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t) :
    let Ms : Ω → ℝ := fun ω ↦ Z' s x ω - Z' ⟨0, le_rfl, hT.le⟩ x ω -
      ∫ r in (0 : ℝ)..(s : ℝ), Set.IccExtend hT.le (fun w ↦ Z' w (A x) ω) r
    let ΔM : Ω → ℝ := fun ω ↦ Z' t x ω - Z' s x ω -
      ∫ r in (s : ℝ)..(t : ℝ), Set.IccExtend hT.le (fun w ↦ Z' w (A x) ω) r
    (MemLp Ms 2 P) ∧ (MemLp ΔM 2 P) ∧
      (∫ ω, ΔM ω ∂P = 0) ∧
      (∀ (u : Set.Icc (0 : ℝ) T), u ≤ s → ∀ y : N, ∫ ω, Z' u y ω * ΔM ω ∂P = 0) ∧
      (∫ ω, Ms ω * ΔM ω ∂P = 0) ∧
      (∫ ω, ΔM ω ^ 2 ∂P = ((t : ℝ) - (s : ℝ)) * B x x) := by
  intro Ms ΔM
  have hs0 : (⟨0, le_rfl, hT.le⟩ : Set.Icc (0 : ℝ) T) ≤ s := s.2.1
  have hC₁ : 0 ≤ 1 + T + T ^ 2 := by nlinarith
  have hJs := SkorokhodRiemann.tendsto_L2_leftRiemannSum_continuous hT ⟨0, le_rfl, hT.le⟩ s hs0
    (fun u ↦ Z' u (A x)) (hZ'_cont (A x)) (hZ'_joint (A x)) (fun u ↦ hZ'_mem u (A x))
    (mul_nonneg hC₁ (sq_nonneg _)) (hZ'_inc (A x))
  have hJst := SkorokhodRiemann.tendsto_L2_leftRiemannSum_continuous hT s t hst
    (fun u ↦ Z' u (A x)) (hZ'_cont (A x)) (hZ'_joint (A x)) (fun u ↦ hZ'_mem u (A x))
    (mul_nonneg hC₁ (sq_nonneg _)) (hZ'_inc (A x))
  dsimp only at hJs hJst
  let Ms_n : ℕ → Ω → ℝ := fun n ω ↦ Z' s x ω - Z' ⟨0, le_rfl, hT.le⟩ x ω -
    (((s : ℝ) - (0 : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
      ∑ k : Fin (n + 1), Z' (leftGridPt hs0 n k) (A x) ω
  let ΔM_n : ℕ → Ω → ℝ := fun n ω ↦ Z' t x ω - Z' s x ω -
    (((t : ℝ) - (s : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
      ∑ k : Fin (n + 1), Z' (leftGridPt hst n k) (A x) ω
  have hMs_mem : MemLp Ms 2 P := ((hZ'_mem s x).sub (hZ'_mem ⟨0, le_rfl, hT.le⟩ x)).sub hJs.2.1
  have hΔM_mem : MemLp ΔM 2 P := ((hZ'_mem t x).sub (hZ'_mem s x)).sub hJst.2.1
  have hMs_n_mem : ∀ n, MemLp (Ms_n n) 2 P := fun n ↦
    ((hZ'_mem s x).sub (hZ'_mem ⟨0, le_rfl, hT.le⟩ x)).sub
      ((memLp_finset_sum_real Finset.univ fun k _ ↦
        hZ'_mem (leftGridPt hs0 n k) (A x)).const_mul _)
  have hΔM_n_mem : ∀ n, MemLp (ΔM_n n) 2 P := fun n ↦
    ((hZ'_mem t x).sub (hZ'_mem s x)).sub
      ((memLp_finset_sum_real Finset.univ fun k _ ↦
        hZ'_mem (leftGridPt hst n k) (A x)).const_mul _)
  have hMs_tend : Tendsto (fun n ↦ eLpNorm (fun ω ↦ Ms_n n ω - Ms ω) 2 P) atTop (𝓝 0) := by
    refine hJs.2.2.congr fun n ↦ ?_
    have hneg : (fun ω ↦ Ms_n n ω - Ms ω) = -(fun ω ↦
        (((s : ℝ) - (0 : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
            (∑ k : Fin (n + 1), Z' (leftGridPt hs0 n k) (A x) ω) -
          ∫ r in (0 : ℝ)..(s : ℝ), Set.IccExtend hT.le (fun w ↦ Z' w (A x) ω) r) := by
      ext ω; dsimp only [Ms_n, Ms, Pi.neg_apply]; ring
    rw [hneg, eLpNorm_neg]
  have hΔM_tend : Tendsto (fun n ↦ eLpNorm (fun ω ↦ ΔM_n n ω - ΔM ω) 2 P) atTop (𝓝 0) := by
    refine hJst.2.2.congr fun n ↦ ?_
    have hneg : (fun ω ↦ ΔM_n n ω - ΔM ω) = -(fun ω ↦
        (((t : ℝ) - (s : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
            (∑ k : Fin (n + 1), Z' (leftGridPt hst n k) (A x) ω) -
          ∫ r in (s : ℝ)..(t : ℝ), Set.IccExtend hT.le (fun w ↦ Z' w (A x) ω) r) := by
      ext ω; dsimp only [ΔM_n, ΔM, Pi.neg_apply]; ring
    rw [hneg, eLpNorm_neg]
  have hΔM_mean : ∫ ω, ΔM ω ∂P = 0 := by
    have htend := SkorokhodRiemann.tendsto_integral_of_tendsto_L2 hΔM_n_mem hΔM_mem hΔM_tend
    have h0 : ∀ n, ∫ ω, ΔM_n n ω ∂P = 0 := fun n ↦ by
      dsimp only [ΔM_n]
      have hint1 : Integrable (fun ω ↦ Z' t x ω - Z' s x ω) P :=
        ((hZ'_mem t x).sub (hZ'_mem s x)).integrable one_le_two
      have hint2 : Integrable (fun ω ↦ (((t : ℝ) - (s : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
          ∑ k : Fin (n + 1), Z' (leftGridPt hst n k) (A x) ω) P :=
        ((memLp_finset_sum_real Finset.univ fun k _ ↦
          hZ'_mem (leftGridPt hst n k) (A x)).const_mul _).integrable one_le_two
      rw [integral_sub hint1 hint2,
        integral_sub ((hZ'_mem t x).integrable one_le_two) ((hZ'_mem s x).integrable one_le_two),
        integral_const_mul,
        integral_finset_sum_real Finset.univ fun k _ ↦
          (hZ'_mem (leftGridPt hst n k) (A x)).integrable one_le_two]
      simp [hZ'_mean]
    simp_rw [h0] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hcov_Z'_ΔM : ∀ (u : Set.Icc (0 : ℝ) T) (y : N),
      ∫ ω, Z' u y ω * ΔM ω ∂P =
        nuclearOUKernel S B Q₀ t u x y - nuclearOUKernel S B Q₀ s u x y -
          ∫ r in (s : ℝ)..(t : ℝ), nuclearOUKernel S B Q₀ r u (A x) y :=
    nuclearOU_increment_cov_Z' hT hp₀Q hp₀B hSdom Z' hZ'_mem hZ'_cov hZ'_inc x s t hst
      hΔM_mem hΔM_tend
  have horth_past : ∀ (u : Set.Icc (0 : ℝ) T), u ≤ s → ∀ y : N,
      ∫ ω, Z' u y ω * ΔM ω ∂P = 0 := fun u hus y ↦ by
    rw [hcov_Z'_ΔM u y]
    exact nuclearOUKernel_increment_orthogonal hScont hSduhamel hB_symm hQ₀_symm hp₀_cont hp₀B
      u.2.1 hus hst x y
  have horth_Ms : ∫ ω, Ms ω * ΔM ω ∂P = 0 := by
    have htend := SkorokhodRiemann.tendsto_integral_mul_of_tendsto_L2 hMs_n_mem (fun _ ↦ hΔM_mem)
      hMs_mem hΔM_mem hMs_tend (by simp)
    have h0 : ∀ n, ∫ ω, Ms_n n ω * ΔM ω ∂P = 0 := fun n ↦ by
      have hrew : ∀ ω, Ms_n n ω * ΔM ω =
          Z' s x ω * ΔM ω - Z' ⟨0, le_rfl, hT.le⟩ x ω * ΔM ω -
            (((s : ℝ) - (0 : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
              ∑ k : Fin (n + 1), (Z' (leftGridPt hs0 n k) (A x) ω * ΔM ω) := by
        intro ω; dsimp only [Ms_n]
        have hsum_mul : (∑ k : Fin (n + 1), Z' (leftGridPt hs0 n k) (A x) ω) * ΔM ω =
            ∑ k : Fin (n + 1), Z' (leftGridPt hs0 n k) (A x) ω * ΔM ω := Finset.sum_mul _ _ _
        linear_combination -(((s : ℝ) - (0 : ℝ)) / ((n + 1 : ℕ) : ℝ)) * hsum_mul
      simp_rw [hrew]
      have hs_int : Integrable (fun ω ↦ Z' s x ω * ΔM ω) P :=
        (hZ'_mem s x).integrable_mul hΔM_mem
      have h0_int : Integrable (fun ω ↦ Z' ⟨0, le_rfl, hT.le⟩ x ω * ΔM ω) P :=
        (hZ'_mem ⟨0, le_rfl, hT.le⟩ x).integrable_mul hΔM_mem
      have hk_int : ∀ k : Fin (n + 1),
          Integrable (fun ω ↦ Z' (leftGridPt hs0 n k) (A x) ω * ΔM ω) P :=
        fun k ↦ (hZ'_mem (leftGridPt hs0 n k) (A x)).integrable_mul hΔM_mem
      have hdiff_int : Integrable (fun ω ↦ Z' s x ω * ΔM ω - Z' ⟨0, le_rfl, hT.le⟩ x ω * ΔM ω) P :=
        hs_int.sub h0_int
      have hsum_int : Integrable (fun ω ↦ (((s : ℝ) - (0 : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
          ∑ k : Fin (n + 1), (Z' (leftGridPt hs0 n k) (A x) ω * ΔM ω)) P :=
        (integrable_finset_sum_real Finset.univ fun k _ ↦ hk_int k).const_mul _
      rw [integral_sub hdiff_int hsum_int, integral_sub hs_int h0_int, integral_const_mul,
        integral_finset_sum_real Finset.univ fun k _ ↦ hk_int k]
      simp [horth_past s le_rfl x, horth_past ⟨0, le_rfl, hT.le⟩ hs0 x,
        fun k ↦ horth_past (leftGridPt hs0 n k) (leftGridPt_le hs0 n k) (A x)]
    simp_rw [h0] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hΔM_sq : ∫ ω, ΔM ω ^ 2 ∂P = ((t : ℝ) - (s : ℝ)) * B x x := by
    have htend := SkorokhodRiemann.tendsto_integral_mul_of_tendsto_L2 hΔM_n_mem (fun _ ↦ hΔM_mem)
      hΔM_mem hΔM_mem hΔM_tend (by simp)
    have hcov_mid : ∀ (u : Set.Icc (0 : ℝ) T), s ≤ u → u ≤ t → ∀ y : N,
        ∫ ω, Z' u y ω * ΔM ω ∂P = ∫ q in (s : ℝ)..(u : ℝ), B x (S ((u : ℝ) - q) y) :=
      fun u hsu hut y ↦ by
        rw [hcov_Z'_ΔM u y]
        exact nuclearOUKernel_increment_cov hS0 hScont hSduhamel hB_symm hQ₀_symm hp₀_cont hp₀B
          s.2.1 hsu hut x y
    have hfin : ∀ n, ∫ ω, ΔM_n n ω * ΔM ω ∂P =
        (∫ q in (s : ℝ)..(t : ℝ), B x (S ((t : ℝ) - q) x)) -
          (((t : ℝ) - (s : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
            ∑ k : Fin (n + 1),
              ∫ q in (s : ℝ)..(leftGridPt hst n k : ℝ),
                B x (S ((leftGridPt hst n k : ℝ) - q) (A x)) := by
      intro n
      have hrew : ∀ ω, ΔM_n n ω * ΔM ω =
          Z' t x ω * ΔM ω - Z' s x ω * ΔM ω -
            (((t : ℝ) - (s : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
              ∑ k : Fin (n + 1), (Z' (leftGridPt hst n k) (A x) ω * ΔM ω) := by
        intro ω; dsimp only [ΔM_n]
        have hsum_mul : (∑ k : Fin (n + 1), Z' (leftGridPt hst n k) (A x) ω) * ΔM ω =
            ∑ k : Fin (n + 1), Z' (leftGridPt hst n k) (A x) ω * ΔM ω := Finset.sum_mul _ _ _
        linear_combination -(((t : ℝ) - (s : ℝ)) / ((n + 1 : ℕ) : ℝ)) * hsum_mul
      simp_rw [hrew]
      have ht_int : Integrable (fun ω ↦ Z' t x ω * ΔM ω) P :=
        (hZ'_mem t x).integrable_mul hΔM_mem
      have hs_int : Integrable (fun ω ↦ Z' s x ω * ΔM ω) P :=
        (hZ'_mem s x).integrable_mul hΔM_mem
      have hk_int : ∀ k : Fin (n + 1),
          Integrable (fun ω ↦ Z' (leftGridPt hst n k) (A x) ω * ΔM ω) P :=
        fun k ↦ (hZ'_mem (leftGridPt hst n k) (A x)).integrable_mul hΔM_mem
      have hdiff_int : Integrable (fun ω ↦ Z' t x ω * ΔM ω - Z' s x ω * ΔM ω) P :=
        ht_int.sub hs_int
      have hsum_int : Integrable (fun ω ↦ (((t : ℝ) - (s : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
          ∑ k : Fin (n + 1), (Z' (leftGridPt hst n k) (A x) ω * ΔM ω)) P :=
        (integrable_finset_sum_real Finset.univ fun k _ ↦ hk_int k).const_mul _
      rw [integral_sub hdiff_int hsum_int, integral_sub ht_int hs_int, integral_const_mul,
        integral_finset_sum_real Finset.univ fun k _ ↦ hk_int k,
        hcov_mid t hst le_rfl x, horth_past s le_rfl x, sub_zero]
      congr 2
      refine Finset.sum_congr rfl fun k _ ↦
        hcov_mid (leftGridPt hst n k) (leftGridPt_ge hst n k) (leftGridPt_le hst n k) (A x)
    have hriem := SkorokhodRiemann.tendsto_leftRiemannSum_continuousOn hst
      (continuousOn_bilinear_semigroup_int (A := A) (B := B) hScont x)
    have hrhs_tend := (tendsto_const_nhds (x :=
      ∫ q in (s : ℝ)..(t : ℝ), B x (S ((t : ℝ) - q) x))).sub hriem
    rw [nuclearOUKernel_increment_var hS0 hScont hSduhamel (B := B) hst x] at hrhs_tend
    simp_rw [hfin] at htend
    have hsq_eq : (∫ ω, ΔM ω ^ 2 ∂P) = ∫ ω, ΔM ω * ΔM ω ∂P := by simp_rw [sq]
    rw [hsq_eq]
    exact tendsto_nhds_unique htend hrhs_tend
  exact ⟨hMs_mem, hΔM_mem, hΔM_mean, horth_past, horth_Ms, hΔM_sq⟩

end MomentHelpers

end PaperLib.ProbabilityTheory
