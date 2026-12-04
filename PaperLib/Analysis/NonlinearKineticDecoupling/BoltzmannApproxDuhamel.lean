module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannApproxStep
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# One-Dimensional AC Chain Rules, Initial Regularization, and Global Glued Damped Solutions

Reusable one-dimensional absolutely continuous chain rules, smooth Gaussian-regularized
approximations of DiPerna–Lions Boltzmann initial data, and global glued mild solutions to the
truncated, four-fold symmetric damped Boltzmann equation on $[0, \infty)$.

## Main declarations

- One-dimensional calculus: `MeasureTheory.integral_deriv_comp_of_eq_add_integral_pos`,
  `MeasureTheory.integral_derivWithin_comp_of_eq_add_integral`.
- Initial regularization: `MeasureTheory.boltzmannInitApprox`,
  `MeasureTheory.boltzmannInitApprox_apply`, `MeasureTheory.boltzmannInitApprox_props`.
- Global glued mild solution: `MeasureTheory.dampedSliceInit`,
  `MeasureTheory.dampedSliceInit_zero`, `MeasureTheory.dampedSliceInit_succ`,
  `MeasureTheory.dampedGlobalSol`, `MeasureTheory.dampedGlobalSol_apply`,
  `MeasureTheory.quad_weight_le_galilean`, `MeasureTheory.galilean_weight_le_quad`,
  `MeasureTheory.dampedGlobalSol_basic`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### Section 1: One-Dimensional AC Chain Rule -/

section OneDimAC

/-- One-dimensional AC chain rule for $C^1$ functions on $(0, \infty)$ applied to strictly positive
indefinite integrals. -/
theorem integral_deriv_comp_of_eq_add_integral_pos {a b : ℝ} (hab : a ≤ b)
    {u q β : ℝ → ℝ} (hq : IntervalIntegrable q volume a b)
    (hu : ∀ t ∈ Set.Icc a b, u t = u a + ∫ s in a..t, q s)
    (hu_pos : ∀ t ∈ Set.Icc a b, 0 < u t)
    (hβ : ContDiffOn ℝ 1 β (Set.Ioi 0)) :
    β (u b) - β (u a) = ∫ s in a..b, deriv β (u s) * q s := by
  have hu_cont : ContinuousOn u (Set.Icc a b) :=
    (continuousOn_const.add (Set.uIcc_of_le hab ▸
      intervalIntegral.continuousOn_primitive_interval' hq Set.left_mem_uIcc)).congr hu
  have hne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab⟩
  obtain ⟨t_min, ht_min, hmin⟩ := isCompact_Icc.exists_isMinOn hne hu_cont
  obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hu_cont
  let m := u t_min
  let M := u t_max
  have hm_pos : 0 < m := hu_pos t_min ht_min
  have hmin_le : ∀ t ∈ Set.Icc a b, m ≤ u t := fun t ht ↦ hmin ht
  have hmax_le : ∀ t ∈ Set.Icc a b, u t ≤ M := fun t ht ↦ hmax ht
  have hmM : m ≤ M := hmin_le t_max ht_max
  let K : Set ℝ := Set.Icc (m / 2) (M + m / 2)
  have hK_sub : K ⊆ Set.Ioi 0 := fun x hx ↦ by
    change 0 < x; have hx1 : m / 2 ≤ x := hx.1; linarith
  have hβ'_cont : ContinuousOn (deriv β) (Set.Ioi 0) :=
    (hβ.continuousOn_derivWithin (uniqueDiffOn_Ioi (0 : ℝ)) le_rfl).congr fun x hx ↦
      (derivWithin_of_isOpen isOpen_Ioi hx).symm
  have hβ'_K : ContinuousOn (deriv β) K := hβ'_cont.mono hK_sub
  obtain ⟨xC, _, hxC⟩ := isCompact_Icc.exists_isMaxOn
    (⟨m, by dsimp only [K]; constructor <;> linarith⟩ : K.Nonempty) hβ'_K.abs
  let C : ℝ := |deriv β xC| + 1
  have hC_pos : 0 < C := by positivity
  have hβ'_bdd : ∀ x ∈ K, |deriv β x| ≤ C := fun x hx ↦
    (hxC hx).trans (by dsimp only [C]; linarith)
  have hβ'u_cont : ContinuousOn (fun s ↦ deriv β (u s)) (Set.Icc a b) :=
    hβ'_cont.comp hu_cont fun s hs ↦ hu_pos s hs
  have hprod_int : IntervalIntegrable (fun s ↦ deriv β (u s) * q s) volume a b :=
    hq.continuousOn_mul (Set.uIcc_of_le hab ▸ hβ'u_cont)
  suffices hzero : ∀ η : ℝ, 0 < η →
      |(β (u b) - β (u a)) - ∫ s in a..b, deriv β (u s) * q s| < η by
    by_contra hne'
    exact lt_irrefl _ (hzero _ (abs_pos.mpr (sub_ne_zero.mpr hne')))
  intro η hη
  let Q := (∫ s in Set.Ioc a b, |q s|) + 1
  have hQ_pos : 0 < Q := by
    have : 0 ≤ ∫ s in Set.Ioc a b, |q s| := integral_nonneg fun _ ↦ abs_nonneg _
    dsimp only [Q]; linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
    (hβ.continuousOn.continuousAt (isOpen_Ioi.mem_nhds (hu_pos b (Set.right_mem_Icc.mpr hab))))
    (η / 3) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hβ'_K) (η / (3 * Q)) (by positivity)
  let δ : ℝ := min (min (m / 4) (δ₁ / 2)) (min (δ₂ / 2) (η / (4 * C)))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hq_ind : Integrable ((Set.Ioc a b).indicator q) volume :=
    hq.1.integrable_indicator measurableSet_Ioc
  obtain ⟨g, _, hg_approx, hg_cont, hg_int⟩ :=
    hq_ind.exists_hasCompactSupport_integral_sub_le hδ_pos
  have hg_L1 : (∫ s in Set.Ioc a b, |q s - g s|) ≤ δ :=
    (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [Pi.sub_apply, indicator_of_mem hs, Real.norm_eq_abs]).symm.le.trans
      ((setIntegral_le_integral (hq_ind.sub hg_int).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)).trans hg_approx)
  let ug : ℝ → ℝ := fun t ↦ u a + ∫ s in a..t, g s
  have hug_cont : ContinuousOn ug (Set.Icc a b) :=
    continuousOn_const.add (Set.uIcc_of_le hab ▸
      intervalIntegral.continuousOn_primitive_interval'
        (hg_cont.intervalIntegrable a b) Set.left_mem_uIcc)
  have hug_diff : ∀ t ∈ Set.Icc a b, |ug t - u t| ≤ δ := fun t ht ↦ by
    rw [hu t ht]; dsimp only [ug]
    rw [show u a + (∫ s in a..t, g s) - (u a + ∫ s in a..t, q s) =
        (∫ s in a..t, g s) - ∫ s in a..t, q s by ring,
      ← intervalIntegral.integral_sub (hg_cont.intervalIntegrable a t)
        (hq.mono_set (Set.uIcc_subset_uIcc_left (Set.uIcc_of_le hab ▸ ht))),
      intervalIntegral.integral_of_le ht.1]
    calc |∫ s in Set.Ioc a t, (g s - q s)|
        ≤ ∫ s in Set.Ioc a t, |g s - q s| := abs_integral_le_integral_abs
      _ = ∫ s in Set.Ioc a t, |q s - g s| := by congr 1; ext s; exact abs_sub_comm _ _
      _ ≤ ∫ s in Set.Ioc a b, |q s - g s| :=
          setIntegral_mono_set (hq.1.sub hg_cont.integrableOn_Ioc).abs
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall (Set.Ioc_subset_Ioc_right ht.2))
      _ ≤ δ := hg_L1
  have hug_K : ∀ t ∈ Set.Icc a b, ug t ∈ K := fun t ht ↦ by
    have h1 := abs_le.mp (hug_diff t ht)
    have hδm : δ ≤ m / 4 := (min_le_left _ _).trans (min_le_left _ _)
    exact ⟨by linarith [hmin_le t ht], by linarith [hmax_le t ht]⟩
  have hu_K : ∀ t ∈ Set.Icc a b, u t ∈ K := fun t ht ↦
    ⟨by linarith [hmin_le t ht], by linarith [hmax_le t ht]⟩
  have hβ'ug_cont : ContinuousOn (fun s ↦ deriv β (ug s)) (Set.Icc a b) :=
    hβ'_cont.comp hug_cont fun s hs ↦ hK_sub (hug_K s hs)
  have hFTC : ∫ s in a..b, deriv β (ug s) * g s = β (ug b) - β (u a) := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := β ∘ ug)
      (f' := fun s ↦ deriv β (ug s) * g s) (fun s hs ↦ ?_)
      ((hβ'ug_cont.mul hg_cont.continuousOn).intervalIntegrable_of_Icc hab)
    · simpa [ug] using h1
    · rw [Set.uIcc_of_le hab] at hs
      have hdg : HasDerivAt ug (g s) s := by
        simpa [ug] using (intervalIntegral.integral_hasDerivAt_right
          (hg_cont.intervalIntegrable a s)
          (hg_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hg_cont.continuousAt).const_add (u a)
      have hdβ : HasDerivAt β (deriv β (ug s)) (ug s) :=
        ((hβ.differentiableOn one_ne_zero (ug s) (hK_sub (hug_K s hs))).differentiableAt
          (isOpen_Ioi.mem_nhds (hK_sub (hug_K s hs)))).hasDerivAt
      exact hdβ.comp s hdg
  have hterm1 : |β (u b) - β (ug b)| < η / 3 := by
    have hdist : dist (ug b) (u b) < δ₁ := by
      rw [Real.dist_eq]
      exact (hug_diff b (Set.right_mem_Icc.mpr hab)).trans_lt
        (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith))
    simpa [Real.dist_eq, abs_sub_comm] using hδ₁ hdist
  have hi2 : IntervalIntegrable (fun s ↦ deriv β (ug s) * q s) volume a b :=
    hq.continuousOn_mul (Set.uIcc_of_le hab ▸ hβ'ug_cont)
  have hi1 : IntervalIntegrable (fun s ↦ deriv β (ug s) * g s) volume a b :=
    (hβ'ug_cont.mul hg_cont.continuousOn).intervalIntegrable_of_Icc hab
  have hterm2 : |∫ s in a..b, deriv β (ug s) * (g s - q s)| ≤ C * δ := by
    rw [intervalIntegral.integral_of_le hab]
    calc |∫ s in Set.Ioc a b, deriv β (ug s) * (g s - q s)|
        ≤ ∫ s in Set.Ioc a b, |deriv β (ug s) * (g s - q s)| := abs_integral_le_integral_abs
      _ ≤ ∫ s in Set.Ioc a b, C * |q s - g s| := by
          refine setIntegral_mono_on
            (((hg_cont.intervalIntegrable a b).sub hq).continuousOn_mul
              (Set.uIcc_of_le hab ▸ hβ'ug_cont)).1.abs
            ((hq.1.sub hg_cont.integrableOn_Ioc).abs.const_mul C) measurableSet_Ioc fun s hs ↦ ?_
          rw [abs_mul, abs_sub_comm (g s) (q s)]
          exact mul_le_mul_of_nonneg_right (hβ'_bdd _ (hug_K s (Set.Ioc_subset_Icc_self hs)))
            (abs_nonneg _)
      _ = C * ∫ s in Set.Ioc a b, |q s - g s| := integral_const_mul _ _
      _ ≤ C * δ := mul_le_mul_of_nonneg_left hg_L1 hC_pos.le
  have hterm3 : |∫ s in a..b, (deriv β (ug s) - deriv β (u s)) * q s| ≤
      (η / (3 * Q)) * ∫ s in Set.Ioc a b, |q s| := by
    rw [intervalIntegral.integral_of_le hab]
    calc |∫ s in Set.Ioc a b, (deriv β (ug s) - deriv β (u s)) * q s|
        ≤ ∫ s in Set.Ioc a b, |(deriv β (ug s) - deriv β (u s)) * q s| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ s in Set.Ioc a b, (η / (3 * Q)) * |q s| := by
          refine setIntegral_mono_on
            (hq.continuousOn_mul (Set.uIcc_of_le hab ▸ (hβ'ug_cont.sub hβ'u_cont))).1.abs
            (hq.1.abs.const_mul _) measurableSet_Ioc fun s hs ↦ ?_
          rw [abs_mul]
          have hs' := Set.Ioc_subset_Icc_self hs
          have hdist : dist (ug s) (u s) < δ₂ := by
            rw [Real.dist_eq]
            exact (hug_diff s hs').trans_lt
              (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith))
          have hd := hδ₂ (ug s) (hug_K s hs') (u s) (hu_K s hs') hdist
          rw [Real.dist_eq] at hd
          exact mul_le_mul_of_nonneg_right hd.le (abs_nonneg _)
      _ = (η / (3 * Q)) * ∫ s in Set.Ioc a b, |q s| := integral_const_mul _ _
  have hsplit : (β (u b) - β (u a)) - ∫ s in a..b, deriv β (u s) * q s =
      (β (u b) - β (ug b)) + (∫ s in a..b, deriv β (ug s) * (g s - q s)) +
        (∫ s in a..b, (deriv β (ug s) - deriv β (u s)) * q s) := by
    have he1 : (∫ s in a..b, deriv β (ug s) * (g s - q s)) =
        (∫ s in a..b, deriv β (ug s) * g s) - ∫ s in a..b, deriv β (ug s) * q s := by
      rw [← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have he2 : (∫ s in a..b, (deriv β (ug s) - deriv β (u s)) * q s) =
        (∫ s in a..b, deriv β (ug s) * q s) - ∫ s in a..b, deriv β (u s) * q s := by
      rw [← intervalIntegral.integral_sub hi2 hprod_int]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [he1, he2, hFTC]; ring
  rw [hsplit]
  have hCδ : C * δ ≤ η / 4 :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hC_pos.le).trans_eq
      (by field_simp [hC_pos.ne'])
  have hQη : (η / (3 * Q)) * ∫ s in Set.Ioc a b, |q s| < η / 3 :=
    (mul_lt_mul_of_pos_left (by dsimp only [Q]; linarith : (∫ s in Set.Ioc a b, |q s|) < Q)
      (by positivity)).trans_eq (by field_simp [hQ_pos.ne'])
  calc |(β (u b) - β (ug b)) + (∫ s in a..b, deriv β (ug s) * (g s - q s)) +
          (∫ s in a..b, (deriv β (ug s) - deriv β (u s)) * q s)|
      ≤ |(β (u b) - β (ug b)) + (∫ s in a..b, deriv β (ug s) * (g s - q s))| +
          |∫ s in a..b, (deriv β (ug s) - deriv β (u s)) * q s| := abs_add_le _ _
    _ ≤ |β (u b) - β (ug b)| + |∫ s in a..b, deriv β (ug s) * (g s - q s)| +
          |∫ s in a..b, (deriv β (ug s) - deriv β (u s)) * q s| := by gcongr; exact abs_add_le _ _
    _ < η / 3 + η / 4 + η / 3 := by linarith
    _ < η := by linarith

/-- One-dimensional AC chain rule for $C^1$ functions on $[0, \infty)$ applied to nonnegative
indefinite integrals. -/
theorem integral_derivWithin_comp_of_eq_add_integral {a b : ℝ} (hab : a ≤ b)
    {u q β : ℝ → ℝ} (hq : IntervalIntegrable q volume a b)
    (hu : ∀ t ∈ Set.Icc a b, u t = u a + ∫ s in a..t, q s)
    (hu_nn : ∀ t ∈ Set.Icc a b, 0 ≤ u t)
    (hβ : ContDiffOn ℝ 1 β (Set.Ici 0)) :
    β (u b) - β (u a) = ∫ s in a..b, derivWithin β (Set.Ici 0) (u s) * q s := by
  have hshift : ∀ k : ℕ,
      β (u b + ((k : ℝ) + 1)⁻¹) - β (u a + ((k : ℝ) + 1)⁻¹) =
        ∫ s in a..b, derivWithin β (Set.Ici 0) (u s + ((k : ℝ) + 1)⁻¹) * q s := fun k ↦ by
    have hε : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
    rw [integral_deriv_comp_of_eq_add_integral_pos hab hq (u := fun t ↦ u t + ((k : ℝ) + 1)⁻¹)
      (fun t ht ↦ by rw [hu t ht]; ring) (fun t ht ↦ by linarith [hu_nn t ht])
      (hβ.mono Set.Ioi_subset_Ici_self)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab] at hs
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds (by linarith [hu_nn s hs]))]
  have hinv_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht_ici : ∀ x : ℝ, 0 ≤ x →
      Tendsto (fun k : ℕ ↦ x + ((k : ℝ) + 1)⁻¹) atTop (𝓝[Set.Ici 0] x) := fun x hx ↦
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using tendsto_const_nhds.add hinv_lim)
      (Eventually.of_forall fun k ↦ by
        change 0 ≤ x + ((k : ℝ) + 1)⁻¹; linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity])
  have hLHS : Tendsto (fun k : ℕ ↦ β (u b + ((k : ℝ) + 1)⁻¹) - β (u a + ((k : ℝ) + 1)⁻¹))
      atTop (𝓝 (β (u b) - β (u a))) :=
    ((hβ.continuousOn _ (hu_nn b (Set.right_mem_Icc.mpr hab))).tendsto.comp
      (ht_ici _ (hu_nn b (Set.right_mem_Icc.mpr hab)))).sub
      ((hβ.continuousOn _ (hu_nn a (Set.left_mem_Icc.mpr hab))).tendsto.comp
        (ht_ici _ (hu_nn a (Set.left_mem_Icc.mpr hab))))
  have hu_cont : ContinuousOn u (Set.Icc a b) :=
    (continuousOn_const.add (Set.uIcc_of_le hab ▸
      intervalIntegral.continuousOn_primitive_interval' hq Set.left_mem_uIcc)).congr hu
  obtain ⟨t_max, _, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, Set.left_mem_Icc.mpr hab⟩ hu_cont
  let M := max (u t_max) 0
  have hβ'_cont : ContinuousOn (derivWithin β (Set.Ici 0)) (Set.Ici 0) :=
    hβ.continuousOn_derivWithin (uniqueDiffOn_Ici (0 : ℝ)) le_rfl
  obtain ⟨xC, _, hxC⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, Set.left_mem_Icc.mpr (by dsimp only [M]; linarith [le_max_right (u t_max) 0])⟩ :
      (Set.Icc 0 (M + 1)).Nonempty)
    ((hβ'_cont.mono fun _ (hx : _ ∈ Set.Icc (0 : ℝ) (M + 1)) ↦ hx.1).abs)
  let C : ℝ := |derivWithin β (Set.Ici 0) xC|
  have hRHS : Tendsto (fun k : ℕ ↦
        ∫ s in a..b, derivWithin β (Set.Ici 0) (u s + ((k : ℝ) + 1)⁻¹) * q s)
      atTop (𝓝 (∫ s in a..b, derivWithin β (Set.Ici 0) (u s) * q s)) := by
    simp_rw [intervalIntegral.integral_of_le hab]
    refine tendsto_integral_of_dominated_convergence (fun s ↦ C * |q s|) ?_
      (hq.1.abs.const_mul C) ?_ ?_
    · intro k
      have hck : ContinuousOn (fun s ↦ derivWithin β (Set.Ici 0) (u s + ((k : ℝ) + 1)⁻¹))
          (Set.Icc a b) :=
        hβ'_cont.comp (hu_cont.add continuousOn_const) fun s hs ↦ by
          change 0 ≤ u s + ((k : ℝ) + 1)⁻¹
          linarith [hu_nn s hs, show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity]
      exact ((hck.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
        hq.1.aestronglyMeasurable
    · intro k
      refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
      have hs' := Set.Ioc_subset_Icc_self hs
      have hmax' : u s ≤ u t_max := hmax hs'
      have hinv1 : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hmem : u s + ((k : ℝ) + 1)⁻¹ ∈ Set.Icc 0 (M + 1) :=
        ⟨by linarith [hu_nn s hs', show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity],
          by dsimp only [M]; linarith [le_max_left (u t_max) 0]⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hxC hmem) (abs_nonneg _)
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
      have hs' := Set.Ioc_subset_Icc_self hs
      exact ((hβ'_cont (u s) (hu_nn s hs')).tendsto.comp (ht_ici _ (hu_nn s hs'))).mul_const (q s)
  exact tendsto_nhds_unique hLHS (by simpa only [hshift] using hRHS)

end OneDimAC

/-! ### Section 2: Exponential Weights and Initial Regularization -/

section InitialRegularization

variable {d : ℕ}

private lemma exp_neg_sq_le_exp_one_mul_exp_neg (r : ℝ) :
    Real.exp (-(r ^ 2)) ≤ Real.exp 1 * Real.exp (-r) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (r - 1 / 2)])

private lemma integrable_quad_mul_exp_neg_sq_phase (d : ℕ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))) volume := by
  have h1 := integrable_quad_mul_exp_neg_norm d
  have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (Real.exp 1) ^ 2 *
        (((1 + ‖p.1‖ ^ 2) * Real.exp (-‖p.1‖)) * ((1 + ‖p.2‖ ^ 2) * Real.exp (-‖p.2‖))))
      volume := by
    rw [Measure.volume_eq_prod]; exact (h1.mul_prod h1).const_mul _
  refine hdom.mono' ((by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)))).aestronglyMeasurable)
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp : Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) ≤
      (Real.exp 1) ^ 2 * (Real.exp (-‖p.1‖) * Real.exp (-‖p.2‖)) := by
    rw [neg_add, Real.exp_add]
    calc Real.exp (-(‖p.1‖ ^ 2)) * Real.exp (-(‖p.2‖ ^ 2))
        ≤ (Real.exp 1 * Real.exp (-‖p.1‖)) * (Real.exp 1 * Real.exp (-‖p.2‖)) :=
          mul_le_mul (exp_neg_sq_le_exp_one_mul_exp_neg _) (exp_neg_sq_le_exp_one_mul_exp_neg _)
            (Real.exp_pos _).le (by positivity)
      _ = (Real.exp 1) ^ 2 * (Real.exp (-‖p.1‖) * Real.exp (-‖p.2‖)) := by ring
  have hpoly : 1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ (1 + ‖p.1‖ ^ 2) * (1 + ‖p.2‖ ^ 2) := by
    nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
  calc (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))
      ≤ ((1 + ‖p.1‖ ^ 2) * (1 + ‖p.2‖ ^ 2)) *
          ((Real.exp 1) ^ 2 * (Real.exp (-‖p.1‖) * Real.exp (-‖p.2‖))) :=
        mul_le_mul hpoly hexp (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- Strictly positive, rapidly decaying regularization of DiPerna–Lions initial data $f_0$. -/
noncomputable def boltzmannInitApprox
    (f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (x v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (if ‖x‖ ^ 2 + ‖v‖ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 then min (f₀ x v) ((n : ℝ) + 1) else 0) +
    ((n : ℝ) + 1)⁻¹ * Real.exp (-(‖x‖ ^ 2 + ‖v‖ ^ 2))

/-- Pointwise formula for the regularized initial datum `boltzmannInitApprox`. -/
lemma boltzmannInitApprox_apply
    (f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    boltzmannInitApprox f₀ n x v =
      (if ‖x‖ ^ 2 + ‖v‖ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 then min (f₀ x v) ((n : ℝ) + 1) else 0) +
        ((n : ℝ) + 1)⁻¹ * Real.exp (-(‖x‖ ^ 2 + ‖v‖ ^ 2)) := rfl

/-- Quantitative bounds and $L^1$, mass, momentum, second-moment, and entropy convergence for
`boltzmannInitApprox`. -/
theorem boltzmannInitApprox_props
    {f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀_meas : Measurable (Function.uncurry f₀))
    (hf₀_nn : ∀ x v, 0 ≤ f₀ x v)
    (hf₀_fin : boltzmannInitialBound f₀ < ⊤) :
    (∀ n : ℕ, Measurable (Function.uncurry (boltzmannInitApprox f₀ n))) ∧
    (∀ (n : ℕ) x v, ((n : ℝ) + 1)⁻¹ * Real.exp (-(‖x‖ ^ 2 + ‖v‖ ^ 2)) ≤
      boltzmannInitApprox f₀ n x v) ∧
    (∀ (n : ℕ) x v, boltzmannInitApprox f₀ n x v ≤
      (((n : ℝ) + 1) * Real.exp ((n : ℝ) + 1) + Real.exp 1) * Real.exp (-‖v‖)) ∧
    (∀ n : ℕ, Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * boltzmannInitApprox f₀ n p.1 p.2) volume) ∧
    Tendsto (fun n ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      |boltzmannInitApprox f₀ n p.1 p.2 - f₀ p.1 p.2|) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      boltzmannInitApprox f₀ n p.1 p.2) atTop
      (𝓝 (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f₀ p.1 p.2)) ∧
    Tendsto (fun n ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      boltzmannInitApprox f₀ n p.1 p.2 • p.2) atTop
      (𝓝 (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f₀ p.1 p.2 • p.2)) ∧
    Tendsto (fun n ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * boltzmannInitApprox f₀ n p.1 p.2) atTop
      (𝓝 (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f₀ p.1 p.2)) ∧
    Tendsto (fun n ↦ phaseBoltzmannHFunctional (boltzmannInitApprox f₀ n)) atTop
      (𝓝 (phaseBoltzmannHFunctional f₀)) := by
  have hE0_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f₀ p.1 p.2 * (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + |Real.log (f₀ p.1 p.2)|)) volume := by
    have hq_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := (by fun_prop : Continuous _).measurable
    refine ⟨(hf₀_meas.mul (hq_meas.add (continuous_abs.measurable.comp
      hf₀_meas.log))).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖f₀ p.1 p.2 * (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + |Real.log (f₀ p.1 p.2)|)‖ₑ) =
        fun p ↦ ENNReal.ofReal
          (f₀ p.1 p.2 * (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + |Real.log (f₀ p.1 p.2)|)) := by
      ext p; exact Real.eNorm_eq_ofReal (mul_nonneg (hf₀_nn p.1 p.2) (by positivity))
    rw [hcongr, ← boltzmannInitialBound_def]; exact hf₀_fin
  have hdom_all : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      2 * (f₀ p.1 p.2 * (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + |Real.log (f₀ p.1 p.2)|)) +
        (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))) volume :=
    (hE0_int.const_mul 2).add (integrable_quad_mul_exp_neg_sq_phase d)
  have hmeas : ∀ n : ℕ, Measurable (Function.uncurry (boltzmannInitApprox f₀ n)) := fun n ↦ by
    have hs : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ ((n : ℝ) + 1) ^ 2} :=
      measurableSet_le (by fun_prop : Continuous _).measurable measurable_const
    exact (Measurable.ite hs (hf₀_meas.min measurable_const) measurable_const).add
      (by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ((n : ℝ) + 1)⁻¹ * Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)))).measurable
  have hcut_nn : ∀ (n : ℕ) x v,
      0 ≤ (if ‖x‖ ^ 2 + ‖v‖ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 then min (f₀ x v) ((n : ℝ) + 1) else 0) := by
    intro n x v; split_ifs
    · exact le_min (hf₀_nn x v) (by positivity)
    · exact le_rfl
  have hcut_le : ∀ (n : ℕ) x v,
      (if ‖x‖ ^ 2 + ‖v‖ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 then min (f₀ x v) ((n : ℝ) + 1) else 0) ≤
        f₀ x v := by
    intro n x v; split_ifs
    · exact min_le_left _ _
    · exact hf₀_nn x v
  have hlo : ∀ (n : ℕ) x v, ((n : ℝ) + 1)⁻¹ * Real.exp (-(‖x‖ ^ 2 + ‖v‖ ^ 2)) ≤
      boltzmannInitApprox f₀ n x v := fun n x v ↦ by
    dsimp only [boltzmannInitApprox]; linarith [hcut_nn n x v]
  have hnn : ∀ (n : ℕ) x v, 0 ≤ boltzmannInitApprox f₀ n x v := fun n x v ↦
    le_trans (by positivity) (hlo n x v)
  have hhi : ∀ (n : ℕ) x v, boltzmannInitApprox f₀ n x v ≤
      (((n : ℝ) + 1) * Real.exp ((n : ℝ) + 1) + Real.exp 1) * Real.exp (-‖v‖) := fun n x v ↦ by
    set R : ℝ := (n : ℝ) + 1
    have hR : 1 ≤ R := by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : (if ‖x‖ ^ 2 + ‖v‖ ^ 2 ≤ R ^ 2 then min (f₀ x v) R else 0) ≤
        R * Real.exp R * Real.exp (-‖v‖) := by
      split_ifs with hle
      · have hv_le : ‖v‖ ≤ R := by
          have : ‖v‖ ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg ‖x‖]
          nlinarith [norm_nonneg v, sq_nonneg (‖v‖ - R)]
        calc min (f₀ x v) R ≤ R := min_le_right _ _
          _ = R * (Real.exp ‖v‖ * Real.exp (-‖v‖)) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          _ ≤ R * (Real.exp R * Real.exp (-‖v‖)) := by gcongr
          _ = R * Real.exp R * Real.exp (-‖v‖) := by ring
      · positivity
    have h2 : R⁻¹ * Real.exp (-(‖x‖ ^ 2 + ‖v‖ ^ 2)) ≤ Real.exp 1 * Real.exp (-‖v‖) := by
      have hexp : Real.exp (-(‖x‖ ^ 2 + ‖v‖ ^ 2)) ≤ Real.exp (-(‖v‖ ^ 2)) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖x‖])
      calc R⁻¹ * Real.exp (-(‖x‖ ^ 2 + ‖v‖ ^ 2))
          ≤ 1 * Real.exp (-(‖v‖ ^ 2)) :=
            mul_le_mul (inv_le_one_of_one_le₀ hR) hexp (Real.exp_pos _).le zero_le_one
        _ ≤ Real.exp 1 * Real.exp (-‖v‖) := by
            rw [one_mul]; exact exp_neg_sq_le_exp_one_mul_exp_neg _
    dsimp only [boltzmannInitApprox]; linarith
  have hle_dom : ∀ (n : ℕ) x v, boltzmannInitApprox f₀ n x v ≤
      f₀ x v + Real.exp (-(‖x‖ ^ 2 + ‖v‖ ^ 2)) := fun n x v ↦ by
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp only [boltzmannInitApprox]
    nlinarith [hcut_le n x v, Real.exp_pos (-(‖x‖ ^ 2 + ‖v‖ ^ 2))]
  have hpt : ∀ x v, Tendsto (fun n ↦ boltzmannInitApprox f₀ n x v) atTop (𝓝 (f₀ x v)) := by
    intro x v
    have h1 : Tendsto (fun n : ℕ ↦ if ‖x‖ ^ 2 + ‖v‖ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 then
        min (f₀ x v) ((n : ℝ) + 1) else 0) atTop (𝓝 (f₀ x v)) := by
      obtain ⟨N, hN⟩ := exists_nat_ge (max (‖x‖ ^ 2 + ‖v‖ ^ 2) (f₀ x v))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hR : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hge : max (‖x‖ ^ 2 + ‖v‖ ^ 2) (f₀ x v) ≤ (n : ℝ) + 1 :=
        hN.trans (by linarith [Nat.cast_le (α := ℝ).mpr hn])
      have hsq : ‖x‖ ^ 2 + ‖v‖ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 :=
        ((le_max_left _ _).trans hge).trans (by nlinarith)
      simp [hsq, min_eq_left ((le_max_right _ _).trans hge)]
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * Real.exp (-(‖x‖ ^ 2 + ‖v‖ ^ 2)))
        atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      simpa only [zero_mul] using hinv.mul_const (Real.exp (-(‖x‖ ^ 2 + ‖v‖ ^ 2)))
    simpa [boltzmannInitApprox] using h1.add h2
  have hquad_le : ∀ (n : ℕ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * boltzmannInitApprox f₀ n p.1 p.2 ≤
        2 * (f₀ p.1 p.2 * (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + |Real.log (f₀ p.1 p.2)|)) +
          (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) := fun n p ↦ by
    nlinarith [hle_dom n p.1 p.2, hf₀_nn p.1 p.2, abs_nonneg (Real.log (f₀ p.1 p.2)),
      sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
  have hquad_int : ∀ n : ℕ,
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * boltzmannInitApprox f₀ n p.1 p.2) volume := fun n ↦
    hdom_all.mono'
      (((by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)).measurable.mul (hmeas n)).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hnn n p.1 p.2))]; exact hquad_le n p)
  refine ⟨hmeas, hlo, hhi, hquad_int, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : (0 : ℝ) = ∫ _p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), (0 : ℝ) := by
      simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence _
      (fun n ↦ (continuous_abs.measurable.comp ((hmeas n).sub hf₀_meas)).aestronglyMeasurable)
      hdom_all
      (fun n ↦ Eventually.of_forall fun p ↦ ?_)
      (Eventually.of_forall fun p ↦ by simpa using ((hpt p.1 p.2).sub_const (f₀ p.1 p.2)).abs)
    rw [Real.norm_eq_abs, abs_abs]
    have htri := abs_sub (boltzmannInitApprox f₀ n p.1 p.2) (f₀ p.1 p.2)
    rw [abs_of_nonneg (hnn n p.1 p.2), abs_of_nonneg (hf₀_nn p.1 p.2)] at htri
    nlinarith [hle_dom n p.1 p.2, hf₀_nn p.1 p.2, abs_nonneg (Real.log (f₀ p.1 p.2)),
      sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖, Real.exp_pos (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))]
  · refine tendsto_integral_of_dominated_convergence _ (fun n ↦ (hmeas n).aestronglyMeasurable)
      hdom_all (fun n ↦ Eventually.of_forall fun p ↦ ?_) (Eventually.of_forall fun p ↦ hpt p.1 p.2)
    rw [Real.norm_of_nonneg (hnn n p.1 p.2)]
    exact (by nlinarith [hnn n p.1 p.2, sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖] :
      boltzmannInitApprox f₀ n p.1 p.2 ≤
        (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * boltzmannInitApprox f₀ n p.1 p.2).trans (hquad_le n p)
  · refine tendsto_integral_of_dominated_convergence _
      (fun n ↦ ((hmeas n).smul measurable_snd).aestronglyMeasurable) hdom_all
      (fun n ↦ Eventually.of_forall fun p ↦ ?_)
      (Eventually.of_forall fun p ↦ (hpt p.1 p.2).smul_const p.2)
    rw [norm_smul, Real.norm_of_nonneg (hnn n p.1 p.2)]
    have hv : ‖p.2‖ ≤ 1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
      nlinarith [sq_nonneg (‖p.2‖ - 1), sq_nonneg ‖p.1‖]
    exact ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right hv (hnn n p.1 p.2))).trans
      (hquad_le n p)
  · refine tendsto_integral_of_dominated_convergence _
      (fun n ↦ (((by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)).measurable.mul
        (hmeas n)).aestronglyMeasurable)) hdom_all (fun n ↦ Eventually.of_forall fun p ↦ ?_)
      (Eventually.of_forall fun p ↦ (hpt p.1 p.2).const_mul (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hnn n p.1 p.2))]
    exact (by nlinarith [hnn n p.1 p.2] :
      (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * boltzmannInitApprox f₀ n p.1 p.2 ≤
        (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * boltzmannInitApprox f₀ n p.1 p.2).trans (hquad_le n p)
  · simp_rw [phaseBoltzmannHFunctional_def]
    refine tendsto_integral_of_dominated_convergence _
      (fun n ↦ ((hmeas n).mul (hmeas n).log).aestronglyMeasurable) hdom_all
      (fun n ↦ Eventually.of_forall fun p ↦ ?_)
      (Eventually.of_forall fun p ↦ Real.continuous_mul_log.continuousAt.tendsto.comp (hpt p.1 p.2))
    set R : ℝ := (n : ℝ) + 1
    have hR : 1 ≤ R := by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
    set a := if ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 then min (f₀ p.1 p.2) R else 0
    set b := R⁻¹ * Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))
    have ha_nn : 0 ≤ a := hcut_nn n p.1 p.2
    have ha_le : a ≤ f₀ p.1 p.2 := hcut_le n p.1 p.2
    have hb_pos : 0 < b := by positivity
    have hb_le1 : b ≤ 1 := by
      have h1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
      have h2 : Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖])
      nlinarith [Real.exp_pos (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))]
    change ‖(a + b) * Real.log (a + b)‖ ≤ _
    rw [Real.norm_eq_abs]
    rcases le_or_gt 1 (a + b) with hge1 | hlt1
    · rw [abs_of_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hge1))]
      rcases le_or_gt a 1 with ha1 | ha_gt1
      · have hlog2 : Real.log (a + b) ≤ 1 :=
          (Real.log_le_log (by linarith) (by linarith)).trans
            ((Real.log_le_sub_one_of_pos two_pos).trans (by norm_num))
        have hb_exp : b ≤ Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) := by
          have : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
          nlinarith [Real.exp_pos (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))]
        nlinarith [hf₀_nn p.1 p.2, abs_nonneg (Real.log (f₀ p.1 p.2)),
          sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖, Real.exp_pos (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))]
      · have hlog_le : Real.log (a + b) ≤ 1 + |Real.log (f₀ p.1 p.2)| := by
          have h1 : Real.log (a + b) ≤ Real.log (2 * a) :=
            Real.log_le_log (by linarith) (by linarith)
          have h2 : Real.log (2 * a) = Real.log 2 + Real.log a :=
            Real.log_mul two_ne_zero (by linarith)
          have h3 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
          have h4 : Real.log a ≤ |Real.log (f₀ p.1 p.2)| :=
            (Real.log_le_log (by linarith) ha_le).trans (le_abs_self _)
          linarith
        have h1 : (a + b) * Real.log (a + b) ≤ 2 * f₀ p.1 p.2 * (1 + |Real.log (f₀ p.1 p.2)|) :=
          mul_le_mul (by linarith) hlog_le (Real.log_nonneg hge1) (by linarith [hf₀_nn p.1 p.2])
        nlinarith [hf₀_nn p.1 p.2, sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖,
          Real.exp_pos (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))]
    · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (Real.log_nonpos (by linarith) hlt1.le)), neg_mul_eq_mul_neg, add_mul]
      have hpart_a : a * (-Real.log (a + b)) ≤ f₀ p.1 p.2 * |Real.log (f₀ p.1 p.2)| := by
        rcases ha_nn.eq_or_lt with ha0 | ha_pos
        · rw [← ha0, zero_mul]; exact mul_nonneg (hf₀_nn p.1 p.2) (abs_nonneg _)
        · have ha_eq : a = f₀ p.1 p.2 := by
            dsimp only [a] at ha_pos ⊢
            split_ifs with hle
            · have : f₀ p.1 p.2 ≤ R := by
                by_contra hgt
                have hmin : min (f₀ p.1 p.2) R = R := min_eq_right (not_le.mp hgt).le
                dsimp only [a] at hlt1; simp [hle, hmin] at hlt1; linarith
              exact min_eq_left this
            · simp [hle] at ha_pos
          have hlog_neg : -Real.log (a + b) ≤ |Real.log (f₀ p.1 p.2)| := by
            rw [← ha_eq]
            have : Real.log a ≤ Real.log (a + b) := Real.log_le_log ha_pos (by linarith)
            linarith [neg_le_abs (Real.log a)]
          exact (mul_le_mul_of_nonneg_left hlog_neg ha_nn).trans_eq (by rw [ha_eq])
      have hpart_b : b * (-Real.log (a + b)) ≤
          (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) := by
        have h1 : -Real.log (a + b) ≤ -Real.log b := by
          linarith [Real.log_le_log hb_pos (by linarith : b ≤ a + b)]
        have h2 : -Real.log b = Real.log R + (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
          dsimp only [b]
          rw [Real.log_mul (inv_ne_zero (by linarith)) (Real.exp_pos _).ne',
            Real.log_inv, Real.log_exp]; ring
        have h3 : R⁻¹ * Real.log R ≤ 1 := by
          have : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
          rw [inv_mul_le_iff₀ (by linarith)]; linarith
        have h4 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
        calc b * (-Real.log (a + b))
            ≤ b * (-Real.log b) := mul_le_mul_of_nonneg_left h1 hb_pos.le
          _ = (R⁻¹ * Real.log R + R⁻¹ * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) *
                Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) := by rw [h2]; dsimp only [b]; ring
          _ ≤ (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) :=
                mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖])
                  (Real.exp_pos _).le
      nlinarith [hf₀_nn p.1 p.2, abs_nonneg (Real.log (f₀ p.1 p.2)),
        sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]

end InitialRegularization

/-! ### Section 3: Global Glued Damped Solutions, Conservation, and $H$-Identity -/

section GlobalDampedSolution

variable {d : ℕ}

/-- Inductively glued time-slice initial data $g_m(x, v) = f_n(m T_n, x, v)$ for the damped
Boltzmann equation. -/
noncomputable def dampedSliceInit
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  | 0 => g₀
  | m + 1 => dampedStepSol B n (dampedSliceInit B n g₀ m) (dampedStepLen d n)

/-- The zeroth time-slice initial datum agrees with the initial profile $g_0$. -/
@[simp]
lemma dampedSliceInit_zero
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    dampedSliceInit B n g₀ 0 = g₀ := rfl

/-- Recursive step equation advancing `dampedSliceInit` by one local time step `dampedStepLen`. -/
lemma dampedSliceInit_succ
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ) :
    dampedSliceInit B n g₀ (m + 1) =
      dampedStepSol B n (dampedSliceInit B n g₀ m) (dampedStepLen d n) := rfl

/-- Global glued solution to the truncated damped Boltzmann equation on $[0, \infty)$, extended by
$g_0$ for $t < 0$. -/
noncomputable def dampedGlobalSol
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if t < 0 then g₀ x v
  else
    let m : ℕ := Nat.floor (t / dampedStepLen d n)
    dampedStepSol B n (dampedSliceInit B n g₀ m) (t - (m : ℝ) * dampedStepLen d n) x v

/-- Pointwise piecewise-slice formula for `dampedGlobalSol`. -/
lemma dampedGlobalSol_apply
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    dampedGlobalSol B n g₀ t x v =
      if t < 0 then g₀ x v
      else
        dampedStepSol B n (dampedSliceInit B n g₀ (Nat.floor (t / dampedStepLen d n)))
          (t - (Nat.floor (t / dampedStepLen d n) : ℝ) * dampedStepLen d n) x v := rfl

/-- Upper bound on the static quadratic weight $1 + \|x\|^2 + \|v\|^2$ in terms of the
Galilean-sheared weight $1 + \|x - s v\|^2 + \|v\|^2$. -/
lemma quad_weight_le_galilean (s : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    1 + ‖x‖ ^ 2 + ‖v‖ ^ 2 ≤ (2 + 2 * s ^ 2) * (1 + ‖x - s • v‖ ^ 2 + ‖v‖ ^ 2) := by
  have htri : ‖x‖ ≤ ‖x - s • v‖ + |s| * ‖v‖ := by
    calc ‖x‖ = ‖(x - s • v) + s • v‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - s • v‖ + ‖s • v‖ := norm_add_le _ _
      _ = ‖x - s • v‖ + |s| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hsq : ‖x‖ ^ 2 ≤ 2 * ‖x - s • v‖ ^ 2 + 2 * s ^ 2 * ‖v‖ ^ 2 := by
    have h1 : ‖x‖ ^ 2 ≤ (‖x - s • v‖ + |s| * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : (|s| * ‖v‖) ^ 2 = s ^ 2 * ‖v‖ ^ 2 := by rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg (‖x - s • v‖ - |s| * ‖v‖)]
  nlinarith [sq_nonneg s, sq_nonneg ‖x - s • v‖, sq_nonneg ‖v‖]

/-- Upper bound on the Galilean-sheared quadratic weight $1 + \|x - s v\|^2 + \|v\|^2$ in terms
of the static weight $1 + \|x\|^2 + \|v\|^2$. -/
lemma galilean_weight_le_quad (s : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    1 + ‖x - s • v‖ ^ 2 + ‖v‖ ^ 2 ≤ (2 + 2 * s ^ 2) * (1 + ‖x‖ ^ 2 + ‖v‖ ^ 2) := by
  have htri : ‖x - s • v‖ ≤ ‖x‖ + |s| * ‖v‖ := by
    calc ‖x - s • v‖ ≤ ‖x‖ + ‖s • v‖ := norm_sub_le _ _
      _ = ‖x‖ + |s| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hsq : ‖x - s • v‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * s ^ 2 * ‖v‖ ^ 2 := by
    have h1 : ‖x - s • v‖ ^ 2 ≤ (‖x‖ + |s| * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : (|s| * ‖v‖) ^ 2 = s ^ 2 * ‖v‖ ^ 2 := by rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg (‖x‖ - |s| * ‖v‖)]
  nlinarith [sq_nonneg s, sq_nonneg ‖x‖, sq_nonneg ‖v‖]

private lemma dampedSliceInit_props
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₀_meas : Measurable (Function.uncurry g₀))
    (hg₀_nn : ∀ x v, 0 ≤ g₀ x v)
    {M₀ : ℝ} (hM₀_nn : 0 ≤ M₀) (hg₀_hi : ∀ x v, g₀ x v ≤ M₀ * Real.exp (-‖v‖))
    (hg₀_quad : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2) volume) :
    ∀ m : ℕ,
      Measurable (Function.uncurry (dampedSliceInit B n g₀ m)) ∧
      (∀ x v, Real.exp (-dampedRateConst d n * ((m : ℝ) * dampedStepLen d n)) *
        g₀ (x - ((m : ℝ) * dampedStepLen d n) • v) v ≤ dampedSliceInit B n g₀ m x v) ∧
      (∀ x v, dampedSliceInit B n g₀ m x v ≤ (2 : ℝ) ^ m * M₀ * Real.exp (-‖v‖)) ∧
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * dampedSliceInit B n g₀ m p.1 p.2) volume ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * dampedSliceInit B n g₀ m p.1 p.2) ≤
        (2 + 2 * (dampedStepLen d n) ^ 2) ^ m *
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2 := by
  set lam := dampedRateConst d n
  set T := dampedStepLen d n
  have hT : 0 < T := dampedStepLen_pos d n
  intro m; induction m with
  | zero =>
    refine ⟨hg₀_meas, fun x v ↦ ?_, fun x v ↦ ?_, hg₀_quad, ?_⟩
    · simp
    · simpa only [pow_zero, one_mul, dampedSliceInit_zero] using hg₀_hi x v
    · simp
  | succ m ih =>
    rcases ih with ⟨hm_meas, hm_lo, hm_hi, hm_quad, hm_int_le⟩
    have hm_nn : ∀ x v, 0 ≤ dampedSliceInit B n g₀ m x v := fun x v ↦
      le_trans (mul_nonneg (Real.exp_pos _).le (hg₀_nn _ _)) (hm_lo x v)
    obtain ⟨hstep_meas, hstep_lo, hstep_hi, hstep_quad, _⟩ :=
      dampedStepSol_props hB n hm_meas hm_nn (by positivity) hm_hi hm_quad
    have hTmem : T ∈ Set.Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
    have hmeas1 : Measurable (Function.uncurry (dampedSliceInit B n g₀ (m + 1))) :=
      hstep_meas.comp (measurable_const.prodMk measurable_id)
    have hlo1 : ∀ x v, Real.exp (-lam * (((m + 1 : ℕ) : ℝ) * T)) *
        g₀ (x - (((m + 1 : ℕ) : ℝ) * T) • v) v ≤ dampedSliceInit B n g₀ (m + 1) x v := by
      intro x v
      have h1 := hstep_lo T hTmem x v
      have h2 := hm_lo (x - T • v) v
      have hsub : x - T • v - ((m : ℝ) * T) • v = x - (((m + 1 : ℕ) : ℝ) * T) • v := by
        push_cast; rw [add_mul, one_mul, add_smul]; abel
      have hexp_eq : Real.exp (-lam * (((m + 1 : ℕ) : ℝ) * T)) =
          Real.exp (-lam * T) * Real.exp (-lam * ((m : ℝ) * T)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      calc Real.exp (-lam * (((m + 1 : ℕ) : ℝ) * T)) *
              g₀ (x - (((m + 1 : ℕ) : ℝ) * T) • v) v
          = Real.exp (-lam * T) * (Real.exp (-lam * ((m : ℝ) * T)) *
              g₀ (x - T • v - ((m : ℝ) * T) • v) v) := by
            rw [hsub, hexp_eq, mul_assoc]
        _ ≤ Real.exp (-lam * T) * dampedSliceInit B n g₀ m (x - T • v) v :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ ≤ dampedSliceInit B n g₀ (m + 1) x v := h1
    have hhi1 : ∀ x v, dampedSliceInit B n g₀ (m + 1) x v ≤
        (2 : ℝ) ^ (m + 1) * M₀ * Real.exp (-‖v‖) := fun x v ↦ by
      calc dampedSliceInit B n g₀ (m + 1) x v
          ≤ 2 * ((2 : ℝ) ^ m * M₀) * Real.exp (-‖v‖) := hstep_hi T hTmem x v
        _ = (2 : ℝ) ^ (m + 1) * M₀ * Real.exp (-‖v‖) := by rw [pow_succ]; ring
    have hnn1 : ∀ x v, 0 ≤ dampedSliceInit B n g₀ (m + 1) x v := fun x v ↦
      le_trans (mul_nonneg (Real.exp_pos _).le (hg₀_nn _ _)) (hlo1 x v)
    obtain ⟨hgal_int, hgal_le⟩ := hstep_quad T hTmem
    have hsucc : dampedSliceInit B n g₀ (m + 1) =
        dampedStepSol B n (dampedSliceInit B n g₀ m) T := rfl
    have hquad1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * dampedSliceInit B n g₀ (m + 1) p.1 p.2) volume :=
      (hgal_int.const_mul (2 + 2 * T ^ 2)).mono'
        (((by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)).measurable.mul hmeas1).aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hnn1 p.1 p.2)), ← mul_assoc, hsucc]
          have hnn1' : 0 ≤ dampedStepSol B n (dampedSliceInit B n g₀ m) T p.1 p.2 := hnn1 p.1 p.2
          exact mul_le_mul_of_nonneg_right (quad_weight_le_galilean T p.1 p.2) hnn1')
    refine ⟨hmeas1, hlo1, hhi1, hquad1, ?_⟩
    have hgal_mul : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (2 + 2 * T ^ 2) * ((1 + ‖p.1 - T • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
          dampedStepSol B n (dampedSliceInit B n g₀ m) T p.1 p.2)) volume :=
      hgal_int.const_mul (2 + 2 * T ^ 2)
    have hstep_le : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * dampedSliceInit B n g₀ (m + 1) p.1 p.2) ≤
        (2 + 2 * T ^ 2) * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (1 + ‖p.1 - T • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
            dampedStepSol B n (dampedSliceInit B n g₀ m) T p.1 p.2 := by
      rw [← integral_const_mul]
      refine integral_mono hquad1 hgal_mul fun p ↦ ?_
      rw [← mul_assoc, hsucc]
      have hnn1' : 0 ≤ dampedStepSol B n (dampedSliceInit B n g₀ m) T p.1 p.2 := hnn1 p.1 p.2
      exact mul_le_mul_of_nonneg_right (quad_weight_le_galilean T p.1 p.2) hnn1'
    have hgal_le' : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (1 + ‖p.1 - T • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
            dampedStepSol B n (dampedSliceInit B n g₀ m) T p.1 p.2) ≤
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * dampedSliceInit B n g₀ m p.1 p.2 := hgal_le
    have hmul1 : (2 + 2 * T ^ 2) * (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (1 + ‖p.1 - T • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
            dampedStepSol B n (dampedSliceInit B n g₀ m) T p.1 p.2) ≤
        (2 + 2 * T ^ 2) * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * dampedSliceInit B n g₀ m p.1 p.2 :=
      mul_le_mul_of_nonneg_left hgal_le' (by positivity)
    have hmul2 : (2 + 2 * T ^ 2) * (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * dampedSliceInit B n g₀ m p.1 p.2) ≤
        (2 + 2 * T ^ 2) * ((2 + 2 * T ^ 2) ^ m *
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2) :=
      mul_le_mul_of_nonneg_left hm_int_le (by positivity)
    have hpow_eq : (2 + 2 * T ^ 2) * ((2 + 2 * T ^ 2) ^ m *
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2) =
        (2 + 2 * T ^ 2) ^ (m + 1) *
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2 := by rw [pow_succ]; ring
    exact hstep_le.trans (hmul1.trans (hmul2.trans_eq hpow_eq))

private lemma dampedGlobalSol_slice_eq
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₀_meas : Measurable (Function.uncurry g₀))
    (hg₀_nn : ∀ x v, 0 ≤ g₀ x v)
    {M₀ : ℝ} (hM₀_nn : 0 ≤ M₀) (hg₀_hi : ∀ x v, g₀ x v ≤ M₀ * Real.exp (-‖v‖))
    (hg₀_quad : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2) volume)
    (m : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc ((m : ℝ) * dampedStepLen d n) (((m + 1 : ℕ) : ℝ) * dampedStepLen d n))
    (x v : EuclideanSpace ℝ (Fin d)) :
    dampedGlobalSol B n g₀ t x v =
      dampedStepSol B n (dampedSliceInit B n g₀ m) (t - (m : ℝ) * dampedStepLen d n) x v := by
  have hT : 0 < dampedStepLen d n := dampedStepLen_pos d n
  have ht0 : 0 ≤ t := le_trans (mul_nonneg (Nat.cast_nonneg m) hT.le) ht.1
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hfloor : Nat.floor ((((m + 1 : ℕ) : ℝ) * dampedStepLen d n) / dampedStepLen d n) =
        m + 1 := by
      rw [mul_div_cancel_right₀ _ hT.ne', Nat.floor_natCast]
    have hslice := dampedSliceInit_props hB n hg₀_meas hg₀_nn hM₀_nn hg₀_hi hg₀_quad (m + 1)
    have hnn1 : ∀ y w, 0 ≤ dampedSliceInit B n g₀ (m + 1) y w := fun y w ↦
      le_trans (mul_nonneg (Real.exp_pos _).le (hg₀_nn _ _)) (hslice.2.1 y w)
    have h0eq := (dampedStepSol_props hB n hslice.1 hnn1 (by positivity) hslice.2.2.1
      hslice.2.2.2.1).2.2.2.2 x v 0 ⟨le_rfl, hT.le⟩
    simp only [zero_smul, add_zero, intervalIntegral.integral_same] at h0eq
    have hsub1 : (((m + 1 : ℕ) : ℝ) * dampedStepLen d n) - ((m : ℝ) * dampedStepLen d n) =
        dampedStepLen d n := by push_cast; ring
    have hnot : ¬ ((((m + 1 : ℕ) : ℝ) * dampedStepLen d n) < 0) := not_lt.mpr ht0
    dsimp only [dampedGlobalSol]
    simp only [hnot, ↓reduceIte, hfloor, sub_self, h0eq, hsub1]
    rfl
  · have hfloor : Nat.floor (t / dampedStepLen d n) = m := by
      rw [Nat.floor_eq_iff (div_nonneg ht0 hT.le)]
      exact ⟨(le_div_iff₀ hT).mpr ht.1, (div_lt_iff₀ hT).mpr (by simpa [Nat.cast_add] using hlt)⟩
    have hnot : ¬ (t < 0) := not_lt.mpr ht0
    dsimp only [dampedGlobalSol]
    simp only [hnot, ↓reduceIte, hfloor]

/-- Measurability, pointwise lower/upper bounds, finite-horizon weighted $L^1$ bounds, and
global mild characteristic identity for `dampedGlobalSol`. -/
theorem dampedGlobalSol_basic
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (n : ℕ)
    {g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₀_meas : Measurable (Function.uncurry g₀))
    (hg₀_nn : ∀ x v, 0 ≤ g₀ x v)
    {M₀ : ℝ} (hM₀_nn : 0 ≤ M₀) (hg₀_hi : ∀ x v, g₀ x v ≤ M₀ * Real.exp (-‖v‖))
    (hg₀_quad : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2) volume) :
    let f := dampedGlobalSol B n g₀
    let lam := dampedRateConst d n
    let T := dampedStepLen d n
    let E₀ := ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2
    Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      f q.1 q.2.1 q.2.2) ∧
    (∀ x v, f 0 x v = g₀ x v) ∧
    (∀ t ≥ 0, ∀ x v, Real.exp (-lam * t) * g₀ (x - t • v) v ≤ f t x v) ∧
    (∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * T),
      (∀ x v, f t x v ≤ (2 : ℝ) ^ (m + 1) * M₀ * Real.exp (-‖v‖)) ∧
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2) volume ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2) ≤ (2 + 2 * T ^ 2) ^ (m + 1) * E₀) ∧
    (∀ x v, ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
      IntervalIntegrable (fun s ↦ dampedCollisionOp B n (f s (x + s • v)) v) volume t₁ t₂ ∧
      f t₂ (x + t₂ • v) v = f t₁ (x + t₁ • v) v +
        ∫ s in t₁..t₂, dampedCollisionOp B n (f s (x + s • v)) v) := by
  set f := dampedGlobalSol B n g₀
  set lam := dampedRateConst d n
  set T := dampedStepLen d n
  set E₀ := ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
    (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g₀ p.1 p.2
  have hT : 0 < T := dampedStepLen_pos d n
  have hE₀_nn : 0 ≤ E₀ := integral_nonneg fun p ↦ mul_nonneg (by positivity) (hg₀_nn p.1 p.2)
  have hslice := dampedSliceInit_props hB n hg₀_meas hg₀_nn hM₀_nn hg₀_hi hg₀_quad
  have hstep : ∀ m : ℕ,
      let g := dampedSliceInit B n g₀ m
      Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        dampedStepSol B n g q.1 q.2.1 q.2.2) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x v,
        Real.exp (-lam * τ) * g (x - τ • v) v ≤ dampedStepSol B n g τ x v) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) T, ∀ x v,
        dampedStepSol B n g τ x v ≤ 2 * ((2 : ℝ) ^ m * M₀) * Real.exp (-‖v‖)) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) T,
        Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (1 + ‖p.1 - τ • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * dampedStepSol B n g τ p.1 p.2) volume ∧
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (1 + ‖p.1 - τ • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * dampedStepSol B n g τ p.1 p.2) ≤
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g p.1 p.2) ∧
      (∀ x v, ∀ τ ∈ Set.Icc (0 : ℝ) T,
        dampedStepSol B n g τ (x + τ • v) v = g x v +
          ∫ s in (0 : ℝ)..τ, dampedCollisionOp B n (dampedStepSol B n g s (x + s • v)) v) :=
    fun m ↦ dampedStepSol_props hB n (hslice m).1
      (fun x v ↦ le_trans (mul_nonneg (Real.exp_pos _).le (hg₀_nn _ _)) ((hslice m).2.1 x v))
      (by positivity) (hslice m).2.2.1 (hslice m).2.2.2.1
  have hmeas_pos : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      dampedStepSol B n (dampedSliceInit B n g₀ (Nat.floor (q.1 / T)))
        (q.1 - (Nat.floor (q.1 / T) : ℝ) * T) q.2.1 q.2.2) := by
    let idx : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℕ :=
      fun q ↦ Nat.floor (q.1 / T)
    have hidx : Measurable idx :=
      (Monotone.measurable fun _ _ h ↦ Nat.floor_mono h).comp
        (measurable_fst.div_const T)
    have hF : ∀ m : ℕ, Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) ↦
        dampedStepSol B n (dampedSliceInit B n g₀ m) (q.1 - (m : ℝ) * T) q.2.1 q.2.2) := fun m ↦
      (hstep m).1.comp ((measurable_fst.sub measurable_const).prodMk measurable_snd)
    intro s hs
    have hpre : (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          dampedStepSol B n (dampedSliceInit B n g₀ (idx q))
            (q.1 - (idx q : ℝ) * T) q.2.1 q.2.2) ⁻¹' s =
        ⋃ m : ℕ, (idx ⁻¹' {m}) ∩
          ((fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
            dampedStepSol B n (dampedSliceInit B n g₀ m) (q.1 - (m : ℝ) * T)
              q.2.1 q.2.2) ⁻¹' s) := by
      ext q; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun m ↦ (hidx (measurableSet_singleton m)).inter (hF m hs)
  have hmeas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      f q.1 q.2.1 q.2.2) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_const)
      (hg₀_meas.comp measurable_snd) hmeas_pos
  have hf0 : ∀ x v, f 0 x v = g₀ x v := fun x v ↦ by
    have h0mem : (0 : ℝ) ∈ Set.Icc (((0 : ℕ) : ℝ) * T) (((0 + 1 : ℕ) : ℝ) * T) :=
      ⟨by simp, by simpa using hT.le⟩
    have h0 := dampedGlobalSol_slice_eq hB n hg₀_meas hg₀_nn hM₀_nn hg₀_hi hg₀_quad 0 h0mem x v
    have h1 := (hstep 0).2.2.2.2 x v 0 ⟨le_rfl, hT.le⟩
    simp only [Nat.cast_zero, zero_mul, sub_zero, zero_smul, add_zero,
      intervalIntegral.integral_same, dampedSliceInit_zero] at h0 h1
    exact h0.trans h1
  have hlo : ∀ t ≥ 0, ∀ x v, Real.exp (-lam * t) * g₀ (x - t • v) v ≤ f t x v := by
    intro t ht x v
    set k : ℕ := Nat.floor (t / T)
    have hkt1 : (k : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))
    have hkt2 : t ≤ ((k + 1 : ℕ) : ℝ) * T :=
      ((div_lt_iff₀ hT).mp (by simpa [Nat.cast_add] using Nat.lt_floor_add_one (t / T))).le
    have hτ : t - (k : ℝ) * T ∈ Set.Icc (0 : ℝ) T := ⟨by linarith, by push_cast at hkt2; linarith⟩
    dsimp only [f]
    rw [dampedGlobalSol_slice_eq hB n hg₀_meas hg₀_nn hM₀_nn hg₀_hi hg₀_quad k ⟨hkt1, hkt2⟩ x v]
    have h1 := (hstep k).2.1 (t - (k : ℝ) * T) hτ x v
    have h2 := (hslice k).2.1 (x - (t - (k : ℝ) * T) • v) v
    have hsub : x - (t - (k : ℝ) * T) • v - ((k : ℝ) * T) • v = x - t • v := by
      rw [sub_smul]; abel
    calc Real.exp (-lam * t) * g₀ (x - t • v) v
        = Real.exp (-lam * (t - (k : ℝ) * T)) * (Real.exp (-lam * ((k : ℝ) * T)) *
            g₀ (x - (t - (k : ℝ) * T) • v - ((k : ℝ) * T) • v) v) := by
          rw [hsub, ← mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-lam * (t - (k : ℝ) * T)) *
            dampedSliceInit B n g₀ k (x - (t - (k : ℝ) * T) • v) v :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ ≤ dampedStepSol B n (dampedSliceInit B n g₀ k) (t - (k : ℝ) * T) x v := h1
  have hnn : ∀ t ≥ 0, ∀ x v, 0 ≤ f t x v := fun t ht x v ↦
    le_trans (mul_nonneg (Real.exp_pos _).le (hg₀_nn _ _)) (hlo t ht x v)
  have hbounds : ∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * T),
      (∀ x v, f t x v ≤ (2 : ℝ) ^ (m + 1) * M₀ * Real.exp (-‖v‖)) ∧
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2) volume ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2) ≤ (2 + 2 * T ^ 2) ^ (m + 1) * E₀ := by
    intro m t ht
    set k : ℕ := min (Nat.floor (t / T)) m
    have hk_le : k ≤ m := min_le_right _ _
    have hkt1 : (k : ℝ) * T ≤ t := by
      have h1 : (k : ℝ) ≤ (Nat.floor (t / T) : ℝ) := Nat.cast_le.mpr (min_le_left _ _)
      exact (mul_le_mul_of_nonneg_right h1 hT.le).trans
        ((le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht.1 hT.le)))
    have hkt2 : t ≤ ((k + 1 : ℕ) : ℝ) * T := by
      by_cases hfm : Nat.floor (t / T) ≤ m
      · have hk_eq : k = Nat.floor (t / T) := min_eq_left hfm
        rw [hk_eq]
        exact ((div_lt_iff₀ hT).mp (by simpa [Nat.cast_add] using Nat.lt_floor_add_one (t / T))).le
      · have hk_eq : k = m := min_eq_right (le_of_not_ge hfm)
        rw [hk_eq]; exact ht.2
    have hτ : t - (k : ℝ) * T ∈ Set.Icc (0 : ℝ) T := ⟨by linarith, by push_cast at hkt2; linarith⟩
    have hfeq : ∀ x v, f t x v =
        dampedStepSol B n (dampedSliceInit B n g₀ k) (t - (k : ℝ) * T) x v :=
      dampedGlobalSol_slice_eq hB n hg₀_meas hg₀_nn hM₀_nn hg₀_hi hg₀_quad k ⟨hkt1, hkt2⟩
    have hhi_t : ∀ x v, f t x v ≤ (2 : ℝ) ^ (m + 1) * M₀ * Real.exp (-‖v‖) := fun x v ↦ by
      rw [hfeq x v]
      have h1 := (hstep k).2.2.1 (t - (k : ℝ) * T) hτ x v
      have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (m + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hk_le 1)
      calc dampedStepSol B n (dampedSliceInit B n g₀ k) (t - (k : ℝ) * T) x v
          ≤ 2 * ((2 : ℝ) ^ k * M₀) * Real.exp (-‖v‖) := h1
        _ = (2 : ℝ) ^ (k + 1) * M₀ * Real.exp (-‖v‖) := by rw [pow_succ]; ring
        _ ≤ (2 : ℝ) ^ (m + 1) * M₀ * Real.exp (-‖v‖) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hM₀_nn) (Real.exp_pos _).le
    obtain ⟨hgal_int, hgal_le⟩ := (hstep k).2.2.2.1 (t - (k : ℝ) * T) hτ
    have hτ_sq : (t - (k : ℝ) * T) ^ 2 ≤ T ^ 2 := by nlinarith [hτ.1, hτ.2]
    have hgal_mul : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (2 + 2 * T ^ 2) * ((1 + ‖p.1 - (t - (k : ℝ) * T) • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
          dampedStepSol B n (dampedSliceInit B n g₀ k) (t - (k : ℝ) * T) p.1 p.2)) volume :=
      hgal_int.const_mul (2 + 2 * T ^ 2)
    have hpt_le : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2 ≤
        (2 + 2 * T ^ 2) * ((1 + ‖p.1 - (t - (k : ℝ) * T) • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
          dampedStepSol B n (dampedSliceInit B n g₀ k) (t - (k : ℝ) * T) p.1 p.2) := fun p ↦ by
      have hnn_p : 0 ≤ dampedStepSol B n (dampedSliceInit B n g₀ k) (t - (k : ℝ) * T) p.1 p.2 := by
        rw [← hfeq]; exact hnn t ht.1 p.1 p.2
      rw [hfeq p.1 p.2, ← mul_assoc]
      have hwt : 1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤
          (2 + 2 * T ^ 2) * (1 + ‖p.1 - (t - (k : ℝ) * T) • p.2‖ ^ 2 + ‖p.2‖ ^ 2) :=
        (quad_weight_le_galilean (t - (k : ℝ) * T) p.1 p.2).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      exact mul_le_mul_of_nonneg_right hwt hnn_p
    have hquad_t : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2) volume :=
      hgal_mul.mono'
        (((by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)).measurable.mul
            (hmeas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hnn t ht.1 p.1 p.2))]
          exact hpt_le p)
    refine ⟨hhi_t, hquad_t, ?_⟩
    have hpow2 : (2 + 2 * T ^ 2) ^ (k + 1) ≤ (2 + 2 * T ^ 2) ^ (m + 1) :=
      pow_le_pow_right₀ (by nlinarith [sq_nonneg T]) (Nat.add_le_add_right hk_le 1)
    have hstep_le : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2) ≤
        (2 + 2 * T ^ 2) * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (1 + ‖p.1 - (t - (k : ℝ) * T) • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
            dampedStepSol B n (dampedSliceInit B n g₀ k) (t - (k : ℝ) * T) p.1 p.2 := by
      rw [← integral_const_mul]; exact integral_mono hquad_t hgal_mul hpt_le
    have hmul1 : (2 + 2 * T ^ 2) * (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (1 + ‖p.1 - (t - (k : ℝ) * T) • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
            dampedStepSol B n (dampedSliceInit B n g₀ k) (t - (k : ℝ) * T) p.1 p.2) ≤
        (2 + 2 * T ^ 2) * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * dampedSliceInit B n g₀ k p.1 p.2 :=
      mul_le_mul_of_nonneg_left hgal_le (by positivity)
    have hmul2 : (2 + 2 * T ^ 2) * (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * dampedSliceInit B n g₀ k p.1 p.2) ≤
        (2 + 2 * T ^ 2) * ((2 + 2 * T ^ 2) ^ k * E₀) :=
      mul_le_mul_of_nonneg_left (hslice k).2.2.2.2 (by positivity)
    have hpow_eq : (2 + 2 * T ^ 2) * ((2 + 2 * T ^ 2) ^ k * E₀) =
        (2 + 2 * T ^ 2) ^ (k + 1) * E₀ := by rw [pow_succ]; ring
    exact hstep_le.trans (hmul1.trans (hmul2.trans
      (hpow_eq ▸ mul_le_mul_of_nonneg_right hpow2 hE₀_nn)))
  have hQ_meas := (measurable_dampedCollisionOp_param hB.measurable n hmeas).2.2
  have hQ_ii : ∀ x v, ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun s ↦ dampedCollisionOp B n (f s (x + s • v)) v) volume a b := by
    intro x v a b ha hab
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hmap : Measurable (fun s : ℝ ↦ (s, (x + s • v, v))) :=
      (by fun_prop : Continuous _).measurable
    exact ((continuousOn_const (c := lam)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self).mono' (hQ_meas.comp hmap).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact abs_dampedCollisionOp_le hB n
          (hmeas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
          (hnn s (ha.trans hs.1.le) (x + s • v)) v)
  have hmild_zero : ∀ x v, ∀ t : ℝ, 0 ≤ t →
      f t (x + t • v) v = g₀ x v +
        ∫ s in (0 : ℝ)..t, dampedCollisionOp B n (f s (x + s • v)) v := by
    intro x v
    have hstep_ind : ∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * T),
        f t (x + t • v) v = g₀ x v +
          ∫ s in (0 : ℝ)..t, dampedCollisionOp B n (f s (x + s • v)) v := by
      intro m; induction m with
      | zero =>
        intro t ht
        have ht' : t ∈ Set.Icc (0 : ℝ) T := by simpa using ht
        have h1 := dampedGlobalSol_slice_eq hB n hg₀_meas hg₀_nn hM₀_nn hg₀_hi hg₀_quad 0
          (by simpa using ht') (x + t • v) v
        have h2 := (hstep 0).2.2.2.2 x v t ht'
        simp only [Nat.cast_zero, zero_mul, sub_zero, dampedSliceInit_zero] at h1 h2
        dsimp only [f]
        rw [h1, h2]; congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hsIcc : s ∈ Set.Icc (0 : ℝ) T :=
          ⟨(Set.uIcc_of_le ht'.1 ▸ hs).1, (Set.uIcc_of_le ht'.1 ▸ hs).2.trans ht'.2⟩
        congr 1; ext w
        have := dampedGlobalSol_slice_eq hB n hg₀_meas hg₀_nn hM₀_nn hg₀_hi hg₀_quad 0
          (by simpa using hsIcc) (x + s • v) w
        simpa using this.symm
      | succ m ih =>
        intro t ht
        set tm : ℝ := ((m + 1 : ℕ) : ℝ) * T
        have htm0 : 0 ≤ tm := mul_nonneg (Nat.cast_nonneg _) hT.le
        by_cases hle : t ≤ tm
        · exact ih t ⟨ht.1, hle⟩
        · have htm_le : tm ≤ t := le_of_not_ge hle
          have ht_slice : t ∈ Set.Icc tm (((m + 2 : ℕ) : ℝ) * T) := ⟨htm_le, ht.2⟩
          have hτ : t - tm ∈ Set.Icc (0 : ℝ) T := by
            have h2 := ht.2
            refine ⟨by linarith, ?_⟩
            dsimp only [tm]; push_cast at h2 ⊢; linarith
          have h1 := dampedGlobalSol_slice_eq hB n hg₀_meas hg₀_nn hM₀_nn hg₀_hi hg₀_quad (m + 1)
            ht_slice (x + t • v) v
          have h2 := (hstep (m + 1)).2.2.2.2 (x + tm • v) v (t - tm) hτ
          have hxy : x + tm • v + (t - tm) • v = x + t • v := by rw [sub_smul]; abel
          rw [hxy] at h2
          have hfm_eq : f tm (x + tm • v) v = dampedSliceInit B n g₀ (m + 1) (x + tm • v) v := by
            have htm_mem : tm ∈ Set.Icc (((m + 1 : ℕ) : ℝ) * T) (((m + 2 : ℕ) : ℝ) * T) :=
              ⟨le_rfl, by dsimp only [tm]; push_cast; linarith⟩
            have ha := dampedGlobalSol_slice_eq hB n hg₀_meas hg₀_nn hM₀_nn hg₀_hi hg₀_quad (m + 1)
              htm_mem (x + tm • v) v
            have hsub0 : tm - ((m + 1 : ℕ) : ℝ) * dampedStepLen d n = 0 := sub_self _
            rw [hsub0] at ha
            have hb := (hstep (m + 1)).2.2.2.2 (x + tm • v) v 0 ⟨le_rfl, hT.le⟩
            simp only [zero_smul, add_zero, intervalIntegral.integral_same] at hb
            exact ha.trans hb
          have hint_shift : (∫ s in (0 : ℝ)..(t - tm),
                dampedCollisionOp B n (dampedStepSol B n (dampedSliceInit B n g₀ (m + 1)) s
                  (x + tm • v + s • v)) v) =
              ∫ s in tm..t, dampedCollisionOp B n (f s (x + s • v)) v := by
            have hcomp := intervalIntegral.integral_comp_sub_right
              (f := fun s ↦ dampedCollisionOp B n (dampedStepSol B n
                (dampedSliceInit B n g₀ (m + 1)) s (x + tm • v + s • v)) v)
              (a := tm) (b := t) tm
            rw [sub_self] at hcomp
            rw [← hcomp]
            refine intervalIntegral.integral_congr fun s hs ↦ ?_
            have hsIcc : s ∈ Set.Icc tm (((m + 2 : ℕ) : ℝ) * T) :=
              ⟨(Set.uIcc_of_le htm_le ▸ hs).1, (Set.uIcc_of_le htm_le ▸ hs).2.trans ht.2⟩
            have hxs : x + tm • v + (s - tm) • v = x + s • v := by rw [sub_smul]; abel
            rw [hxs]; congr 1; ext w
            exact (dampedGlobalSol_slice_eq hB n hg₀_meas hg₀_nn hM₀_nn hg₀_hi hg₀_quad (m + 1)
              hsIcc (x + s • v) w).symm
          have hih := ih tm ⟨htm0, le_rfl⟩
          have h1' : f t (x + t • v) v = dampedStepSol B n (dampedSliceInit B n g₀ (m + 1))
              (t - tm) (x + t • v) v := h1
          rw [h1', h2, ← hfm_eq, hih, hint_shift, add_assoc,
            intervalIntegral.integral_add_adjacent_intervals
              (hQ_ii x v 0 tm le_rfl htm0) (hQ_ii x v tm t htm0 htm_le)]
    intro t ht
    set m : ℕ := Nat.floor (t / T)
    have htm : t ≤ ((m + 1 : ℕ) : ℝ) * T :=
      ((div_lt_iff₀ hT).mp (by simpa [Nat.cast_add] using Nat.lt_floor_add_one (t / T))).le
    exact hstep_ind m t ⟨ht, htm⟩
  refine ⟨hmeas, hf0, hlo, hbounds, fun x v t₁ t₂ ht₁ ht₁₂ ↦ ⟨hQ_ii x v t₁ t₂ ht₁ ht₁₂, ?_⟩⟩
  have h1 := hmild_zero x v t₁ ht₁
  have h2 := hmild_zero x v t₂ (ht₁.trans ht₁₂)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hQ_ii x v 0 t₁ le_rfl ht₁)
    (hQ_ii x v t₁ t₂ ht₁ ht₁₂)] at h2
  linarith

end GlobalDampedSolution

end MeasureTheory
