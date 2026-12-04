/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Generalized Ornstein–Uhlenbeck Covariance Kernel on Nuclear Fréchet Spaces

Deterministic covariance-kernel analysis for the generalized Ornstein–Uhlenbeck process on the
strong dual of a real locally convex space `N`:

- `PaperLib.ProbabilityTheory.nuclearOUKernel`: explicit covariance kernel
  `K_N(s, t, x, y) = Q₀(S_s x, S_t y) + ∫_0^{min(s, t)} B(S_{s-r} x, S_{t-r} y) dr`.
- `PaperLib.ProbabilityTheory.nuclearOUKernelLift`: continuous bilinear lift of `K_N(s, t)` to
  `h₀.LocalCompletion →L[ℝ] h₀.LocalCompletion →L[ℝ] ℝ`.
- `PaperLib.ProbabilityTheory.nuclearOUKernelLift_sum_nonneg`: positive semidefiniteness of finite
  Gram
  sums of `nuclearOUKernelLift`.
- `PaperLib.ProbabilityTheory.nuclearOUKernelLift_increment_le`: quadratic increment bound
  `K_{t,t}(u, u) - 2 K_{s,t}(u, u) + K_{s,s}(u, u) ≤ (1 + T + T^2) * |t - s| * ‖u‖^2`.
- `PaperLib.ProbabilityTheory.nuclearOUKernel_increment_orthogonal`,
  `PaperLib.ProbabilityTheory.nuclearOUKernel_increment_cov`,
  `PaperLib.ProbabilityTheory.nuclearOUKernel_increment_var`: Duhamel–Fubini covariance and variance
  identities underpinning martingale orthogonality.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

section OUKernel

variable {N : Type*} [AddCommGroup N] [Module ℝ N] [TopologicalSpace N]

/-- The generalized Ornstein–Uhlenbeck covariance kernel:
`K_N(s, t, x, y) = Q₀(S_s x, S_t y) + ∫_0^{min(s, t)} B(S_{s-r} x, S_{t-r} y) dr`. -/
noncomputable def nuclearOUKernel (S : ℝ → N →L[ℝ] N) (B Q₀ : N →L[ℝ] N →L[ℝ] ℝ)
    (s t : ℝ) (x y : N) : ℝ :=
  Q₀ (S s x) (S t y) + ∫ r in (0 : ℝ)..(min s t), B (S (s - r) x) (S (t - r) y)

theorem nuclearOUKernel_def (S : ℝ → N →L[ℝ] N) (B Q₀ : N →L[ℝ] N →L[ℝ] ℝ)
    (s t : ℝ) (x y : N) :
    nuclearOUKernel S B Q₀ s t x y =
      Q₀ (S s x) (S t y) + ∫ r in (0 : ℝ)..(min s t), B (S (s - r) x) (S (t - r) y) := by
  rfl

theorem nuclearOUKernel_symm {S : ℝ → N →L[ℝ] N} {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ}
    (hB_symm : ∀ x y : N, B x y = B y x) (hQ₀_symm : ∀ x y : N, Q₀ x y = Q₀ y x)
    (s t : ℝ) (x y : N) :
    nuclearOUKernel S B Q₀ s t x y = nuclearOUKernel S B Q₀ t s y x := by
  simp only [nuclearOUKernel_def, hQ₀_symm (S s x), hB_symm (S (s - _) x), min_comm]

theorem nuclearOUKernel_zero_zero {S : ℝ → N →L[ℝ] N}
    (hS0 : S 0 = ContinuousLinearMap.id ℝ N) (B Q₀ : N →L[ℝ] N →L[ℝ] ℝ) (x y : N) :
    nuclearOUKernel S B Q₀ 0 0 x y = Q₀ x y := by
  simp [nuclearOUKernel_def, hS0]

/-- Joint continuity of a bilinear form bounded by a continuous seminorm `p₀`. -/
private lemma continuous_bilinear_of_seminorm_bound [IsTopologicalAddGroup N]
    {B : N →L[ℝ] N →L[ℝ] ℝ} {p₀ : Seminorm ℝ N} (hp₀_cont : Continuous p₀)
    (hB : ∀ x y : N, |B x y| ≤ p₀ x * p₀ y) :
    Continuous (fun q : N × N ↦ B q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨x₀, y₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hcont_p1 : Continuous (fun q : N × N ↦ p₀ (q.1 - x₀) * p₀ q.2) :=
    (hp₀_cont.comp (continuous_fst.sub continuous_const)).mul (hp₀_cont.comp continuous_snd)
  have hcont_p2 : Continuous (fun q : N × N ↦ p₀ x₀ * p₀ (q.2 - y₀)) :=
    continuous_const.mul (hp₀_cont.comp (continuous_snd.sub continuous_const))
  have hcont_sum : Continuous (fun q : N × N ↦ p₀ (q.1 - x₀) * p₀ q.2 + p₀ x₀ * p₀ (q.2 - y₀)) :=
    hcont_p1.add hcont_p2
  have h0 : p₀ (x₀ - x₀) * p₀ y₀ + p₀ x₀ * p₀ (y₀ - y₀) = 0 := by simp
  have hnhds : Set.Iio ε ∈ 𝓝 (p₀ (x₀ - x₀) * p₀ y₀ + p₀ x₀ * p₀ (y₀ - y₀)) := by
    rw [h0]
    exact Iio_mem_nhds hε
  have hmem : {q : N × N | p₀ (q.1 - x₀) * p₀ q.2 + p₀ x₀ * p₀ (q.2 - y₀) < ε} ∈ 𝓝 (x₀, y₀) :=
    (hcont_sum.continuousAt (x := (x₀, y₀))).preimage_mem_nhds hnhds
  refine Filter.mem_of_superset hmem fun ⟨x, y⟩ hxy ↦ ?_
  simp only [Set.mem_ofPred_eq] at hxy ⊢
  rw [Real.dist_eq]
  have hsplit : B x y - B x₀ y₀ = B (x - x₀) y + B x₀ (y - y₀) := by
    simp [map_sub]
  rw [hsplit]
  calc |B (x - x₀) y + B x₀ (y - y₀)|
      ≤ |B (x - x₀) y| + |B x₀ (y - y₀)| := abs_add_le _ _
    _ ≤ p₀ (x - x₀) * p₀ y + p₀ x₀ * p₀ (y - y₀) := add_le_add (hB _ _) (hB _ _)
    _ < ε := hxy

private lemma continuousOn_B_semigroup [IsTopologicalAddGroup N]
    {S : ℝ → N →L[ℝ] N} (hScont : ∀ x : N, ContinuousOn (fun t : ℝ ↦ S t x) (Set.Ici 0))
    {B : N →L[ℝ] N →L[ℝ] ℝ} {p₀ : Seminorm ℝ N} (hp₀_cont : Continuous p₀)
    (hB : ∀ x y : N, |B x y| ≤ p₀ x * p₀ y)
    {s t : ℝ} (x y : N) :
    ContinuousOn (fun r : ℝ ↦ B (S (s - r) x) (S (t - r) y)) (Set.Icc 0 (min s t)) := by
  have hjoint := continuous_bilinear_of_seminorm_bound hp₀_cont hB
  have h1 : ContinuousOn (fun r : ℝ ↦ S (s - r) x) (Set.Icc 0 (min s t)) :=
    (hScont x).comp (continuous_const.sub continuous_id).continuousOn fun r hr ↦ by
      change 0 ≤ s - r; linarith [hr.2, min_le_left s t]
  have h2 : ContinuousOn (fun r : ℝ ↦ S (t - r) y) (Set.Icc 0 (min s t)) :=
    (hScont y).comp (continuous_const.sub continuous_id).continuousOn fun r hr ↦ by
      change 0 ≤ t - r; linarith [hr.2, min_le_right s t]
  exact hjoint.comp_continuousOn (h1.prodMk h2)

/-- Uniform bound `|K_N(s, t, x, y)| ≤ (1 + T) * h₀ x * h₀ y`. -/
theorem abs_nuclearOUKernel_le
    {T : ℝ} {S : ℝ → N →L[ℝ] N}
    {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ} {p₀ h₀ : Seminorm ℝ N}
    (hQ₀ : ∀ x y : N, |Q₀ x y| ≤ p₀ x * p₀ y) (hB : ∀ x y : N, |B x y| ≤ p₀ x * p₀ y)
    (hSdom : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x : N, p₀ (S r x) ≤ h₀ x)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc (0 : ℝ) T) (x y : N) :
    |nuclearOUKernel S B Q₀ s t x y| ≤ (1 + T) * h₀ x * h₀ y := by
  have hmin0 : 0 ≤ min s t := le_min hs.1 ht.1
  have hminT : min s t ≤ T := (min_le_left _ _).trans hs.2
  have hQ_bd : |Q₀ (S s x) (S t y)| ≤ h₀ x * h₀ y :=
    (hQ₀ _ _).trans (mul_le_mul (hSdom s hs x) (hSdom t ht y) (apply_nonneg _ _) (apply_nonneg _ _))
  have hB_bd : ∀ r ∈ Set.uIoc (0 : ℝ) (min s t),
      ‖B (S (s - r) x) (S (t - r) y)‖ ≤ h₀ x * h₀ y := by
    intro r hr
    rw [Set.uIoc_of_le hmin0] at hr
    have hsr : s - r ∈ Set.Icc (0 : ℝ) T :=
      ⟨by linarith [hr.2, min_le_left s t], by linarith [hr.1, hs.2]⟩
    have htr : t - r ∈ Set.Icc (0 : ℝ) T :=
      ⟨by linarith [hr.2, min_le_right s t], by linarith [hr.1, ht.2]⟩
    rw [Real.norm_eq_abs]
    exact (hB _ _).trans (mul_le_mul (hSdom _ hsr x) (hSdom _ htr y) (apply_nonneg _ _)
      (apply_nonneg _ _))
  have hint_bd : |∫ r in (0 : ℝ)..(min s t), B (S (s - r) x) (S (t - r) y)| ≤
    T * (h₀ x * h₀ y) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hB_bd
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hmin0] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hminT (mul_nonneg (apply_nonneg _ _)
      (apply_nonneg _ _)) |>.trans_eq (mul_comm _ _))
  rw [nuclearOUKernel_def]
  calc |Q₀ (S s x) (S t y) + ∫ r in (0 : ℝ)..(min s t), B (S (s - r) x) (S (t - r) y)|
      ≤ |Q₀ (S s x) (S t y)| + |∫ r in (0 : ℝ)..(min s t), B (S (s - r) x) (S (t - r) y)| :=
        abs_add_le _ _
    _ ≤ h₀ x * h₀ y + T * (h₀ x * h₀ y) := add_le_add hQ_bd hint_bd
    _ = (1 + T) * h₀ x * h₀ y := by ring

/-- Lifting of `nuclearOUKernel S B Q₀ s t` to a continuous bilinear form
`h₀.LocalCompletion →L[ℝ] h₀.LocalCompletion →L[ℝ] ℝ`. -/
noncomputable def nuclearOUKernelLift [IsTopologicalAddGroup N]
    {T : ℝ} (hT : 0 < T) {S : ℝ → N →L[ℝ] N}
    (hScont : ∀ x : N, ContinuousOn (fun t : ℝ ↦ S t x) (Set.Ici 0))
    {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ} {p₀ h₀ : Seminorm ℝ N} (hp₀_cont : Continuous p₀)
    (hQ₀ : ∀ x y : N, |Q₀ x y| ≤ p₀ x * p₀ y) (hB : ∀ x y : N, |B x y| ≤ p₀ x * p₀ y)
    (hSdom : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x : N, p₀ (S r x) ≤ h₀ x)
    (s t : Set.Icc (0 : ℝ) T) :
    h₀.LocalCompletion →L[ℝ] h₀.LocalCompletion →L[ℝ] ℝ :=
  have hint_B : ∀ x y : N, IntervalIntegrable
      (fun r : ℝ ↦ B (S ((s : ℝ) - r) x) (S ((t : ℝ) - r) y)) volume 0 (min (s : ℝ) (t : ℝ)) :=
    fun x y ↦ (continuousOn_B_semigroup hScont hp₀_cont hB x y).intervalIntegrable_of_Icc
      (le_min s.2.1 t.2.1)
  let liftRight : N → h₀.LocalCompletion →L[ℝ] ℝ := fun x ↦
    h₀.localCompletionLift
      { toFun := fun y ↦ nuclearOUKernel S B Q₀ s t x y
        map_add' := fun y₁ y₂ ↦ by
          simp only [nuclearOUKernel_def, map_add]
          rw [intervalIntegral.integral_add (hint_B x y₁) (hint_B x y₂)]
          ring
        map_smul' := fun c y ↦ by
          simp only [nuclearOUKernel_def, map_smul, smul_eq_mul, RingHom.id_apply]
          rw [intervalIntegral.integral_const_mul]
          ring }
      ((1 + T) * h₀ x)
      (fun y ↦ by
        simpa [Real.norm_eq_abs, mul_assoc] using
          abs_nuclearOUKernel_le hQ₀ hB hSdom s.2 t.2 x y)
  have hadd : ∀ x₁ x₂ : N, liftRight (x₁ + x₂) = liftRight x₁ + liftRight x₂ := by
    intro x₁ x₂
    ext v
    induction v using h₀.localCompletionInduction with
    | hclosed =>
      exact isClosed_eq (liftRight (x₁ + x₂)).continuous (liftRight x₁ + liftRight x₂).continuous
    | ih y =>
      simp only [liftRight, add_apply,
        Seminorm.localCompletionLift_apply_toLocalCompletion, LinearMap.coe_mk,
        AddHom.coe_mk, nuclearOUKernel_def, map_add]
      rw [intervalIntegral.integral_add (hint_B x₁ y) (hint_B x₂ y)]
      ring
  have hsmul : ∀ (c : ℝ) (x : N), liftRight (c • x) = c • liftRight x := by
    intro c x
    ext v
    induction v using h₀.localCompletionInduction with
    | hclosed =>
      exact isClosed_eq (liftRight (c • x)).continuous (c • liftRight x).continuous
    | ih y =>
      simp only [liftRight, smul_apply, smul_eq_mul,
        Seminorm.localCompletionLift_apply_toLocalCompletion, LinearMap.coe_mk,
        AddHom.coe_mk, nuclearOUKernel_def, map_smul]
      rw [intervalIntegral.integral_const_mul]
      ring
  let hlift_lin : N →ₗ[ℝ] (h₀.LocalCompletion →L[ℝ] ℝ) :=
    { toFun := liftRight
      map_add' := hadd
      map_smul' := hsmul }
  h₀.localCompletionLift hlift_lin (1 + T) fun x ↦
    h₀.norm_localCompletionLift_le _ ((1 + T) * h₀ x)
      (mul_nonneg (by linarith) (apply_nonneg _ _))
      (fun y ↦ by
        simpa [Real.norm_eq_abs, mul_assoc] using
          abs_nuclearOUKernel_le hQ₀ hB hSdom s.2 t.2 x y)

@[simp]
theorem nuclearOUKernelLift_apply_toLocalCompletion [IsTopologicalAddGroup N]
    {T : ℝ} (hT : 0 < T) {S : ℝ → N →L[ℝ] N}
    (hScont : ∀ x : N, ContinuousOn (fun t : ℝ ↦ S t x) (Set.Ici 0))
    {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ} {p₀ h₀ : Seminorm ℝ N} (hp₀_cont : Continuous p₀)
    (hQ₀ : ∀ x y : N, |Q₀ x y| ≤ p₀ x * p₀ y) (hB : ∀ x y : N, |B x y| ≤ p₀ x * p₀ y)
    (hSdom : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x : N, p₀ (S r x) ≤ h₀ x)
    (s t : Set.Icc (0 : ℝ) T) (x y : N) :
    nuclearOUKernelLift hT hScont hp₀_cont hQ₀ hB hSdom s t
      (h₀.toLocalCompletion x) (h₀.toLocalCompletion y) =
      nuclearOUKernel S B Q₀ s t x y := by
  simp [nuclearOUKernelLift]

theorem nuclearOUKernelLift_symm [IsTopologicalAddGroup N]
    {T : ℝ} (hT : 0 < T) {S : ℝ → N →L[ℝ] N}
    (hScont : ∀ x : N, ContinuousOn (fun t : ℝ ↦ S t x) (Set.Ici 0))
    {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ} {p₀ h₀ : Seminorm ℝ N} (hp₀_cont : Continuous p₀)
    (hB_symm : ∀ x y : N, B x y = B y x) (hQ₀_symm : ∀ x y : N, Q₀ x y = Q₀ y x)
    (hQ₀ : ∀ x y : N, |Q₀ x y| ≤ p₀ x * p₀ y) (hB : ∀ x y : N, |B x y| ≤ p₀ x * p₀ y)
    (hSdom : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x : N, p₀ (S r x) ≤ h₀ x)
    (s t : Set.Icc (0 : ℝ) T) (u v : h₀.LocalCompletion) :
    nuclearOUKernelLift hT hScont hp₀_cont hQ₀ hB hSdom s t u v =
      nuclearOUKernelLift hT hScont hp₀_cont hQ₀ hB hSdom t s v u := by
  induction u using h₀.localCompletionInduction with
  | hclosed =>
    refine isClosed_eq ((ContinuousLinearMap.apply ℝ ℝ v).comp
      (nuclearOUKernelLift hT hScont hp₀_cont hQ₀ hB hSdom s t)).continuous
      (nuclearOUKernelLift hT hScont hp₀_cont hQ₀ hB hSdom t s v).continuous
  | ih x =>
    induction v using h₀.localCompletionInduction with
    | hclosed =>
      exact isClosed_eq
        (nuclearOUKernelLift hT hScont hp₀_cont hQ₀ hB hSdom s t
          (h₀.toLocalCompletion x)).continuous
        ((ContinuousLinearMap.apply ℝ ℝ (h₀.toLocalCompletion x)).comp
          (nuclearOUKernelLift hT hScont hp₀_cont hQ₀ hB hSdom t s)).continuous
    | ih y =>
      rw [nuclearOUKernelLift_apply_toLocalCompletion, nuclearOUKernelLift_apply_toLocalCompletion]
      exact nuclearOUKernel_symm hB_symm hQ₀_symm s t x y

theorem abs_nuclearOUKernelLift_le [IsTopologicalAddGroup N]
    {T : ℝ} (hT : 0 < T) {S : ℝ → N →L[ℝ] N}
    (hScont : ∀ x : N, ContinuousOn (fun t : ℝ ↦ S t x) (Set.Ici 0))
    {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ} {p₀ h₀ : Seminorm ℝ N} (hp₀_cont : Continuous p₀)
    (hQ₀ : ∀ x y : N, |Q₀ x y| ≤ p₀ x * p₀ y) (hB : ∀ x y : N, |B x y| ≤ p₀ x * p₀ y)
    (hSdom : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x : N, p₀ (S r x) ≤ h₀ x)
    (s t : Set.Icc (0 : ℝ) T) (u v : h₀.LocalCompletion) :
    |nuclearOUKernelLift hT hScont hp₀_cont hQ₀ hB hSdom s t u v| ≤
      (1 + T) * ‖u‖ * ‖v‖ := by
  have h1 : ‖nuclearOUKernelLift hT hScont hp₀_cont hQ₀ hB hSdom s t u‖ ≤ (1 + T) * ‖u‖ := by
    unfold nuclearOUKernelLift
    exact h₀.norm_localCompletionLift_apply_le _ (1 + T) _ u
  calc |nuclearOUKernelLift hT hScont hp₀_cont hQ₀ hB hSdom s t u v|
      = ‖nuclearOUKernelLift hT hScont hp₀_cont hQ₀ hB hSdom s t u v‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ‖nuclearOUKernelLift hT hScont hp₀_cont hQ₀ hB hSdom s t u‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ v
    _ ≤ (1 + T) * ‖u‖ * ‖v‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg v)

/-- Positive semidefiniteness of finite Gram sums of `nuclearOUKernelLift`. -/
theorem nuclearOUKernelLift_sum_nonneg [IsTopologicalAddGroup N]
    {T : ℝ} (hT : 0 < T) {S : ℝ → N →L[ℝ] N}
    (hScont : ∀ x : N, ContinuousOn (fun t : ℝ ↦ S t x) (Set.Ici 0))
    {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ}
    (hB_nn : ∀ x : N, 0 ≤ B x x) (hQ₀_nn : ∀ x : N, 0 ≤ Q₀ x x)
    {p₀ h₀ : Seminorm ℝ N} (hp₀_cont : Continuous p₀)
    (hQ₀ : ∀ x y : N, |Q₀ x y| ≤ p₀ x * p₀ y) (hB : ∀ x y : N, |B x y| ≤ p₀ x * p₀ y)
    (hSdom : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x : N, p₀ (S r x) ≤ h₀ x)
    {ι : Type*} [Fintype ι] (t : ι → Set.Icc (0 : ℝ) T) (u : ι → h₀.LocalCompletion) :
    0 ≤ ∑ i : ι, ∑ j : ι,
      nuclearOUKernelLift hT hScont hp₀_cont hQ₀ hB hSdom (t i) (t j) (u i) (u j) := by
  classical
  have hN_nonneg : ∀ x : ι → N,
      0 ≤ ∑ i : ι, ∑ j : ι, nuclearOUKernel S B Q₀ (t i) (t j) (x i) (x j) := by
    intro x
    have hQ_part : ∑ i : ι, ∑ j : ι, Q₀ (S (t i : ℝ) (x i)) (S (t j : ℝ) (x j)) =
        Q₀ (∑ i : ι, S (t i : ℝ) (x i)) (∑ j : ι, S (t j : ℝ) (x j)) := by
      simp only [map_sum, FunLike.coe_sum, Finset.sum_apply]
      exact Finset.sum_comm
    let g : ℝ → N := fun r ↦ ∑ i : ι, if r ≤ (t i : ℝ) then S ((t i : ℝ) - r) (x i) else 0
    have hterm_parts : ∀ i j : ι,
        let m := min (t i : ℝ) (t j : ℝ)
        let f := Set.indicator (Set.Iic m)
          (fun r ↦ B (S ((t i : ℝ) - r) (x i)) (S ((t j : ℝ) - r) (x j)))
        IntervalIntegrable f volume 0 m ∧ IntervalIntegrable f volume m T := by
      intro i j
      let m := min (t i : ℝ) (t j : ℝ)
      have hm0 : 0 ≤ m := le_min (t i).2.1 (t j).2.1
      have hmT : m ≤ T := (min_le_left _ _).trans (t i).2.2
      refine ⟨?_, ?_⟩
      · have hc := (continuousOn_B_semigroup hScont hp₀_cont hB (s := (t i : ℝ)) (t := (t j : ℝ))
          (x i) (x j)).intervalIntegrable_of_Icc (μ := volume) hm0
        refine hc.congr_ae ?_
        change ∀ᵐ r ∂volume.restrict (Set.uIoc 0 m), _
        rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
        refine Filter.Eventually.of_forall fun r hr ↦ ?_
        rw [Set.uIoc_of_le hm0] at hr
        exact (Set.indicator_of_mem (Set.mem_Iic.mpr hr.2)
          (fun r ↦ B (S ((t i : ℝ) - r) (x i)) (S ((t j : ℝ) - r) (x j)))).symm
      · refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
        change ∀ᵐ r ∂volume.restrict (Set.uIoc m T), _
        rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
        refine Filter.Eventually.of_forall fun r hr ↦ ?_
        rw [Set.uIoc_of_le hmT] at hr
        exact (Set.indicator_of_notMem (not_le.mpr hr.1) _).symm
    have hterm_int : ∀ i j : ι, IntervalIntegrable
        (fun r : ℝ ↦ Set.indicator (Set.Iic (min (t i : ℝ) (t j : ℝ)))
          (fun r ↦ B (S ((t i : ℝ) - r) (x i)) (S ((t j : ℝ) - r) (x j))) r) volume 0 T :=
      fun i j ↦ (hterm_parts i j).1.trans (hterm_parts i j).2
    have hterm_eq : ∀ i j : ι,
        ∫ r in (0 : ℝ)..(min (t i : ℝ) (t j : ℝ)),
          B (S ((t i : ℝ) - r) (x i)) (S ((t j : ℝ) - r) (x j)) =
        ∫ r in (0 : ℝ)..T, Set.indicator (Set.Iic (min (t i : ℝ) (t j : ℝ)))
          (fun r ↦ B (S ((t i : ℝ) - r) (x i)) (S ((t j : ℝ) - r) (x j))) r := by
      intro i j
      let m := min (t i : ℝ) (t j : ℝ)
      have hm0 : 0 ≤ m := le_min (t i).2.1 (t j).2.1
      have hmT : m ≤ T := (min_le_left _ _).trans (t i).2.2
      rw [← intervalIntegral.integral_add_adjacent_intervals (hterm_parts i j).1
        (hterm_parts i j).2]
      have hzero : ∫ r in m..T, Set.indicator (Set.Iic m)
          (fun r ↦ B (S ((t i : ℝ) - r) (x i)) (S ((t j : ℝ) - r) (x j))) r = 0 := by
        rw [intervalIntegral.integral_of_le hmT]
        refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
        exact Set.indicator_of_notMem (not_le.mpr hr.1) _
      rw [hzero, add_zero, intervalIntegral.integral_of_le hm0, intervalIntegral.integral_of_le hm0]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      exact (Set.indicator_of_mem (Set.mem_Iic.mpr hr.2)
        (fun r ↦ B (S ((t i : ℝ) - r) (x i)) (S ((t j : ℝ) - r) (x j)))).symm
    have hBg : ∀ r : ℝ,
        ∑ i : ι, ∑ j : ι, Set.indicator (Set.Iic (min (t i : ℝ) (t j : ℝ)))
          (fun r ↦ B (S ((t i : ℝ) - r) (x i)) (S ((t j : ℝ) - r) (x j))) r = B (g r) (g r) := by
      intro r
      simp only [g, map_sum, FunLike.coe_sum, Finset.sum_apply]
      symm
      rw [Finset.sum_comm]
      symm
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hi : r ≤ (t i : ℝ) <;> by_cases hj : r ≤ (t j : ℝ) <;>
        simp [hi, hj, le_min_iff]
    have hB_part : ∑ i : ι, ∑ j : ι, ∫ r in (0 : ℝ)..(min (t i : ℝ) (t j : ℝ)),
        B (S ((t i : ℝ) - r) (x i)) (S ((t j : ℝ) - r) (x j)) =
        ∫ r in (0 : ℝ)..T, B (g r) (g r) := by
      have hint_able_sum : ∀ (s : Finset ι) (f : ι → ℝ → ℝ),
          (∀ i ∈ s, Integrable (f i) (volume.restrict (Set.Ioc 0 T))) →
          Integrable (fun r ↦ ∑ i ∈ s, f i r) (volume.restrict (Set.Ioc 0 T)) := by
        classical
        intro s f hf
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have h1 : (fun r ↦ ∑ i ∈ insert a s, f i r) = fun r ↦ f a r + ∑ i ∈ s, f i r := by
            ext r; exact Finset.sum_insert ha
          rw [h1]
          exact (hf a (Finset.mem_insert_self a s)).add
            (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      have hint_sum : ∀ (s : Finset ι) (f : ι → ℝ → ℝ),
          (∀ i ∈ s, Integrable (f i) (volume.restrict (Set.Ioc 0 T))) →
          ∫ r in Set.Ioc 0 T, ∑ i ∈ s, f i r = ∑ i ∈ s, ∫ r in Set.Ioc 0 T, f i r := by
        classical
        intro s f hf
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have h1 : (fun r ↦ ∑ i ∈ insert a s, f i r) = fun r ↦ f a r + ∑ i ∈ s, f i r := by
            ext r; exact Finset.sum_insert ha
          rw [h1, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
            (hint_able_sum s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
            ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]
      simp_rw [hterm_eq, intervalIntegral.integral_of_le hT.le]
      have hterm_int' : ∀ i j : ι,
          Integrable (Set.indicator (Set.Iic (min (t i : ℝ) (t j : ℝ)))
            (fun r ↦ B (S ((t i : ℝ) - r) (x i)) (S ((t j : ℝ) - r) (x j))))
            (volume.restrict (Set.Ioc 0 T)) := fun i j ↦
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (hterm_int i j)
      have hinner : ∀ i : ι,
          ∑ j : ι, ∫ r in Set.Ioc 0 T, Set.indicator (Set.Iic (min (t i : ℝ) (t j : ℝ)))
            (fun r ↦ B (S ((t i : ℝ) - r) (x i)) (S ((t j : ℝ) - r) (x j))) r =
          ∫ r in Set.Ioc 0 T, ∑ j : ι, Set.indicator (Set.Iic (min (t i : ℝ) (t j : ℝ)))
            (fun r ↦ B (S ((t i : ℝ) - r) (x i)) (S ((t j : ℝ) - r) (x j))) r := fun i ↦
        (hint_sum Finset.univ _ fun j _ ↦ hterm_int' i j).symm
      simp_rw [hinner]
      rw [← hint_sum Finset.univ _ fun i _ ↦
        hint_able_sum Finset.univ _ fun j _ ↦ hterm_int' i j]
      exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ hBg r
    simp_rw [nuclearOUKernel_def, Finset.sum_add_distrib]
    rw [hQ_part, hB_part]
    exact add_nonneg (hQ₀_nn _)
      (intervalIntegral.integral_nonneg hT.le fun r _ ↦ hB_nn (g r))
  have hcont_term : ∀ i j : ι, Continuous (fun v : ι → h₀.LocalCompletion ↦
      nuclearOUKernelLift hT hScont hp₀_cont hQ₀ hB hSdom (t i) (t j) (v i) (v j)) := by
    intro i j
    have hpair : Continuous (fun v : ι → h₀.LocalCompletion ↦ (v i, v j)) :=
      (continuous_apply i).prodMk (continuous_apply j)
    exact (nuclearOUKernelLift hT hScont hp₀_cont hQ₀ hB hSdom
      (t i) (t j)).isBoundedBilinearMap.continuous.comp hpair
  have hcont : Continuous (fun v : ι → h₀.LocalCompletion ↦
      ∑ i : ι, ∑ j : ι,
        nuclearOUKernelLift hT hScont hp₀_cont hQ₀ hB hSdom (t i) (t j) (v i) (v j)) := by
    have hsum : ∀ (s : Finset ι) (f : ι → (ι → h₀.LocalCompletion) → ℝ),
        (∀ i ∈ s, Continuous (f i)) → Continuous (fun v ↦ ∑ i ∈ s, f i v) := by
      classical
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have : (fun v ↦ ∑ i ∈ insert a s, f i v) = fun v ↦ f a v + ∑ i ∈ s, f i v := by
          ext v; exact Finset.sum_insert ha
        rw [this]
        exact (hf a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact hsum Finset.univ _ fun i _ ↦ hsum Finset.univ _ fun j _ ↦ hcont_term i j
  have hdense : DenseRange (fun (x : ι → N) (i : ι) ↦ h₀.toLocalCompletion (x i)) := by
    rw [Metric.denseRange_iff]
    intro v ε hε
    have hchoose : ∀ i : ι, ∃ x : N, dist (v i) (h₀.toLocalCompletion x) < ε := fun i ↦
      Metric.denseRange_iff.mp h₀.denseRange_toLocalCompletion (v i) ε hε
    choose x hx using hchoose
    refine ⟨x, ?_⟩
    exact (dist_pi_lt_iff hε).mpr hx
  have hclosed : IsClosed {v : ι → h₀.LocalCompletion |
      0 ≤ ∑ i : ι, ∑ j : ι,
        nuclearOUKernelLift hT hScont hp₀_cont hQ₀ hB hSdom (t i) (t j) (v i) (v j)} :=
    isClosed_le continuous_const hcont
  have hsub : Set.range (fun (x : ι → N) (i : ι) ↦ h₀.toLocalCompletion (x i)) ⊆
      {v : ι → h₀.LocalCompletion |
        0 ≤ ∑ i : ι, ∑ j : ι,
          nuclearOUKernelLift hT hScont hp₀_cont hQ₀ hB hSdom (t i) (t j) (v i) (v j)} := by
    rintro _ ⟨x, rfl⟩
    change 0 ≤ ∑ i : ι, ∑ j : ι,
      nuclearOUKernelLift hT hScont hp₀_cont hQ₀ hB hSdom (t i) (t j)
        (h₀.toLocalCompletion (x i)) (h₀.toLocalCompletion (x j))
    simp_rw [nuclearOUKernelLift_apply_toLocalCompletion]
    exact hN_nonneg x
  have hcl := closure_minimal hsub hclosed
  rw [hdense.closure_eq] at hcl
  exact hcl (Set.mem_univ u)

/-- Lipschitz estimate for the semigroup under `hSduhamel`:
`p₀ (S t x - S s x) ≤ |t - s| * h₀ x` for `s, t ∈ [0, T]`. -/
theorem seminorm_semigroup_sub_le [IsTopologicalAddGroup N]
    {T : ℝ} {A : N →L[ℝ] N} {S : ℝ → N →L[ℝ] N}
    (hScont : ∀ x : N, ContinuousOn (fun t : ℝ ↦ S t x) (Set.Ici 0))
    (hSduhamel : ∀ (x : N) (φ : StrongDual ℝ N) (t : ℝ), 0 ≤ t →
      φ (S t x) - φ x = ∫ r in (0 : ℝ)..t, φ (S r (A x)))
    {p₀ h₀ : Seminorm ℝ N} (hp₀_cont : Continuous p₀)
    (hSAdom : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x : N, p₀ (S r (A x)) ≤ h₀ x)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc (0 : ℝ) T) (x : N) :
    p₀ (S t x - S s x) ≤ |t - s| * h₀ x := by
  let z : p₀.LocalCompletion := p₀.toLocalCompletion (S t x - S s x)
  obtain ⟨g, hg_norm, hgz⟩ := exists_dual_vector'' (𝕜 := ℝ) z
  rw [RCLike.ofReal_real_eq_id, id_eq] at hgz
  let φ : StrongDual ℝ N := g.comp ⟨p₀.toLocalCompletion, p₀.continuous_toLocalCompletion hp₀_cont⟩
  have hφ_le : ∀ y : N, |φ y| ≤ p₀ y := fun y ↦ by
    calc |φ y| = ‖g (p₀.toLocalCompletion y)‖ := by simp [φ, Real.norm_eq_abs]
      _ ≤ ‖g‖ * ‖p₀.toLocalCompletion y‖ := g.le_opNorm _
      _ ≤ 1 * p₀ y := by
        rw [Seminorm.norm_toLocalCompletion]
        exact mul_le_mul_of_nonneg_right hg_norm (apply_nonneg _ _)
      _ = p₀ y := one_mul _
  have hint_0s : IntervalIntegrable (fun r ↦ φ (S r (A x))) volume 0 s :=
    (φ.continuous.comp_continuousOn
      ((hScont (A x)).mono (fun _ (hr : _ ∈ Set.Icc 0 s) ↦ hr.1))).intervalIntegrable_of_Icc hs.1
  have hint_0t : IntervalIntegrable (fun r ↦ φ (S r (A x))) volume 0 t :=
    (φ.continuous.comp_continuousOn
      ((hScont (A x)).mono (fun _ (hr : _ ∈ Set.Icc 0 t) ↦ hr.1))).intervalIntegrable_of_Icc ht.1
  have hdiff : φ (S t x - S s x) = ∫ r in s..t, φ (S r (A x)) := by
    rw [map_sub]
    have h1 := hSduhamel x φ t ht.1
    have h2 := hSduhamel x φ s hs.1
    have h3 : (∫ r in (0 : ℝ)..t, φ (S r (A x))) - (∫ r in (0 : ℝ)..s, φ (S r (A x))) =
        ∫ r in s..t, φ (S r (A x)) := by
      have := intervalIntegral.integral_add_adjacent_intervals hint_0s
        (hint_0s.symm.trans hint_0t)
      linarith
    linarith
  have hbd : ∀ r ∈ Set.uIoc s t, ‖φ (S r (A x))‖ ≤ h₀ x := by
    intro r hr
    have hr_mem : r ∈ Set.Icc (0 : ℝ) T := by
      rcases le_total s t with hst | hts
      · rw [Set.uIoc_of_le hst] at hr
        exact ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩
      · rw [Set.uIoc_of_ge hts] at hr
        exact ⟨ht.1.trans hr.1.le, hr.2.trans hs.2⟩
    rw [Real.norm_eq_abs]
    exact (hφ_le _).trans (hSAdom r hr_mem x)
  have hnorm_eq : p₀ (S t x - S s x) = φ (S t x - S s x) := by
    rw [← Seminorm.norm_toLocalCompletion p₀, ← hgz]; rfl
  rw [hnorm_eq, hdiff]
  have hres := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs] at hres
  exact (le_abs_self _).trans (hres.trans_eq (mul_comm _ _))

/-- Quadratic increment bound on the lifted Ornstein–Uhlenbeck covariance kernel:
`K_{t,t}(u, u) - 2 K_{s,t}(u, u) + K_{s,s}(u, u) ≤ (1 + T + T^2) * |t - s| * ‖u‖^2`. -/
theorem nuclearOUKernelLift_increment_le [IsTopologicalAddGroup N]
    {T : ℝ} (hT : 0 < T) {A : N →L[ℝ] N} {S : ℝ → N →L[ℝ] N}
    (hScont : ∀ x : N, ContinuousOn (fun t : ℝ ↦ S t x) (Set.Ici 0))
    (hSduhamel : ∀ (x : N) (φ : StrongDual ℝ N) (t : ℝ), 0 ≤ t →
      φ (S t x) - φ x = ∫ r in (0 : ℝ)..t, φ (S r (A x)))
    {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ}
    (hB_symm : ∀ x y : N, B x y = B y x) (hQ₀_symm : ∀ x y : N, Q₀ x y = Q₀ y x)
    {p₀ h₀ : Seminorm ℝ N} (hp₀_cont : Continuous p₀)
    (hQ₀ : ∀ x y : N, |Q₀ x y| ≤ p₀ x * p₀ y) (hB : ∀ x y : N, |B x y| ≤ p₀ x * p₀ y)
    (hSdom : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x : N, p₀ (S r x) ≤ h₀ x)
    (hSAdom : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x : N, p₀ (S r (A x)) ≤ h₀ x)
    (s t : Set.Icc (0 : ℝ) T) (u : h₀.LocalCompletion) :
    nuclearOUKernelLift hT hScont hp₀_cont hQ₀ hB hSdom t t u u -
      2 * nuclearOUKernelLift hT hScont hp₀_cont hQ₀ hB hSdom s t u u +
      nuclearOUKernelLift hT hScont hp₀_cont hQ₀ hB hSdom s s u u ≤
      (1 + T + T ^ 2) * |(t : ℝ) - (s : ℝ)| * ‖u‖ ^ 2 := by
  have hN_le : ∀ (s t : Set.Icc (0 : ℝ) T), (s : ℝ) ≤ (t : ℝ) → ∀ x : N,
      nuclearOUKernel S B Q₀ t t x x - 2 * nuclearOUKernel S B Q₀ s t x x +
        nuclearOUKernel S B Q₀ s s x x ≤
        (1 + T + T ^ 2) * ((t : ℝ) - (s : ℝ)) * h₀ x ^ 2 := by
    intro s t hst x
    have hmin_st : min (s : ℝ) (t : ℝ) = (s : ℝ) := min_eq_left hst
    have hmin_ss : min (s : ℝ) (s : ℝ) = (s : ℝ) := min_self _
    have hmin_tt : min (t : ℝ) (t : ℝ) = (t : ℝ) := min_self _
    have hQ_eq : Q₀ (S (t : ℝ) x) (S (t : ℝ) x) - 2 * Q₀ (S (s : ℝ) x) (S (t : ℝ) x) +
        Q₀ (S (s : ℝ) x) (S (s : ℝ) x) =
        Q₀ (S (t : ℝ) x - S (s : ℝ) x) (S (t : ℝ) x - S (s : ℝ) x) := by
      simp only [map_sub, sub_apply]
      rw [hQ₀_symm (S (t : ℝ) x) (S (s : ℝ) x)]
      ring
    have hint_tt : IntervalIntegrable
        (fun r ↦ B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x)) volume 0 (t : ℝ) := by
      have hc := continuousOn_B_semigroup hScont hp₀_cont hB (s := (t : ℝ)) (t := (t : ℝ)) x x
      rw [hmin_tt] at hc
      exact hc.intervalIntegrable_of_Icc t.2.1
    have hint_tt_0s : IntervalIntegrable
        (fun r ↦ B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x)) volume 0 (s : ℝ) :=
      hint_tt.mono_set (by
        rw [Set.uIcc_of_le s.2.1, Set.uIcc_of_le t.2.1]
        exact Set.Icc_subset_Icc_right hst)
    have hint_tt_st : IntervalIntegrable
        (fun r ↦ B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x)) volume (s : ℝ) (t : ℝ) :=
      hint_tt.mono_set (by
        rw [Set.uIcc_of_le hst, Set.uIcc_of_le t.2.1]
        exact Set.Icc_subset_Icc_left s.2.1)
    have hint_st : IntervalIntegrable
        (fun r ↦ B (S ((s : ℝ) - r) x) (S ((t : ℝ) - r) x)) volume 0 (s : ℝ) := by
      have hc := continuousOn_B_semigroup hScont hp₀_cont hB (s := (s : ℝ)) (t := (t : ℝ)) x x
      rw [hmin_st] at hc
      exact hc.intervalIntegrable_of_Icc s.2.1
    have hint_ss : IntervalIntegrable
        (fun r ↦ B (S ((s : ℝ) - r) x) (S ((s : ℝ) - r) x)) volume 0 (s : ℝ) := by
      have hc := continuousOn_B_semigroup hScont hp₀_cont hB (s := (s : ℝ)) (t := (s : ℝ)) x x
      rw [hmin_ss] at hc
      exact hc.intervalIntegrable_of_Icc s.2.1
    have hsplit_tt : ∫ r in (0 : ℝ)..(t : ℝ), B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x) =
        (∫ r in (0 : ℝ)..(s : ℝ), B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x)) +
        (∫ r in (s : ℝ)..(t : ℝ), B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x)) :=
      (intervalIntegral.integral_add_adjacent_intervals hint_tt_0s hint_tt_st).symm
    have hB_comb : (∫ r in (0 : ℝ)..(s : ℝ), B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x)) -
        2 * (∫ r in (0 : ℝ)..(s : ℝ), B (S ((s : ℝ) - r) x) (S ((t : ℝ) - r) x)) +
        (∫ r in (0 : ℝ)..(s : ℝ), B (S ((s : ℝ) - r) x) (S ((s : ℝ) - r) x)) =
        ∫ r in (0 : ℝ)..(s : ℝ),
          B (S ((t : ℝ) - r) x - S ((s : ℝ) - r) x) (S ((t : ℝ) - r) x - S ((s : ℝ) - r) x) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hint_tt_0s
        (hint_st.const_mul 2),
          ← intervalIntegral.integral_add (hint_tt_0s.sub (hint_st.const_mul 2))
        hint_ss]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      simp only [map_sub, sub_apply]
      rw [hB_symm (S ((t : ℝ) - r) x) (S ((s : ℝ) - r) x)]
      ring
    have hts_le_T : (t : ℝ) - (s : ℝ) ≤ T := by linarith [s.2.1, t.2.2]
    have hterm1 : Q₀ (S (t : ℝ) x - S (s : ℝ) x) (S (t : ℝ) x - S (s : ℝ) x) ≤
        T * ((t : ℝ) - (s : ℝ)) * h₀ x ^ 2 := by
      have hlip := seminorm_semigroup_sub_le hScont hSduhamel hp₀_cont hSAdom s.2 t.2 x
      rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hlip
      calc Q₀ (S (t : ℝ) x - S (s : ℝ) x) (S (t : ℝ) x - S (s : ℝ) x)
          ≤ |Q₀ (S (t : ℝ) x - S (s : ℝ) x) (S (t : ℝ) x - S (s : ℝ) x)| := le_abs_self _
        _ ≤ p₀ (S (t : ℝ) x - S (s : ℝ) x) * p₀ (S (t : ℝ) x - S (s : ℝ) x) := hQ₀ _ _
        _ ≤ (((t : ℝ) - (s : ℝ)) * h₀ x) * (((t : ℝ) - (s : ℝ)) * h₀ x) :=
            mul_le_mul hlip hlip (apply_nonneg _ _)
              (mul_nonneg (sub_nonneg.mpr hst) (apply_nonneg _ _))
        _ = ((t : ℝ) - (s : ℝ)) * ((t : ℝ) - (s : ℝ)) * h₀ x ^ 2 := by ring
        _ ≤ T * ((t : ℝ) - (s : ℝ)) * h₀ x ^ 2 := by gcongr
    have hterm2 : ∫ r in (0 : ℝ)..(s : ℝ),
        B (S ((t : ℝ) - r) x - S ((s : ℝ) - r) x) (S ((t : ℝ) - r) x - S ((s : ℝ) - r) x) ≤
        T ^ 2 * ((t : ℝ) - (s : ℝ)) * h₀ x ^ 2 := by
      have hbd : ∀ r ∈ Set.uIoc (0 : ℝ) (s : ℝ),
          ‖B (S ((t : ℝ) - r) x - S ((s : ℝ) - r) x) (S ((t : ℝ) - r) x - S ((s : ℝ) - r) x)‖ ≤
            T * ((t : ℝ) - (s : ℝ)) * h₀ x ^ 2 := by
        intro r hr
        rw [Set.uIoc_of_le s.2.1] at hr
        have hsr : (s : ℝ) - r ∈ Set.Icc (0 : ℝ) T :=
          ⟨by linarith [hr.2], by linarith [hr.1, s.2.2]⟩
        have htr : (t : ℝ) - r ∈ Set.Icc (0 : ℝ) T :=
          ⟨by linarith [hr.2, hst], by linarith [hr.1, t.2.2]⟩
        have hlip := seminorm_semigroup_sub_le hScont hSduhamel hp₀_cont hSAdom hsr htr x
        rw [show (t : ℝ) - r - ((s : ℝ) - r) = (t : ℝ) - (s : ℝ) by ring,
          abs_of_nonneg (sub_nonneg.mpr hst)] at hlip
        rw [Real.norm_eq_abs]
        calc |B (S ((t : ℝ) - r) x - S ((s : ℝ) - r) x) (S ((t : ℝ) - r) x - S ((s : ℝ) - r) x)|
            ≤ p₀ (S ((t : ℝ) - r) x - S ((s : ℝ) - r) x) *
                p₀ (S ((t : ℝ) - r) x - S ((s : ℝ) - r) x) := hB _ _
          _ ≤ (((t : ℝ) - (s : ℝ)) * h₀ x) * (((t : ℝ) - (s : ℝ)) * h₀ x) :=
              mul_le_mul hlip hlip (apply_nonneg _ _)
                (mul_nonneg (sub_nonneg.mpr hst) (apply_nonneg _ _))
          _ = ((t : ℝ) - (s : ℝ)) * ((t : ℝ) - (s : ℝ)) * h₀ x ^ 2 := by ring
          _ ≤ T * ((t : ℝ) - (s : ℝ)) * h₀ x ^ 2 := by gcongr
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg s.2.1] at h1
      calc ∫ r in (0 : ℝ)..(s : ℝ),
            B (S ((t : ℝ) - r) x - S ((s : ℝ) - r) x) (S ((t : ℝ) - r) x - S ((s : ℝ) - r) x)
          ≤ |∫ r in (0 : ℝ)..(s : ℝ),
            B (S ((t : ℝ) - r) x - S ((s : ℝ) - r) x) (S ((t : ℝ) - r) x - S ((s : ℝ) - r) x)| :=
            le_abs_self _
        _ ≤ T * ((t : ℝ) - (s : ℝ)) * h₀ x ^ 2 * (s : ℝ) := h1
        _ ≤ T * ((t : ℝ) - (s : ℝ)) * h₀ x ^ 2 * T := by gcongr; exact s.2.2
        _ = T ^ 2 * ((t : ℝ) - (s : ℝ)) * h₀ x ^ 2 := by ring
    have hterm3 : ∫ r in (s : ℝ)..(t : ℝ), B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x) ≤
        ((t : ℝ) - (s : ℝ)) * h₀ x ^ 2 := by
      have hbd : ∀ r ∈ Set.uIoc (s : ℝ) (t : ℝ),
          ‖B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x)‖ ≤ h₀ x ^ 2 := by
        intro r hr
        rw [Set.uIoc_of_le hst] at hr
        have htr : (t : ℝ) - r ∈ Set.Icc (0 : ℝ) T :=
          ⟨by linarith [hr.2], by linarith [hr.1, s.2.1, t.2.2]⟩
        rw [Real.norm_eq_abs, sq]
        exact (hB _ _).trans (mul_le_mul (hSdom _ htr x) (hSdom _ htr x) (apply_nonneg _ _)
          (apply_nonneg _ _))
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at h1
      exact (le_abs_self _).trans (h1.trans_eq (mul_comm _ _))
    simp only [nuclearOUKernel_def, hmin_tt, hmin_st, hmin_ss]
    rw [hsplit_tt]
    have hrearr : Q₀ (S (t : ℝ) x) (S (t : ℝ) x) +
        ((∫ r in (0 : ℝ)..(s : ℝ), B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x)) +
          ∫ r in (s : ℝ)..(t : ℝ), B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x)) -
        2 * (Q₀ (S (s : ℝ) x) (S (t : ℝ) x) +
          ∫ r in (0 : ℝ)..(s : ℝ), B (S ((s : ℝ) - r) x) (S ((t : ℝ) - r) x)) +
        (Q₀ (S (s : ℝ) x) (S (s : ℝ) x) +
          ∫ r in (0 : ℝ)..(s : ℝ), B (S ((s : ℝ) - r) x) (S ((s : ℝ) - r) x)) =
        (Q₀ (S (t : ℝ) x) (S (t : ℝ) x) - 2 * Q₀ (S (s : ℝ) x) (S (t : ℝ) x) +
          Q₀ (S (s : ℝ) x) (S (s : ℝ) x)) +
        ((∫ r in (0 : ℝ)..(s : ℝ), B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x)) -
          2 * (∫ r in (0 : ℝ)..(s : ℝ), B (S ((s : ℝ) - r) x) (S ((t : ℝ) - r) x)) +
          (∫ r in (0 : ℝ)..(s : ℝ), B (S ((s : ℝ) - r) x) (S ((s : ℝ) - r) x))) +
        ∫ r in (s : ℝ)..(t : ℝ), B (S ((t : ℝ) - r) x) (S ((t : ℝ) - r) x) := by ring
    rw [hrearr, hQ_eq, hB_comb]
    linarith
  induction u using h₀.localCompletionInduction with
  | hclosed =>
    refine isClosed_le ?_ (by fun_prop)
    have hc1 := (nuclearOUKernelLift hT hScont hp₀_cont hQ₀ hB hSdom
      t t).isBoundedBilinearMap.continuous.comp (continuous_id.prodMk continuous_id)
    have hc2 := (nuclearOUKernelLift hT hScont hp₀_cont hQ₀ hB hSdom
      s t).isBoundedBilinearMap.continuous.comp (continuous_id.prodMk continuous_id)
    have hc3 := (nuclearOUKernelLift hT hScont hp₀_cont hQ₀ hB hSdom
      s s).isBoundedBilinearMap.continuous.comp (continuous_id.prodMk continuous_id)
    exact (hc1.sub (continuous_const.mul hc2)).add hc3
  | ih x =>
    simp only [nuclearOUKernelLift_apply_toLocalCompletion, Seminorm.norm_toLocalCompletion]
    rcases le_total (s : ℝ) (t : ℝ) with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
      exact hN_le s t hst x
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
      have hsym := nuclearOUKernel_symm (S := S) hB_symm hQ₀_symm s t x x
      have h := hN_le t s hts x
      linarith

/-! ### Duhamel–Fubini Covariance Identities -/

private lemma integral_triangle_swap {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc a b ×ˢ Set.Icc a b)) :
    ∫ u in a..b, ∫ q in a..u, f u q = ∫ q in a..b, ∫ u in q..b, f u q := by
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hS_meas : MeasurableSet S := isClosed_le continuous_snd continuous_fst |>.measurableSet
  let F : ℝ × ℝ → ℝ := S.indicator (fun p ↦ f p.1 p.2)
  have hF_int : Integrable F ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc a b)))
    := by
    rw [Measure.prod_restrict]
    have hcomp : IsCompact (Set.Icc a b ×ˢ Set.Icc a b) := isCompact_Icc.prod isCompact_Icc
    have hf_int : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Ioc a b ×ˢ Set.Ioc a b)
        (volume.prod volume) :=
      (hf.integrableOn_compact hcomp).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self
        Set.Ioc_subset_Icc_self)
    exact hf_int.indicator hS_meas
  have hlhs : ∫ u in a..b, ∫ q in a..u, f u q =
      ∫ p, F p ∂((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc a b))) := by
    rw [MeasureTheory.integral_prod F hF_int, intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [intervalIntegral.integral_of_le hu.1.le]
    have hsplit : Set.Ioc a b = Set.Ioc a u ∪ Set.Ioc u b :=
      (Set.Ioc_union_Ioc_eq_Ioc hu.1.le hu.2).symm
    have hdisj : Disjoint (Set.Ioc a u) (Set.Ioc u b) := Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hFi : IntegrableOn (fun q ↦ F (u, q)) (Set.Ioc a b) := by
      have hfu : ContinuousOn (fun q ↦ f u q) (Set.Icc a b) :=
        hf.comp (continuous_const.prodMk continuous_id).continuousOn fun q hq ↦
          ⟨⟨hu.1.le, hu.2⟩, hq⟩
      have h1 : IntegrableOn (fun q ↦ f u q) (Set.Ioc a b) :=
        (hfu.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      exact (h1.indicator (isClosed_Iic (a := u)).measurableSet).congr_fun
        (fun q _ ↦ by simp [F, S, Set.indicator]) measurableSet_Ioc
    have hFi' : IntegrableOn (fun q ↦ F (u, q)) (Set.Ioc a u ∪ Set.Ioc u b) := hsplit ▸ hFi
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
      (hFi'.mono_set Set.subset_union_left) (hFi'.mono_set Set.subset_union_right)]
    have hzero : ∫ q in Set.Ioc u b, F (u, q) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun q hq ↦
        Set.indicator_of_notMem (not_le.mpr hq.1) _
    rw [hzero, add_zero]
    refine setIntegral_congr_fun measurableSet_Ioc fun q hq ↦ ?_
    exact (Set.indicator_of_mem (show (u, q) ∈ S from hq.2)
      (fun p : ℝ × ℝ ↦ f p.1 p.2)).symm
  have hrhs : ∫ q in a..b, ∫ u in q..b, f u q =
      ∫ p, F p ∂((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc a b))) := by
    rw [MeasureTheory.integral_prod_symm F hF_int, intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun q hq ↦ ?_
    rw [intervalIntegral.integral_of_le hq.2]
    have hsplit : Set.Ioc a b = Set.Ioc a q ∪ Set.Ioc q b :=
      (Set.Ioc_union_Ioc_eq_Ioc hq.1.le hq.2).symm
    have hdisj : Disjoint (Set.Ioc a q) (Set.Ioc q b) := Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hFi : IntegrableOn (fun u ↦ F (u, q)) (Set.Ioc a b) := by
      have hfq : ContinuousOn (fun u ↦ f u q) (Set.Icc a b) :=
        hf.comp (continuous_id.prodMk continuous_const).continuousOn fun u hu ↦
          ⟨hu, ⟨hq.1.le, hq.2⟩⟩
      have h1 : IntegrableOn (fun u ↦ f u q) (Set.Ioc a b) :=
        (hfq.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      exact (h1.indicator (isClosed_Ici (a := q)).measurableSet).congr_fun
        (fun u _ ↦ by simp [F, S, Set.indicator]) measurableSet_Ioc
    have hFi' : IntegrableOn (fun u ↦ F (u, q)) (Set.Ioc a q ∪ Set.Ioc q b) := hsplit ▸ hFi
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
      (hFi'.mono_set Set.subset_union_left) (hFi'.mono_set Set.subset_union_right)]
    have hzero : ∫ u in Set.Ioc a q, F (u, q) = 0 := by
      have hmeas0 : volume (Set.Ioc a q ∩ {u | q ≤ u}) = 0 := by
        refine measure_mono_null
          (fun u ⟨hu1, hu2⟩ ↦ Set.mem_singleton_iff.mpr (le_antisymm hu1.2 hu2))
          (measure_singleton q)
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [compl_mem_ae_iff.mpr hmeas0] with u hu hmem
      have hlt : ¬ q ≤ u := fun hq_le ↦ hu ⟨hmem, hq_le⟩
      exact Set.indicator_of_notMem hlt _
    rw [hzero, zero_add]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    exact (Set.indicator_of_mem (show (u, q) ∈ S from hu.1.le)
      (fun p : ℝ × ℝ ↦ f p.1 p.2)).symm
  rw [hlhs, hrhs]

private lemma integral_rect_swap {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d)) :
    ∫ u in a..b, ∫ q in c..d, f u q = ∫ q in c..d, ∫ u in a..b, f u q := by
  have hF_int : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  rw [← MeasureTheory.integral_prod (fun p : ℝ × ℝ ↦ f p.1 p.2) hF_int,
    ← MeasureTheory.integral_prod_symm (fun p : ℝ × ℝ ↦ f p.1 p.2) hF_int]

private lemma duhamel_sub_integral
    {A : N →L[ℝ] N} {S : ℝ → N →L[ℝ] N}
    (hScont : ∀ x : N, ContinuousOn (fun t : ℝ ↦ S t x) (Set.Ici 0))
    (hSduhamel : ∀ (x : N) (φ : StrongDual ℝ N) (t : ℝ), 0 ≤ t →
      φ (S t x) - φ x = ∫ r in (0 : ℝ)..t, φ (S r (A x)))
    (x : N) (φ : StrongDual ℝ N) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    φ (S b x) - φ (S a x) = ∫ r in a..b, φ (S r (A x)) := by
  have hint_0a : IntervalIntegrable (fun r ↦ φ (S r (A x))) volume 0 a :=
    (φ.continuous.comp_continuousOn
      ((hScont (A x)).mono (fun _ (hr : _ ∈ Set.Icc 0 a) ↦ hr.1))).intervalIntegrable_of_Icc ha
  have hint_ab : IntervalIntegrable (fun r ↦ φ (S r (A x))) volume a b :=
    (φ.continuous.comp_continuousOn
      ((hScont (A x)).mono
        (fun _ (hr : _ ∈ Set.Icc a b) ↦ ha.trans hr.1))).intervalIntegrable_of_Icc hab
  have h1 := hSduhamel x φ b (ha.trans hab)
  have h2 := hSduhamel x φ a ha
  have h3 := intervalIntegral.integral_add_adjacent_intervals hint_0a hint_ab
  linarith

private lemma duhamel_shift_integral
    {A : N →L[ℝ] N} {S : ℝ → N →L[ℝ] N}
    (hScont : ∀ x : N, ContinuousOn (fun t : ℝ ↦ S t x) (Set.Ici 0))
    (hSduhamel : ∀ (x : N) (φ : StrongDual ℝ N) (t : ℝ), 0 ≤ t →
      φ (S t x) - φ x = ∫ r in (0 : ℝ)..t, φ (S r (A x)))
    (x : N) (φ : StrongDual ℝ N) {q a b : ℝ} (hqa : q ≤ a) (hab : a ≤ b) :
    ∫ r in a..b, φ (S (r - q) (A x)) = φ (S (b - q) x) - φ (S (a - q) x) := by
  rw [intervalIntegral.integral_comp_sub_right (fun w ↦ φ (S w (A x))) q]
  exact (duhamel_sub_integral hScont hSduhamel x φ (sub_nonneg.mpr hqa)
    (sub_le_sub_right hab q)).symm

private lemma continuousOn_B_shift_2d [IsTopologicalAddGroup N]
    {S : ℝ → N →L[ℝ] N} (hScont : ∀ x : N, ContinuousOn (fun t : ℝ ↦ S t x) (Set.Ici 0))
    {B : N →L[ℝ] N →L[ℝ] ℝ} {p₀ : Seminorm ℝ N} (hp₀_cont : Continuous p₀)
    (hB : ∀ x y : N, |B x y| ≤ p₀ x * p₀ y)
    {a b c d u : ℝ} (hca : d ≤ a) (hdu : d ≤ u) (x y : N) :
    ContinuousOn (fun p : ℝ × ℝ ↦ B (S (p.1 - p.2) x) (S (u - p.2) y))
      (Set.Icc a b ×ˢ Set.Icc c d) := by
  have hjoint := continuous_bilinear_of_seminorm_bound hp₀_cont hB
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ S (p.1 - p.2) x) (Set.Icc a b ×ˢ Set.Icc c d) :=
    (hScont x).comp (continuous_fst.sub continuous_snd).continuousOn fun p hp ↦ by
      change 0 ≤ p.1 - p.2; linarith [hp.1.1, hp.2.2]
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ S (u - p.2) y) (Set.Icc a b ×ˢ Set.Icc c d) :=
    (hScont y).comp (continuous_const.sub continuous_snd).continuousOn fun p hp ↦ by
      change 0 ≤ u - p.2; linarith [hp.2.2]
  exact hjoint.comp_continuousOn (h1.prodMk h2)

/-- **Duhamel–Fubini covariance orthogonality (past increment)**: for `0 ≤ u ≤ s ≤ t`,
`K_N(t, u, x, v) - K_N(s, u, x, v) - ∫_s^t K_N(r, u, Ax, v) dr = 0`. -/
theorem nuclearOUKernel_increment_orthogonal [IsTopologicalAddGroup N]
    {A : N →L[ℝ] N} {S : ℝ → N →L[ℝ] N}
    (hScont : ∀ x : N, ContinuousOn (fun t : ℝ ↦ S t x) (Set.Ici 0))
    (hSduhamel : ∀ (x : N) (φ : StrongDual ℝ N) (t : ℝ), 0 ≤ t →
      φ (S t x) - φ x = ∫ r in (0 : ℝ)..t, φ (S r (A x)))
    {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ}
    (hB_symm : ∀ x y : N, B x y = B y x) (hQ₀_symm : ∀ x y : N, Q₀ x y = Q₀ y x)
    {p₀ : Seminorm ℝ N} (hp₀_cont : Continuous p₀)
    (hB : ∀ x y : N, |B x y| ≤ p₀ x * p₀ y)
    {u s t : ℝ} (hu : 0 ≤ u) (hus : u ≤ s) (hst : s ≤ t) (x v : N) :
    nuclearOUKernel S B Q₀ t u x v - nuclearOUKernel S B Q₀ s u x v -
      ∫ r in s..t, nuclearOUKernel S B Q₀ r u (A x) v = 0 := by
  have hQ_part : Q₀ (S t x) (S u v) - Q₀ (S s x) (S u v) =
      ∫ r in s..t, Q₀ (S r (A x)) (S u v) := by
    have h := duhamel_sub_integral hScont hSduhamel x (Q₀ (S u v)) (hu.trans hus) hst
    simpa only [hQ₀_symm (S u v)] using h
  have hcont2 := continuousOn_B_shift_2d hScont hp₀_cont hB (a := s) (b := t) (c := 0) (d := u)
    hus le_rfl (A x) v
  have hB_swap : ∫ r in s..t, ∫ q in (0 : ℝ)..u, B (S (r - q) (A x)) (S (u - q) v) =
      ∫ q in (0 : ℝ)..u, (B (S (t - q) x) (S (u - q) v) - B (S (s - q) x) (S (u - q) v)) := by
    rw [integral_rect_swap hst hu hcont2]
    refine intervalIntegral.integral_congr fun q hq ↦ ?_
    rw [Set.uIcc_of_le hu] at hq
    have h := duhamel_shift_integral hScont hSduhamel x (B (S (u - q) v)) (hq.2.trans hus) hst
    simpa only [hB_symm (S (u - q) v)] using h
  have hint_t : IntervalIntegrable (fun q ↦ B (S (t - q) x) (S (u - q) v)) volume 0 u := by
    have hc := continuousOn_B_semigroup hScont hp₀_cont hB (s := t) (t := u) x v
    rw [min_eq_right (hus.trans hst)] at hc
    exact hc.intervalIntegrable_of_Icc hu
  have hint_s : IntervalIntegrable (fun q ↦ B (S (s - q) x) (S (u - q) v)) volume 0 u := by
    have hc := continuousOn_B_semigroup hScont hp₀_cont hB (s := s) (t := u) x v
    rw [min_eq_right hus] at hc
    exact hc.intervalIntegrable_of_Icc hu
  have hint_Q : IntervalIntegrable (fun r ↦ Q₀ (S r (A x)) (S u v)) volume s t := by
    have hc : ContinuousOn (fun r ↦ Q₀ (S u v) (S r (A x))) (Set.Icc s t) :=
      (Q₀ (S u v)).continuous.comp_continuousOn
        ((hScont (A x)).mono (fun _ (hr : _ ∈ Set.Icc s t) ↦ (hu.trans hus).trans hr.1))
    simpa only [hQ₀_symm (S u v)] using hc.intervalIntegrable_of_Icc hst
  have hint_B_r : IntervalIntegrable
      (fun r ↦ ∫ q in (0 : ℝ)..u, B (S (r - q) (A x)) (S (u - q) v)) volume s t := by
    have hF_int : Integrable (fun p : ℝ × ℝ ↦ B (S (p.1 - p.2) (A x)) (S (u - p.2) v))
        ((volume.restrict (Set.Ioc s t)).prod (volume.restrict (Set.Ioc 0 u))) := by
      rw [Measure.prod_restrict]
      exact (hcont2.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    simp_rw [intervalIntegral.integral_of_le hu]
    exact hF_int.integral_prod_left
  have hrew : ∫ r in s..t, nuclearOUKernel S B Q₀ r u (A x) v =
      (∫ r in s..t, Q₀ (S r (A x)) (S u v)) +
      ∫ r in s..t, ∫ q in (0 : ℝ)..u, B (S (r - q) (A x)) (S (u - q) v) := by
    have hcongr : ∫ r in s..t, nuclearOUKernel S B Q₀ r u (A x) v =
        ∫ r in s..t, (Q₀ (S r (A x)) (S u v) +
          ∫ q in (0 : ℝ)..u, B (S (r - q) (A x)) (S (u - q) v)) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hst] at hr
      simp [nuclearOUKernel_def, min_eq_right (hus.trans hr.1)]
    rw [hcongr, intervalIntegral.integral_add hint_Q hint_B_r]
  rw [nuclearOUKernel_def, nuclearOUKernel_def, min_eq_right (hus.trans hst), min_eq_right hus,
    hrew, hB_swap, intervalIntegral.integral_sub hint_t hint_s]
  linarith

/-- **Duhamel–Fubini covariance formula (intermediate time)**: for `0 ≤ s ≤ u ≤ t`,
`K_N(t, u, x, y) - K_N(s, u, x, y) - ∫_s^t K_N(r, u, Ax, y) dr = ∫_s^u B(x, S_{u-q} y) dq`. -/
theorem nuclearOUKernel_increment_cov [IsTopologicalAddGroup N]
    {A : N →L[ℝ] N} {S : ℝ → N →L[ℝ] N}
    (hS0 : S 0 = ContinuousLinearMap.id ℝ N)
    (hScont : ∀ x : N, ContinuousOn (fun t : ℝ ↦ S t x) (Set.Ici 0))
    (hSduhamel : ∀ (x : N) (φ : StrongDual ℝ N) (t : ℝ), 0 ≤ t →
      φ (S t x) - φ x = ∫ r in (0 : ℝ)..t, φ (S r (A x)))
    {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ}
    (hB_symm : ∀ x y : N, B x y = B y x) (hQ₀_symm : ∀ x y : N, Q₀ x y = Q₀ y x)
    {p₀ : Seminorm ℝ N} (hp₀_cont : Continuous p₀)
    (hB : ∀ x y : N, |B x y| ≤ p₀ x * p₀ y)
    {s u t : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (x y : N) :
    nuclearOUKernel S B Q₀ t u x y - nuclearOUKernel S B Q₀ s u x y -
      ∫ r in s..t, nuclearOUKernel S B Q₀ r u (A x) y =
      ∫ q in s..u, B x (S (u - q) y) := by
  have hu : 0 ≤ u := hs.trans hsu
  have hst : s ≤ t := hsu.trans hut
  have hQ_part : Q₀ (S t x) (S u y) - Q₀ (S s x) (S u y) =
      ∫ r in s..t, Q₀ (S r (A x)) (S u y) := by
    have h := duhamel_sub_integral hScont hSduhamel x (Q₀ (S u y)) hs hst
    simpa only [hQ₀_symm (S u y)] using h
  have hcont_ut : ContinuousOn (fun p : ℝ × ℝ ↦ B (S (p.1 - p.2) (A x)) (S (u - p.2) y))
      (Set.Icc u t ×ˢ Set.Icc 0 u) :=
    continuousOn_B_shift_2d hScont hp₀_cont hB le_rfl le_rfl (A x) y
  have hcont_su_0s : ContinuousOn (fun p : ℝ × ℝ ↦ B (S (p.1 - p.2) (A x)) (S (u - p.2) y))
      (Set.Icc s u ×ˢ Set.Icc 0 s) :=
    continuousOn_B_shift_2d hScont hp₀_cont hB le_rfl hsu (A x) y
  let ftri : ℝ → ℝ → ℝ := fun r q ↦ B (S (max 0 (r - q)) (A x)) (S (u - q) y)
  have hcont_tri : ContinuousOn (fun p : ℝ × ℝ ↦ ftri p.1 p.2) (Set.Icc s u ×ˢ Set.Icc s u) := by
    have hjoint := continuous_bilinear_of_seminorm_bound hp₀_cont hB
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ S (max 0 (p.1 - p.2)) (A x))
        (Set.Icc s u ×ˢ Set.Icc s u) :=
      (hScont (A x)).comp (continuous_const.max (continuous_fst.sub continuous_snd)).continuousOn
        fun _ _ ↦ le_max_left 0 _
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ S (u - p.2) y) (Set.Icc s u ×ˢ Set.Icc s u) :=
      (hScont y).comp (continuous_const.sub continuous_snd).continuousOn fun p hp ↦
        sub_nonneg.mpr hp.2.2
    exact hjoint.comp_continuousOn (h1.prodMk h2)
  have hreg1 : ∫ r in u..t, ∫ q in (0 : ℝ)..u, B (S (r - q) (A x)) (S (u - q) y) =
      (∫ q in (0 : ℝ)..u, B (S (t - q) x) (S (u - q) y)) -
      (∫ q in (0 : ℝ)..u, B (S (u - q) x) (S (u - q) y)) := by
    rw [integral_rect_swap hut hu hcont_ut]
    have hcongr : ∫ q in (0 : ℝ)..u, ∫ r in u..t, B (S (r - q) (A x)) (S (u - q) y) =
        ∫ q in (0 : ℝ)..u, (B (S (t - q) x) (S (u - q) y) - B (S (u - q) x) (S (u - q) y)) := by
      refine intervalIntegral.integral_congr fun q hq ↦ ?_
      rw [Set.uIcc_of_le hu] at hq
      have h := duhamel_shift_integral hScont hSduhamel x (B (S (u - q) y)) hq.2 hut
      simpa only [hB_symm (S (u - q) y)] using h
    have hi1 : IntervalIntegrable (fun q ↦ B (S (t - q) x) (S (u - q) y)) volume 0 u := by
      have hc := continuousOn_B_semigroup hScont hp₀_cont hB (s := t) (t := u) x y
      rw [min_eq_right hut] at hc
      exact hc.intervalIntegrable_of_Icc hu
    have hi2 : IntervalIntegrable (fun q ↦ B (S (u - q) x) (S (u - q) y)) volume 0 u := by
      have hc := continuousOn_B_semigroup hScont hp₀_cont hB (s := u) (t := u) x y
      rw [min_self] at hc
      exact hc.intervalIntegrable_of_Icc hu
    rw [hcongr, intervalIntegral.integral_sub hi1 hi2]
  have hreg2 : ∫ r in s..u, ∫ q in (0 : ℝ)..s, B (S (r - q) (A x)) (S (u - q) y) =
      (∫ q in (0 : ℝ)..s, B (S (u - q) x) (S (u - q) y)) -
      (∫ q in (0 : ℝ)..s, B (S (s - q) x) (S (u - q) y)) := by
    rw [integral_rect_swap hsu hs hcont_su_0s]
    have hcongr : ∫ q in (0 : ℝ)..s, ∫ r in s..u, B (S (r - q) (A x)) (S (u - q) y) =
        ∫ q in (0 : ℝ)..s, (B (S (u - q) x) (S (u - q) y) - B (S (s - q) x) (S (u - q) y)) := by
      refine intervalIntegral.integral_congr fun q hq ↦ ?_
      rw [Set.uIcc_of_le hs] at hq
      have h := duhamel_shift_integral hScont hSduhamel x (B (S (u - q) y)) hq.2 hsu
      simpa only [hB_symm (S (u - q) y)] using h
    have hi1 : IntervalIntegrable (fun q ↦ B (S (u - q) x) (S (u - q) y)) volume 0 s := by
      have hc := continuousOn_B_semigroup hScont hp₀_cont hB (s := u) (t := u) x y
      rw [min_self] at hc
      exact (hc.mono fun _ (hq : _ ∈ Set.Icc 0 s) ↦ ⟨hq.1,
        hq.2.trans hsu⟩).intervalIntegrable_of_Icc
        hs
    have hi2 : IntervalIntegrable (fun q ↦ B (S (s - q) x) (S (u - q) y)) volume 0 s := by
      have hc := continuousOn_B_semigroup hScont hp₀_cont hB (s := s) (t := u) x y
      rw [min_eq_left hsu] at hc
      exact hc.intervalIntegrable_of_Icc hs
    rw [hcongr, intervalIntegral.integral_sub hi1 hi2]
  have hreg3 : ∫ r in s..u, ∫ q in s..r, B (S (r - q) (A x)) (S (u - q) y) =
      (∫ q in s..u, B (S (u - q) x) (S (u - q) y)) -
      (∫ q in s..u, B x (S (u - q) y)) := by
    have hlhs : ∫ r in s..u, ∫ q in s..r, B (S (r - q) (A x)) (S (u - q) y) =
        ∫ r in s..u, ∫ q in s..r, ftri r q := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hsu] at hr
      refine intervalIntegral.integral_congr fun q hq ↦ ?_
      rw [Set.uIcc_of_le hr.1] at hq
      simp [ftri, max_eq_right (sub_nonneg.mpr hq.2)]
    rw [hlhs, integral_triangle_swap hsu hcont_tri]
    have hcongr : ∫ q in s..u, ∫ r in q..u, ftri r q =
        ∫ q in s..u, (B (S (u - q) x) (S (u - q) y) - B x (S (u - q) y)) := by
      refine intervalIntegral.integral_congr fun q hq ↦ ?_
      rw [Set.uIcc_of_le hsu] at hq
      have hin : ∫ r in q..u, ftri r q = ∫ r in q..u, B (S (r - q) (A x)) (S (u - q) y) := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [Set.uIcc_of_le hq.2] at hr
        simp [ftri, max_eq_right (sub_nonneg.mpr hr.1)]
      rw [hin]
      have h := duhamel_shift_integral hScont hSduhamel x (B (S (u - q) y)) le_rfl hq.2
      simp only [sub_self, hS0, ContinuousLinearMap.id_apply, hB_symm (S (u - q) y)] at h
      exact h
    have hi1 : IntervalIntegrable (fun q ↦ B (S (u - q) x) (S (u - q) y)) volume s u := by
      have hc := continuousOn_B_semigroup hScont hp₀_cont hB (s := u) (t := u) x y
      rw [min_self] at hc
      exact (hc.mono fun _ (hq : _ ∈ Set.Icc s u) ↦ ⟨hs.trans hq.1, hq.2⟩).intervalIntegrable_of_Icc
        hsu
    have hi2 : IntervalIntegrable (fun q ↦ B x (S (u - q) y)) volume s u := by
      have hc : ContinuousOn (fun q ↦ B x (S (u - q) y)) (Set.Icc s u) :=
        (B x).continuous.comp_continuousOn <|
          (hScont y).comp (continuous_const.sub continuous_id).continuousOn fun q hq ↦
            sub_nonneg.mpr hq.2
      exact hc.intervalIntegrable_of_Icc hsu
    rw [hcongr, intervalIntegral.integral_sub hi1 hi2]
  have hint_Q : IntervalIntegrable (fun r ↦ Q₀ (S r (A x)) (S u y)) volume s t := by
    have hc : ContinuousOn (fun r ↦ Q₀ (S u y) (S r (A x))) (Set.Icc s t) :=
      (Q₀ (S u y)).continuous.comp_continuousOn
        ((hScont (A x)).mono (fun _ (hr : _ ∈ Set.Icc s t) ↦ hs.trans hr.1))
    simpa only [hQ₀_symm (S u y)] using hc.intervalIntegrable_of_Icc hst
  have hint_B_ut : IntervalIntegrable
      (fun r ↦ ∫ q in (0 : ℝ)..u, B (S (r - q) (A x)) (S (u - q) y)) volume u t := by
    have hF : Integrable (fun p : ℝ × ℝ ↦ B (S (p.1 - p.2) (A x)) (S (u - p.2) y))
        ((volume.restrict (Set.Ioc u t)).prod (volume.restrict (Set.Ioc 0 u))) := by
      rw [Measure.prod_restrict]
      exact (hcont_ut.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hut]
    simp_rw [intervalIntegral.integral_of_le hu]
    exact hF.integral_prod_left
  have hint_B_su0s : IntervalIntegrable
      (fun r ↦ ∫ q in (0 : ℝ)..s, B (S (r - q) (A x)) (S (u - q) y)) volume s u := by
    have hF : Integrable (fun p : ℝ × ℝ ↦ B (S (p.1 - p.2) (A x)) (S (u - p.2) y))
        ((volume.restrict (Set.Ioc s u)).prod (volume.restrict (Set.Ioc 0 s))) := by
      rw [Measure.prod_restrict]
      exact (hcont_su_0s.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hsu]
    simp_rw [intervalIntegral.integral_of_le hs]
    exact hF.integral_prod_left
  have hint_B_tri : IntervalIntegrable
      (fun r ↦ ∫ q in s..r, B (S (r - q) (A x)) (S (u - q) y)) volume s u := by
    let S_tri : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
    have hS_meas : MeasurableSet S_tri := isClosed_le continuous_snd continuous_fst |>.measurableSet
    have hF : Integrable (S_tri.indicator fun p : ℝ × ℝ ↦ ftri p.1 p.2)
        ((volume.restrict (Set.Ioc s u)).prod (volume.restrict (Set.Ioc s u))) := by
      rw [Measure.prod_restrict]
      exact ((hcont_tri.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)).indicator hS_meas
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hsu]
    refine IntegrableOn.congr_fun hF.integral_prod_left (fun r hr ↦ ?_) measurableSet_Ioc
    rw [intervalIntegral.integral_of_le hr.1.le]
    have hsplit : Set.Ioc s u = Set.Ioc s r ∪ Set.Ioc r u :=
      (Set.Ioc_union_Ioc_eq_Ioc hr.1.le hr.2).symm
    have hdisj : Disjoint (Set.Ioc s r) (Set.Ioc r u) := Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hfr : IntegrableOn (fun q ↦ S_tri.indicator (fun p : ℝ × ℝ ↦ ftri p.1 p.2) (r, q))
        (Set.Ioc s u) := by
      have hc : ContinuousOn (fun q ↦ ftri r q) (Set.Icc s u) :=
        hcont_tri.comp (continuous_const.prodMk continuous_id).continuousOn fun q hq ↦
          ⟨⟨hr.1.le, hr.2⟩, hq⟩
      exact (((hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self).indicator
        (isClosed_Iic (a := r)).measurableSet).congr_fun
        (fun q _ ↦ by simp [S_tri, Set.indicator]) measurableSet_Ioc
    have hfr' : IntegrableOn (fun q ↦ S_tri.indicator (fun p : ℝ × ℝ ↦ ftri p.1 p.2) (r, q))
        (Set.Ioc s r ∪ Set.Ioc r u) := hsplit ▸ hfr
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
      (hfr'.mono_set Set.subset_union_left) (hfr'.mono_set Set.subset_union_right)]
    have hz : ∫ q in Set.Ioc r u, S_tri.indicator (fun p : ℝ × ℝ ↦ ftri p.1 p.2) (r, q) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun q hq ↦
        Set.indicator_of_notMem (not_le.mpr hq.1) _
    rw [hz, add_zero]
    refine setIntegral_congr_fun measurableSet_Ioc fun q hq ↦ ?_
    rw [Set.indicator_of_mem hq.2]
    simp [ftri, max_eq_right (sub_nonneg.mpr hq.2)]
  have hint_B_su : IntervalIntegrable
      (fun r ↦ ∫ q in (0 : ℝ)..(min r u), B (S (r - q) (A x)) (S (u - q) y)) volume s u := by
    refine (hint_B_su0s.add hint_B_tri).congr_ae ?_
    change ∀ᵐ r ∂volume.restrict (Set.uIoc s u), _
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun r hr ↦ ?_
    rw [Set.uIoc_of_le hsu] at hr
    dsimp only
    rw [min_eq_left hr.2]
    have hc := continuousOn_B_semigroup hScont hp₀_cont hB (s := r) (t := u) (A x) y
    rw [min_eq_left hr.2] at hc
    have h1 := (hc.mono fun _ (hq : _ ∈ Set.Icc 0 s) ↦
      ⟨hq.1, hq.2.trans hr.1.le⟩).intervalIntegrable_of_Icc (μ := volume) hs
    have h2 := (hc.mono fun _ (hq : _ ∈ Set.Icc s r) ↦
      ⟨hs.trans hq.1, hq.2⟩).intervalIntegrable_of_Icc (μ := volume) hr.1.le
    exact intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hint_B_ut' : IntervalIntegrable
      (fun r ↦ ∫ q in (0 : ℝ)..(min r u), B (S (r - q) (A x)) (S (u - q) y)) volume u t := by
    refine hint_B_ut.congr_ae ?_
    change ∀ᵐ r ∂volume.restrict (Set.uIoc u t), _
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun r hr ↦ ?_
    rw [Set.uIoc_of_le hut] at hr
    dsimp only
    rw [min_eq_right hr.1.le]
  have hint_B_st : IntervalIntegrable
      (fun r ↦ ∫ q in (0 : ℝ)..(min r u), B (S (r - q) (A x)) (S (u - q) y)) volume s t :=
    hint_B_su.trans hint_B_ut'
  have hB_total : ∫ r in s..t, ∫ q in (0 : ℝ)..(min r u), B (S (r - q) (A x)) (S (u - q) y) =
      (∫ q in (0 : ℝ)..u, B (S (t - q) x) (S (u - q) y)) -
      (∫ q in (0 : ℝ)..s, B (S (s - q) x) (S (u - q) y)) -
      (∫ q in s..u, B x (S (u - q) y)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_B_su hint_B_ut']
    have hpart_ut : ∫ r in u..t, ∫ q in (0 : ℝ)..(min r u), B (S (r - q) (A x)) (S (u - q) y) =
        ∫ r in u..t, ∫ q in (0 : ℝ)..u, B (S (r - q) (A x)) (S (u - q) y) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hut] at hr
      rw [min_eq_right hr.1]
    have hpart_su : ∫ r in s..u, ∫ q in (0 : ℝ)..(min r u), B (S (r - q) (A x)) (S (u - q) y) =
        (∫ r in s..u, ∫ q in (0 : ℝ)..s, B (S (r - q) (A x)) (S (u - q) y)) +
        (∫ r in s..u, ∫ q in s..r, B (S (r - q) (A x)) (S (u - q) y)) := by
      rw [← intervalIntegral.integral_add hint_B_su0s hint_B_tri]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hsu] at hr
      rw [min_eq_left hr.2]
      have hc := continuousOn_B_semigroup hScont hp₀_cont hB (s := r) (t := u) (A x) y
      rw [min_eq_left hr.2] at hc
      have h1 := (hc.mono fun _ (hq : _ ∈ Set.Icc 0 s) ↦
        ⟨hq.1, hq.2.trans hr.1⟩).intervalIntegrable_of_Icc (μ := volume) hs
      have h2 := (hc.mono fun _ (hq : _ ∈ Set.Icc s r) ↦
        ⟨hs.trans hq.1, hq.2⟩).intervalIntegrable_of_Icc (μ := volume) hr.1
      exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
    have hsplit_uu : ∫ q in (0 : ℝ)..u, B (S (u - q) x) (S (u - q) y) =
        (∫ q in (0 : ℝ)..s, B (S (u - q) x) (S (u - q) y)) +
        (∫ q in s..u, B (S (u - q) x) (S (u - q) y)) := by
      have hc := continuousOn_B_semigroup hScont hp₀_cont hB (s := u) (t := u) x y
      rw [min_self] at hc
      have h1 := (hc.mono fun _ (hq : _ ∈ Set.Icc 0 s) ↦
        ⟨hq.1, hq.2.trans hsu⟩).intervalIntegrable_of_Icc (μ := volume) hs
      have h2 := (hc.mono fun _ (hq : _ ∈ Set.Icc s u) ↦
        ⟨hs.trans hq.1, hq.2⟩).intervalIntegrable_of_Icc (μ := volume) hsu
      exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
    rw [hpart_su, hpart_ut, hreg1, hreg2, hreg3, hsplit_uu]
    ring
  simp_rw [nuclearOUKernel_def]
  rw [min_eq_right hut, min_eq_left hsu, intervalIntegral.integral_add hint_Q hint_B_st,
    hB_total, ← hQ_part]
  ring

/-- **Duhamel–Fubini variance identity**: for `0 ≤ s ≤ t`,
`(∫_s^t B(x, S_{t-q} x) dq) - (∫_s^t ∫_s^u B(x, S_{u-q}(Ax)) dq du) = (t - s) * B x x`. -/
theorem nuclearOUKernel_increment_var
    {A : N →L[ℝ] N} {S : ℝ → N →L[ℝ] N}
    (hS0 : S 0 = ContinuousLinearMap.id ℝ N)
    (hScont : ∀ x : N, ContinuousOn (fun t : ℝ ↦ S t x) (Set.Ici 0))
    (hSduhamel : ∀ (x : N) (φ : StrongDual ℝ N) (t : ℝ), 0 ≤ t →
      φ (S t x) - φ x = ∫ r in (0 : ℝ)..t, φ (S r (A x)))
    {B : N →L[ℝ] N →L[ℝ] ℝ}
    {s t : ℝ} (hst : s ≤ t) (x : N) :
    (∫ q in s..t, B x (S (t - q) x)) -
      (∫ u in s..t, ∫ q in s..u, B x (S (u - q) (A x))) =
      (t - s) * B x x := by
  let f : ℝ → ℝ → ℝ := fun u q ↦ B x (S (max 0 (u - q)) (A x))
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc s t ×ˢ Set.Icc s t) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ S (max 0 (p.1 - p.2)) (A x))
        (Set.Icc s t ×ˢ Set.Icc s t) :=
      (hScont (A x)).comp (continuous_const.max (continuous_fst.sub continuous_snd)).continuousOn
        fun _ _ ↦ le_max_left 0 _
    exact (B x).continuous.comp_continuousOn h1
  have hlhs_eq : ∫ u in s..t, ∫ q in s..u, B x (S (u - q) (A x)) =
      ∫ u in s..t, ∫ q in s..u, f u q := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hst] at hu
    refine intervalIntegral.integral_congr fun q hq ↦ ?_
    rw [Set.uIcc_of_le hu.1] at hq
    simp [f, max_eq_right (sub_nonneg.mpr hq.2)]
  have hrhs_eq : ∫ q in s..t, ∫ u in q..t, f u q =
      ∫ q in s..t, (B x (S (t - q) x) - B x x) := by
    refine intervalIntegral.integral_congr fun q hq ↦ ?_
    rw [Set.uIcc_of_le hst] at hq
    have hinner : ∫ u in q..t, f u q = ∫ u in q..t, B x (S (u - q) (A x)) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hq.2] at hu
      simp [f, max_eq_right (sub_nonneg.mpr hu.1)]
    rw [hinner, duhamel_shift_integral hScont hSduhamel x (B x) le_rfl hq.2]
    simp [hS0]
  have hint1 : IntervalIntegrable (fun q ↦ B x (S (t - q) x)) volume s t := by
    have hc : ContinuousOn (fun q ↦ B x (S (t - q) x)) (Set.Icc s t) :=
      (B x).continuous.comp_continuousOn <|
        (hScont x).comp (continuous_const.sub continuous_id).continuousOn fun q hq ↦
          sub_nonneg.mpr hq.2
    exact hc.intervalIntegrable_of_Icc hst
  rw [hlhs_eq, integral_triangle_swap hst hf_cont, hrhs_eq,
    intervalIntegral.integral_sub hint1 intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

end OUKernel

end PaperLib.ProbabilityTheory
