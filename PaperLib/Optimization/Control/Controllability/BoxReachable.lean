module

public import PaperLib.Optimization.OptimalControl.TimeOptimalControl.Basic
public import PaperLib.Optimization.Control.Controllability.Hautus
public import PaperLib.Optimization.Control.Controllability.Steering
public import PaperLib.Geometry.Convex.Zonoid.CosineTransform
public import PaperLib.Geometry.Convex.HausdorffSymmDiff
public import Mathlib.Basic.Real.Sign

import PaperLib.Optimization.Control.TrajectoryCompactness
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Box-Constrained Linear Reachable Sets, Zonoid Realization, and Boundary Time-Optimality

Continuous-time linear reachable sets $R_a(A, B, T)$ and null-controllable sets $R_c(A, B, T)$
under symmetric unit box constraints $u(t) \in [-1, 1]^r$, their realization as finite sums of
random-segment zonoids, topological and subspace rank properties, strict interior monotonicity
under Kalman controllability, and single-input analytic bang-bang boundary characterization.

## Main declarations

- **Reachable & null-controllable sets**: `Matrix.boxReachableSet`, `Matrix.boxReachableSet_def`,
  `Matrix.mem_boxReachableSet_iff`, `Matrix.boxReachableSet_zero`,
  `Matrix.zero_mem_boxReachableSet`, `Matrix.neg_mem_boxReachableSet`,
  `Matrix.convex_boxReachableSet`, `Matrix.boxReachableSet_mono`, `Matrix.boxReachableSet_add`,
  `Matrix.boxReachableSet_eq_reachable_from_zero`, `Matrix.boxNullControllableSet`,
  `Matrix.boxNullControllableSet_def`, `Matrix.mem_boxNullControllableSet_iff`,
  `Matrix.boxNullControllableSet_eq_boxReachableSet_neg`,
  `Matrix.boxNullControllableSet_eq_image_exp_neg`.
- **Zonoid realization & continuity**: `Matrix.boxReachableConvexBody`,
  `Matrix.boxReachableConvexBody_def`, `Matrix.coe_boxReachableConvexBody`,
  `Matrix.mem_boxReachableConvexBody_iff`, `Matrix.isZonoid_boxReachableConvexBody`,
  `Matrix.innerSupportFun_boxReachableConvexBody`, `Matrix.isCompact_boxReachableSet`,
  `Matrix.isClosed_boxReachableSet`, `Matrix.continuousOn_boxReachableConvexBody`.
- **Controllability, monotonicity & rank**: `Matrix.zero_mem_interior_boxReachableSet_iff`,
  `Matrix.boxReachableSet_subset_interior_of_lt`, `Matrix.boxReachableSet_ssubset_of_lt`,
  `Matrix.disjoint_frontier_boxReachableSet_of_lt`,
  `Matrix.boxReachableSet_subset_reachableSubmodule`,
  `Matrix.interior_boxReachableSet_eq_empty_of_not_isControllable`,
  `Matrix.frontier_boxReachableSet_eq_of_not_isControllable`,
  `Matrix.zero_mem_frontier_inter_boxReachableSet_of_not_isControllable`,
  `Matrix.finrank_vectorSpan_boxReachableSet_eq_controllabilityRank`.
- **Single-input boundary & time-optimality**: `Matrix.finite_zeros_dotProduct_exp_smul_mulVec`,
  `Matrix.mem_frontier_boxReachableSet_iff_exists_sgn`,
  `Matrix.isLeast_time_boxReachableSet_of_mem_frontier`,
  `Matrix.isTimeOptimalLinearControl_of_mem_frontier_boxNullControllableSet`,
  `Matrix.boxReachableSet_witness_fin_two`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric PaperLib.Matrix
open scoped Matrix.Norms.L2Operator NNReal Pointwise RealInnerProductSpace Topology

namespace Matrix

/-! ### 1. Box-Constrained Reachable and Null-Controllable Sets -/

private lemma unitBox_zero_mem {r : Type*} :
    (0 : r → ℝ) ∈ boxControlConstraint (fun _ ↦ (1 : ℝ)) :=
  zero_mem_boxControlConstraint fun _ ↦ zero_le_one

private lemma isMeasurableControlOnIci_neg_box {r : Type*} {u : ℝ → r → ℝ}
    (hu : IsMeasurableControlOnIci (boxControlConstraint (fun _ ↦ 1)) u) :
    IsMeasurableControlOnIci (boxControlConstraint (fun _ ↦ 1)) (-u) :=
  isMeasurableControlOnIci_iff.mpr ⟨fun j ↦ ((isMeasurableControlOnIci_iff.mp hu).1 j).neg,
    fun t ht ↦ mem_boxControlConstraint_iff_abs.mpr fun j ↦ by
      simpa [abs_neg] using
        mem_boxControlConstraint_iff_abs.mp ((isMeasurableControlOnIci_iff.mp hu).2 t ht) j⟩

private lemma continuous_exp_smul_box {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

private lemma exp_smul_add_mul_box {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute (s • A) (t • A) (((Commute.refl A).smul_left s).smul_right t)

private lemma exp_smul_mul_exp_neg_smul_box {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) :
    NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
  rw [← exp_smul_add_mul_box, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

private lemma exp_smul_neg_mul_exp_smul_box {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) :
    NormedSpace.exp ((-t) • A) * NormedSpace.exp (t • A) = 1 := by
  rw [← exp_smul_add_mul_box, neg_add_cancel, zero_smul, NormedSpace.exp_zero]

private lemma intervalIntegrable_continuous_mulVec_of_integrable {n : Type*}
    [Fintype n] {M : ℝ → Matrix n n ℝ} (hM : Continuous M)
    {g : ℝ → n → ℝ} {T : ℝ} (hg : IntervalIntegrable g volume 0 T) :
    IntervalIntegrable (fun t ↦ M t *ᵥ g t) volume 0 T := by
  classical
  have heq : (fun t ↦ M t *ᵥ g t) =
      ∑ i : n, ∑ j : n, fun t ↦ M t i j • Pi.single i (g t j) := by
    ext t i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦
    IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
  let L : (n → ℝ) →L[ℝ] (n → ℝ) :=
    (LinearMap.single ℝ (fun _ : n ↦ ℝ) i).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) j)
  exact IntervalIntegrable.continuousOn_smul ⟨L.integrable_comp hg.1, L.integrable_comp hg.2⟩
    (((continuous_apply j).comp ((continuous_apply i).comp hM)).continuousOn)

private lemma intervalIntegrable_continuous_matrix_mulVec_box {n r : Type*}
    [Fintype n] [Fintype r] {M : ℝ → Matrix n n ℝ} (hM : Continuous M)
    (B : Matrix n r ℝ) {u : ℝ → r → ℝ}
    (hu : IsMeasurableControlOnIci (boxControlConstraint (fun _ ↦ 1)) u)
    {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t ↦ M t *ᵥ (B *ᵥ u t)) volume 0 T :=
  intervalIntegrable_continuous_mulVec_of_integrable hM
    (hu.intervalIntegrable_mulVec B (isCompact_boxControlConstraint _).isBounded hT)

private lemma intervalIntegral_exp_smul_neg_control {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] (A : Matrix n n ℝ) (B : Matrix n r ℝ) (u : ℝ → r → ℝ) (T : ℝ) :
    (∫ s in (0 : ℝ)..T, NormedSpace.exp (s • A) *ᵥ (B *ᵥ (-u) s)) =
      -∫ s in (0 : ℝ)..T, NormedSpace.exp (s • A) *ᵥ (B *ᵥ u s) := by
  rw [← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun s _ ↦ by simp only [Pi.neg_apply, Matrix.mulVec_neg]

private lemma isMeasurableControlOnIci_rev_box {r : Type*} {u : ℝ → r → ℝ}
    (hu : IsMeasurableControlOnIci (boxControlConstraint (fun _ ↦ 1)) u) (T : ℝ) :
    IsMeasurableControlOnIci (boxControlConstraint (fun _ ↦ 1))
      (fun t ↦ if t ≤ T then u (T - t) else 0) := by
  obtain ⟨hu1, hu2⟩ := isMeasurableControlOnIci_iff.mp hu
  refine isMeasurableControlOnIci_iff.mpr ⟨fun j ↦ ?_, fun t _ ↦ ?_⟩
  · let s₀ : Set (Set.Ici (0 : ℝ)) := Subtype.val ⁻¹' Set.Iic T
    refine measurable_of_restrict_of_restrict_compl (s := s₀)
      (measurableSet_Iic.preimage measurable_subtype_coe) ?_ ?_
    · let g : s₀ → Set.Ici (0 : ℝ) :=
        fun t ↦ ⟨T - t.1.1, sub_nonneg.mpr (Set.mem_preimage.mp t.2)⟩
      have h1 : s₀.domRestrict ((Set.Ici (0 : ℝ)).domRestrict
            (fun t ↦ (if t ≤ T then u (T - t) else 0) j)) =
          fun t : s₀ ↦ (Set.Ici (0 : ℝ)).domRestrict (fun s ↦ u s j) (g t) := by
        ext ⟨t, ht⟩; have htT : (t : ℝ) ≤ T := Set.mem_preimage.mp ht; simp [htT, g]
      exact h1 ▸ (hu1 j).comp
        ((measurable_const.sub (measurable_subtype_coe.comp measurable_subtype_coe)).subtype_mk)
    · have h2 : s₀ᶜ.domRestrict ((Set.Ici (0 : ℝ)).domRestrict
            (fun t ↦ (if t ≤ T then u (T - t) else 0) j)) = 0 := by
        ext ⟨t, ht⟩; simp [show ¬ (t : ℝ) ≤ T from fun h ↦ ht (Set.mem_preimage.mpr h)]
      exact h2 ▸ measurable_const
  · by_cases htT : t ≤ T
    · simp only [htT, ↓reduceIte]; exact hu2 (T - t) (sub_nonneg.mpr htT)
    · simp only [htT, ↓reduceIte]; exact unitBox_zero_mem

private lemma intervalIntegral_exp_smul_split_add {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] (A : Matrix n n ℝ) (B : Matrix n r ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    {u : ℝ → r → ℝ} (hu : IsMeasurableControlOnIci (boxControlConstraint (fun _ ↦ 1)) u) :
    (∫ t in (0 : ℝ)..(T₁ + T₂), NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t)) =
      (∫ t in (0 : ℝ)..T₁, NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t)) +
        ∫ t in T₁..(T₁ + T₂), NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t) := by
  have hint := intervalIntegrable_continuous_matrix_mulVec_box
    (continuous_exp_smul_box A) B hu (add_nonneg hT₁ hT₂)
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (by rw [Set.uIcc_of_le hT₁, Set.uIcc_of_le (add_nonneg hT₁ hT₂)]
                       exact Set.Icc_subset_Icc_right (le_add_of_nonneg_right hT₂)))
    (hint.mono_set (by rw [Set.uIcc_of_le (le_add_of_nonneg_right hT₂),
                           Set.uIcc_of_le (add_nonneg hT₁ hT₂)]
                       exact Set.Icc_subset_Icc_left hT₁))).symm

private lemma intervalIntegral_exp_smul_shift_mulVec {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] (A : Matrix n n ℝ) (B : Matrix n r ℝ) {T₁ T₂ : ℝ} (hT₂ : 0 ≤ T₂)
    {u v : ℝ → r → ℝ} (hv : IsMeasurableControlOnIci (boxControlConstraint (fun _ ↦ 1)) v)
    (huv : ∀ s ∈ Set.Icc (0 : ℝ) T₂, u (s + T₁) = v s) :
    (∫ t in T₁..(T₁ + T₂), NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t)) =
      NormedSpace.exp (T₁ • A) *ᵥ
        ∫ s in (0 : ℝ)..T₂, NormedSpace.exp (s • A) *ᵥ (B *ᵥ v s) := by
  let L : (n → ℝ) →L[ℝ] (n → ℝ) := (NormedSpace.exp (T₁ • A)).mulVecLin.toContinuousLinearMap
  have hints :=
    intervalIntegrable_continuous_matrix_mulVec_box (continuous_exp_smul_box A) B hv hT₂
  change _ = L (∫ s in (0 : ℝ)..T₂, NormedSpace.exp (s • A) *ᵥ (B *ᵥ v s))
  rw [← L.intervalIntegral_comp_comm hints]
  have hshift := intervalIntegral.integral_comp_add_right
    (fun t ↦ NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t)) T₁ (a := 0) (b := T₂)
  rw [zero_add, add_comm T₂ T₁] at hshift; rw [← hshift]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hT₂] at hs
  change NormedSpace.exp ((s + T₁) • A) *ᵥ (B *ᵥ u (s + T₁)) =
    NormedSpace.exp (T₁ • A) *ᵥ (NormedSpace.exp (s • A) *ᵥ (B *ᵥ v s))
  rw [huv s hs, mulVec_mulVec (B *ᵥ v s) (NormedSpace.exp (T₁ • A)) (NormedSpace.exp (s • A)),
    ← exp_smul_add_mul_box, add_comm T₁ s]

section ReachableSets

variable {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]

/-- The continuous-time unit-box reachable set $R_a(A, B, T)$ consisting of all vectors
$\int_0^T e^{t A} B u(t)\,dt$ generated by measurable controls $u : [0, \infty) \to [-1, 1]^r$. -/
noncomputable def boxReachableSet (A : Matrix n n ℝ) (B : Matrix n r ℝ) (T : ℝ) : Set (n → ℝ) :=
  {x : n → ℝ | ∃ u : ℝ → r → ℝ,
    IsMeasurableControlOnIci (boxControlConstraint (fun _ ↦ 1)) u ∧
      x = ∫ t in (0 : ℝ)..T, NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t)}

/-- Definitional unfolding of `Matrix.boxReachableSet`. -/
theorem boxReachableSet_def (A : Matrix n n ℝ) (B : Matrix n r ℝ) (T : ℝ) :
    boxReachableSet A B T =
      {x : n → ℝ | ∃ u : ℝ → r → ℝ,
        IsMeasurableControlOnIci (boxControlConstraint (fun _ ↦ 1)) u ∧
          x = ∫ t in (0 : ℝ)..T, NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t)} :=
  (rfl)

/-- Membership characterization for `Matrix.boxReachableSet`. -/
@[simp, grind =]
theorem mem_boxReachableSet_iff {A : Matrix n n ℝ} {B : Matrix n r ℝ} {T : ℝ} {x : n → ℝ} :
    x ∈ boxReachableSet A B T ↔
      ∃ u : ℝ → r → ℝ,
        IsMeasurableControlOnIci (boxControlConstraint (fun _ ↦ 1)) u ∧
          x = ∫ t in (0 : ℝ)..T, NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t) :=
  Iff.rfl

/-- At horizon $T = 0$, `Matrix.boxReachableSet A B 0` is the singleton `{0}`. -/
@[simp, grind =]
theorem boxReachableSet_zero (A : Matrix n n ℝ) (B : Matrix n r ℝ) :
    boxReachableSet A B 0 = {(0 : n → ℝ)} := by
  ext x
  simp only [mem_boxReachableSet_iff, intervalIntegral.integral_same, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ⟨0, isMeasurableControlOnIci_const unitBox_zero_mem, hx⟩⟩

/-- The origin `0` belongs to `Matrix.boxReachableSet A B T` for every `T : ℝ`. -/
theorem zero_mem_boxReachableSet (A : Matrix n n ℝ) (B : Matrix n r ℝ) (T : ℝ) :
    (0 : n → ℝ) ∈ boxReachableSet A B T :=
  ⟨0, isMeasurableControlOnIci_const unitBox_zero_mem, by simp⟩

/-- `Matrix.boxReachableSet A B T` is symmetric under negation. -/
theorem neg_mem_boxReachableSet {A : Matrix n n ℝ} {B : Matrix n r ℝ} {T : ℝ} {x : n → ℝ}
    (hx : x ∈ boxReachableSet A B T) : -x ∈ boxReachableSet A B T := by
  obtain ⟨u, hu, rfl⟩ := hx
  exact ⟨-u, isMeasurableControlOnIci_neg_box hu,
    (intervalIntegral_exp_smul_neg_control A B u T).symm⟩

/-- `Matrix.boxReachableSet A B T` is convex for every `T : ℝ`. -/
theorem convex_boxReachableSet (A : Matrix n n ℝ) (B : Matrix n r ℝ) (T : ℝ) :
    Convex ℝ (boxReachableSet A B T) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨u, hu, hxu⟩ := hx; obtain ⟨v, hv, hyv⟩ := hy
  have hint_norm : ∀ (w : ℝ → r → ℝ) (z : n → ℝ),
      IsMeasurableControlOnIci (boxControlConstraint (fun _ ↦ 1)) w →
      z = ∫ t in (0 : ℝ)..T, NormedSpace.exp (t • A) *ᵥ (B *ᵥ w t) →
      ∃ w', IsMeasurableControlOnIci (boxControlConstraint (fun _ ↦ 1)) w' ∧
        IntervalIntegrable (fun t ↦ NormedSpace.exp (t • A) *ᵥ (B *ᵥ w' t)) volume 0 T ∧
        z = ∫ t in (0 : ℝ)..T, NormedSpace.exp (t • A) *ᵥ (B *ᵥ w' t) := fun w z hw hzw ↦ by
    by_cases hint : IntervalIntegrable (fun t ↦ NormedSpace.exp (t • A) *ᵥ (B *ᵥ w t)) volume 0 T
    · exact ⟨w, hw, hint, hzw⟩
    · exact ⟨0, isMeasurableControlOnIci_const unitBox_zero_mem, by simp,
        by rw [hzw, intervalIntegral.integral_undef hint]; simp⟩
  obtain ⟨u', hu', huint, rfl⟩ := hint_norm u x hu hxu
  obtain ⟨v', hv', hvint, rfl⟩ := hint_norm v y hv hyv
  let w : ℝ → r → ℝ := fun t ↦ a • u' t + b • v' t
  have ⟨hu1', hu2'⟩ := isMeasurableControlOnIci_iff.mp hu'
  have ⟨hv1', hv2'⟩ := isMeasurableControlOnIci_iff.mp hv'
  refine ⟨w, isMeasurableControlOnIci_iff.mpr ⟨fun j ↦ ((hu1' j).const_smul a).add
    ((hv1' j).const_smul b), fun t ht ↦ (convex_boxControlConstraint (fun _ ↦ (1 : ℝ)))
      (hu2' t ht) (hv2' t ht) ha hb hab⟩, ?_⟩
  have hpt : (fun t ↦ NormedSpace.exp (t • A) *ᵥ (B *ᵥ w t)) =
      fun t ↦ a • (NormedSpace.exp (t • A) *ᵥ (B *ᵥ u' t)) +
        b • (NormedSpace.exp (t • A) *ᵥ (B *ᵥ v' t)) := by
    ext t i; simp [w, mulVec_add, mulVec_smul]
  have hlin := intervalIntegral.integral_add (huint.smul a) (hvint.smul b)
  simp only [Pi.smul_apply, intervalIntegral.integral_smul] at hlin; rw [hpt, ← hlin]

/-- Monotonicity of `Matrix.boxReachableSet` in the horizon $0 \le T_1 \le T_2$. -/
theorem boxReachableSet_mono (A : Matrix n n ℝ) (B : Matrix n r ℝ) {T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ ≤ T₂) :
    boxReachableSet A B T₁ ⊆ boxReachableSet A B T₂ := by
  rintro x ⟨u, hu, rfl⟩
  let u' : ℝ → r → ℝ := fun t ↦ if t ≤ T₁ then u t else 0
  have hu' := hu.ite_le T₁ (isMeasurableControlOnIci_const unitBox_zero_mem)
  have hsplit := intervalIntegral_exp_smul_split_add A B hT₁ (sub_nonneg.mpr hT₁₂) hu'
  rw [add_sub_cancel] at hsplit
  have h1 : (∫ t in (0 : ℝ)..T₁, NormedSpace.exp (t • A) *ᵥ (B *ᵥ u' t)) =
      ∫ t in (0 : ℝ)..T₁, NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t) :=
    intervalIntegral.integral_congr fun t ht ↦ by rw [Set.uIcc_of_le hT₁] at ht; simp [u', ht.2]
  have h2 : (∫ t in T₁..T₂, NormedSpace.exp (t • A) *ᵥ (B *ᵥ u' t)) = 0 := by
    rw [intervalIntegral.integral_of_le hT₁₂]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [u', not_le.mpr ht.1]
  exact ⟨u', hu', by rw [hsplit, h1, h2, add_zero]⟩

/-- Semigroup concatenation identity for `Matrix.boxReachableSet` at nonnegative horizons
$T_1, T_2 \ge 0$:
$R_a(A, B, T_1 + T_2) = R_a(A, B, T_1) + e^{T_1 A} R_a(A, B, T_2)$. -/
theorem boxReachableSet_add (A : Matrix n n ℝ) (B : Matrix n r ℝ) {T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) :
    boxReachableSet A B (T₁ + T₂) =
      boxReachableSet A B T₁ +
        (fun x ↦ NormedSpace.exp (T₁ • A) *ᵥ x) '' boxReachableSet A B T₂ := by
  ext z; constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨∫ t in (0 : ℝ)..T₁, NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t), ⟨u, hu, rfl⟩,
      NormedSpace.exp (T₁ • A) *ᵥ
        ∫ s in (0 : ℝ)..T₂, NormedSpace.exp (s • A) *ᵥ (B *ᵥ u (s + T₁)),
      ⟨_, ⟨fun s ↦ u (s + T₁), hu.shift_add hT₁, rfl⟩, rfl⟩, ?_⟩
    rw [intervalIntegral_exp_smul_split_add A B hT₁ hT₂ hu,
      intervalIntegral_exp_smul_shift_mulVec A B hT₂ (hu.shift_add hT₁) fun _ _ ↦ rfl]
  · rintro ⟨x₁, ⟨u₁, hu₁, rfl⟩, _, ⟨x₂, ⟨u₂, hu₂, rfl⟩, rfl⟩, rfl⟩
    let u : ℝ → r → ℝ := fun t ↦ if t < T₁ then u₁ t else u₂ (t - T₁)
    have hu := hu₁.piecewise_shift T₁ hu₂
    refine ⟨u, hu, ?_⟩
    rw [intervalIntegral_exp_smul_split_add A B hT₁ hT₂ hu]
    have hleft : (∫ t in (0 : ℝ)..T₁, NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t)) =
        ∫ t in (0 : ℝ)..T₁, NormedSpace.exp (t • A) *ᵥ (B *ᵥ u₁ t) := by
      rw [intervalIntegral.integral_of_le hT₁, intervalIntegral.integral_of_le hT₁]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [show ∀ᵐ t ∂volume, t ≠ T₁ by simp [ae_iff]] with t ht_ne ht_ioc
      simp [u, lt_of_le_of_ne ht_ioc.2 ht_ne]
    rw [hleft, intervalIntegral_exp_smul_shift_mulVec A B hT₂ hu₂ fun s hs ↦ by
      simp [not_lt.mpr (le_add_of_nonneg_left hs.1)]]

/-- For $T \ge 0$, `Matrix.boxReachableSet A B T` coincides with the set of terminal states
reachable from the origin $0$ at time $T$ via `Matrix.linearVariationOfConstants`. -/
theorem boxReachableSet_eq_reachable_from_zero (A : Matrix n n ℝ) (B : Matrix n r ℝ)
    {T : ℝ} (hT : 0 ≤ T) {x : n → ℝ} :
    x ∈ boxReachableSet A B T ↔
      ∃ u : ℝ → r → ℝ,
        IsMeasurableControlOnIci (boxControlConstraint (fun _ ↦ 1)) u ∧
          linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 0 T = x := by
  constructor <;> rintro ⟨u, hu, hx⟩ <;> refine ⟨fun t ↦ if t ≤ T then u (T - t) else 0,
    isMeasurableControlOnIci_rev_box hu T, ?_⟩
  · subst hx; rw [linearVariationOfConstants_def, sub_zero, mulVec_zero, zero_add]
    have hcongr : (∫ s in (0 : ℝ)..T, NormedSpace.exp ((T - s) • A) *ᵥ
          (B *ᵥ (if s ≤ T then u (T - s) else 0))) =
        ∫ s in (0 : ℝ)..T, NormedSpace.exp ((T - s) • A) *ᵥ (B *ᵥ u (T - s)) :=
      intervalIntegral.integral_congr fun s hs ↦ by rw [Set.uIcc_of_le hT] at hs; simp [hs.2]
    rw [hcongr]
    simpa using intervalIntegral.integral_comp_sub_left
      (fun t ↦ NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t)) T (a := 0) (b := T)
  · rw [← hx, linearVariationOfConstants_def, sub_zero, mulVec_zero, zero_add]
    have hcongr : (∫ t in (0 : ℝ)..T, NormedSpace.exp (t • A) *ᵥ
          (B *ᵥ (if t ≤ T then u (T - t) else 0))) =
        ∫ t in (0 : ℝ)..T, NormedSpace.exp (t • A) *ᵥ (B *ᵥ u (T - t)) :=
      intervalIntegral.integral_congr fun t ht ↦ by rw [Set.uIcc_of_le hT] at ht; simp [ht.2]
    rw [hcongr]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun s ↦ NormedSpace.exp ((T - s) • A) *ᵥ (B *ᵥ u s)) T (a := 0) (b := T)
    rw [sub_self, sub_zero] at hsub
    exact hsub.symm.trans (intervalIntegral.integral_congr fun s _ ↦ by rw [sub_sub_cancel])

/-- The continuous-time unit-box null-controllable set $R_c(A, B, T)$ consisting of all initial
states $x_0 \in \mathbb{R}^n$ steerable to $0$ at time $T$ by a measurable control
$u : [0, \infty) \to [-1, 1]^r$. -/
noncomputable def boxNullControllableSet (A : Matrix n n ℝ) (B : Matrix n r ℝ) (T : ℝ) :
    Set (n → ℝ) :=
  {x : n → ℝ | ∃ u : ℝ → r → ℝ,
    IsMeasurableControlOnIci (boxControlConstraint (fun _ ↦ 1)) u ∧
      linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 x T = 0}

/-- Definitional unfolding of `Matrix.boxNullControllableSet`. -/
theorem boxNullControllableSet_def (A : Matrix n n ℝ) (B : Matrix n r ℝ) (T : ℝ) :
    boxNullControllableSet A B T =
      {x : n → ℝ | ∃ u : ℝ → r → ℝ,
        IsMeasurableControlOnIci (boxControlConstraint (fun _ ↦ 1)) u ∧
          linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 x T = 0} :=
  (rfl)

/-- Membership characterization for `Matrix.boxNullControllableSet`. -/
@[simp, grind =]
theorem mem_boxNullControllableSet_iff {A : Matrix n n ℝ} {B : Matrix n r ℝ} {T : ℝ}
    {x : n → ℝ} :
    x ∈ boxNullControllableSet A B T ↔
      ∃ u : ℝ → r → ℝ,
        IsMeasurableControlOnIci (boxControlConstraint (fun _ ↦ 1)) u ∧
          linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 x T = 0 :=
  Iff.rfl

/-- For $T \ge 0$, the null-controllable set $R_c(A, B, T)$ coincides with the time-reversed
reachable set $R_a(-A, B, T)$. -/
theorem boxNullControllableSet_eq_boxReachableSet_neg (A : Matrix n n ℝ) (B : Matrix n r ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    boxNullControllableSet A B T = boxReachableSet (-A) B T := by
  let L : (n → ℝ) →L[ℝ] (n → ℝ) := (NormedSpace.exp ((-T) • A)).mulVecLin.toContinuousLinearMap
  have hmul_comm : ∀ (x : n → ℝ) (u : ℝ → r → ℝ),
      IsMeasurableControlOnIci (boxControlConstraint (fun _ ↦ 1)) u →
      NormedSpace.exp ((-T) • A) *ᵥ
        linearVariationOfConstants A (fun s ↦ B *ᵥ u s) 0 x T =
      x + ∫ s in (0 : ℝ)..T, NormedSpace.exp (s • (-A)) *ᵥ (B *ᵥ u s) := fun x u hu ↦ by
    have hint : IntervalIntegrable
        (fun s ↦ NormedSpace.exp ((T - s) • A) *ᵥ (B *ᵥ u s)) volume 0 T :=
      intervalIntegrable_continuous_matrix_mulVec_box
        ((continuous_exp_smul_box A).comp (continuous_sub_left T)) B hu hT
    rw [linearVariationOfConstants_def, sub_zero, mulVec_add, mulVec_mulVec,
      exp_smul_neg_mul_exp_smul_box, one_mulVec]
    congr 1; change L (∫ s in (0 : ℝ)..T, NormedSpace.exp ((T - s) • A) *ᵥ (B *ᵥ u s)) = _
    rw [← L.intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change NormedSpace.exp ((-T) • A) *ᵥ (NormedSpace.exp ((T - s) • A) *ᵥ (B *ᵥ u s)) = _
    rw [mulVec_mulVec (B *ᵥ u s) (NormedSpace.exp ((-T) • A)) (NormedSpace.exp ((T - s) • A)),
      ← exp_smul_add_mul_box, show -T + (T - s) = -s by ring, neg_smul, smul_neg]
  have hinj : Function.Injective (NormedSpace.exp ((-T) • A)).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_exp _)
  ext x; constructor
  · rintro ⟨u, hu, heq⟩
    have h0 : x + ∫ s in (0 : ℝ)..T, NormedSpace.exp (s • (-A)) *ᵥ (B *ᵥ u s) = 0 := by
      have h1 := congrArg (NormedSpace.exp ((-T) • A)).mulVec heq
      rwa [mulVec_zero, hmul_comm x u hu] at h1
    exact ⟨-u, isMeasurableControlOnIci_neg_box hu,
      (eq_neg_of_add_eq_zero_left h0).trans (intervalIntegral_exp_smul_neg_control (-A) B u T).symm⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨-u, isMeasurableControlOnIci_neg_box hu, hinj ?_⟩
    rw [mulVec_zero, hmul_comm _ (-u) (isMeasurableControlOnIci_neg_box hu),
      intervalIntegral_exp_smul_neg_control (-A) B u T, add_neg_cancel]

/-- For $T \ge 0$, the null-controllable set $R_c(A, B, T)$ is the image of $R_a(A, B, T)$ under
$e^{-T A}$: $R_c(A, B, T) = e^{-T A} R_a(A, B, T)$. -/
theorem boxNullControllableSet_eq_image_exp_neg (A : Matrix n n ℝ) (B : Matrix n r ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    boxNullControllableSet A B T =
      (fun x ↦ NormedSpace.exp ((-T) • A) *ᵥ x) '' boxReachableSet A B T := by
  ext x; constructor
  · rintro ⟨u, hu, heq⟩
    have hreach : -(NormedSpace.exp (T • A) *ᵥ x) ∈ boxReachableSet A B T := by
      refine (boxReachableSet_eq_reachable_from_zero A B hT).mpr ⟨u, hu, ?_⟩
      rw [linearVariationOfConstants_def, sub_zero, mulVec_zero, zero_add]
      rw [linearVariationOfConstants_def, sub_zero] at heq; exact eq_neg_of_add_eq_zero_right heq
    refine ⟨NormedSpace.exp (T • A) *ᵥ x, by simpa using neg_mem_boxReachableSet hreach, ?_⟩
    dsimp only; rw [mulVec_mulVec, exp_smul_neg_mul_exp_smul_box, one_mulVec]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨u, hu, hu_eq⟩ :=
      (boxReachableSet_eq_reachable_from_zero A B hT).mp (neg_mem_boxReachableSet hy)
    refine ⟨u, hu, ?_⟩
    rw [linearVariationOfConstants_def, sub_zero]
    rw [linearVariationOfConstants_def, sub_zero, mulVec_zero, zero_add] at hu_eq
    dsimp only; rw [hu_eq, mulVec_mulVec, exp_smul_mul_exp_neg_smul_box, one_mulVec, add_neg_cancel]

end ReachableSets

/-! ### 2. Zonoid Realization, Compactness, and Hausdorff Continuity -/

private lemma continuous_mulVec_const_box {n r : Type*} [Fintype r]
    (M : Matrix n r ℝ) : Continuous (fun v : r → ℝ ↦ M *ᵥ v) :=
  M.mulVecLin.toContinuousLinearMap.continuous

private lemma continuous_matrix_mul_const_box {n r : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} (hM : Continuous M) (B : Matrix n r ℝ) :
    Continuous fun t ↦ M t * B := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp_rw [Matrix.mul_apply]
  exact continuous_finsetSum Finset.univ fun k _ ↦
    ((continuous_apply k).comp ((continuous_apply i).comp hM)).mul continuous_const

private lemma intervalIntegrable_bdd_mul_continuous {r : Type*} [Fintype r] {φ : ℝ → ℝ}
    (hφ : Continuous φ) {u : ℝ → r → ℝ} {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Icc 0 T)))
    (hu_bdd : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ‖u t‖ ≤ R) (j : r) :
    IntervalIntegrable (fun t ↦ u t j * φ t) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) T)).exists_bound_of_continuousOn hφ.continuousOn
  have hsub : volume.restrict (Set.Ioc 0 T) ≤ volume.restrict (Set.Icc 0 T) :=
    Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := R * max C 0)).mono'
    (((continuous_apply j).comp_aestronglyMeasurable (hu_meas.mono_measure hsub)).mul
      hφ.aestronglyMeasurable) ?_
  filter_upwards [ae_mono hsub hu_bdd, ae_restrict_mem measurableSet_Ioc] with t hut ht
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (u t) j).trans hut)
    ((Real.norm_eq_abs _ ▸ hC t (Set.Ioc_subset_Icc_self ht)).trans (le_max_left C 0))
    (abs_nonneg _) hR

private lemma intervalIntegrable_control_mul_continuous {r : Type*} [Finite r] {φ : ℝ → ℝ}
    (hφ : Continuous φ) {v : ℝ → r → ℝ}
    (hv : IsMeasurableControlOnIci (boxControlConstraint (fun _ ↦ 1)) v)
    (j : r) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t ↦ v t j * φ t) volume 0 T := by
  let _ := Fintype.ofFinite r
  refine intervalIntegrable_bdd_mul_continuous hφ hT zero_le_one
    (hv.aestronglyMeasurable_Icc T) ?_ j
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by
    simpa [Real.norm_eq_abs] using
      mem_boxControlConstraint_iff_abs.mp ((isMeasurableControlOnIci_iff.mp hv).2 t ht.1) k

private lemma intervalIntegral_exp_smul_mulVec_apply_eq_sum {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    {u : ℝ → r → ℝ} (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Icc 0 T)))
    (hu_bdd : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ‖u t‖ ≤ R) (i : n) :
    (∫ t in (0 : ℝ)..T, NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t)) i =
      ∑ j : r, ∫ t in (0 : ℝ)..T, u t j * (NormedSpace.exp (t • A) * B) i j := by
  let L : (r → ℝ) →L[ℝ] (n → ℝ) := B.mulVecLin.toContinuousLinearMap
  have hsub : volume.restrict (Set.Ioc 0 T) ≤ volume.restrict (Set.Icc 0 T) :=
    Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl
  have hB_int : IntervalIntegrable (fun t ↦ B *ᵥ u t) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := ‖L‖ * R)).mono'
      (L.continuous.comp_aestronglyMeasurable (hu_meas.mono_measure hsub)) ?_
    filter_upwards [ae_mono hsub hu_bdd] with t ht
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg L))
  have hint_exp := intervalIntegrable_continuous_mulVec_of_integrable
    (continuous_exp_smul_box A) hB_int
  let proj : (n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  change proj (∫ t in (0 : ℝ)..T, NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t)) = _
  rw [← proj.intervalIntegral_comp_comm hint_exp]
  let ψ : r → ℝ → ℝ := fun j t ↦ (NormedSpace.exp (t • A) * B) i j
  have hψ_cont : ∀ j, Continuous (ψ j) := fun j ↦
    (continuous_apply j).comp ((continuous_apply i).comp
      (continuous_matrix_mul_const_box (continuous_exp_smul_box A) B))
  have hpt : (fun t ↦ proj (NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t))) =
      fun t ↦ ∑ j : r, u t j * ψ j t := by
    ext t; change (NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t)) i = _
    rw [mulVec_mulVec, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hpt, intervalIntegral.integral_finsetSum fun j _ ↦
    intervalIntegrable_bdd_mul_continuous (hψ_cont j) hT hR hu_meas hu_bdd j]

private lemma isCompact_boxReachableSet_fin {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) {T : ℝ} (hT : 0 ≤ T) :
    IsCompact (boxReachableSet A B T) := by
  classical
  refine IsSeqCompact.isCompact fun xSeq hxSeq ↦ ?_
  choose uSeq huSeq_ctrl hxSeq_eq using fun k ↦ hxSeq k
  let U : Set (Fin r → ℝ) := boxControlConstraint (fun _ ↦ (1 : ℝ))
  have hU_comp : IsCompact U := isCompact_boxControlConstraint _
  obtain ⟨φ, u_lim, hφ_mono, hu_lim_meas, hu_lim_mem, hweak⟩ :=
    Dynamics.exists_subseq_weak_tendsto_mem_convex hT hU_comp (convex_boxControlConstraint _)
      (fun k ↦ (huSeq_ctrl k).aestronglyMeasurable_Icc T)
      (fun k ↦ by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
                  exact (isMeasurableControlOnIci_iff.mp (huSeq_ctrl k)).2 t ht.1)
  let uMeas : ℝ → (Fin r → ℝ) := hu_lim_meas.mk u_lim
  let P : Set ℝ := Set.Icc 0 T ∩ uMeas ⁻¹' U
  let uStar : ℝ → (Fin r → ℝ) := fun t ↦ if t ∈ P then uMeas t else 0
  have huStar_ctrl : IsMeasurableControlOnIci U uStar :=
    isMeasurableControlOnIci_iff.mpr
      ⟨fun j ↦ ((measurable_pi_iff.mp (Measurable.ite (measurableSet_Icc.inter
        (hu_lim_meas.measurable_mk hU_comp.isClosed.measurableSet))
        hu_lim_meas.measurable_mk measurable_const)) j).comp measurable_subtype_coe, fun t _ ↦ by
      by_cases htP : t ∈ P <;> simp only [uStar, htP, ↓reduceIte]
      · exact htP.2
      · exact unitBox_zero_mem⟩
  have huStar_ae : uStar =ᵐ[volume.restrict (Set.Icc 0 T)] u_lim := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hu_lim_meas.ae_eq_mk,
      hu_lim_mem] with t ht_icc hmk hmem
    have hmem' : uMeas t ∈ U := by dsimp only [uMeas]; rwa [← hmk]
    have htP : t ∈ P := ⟨ht_icc, hmem'⟩
    simp only [uStar, htP, ↓reduceIte]; exact hmk.symm
  let xStar : Fin n → ℝ := ∫ t in (0 : ℝ)..T, NormedSpace.exp (t • A) *ᵥ (B *ᵥ uStar t)
  refine ⟨xStar, ⟨uStar, huStar_ctrl, rfl⟩, φ, hφ_mono, ?_⟩
  have hxStar_eq : xStar = ∫ t in (0 : ℝ)..T, NormedSpace.exp (t • A) *ᵥ (B *ᵥ u_lim t) := by
    dsimp only [xStar]; rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hae := ae_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) huStar_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hae] with t ht ht_ioc
    rw [ht ht_ioc]
  rw [hxStar_eq, tendsto_pi_nhds]; intro i
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hU_comp.isBounded
  let ψ : Fin r → ℝ → ℝ := fun j t ↦ (NormedSpace.exp (t • A) * B) i j
  have hL : ∀ k, xSeq (φ k) i = ∑ j : Fin r, ∫ t in (0 : ℝ)..T, uSeq (φ k) t j * ψ j t :=
    fun k ↦ by
      rw [hxSeq_eq (φ k)]
      exact intervalIntegral_exp_smul_mulVec_apply_eq_sum A B hT (le_max_right _ _)
        ((huSeq_ctrl (φ k)).aestronglyMeasurable_Icc T) (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          exact (hR₀ _ ((isMeasurableControlOnIci_iff.mp (huSeq_ctrl (φ k))).2 t ht.1)).trans
            (le_max_left R₀ 0)) i
  have hR_lim : (∫ t in (0 : ℝ)..T, NormedSpace.exp (t • A) *ᵥ (B *ᵥ u_lim t)) i =
      ∑ j : Fin r, ∫ t in (0 : ℝ)..T, u_lim t j * ψ j t :=
    intervalIntegral_exp_smul_mulVec_apply_eq_sum A B hT (le_max_right _ _) hu_lim_meas
      (hu_lim_mem.mono fun t ht ↦ (hR₀ _ ht).trans (le_max_left _ _)) i
  change Tendsto (fun k ↦ xSeq (φ k) i) atTop (𝓝 _)
  rw [show (fun k ↦ xSeq (φ k) i) =
    fun k ↦ ∑ j : Fin r, ∫ t in (0 : ℝ)..T, uSeq (φ k) t j * ψ j t from funext hL, hR_lim]
  exact tendsto_finsetSum Finset.univ fun j _ ↦ hweak j (ψ j)
    ((continuous_apply j).comp ((continuous_apply i).comp
      (continuous_matrix_mul_const_box (continuous_exp_smul_box A) B))).integrableOn_Icc

section ZonoidRealization

/-- The box-constrained reachable set $R_a(A, B, T)$ in `EuclideanSpace ℝ (Fin n)` realized as a
finite Minkowski sum of random-segment zonoids generated by the columns $e^{t A} B_{\cdot, j}$
over $t \in [0, T]$. -/
noncomputable def boxReachableConvexBody {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) {T : ℝ} (_hT : 0 ≤ T) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  ∑ j : Fin r, ConvexBody.randomZonoid
    (P := volume.restrict (Set.Icc (0 : ℝ) T))
    (fun t ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (NormedSpace.exp (t • A) *ᵥ B.col j))
    (Continuous.integrableOn_Icc
      (f := fun t ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (NormedSpace.exp (t • A) *ᵥ B.col j))
      ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
        ((continuous_iff_continuousAt.mpr fun t ↦
          (hasDerivAt_exp_smul_const A t).continuousAt).matrix_mulVec continuous_const))).integrable

/-- Definitional unfolding of `Matrix.boxReachableConvexBody`. -/
theorem boxReachableConvexBody_def {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) {T : ℝ} (hT : 0 ≤ T) :
    boxReachableConvexBody A B hT =
      ∑ j : Fin r, ConvexBody.randomZonoid
        (P := volume.restrict (Set.Icc (0 : ℝ) T))
        (fun t ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (NormedSpace.exp (t • A) *ᵥ B.col j))
        (Continuous.integrableOn_Icc
          (f := fun t ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm
            (NormedSpace.exp (t • A) *ᵥ B.col j))
          ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
            ((continuous_iff_continuousAt.mpr fun t ↦
              (hasDerivAt_exp_smul_const A t).continuousAt).matrix_mulVec
                continuous_const))).integrable :=
  (rfl)

private lemma innerSupportFun_sum_body_box {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (s : Finset ι) (Z : ι → ConvexBody E) (u : E) :
    (∑ j ∈ s, Z j).innerSupportFun u = ∑ j ∈ s, (Z j).innerSupportFun u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_add,
      ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
      ← ConvexBody.innerSupportFun_eq_supportFun_toDual, ih]

private lemma isZonoid_sum_body_box {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {Z : ι → ConvexBody E} (hZ : ∀ j ∈ s, (Z j).IsZonoid) :
    (∑ j ∈ s, Z j).IsZonoid := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ConvexBody.isZonoid_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hZ a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hZ j (Finset.mem_insert_of_mem hj))

/-- Every `Matrix.boxReachableConvexBody A B hT` is a zonoid. -/
theorem isZonoid_boxReachableConvexBody {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (boxReachableConvexBody A B hT).IsZonoid :=
  isZonoid_sum_body_box Finset.univ fun _j _ ↦ ConvexBody.isZonoid_randomZonoid _ _

/-- The inner-product support function of `Matrix.boxReachableConvexBody A B hT` equals
$\sum_{j=1}^r \int_0^T |\langle e^{t A} B_{\cdot, j}, u \rangle|\,dt$. -/
@[simp, grind =]
theorem innerSupportFun_boxReachableConvexBody {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) {T : ℝ} (hT : 0 ≤ T)
    (u : EuclideanSpace ℝ (Fin n)) :
    (boxReachableConvexBody A B hT).innerSupportFun u =
      ∑ j : Fin r, ∫ t in (0 : ℝ)..T,
        |⟪(EuclideanSpace.equiv (Fin n) ℝ).symm (NormedSpace.exp (t • A) *ᵥ B.col j), u⟫_ℝ| := by
  rw [boxReachableConvexBody_def, innerSupportFun_sum_body_box]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ConvexBody.innerSupportFun_randomZonoid, intervalIntegral.integral_of_le hT]
  exact setIntegral_congr_set Ioc_ae_eq_Icc.symm

private lemma sign_mul_self_box (a : ℝ) : Real.sign a * a = |a| := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [Real.sign_of_neg ha, abs_of_neg ha]; ring
  · simp
  · rw [Real.sign_of_pos ha, abs_of_pos ha, one_mul]

private lemma abs_real_sign_le_one_box (a : ℝ) : |Real.sign a| ≤ 1 := by
  rcases Real.sign_apply_eq a with h | h | h <;> simp [h]

private lemma measurable_real_sign_box : Measurable Real.sign :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private lemma mulVec_eq_sum_col_box {n r : Type*} [Fintype r] (B : Matrix n r ℝ)
    (v : r → ℝ) : B *ᵥ v = ∑ j : r, v j • B.col j := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

private lemma innerSupportFun_boxReachable_image_eq {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) {T : ℝ} (hT : 0 ≤ T)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (K : Set (EuclideanSpace ℝ (Fin n))) =
      (EuclideanSpace.equiv (Fin n) ℝ).symm '' boxReachableSet A B T)
    (u : EuclideanSpace ℝ (Fin n)) :
    K.innerSupportFun u = (boxReachableConvexBody A B hT).innerSupportFun u := by
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let f : (Fin n → ℝ) →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) u).toContinuousLinearMap.comp
      e.toContinuousLinearMap
  let V : Fin r → ℝ → ℝ := fun j t ↦ ⟪e (NormedSpace.exp (t • A) *ᵥ B.col j), u⟫_ℝ
  have hV_cont : ∀ j, Continuous (V j) := fun j ↦
    (continuous_id.inner continuous_const).comp
      (e.continuous.comp ((continuous_exp_smul_box A).matrix_mulVec continuous_const))
  have hf_comm : ∀ (v : ℝ → Fin r → ℝ),
      IsMeasurableControlOnIci (boxControlConstraint (fun _ ↦ 1)) v →
      ⟪e (∫ t in (0 : ℝ)..T, NormedSpace.exp (t • A) *ᵥ (B *ᵥ v t)), u⟫_ℝ =
        ∑ j : Fin r, ∫ t in (0 : ℝ)..T, v t j * V j t := fun v hv ↦ by
    have hint := intervalIntegrable_continuous_matrix_mulVec_box
      (continuous_exp_smul_box A) B hv hT
    rw [real_inner_comm, show ⟪u, e _⟫_ℝ = f _ from rfl, ← f.intervalIntegral_comp_comm hint]
    have hpt : (fun t ↦ f (NormedSpace.exp (t • A) *ᵥ (B *ᵥ v t))) =
        fun t ↦ ∑ j : Fin r, v t j * V j t := by
      ext t; change ⟪u, e (NormedSpace.exp (t • A) *ᵥ (B *ᵥ v t))⟫_ℝ = _
      rw [real_inner_comm, mulVec_eq_sum_col_box B (v t), mulVec_sum, map_sum, sum_inner]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mulVec_smul, map_smul, real_inner_smul_left]
    rw [hpt, intervalIntegral.integral_finsetSum fun j _ ↦
      intervalIntegrable_control_mul_continuous (hV_cont j) hv j hT]
  rw [innerSupportFun_boxReachableConvexBody]; refine le_antisymm ?_ ?_
  · refine K.innerSupportFun_le_iff.mpr fun y hy ↦ ?_
    rw [← SetLike.mem_coe, hK] at hy; obtain ⟨x, ⟨v, hv, rfl⟩, rfl⟩ := hy; rw [hf_comm v hv]
    refine Finset.sum_le_sum fun j _ ↦ intervalIntegral.integral_mono_on hT
      (intervalIntegrable_control_mul_continuous (hV_cont j) hv j hT)
      ((hV_cont j).abs.intervalIntegrable 0 T) fun t ht ↦ ?_
    have hv1 :=
      mem_boxControlConstraint_iff_abs.mp ((isMeasurableControlOnIci_iff.mp hv).2 t ht.1) j
    linarith [(le_abs_self _).trans_eq (abs_mul (v t j) (V j t)),
      mul_le_mul_of_nonneg_right hv1 (abs_nonneg (V j t))]
  · let v₀ : ℝ → Fin r → ℝ := fun t j ↦ Real.sign (V j t)
    have hv₀ : IsMeasurableControlOnIci (boxControlConstraint (fun _ ↦ 1)) v₀ :=
      isMeasurableControlOnIci_iff.mpr
        ⟨fun j ↦ (measurable_real_sign_box.comp (hV_cont j).measurable).comp measurable_subtype_coe,
          fun t _ ↦ mem_boxControlConstraint_iff_abs.mpr fun j ↦ abs_real_sign_le_one_box _⟩
    let x₀ : Fin n → ℝ := ∫ t in (0 : ℝ)..T, NormedSpace.exp (t • A) *ᵥ (B *ᵥ v₀ t)
    have hx₀_mem : e x₀ ∈ K := by rw [← SetLike.mem_coe, hK]; exact ⟨x₀, ⟨v₀, hv₀, rfl⟩, rfl⟩
    have hinner := K.inner_le_innerSupportFun u hx₀_mem
    have heq_val : ⟪e x₀, u⟫_ℝ = ∑ j : Fin r, ∫ t in (0 : ℝ)..T, |V j t| := by
      rw [hf_comm v₀ hv₀]
      exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_congr fun t _ ↦
        sign_mul_self_box _
    linarith

/-- For $T \ge 0$, the underlying set of `Matrix.boxReachableConvexBody A B hT` in
`EuclideanSpace ℝ (Fin n)` is the Euclidean image of `Matrix.boxReachableSet A B T`. -/
@[simp, grind =]
theorem coe_boxReachableConvexBody {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (boxReachableConvexBody A B hT : Set (EuclideanSpace ℝ (Fin n))) =
      (EuclideanSpace.equiv (Fin n) ℝ).symm '' boxReachableSet A B T := by
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let K : ConvexBody (EuclideanSpace ℝ (Fin n)) :=
    { carrier := e '' boxReachableSet A B T
      convex' := (convex_boxReachableSet A B T).linear_image e.toLinearMap
      isCompact' := (isCompact_boxReachableSet_fin A B hT).image e.continuous
      nonempty' := ⟨0, 0, zero_mem_boxReachableSet A B T, map_zero e⟩ }
  have heq : K = boxReachableConvexBody A B hT := by
    rw [ConvexBody.eq_iff_supportFun_eq]; ext f
    let u : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ _).symm f
    have hu : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) u = f :=
      (InnerProductSpace.toDual ℝ _).apply_symm_apply f
    rw [← hu, ← K.innerSupportFun_eq_supportFun_toDual u,
      ← (boxReachableConvexBody A B hT).innerSupportFun_eq_supportFun_toDual u]
    exact innerSupportFun_boxReachable_image_eq A B hT K rfl u
  exact congrArg (fun C : ConvexBody (EuclideanSpace ℝ (Fin n)) ↦
    (C : Set (EuclideanSpace ℝ (Fin n)))) heq.symm

/-- Membership criterion for `Matrix.boxReachableConvexBody`. -/
@[simp, grind =]
theorem mem_boxReachableConvexBody_iff {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) {T : ℝ} (hT : 0 ≤ T) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ boxReachableConvexBody A B hT ↔
      EuclideanSpace.equiv (Fin n) ℝ x ∈ boxReachableSet A B T := by
  rw [← SetLike.mem_coe, coe_boxReachableConvexBody]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, (EuclideanSpace.equiv (Fin n) ℝ).apply_symm_apply],
    fun hx ↦ ⟨_, hx, (EuclideanSpace.equiv (Fin n) ℝ).symm_apply_apply x⟩⟩

private def reindexCLE {n m : Type*} (e : n ≃ m) : (n → ℝ) ≃L[ℝ] (m → ℝ) :=
  { toLinearEquiv :=
      { toFun := fun x i ↦ x (e.symm i), invFun := fun y j ↦ y (e j)
        left_inv := fun x ↦ by ext j; simp
        right_inv := fun y ↦ by ext i; simp
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    continuous_toFun := continuous_pi fun i ↦ continuous_apply (e.symm i)
    continuous_invFun := continuous_pi fun j ↦ continuous_apply (e j) }

private lemma reindexCLE_apply {n m : Type*} (e : n ≃ m) (x : n → ℝ) (i : m) :
    reindexCLE e x i = x (e.symm i) := rfl

private lemma reindexCLE_mulVec_reindex {n m : Type*} [Fintype n] [Fintype m]
    (e : n ≃ m) (M : Matrix n n ℝ) (x : n → ℝ) :
    reindexCLE e (M *ᵥ x) = M.reindex e e *ᵥ reindexCLE e x := by
  ext i; simp only [reindexCLE_apply, Matrix.mulVec, dotProduct, reindex_apply, submatrix_apply]
  exact (e.symm.sum_comp fun j ↦ M (e.symm i) j * x j).symm

private lemma reindexCLE_mulVec_B_reindex {n m r r' : Type*} [Fintype r] [Fintype r']
    (e : n ≃ m) (er : r ≃ r') (B : Matrix n r ℝ) (v : r → ℝ) :
    reindexCLE e (B *ᵥ v) = B.reindex e er *ᵥ (fun k ↦ v (er.symm k)) := by
  ext i; simp only [reindexCLE_apply, Matrix.mulVec, dotProduct, reindex_apply, submatrix_apply]
  exact (er.symm.sum_comp fun j ↦ B (e.symm i) j * v j).symm

private lemma exp_smul_reindex_box {n : Type*} [Fintype n] [DecidableEq n]
    {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m) (A : Matrix n n ℝ) (t : ℝ) :
    NormedSpace.exp (t • A.reindex e e) = (NormedSpace.exp (t • A)).reindex e e := by
  let _ : NormedAlgebra ℚ (Matrix n n ℝ) := TauCeti.normedAlgebraRatOfReal
  let _ : NormedAlgebra ℚ (Matrix m m ℝ) := TauCeti.normedAlgebraRatOfReal
  let φ : Matrix n n ℝ →+* Matrix m m ℝ := (Matrix.reindexAlgEquiv ℝ ℝ e).toRingHom
  have hcont : Continuous φ := continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply (e.symm j)).comp (continuous_apply (e.symm i))
  have hsmul : φ (t • A) = t • A.reindex e e := by ext i j; simp [φ, Matrix.reindexAlgEquiv]
  exact (hsmul ▸ NormedSpace.map_exp φ hcont (t • A)).symm

private lemma boxReachableSet_image_reindex {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) {T : ℝ} (hT : 0 ≤ T) :
    reindexCLE (Fintype.equivFin n) '' boxReachableSet A B T =
      boxReachableSet (A.reindex (Fintype.equivFin n) (Fintype.equivFin n))
        (B.reindex (Fintype.equivFin n) (Fintype.equivFin r)) T := by
  let en := Fintype.equivFin n; let er := Fintype.equivFin r; let Φ := reindexCLE en
  have hcomm_int : ∀ (u : ℝ → r → ℝ) (u' : ℝ → Fin (Fintype.card r) → ℝ),
      IsMeasurableControlOnIci (boxControlConstraint (fun _ ↦ 1)) u →
      (∀ t k, u' t k = u t (er.symm k)) →
      Φ (∫ t in (0 : ℝ)..T, NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t)) =
        ∫ t in (0 : ℝ)..T,
          NormedSpace.exp (t • A.reindex en en) *ᵥ (B.reindex en er *ᵥ u' t) :=
    fun u u' hu huu' ↦ by
      have hint :=
        intervalIntegrable_continuous_matrix_mulVec_box (continuous_exp_smul_box A) B hu hT
      change Φ.toContinuousLinearMap (∫ t in (0 : ℝ)..T, NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t)) =
        _
      rw [← Φ.toContinuousLinearMap.intervalIntegral_comp_comm hint]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      change reindexCLE en (NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t)) = _
      rw [reindexCLE_mulVec_reindex, exp_smul_reindex_box, reindexCLE_mulVec_B_reindex en er]
      congr 2; ext k; exact (huu' t k).symm
  ext y; constructor
  · rintro ⟨x, ⟨u, hu, rfl⟩, rfl⟩
    let u' : ℝ → Fin (Fintype.card r) → ℝ := fun t k ↦ u t (er.symm k)
    have ⟨hu1, hu2⟩ := isMeasurableControlOnIci_iff.mp hu
    exact ⟨u', isMeasurableControlOnIci_iff.mpr ⟨fun k ↦ hu1 (er.symm k),
      fun t ht ↦ mem_boxControlConstraint_iff_abs.mpr fun k ↦
        mem_boxControlConstraint_iff_abs.mp (hu2 t ht) (er.symm k)⟩,
      hcomm_int u u' hu fun _ _ ↦ rfl⟩
  · rintro ⟨u', hu', rfl⟩
    have ⟨hu1', hu2'⟩ := isMeasurableControlOnIci_iff.mp hu'
    let u : ℝ → r → ℝ := fun t j ↦ u' t (er j)
    have hu : IsMeasurableControlOnIci (boxControlConstraint (fun _ ↦ 1)) u :=
      isMeasurableControlOnIci_iff.mpr ⟨fun j ↦ hu1' (er j),
        fun t ht ↦ mem_boxControlConstraint_iff_abs.mpr fun j ↦
          mem_boxControlConstraint_iff_abs.mp (hu2' t ht) (er j)⟩
    exact ⟨_, ⟨u, hu, rfl⟩, hcomm_int u u' hu fun t k ↦ by simp [u]⟩

/-- For $T \ge 0$, `Matrix.boxReachableSet A B T` is compact in `n → ℝ`. -/
theorem isCompact_boxReachableSet {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) {T : ℝ} (hT : 0 ≤ T) :
    IsCompact (boxReachableSet A B T) := by
  let en := Fintype.equivFin n; let er := Fintype.equivFin r; let Φ := reindexCLE en
  have heq : boxReachableSet A B T =
      Φ.symm '' boxReachableSet (A.reindex en en) (B.reindex en er) T := by
    rw [← boxReachableSet_image_reindex A B hT, ← Set.image_comp]
    have hid : (Φ.symm ∘ Φ : (n → ℝ) → (n → ℝ)) = id := funext Φ.symm_apply_apply
    rw [hid, Set.image_id]
  rw [heq]; exact (isCompact_boxReachableSet_fin _ _ hT).image Φ.symm.continuous

/-- For $T \ge 0$, `Matrix.boxReachableSet A B T` is closed in `n → ℝ`. -/
theorem isClosed_boxReachableSet {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) {T : ℝ} (hT : 0 ≤ T) :
    IsClosed (boxReachableSet A B T) :=
  (isCompact_boxReachableSet A B hT).isClosed

private lemma dist_le_of_forall_norm_le_one_box {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K L : ConvexBody E} {C : ℝ}
    (h : ∀ u : E, ‖u‖ ≤ 1 → |K.innerSupportFun u - L.innerSupportFun u| ≤ C) : dist K L ≤ C := by
  rw [ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
  refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  let u : E := (InnerProductSpace.toDual ℝ E).symm f
  have hK := K.innerSupportFun_eq_supportFun_toDual u
  have hL := L.innerSupportFun_eq_supportFun_toDual u
  simp only [u, LinearIsometryEquiv.apply_symm_apply] at hK hL; dsimp only; rw [← hK, ← hL]
  exact h u (by simpa [u, LinearIsometryEquiv.norm_map] using mem_closedBall_zero_iff.mp hf)

/-- The zonoid-valued reachable set map $T \mapsto R_a(A, B, T)$ is Hausdorff-continuous on
$[0, \infty)$. -/
theorem continuousOn_boxReachableConvexBody {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) :
    ContinuousOn
      (fun T : ℝ ↦ if hT : 0 ≤ T then boxReachableConvexBody A B hT else 0)
      (Set.Ici (0 : ℝ)) := by
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm
  intro T₀ hT₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  let R : ℝ := T₀ + 1
  have hM : ∀ j : Fin r, ∃ M : ℝ, 0 ≤ M ∧
      ∀ t ∈ Set.Icc (0 : ℝ) R, ‖e (NormedSpace.exp (t • A) *ᵥ B.col j)‖ ≤ M := fun j ↦ by
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) R)).exists_bound_of_continuousOn
      ((e.continuous.comp ((continuous_exp_smul_box A).matrix_mulVec
        continuous_const)).norm.continuousOn)
    exact ⟨max M₀ 0, le_max_right _ _, fun t ht ↦
      ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM₀ t ht)).trans (le_max_left _ _)⟩
  choose M hM_nn hM_le using hM
  let C : ℝ := (∑ j : Fin r, M j) + 1
  have hC_pos : 0 < C := by linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hM_nn j]
  refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε hC_pos), fun T hT_mem hdist ↦ ?_⟩
  have hT_nn : 0 ≤ T := hT_mem; have hT₀_nn : 0 ≤ T₀ := hT₀
  have hT_lt_R : T ≤ R := by
    rw [Real.dist_eq, abs_lt] at hdist; linarith [hdist.2.trans_le (min_le_left _ _)]
  have hdist_body : dist (boxReachableConvexBody A B hT_nn) (boxReachableConvexBody A B hT₀_nn) ≤
      (∑ j : Fin r, M j) * |T - T₀| := by
    refine dist_le_of_forall_norm_le_one_box fun u hu ↦ ?_
    rw [innerSupportFun_boxReachableConvexBody, innerSupportFun_boxReachableConvexBody,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let h : ℝ → ℝ := fun t ↦ |⟪e (NormedSpace.exp (t • A) *ᵥ B.col j), u⟫_ℝ|
    have hh_cont : Continuous h := ((continuous_id.inner continuous_const).comp
      (e.continuous.comp ((continuous_exp_smul_box A).matrix_mulVec continuous_const))).abs
    change |(∫ t in (0 : ℝ)..T, h t) - (∫ t in (0 : ℝ)..T₀, h t)| ≤ M j * |T - T₀|
    rw [intervalIntegral.integral_interval_sub_left
      (hh_cont.intervalIntegrable 0 T) (hh_cont.intervalIntegrable 0 T₀), ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (C := M j) fun t ht ↦ ?_
    have ht_icc : t ∈ Set.Icc 0 R := Set.uIcc_subset_Icc ⟨hT₀_nn, by linarith⟩ ⟨hT_nn, hT_lt_R⟩
      (Set.Ioc_subset_Icc_self (by simpa [Set.uIoc] using ht))
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hM_le j t ht_icc) hu (norm_nonneg u) (hM_nn j)).trans_eq (mul_one _))
  simp only [hT_nn, hT₀_nn, ↓reduceDIte]
  have hdiff_lt : |T - T₀| < ε / C := (Real.dist_eq T T₀ ▸ hdist).trans_le (min_le_right _ _)
  exact hdist_body.trans_lt ((mul_le_mul_of_nonneg_right (by dsimp [C]; linarith)
    (abs_nonneg _)).trans_lt ((mul_lt_mul_of_pos_left hdiff_lt hC_pos).trans_eq
    (mul_div_cancel₀ ε hC_pos.ne')))

end ZonoidRealization

/-! ### 3. Controllability, Monotonicity, and Subspace Rank -/

section ControllabilityAndRank

private noncomputable def dotCLM {n : Type*} [Fintype n] (d : n → ℝ) : (n → ℝ) →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun a b : n → ℝ ↦ a ⬝ᵥ b)
    (fun _ _ _ ↦ add_dotProduct _ _ _) (fun _ _ _ ↦ smul_dotProduct _ _ _)
    (fun _ _ _ ↦ dotProduct_add _ _ _) (fun _ _ _ ↦ dotProduct_smul _ _ _)) d
    |>.toContinuousLinearMap

private lemma strongDual_eq_dotProduct_box {n : Type*} [Fintype n] [DecidableEq n]
    (f : StrongDual ℝ (n → ℝ)) (y : n → ℝ) :
    f y = (fun i ↦ f (Pi.single i 1)) ⬝ᵥ y := by
  have hy : y = ∑ i : n, y i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
  calc f y = f (∑ i : n, y i • Pi.single i (1 : ℝ)) := by conv_lhs => rw [hy]
    _ = ∑ i : n, y i * f (Pi.single i 1) := by simp only [map_sum, map_smul, smul_eq_mul]
    _ = (fun i ↦ f (Pi.single i 1)) ⬝ᵥ y := by simp [dotProduct, mul_comm]

private lemma pos_intervalIntegral_of_continuous_nonneg_pos {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ t, 0 ≤ f t) {T t₀ : ℝ} (hT : 0 < T)
    (ht₀ : t₀ ∈ Set.Ioo 0 T) (hf_pos : 0 < f t₀) :
    0 < ∫ t in (0 : ℝ)..T, f t := by
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae'
    (Filter.Eventually.of_forall hf_nn) (hf_cont.intervalIntegrable 0 T)]
  refine ⟨hT, ?_⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((hf_cont.continuousAt.eventually (Ioi_mem_nhds hf_pos)).and (isOpen_Ioo.mem_nhds ht₀))
  have hsub : Set.Ioo (t₀ - δ) (t₀ + δ) ⊆ Function.support f ∩ Set.Ioc 0 T := fun s hs ↦ by
    obtain ⟨hfs, hsIoo⟩ := hδ (y := s) (by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    exact ⟨Function.mem_support.mpr hfs.ne', Set.Ioo_subset_Ioc_self hsIoo⟩
  exact (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith) :
    0 < volume (Set.Ioo (t₀ - δ) (t₀ + δ))).trans_le (measure_mono hsub)

private lemma exists_dual_eq_zero_on_submodule_ne {n : Type*} [Finite n]
    {S : Submodule ℝ (n → ℝ)} {z : n → ℝ} (hz : z ∉ S) :
    ∃ f : StrongDual ℝ (n → ℝ), (∀ y ∈ S, f y = 0) ∧ f z ≠ 0 := by
  have hS_cl : IsClosed (S : Set (n → ℝ)) := Submodule.isClosed_of_finiteDimensional S
  obtain ⟨f, c, hfS, hfz⟩ := geometric_hahn_banach_closed_point S.convex hS_cl hz
  have hf0 : ∀ y ∈ S, f y = 0 := fun y hy ↦ by
    by_contra hfy
    have h1 := hfS (((c + 1) / f y) • y) (S.smul_mem _ hy)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfy] at h1; linarith
  exact ⟨f, hf0, ((by simpa using hfS 0 S.zero_mem : 0 < c).trans hfz).ne'⟩

private lemma exp_smul_mulVec_mem_closed_submodule {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {W : Submodule ℝ (n → ℝ)}
    (hW_inv : Submodule.map A.mulVecLin W ≤ W) {w : n → ℝ} (hw : w ∈ W) (t : ℝ) :
    NormedSpace.exp (t • A) *ᵥ w ∈ W := by
  have hW_cl : IsClosed (W : Set (n → ℝ)) := Submodule.isClosed_of_finiteDimensional W
  have hpow : ∀ k : ℕ, (A ^ k) *ᵥ w ∈ W := fun k ↦ by
    induction k with
    | zero => simpa using hw
    | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact hW_inv ⟨_, ih, rfl⟩
  let L : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
    (LinearMap.mk₂ ℝ (fun (M : Matrix n n ℝ) (v : n → ℝ) ↦ M *ᵥ v)
      (fun _ _ _ ↦ add_mulVec _ _ _) (fun _ _ _ ↦ smul_mulVec _ _ _)
      (fun _ _ _ ↦ mulVec_add _ _ _) (fun _ _ _ ↦ mulVec_smul _ _ _)).flip w
      |>.toContinuousLinearMap
  have hsum : HasSum (fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ • (t • A) ^ k)
      (NormedSpace.exp (t • A)) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact ((NormedSpace.expSeries_summable (𝕂 := ℝ) (t • A)).congr
      fun k ↦ NormedSpace.expSeries_apply_eq (t • A) k).hasSum
  refine hW_cl.mem_of_tendsto (hsum.map L.toAddMonoidHom L.continuous)
    (Filter.Eventually.of_forall fun s ↦ Submodule.sum_mem W fun k _ ↦ ?_)
  change ((Nat.factorial k : ℝ)⁻¹ • (t • A) ^ k) *ᵥ w ∈ W
  rw [smul_mulVec, smul_pow, smul_mulVec]; exact W.smul_mem _ (W.smul_mem _ (hpow k))

/-- Every box-constrained reachable state belongs to the Kalman reachable submodule
`Matrix.reachableSubmodule A B`. -/
theorem boxReachableSet_subset_reachableSubmodule {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) (T : ℝ) :
    boxReachableSet A B T ⊆ (reachableSubmodule A B : Set (n → ℝ)) := by
  rintro x ⟨u, _, rfl⟩
  let W : Submodule ℝ (n → ℝ) := reachableSubmodule A B
  by_cases hint : IntervalIntegrable (fun t ↦ NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t)) volume 0 T
  · by_contra hxW
    obtain ⟨f, hf0, hfx⟩ := exists_dual_eq_zero_on_submodule_ne hxW
    have hzero : (∫ t in (0 : ℝ)..T, f (NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t))) = 0 := by
      have hpt : (fun t ↦ f (NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t))) = fun _ ↦ 0 := funext fun t ↦
        hf0 _ (exp_smul_mulVec_mem_closed_submodule A (map_mulVecLin_reachableSubmodule_le A B)
          (mulVec_mem_reachableSubmodule A B (u t)) t)
      rw [hpt, intervalIntegral.integral_zero]
    exact hfx ((f.intervalIntegral_comp_comm hint).symm.trans hzero)
  · rw [intervalIntegral.integral_undef hint]; exact W.zero_mem

private lemma interior_submodule_eq_empty_of_ne_top {n : Type*} [Finite n]
    {W : Submodule ℝ (n → ℝ)} (hW : W ≠ ⊤) :
    interior (W : Set (n → ℝ)) = ∅ := by
  let _ := Fintype.ofFinite n; by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  apply hW; rw [Submodule.eq_top_iff']; intro y
  by_cases hy : y = 0
  · rw [hy]; exact W.zero_mem
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let t : ℝ := r / (2 * ‖y‖); have ht_pos : 0 < t := div_pos hr_pos (by positivity)
    have hmem_ball : x + t • y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
        show r / (2 * ‖y‖) * ‖y‖ = r / 2 by field_simp [hy_pos.ne']]
      exact half_lt_self hr_pos
    have hty : t • y ∈ W := by simpa using W.sub_mem (hr_sub hmem_ball) (interior_subset hx)
    simpa [smul_smul, inv_mul_cancel₀ ht_pos.ne'] using W.smul_mem t⁻¹ hty

private lemma dot_eq_zero_of_boxReachable_span_ann {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] (A : Matrix n n ℝ) (B : Matrix n r ℝ) {T : ℝ} (hT : 0 < T)
    (f : StrongDual ℝ (n → ℝ)) (hf0 : ∀ y ∈ Submodule.span ℝ (boxReachableSet A B T), f y = 0)
    (j : r) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    (fun i ↦ f (Pi.single i 1)) ⬝ᵥ
      (NormedSpace.exp (t • A) *ᵥ (B *ᵥ Pi.single j (1 : ℝ))) = 0 := by
  let d : n → ℝ := fun i ↦ f (Pi.single i 1)
  let g₀ : ℝ → ℝ := fun s ↦ d ⬝ᵥ (NormedSpace.exp (s • A) *ᵥ (B *ᵥ Pi.single j (1 : ℝ)))
  have hg₀_cont : Continuous g₀ := by
    change Continuous fun s ↦ ∑ i : n, d i * (NormedSpace.exp (s • A) *ᵥ (B *ᵥ Pi.single j 1)) i
    exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul
      ((continuous_apply i).comp ((continuous_exp_smul_box A).matrix_mulVec continuous_const))
  let u : ℝ → r → ℝ := fun s k ↦ if k = j then Real.sign (g₀ s) else 0
  have hu_ctrl : IsMeasurableControlOnIci (boxControlConstraint (fun _ ↦ 1)) u := by
    refine isMeasurableControlOnIci_iff.mpr
      ⟨fun k ↦ ?_, fun s _ ↦ mem_boxControlConstraint_iff_abs.mpr fun k ↦ ?_⟩
    · by_cases hkj : k = j
      · have hdom : (Set.Ici (0 : ℝ)).domRestrict (fun s ↦ u s k) =
            (Real.sign ∘ g₀) ∘ Subtype.val := by ext s; simp [u, hkj]
        exact hdom ▸
          (measurable_real_sign_box.comp hg₀_cont.measurable).comp measurable_subtype_coe
      · have hdom : (Set.Ici (0 : ℝ)).domRestrict (fun s ↦ u s k) = 0 := by ext s; simp [u, hkj]
        exact hdom ▸ measurable_const
    · by_cases hkj : k = j
      · simp only [u, hkj, ↓reduceIte]; exact abs_real_sign_le_one_box _
      · simp [u, hkj]
  let x : n → ℝ := ∫ s in (0 : ℝ)..T, NormedSpace.exp (s • A) *ᵥ (B *ᵥ u s)
  have hfx0 : f x = 0 := hf0 x (Submodule.subset_span ⟨u, hu_ctrl, rfl⟩)
  have hint := intervalIntegrable_continuous_matrix_mulVec_box
    (continuous_exp_smul_box A) B hu_ctrl hT.le
  change f x = _ at hfx0; rw [← f.intervalIntegral_comp_comm hint] at hfx0
  have hpt : (fun s ↦ f (NormedSpace.exp (s • A) *ᵥ (B *ᵥ u s))) = fun s ↦ |g₀ s| := by
    ext s; rw [strongDual_eq_dotProduct_box]
    have hBu : B *ᵥ u s = u s j • (B *ᵥ Pi.single j (1 : ℝ)) := by
      ext i; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp [Pi.single_apply, mul_comm]
      · intro k _ hkj; simp [u, hkj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [hBu, mulVec_smul, dotProduct_smul, smul_eq_mul]
    simpa [u, g₀] using sign_mul_self_box (g₀ s)
  rw [hpt] at hfx0
  by_contra hne
  exact (pos_intervalIntegral_of_continuous_nonneg_pos hg₀_cont.abs (fun _ ↦ abs_nonneg _)
    hT ht (abs_pos.mpr hne)).ne' hfx0

private lemma vectorSpan_boxReachableSet_eq_reachableSubmodule {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) {T : ℝ} (hT : 0 < T) :
    vectorSpan ℝ (boxReachableSet A B T) = reachableSubmodule A B := by
  classical
  have hvec : vectorSpan ℝ (boxReachableSet A B T) =
      Submodule.span ℝ (boxReachableSet A B T) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (zero_mem_boxReachableSet A B T)]; simp
  rw [hvec]
  refine le_antisymm (Submodule.span_le.mpr (boxReachableSet_subset_reachableSubmodule A B T))
    fun z hzW ↦ ?_
  by_contra hzS
  obtain ⟨f, hf0, hfz_ne⟩ := exists_dual_eq_zero_on_submodule_ne hzS
  let d : n → ℝ := fun i ↦ f (Pi.single i 1)
  have hderiv_pow : ∀ (k : ℕ) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) T → ∀ v : r → ℝ,
      d ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ ((A ^ k * B) *ᵥ v)) = 0 := fun k ↦ by
    induction k with
    | zero =>
      intro t ht v
      have hv_sum : v = ∑ j : r, v j • Pi.single j (1 : ℝ) := by ext l; simp [Pi.single_apply]
      rw [pow_zero, Matrix.one_mul]; conv_lhs => rw [hv_sum]
      simp only [mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [dot_eq_zero_of_boxReachable_span_ann A B hT f hf0 j t ht, mul_zero]
    | succ k ih =>
      intro t ht v
      have hderiv1 := (dotCLM d).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_exp_smul_mulVec_right A ((A ^ k * B) *ᵥ v) t)
      have hderiv0 : HasDerivAt
          (fun s : ℝ ↦ d ⬝ᵥ (NormedSpace.exp (s • A) *ᵥ ((A ^ k * B) *ᵥ v))) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ ih s hs v)
      have heq := hderiv1.unique hderiv0; dsimp [dotCLM] at heq
      rwa [← mulVec_mulVec ((A ^ k * B) *ᵥ v) (NormedSpace.exp (t • A)) A,
        mulVec_mulVec v A (A ^ k * B), ← Matrix.mul_assoc, ← pow_succ'] at heq
  let t₀ : ℝ := T / 2; have ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) T := ⟨half_pos hT, half_lt_self hT⟩
  have hW_orth : ∀ w ∈ reachableSubmodule A B, d ⬝ᵥ (NormedSpace.exp (t₀ • A) *ᵥ w) = 0 :=
    fun w hw ↦ LinearMap.mem_ker.mp ((by
      rw [reachableSubmodule_def]
      exact iSup_le fun k _ ⟨v, hv⟩ ↦ hv ▸ hderiv_pow k t₀ ht₀ v :
      reachableSubmodule A B ≤
        LinearMap.ker ((dotCLM d).toLinearMap.comp (NormedSpace.exp (t₀ • A)).mulVecLin)) hw)
  have h0_final := hW_orth _ (exp_smul_mulVec_mem_closed_submodule A
    (map_mulVecLin_reachableSubmodule_le A B) hzW (-t₀))
  rw [mulVec_mulVec, exp_smul_mul_exp_neg_smul_box, one_mulVec,
    ← strongDual_eq_dotProduct_box] at h0_final
  exact hfz_ne h0_final

/-- For every $T > 0$, the dimension of the affine/vector span of `Matrix.boxReachableSet A B T`
equals the Kalman controllability rank `Matrix.controllabilityRank A B`. -/
theorem finrank_vectorSpan_boxReachableSet_eq_controllabilityRank {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) {T : ℝ} (hT : 0 < T) :
    Module.finrank ℝ (vectorSpan ℝ (boxReachableSet A B T)) = A.controllabilityRank B := by
  rw [vectorSpan_boxReachableSet_eq_reachableSubmodule A B hT,
    ← controllabilitySubspace_eq_reachableSubmodule, controllabilityRank_def]

/-- When `(A, B)` is not controllable, `boxReachableSet A B T` has empty interior for all `T`. -/
theorem interior_boxReachableSet_eq_empty_of_not_isControllable {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} (hnctrl : ¬ A.IsControllable B) (T : ℝ) :
    interior (boxReachableSet A B T) = ∅ :=
  Set.eq_empty_of_subset (interior_mono (boxReachableSet_subset_reachableSubmodule A B T))
    (interior_submodule_eq_empty_of_ne_top (mt isControllable_iff.mpr hnctrl))

/-- For $T > 0$, `0 ∈ interior (boxReachableSet A B T)` if and only if `(A, B)` is
controllable. -/
theorem zero_mem_interior_boxReachableSet_iff {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} {T : ℝ} (hT : 0 < T) :
    (0 : n → ℝ) ∈ interior (boxReachableSet A B T) ↔ A.IsControllable B := by
  constructor
  · intro h0; by_contra hnctrl
    rw [interior_boxReachableSet_eq_empty_of_not_isControllable hnctrl T] at h0; exact h0
  · intro hctrl
    have hvec : vectorSpan ℝ (boxReachableSet A B T) = ⊤ := by
      rw [vectorSpan_boxReachableSet_eq_reachableSubmodule A B hT, isControllable_iff.mp hctrl]
    have haff : affineSpan ℝ (boxReachableSet A B T) = ⊤ :=
      (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (n → ℝ) (n → ℝ)
        ⟨0, zero_mem_boxReachableSet A B T⟩).mpr hvec
    obtain ⟨y, hy⟩ :=
      (convex_boxReachableSet A B T).interior_nonempty_iff_affineSpan_eq_top.mpr haff
    have himg : (Homeomorph.neg (n → ℝ)) '' boxReachableSet A B T = boxReachableSet A B T :=
      Set.ext fun z ↦ ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ neg_mem_boxReachableSet hw,
        fun hz ↦ ⟨-z, neg_mem_boxReachableSet hz, neg_neg z⟩⟩
    have hy_neg : -y ∈ interior (boxReachableSet A B T) := by
      rw [← himg, ← (Homeomorph.neg (n → ℝ)).image_interior]; exact ⟨y, hy, rfl⟩
    simpa [smul_neg] using (convex_boxReachableSet A B T).interior hy hy_neg
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)

/-- Under Kalman controllability, `boxReachableSet A B T₁` lies strictly in the interior of
`boxReachableSet A B T₂` whenever `0 ≤ T₁ < T₂`. -/
theorem boxReachableSet_subset_interior_of_lt {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} (hctrl : A.IsControllable B)
    {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ < T₂) :
    boxReachableSet A B T₁ ⊆ interior (boxReachableSet A B T₂) := by
  have hδ : 0 < T₂ - T₁ := sub_pos.mpr hT₁₂
  have hadd : boxReachableSet A B T₂ =
      boxReachableSet A B T₁ +
        (fun x ↦ NormedSpace.exp (T₁ • A) *ᵥ x) '' boxReachableSet A B (T₂ - T₁) := by
    simpa [add_sub_cancel] using boxReachableSet_add A B hT₁ hδ.le
  rw [hadd]
  let E_lin : (n → ℝ) ≃L[ℝ] (n → ℝ) :=
    { toFun := fun x ↦ NormedSpace.exp (T₁ • A) *ᵥ x
      invFun := fun y ↦ NormedSpace.exp ((-T₁) • A) *ᵥ y
      left_inv := fun x ↦ by
        dsimp only; rw [mulVec_mulVec, exp_smul_neg_mul_exp_smul_box, one_mulVec]
      right_inv := fun y ↦ by
        dsimp only; rw [mulVec_mulVec, exp_smul_mul_exp_neg_smul_box, one_mulVec]
      map_add' := fun x y ↦ mulVec_add _ x y, map_smul' := fun c x ↦ mulVec_smul _ c x
      continuous_toFun := continuous_mulVec_const_box _
      continuous_invFun := continuous_mulVec_const_box _ }
  have h0_img : (0 : n → ℝ) ∈
      interior ((fun x ↦ NormedSpace.exp (T₁ • A) *ᵥ x) '' boxReachableSet A B (T₂ - T₁)) := by
    change (0 : n → ℝ) ∈ interior (E_lin.toHomeomorph '' boxReachableSet A B (T₂ - T₁))
    rw [← E_lin.toHomeomorph.image_interior]
    exact ⟨0, (zero_mem_interior_boxReachableSet_iff hδ).mpr hctrl, map_zero E_lin⟩
  refine fun x hx ↦ interior_maximal (fun z hz ↦ ?_) (isOpen_interior.vadd x) ⟨0, h0_img, by simp⟩
  obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz; exact ⟨x, hx, w, interior_subset hw, rfl⟩

/-- Under Kalman controllability and `[Nonempty n]`, `boxReachableSet A B T₁` is a strict subset
of `boxReachableSet A B T₂` whenever `0 ≤ T₁ < T₂`. -/
theorem boxReachableSet_ssubset_of_lt {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    [Nonempty n] {A : Matrix n n ℝ} {B : Matrix n r ℝ} (hctrl : A.IsControllable B)
    {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ < T₂) :
    boxReachableSet A B T₁ ⊂ boxReachableSet A B T₂ := by
  refine ⟨boxReachableSet_mono A B hT₁ hT₁₂.le, fun hsup ↦ ?_⟩
  have hT₂ : 0 < T₂ := lt_of_le_of_lt hT₁ hT₁₂
  have hbody : Convex.IsConvexBody (boxReachableSet A B T₂) :=
    ⟨convex_boxReachableSet A B T₂, isCompact_boxReachableSet A B hT₂.le,
      ⟨0, (zero_mem_interior_boxReachableSet_iff hT₂).mpr hctrl⟩⟩
  obtain ⟨y, hy_fr⟩ := hbody.frontier_nonempty
  exact hy_fr.2 (boxReachableSet_subset_interior_of_lt hctrl hT₁ hT₁₂
    (hsup ((isClosed_boxReachableSet A B hT₂.le).frontier_subset hy_fr)))

/-- Under Kalman controllability, the boundaries `frontier (boxReachableSet A B T₁)` and
`frontier (boxReachableSet A B T₂)` are disjoint whenever `0 ≤ T₁ < T₂`. -/
theorem disjoint_frontier_boxReachableSet_of_lt {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} (hctrl : A.IsControllable B)
    {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ < T₂) :
    Disjoint (frontier (boxReachableSet A B T₁)) (frontier (boxReachableSet A B T₂)) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    hx₂.2 (boxReachableSet_subset_interior_of_lt hctrl hT₁ hT₁₂
      ((isClosed_boxReachableSet A B hT₁).frontier_subset hx₁))

/-- When `(A, B)` is not controllable and `0 ≤ T`, `frontier (boxReachableSet A B T)` equals
`boxReachableSet A B T` itself. -/
theorem frontier_boxReachableSet_eq_of_not_isControllable {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} (hnctrl : ¬ A.IsControllable B)
    {T : ℝ} (hT : 0 ≤ T) :
    frontier (boxReachableSet A B T) = boxReachableSet A B T := by
  rw [frontier, (isClosed_boxReachableSet A B hT).closure_eq,
    interior_boxReachableSet_eq_empty_of_not_isControllable hnctrl T, Set.sdiff_empty]

/-- When `(A, B)` is not controllable and `0 ≤ T₁`, `0 ≤ T₂`, the origin `0` lies in the
intersection of the boundaries `frontier (boxReachableSet A B T₁)` and
`frontier (boxReachableSet A B T₂)`. -/
theorem zero_mem_frontier_inter_boxReachableSet_of_not_isControllable {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} (hnctrl : ¬ A.IsControllable B)
    {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) :
    (0 : n → ℝ) ∈ frontier (boxReachableSet A B T₁) ∩ frontier (boxReachableSet A B T₂) := by
  rw [frontier_boxReachableSet_eq_of_not_isControllable hnctrl hT₁,
    frontier_boxReachableSet_eq_of_not_isControllable hnctrl hT₂]
  exact ⟨zero_mem_boxReachableSet A B T₁, zero_mem_boxReachableSet A B T₂⟩

/-! ### 4. Single-Input Analytic Boundary Characterization and Time-Optimality -/

private lemma analyticOnNhd_exp_smul_dot {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (d b : n → ℝ) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ d ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ b)) Set.univ := by
  let _ : NormedAlgebra ℚ (Matrix n n ℝ) := TauCeti.normedAlgebraRatOfReal
  let L : Matrix n n ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ d ⬝ᵥ (M *ᵥ b)
      map_add' := fun M N ↦ by rw [add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by rw [smul_mulVec, dotProduct_smul, smul_eq_mul]; rfl
      cont := by
        have hdot : (fun M : Matrix n n ℝ ↦ d ⬝ᵥ (M *ᵥ b)) =
            fun M ↦ ∑ i : n, d i * (∑ j : n, M i j * b j) := rfl
        rw [hdot]
        exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul
          (continuous_finsetSum Finset.univ fun j _ ↦
            ((continuous_apply j).comp (continuous_apply i :
              Continuous fun M : Matrix n n ℝ ↦ M i)).mul continuous_const) }
  have hexp : AnalyticOnNhd ℝ (fun X : Matrix n n ℝ ↦ NormedSpace.exp X) Set.univ :=
    fun X _ ↦ NormedSpace.exp_analytic X
  exact (L.analyticOnNhd Set.univ).comp
    (hexp.comp (analyticOnNhd_id.smul analyticOnNhd_const) (Set.mapsTo_univ _ _))
    (Set.mapsTo_univ _ _)

/-- For a controllable single-input pair `(A, B)` and nonzero vector `d`, the switching function
$t \mapsto d \cdot e^{t A} b$ has only finitely many zeros in any compact interval $[a, b_0]$. -/
theorem finite_zeros_dotProduct_exp_smul_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n (Fin 1) ℝ} (hctrl : A.IsControllable B)
    {d : n → ℝ} (hd : d ≠ 0) (a b₀ : ℝ) :
    {t ∈ Set.Icc a b₀ | d ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ (B *ᵥ 1)) = 0}.Finite := by
  let f : ℝ → ℝ := fun t ↦ d ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ (B *ᵥ 1))
  by_contra hinf
  obtain ⟨t₀, ht₀⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc (Set.sep_subset _ _)
  have hsub : ({t ∈ Set.Icc a b₀ | f t = 0} \ {t₀}) ⊆ ({t | f t = 0} \ {t₀}) :=
    Set.sdiff_subset_sdiff_left fun _ htZ ↦ htZ.2
  have ht₀_cl : t₀ ∈ closure ({t | f t = 0} \ {t₀}) :=
    closure_mono hsub (mem_closure_iff_clusterPt.mpr (accPt_principal_iff_clusterPt.mp ht₀.2))
  have hEq : Set.EqOn f 0 Set.univ :=
    (analyticOnNhd_exp_smul_dot A d (B *ᵥ 1)).eqOn_zero_of_preconnected_of_mem_closure
      isPreconnected_univ (Set.mem_univ t₀) ht₀_cl
  have hzero : ∀ t ∈ Set.Ioo (0 : ℝ) 1, Bᵀ *ᵥ (NormedSpace.exp (t • Aᵀ) *ᵥ d) = 0 := by
    intro t _; ext j; fin_cases j
    have hft : d ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ (B *ᵥ 1)) = 0 := hEq (Set.mem_univ t)
    rw [dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← mulVec_transpose,
      ← Matrix.exp_transpose, transpose_smul] at hft
    simpa [Matrix.mulVec, dotProduct] using hft
  exact hd (eq_zero_of_transpose_mulVec_exp_smul_eq_zero_on_Ioo hctrl zero_lt_one hzero)

private lemma dotProduct_integral_single_input_box {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n (Fin 1) ℝ) (d : n → ℝ) {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → Fin 1 → ℝ} (hu : IsMeasurableControlOnIci (boxControlConstraint (fun _ ↦ 1)) u) :
    d ⬝ᵥ (∫ t in (0 : ℝ)..T, NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t)) =
      ∫ t in (0 : ℝ)..T, u t 0 * (d ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ (B *ᵥ 1))) := by
  have hint := intervalIntegrable_continuous_matrix_mulVec_box (continuous_exp_smul_box A) B hu hT
  change dotCLM d (∫ t in (0 : ℝ)..T, NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t)) = _
  rw [← (dotCLM d).intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hBu : B *ᵥ u t = u t 0 • (B *ᵥ 1) := by ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
  change d ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t)) = _
  rw [hBu, mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- **Analytic bang-bang boundary characterization** for single-input controllable systems:
for $T > 0$, $x \in \partial R_a(A, B, T)$ if and only if there exists $d \ne 0$ such that
$x = \int_0^T \mathrm{sgn}(d \cdot e^{t A} b)\, e^{t A} b\,dt$. -/
theorem mem_frontier_boxReachableSet_iff_exists_sgn {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n (Fin 1) ℝ} (hctrl : A.IsControllable B)
    {T : ℝ} (hT : 0 < T) {x : n → ℝ} :
    x ∈ frontier (boxReachableSet A B T) ↔
      ∃ d : n → ℝ, d ≠ 0 ∧
        x = ∫ t in (0 : ℝ)..T,
          Real.sign (d ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ (B *ᵥ 1))) •
            (NormedSpace.exp (t • A) *ᵥ (B *ᵥ 1)) := by
  let b : n → ℝ := B *ᵥ 1; let v : ℝ → n → ℝ := fun t ↦ NormedSpace.exp (t • A) *ᵥ b
  have hv_cont : Continuous v := (continuous_exp_smul_box A).matrix_mulVec continuous_const
  have hv_mul : ∀ (u : ℝ → Fin 1 → ℝ) (t : ℝ),
      NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t) = u t 0 • v t := fun u t ↦ by
    have hB : B *ᵥ u t = u t 0 • b := by ext i; simp [b, Matrix.mulVec, dotProduct, mul_comm]
    rw [hB, mulVec_smul]
  have hdv_cont : ∀ d : n → ℝ, Continuous fun t ↦ d ⬝ᵥ v t := fun d ↦ by
    change Continuous fun t ↦ ∑ i : n, d i * v t i
    exact continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul ((continuous_apply i).comp hv_cont)
  have hsgn_ctrl : ∀ d : n → ℝ,
      IsMeasurableControlOnIci (boxControlConstraint (fun _ ↦ 1))
        (fun t (_ : Fin 1) ↦ Real.sign (d ⬝ᵥ v t)) := fun d ↦
    isMeasurableControlOnIci_iff.mpr
      ⟨fun _ ↦ (measurable_real_sign_box.comp (hdv_cont d).measurable).comp measurable_subtype_coe,
        fun t _ ↦ mem_boxControlConstraint_iff_abs.mpr fun _ ↦ abs_real_sign_le_one_box _⟩
  have hsgn_eq : ∀ d : n → ℝ,
      (∫ t in (0 : ℝ)..T, Real.sign (d ⬝ᵥ v t) • v t) =
        ∫ t in (0 : ℝ)..T, NormedSpace.exp (t • A) *ᵥ
          (B *ᵥ (fun s (_ : Fin 1) ↦ Real.sign (d ⬝ᵥ v s)) t) := fun d ↦
    intervalIntegral.integral_congr fun t _ ↦
      (hv_mul (fun s (_ : Fin 1) ↦ Real.sign (d ⬝ᵥ v s)) t).symm
  have hdot_le_abs : ∀ d u, IsMeasurableControlOnIci (boxControlConstraint (fun _ ↦ 1)) u →
      d ⬝ᵥ (∫ t in (0 : ℝ)..T, NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t)) ≤
        ∫ t in (0 : ℝ)..T, |d ⬝ᵥ v t| := fun d u hu ↦ by
    rw [dotProduct_integral_single_input_box A B d hT.le hu]
    refine intervalIntegral.integral_mono_on hT.le
      (intervalIntegrable_control_mul_continuous (hdv_cont d) hu 0 hT.le)
      ((hdv_cont d).abs.intervalIntegrable 0 T) fun t ht ↦ ?_
    have hu1 :=
      mem_boxControlConstraint_iff_abs.mp ((isMeasurableControlOnIci_iff.mp hu).2 t ht.1) 0
    linarith [(le_abs_self _).trans_eq (abs_mul (u t 0) (d ⬝ᵥ v t)),
      mul_le_mul_of_nonneg_right hu1 (abs_nonneg (d ⬝ᵥ v t))]
  have hdot_sgn : ∀ d : n → ℝ,
      d ⬝ᵥ (∫ t in (0 : ℝ)..T, Real.sign (d ⬝ᵥ v t) • v t) = ∫ t in (0 : ℝ)..T, |d ⬝ᵥ v t| :=
    fun d ↦ by
      rw [hsgn_eq d, dotProduct_integral_single_input_box A B d hT.le (hsgn_ctrl d)]
      exact intervalIntegral.integral_congr fun t _ ↦ sign_mul_self_box _
  constructor
  · intro hx
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point
      (convex_boxReachableSet A B T).interior isOpen_interior hx.2
    have h0_int : (0 : n → ℝ) ∈ interior (boxReachableSet A B T) :=
      (zero_mem_interior_boxReachableSet_iff hT).mpr hctrl
    have hcl_int : closure (interior (boxReachableSet A B T)) = boxReachableSet A B T := by
      rw [(convex_boxReachableSet A B T).closure_interior_eq_closure_of_nonempty_interior
        ⟨0, h0_int⟩, (isClosed_boxReachableSet A B hT.le).closure_eq]
    have hf_le : ∀ y ∈ boxReachableSet A B T, f y ≤ f x := fun y hy ↦ by
      rw [← hcl_int] at hy
      exact (isClosed_le f.continuous continuous_const).closure_subset
        (closure_mono (fun z hz ↦ (hf z hz).le) hy)
    have hf_pos : 0 < f x := by simpa using hf 0 h0_int
    let d : n → ℝ := fun i ↦ f (Pi.single i 1)
    have hd : d ≠ 0 := fun hd0 ↦ by
      have hx0 : f x = 0 := by
        rw [strongDual_eq_dotProduct_box, show (fun i ↦ f (Pi.single i 1)) = d from rfl,
          hd0, zero_dotProduct]
      linarith
    refine ⟨d, hd, ?_⟩
    obtain ⟨u, hu, rfl⟩ := (isClosed_boxReachableSet A B hT.le).frontier_subset hx
    let x_sgn : n → ℝ := ∫ t in (0 : ℝ)..T, Real.sign (d ⬝ᵥ v t) • v t
    have hdot_le : d ⬝ᵥ x_sgn ≤ d ⬝ᵥ ∫ t in (0 : ℝ)..T, NormedSpace.exp (t • A) *ᵥ (B *ᵥ u t) := by
      rw [← strongDual_eq_dotProduct_box, ← strongDual_eq_dotProduct_box]
      exact hf_le x_sgn ⟨_, hsgn_ctrl d, hsgn_eq d⟩
    have hint_u := intervalIntegrable_control_mul_continuous (hdv_cont d) hu 0 hT.le
    have hint_abs : IntervalIntegrable (fun t ↦ |d ⬝ᵥ v t|) volume 0 T :=
      (hdv_cont d).abs.intervalIntegrable 0 T
    have hpt_nn : ∀ t, 0 ≤ t → 0 ≤ |d ⬝ᵥ v t| - u t 0 * (d ⬝ᵥ v t) := fun t ht ↦ by
      have hu1 :=
        mem_boxControlConstraint_iff_abs.mp ((isMeasurableControlOnIci_iff.mp hu).2 t ht) 0
      linarith [(le_abs_self _).trans_eq (abs_mul (u t 0) (d ⬝ᵥ v t)),
        mul_le_mul_of_nonneg_right hu1 (abs_nonneg (d ⬝ᵥ v t))]
    have hdiff_zero : (∫ t in (0 : ℝ)..T, (|d ⬝ᵥ v t| - u t 0 * (d ⬝ᵥ v t))) = 0 := by
      have hle_0 : (∫ t in (0 : ℝ)..T, (|d ⬝ᵥ v t| - u t 0 * (d ⬝ᵥ v t))) ≤ 0 := by
        rw [intervalIntegral.integral_sub hint_abs hint_u, ← hdot_sgn d,
          ← dotProduct_integral_single_input_box A B d hT.le hu]; linarith
      linarith [intervalIntegral.integral_nonneg (μ := volume) hT.le fun t ht ↦ hpt_nn t ht.1]
    have hae_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 T)]
        (fun t ↦ |d ⬝ᵥ v t| - u t 0 * (d ⬝ᵥ v t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact hpt_nn t ht.1.le
    have hae_zero := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae
      hT.le hae_nn (hint_abs.sub hint_u)).mp hdiff_zero
    have hae_nz : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T), d ⬝ᵥ v t ≠ 0 := by
      have hfin : ({t | t ∈ Set.Ioc (0 : ℝ) T ∧ d ⬝ᵥ v t = 0}).Finite :=
        (finite_zeros_dotProduct_exp_smul_mulVec hctrl hd 0 T).subset
          fun t ht ↦ ⟨Set.Ioc_subset_Icc_self ht.1, ht.2⟩
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_iff.mpr ?_)
      simpa only [not_imp, not_ne_iff] using hfin.measure_zero volume
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hcomb := hae_zero.and hae_nz; rw [ae_restrict_iff' measurableSet_Ioc] at hcomb
    filter_upwards [hcomb] with t ht ht_ioc; obtain ⟨hmul, hnz⟩ := ht ht_ioc
    have hmul' : (Real.sign (d ⬝ᵥ v t) - u t 0) * (d ⬝ᵥ v t) = 0 := by
      rw [sub_mul, sign_mul_self_box]; exact hmul
    rw [hv_mul u t, show u t 0 = Real.sign (d ⬝ᵥ v t) by
      linarith [(mul_eq_zero.mp hmul').resolve_right hnz]]
  · rintro ⟨d, hd, rfl⟩
    let x : n → ℝ := ∫ t in (0 : ℝ)..T, Real.sign (d ⬝ᵥ v t) • v t
    refine ⟨subset_closure ⟨_, hsgn_ctrl d, hsgn_eq d⟩, fun hx_int ↦ ?_⟩
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
    have hd_norm : 0 < ‖d‖ := norm_pos_iff.mpr hd
    let ε : ℝ := r / (2 * ‖d‖); have hε_pos : 0 < ε := div_pos hr_pos (by positivity)
    let y : n → ℝ := x + ε • d
    obtain ⟨u, hu, hy_eq⟩ : y ∈ boxReachableSet A B T := hr_ball (by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hε_pos.le,
        show ε * ‖d‖ = r / 2 by dsimp [ε]; field_simp [hd_norm.ne']]
      exact half_lt_self hr_pos)
    have hdot_le : d ⬝ᵥ y ≤ d ⬝ᵥ x := by rw [hy_eq, hdot_sgn d]; exact hdot_le_abs d u hu
    have hdd_pos : 0 < d ⬝ᵥ d := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hd
      exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (d i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    have hdot_gt : d ⬝ᵥ x < d ⬝ᵥ y := by
      dsimp [y]; rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      linarith [mul_pos hε_pos hdd_pos]
    linarith

/-- Every point on the boundary $\partial R_a(A, B, T)$ of a controllable reachable set at time
$T \ge 0$ attains the minimum reachable time $T$. -/
theorem isLeast_time_boxReachableSet_of_mem_frontier {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} (hctrl : A.IsControllable B)
    {T : ℝ} (hT : 0 ≤ T) {x₀ : n → ℝ}
    (hx₀ : x₀ ∈ frontier (boxReachableSet A B T)) :
    IsLeast {t : ℝ | 0 ≤ t ∧ x₀ ∈ boxReachableSet A B t} T := by
  refine ⟨⟨hT, (isClosed_boxReachableSet A B hT).frontier_subset hx₀⟩, ?_⟩
  rintro t ⟨ht, hx₀t⟩; by_contra hlt
  exact hx₀.2 (boxReachableSet_subset_interior_of_lt hctrl ht (not_le.mp hlt) hx₀t)

private lemma isControllable_neg_iff_box {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix n r ℝ) :
    (-A).IsControllable B ↔ A.IsControllable B := by
  have hneg_pow : ∀ k : ℕ, (-A) ^ k = ((-1 : ℝ) ^ k) • A ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => simp [pow_succ, ih, mul_neg, neg_smul]
  have hsub : reachableSubmodule (-A) B = reachableSubmodule A B := by
    rw [reachableSubmodule_def, reachableSubmodule_def]; refine iSup_congr fun k ↦ ?_; ext y
    simp only [LinearMap.mem_range, mulVecLin_apply, hneg_pow]
    constructor <;> rintro ⟨v, rfl⟩ <;> refine ⟨((-1 : ℝ) ^ k) • v, ?_⟩
    · rw [Matrix.smul_mul, Matrix.smul_mulVec, Matrix.mulVec_smul]
    · rw [Matrix.smul_mul, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, ← mul_pow]; norm_num
  rw [isControllable_iff, isControllable_iff, hsub]

/-- Every point $x_0$ on the boundary $\partial R_c(A, B, T)$ of the null-controllable set of a
controllable system at time $T \ge 0$ admits a box-constrained time-optimal control steering $x_0$
to $0$ in minimum time $T$. -/
theorem isTimeOptimalLinearControl_of_mem_frontier_boxNullControllableSet {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r]
    {A : Matrix n n ℝ} {B : Matrix n r ℝ} (hctrl : A.IsControllable B)
    {T : ℝ} (hT : 0 ≤ T) {x₀ : n → ℝ}
    (hx₀ : x₀ ∈ frontier (boxNullControllableSet A B T)) :
    ∃ uStar : ℝ → r → ℝ,
      IsTimeOptimalLinearControl A B (boxControlConstraint (fun _ ↦ 1)) x₀ T uStar := by
  rw [boxNullControllableSet_eq_boxReachableSet_neg A B hT] at hx₀
  have hleast := isLeast_time_boxReachableSet_of_mem_frontier
    ((isControllable_neg_iff_box A B).mpr hctrl) hT hx₀
  have hx₀_null : x₀ ∈ boxNullControllableSet A B T := by
    rw [boxNullControllableSet_eq_boxReachableSet_neg A B hT]; exact hleast.1.2
  obtain ⟨uStar, huStar_ctrl, huStar_eq⟩ := hx₀_null
  refine ⟨uStar, isTimeOptimalLinearControl_iff.mpr
    ⟨huStar_ctrl, hT, huStar_eq, fun t ht u hu hu_eq ↦ hleast.2 ⟨ht, ?_⟩⟩⟩
  rw [← boxNullControllableSet_eq_boxReachableSet_neg A B ht]; exact ⟨u, hu, hu_eq⟩

end ControllabilityAndRank

/-! ### 5. Concrete `Fin 2` Non-Vacuity and Separation Witnesses -/

section FinTwoWitnesses

/-- Concrete positive and negative `Fin 2` non-vacuity and separation witnesses for
`Matrix.boxReachableSet`: the controllable shift integrator
`(shiftMatrixFinTwo, singleInputFinTwo)` has `0` in the interior of `boxReachableSet _ _ 1`,
disjoint frontiers at horizons `1 < 2`, and full span dimension `2`, whereas the uncontrollable
pair `(1, singleInputFinTwo)` contains `0` in the intersection of its boundaries at horizons
`1` and `2`. -/
theorem boxReachableSet_witness_fin_two :
    (0 : Fin 2 → ℝ) ∈ interior (boxReachableSet shiftMatrixFinTwo singleInputFinTwo 1) ∧
    Disjoint (frontier (boxReachableSet shiftMatrixFinTwo singleInputFinTwo 1))
      (frontier (boxReachableSet shiftMatrixFinTwo singleInputFinTwo 2)) ∧
    Module.finrank ℝ
      (vectorSpan ℝ (boxReachableSet shiftMatrixFinTwo singleInputFinTwo 1)) = 2 ∧
    (0 : Fin 2 → ℝ) ∈
      frontier (boxReachableSet (1 : Matrix (Fin 2) (Fin 2) ℝ) singleInputFinTwo 1) ∩
        frontier (boxReachableSet (1 : Matrix (Fin 2) (Fin 2) ℝ) singleInputFinTwo 2) := by
  refine ⟨(zero_mem_interior_boxReachableSet_iff zero_lt_one).mpr
      isControllable_shiftMatrixFinTwo,
    disjoint_frontier_boxReachableSet_of_lt isControllable_shiftMatrixFinTwo zero_le_one one_lt_two,
    ?_,
    zero_mem_frontier_inter_boxReachableSet_of_not_isControllable
      not_isControllable_one_singleInputFinTwo zero_le_one (by norm_num)⟩
  rw [finrank_vectorSpan_boxReachableSet_eq_controllabilityRank _ _ zero_lt_one,
    (controllabilityRank_eq_card_iff_isControllable _ _).mpr isControllable_shiftMatrixFinTwo,
    Fintype.card_fin]

end FinTwoWitnesses

end Matrix
