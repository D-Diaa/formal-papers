module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Analysis.Normed.Module.Dual.BishopPhelps

/-!
# Modulus Support Functionals

This module develops the theory of **modulus support functionals** on seminormed and normed vector
spaces over `𝕜` satisfying `RCLike 𝕜` (`ℝ` or `ℂ`).

A continuous linear functional `f : StrongDual 𝕜 E` is a modulus support functional of a subset
`K : Set E` (`StrongDual.IsModulusSupport f K`) if `f ≠ 0` and `x ↦ ‖f x‖` attains a maximum on
`K`. The set of such functionals is `StrongDual.modulusSupportSet 𝕜 K`, and the set of all
modulus-attaining functionals (allowing `f = 0`) is `StrongDual.modulusAttainingSet 𝕜 K`.

## Main declarations

* `StrongDual.IsModulusSupport`, `StrongDual.modulusSupportSet`,
  `StrongDual.modulusAttainingSet`: core definitions and basic API (`isModulusSupport_def`,
  `mem_modulusSupportSet_iff`, `mem_modulusAttainingSet_iff`, `zero_notMem_modulusSupportSet`,
  `zero_mem_modulusAttainingSet`, `modulusSupportSet_subset_modulusAttainingSet`,
  `modulusSupportSet_eq_empty_iff_modulusAttainingSet_eq_singleton`).
* `StrongDual.bddAbove_norm_image_of_isBounded`, `StrongDual.isMaxOn_norm_iff_eq_sSup`,
  `StrongDual.isModulusSupport_iff_sSup`, `StrongDual.mem_modulusSupportSet_iff_sSup`,
  `StrongDual.mem_modulusAttainingSet_iff_sSup`: boundedness and `sSup` characterizations guarded
  against totalized supremum defaults.
* `StrongDual.IsModulusSupport.smul`, `StrongDual.IsModulusSupport.neg`,
  `StrongDual.modulusSupportSet_neg`, `StrongDual.modulusSupportSet_smul`,
  `StrongDual.isModulusSupport_comp_continuousLinearEquiv`: scaling and continuous linear
  equivalence invariance.
* `RCLike.eq_zero_of_norm_add_le_of_norm_sub_le`,
  `StrongDual.apply_eq_zero_of_isMaxOn_norm_of_mem_add_sub`,
  `StrongDual.not_mem_interior_of_isMaxOn_norm`,
  `StrongDual.not_mem_interior_of_isModulusSupport`,
  `StrongDual.mem_frontier_of_isMaxOn_norm`, `StrongDual.mem_frontier_of_isModulusSupport`:
  parallelogram perturbation criterion and boundary localization of modulus attainment.
* `StrongDual.isMaxOn_norm_of_isMaxOn_re_of_symmetric`,
  `StrongDual.isMaxOn_norm_of_isMaxOn_re_of_circled`,
  `StrongDual.dense_modulusSupportSet_of_circled`,
  `StrongDual.dense_modulusSupportSet_real_of_symmetric`: comparison with real-part support
  functionals and Bishop--Phelps norm density for circled (and real symmetric) bounded complete
  convex sets.
* `StrongDual.modulusSupportSet_closedBall_self`,
  `StrongDual.modulusSupportSet_closedBall_self_nonempty`, `IsOpen.modulusSupportSet_eq_empty`,
  `StrongDual.modulusSupportSet_ball`: unit-ball examples and open-set obstructions.
-/

public section

open Metric RCLike Set
open scoped Pointwise

/-! ### Parallelogram perturbation on `RCLike` scalars -/

section RCLike

/-- If `z` and `w` in an `RCLike` field satisfy `‖z + w‖ ≤ ‖z‖` and `‖z - w‖ ≤ ‖z‖`, then
`w = 0`. -/
theorem RCLike.eq_zero_of_norm_add_le_of_norm_sub_le {𝕜 : Type*} [RCLike 𝕜] {z w : 𝕜}
    (hadd : ‖z + w‖ ≤ ‖z‖) (hsub : ‖z - w‖ ≤ ‖z‖) : w = 0 := by
  have hpara := parallelogram_law_with_norm 𝕜 z w
  have h1 : ‖z + w‖ ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg (z + w), norm_nonneg z]
  have h2 : ‖z - w‖ ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg (z - w), norm_nonneg z]
  have hw : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
  exact norm_eq_zero.mp hw

end RCLike

namespace StrongDual

/-! ### Core definitions and basic API -/

section Basic

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A continuous linear functional `f : StrongDual 𝕜 E` is a **modulus support functional** of
`K : Set E` if `f ≠ 0` and `x ↦ ‖f x‖` attains a maximum on `K`. -/
def IsModulusSupport (f : StrongDual 𝕜 E) (K : Set E) : Prop :=
  f ≠ 0 ∧ ∃ x₀ ∈ K, IsMaxOn (fun x ↦ ‖f x‖) K x₀

variable (𝕜) in
/-- The set of modulus support functionals of `K : Set E` in `StrongDual 𝕜 E`. -/
def modulusSupportSet (K : Set E) : Set (StrongDual 𝕜 E) :=
  {f | f.IsModulusSupport K}

variable (𝕜) in
/-- The set of continuous linear functionals `f : StrongDual 𝕜 E` whose modulus `x ↦ ‖f x‖`
attains a maximum on `K : Set E`. -/
def modulusAttainingSet (K : Set E) : Set (StrongDual 𝕜 E) :=
  {f | ∃ x₀ ∈ K, IsMaxOn (fun x ↦ ‖f x‖) K x₀}

/-- Defining characterization of `StrongDual.IsModulusSupport`. -/
theorem isModulusSupport_def (f : StrongDual 𝕜 E) (K : Set E) :
    f.IsModulusSupport K ↔ f ≠ 0 ∧ ∃ x₀ ∈ K, IsMaxOn (fun x ↦ ‖f x‖) K x₀ :=
  Iff.rfl

@[simp, grind =]
theorem mem_modulusSupportSet_iff {f : StrongDual 𝕜 E} {K : Set E} :
    f ∈ modulusSupportSet 𝕜 K ↔ f.IsModulusSupport K :=
  Iff.rfl

/-- Membership characterization of `StrongDual.modulusAttainingSet`. -/
theorem mem_modulusAttainingSet_iff {f : StrongDual 𝕜 E} {K : Set E} :
    f ∈ modulusAttainingSet 𝕜 K ↔ ∃ x₀ ∈ K, IsMaxOn (fun x ↦ ‖f x‖) K x₀ :=
  Iff.rfl

/-- Characterization of `StrongDual.IsModulusSupport` via `StrongDual.modulusAttainingSet`. -/
theorem isModulusSupport_iff_mem_modulusAttainingSet {f : StrongDual 𝕜 E} {K : Set E} :
    f.IsModulusSupport K ↔ f ≠ 0 ∧ f ∈ modulusAttainingSet 𝕜 K :=
  Iff.rfl

/-- Every modulus support functional is nonzero. -/
theorem IsModulusSupport.ne_zero {f : StrongDual 𝕜 E} {K : Set E} (hf : f.IsModulusSupport K) :
    f ≠ 0 :=
  hf.1

@[simp]
theorem not_isModulusSupport_zero (K : Set E) : ¬ (0 : StrongDual 𝕜 E).IsModulusSupport K :=
  fun h ↦ h.1 rfl

/-- The zero functional is never a modulus support functional. -/
theorem zero_notMem_modulusSupportSet (K : Set E) :
    (0 : StrongDual 𝕜 E) ∉ modulusSupportSet 𝕜 K :=
  not_isModulusSupport_zero K

/-- On any nonempty set `K`, the zero functional attains its maximum modulus on `K`. -/
theorem zero_mem_modulusAttainingSet {K : Set E} (hK : K.Nonempty) :
    (0 : StrongDual 𝕜 E) ∈ modulusAttainingSet 𝕜 K := by
  obtain ⟨x₀, hx₀⟩ := hK
  exact ⟨x₀, hx₀, fun x _ ↦ by simp⟩

/-- Every modulus support functional is modulus-attaining. -/
theorem modulusSupportSet_subset_modulusAttainingSet (K : Set E) :
    modulusSupportSet 𝕜 K ⊆ modulusAttainingSet 𝕜 K :=
  fun _ hf ↦ hf.2

/-- `modulusSupportSet 𝕜 K` is obtained from `modulusAttainingSet 𝕜 K` by removing `0`. -/
theorem modulusSupportSet_eq_modulusAttainingSet_diff_zero (K : Set E) :
    modulusSupportSet 𝕜 K = modulusAttainingSet 𝕜 K \ {0} := by
  ext f
  simp only [mem_modulusSupportSet_iff, isModulusSupport_def, Set.mem_sdiff,
    mem_modulusAttainingSet_iff, mem_singleton_iff]
  tauto

/-- For nonempty `K`, `K` has no modulus support functionals if and only if only the zero
functional attains its maximum modulus on `K`. -/
theorem modulusSupportSet_eq_empty_iff_modulusAttainingSet_eq_singleton {K : Set E}
    (hK : K.Nonempty) : modulusSupportSet 𝕜 K = ∅ ↔ modulusAttainingSet 𝕜 K = {0} := by
  rw [modulusSupportSet_eq_modulusAttainingSet_diff_zero, sdiff_eq_empty, subset_singleton_iff_eq]
  have h0 : (0 : StrongDual 𝕜 E) ∈ modulusAttainingSet 𝕜 K := zero_mem_modulusAttainingSet hK
  constructor
  · rintro (h | h)
    · exact absurd (h ▸ h0) (notMem_empty 0)
    · exact h
  · intro h
    exact Or.inr h

@[simp]
theorem modulusSupportSet_empty : modulusSupportSet 𝕜 (∅ : Set E) = ∅ := by
  ext f
  simp [isModulusSupport_def]

@[simp]
theorem modulusAttainingSet_empty : modulusAttainingSet 𝕜 (∅ : Set E) = ∅ := by
  ext f
  simp [mem_modulusAttainingSet_iff]

/-! ### Boundedness and `sSup` characterizations -/

/-- For a bounded set `K : Set E`, the image `(fun x ↦ ‖f x‖) '' K` is bounded above. -/
theorem bddAbove_norm_image_of_isBounded (f : StrongDual 𝕜 E) {K : Set E}
    (hK : Bornology.IsBounded K) : BddAbove ((fun x ↦ ‖f x‖) '' K) := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine ⟨‖f‖ * R, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (f.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hR x hx) (norm_nonneg f))

/-- Under `BddAbove ((fun x ↦ ‖f x‖) '' K)`, a point `x₀ ∈ K` maximizes `x ↦ ‖f x‖` on `K` if
and only if `‖f x₀‖ = sSup ((fun x ↦ ‖f x‖) '' K)`. -/
theorem isMaxOn_norm_iff_eq_sSup {f : StrongDual 𝕜 E} {K : Set E} {x₀ : E}
    (hbdd : BddAbove ((fun x ↦ ‖f x‖) '' K)) (hx₀ : x₀ ∈ K) :
    IsMaxOn (fun x ↦ ‖f x‖) K x₀ ↔ ‖f x₀‖ = sSup ((fun x ↦ ‖f x‖) '' K) := by
  constructor
  · intro hmax
    refine le_antisymm (le_csSup hbdd (mem_image_of_mem _ hx₀)) ?_
    refine csSup_le ⟨‖f x₀‖, mem_image_of_mem _ hx₀⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmax hx
  · intro heq x hx
    dsimp only
    rw [heq]
    exact le_csSup hbdd (mem_image_of_mem _ hx)

/-- Supremum characterization of `StrongDual.IsModulusSupport` for bounded sets `K`. -/
theorem isModulusSupport_iff_sSup {f : StrongDual 𝕜 E} {K : Set E}
    (hK : Bornology.IsBounded K) :
    f.IsModulusSupport K ↔ f ≠ 0 ∧ ∃ x₀ ∈ K, ‖f x₀‖ = sSup ((fun x ↦ ‖f x‖) '' K) := by
  rw [isModulusSupport_def]
  refine and_congr_right fun _ ↦ exists_congr fun x₀ ↦ and_congr_right fun hx₀ ↦ ?_
  exact isMaxOn_norm_iff_eq_sSup (bddAbove_norm_image_of_isBounded f hK) hx₀

/-- Supremum characterization of membership in `StrongDual.modulusSupportSet` for bounded sets
`K`. -/
theorem mem_modulusSupportSet_iff_sSup {f : StrongDual 𝕜 E} {K : Set E}
    (hK : Bornology.IsBounded K) :
    f ∈ modulusSupportSet 𝕜 K ↔ f ≠ 0 ∧ ∃ x₀ ∈ K, ‖f x₀‖ = sSup ((fun x ↦ ‖f x‖) '' K) :=
  isModulusSupport_iff_sSup hK

/-- Supremum characterization of membership in `StrongDual.modulusAttainingSet` for bounded sets
`K`. -/
theorem mem_modulusAttainingSet_iff_sSup {f : StrongDual 𝕜 E} {K : Set E}
    (hK : Bornology.IsBounded K) :
    f ∈ modulusAttainingSet 𝕜 K ↔ ∃ x₀ ∈ K, ‖f x₀‖ = sSup ((fun x ↦ ‖f x‖) '' K) := by
  rw [mem_modulusAttainingSet_iff]
  refine exists_congr fun x₀ ↦ and_congr_right fun hx₀ ↦ ?_
  exact isMaxOn_norm_iff_eq_sSup (bddAbove_norm_image_of_isBounded f hK) hx₀

/-! ### Scaling and linear-equivalence invariance -/

/-- Nonzero scalar multiples preserve modulus support functionals. -/
theorem IsModulusSupport.smul {f : StrongDual 𝕜 E} {K : Set E} {c : 𝕜} (hc : c ≠ 0)
    (hf : f.IsModulusSupport K) : (c • f).IsModulusSupport K := by
  refine ⟨smul_ne_zero hc hf.1, ?_⟩
  obtain ⟨x₀, hx₀, hmax⟩ := hf.2
  refine ⟨x₀, hx₀, fun x hx ↦ ?_⟩
  simp only [mem_ofPred_eq, smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hmax hx) (norm_nonneg c)

/-- A nonzero scalar multiple `c • f` is a modulus support functional of `K` if and only if `f`
is. -/
theorem isModulusSupport_smul_iff {f : StrongDual 𝕜 E} {K : Set E} {c : 𝕜} (hc : c ≠ 0) :
    (c • f).IsModulusSupport K ↔ f.IsModulusSupport K :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ hc] using h.smul (inv_ne_zero hc), fun h ↦ h.smul hc⟩

/-- Negation preserves modulus support functionals. -/
theorem IsModulusSupport.neg {f : StrongDual 𝕜 E} {K : Set E} (hf : f.IsModulusSupport K) :
    (-f).IsModulusSupport K := by
  simpa using hf.smul (c := (-1 : 𝕜)) (neg_ne_zero.mpr one_ne_zero)

@[simp]
theorem isModulusSupport_neg_iff {f : StrongDual 𝕜 E} {K : Set E} :
    (-f).IsModulusSupport K ↔ f.IsModulusSupport K :=
  ⟨fun h ↦ by simpa using h.neg, IsModulusSupport.neg⟩

@[simp]
theorem isModulusSupport_neg_set_iff {f : StrongDual 𝕜 E} {K : Set E} :
    f.IsModulusSupport (-K) ↔ f.IsModulusSupport K := by
  simp only [isModulusSupport_def]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨x₀, hx₀, hmax⟩
    refine ⟨-x₀, hx₀, fun x hx ↦ ?_⟩
    simpa [mem_ofPred_eq, map_neg, norm_neg] using hmax (neg_mem_neg.mpr hx)
  · rintro ⟨x₀, hx₀, hmax⟩
    refine ⟨-x₀, neg_mem_neg.mpr hx₀, fun x hx ↦ ?_⟩
    simpa [mem_ofPred_eq, map_neg, norm_neg] using hmax hx

@[simp]
theorem modulusSupportSet_neg (K : Set E) :
    modulusSupportSet 𝕜 (-K) = modulusSupportSet 𝕜 K := by
  ext f
  simp

/-- Invariance of `StrongDual.IsModulusSupport` under nonzero scalar dilation of `K`. -/
theorem isModulusSupport_smul_set_iff {f : StrongDual 𝕜 E} {K : Set E} {c : 𝕜} (hc : c ≠ 0) :
    f.IsModulusSupport (c • K) ↔ f.IsModulusSupport K := by
  simp only [isModulusSupport_def]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨x₀, ⟨y₀, hy₀, rfl⟩, hmax⟩
    refine ⟨y₀, hy₀, fun y hy ↦ ?_⟩
    have h := hmax (smul_mem_smul_set hy)
    simp only [mem_ofPred_eq, map_smul, smul_eq_mul, norm_mul] at h
    exact le_of_mul_le_mul_left h (norm_pos_iff.mpr hc)
  · rintro ⟨y₀, hy₀, hmax⟩
    refine ⟨c • y₀, smul_mem_smul_set hy₀, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    simp only [mem_ofPred_eq, map_smul, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hmax hy) (norm_nonneg c)

/-- Invariance of `StrongDual.modulusSupportSet` under nonzero scalar dilation of `K`. -/
theorem modulusSupportSet_smul {K : Set E} {c : 𝕜} (hc : c ≠ 0) :
    modulusSupportSet 𝕜 (c • K) = modulusSupportSet 𝕜 K := by
  ext f
  simp only [mem_modulusSupportSet_iff]
  exact isModulusSupport_smul_set_iff hc

/-- Nonzero scalar multiplication fixes `StrongDual.modulusSupportSet 𝕜 K`. -/
theorem smul_modulusSupportSet {K : Set E} {c : 𝕜} (hc : c ≠ 0) :
    c • modulusSupportSet 𝕜 K = modulusSupportSet 𝕜 K := by
  ext f
  rw [mem_smul_set_iff_inv_smul_mem₀ hc, mem_modulusSupportSet_iff,
    isModulusSupport_smul_iff (inv_ne_zero hc), mem_modulusSupportSet_iff]

/-- Invariance of `StrongDual.IsModulusSupport` under continuous linear equivalences via
preimage. -/
theorem isModulusSupport_comp_continuousLinearEquiv {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] (e : F ≃L[𝕜] E) (f : StrongDual 𝕜 E) (K : Set E) :
    IsModulusSupport (f.comp e.toContinuousLinearMap) (e ⁻¹' K) ↔ f.IsModulusSupport K := by
  have hne : f.comp e.toContinuousLinearMap ≠ 0 ↔ f ≠ 0 := by
    constructor
    · intro h hf
      apply h
      rw [hf, ContinuousLinearMap.zero_comp]
    · intro hf h
      apply hf
      ext y
      have hy := DFunLike.congr_fun h (e.symm y)
      simpa using hy
  rw [isModulusSupport_def, isModulusSupport_def, hne]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨y₀, hy₀, hmax⟩
    refine ⟨e y₀, hy₀, fun x hx ↦ ?_⟩
    simpa [mem_ofPred_eq] using hmax (show e.symm x ∈ e ⁻¹' K by simpa using hx)
  · rintro ⟨x₀, hx₀, hmax⟩
    refine ⟨e.symm x₀, by simpa using hx₀, fun y hy ↦ ?_⟩
    simpa [mem_ofPred_eq] using hmax hy

/-- Invariance of `StrongDual.IsModulusSupport` under continuous linear equivalences via direct
image. -/
theorem isModulusSupport_image_continuousLinearEquiv {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] (e : F ≃L[𝕜] E) (f : StrongDual 𝕜 E) (K : Set F) :
    f.IsModulusSupport (e '' K) ↔ IsModulusSupport (f.comp e.toContinuousLinearMap) K := by
  have hpre : e ⁻¹' (e '' K) = K := e.toEquiv.preimage_image K
  simpa [hpre] using (isModulusSupport_comp_continuousLinearEquiv e f (e '' K)).symm

/-! ### Parallelogram perturbation criterion and boundary localization -/

/-- If `x ↦ ‖f x‖` attains its maximum on `K` at `x₀` and both `x₀ + y` and `x₀ - y` belong to
`K`, then `f y = 0`. -/
theorem apply_eq_zero_of_isMaxOn_norm_of_mem_add_sub {f : StrongDual 𝕜 E} {K : Set E}
    {x₀ y : E} (hmax : IsMaxOn (fun x ↦ ‖f x‖) K x₀) (hadd : x₀ + y ∈ K) (hsub : x₀ - y ∈ K) :
    f y = 0 := by
  have h1 : ‖f x₀ + f y‖ ≤ ‖f x₀‖ := by simpa [map_add] using hmax hadd
  have h2 : ‖f x₀ - f y‖ ≤ ‖f x₀‖ := by simpa [map_sub] using hmax hsub
  exact RCLike.eq_zero_of_norm_add_le_of_norm_sub_le h1 h2

/-- A nonzero continuous linear functional cannot attain its maximum modulus on `K` at an
interior point of `K`. -/
theorem not_mem_interior_of_isMaxOn_norm {f : StrongDual 𝕜 E} {K : Set E} {x₀ : E}
    (hf : f ≠ 0) (hmax : IsMaxOn (fun x ↦ ‖f x‖) K x₀) :
    x₀ ∉ interior K := by
  intro hint
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  suffices f = 0 from hf this
  ext y
  set t : ℝ := ε / (2 * (‖y‖ + 1))
  have htpos : 0 < t := by positivity
  have hty : t * ‖y‖ < ε := by
    dsimp only [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg y]
  have htadd : x₀ + (t : 𝕜) • y ∈ K := hball <| by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, norm_ofReal, abs_of_pos htpos]
    exact hty
  have htsub : x₀ - (t : 𝕜) • y ∈ K := hball <| by
    rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, norm_smul, norm_ofReal,
      abs_of_pos htpos]
    exact hty
  have hzero : f ((t : 𝕜) • y) = 0 :=
    apply_eq_zero_of_isMaxOn_norm_of_mem_add_sub hmax htadd htsub
  rw [map_smul, smul_eq_mul, mul_eq_zero] at hzero
  simpa using hzero.resolve_left (ofReal_ne_zero.mpr htpos.ne')

/-- A modulus support functional cannot attain its maximum modulus on `K` at an interior point of
`K`. -/
theorem not_mem_interior_of_isModulusSupport {f : StrongDual 𝕜 E} {K : Set E} {x₀ : E}
    (hf : f.IsModulusSupport K) (hmax : IsMaxOn (fun x ↦ ‖f x‖) K x₀) :
    x₀ ∉ interior K :=
  not_mem_interior_of_isMaxOn_norm hf.1 hmax

/-- Every point of `K` where a nonzero continuous linear functional attains its maximum modulus
lies on the boundary `frontier K`. -/
theorem mem_frontier_of_isMaxOn_norm {f : StrongDual 𝕜 E} {K : Set E} {x₀ : E}
    (hf : f ≠ 0) (hx₀ : x₀ ∈ K) (hmax : IsMaxOn (fun x ↦ ‖f x‖) K x₀) :
    x₀ ∈ frontier K :=
  ⟨subset_closure hx₀, not_mem_interior_of_isMaxOn_norm hf hmax⟩

/-- Every point of `K` where a modulus support functional attains its maximum modulus lies on the
boundary `frontier K`. -/
theorem mem_frontier_of_isModulusSupport {f : StrongDual 𝕜 E} {K : Set E} {x₀ : E}
    (hf : f.IsModulusSupport K) (hx₀ : x₀ ∈ K) (hmax : IsMaxOn (fun x ↦ ‖f x‖) K x₀) :
    x₀ ∈ frontier K :=
  mem_frontier_of_isMaxOn_norm hf.1 hx₀ hmax

end Basic

/-! ### Comparison with Bishop--Phelps real-part support functionals -/

section BishopPhelpsComparison

/-- Over `ℝ`, if `K` is symmetric (`∀ x ∈ K, -x ∈ K`), then maximizing `x ↦ RCLike.re (f x)` on
`K` implies maximizing `x ↦ ‖f x‖` on `K`. -/
theorem isMaxOn_norm_of_isMaxOn_re_of_symmetric {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hsym : ∀ x ∈ K, -x ∈ K) {f : StrongDual ℝ E} {x₀ : E}
    (hmax : IsMaxOn (fun x ↦ RCLike.re (f x)) K x₀) : IsMaxOn (fun x ↦ ‖f x‖) K x₀ := by
  intro x hx
  have hpos : f x ≤ f x₀ := by simpa using hmax hx
  have hneg : -f x ≤ f x₀ := by simpa using hmax (hsym x hx)
  exact (abs_le.mpr ⟨by linarith, hpos⟩).trans (le_abs_self _)

/-- Over `RCLike 𝕜`, if `K` is circled (`∀ c : 𝕜, ‖c‖ = 1 → ∀ x ∈ K, c • x ∈ K`), then maximizing
`x ↦ RCLike.re (f x)` on `K` implies maximizing `x ↦ ‖f x‖` on `K`. -/
theorem isMaxOn_norm_of_isMaxOn_re_of_circled {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {K : Set E}
    (hcirc : ∀ c : 𝕜, ‖c‖ = 1 → ∀ x ∈ K, c • x ∈ K) {f : StrongDual 𝕜 E} {x₀ : E}
    (hmax : IsMaxOn (fun x ↦ RCLike.re (f x)) K x₀) : IsMaxOn (fun x ↦ ‖f x‖) K x₀ := by
  intro x hx
  obtain ⟨c, hc, hcx⟩ := exists_norm_eq_mul_self (f x)
  have hle : RCLike.re (f (c • x)) ≤ RCLike.re (f x₀) := hmax (hcirc c hc x hx)
  rw [map_smul, smul_eq_mul, ← hcx, ofReal_re] at hle
  exact hle.trans (RCLike.re_le_norm (f x₀))

/-- On a circled set `K`, if `x₀ ∈ K` maximizes `x ↦ RCLike.re (f x)` on `K`, then
`RCLike.re (f x₀) = ‖f x₀‖` and `f x₀ = (‖f x₀‖ : 𝕜)`. -/
theorem re_apply_eq_norm_of_isMaxOn_re_of_circled {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {K : Set E}
    (hcirc : ∀ c : 𝕜, ‖c‖ = 1 → ∀ x ∈ K, c • x ∈ K) {f : StrongDual 𝕜 E} {x₀ : E}
    (hx₀ : x₀ ∈ K) (hmax : IsMaxOn (fun x ↦ RCLike.re (f x)) K x₀) :
    RCLike.re (f x₀) = ‖f x₀‖ ∧ f x₀ = (‖f x₀‖ : 𝕜) := by
  have hnorm : ‖f x₀‖ ≤ RCLike.re (f x₀) := by
    obtain ⟨c, hc, hcx⟩ := exists_norm_eq_mul_self (f x₀)
    have hle : RCLike.re (f (c • x₀)) ≤ RCLike.re (f x₀) := hmax (hcirc c hc x₀ hx₀)
    simpa [map_smul, smul_eq_mul, ← hcx] using hle
  have hre : RCLike.re (f x₀) = ‖f x₀‖ := le_antisymm (RCLike.re_le_norm _) hnorm
  refine ⟨hre, ?_⟩
  have hsq : RCLike.re (f x₀) ^ 2 + RCLike.im (f x₀) ^ 2 = ‖f x₀‖ ^ 2 := by
    simpa [RCLike.normSq_apply, sq] using RCLike.normSq_eq_def' (f x₀)
  have him : RCLike.im (f x₀) = 0 := by
    rw [hre] at hsq
    nlinarith
  apply RCLike.ext <;> simp [hre, him]

/-- **Bishop--Phelps density for modulus support functionals on circled sets.** Let `K` be a
nonempty bounded complete real-convex circled subset of a nontrivial normed space `E` over `𝕜`.
Then `StrongDual.modulusSupportSet 𝕜 K` is norm dense in `StrongDual 𝕜 E`. -/
theorem dense_modulusSupportSet_of_circled {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [Nontrivial E] {K : Set E}
    (hconv : Convex ℝ K) (hK : IsComplete K) (hb : Bornology.IsBounded K)
    (hcirc : ∀ c : 𝕜, ‖c‖ = 1 → ∀ x ∈ K, c • x ∈ K) (hne : K.Nonempty) :
    Dense (modulusSupportSet 𝕜 K) := by
  refine (hconv.dense_setOf_ne_zero_isMaxOn_re (𝕜 := 𝕜) hK hb hne).mono ?_
  rintro f ⟨hf, x₀, hx₀, hmax⟩
  exact ⟨hf, x₀, hx₀, isMaxOn_norm_of_isMaxOn_re_of_circled hcirc hmax⟩

/-- **Real Bishop--Phelps density for modulus support functionals on symmetric sets.** Let `K` be a
nonempty bounded complete convex symmetric subset of a nontrivial real normed space `E`. Then
`StrongDual.modulusSupportSet ℝ K` is norm dense in `StrongDual ℝ E`. -/
theorem dense_modulusSupportSet_real_of_symmetric {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {K : Set E} (hconv : Convex ℝ K) (hK : IsComplete K)
    (hb : Bornology.IsBounded K) (hsym : ∀ x ∈ K, -x ∈ K) (hne : K.Nonempty) :
    Dense (modulusSupportSet ℝ K) := by
  refine dense_modulusSupportSet_of_circled hconv hK hb ?_ hne
  intro c hc x hx
  rw [Real.norm_eq_abs, abs_eq zero_le_one] at hc
  rcases hc with rfl | rfl
  · simpa using hx
  · simpa using hsym x hx

end BishopPhelpsComparison

/-! ### Concrete examples and open-set obstructions -/

section Examples

/-- On the closed unit ball `Metric.closedBall (0 : 𝕜) 1` of the one-dimensional space `𝕜`, every
nonzero continuous linear functional is a modulus support functional. -/
theorem modulusSupportSet_closedBall_self (𝕜 : Type*) [RCLike 𝕜] :
    modulusSupportSet 𝕜 (Metric.closedBall (0 : 𝕜) 1) = {f : StrongDual 𝕜 𝕜 | f ≠ 0} := by
  ext f
  simp only [mem_modulusSupportSet_iff, isModulusSupport_def, mem_ofPred_eq]
  refine ⟨fun h ↦ h.1, fun hf ↦ ⟨hf, 1, by simp, fun x hx ↦ ?_⟩⟩
  rw [mem_closedBall_zero_iff] at hx
  have hfx : f x = x * f 1 := by
    calc
      f x = f (x • (1 : 𝕜)) := by simp
      _ = x * f 1 := by rw [map_smul, smul_eq_mul]
  change ‖f x‖ ≤ ‖f 1‖
  rw [hfx, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg (f 1)) hx

/-- The closed unit ball `Metric.closedBall (0 : 𝕜) 1` admits at least one modulus support
functional. -/
theorem modulusSupportSet_closedBall_self_nonempty (𝕜 : Type*) [RCLike 𝕜] :
    (modulusSupportSet 𝕜 (Metric.closedBall (0 : 𝕜) 1)).Nonempty := by
  rw [modulusSupportSet_closedBall_self]
  refine ⟨ContinuousLinearMap.id 𝕜 𝕜, fun h ↦ ?_⟩
  have h1 := DFunLike.congr_fun h 1
  simp at h1

end Examples

end StrongDual

section OpenObstruction

/-- No open subset `U : Set E` of a seminormed space admits any modulus support functional. -/
theorem IsOpen.modulusSupportSet_eq_empty {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {U : Set E} (hU : IsOpen U) :
    StrongDual.modulusSupportSet 𝕜 U = ∅ := by
  ext f
  simp only [StrongDual.mem_modulusSupportSet_iff, mem_empty_iff_false, iff_false]
  intro hf
  have ⟨_, _, hx₀, hmax⟩ := hf
  exact StrongDual.not_mem_interior_of_isModulusSupport hf hmax (hU.interior_eq.symm ▸ hx₀)

namespace StrongDual

/-- Every open ball `Metric.ball (0 : E) r` has no modulus support functionals. -/
theorem modulusSupportSet_ball {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (r : ℝ) :
    modulusSupportSet 𝕜 (Metric.ball (0 : E) r) = ∅ :=
  isOpen_ball.modulusSupportSet_eq_empty

/-- On an open ball `Metric.ball (0 : E) r`, `StrongDual.modulusSupportSet` is never dense in
`StrongDual 𝕜 E`, illustrating the necessity of completeness in Bishop--Phelps density. -/
theorem not_dense_modulusSupportSet_ball {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (r : ℝ) :
    ¬ Dense (modulusSupportSet 𝕜 (Metric.ball (0 : E) r)) := by
  rw [modulusSupportSet_ball, dense_iff_closure_eq, closure_empty]
  intro h
  exact (Set.ext_iff.mp h 0).mpr trivial

end StrongDual

end OpenObstruction
