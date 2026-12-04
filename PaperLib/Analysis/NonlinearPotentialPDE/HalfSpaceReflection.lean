/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
public import TauCeti.Topology.Algebra.Module.Trace
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.Trace.OpNorm
import TauCeti.Topology.MetricSpace.Holder

/-!
# Half-Space Weak Derivatives and Odd Reflection into `W^{2,2}`

This file provides the reflection and weak-derivative infrastructure needed for flat-boundary
`C^{2,α}` Schauder estimates on the upper half-space `{x : ℝ^{n+1} | 0 < x 0}`:

1. **Half-space geometry**: `upperHalfSpace`, `closedUpperHalfSpace`, `boundaryHyperplane`,
   the reflection isometry `reflCoord0`, and the slab volume bound `volume_slab_le`.
2. **Piecewise-`C¹` weak derivatives across `{x 0 = 0}`**: using an even smooth radial bump
   cutoff around `{x 0 = 0}` and reflection symmetry,
   `hasWeakFDerivOn_of_continuous_piecewise_hasFDerivAt` proves that a continuous function on an
   open set `U` which is `C¹` off `{x 0 = 0}` with bounded continuous derivative on each side has
   that derivative as its weak Fréchet derivative on `U`.
3. **Odd reflection into `W^{2,2}`**: at any boundary point `z ∈ {x 0 = 0} ∩ closedBall 0 R`,
   for a half-space `C²` solution vanishing on `{x 0 = 0}`, subtracting `½ tr(H z) (x 0)²` makes
   the odd reflection belong to `W^{2,2}(B_{2R}(z))` with weak Hessian `oddReflHess` continuous
   at `z` and trace controlled by `[tr H]_α ‖x - z‖^α`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open TauCeti
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

section HalfSpaceGeometry

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- The open upper half-space `{x | 0 < x 0}` in `ℝ^{n+1}`. -/
@[expose] def upperHalfSpace (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | 0 < x 0}

/-- The closed upper half-space `{x | 0 ≤ x 0}` in `ℝ^{n+1}`. -/
@[expose] def closedUpperHalfSpace (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | 0 ≤ x 0}

/-- The boundary hyperplane `{x | x 0 = 0}` in `ℝ^{n+1}`. -/
@[expose] def boundaryHyperplane (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | x 0 = 0}

/-- The coordinate reflection flipping the `0`-th coordinate of `ℝ^{n+1}`. -/
def reflCoord0 (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  { toFun := fun x => WithLp.toLp 2 (fun i => if i = 0 then -x 0 else x i)
    map_add' := fun x y => by
      ext i
      by_cases hi : i = 0 <;> simp [hi]
      ring
    map_smul' := fun c x => by
      ext i
      by_cases hi : i = 0 <;> simp [hi]
    invFun := fun x => WithLp.toLp 2 (fun i => if i = 0 then -x 0 else x i)
    left_inv := fun x => by
      ext i
      by_cases hi : i = 0 <;> simp [hi]
    right_inv := fun x => by
      ext i
      by_cases hi : i = 0 <;> simp [hi]
    norm_map' := fun x => by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = 0 <;> simp [hi] }

@[simp]
theorem reflCoord0_apply_zero (x : E) : reflCoord0 n x 0 = -x 0 := by
  simp [reflCoord0]

@[simp]
theorem reflCoord0_apply_ne (x : E) {i : Fin (n + 1)} (hi : i ≠ 0) :
    reflCoord0 n x i = x i := by
  simp [reflCoord0, hi]

@[simp]
theorem reflCoord0_symm : (reflCoord0 n).symm = reflCoord0 n := by
  ext x i
  rfl

@[simp]
theorem reflCoord0_reflCoord0 (x : E) : reflCoord0 n (reflCoord0 n x) = x :=
  (reflCoord0 n).left_inv x

theorem reflCoord0_eq_self_of_mem_boundaryHyperplane {x : E} (hx : x 0 = 0) :
    reflCoord0 n x = x := by
  ext i
  by_cases hi : i = 0
  · subst hi; simp [hx]
  · simp [hi]

@[simp]
theorem reflCoord0_single_zero :
    reflCoord0 n (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) =
      -EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) := by
  ext i
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi]

@[simp]
theorem reflCoord0_single_ne {i : Fin (n + 1)} (hi : i ≠ 0) :
    reflCoord0 n (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single i (1 : ℝ) := by
  ext j
  by_cases hj : j = 0
  · subst hj; simp [hi.symm]
  · simp [hj]

theorem reflCoord0_inner (x y : E) :
    ⟪reflCoord0 n x, reflCoord0 n y⟫_ℝ = ⟪x, y⟫_ℝ :=
  (reflCoord0 n).inner_map_map x y

theorem reflCoord0_selfAdjoint (x y : E) :
    ⟪reflCoord0 n x, y⟫_ℝ = ⟪x, reflCoord0 n y⟫_ℝ := by
  simpa using reflCoord0_inner x (reflCoord0 n y)

/-- Orthogonal projection onto the boundary hyperplane `{x 0 = 0}`. -/
def projHyperplane (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i => if i = 0 then 0 else x i)
      map_add' := fun x y => by
        ext i
        by_cases hi : i = 0 <;> simp [hi]
      map_smul' := fun c x => by
        ext i
        by_cases hi : i = 0 <;> simp [hi] }

@[simp]
theorem projHyperplane_apply_zero (x : E) : projHyperplane n x 0 = 0 := by
  simp [projHyperplane]

@[simp]
theorem projHyperplane_apply_ne (x : E) {i : Fin (n + 1)} (hi : i ≠ 0) :
    projHyperplane n x i = x i := by
  simp [projHyperplane, hi]

@[simp]
theorem projHyperplane_reflCoord0 (x : E) :
    projHyperplane n (reflCoord0 n x) = projHyperplane n x := by
  ext i
  by_cases hi : i = 0 <;> simp [hi]

theorem norm_sub_projHyperplane (x : E) : ‖x - projHyperplane n x‖ = |x 0| := by
  have h : x - projHyperplane n x = x 0 • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) := by
    ext i
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi]
  rw [h, norm_smul, Real.norm_eq_abs]
  simp

theorem norm_projHyperplane_le (x : E) : ‖projHyperplane n x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  by_cases hi : i = 0
  · subst hi; simp [sq_nonneg]
  · simp [hi]

theorem isOpen_upperHalfSpace : IsOpen (upperHalfSpace n) :=
  isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous

theorem isClosed_closedUpperHalfSpace : IsClosed (closedUpperHalfSpace n) :=
  isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous

theorem isClosed_boundaryHyperplane : IsClosed (boundaryHyperplane n) :=
  isClosed_eq (EuclideanSpace.proj (0 : Fin (n + 1))).continuous continuous_const

/-- The thin slab `{x | |x 0| ≤ r ∧ ∀ i, |x i| ≤ R}` has Lebesgue measure at most
`(2 * r) * (2 * R)^n`. -/
theorem volume_slab_le {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) :
    volume ({x : E | |x 0| ≤ r ∧ ∀ i, |x i| ≤ R}) ≤
      ENNReal.ofReal ((2 * r) * (2 * R) ^ n) := by
  let a : Fin (n + 1) → ℝ := fun i => if i = 0 then -r else -R
  let b : Fin (n + 1) → ℝ := fun i => if i = 0 then r else R
  have hsub : {x : E | |x 0| ≤ r ∧ ∀ i, |x i| ≤ R} ⊆
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm ⁻¹' Set.Icc a b := by
    intro x ⟨hx0, hxi⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi : i = 0
      · subst hi; simpa [a] using (abs_le.1 hx0).1
      · simpa [a, hi] using (abs_le.1 (hxi i)).1
    · by_cases hi : i = 0
      · subst hi; simpa [b] using (abs_le.1 hx0).2
      · simpa [b, hi] using (abs_le.1 (hxi i)).2
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))
  calc volume ({x : E | |x 0| ≤ r ∧ ∀ i, |x i| ≤ R})
      ≤ volume ((MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm ⁻¹' Set.Icc a b) :=
        measure_mono hsub
    _ = volume (Set.Icc a b) := hmp.measure_preimage measurableSet_Icc.nullMeasurableSet
    _ = ∏ i : Fin (n + 1), ENNReal.ofReal (b i - a i) := by
        rw [← Set.pi_univ_Icc, volume_pi_pi]
        simp [Real.volume_Icc]
    _ = ENNReal.ofReal (2 * r) * ∏ _i : Fin n, ENNReal.ofReal (2 * R) := by
        rw [Fin.prod_univ_succ]
        simp only [a, b, ↓reduceIte, Fin.succ_ne_zero, sub_neg_eq_add, two_mul]
    _ = ENNReal.ofReal ((2 * r) * (2 * R) ^ n) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]

/-- The boundary hyperplane `{x 0 = 0}` has Lebesgue measure zero. -/
theorem volume_boundaryHyperplane_eq_zero : volume (boundaryHyperplane n) = 0 := by
  have hcov : boundaryHyperplane n ⊆
      ⋃ m : ℕ, {x : E | |x 0| ≤ 0 ∧ ∀ i, |x i| ≤ (m : ℝ)} := by
    intro x hx
    obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
    refine mem_iUnion.2 ⟨m, by simp [boundaryHyperplane] at hx; simp [hx], fun i => ?_⟩
    exact (PiLp.norm_apply_le x i).trans hm
  refine measure_mono_null hcov (measure_iUnion_null fun m => ?_)
  have hle := volume_slab_le (n := n) le_rfl (Nat.cast_nonneg m)
  simp only [mul_zero, zero_mul, ENNReal.ofReal_zero] at hle
  exact le_antisymm hle bot_le

end HalfSpaceGeometry

section PiecewiseWeakDeriv

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- The fixed radial bump on `ℝ` with `rIn = 1`, `rOut = 2`. -/
private def unitBump : ContDiffBump (0 : ℝ) :=
  { rIn := 1, rOut := 2, rIn_pos := zero_lt_one, rIn_lt_rOut := one_lt_two }

/-- A smooth even function `η : ℝ → ℝ` vanishing on `[-1, 1]` and equal to `1` outside
`(-2, 2)`. -/
private def evenHyperplaneCutoff : ℝ → ℝ :=
  fun t => 1 - unitBump t

private theorem contDiff_evenHyperplaneCutoff : ContDiff ℝ ∞ evenHyperplaneCutoff :=
  contDiff_const.sub unitBump.contDiff

private theorem evenHyperplaneCutoff_neg (t : ℝ) :
    evenHyperplaneCutoff (-t) = evenHyperplaneCutoff t := by
  unfold evenHyperplaneCutoff
  rw [unitBump.neg t]

private theorem deriv_evenHyperplaneCutoff_neg (t : ℝ) :
    deriv evenHyperplaneCutoff (-t) = -deriv evenHyperplaneCutoff t := by
  have h1 : HasDerivAt (fun s => evenHyperplaneCutoff (-s))
      (deriv evenHyperplaneCutoff (-t) * (-1)) t := by
    have hd := (contDiff_evenHyperplaneCutoff.differentiable (by simp) (-t)).hasDerivAt
    exact hd.comp t (hasDerivAt_neg t)
  have h2 : (fun s => evenHyperplaneCutoff (-s)) = evenHyperplaneCutoff :=
    funext evenHyperplaneCutoff_neg
  rw [h2] at h1
  have h3 := h1.deriv
  linarith

private theorem evenHyperplaneCutoff_zero_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) :
    evenHyperplaneCutoff t = 0 := by
  unfold evenHyperplaneCutoff
  have hmem : t ∈ closedBall (0 : ℝ) unitBump.rIn := by
    simpa [unitBump, Real.dist_eq] using ht
  rw [unitBump.one_of_mem_closedBall hmem, sub_self]

private theorem evenHyperplaneCutoff_one_of_two_le_abs {t : ℝ} (ht : 2 ≤ |t|) :
    evenHyperplaneCutoff t = 1 := by
  unfold evenHyperplaneCutoff
  have hle : unitBump.rOut ≤ dist t (0 : ℝ) := by
    simpa [unitBump, Real.dist_eq] using ht
  rw [unitBump.zero_of_le_dist hle, sub_zero]

private theorem evenHyperplaneCutoff_mem_Icc (t : ℝ) :
    evenHyperplaneCutoff t ∈ Icc (0 : ℝ) 1 := by
  unfold evenHyperplaneCutoff
  have h0 : 0 ≤ unitBump t := unitBump.nonneg
  have h1 : unitBump t ≤ 1 := unitBump.le_one
  exact ⟨by linarith, by linarith⟩

private theorem deriv_evenHyperplaneCutoff_zero_of_two_lt_abs {t : ℝ} (ht : 2 < |t|) :
    deriv evenHyperplaneCutoff t = 0 := by
  have hEq : evenHyperplaneCutoff =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    have hopen : IsOpen {s : ℝ | 2 < |s|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [hopen.mem_nhds ht] with s hs
    exact evenHyperplaneCutoff_one_of_two_le_abs hs.le
  rw [hEq.deriv_eq, deriv_const]

private theorem exists_bound_deriv_evenHyperplaneCutoff :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv evenHyperplaneCutoff t| ≤ M := by
  have hc : Continuous (deriv evenHyperplaneCutoff) :=
    contDiff_evenHyperplaneCutoff.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : ℝ) 2).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : |t| ≤ 2
  · have hmem : t ∈ closedBall (0 : ℝ) 2 := by simpa [Real.dist_eq] using ht
    exact le_trans (by simpa [Real.norm_eq_abs] using hM t hmem) (le_max_left _ _)
  · rw [deriv_evenHyperplaneCutoff_zero_of_two_lt_abs (not_le.1 ht), abs_zero]
    exact le_max_right _ _

/-- **Weak derivative across a hyperplane.** Let `U ⊆ ℝ^{n+1}` be open, `f : E → F` continuous
on `U`, and `Df : E → (E →L[ℝ] F)` bounded on compact subsets of `U`, continuous on
`U \ {x 0 = 0}`, and equal to the classical Fréchet derivative of `f` on `U \ {x 0 = 0}`. Then
`Df` is the weak Fréchet derivative of `f` on `U`. -/
theorem hasWeakFDerivOn_of_continuous_piecewise_hasFDerivAt [CompleteSpace F]
    {U : Opens E} {f : E → F} {Df : E → E →L[ℝ] F}
    (hf : ContinuousOn f U)
    (hDf_cont : ContinuousOn Df ((U : Set E) \ boundaryHyperplane n))
    (hDf_bdd : ∀ K ⊆ (U : Set E), IsCompact K → ∃ M : ℝ, ∀ x ∈ K, ‖Df x‖ ≤ M)
    (hdiff : ∀ x ∈ (U : Set E), x 0 ≠ 0 → HasFDerivAt f (Df x) x) :
    HasWeakFDerivOn volume U f Df := by
  rw [hasWeakFDerivOn_iff]
  intro v
  have hU_open : IsOpen (U : Set E) := U.isOpen
  have hU'_open : IsOpen ((U : Set E) \ boundaryHyperplane n) :=
    hU_open.sdiff isClosed_boundaryHyperplane
  let U' : Opens E := ⟨(U : Set E) \ boundaryHyperplane n, hU'_open⟩
  have hf_loc : LocallyIntegrableOn f U volume :=
    hf.locallyIntegrableOn hU_open.measurableSet
  have hDf_meas : AEStronglyMeasurable (fun x => Df x v) (volume.restrict U) := by
    have hmeas_U' : AEStronglyMeasurable (fun x => Df x v) (volume.restrict U') :=
      ((ContinuousLinearMap.apply ℝ F v).continuous.comp_continuousOn
        hDf_cont).aestronglyMeasurable hU'_open.measurableSet
    have hEq : volume.restrict (U : Set E) = volume.restrict (U' : Set E) := by
      refine Measure.restrict_congr_set ?_
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun x hx => by
        by_contra h; exact hx.2 ⟨hx.1, h⟩) volume_boundaryHyperplane_eq_zero,
        measure_mono_null (fun x hx => absurd hx.1.1 hx.2) volume_boundaryHyperplane_eq_zero⟩
    rwa [hEq]
  have hDf_loc : LocallyIntegrableOn (fun x => Df x v) U volume := by
    intro x hx
    obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hU_open.mem_nhds hx)
    obtain ⟨M, hM⟩ := hDf_bdd _ hsub (isCompact_closedBall x r)
    refine ⟨closedBall x r, nhdsWithin_le_nhds (closedBall_mem_nhds x hr), ?_⟩
    refine Integrable.mono'
      (integrableOn_const (C := M * ‖v‖) measure_closedBall_lt_top.ne) ?_ ?_
    · exact hDf_meas.mono_measure (Measure.restrict_mono hsub le_rfl)
    · filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
      exact (Df y).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (hM y hy) (norm_nonneg v))
  rw [hasWeakLineDerivOn_iff hf_loc hDf_loc]
  intro φ0 hφ0_cd hφ0_supp hφ0_sub
  let φ : 𝓓(U, ℝ) := ⟨φ0, hφ0_cd, hφ0_supp, hφ0_sub⟩
  -- Build a globally continuous compactly supported extension `g` of `φ • f`.
  let g : E → F := fun x => (φ : E → ℝ) x • f x
  have hg_eq : ∀ x, (φ : E → ℝ) x • f x = g x := fun _ => rfl
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ (U : Set E)
    · exact (φ.contDiff.continuous.continuousAt).smul (hf.continuousAt (hU_open.mem_nhds hx))
    · have hnot : x ∉ tsupport (φ : E → ℝ) := fun h => hx (φ.tsupport_subset h)
      have hEq : g =ᶠ[𝓝 x] fun _ => (0 : F) := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
        simp [g, image_eq_zero_of_notMem_tsupport hy]
      exact continuousAt_const.congr hEq.symm
  have hg_supp : HasCompactSupport g := φ.hasCompactSupport.smul_right
  have hg_unif : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  -- Bound the support of `φ` in a cube of half-side `R ≥ 1`.
  obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : E)
  set R : ℝ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR_supp : tsupport (φ : E → ℝ) ⊆ closedBall (0 : E) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨Mη, hMη0, hMη⟩ := exists_bound_deriv_evenHyperplaneCutoff
  -- Weak derivative on `U' = U \ {x 0 = 0}` where `f` is classically differentiable.
  have hweak' : HasWeakLineDerivOn volume U' f (fun x => Df x v) v :=
    hasWeakLineDerivOn_of_hasLineDerivAt
      (hf_loc.mono_set Set.sdiff_subset) (hDf_loc.mono_set Set.sdiff_subset)
      fun x hx => (hdiff x hx.1 hx.2).hasLineDerivAt v
  -- Test `hweak'` against `ψ_k(x) = η(x 0 / ε_k) * φ(x)` with `ε_k = 1 / (k + 1)`.
  let ε : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
  have hε_pos (k : ℕ) : 0 < ε k := by positivity
  have hε_le (k : ℕ) : ε k ≤ 1 := by
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  let χ : ℕ → E → ℝ := fun k x => evenHyperplaneCutoff (x 0 / ε k)
  let I_left : ℕ → F := fun k => ∫ x, (χ k x * lineDeriv ℝ (φ : E → ℝ) x v) • f x
  let I_mid : ℕ → F := fun k =>
    ∫ x, ((v 0 / ε k) * deriv evenHyperplaneCutoff (x 0 / ε k)) • g x
  let I_right : ℕ → F := fun k => -∫ x, (χ k x * (φ : E → ℝ) x) • Df x v
  -- Integration-by-parts identity for each `k`: `I_left k + I_mid k = I_right k`.
  have hstep (k : ℕ) : I_left k + I_mid k = I_right k := by
    have hχ_cd : ContDiff ℝ ∞ (χ k) :=
      contDiff_evenHyperplaneCutoff.comp
        (((EuclideanSpace.proj (0 : Fin (n + 1))).contDiff
          (𝕜 := ℝ) (n := ∞)).div_const (ε k))
    let ψfun : E → ℝ := fun x => χ k x * (φ : E → ℝ) x
    have hψ_cd : ContDiff ℝ ∞ ψfun := hχ_cd.mul φ.contDiff
    have hψ_supp : HasCompactSupport ψfun := φ.hasCompactSupport.mul_left
    have hψ_tsupp : tsupport ψfun ⊆ (U' : Set E) := by
      have hsub1 : tsupport ψfun ⊆ tsupport (φ : E → ℝ) := tsupport_mul_subset_right
      have hsub2 : tsupport ψfun ⊆ {x : E | ε k ≤ |x 0|} := by
        refine closure_minimal (fun x hx => ?_) (isClosed_le continuous_const
          (continuous_abs.comp (EuclideanSpace.proj (0 : Fin (n + 1))).continuous))
        by_contra hlt
        have hlt' : |x 0| < ε k := not_le.1 hlt
        have habs : |x 0 / ε k| ≤ 1 := by
          rw [abs_div, abs_of_pos (hε_pos k), div_le_one (hε_pos k)]
          exact hlt'.le
        apply hx
        simp [ψfun, χ, evenHyperplaneCutoff_zero_of_abs_le_one habs]
      intro x hx
      refine ⟨φ.tsupport_subset (hsub1 hx), ?_⟩
      intro hx0
      have hge : ε k ≤ |x 0| := hsub2 hx
      change x 0 = 0 at hx0
      rw [hx0, abs_zero] at hge
      linarith [hε_pos k]
    let ψ : 𝓓(U', ℝ) := ⟨ψfun, hψ_cd, hψ_supp, hψ_tsupp⟩
    have hibp := hweak'.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    -- Compute `lineDeriv ℝ ψfun x v` by the Fréchet product rule.
    have hψ_ld (x : E) :
        lineDeriv ℝ ψfun x v =
          χ k x * lineDeriv ℝ (φ : E → ℝ) x v +
            (v 0 / ε k) * deriv evenHyperplaneCutoff (x 0 / ε k) * (φ : E → ℝ) x := by
      let L : E →L[ℝ] ℝ := (ε k)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))
      have hlin : HasFDerivAt (fun y : E => y 0 / ε k) L x := by
        have hEq : (fun y : E => y 0 / ε k) = (L : E → ℝ) := by
          funext y; simp [L, div_eq_inv_mul]
        rw [hEq]
        exact L.hasFDerivAt
      have hd : HasDerivAt evenHyperplaneCutoff
          (deriv evenHyperplaneCutoff (x 0 / ε k)) (x 0 / ε k) :=
        (contDiff_evenHyperplaneCutoff.differentiable (by simp) (x 0 / ε k)).hasDerivAt
      have hχ_fd : HasFDerivAt (χ k) (deriv evenHyperplaneCutoff (x 0 / ε k) • L) x := by
        change HasFDerivAt (evenHyperplaneCutoff ∘ fun y : E => y 0 / ε k) _ x
        exact hd.comp_hasFDerivAt x hlin
      have hφ_fd : HasFDerivAt (φ : E → ℝ) (fderiv ℝ (φ : E → ℝ) x) x :=
        (φ.contDiff.differentiable (by simp) x).hasFDerivAt
      have hmul : HasLineDerivAt ℝ ψfun
          ((χ k x • fderiv ℝ (φ : E → ℝ) x +
            (φ : E → ℝ) x • (deriv evenHyperplaneCutoff (x 0 / ε k) • L)) v) x v :=
        (hχ_fd.mul hφ_fd).hasLineDerivAt v
      rw [hmul.lineDeriv]
      change χ k x * fderiv ℝ (φ : E → ℝ) x v +
          (φ : E → ℝ) x * (deriv evenHyperplaneCutoff (x 0 / ε k) * ((ε k)⁻¹ * v 0)) = _
      rw [← (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, div_eq_mul_inv]
      ring
    have hint1 :
        Integrable (fun x => (χ k x * lineDeriv ℝ (φ : E → ℝ) x v) • f x) volume := by
      have hbase := integrable_lineDeriv_smul_of_locallyIntegrableOn hf_loc φ v
      refine hbase.norm.mono' ?_ ?_
      · exact (hχ_cd.continuous.aestronglyMeasurable.smul hbase.aestronglyMeasurable).congr
          (ae_of_all _ fun x => by simp [smul_smul])
      · filter_upwards with x
        rw [mul_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (evenHyperplaneCutoff_mem_Icc _).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (evenHyperplaneCutoff_mem_Icc _).2
    have hint2 :
        Integrable (fun x => ((v 0 / ε k) * deriv evenHyperplaneCutoff (x 0 / ε k)) • g x)
          volume := by
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · exact (continuous_const.mul
          ((contDiff_evenHyperplaneCutoff.continuous_deriv (by simp)).comp
            (((EuclideanSpace.proj (0 : Fin (n + 1))).continuous).div_const (ε k)))).smul
          hg_cont
      · exact hg_supp.smul_left
    have hsplit : ∫ x, lineDeriv ℝ (ψ : E → ℝ) x v • f x = I_left k + I_mid k := by
      have hfun : (fun x => lineDeriv ℝ (ψ : E → ℝ) x v • f x) =
          fun x => (χ k x * lineDeriv ℝ (φ : E → ℝ) x v) • f x +
            ((v 0 / ε k) * deriv evenHyperplaneCutoff (x 0 / ε k)) • g x := by
        funext x
        change lineDeriv ℝ ψfun x v • f x = _
        rw [hψ_ld x, add_smul]
        congr 1
        rw [mul_smul, hg_eq x]
      rw [hfun, integral_add hint1 hint2]
    rw [← hsplit]
    exact hibp
  -- Step A: `I_left k → ∫ lineDeriv φ x v • f x` by dominated convergence.
  have hlim_left :
      Tendsto I_left atTop (𝓝 (∫ x, lineDeriv ℝ (φ : E → ℝ) x v • f x)) := by
    have hbase := integrable_lineDeriv_smul_of_locallyIntegrableOn hf_loc φ v
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖lineDeriv ℝ (φ : E → ℝ) x v • f x‖)
      (fun k => ?_) hbase.norm (fun k => ?_) ?_
    · have hχ_c : Continuous (χ k) :=
        contDiff_evenHyperplaneCutoff.continuous.comp
          (((EuclideanSpace.proj (0 : Fin (n + 1))).continuous).div_const (ε k))
      exact (hχ_c.aestronglyMeasurable.smul hbase.aestronglyMeasurable).congr
        (ae_of_all _ fun x => by simp [smul_smul])
    · filter_upwards with x
      rw [mul_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (evenHyperplaneCutoff_mem_Icc _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (evenHyperplaneCutoff_mem_Icc _).2
    · have hae : ∀ᵐ x : E ∂volume, x ∉ boundaryHyperplane n :=
        compl_mem_ae_iff.2 volume_boundaryHyperplane_eq_zero
      filter_upwards [hae] with x hx
      have hx0 : 0 < |x 0| := abs_pos.2 hx
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / |x 0|)
      filter_upwards [Filter.eventually_ge_atTop N] with k hk
      have hk1 : (2 : ℝ) / |x 0| < (k : ℝ) + 1 :=
        hN.trans_le (by exact_mod_cast (hk.trans (Nat.le_succ k)))
      have hge2 : 2 ≤ |x 0 / ε k| := by
        rw [abs_div, abs_of_pos (hε_pos k), div_inv_eq_mul]
        have := (div_lt_iff₀ hx0).1 hk1
        linarith
      simp [χ, evenHyperplaneCutoff_one_of_two_le_abs hge2]
  -- Step B: `I_right k → -∫ φ x • Df x v` by dominated convergence.
  have hlim_right : Tendsto I_right atTop (𝓝 (-∫ x, (φ : E → ℝ) x • Df x v)) := by
    have hbase := φ.integrable_smul hDf_loc
    refine Tendsto.neg ?_
    refine tendsto_integral_of_dominated_convergence (fun x => ‖(φ : E → ℝ) x • Df x v‖)
      (fun k => ?_) hbase.norm (fun k => ?_) ?_
    · have hχ_c : Continuous (χ k) :=
        contDiff_evenHyperplaneCutoff.continuous.comp
          (((EuclideanSpace.proj (0 : Fin (n + 1))).continuous).div_const (ε k))
      exact (hχ_c.aestronglyMeasurable.smul hbase.aestronglyMeasurable).congr
        (ae_of_all _ fun x => by simp [smul_smul])
    · filter_upwards with x
      rw [mul_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (evenHyperplaneCutoff_mem_Icc _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (evenHyperplaneCutoff_mem_Icc _).2
    · have hae : ∀ᵐ x : E ∂volume, x ∉ boundaryHyperplane n :=
        compl_mem_ae_iff.2 volume_boundaryHyperplane_eq_zero
      filter_upwards [hae] with x hx
      have hx0 : 0 < |x 0| := abs_pos.2 hx
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / |x 0|)
      filter_upwards [Filter.eventually_ge_atTop N] with k hk
      have hk1 : (2 : ℝ) / |x 0| < (k : ℝ) + 1 :=
        hN.trans_le (by exact_mod_cast (hk.trans (Nat.le_succ k)))
      have hge2 : 2 ≤ |x 0 / ε k| := by
        rw [abs_div, abs_of_pos (hε_pos k), div_inv_eq_mul]
        have := (div_lt_iff₀ hx0).1 hk1
        linarith
      simp [χ, evenHyperplaneCutoff_one_of_two_le_abs hge2]
  -- Step C: `I_mid k → 0` by oddness of `η'` and uniform continuity of `g`.
  have hlim_mid : Tendsto I_mid atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set Cvol : ℝ := |v 0| * Mη * (4 * (2 * (R + 2)) ^ n)
    have hCvol0 : 0 ≤ Cvol := by positivity
    set η_tol : ℝ := δ / (Cvol + 1)
    have hη_tol : 0 < η_tol := by positivity
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuous_iff.1 hg_unif η_tol hη_tol
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ρ)
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_zero_right]
    -- Show the integral of the reflected-constant term `g(projHyperplane x)` vanishes by oddness.
    let w : E → ℝ := fun x => (v 0 / ε k) * deriv evenHyperplaneCutoff (x 0 / ε k)
    have hw_odd (x : E) : w (reflCoord0 n x) = -w x := by
      simp only [w, reflCoord0_apply_zero, neg_div, deriv_evenHyperplaneCutoff_neg, mul_neg]
    have hproj_int : Integrable (fun x => w x • g (projHyperplane n x)) volume := by
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · exact (continuous_const.mul
          ((contDiff_evenHyperplaneCutoff.continuous_deriv (by simp)).comp
            (((EuclideanSpace.proj (0 : Fin (n + 1))).continuous).div_const (ε k)))).smul
          (hg_cont.comp (projHyperplane n).continuous)
      · refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : E) (R + 2)) fun x hx => ?_
        by_contra hnot
        apply hx
        have hgt : R + 2 < ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using hnot
        by_cases hx0 : |x 0| ≤ 2 * ε k
        · have hproj_gt : R < ‖projHyperplane n x‖ := by
            have htri := norm_sub_norm_le x (projHyperplane n x)
            rw [norm_sub_projHyperplane] at htri
            linarith [hε_le k]
          have hnot_supp : projHyperplane n x ∉ tsupport (φ : E → ℝ) := fun hmem =>
            (not_le.2 hproj_gt) (by simpa [mem_closedBall, dist_zero_right] using hR_supp hmem)
          have h0 : (φ : E → ℝ) (projHyperplane n x) = 0 :=
            image_eq_zero_of_notMem_tsupport hnot_supp
          simp [g, h0]
        · have hgt2 : 2 < |x 0 / ε k| := by
            rw [abs_div, abs_of_pos (hε_pos k), lt_div_iff₀ (hε_pos k)]
            exact not_le.1 hx0
          simp [w, deriv_evenHyperplaneCutoff_zero_of_two_lt_abs hgt2]
    have hzero : ∫ x, w x • g (projHyperplane n x) = 0 := by
      let e : E ≃ᵐ E := (reflCoord0 n).toHomeomorph.toMeasurableEquiv
      have hmp : MeasurePreserving e volume volume := (reflCoord0 n).measurePreserving
      have hcomp := hmp.integral_comp' (g := fun x => w x • g (projHyperplane n x))
      have hneg : (∫ x, w (e x) • g (projHyperplane n (e x))) =
          -∫ x, w x • g (projHyperplane n x) := by
        change (∫ x, w (reflCoord0 n x) • g (projHyperplane n (reflCoord0 n x))) = _
        simp only [hw_odd, projHyperplane_reflCoord0, neg_smul, integral_neg]
      have heq : (∫ x, w x • g (projHyperplane n x)) = -∫ x, w x • g (projHyperplane n x) :=
        hcomp.symm.trans hneg
      have h2 : (2 : ℝ) • ∫ x, w x • g (projHyperplane n x) = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.1 heq
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    have hg_int : Integrable (fun x => w x • g x) volume := by
      refine Continuous.integrable_of_hasCompactSupport ?_ hg_supp.smul_left
      exact (continuous_const.mul ((contDiff_evenHyperplaneCutoff.continuous_deriv (by simp)).comp
        (((EuclideanSpace.proj (0 : Fin (n + 1))).continuous).div_const (ε k)))).smul hg_cont
    have hdiff_eq : I_mid k = ∫ x, w x • (g x - g (projHyperplane n x)) := by
      change (∫ x, w x • g x) = _
      rw [← sub_zero (∫ x, w x • g x), ← hzero, ← integral_sub hg_int hproj_int]
      congr 1 with x
      rw [smul_sub]
    -- Estimate `‖w x • (g x - g (projHyperplane n x))‖` on the slab `S`.
    let S : Set E := {x : E | |x 0| ≤ 2 * ε k ∧ ∀ i, |x i| ≤ R + 2}
    have hS_meas : MeasurableSet S := by
      have hSeq : S = {x : E | |x 0| ≤ 2 * ε k} ∩ ⋂ i, {x : E | |x i| ≤ R + 2} := by
        ext x; simp [S]
      rw [hSeq]
      refine MeasurableSet.inter ?_ ?_
      · exact (isClosed_le (continuous_abs.comp (EuclideanSpace.proj (0 : Fin (n + 1))).continuous)
          continuous_const).measurableSet
      · exact MeasurableSet.iInter fun i =>
          (isClosed_le (continuous_abs.comp (EuclideanSpace.proj i).continuous)
            continuous_const).measurableSet
    have h2ε_lt : 2 * ε k < ρ := by
      have hk1 : 2 / ρ < (k : ℝ) + 1 :=
        hN.trans_le (by exact_mod_cast (hk.trans (Nat.le_succ k)))
      have hmul := (div_lt_iff₀ hρ_pos).1 hk1
      rw [show 2 * ε k = 2 / ((k : ℝ) + 1) by simp [ε, div_eq_mul_inv],
        div_lt_iff₀ (by positivity)]
      linarith
    have hpt (x : E) : ‖w x • (g x - g (projHyperplane n x))‖ ≤
        S.indicator (fun _ => (|v 0| / ε k * Mη) * η_tol) x := by
      by_cases hxS : x ∈ S
      · rw [indicator_of_mem hxS, norm_smul, Real.norm_eq_abs]
        have hw_le : |w x| ≤ |v 0| / ε k * Mη := by
          simp only [w, abs_mul, abs_div, abs_of_pos (hε_pos k)]
          exact mul_le_mul_of_nonneg_left (hMη _) (by positivity)
        have hdist : dist x (projHyperplane n x) < ρ := by
          rw [dist_eq_norm, norm_sub_projHyperplane]
          exact hxS.1.trans_lt h2ε_lt
        have hg_le : ‖g x - g (projHyperplane n x)‖ ≤ η_tol :=
          le_of_lt (by simpa [dist_eq_norm] using hρ hdist)
        exact mul_le_mul hw_le hg_le (norm_nonneg _) (by positivity)
      · rw [indicator_of_notMem hxS]
        have hzero_pt : w x • (g x - g (projHyperplane n x)) = 0 := by
          by_cases hx0 : |x 0| ≤ 2 * ε k
          · have hnot_all : ¬∀ i, |x i| ≤ R + 2 := fun h => hxS ⟨hx0, h⟩
            obtain ⟨i, hi⟩ := Classical.not_forall.1 hnot_all
            have hnorm_gt : R + 2 < ‖x‖ := (not_le.1 hi).trans_le (PiLp.norm_apply_le x i)
            have hx_not : x ∉ tsupport (φ : E → ℝ) := fun hm =>
              (not_le.2 (by linarith : R < ‖x‖))
                (by simpa [mem_closedBall, dist_zero_right] using hR_supp hm)
            have hp_gt : R < ‖projHyperplane n x‖ := by
              have htri := norm_sub_norm_le x (projHyperplane n x)
              rw [norm_sub_projHyperplane] at htri
              linarith [hε_le k]
            have hp_not : projHyperplane n x ∉ tsupport (φ : E → ℝ) := fun hm =>
              (not_le.2 hp_gt) (by simpa [mem_closedBall, dist_zero_right] using hR_supp hm)
            have hg1 : g x = 0 := by
              simp [g, image_eq_zero_of_notMem_tsupport hx_not]
            have hg2 : g (projHyperplane n x) = 0 := by
              simp [g, image_eq_zero_of_notMem_tsupport hp_not]
            simp [hg1, hg2]
          · have hgt2 : 2 < |x 0 / ε k| := by
              rw [abs_div, abs_of_pos (hε_pos k), lt_div_iff₀ (hε_pos k)]
              exact not_le.1 hx0
            simp [w, deriv_evenHyperplaneCutoff_zero_of_two_lt_abs hgt2]
        simp [hzero_pt]
    have hvol_le : volume S ≤ ENNReal.ofReal ((4 * ε k) * (2 * (R + 2)) ^ n) := by
      have h := volume_slab_le (n := n) (r := 2 * ε k) (R := R + 2) (by positivity) (by linarith)
      simpa [S, mul_assoc, (by ring : 2 * (2 * ε k) = 4 * ε k)] using h
    have hvol_fin : volume S < ⊤ := hvol_le.trans_lt ENNReal.ofReal_lt_top
    have hint_ind : Integrable (S.indicator fun _ => (|v 0| / ε k * Mη) * η_tol) volume :=
      (integrableOn_const hvol_fin.ne).integrable_indicator hS_meas
    have hnorm_le : ‖I_mid k‖ ≤ ((|v 0| / ε k * Mη) * η_tol) * (volume S).toReal := by
      rw [hdiff_eq]
      calc ‖∫ x, w x • (g x - g (projHyperplane n x))‖
          ≤ ∫ x, ‖w x • (g x - g (projHyperplane n x))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x, S.indicator (fun _ => (|v 0| / ε k * Mη) * η_tol) x :=
            integral_mono ((hg_int.sub hproj_int).congr
              (ae_of_all _ fun x => by simp [smul_sub])).norm hint_ind hpt
        _ = (volume S).toReal * ((|v 0| / ε k * Mη) * η_tol) := by
            rw [integral_indicator_const _ hS_meas, smul_eq_mul, Measure.real]
        _ = ((|v 0| / ε k * Mη) * η_tol) * (volume S).toReal := mul_comm _ _
    have hvol_real : (volume S).toReal ≤ (4 * ε k) * (2 * (R + 2)) ^ n := by
      calc (volume S).toReal
          ≤ (ENNReal.ofReal ((4 * ε k) * (2 * (R + 2)) ^ n)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
        _ = (4 * ε k) * (2 * (R + 2)) ^ n := ENNReal.toReal_ofReal (by positivity)
    calc ‖I_mid k‖
        ≤ ((|v 0| / ε k * Mη) * η_tol) * ((4 * ε k) * (2 * (R + 2)) ^ n) :=
          hnorm_le.trans (mul_le_mul_of_nonneg_left hvol_real (by positivity))
      _ = Cvol * η_tol := by
          have hε_ne : ε k ≠ 0 := (hε_pos k).ne'
          simp only [Cvol]
          field_simp
      _ < (Cvol + 1) * η_tol := by nlinarith
      _ = δ := by simp only [η_tol]; field_simp
  -- Pass to the limit in `I_left k + I_mid k = I_right k`.
  have h1 : Tendsto (fun k => I_left k + I_mid k) atTop
      (𝓝 ((∫ x, lineDeriv ℝ (φ : E → ℝ) x v • f x) + 0)) := hlim_left.add hlim_mid
  rw [add_zero] at h1
  have h2 :
      Tendsto (fun k => I_left k + I_mid k) atTop (𝓝 (-∫ x, (φ : E → ℝ) x • Df x v)) :=
    hlim_right.congr fun k => (hstep k).symm
  exact tendsto_nhds_unique h1 h2

end PiecewiseWeakDeriv

section OddReflectionW22

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- A continuous function on `{x 0 ≥ 0} ∩ B(0, R)` that is `(K, α)`-Hölder on
`{x 0 > 0} ∩ B(0, R)` is `(K, α)`-Hölder on `{x 0 ≥ 0} ∩ B(0, R)`. -/
theorem holderOnWith_closedUpperHalfSpace_of_upperHalfSpace {F : Type*} [PseudoMetricSpace F]
    {f : E → F} {K α : ℝ≥0} {R : ℝ}
    (hf : ContinuousOn f (closedUpperHalfSpace n ∩ ball (0 : E) R))
    (hK : HolderOnWith K α f (upperHalfSpace n ∩ ball (0 : E) R)) :
    HolderOnWith K α f (closedUpperHalfSpace n ∩ ball (0 : E) R) := by
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  let e0 : E := EuclideanSpace.single (0 : Fin (n + 1)) 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he0_zero : e0 0 = 1 := by simp [e0]
  have hx_lt : ‖x‖ < R := by simpa [mem_ball, dist_zero_right] using hx.2
  have hy_lt : ‖y‖ < R := by simpa [mem_ball, dist_zero_right] using hy.2
  set δ : ℝ := min (R - ‖x‖) (R - ‖y‖)
  have hδ : 0 < δ := lt_min (sub_pos.2 hx_lt) (sub_pos.2 hy_lt)
  have hmem_x (ε : ℝ) (hε : ε ∈ Ioo 0 δ) :
      x + ε • e0 ∈ upperHalfSpace n ∩ ball (0 : E) R := by
    refine ⟨?_, ?_⟩
    · change 0 < (x + ε • e0) 0
      have hx0 : 0 ≤ x 0 := hx.1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0_zero, mul_one]
      linarith [hε.1]
    · rw [mem_ball, dist_zero_right]
      have h1 : ‖x + ε • e0‖ ≤ ‖x‖ + ε := by
        calc ‖x + ε • e0‖ ≤ ‖x‖ + ‖ε • e0‖ := norm_add_le _ _
          _ = ‖x‖ + ε := by rw [norm_smul, Real.norm_of_nonneg hε.1.le, he0_norm, mul_one]
      linarith [hε.2, min_le_left (R - ‖x‖) (R - ‖y‖)]
  have hmem_y (ε : ℝ) (hε : ε ∈ Ioo 0 δ) :
      y + ε • e0 ∈ upperHalfSpace n ∩ ball (0 : E) R := by
    refine ⟨?_, ?_⟩
    · change 0 < (y + ε • e0) 0
      have hy0 : 0 ≤ y 0 := hy.1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0_zero, mul_one]
      linarith [hε.1]
    · rw [mem_ball, dist_zero_right]
      have h1 : ‖y + ε • e0‖ ≤ ‖y‖ + ε := by
        calc ‖y + ε • e0‖ ≤ ‖y‖ + ‖ε • e0‖ := norm_add_le _ _
          _ = ‖y‖ + ε := by rw [norm_smul, Real.norm_of_nonneg hε.1.le, he0_norm, mul_one]
      linarith [hε.2, min_le_right (R - ‖x‖) (R - ‖y‖)]
  have htx : Tendsto (fun ε : ℝ => x + ε • e0) (𝓝[>] 0)
      (𝓝[closedUpperHalfSpace n ∩ ball (0 : E) R] x) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun ε : ℝ => x + ε • e0) (𝓝 0) (𝓝 (x + (0 : ℝ) • e0)) :=
        tendsto_const_nhds.add (tendsto_id.smul_const e0)
      simpa using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      have hm := hmem_x ε hε
      exact ⟨show 0 ≤ (x + ε • e0) 0 from le_of_lt hm.1, hm.2⟩
  have hty : Tendsto (fun ε : ℝ => y + ε • e0) (𝓝[>] 0)
      (𝓝[closedUpperHalfSpace n ∩ ball (0 : E) R] y) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun ε : ℝ => y + ε • e0) (𝓝 0) (𝓝 (y + (0 : ℝ) • e0)) :=
        tendsto_const_nhds.add (tendsto_id.smul_const e0)
      simpa using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      have hm := hmem_y ε hε
      exact ⟨show 0 ≤ (y + ε • e0) 0 from le_of_lt hm.1, hm.2⟩
  have hlim : Tendsto (fun ε : ℝ => dist (f (x + ε • e0)) (f (y + ε • e0))) (𝓝[>] 0)
      (𝓝 (dist (f x) (f y))) :=
    ((hf x hx).tendsto.comp htx).dist ((hf y hy).tendsto.comp hty)
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have hle := hK.dist_le (hmem_x ε hε) (hmem_y ε hε)
  have hdist : dist (x + ε • e0) (y + ε • e0) = dist x y := by
    simp [dist_eq_norm]
  rwa [hdist] at hle

/-- If `φ` and `Dφ` are continuous on `{x 0 ≥ 0} ∩ B(0, R)`, `φ = 0` on
`{x 0 = 0} ∩ B(0, R)`, and `HasFDerivAt φ (Dφ x) x` on `{x 0 > 0} ∩ B(0, R)`, then all
tangential directional derivatives `Dφ z v` (`v 0 = 0`) vanish on `{x 0 = 0} ∩ B(0, R)`. -/
theorem tangential_deriv_eq_zero_of_zero_on_boundary
    {R : ℝ} {φ : E → ℝ} {Dφ : E → E →L[ℝ] ℝ}
    (hφ_cont : ContinuousOn φ (closedUpperHalfSpace n ∩ ball (0 : E) R))
    (hD_cont : ContinuousOn Dφ (closedUpperHalfSpace n ∩ ball (0 : E) R))
    (hφ_bd : ∀ x ∈ boundaryHyperplane n ∩ ball (0 : E) R, φ x = 0)
    (hdiff : ∀ x ∈ upperHalfSpace n ∩ ball (0 : E) R, HasFDerivAt φ (Dφ x) x)
    {z : E} (hz : z ∈ boundaryHyperplane n ∩ ball (0 : E) R) {v : E} (hv0 : v 0 = 0) :
    Dφ z v = 0 := by
  have hz0 : z 0 = 0 := hz.1
  have hz_cl : z ∈ closedUpperHalfSpace n ∩ ball (0 : E) R := ⟨le_of_eq hz0.symm, hz.2⟩
  have hR_sub : 0 < R - ‖z‖ := sub_pos.2 (by simpa [mem_ball, dist_zero_right] using hz.2)
  set δ₀ : ℝ := (R - ‖z‖) / 4
  have hδ₀ : 0 < δ₀ := by positivity
  let e0 : E := EuclideanSpace.single (0 : Fin (n + 1)) 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he0_zero : e0 0 = 1 := by simp [e0]
  -- Show `|Dφ z v| ≤ η` for every `η > 0`.
  have hle_all : ∀ η > 0, |Dφ z v| ≤ η := by
    intro η hη
    have hDv_cont : ContinuousWithinAt (fun y : E => Dφ y v)
        (closedUpperHalfSpace n ∩ ball (0 : E) R) z :=
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt.comp_continuousWithinAt
        (hD_cont z hz_cl))
    obtain ⟨δ₁, hδ₁, hδ₁_le⟩ := Metric.continuousWithinAt_iff.1 hDv_cont η hη
    set δ : ℝ := min δ₀ (δ₁ / 2)
    have hδ : 0 < δ := lt_min hδ₀ (half_pos hδ₁)
    have hδ_le₀ : δ ≤ (R - ‖z‖) / 4 := min_le_left _ _
    have hδ_le₁ : δ ≤ δ₁ / 2 := min_le_right _ _
    set t : ℝ := δ / (‖v‖ + 1)
    have ht : 0 < t := div_pos hδ (by positivity)
    have htv_lt : t * ‖v‖ < δ := by
      have h1 : t * (‖v‖ + 1) = δ := div_mul_cancel₀ δ (by positivity)
      nlinarith
    have hzt_mem : z + t • v ∈ boundaryHyperplane n ∩ ball (0 : E) R := by
      refine ⟨?_, ?_⟩
      · change (z + t • v) 0 = 0
        simp [hz0, hv0]
      · rw [mem_ball, dist_zero_right]
        have h1 : ‖z + t • v‖ ≤ ‖z‖ + t * ‖v‖ := by
          calc ‖z + t • v‖ ≤ ‖z‖ + ‖t • v‖ := norm_add_le _ _
            _ = ‖z‖ + t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
        linarith
    have hzt_cl : z + t • v ∈ closedUpperHalfSpace n ∩ ball (0 : E) R :=
      ⟨le_of_eq hzt_mem.1.symm, hzt_mem.2⟩
    -- For every `ε ∈ (0, δ)`, apply the 1D mean value theorem along `s ↦ z + ε e0 + s v`.
    have hmv (ε : ℝ) (hε : ε ∈ Ioo 0 δ) :
        |(φ (z + ε • e0 + t • v) - φ (z + ε • e0)) / t - Dφ z v| ≤ η := by
      have hpt_mem (s : ℝ) (hs : s ∈ Icc 0 t) :
          z + ε • e0 + s • v ∈ upperHalfSpace n ∩ ball (0 : E) R ∧
            dist (z + ε • e0 + s • v) z < δ₁ := by
        have hdist_le : dist (z + ε • e0 + s • v) z ≤ ε + s * ‖v‖ := by
          rw [dist_eq_norm]
          have hsub : z + ε • e0 + s • v - z = ε • e0 + s • v := by abel
          rw [hsub]
          calc ‖ε • e0 + s • v‖ ≤ ‖ε • e0‖ + ‖s • v‖ := norm_add_le _ _
            _ = ε + s * ‖v‖ := by
              rw [norm_smul, Real.norm_of_nonneg hε.1.le, he0_norm, mul_one,
                norm_smul, Real.norm_of_nonneg hs.1]
        have hsv_le : s * ‖v‖ ≤ t * ‖v‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg v)
        have hdist_lt_2δ : dist (z + ε • e0 + s • v) z < 2 * δ := by linarith [hε.2]
        refine ⟨⟨?_, ?_⟩, by linarith⟩
        · change 0 < (z + ε • e0 + s • v) 0
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz0, hv0, he0_zero,
            mul_one, mul_zero, zero_add, add_zero]
          exact hε.1
        · rw [mem_ball, dist_zero_right]
          have htri :
              ‖z + ε • e0 + s • v‖ ≤ ‖z‖ + dist (z + ε • e0 + s • v) z := by
            simpa [dist_eq_norm, add_comm] using norm_add_le (z + ε • e0 + s • v - z) z
          linarith
      let ψ : ℝ → ℝ := fun s => φ (z + ε • e0 + s • v)
      have hψ_deriv (s : ℝ) (hs : s ∈ Icc 0 t) :
          HasDerivAt ψ (Dφ (z + ε • e0 + s • v) v) s := by
        have hline : HasDerivAt (fun r : ℝ => z + ε • e0 + r • v) v s := by
          simpa using (hasDerivAt_id s).smul_const v |>.const_add (z + ε • e0)
        exact (hdiff _ (hpt_mem s hs).1).comp_hasDerivAt s hline
      have hψ_cont : ContinuousOn ψ (Icc 0 t) := fun s hs =>
        (hψ_deriv s hs).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ψ
        (fun s => Dφ (z + ε • e0 + s • v) v) ht hψ_cont
        (fun s hs => hψ_deriv s (Ioo_subset_Icc_self hs))
      have hξ_mem := hpt_mem ξ (Ioo_subset_Icc_self hξ)
      have hclose := hδ₁_le ⟨show 0 ≤ (z + ε • e0 + ξ • v) 0 from le_of_lt hξ_mem.1.1,
        hξ_mem.1.2⟩ hξ_mem.2
      rw [Real.dist_eq] at hclose
      have hslope' : (φ (z + ε • e0 + t • v) - φ (z + ε • e0)) / t =
          Dφ (z + ε • e0 + ξ • v) v := by
        simpa [ψ] using hslope.symm
      rw [hslope']
      exact hclose.le
    -- Pass to the limit `ε → 0⁺`.
    have htx1 : Tendsto (fun ε : ℝ => z + ε • e0) (𝓝[>] 0)
        (𝓝[closedUpperHalfSpace n ∩ ball (0 : E) R] z) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun ε : ℝ => z + ε • e0) (𝓝 0) (𝓝 (z + (0 : ℝ) • e0)) :=
          tendsto_const_nhds.add (tendsto_id.smul_const e0)
        simpa using h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
        refine ⟨?_, ?_⟩
        · change 0 ≤ (z + ε • e0) 0
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz0, he0_zero,
            mul_one, zero_add]
          exact hε.1.le
        · rw [mem_ball, dist_zero_right]
          have h1 : ‖z + ε • e0‖ ≤ ‖z‖ + ε := by
            calc ‖z + ε • e0‖ ≤ ‖z‖ + ‖ε • e0‖ := norm_add_le _ _
              _ = ‖z‖ + ε := by rw [norm_smul, Real.norm_of_nonneg hε.1.le, he0_norm, mul_one]
          linarith [hε.2]
    have htx2 : Tendsto (fun ε : ℝ => z + ε • e0 + t • v) (𝓝[>] 0)
        (𝓝[closedUpperHalfSpace n ∩ ball (0 : E) R] (z + t • v)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun ε : ℝ => z + ε • e0 + t • v) (𝓝 0)
            (𝓝 (z + (0 : ℝ) • e0 + t • v)) :=
          (tendsto_const_nhds.add (tendsto_id.smul_const e0)).add tendsto_const_nhds
        simpa using h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
        refine ⟨?_, ?_⟩
        · change 0 ≤ (z + ε • e0 + t • v) 0
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz0, hv0, he0_zero,
            mul_one, mul_zero, zero_add, add_zero]
          exact hε.1.le
        · rw [mem_ball, dist_zero_right]
          have h1 : ‖z + ε • e0 + t • v‖ ≤ ‖z‖ + ε + t * ‖v‖ := by
            calc ‖z + ε • e0 + t • v‖
                ≤ ‖z + ε • e0‖ + ‖t • v‖ := norm_add_le _ _
              _ ≤ (‖z‖ + ‖ε • e0‖) + ‖t • v‖ := by gcongr; exact norm_add_le _ _
              _ = ‖z‖ + ε + t * ‖v‖ := by
                rw [norm_smul, Real.norm_of_nonneg hε.1.le, he0_norm, mul_one,
                  norm_smul, Real.norm_of_nonneg ht.le]
          linarith [hε.2]
    have hlim : Tendsto (fun ε : ℝ =>
        |(φ (z + ε • e0 + t • v) - φ (z + ε • e0)) / t - Dφ z v|) (𝓝[>] 0)
        (𝓝 |Dφ z v|) := by
      have h1 := ((hφ_cont _ hzt_cl).tendsto.comp htx2).sub ((hφ_cont _ hz_cl).tendsto.comp htx1)
      have h2 := ((h1.div_const t).sub (tendsto_const_nhds (x := Dφ z v))).abs
      simpa [hφ_bd z hz, hφ_bd (z + t • v) hzt_mem] using h2
    exact le_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) hmv)
  have habs0 : |Dφ z v| ≤ 0 := le_of_forall_pos_le_add fun ε hε => by
    simpa using hle_all ε hε
  exact abs_eq_zero.1 (le_antisymm habs0 (abs_nonneg _))

/-- The rank-one orthogonal projection onto the `0`-th coordinate axis: `x ↦ (x 0) • e₀`. -/
def rankOneCoord0 (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).smulRight
    (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))

@[simp]
theorem rankOneCoord0_apply (x : E) :
    rankOneCoord0 n x = x 0 • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) := by
  simp [rankOneCoord0]

theorem norm_rankOneCoord0_le : ‖rankOneCoord0 n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [rankOneCoord0_apply, norm_smul, Real.norm_eq_abs, one_mul]
  simpa using PiLp.norm_apply_le x (0 : Fin (n + 1))

theorem traceCLM_rankOneCoord0 : traceCLM ℝ E (rankOneCoord0 n) = 1 := by
  rw [traceCLM_apply, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp [EuclideanSpace.basisFun_apply]
  · intro i _ hi
    simp [EuclideanSpace.basisFun_apply, hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The reflected Hessian field at a boundary point `z ∈ {x 0 = 0}` after subtracting the
quadratic term `½ tr(H z) (x 0)²`. -/
def oddReflHess (n : ℕ)
    (H : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (z x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  let Hw := fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
    H y - traceCLM ℝ (EuclideanSpace ℝ (Fin (n + 1))) (H z) • rankOneCoord0 n
  if 0 ≤ x 0 then Hw x
  else
    -((reflCoord0 n :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).comp
      ((Hw (reflCoord0 n x)).comp
        (reflCoord0 n :
          EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))))

theorem oddReflHess_of_nonneg {H : E → E →L[ℝ] E} {z x : E} (hx : 0 ≤ x 0) :
    oddReflHess n H z x = H x - traceCLM ℝ E (H z) • rankOneCoord0 n := by
  simp [oddReflHess, hx]

theorem oddReflHess_of_neg {H : E → E →L[ℝ] E} {z x : E} (hx : x 0 < 0) :
    oddReflHess n H z x =
      -((reflCoord0 n : E →L[ℝ] E).comp
        (((H (reflCoord0 n x) - traceCLM ℝ E (H z) • rankOneCoord0 n)).comp
          (reflCoord0 n : E →L[ℝ] E))) := by
  have hnot : ¬(0 ≤ x 0) := not_le.2 hx
  simp [oddReflHess, hnot]

/-- Continuity off `{x 0 = 0}` for a reflected field `if 0 ≤ x 0 then f x else T (f (R x))`. -/
private theorem continuousOn_refl_off_boundary {F : Type*} [TopologicalSpace F]
    {R : ℝ} {z : E} {f : E → F} {T : F → F}
    (hz0 : z 0 = 0)
    (hBz_sub : closedBall z (2 * R) ⊆ ball (0 : E) (4 * R))
    (hf : ContinuousOn f (closedUpperHalfSpace n ∩ ball (0 : E) (4 * R)))
    (hT : Continuous T) :
    ContinuousOn (fun x : E => if 0 ≤ x 0 then f x else T (f (reflCoord0 n x)))
      (ball z (2 * R) \ boundaryHyperplane n) := by
  have href_z : reflCoord0 n z = z := reflCoord0_eq_self_of_mem_boundaryHyperplane hz0
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  have hx_b4 : x ∈ ball (0 : E) (4 * R) := hBz_sub (ball_subset_closedBall hx.1)
  have hrx_b : reflCoord0 n x ∈ ball z (2 * R) := by
    rw [mem_ball, ← href_z, (reflCoord0 n).dist_map]; exact mem_ball.1 hx.1
  have hrx_b4 : reflCoord0 n x ∈ ball (0 : E) (4 * R) := hBz_sub (ball_subset_closedBall hrx_b)
  rcases lt_or_gt_of_ne hx.2 with hlt | hgt
  · have hopen : IsOpen {y : E | y 0 < 0} :=
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous continuous_const
    have hEq : (fun y : E => if 0 ≤ y 0 then f y else T (f (reflCoord0 n y))) =ᶠ[𝓝 x]
        fun y => T (f (reflCoord0 n y)) := by
      filter_upwards [hopen.mem_nhds hlt] with y hy
      simp [not_le.2 hy]
    have hr_mem : reflCoord0 n x ∈ upperHalfSpace n ∩ ball (0 : E) (4 * R) :=
      ⟨by simp [upperHalfSpace, hlt], hrx_b4⟩
    have hf_ca : ContinuousAt f (reflCoord0 n x) :=
      hf.continuousAt (Filter.mem_of_superset
        ((isOpen_upperHalfSpace.inter isOpen_ball).mem_nhds hr_mem)
        fun y hy => ⟨show 0 ≤ y 0 from le_of_lt hy.1, hy.2⟩)
    exact (hT.continuousAt.comp (hf_ca.comp (reflCoord0 n).continuous.continuousAt)).congr hEq.symm
  · have hEq :
        (fun y : E => if 0 ≤ y 0 then f y else T (f (reflCoord0 n y))) =ᶠ[𝓝 x] f := by
      filter_upwards [isOpen_upperHalfSpace.mem_nhds hgt] with y hy
      have hy0 : 0 ≤ y 0 := le_of_lt hy
      simp [hy0]
    have hf_ca : ContinuousAt f x :=
      hf.continuousAt (Filter.mem_of_superset
        ((isOpen_upperHalfSpace.inter isOpen_ball).mem_nhds ⟨hgt, hx_b4⟩)
        fun y hy => ⟨show 0 ≤ y 0 from le_of_lt hy.1, hy.2⟩)
    exact hf_ca.congr hEq.symm

/-- Continuity at a boundary point `x ∈ {x 0 = 0} ∩ B(z, 2R)` where `T (f x) = f x` and `T` is
`1`-Lipschitz. -/
private theorem continuousAt_refl_of_fixed {F : Type*} [PseudoMetricSpace F]
    {R : ℝ} {z x : E} {f : E → F} {T : F → F}
    (hz0 : z 0 = 0) (hx_b : x ∈ ball z (2 * R)) (hx0 : x 0 = 0)
    (hBz_sub : closedBall z (2 * R) ⊆ ball (0 : E) (4 * R))
    (hf : ContinuousOn f (closedUpperHalfSpace n ∩ ball (0 : E) (4 * R)))
    (hT_lip : ∀ a b : F, dist (T a) (T b) ≤ dist a b)
    (hfix : T (f x) = f x) :
    ContinuousAt (fun y : E => if 0 ≤ y 0 then f y else T (f (reflCoord0 n y))) x := by
  have href_z : reflCoord0 n z = z := reflCoord0_eq_self_of_mem_boundaryHyperplane hz0
  have href_x : reflCoord0 n x = x := reflCoord0_eq_self_of_mem_boundaryHyperplane hx0
  have hx_cl : x ∈ closedUpperHalfSpace n ∩ ball (0 : E) (4 * R) :=
    ⟨le_of_eq hx0.symm, hBz_sub (ball_subset_closedBall hx_b)⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_le⟩ := Metric.continuousWithinAt_iff.1 (hf x hx_cl) ε hε
  obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.isOpen_iff.1 isOpen_ball x hx_b
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy => ?_⟩
  have hy_b : y ∈ ball z (2 * R) := hδ₂_sub (lt_of_lt_of_le hy (min_le_right _ _))
  have hy_d : dist y x < δ₁ := lt_of_lt_of_le hy (min_le_left _ _)
  by_cases hy0 : 0 ≤ y 0
  · simp only [hy0, ↓reduceIte, le_of_eq hx0.symm]
    exact hδ₁_le ⟨hy0, hBz_sub (ball_subset_closedBall hy_b)⟩ hy_d
  · have hry0 : 0 ≤ (reflCoord0 n y) 0 := by simp [(not_le.1 hy0).le]
    have hry_b : reflCoord0 n y ∈ ball z (2 * R) := by
      rw [mem_ball, ← href_z, (reflCoord0 n).dist_map]; exact mem_ball.1 hy_b
    have hry_d : dist (reflCoord0 n y) x < δ₁ := by
      rw [← href_x, (reflCoord0 n).dist_map]; exact hy_d
    have hclose := hδ₁_le ⟨hry0, hBz_sub (ball_subset_closedBall hry_b)⟩ hry_d
    simp only [hy0, ↓reduceIte, le_of_eq hx0.symm]
    rw [← hfix]
    exact (hT_lip _ _).trans_lt hclose

/-- **Odd reflection into `W^{2,2}` at a flat boundary point.**
Let `u, g, H` be continuous on `{x 0 ≥ 0} ∩ B(0, 4R)` with `u = 0` on `{x 0 = 0} ∩ B(0, 4R)`,
`Du = g` and `Dg = H` classically on `{x 0 > 0} ∩ B(0, 4R)`, `‖H‖ ≤ M_H`, and `tr H`
`(K, α)`-Hölder on `{x 0 > 0} ∩ B(0, 4R)`. At every `z ∈ {x 0 = 0} ∩ closedBall 0 R`, the
odd reflection of `u - ½ tr(H z) (x 0)²` belongs to `W^{2,2}(B(z, 2R))` with weak Hessian
equal a.e. to `oddReflHess n H z`, continuous at `z`, bounded by `(n + 2) M_H`, and with trace
bounded by `K ‖x - z‖^α` off `{x 0 = 0}`. -/
theorem exists_oddRefl_W22_at_boundary
    {R M_H : ℝ} {K α : ℝ≥0} {u : E → ℝ} {g : E → E} {H : E → E →L[ℝ] E} {z : E}
    (hR : 0 < R) (hz : z ∈ boundaryHyperplane n ∩ closedBall (0 : E) R)
    (hu_cont : ContinuousOn u (closedUpperHalfSpace n ∩ ball (0 : E) (4 * R)))
    (hg_cont : ContinuousOn g (closedUpperHalfSpace n ∩ ball (0 : E) (4 * R)))
    (hH_cont : ContinuousOn H (closedUpperHalfSpace n ∩ ball (0 : E) (4 * R)))
    (hu_bd : ∀ x ∈ boundaryHyperplane n ∩ ball (0 : E) (4 * R), u x = 0)
    (hu_diff : ∀ x ∈ upperHalfSpace n ∩ ball (0 : E) (4 * R),
      HasFDerivAt u (innerSL ℝ (g x)) x)
    (hg_diff : ∀ x ∈ upperHalfSpace n ∩ ball (0 : E) (4 * R), HasFDerivAt g (H x) x)
    (hM_H : ∀ x ∈ closedUpperHalfSpace n ∩ ball (0 : E) (4 * R), ‖H x‖ ≤ M_H)
    (hK : HolderOnWith K α (fun x => traceCLM ℝ E (H x))
      (upperHalfSpace n ∩ ball (0 : E) (4 * R))) :
    ∃ W : Wkp volume (⟨ball z (2 * R), isOpen_ball⟩ : Opens E) 2 2,
      Wkp.iteratedGradient 1 W =ᵐ[volume.restrict (ball z (2 * R))] oddReflHess n H z ∧
      ContinuousAt (oddReflHess n H z) z ∧
      (∀ x ∈ ball z (2 * R), ‖oddReflHess n H z x‖ ≤ ((n : ℝ) + 2) * M_H) ∧
      (∀ x ∈ ball z (2 * R), x 0 ≠ 0 →
        |traceCLM ℝ E (oddReflHess n H z x)| ≤ K * ‖x - z‖ ^ (α : ℝ)) ∧
      (∀ᵐ x ∂(volume.restrict (ball z (2 * R))),
        ∑ i, ∑ j, (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j *
          ⟪Wkp.iteratedGradient 1 W x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = traceCLM ℝ E (oddReflHess n H z x)) := by
  let Bz : Opens E := ⟨ball z (2 * R), isOpen_ball⟩
  let U_cl : Set E := closedUpperHalfSpace n ∩ ball (0 : E) (4 * R)
  let U_op : Set E := upperHalfSpace n ∩ ball (0 : E) (4 * R)
  let B_bd : Set E := boundaryHyperplane n ∩ ball (0 : E) (4 * R)
  let e0 : E := EuclideanSpace.single (0 : Fin (n + 1)) 1
  let refL : E →L[ℝ] E := (reflCoord0 n : E →L[ℝ] E)
  have hrefL_norm : ‖refL‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    change ‖reflCoord0 n v‖ ≤ 1 * ‖v‖
    rw [one_mul, (reflCoord0 n).norm_map]
  have hz0 : z 0 = 0 := hz.1
  have hz_norm : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hz.2
  have hz_ball4 : z ∈ ball (0 : E) (4 * R) := by
    rw [mem_ball, dist_zero_right]; linarith
  have hz_bd : z ∈ B_bd := ⟨hz0, hz_ball4⟩
  have hz_cl : z ∈ U_cl := ⟨le_of_eq hz0.symm, hz_ball4⟩
  have hM_H0 : 0 ≤ M_H := (norm_nonneg (H z)).trans (hM_H z hz_cl)
  have hBz_sub : closedBall z (2 * R) ⊆ ball (0 : E) (4 * R) := fun x hx => by
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_ball, dist_zero_right]
    have htri : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by simpa using norm_add_le (x - z) z
    linarith
  have href_z : reflCoord0 n z = z := reflCoord0_eq_self_of_mem_boundaryHyperplane hz0
  have href_ball (x : E) (hx : x ∈ ball z (2 * R)) : reflCoord0 n x ∈ ball z (2 * R) := by
    rw [mem_ball, ← href_z, (reflCoord0 n).dist_map]
    exact mem_ball.1 hx
  -- Step 1: Vanishing of tangential first and second derivatives on `B_bd`.
  have hg_tan : ∀ y ∈ B_bd, ∀ j : Fin (n + 1), j ≠ 0 → g y j = 0 := by
    intro y hy j hj
    have hD_cont : ContinuousOn (fun x => innerSL ℝ (g x)) U_cl :=
      (innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).continuous.comp_continuousOn hg_cont
    have h0 := tangential_deriv_eq_zero_of_zero_on_boundary hu_cont hD_cont hu_bd hu_diff hy
      (v := EuclideanSpace.single j 1) (by simp [hj])
    simpa [EuclideanSpace.inner_single_right] using h0
  have hH_tan : ∀ y ∈ B_bd, ∀ i j : Fin (n + 1), i ≠ 0 → j ≠ 0 →
      ⟪H y (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = 0 := by
    intro y hy i j hi hj
    have hgj_cont : ContinuousOn (fun x => g x j) U_cl :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hg_cont
    have hDj_cont : ContinuousOn (fun x => (EuclideanSpace.proj (𝕜 := ℝ) j).comp (H x)) U_cl :=
      ((ContinuousLinearMap.compL ℝ E E ℝ) (EuclideanSpace.proj (𝕜 := ℝ) j)).continuous
        |>.comp_continuousOn hH_cont
    have hgj_bd : ∀ x ∈ B_bd, g x j = 0 := fun x hx => hg_tan x hx j hj
    have hgj_diff : ∀ x ∈ U_op,
        HasFDerivAt (fun x => g x j) ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (H x)) x :=
      fun x hx => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x (hg_diff x hx)
    have h0 := tangential_deriv_eq_zero_of_zero_on_boundary hgj_cont hDj_cont hgj_bd hgj_diff hy
      (v := EuclideanSpace.single i 1) (by simp [hi])
    simpa [EuclideanSpace.inner_single_right] using h0
  -- Step 2: Subtract `q(x) = ½ c (x 0)²` with `c = traceCLM (H z)`.
  set c : ℝ := traceCLM ℝ E (H z)
  let w : E → ℝ := fun x => u x - (2⁻¹ : ℝ) * c * (x 0) ^ 2
  let gw : E → E := fun x => g x - (c * x 0) • e0
  let Hw : E → E →L[ℝ] E := fun x => H x - c • rankOneCoord0 n
  have hq_diff (x : E) :
      HasFDerivAt (fun y : E => (2⁻¹ : ℝ) * c * (y 0) ^ 2)
        (innerSL ℝ ((c * x 0) • e0)) x := by
    have hproj : HasFDerivAt (fun y : E => y 0) (innerSL ℝ e0) x := by
      have hEq : (fun y : E => y 0) = (innerSL ℝ e0 : E → ℝ) := by
        funext y; simp [e0]
      rw [hEq]
      exact (innerSL ℝ e0).hasFDerivAt
    have hsq : HasFDerivAt (fun y : E => (y 0) ^ 2)
        ((x 0) • innerSL ℝ e0 + (x 0) • innerSL ℝ e0) x := by
      simpa only [Pi.mul_def, sq] using hproj.mul hproj
    have hmul := hsq.const_mul ((2⁻¹ : ℝ) * c)
    convert hmul using 1
    ext v
    simp only [innerSL_apply_apply, real_inner_smul_left, e0, EuclideanSpace.inner_single_left,
      starRingEnd_apply, star_one, one_mul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hqg_diff (x : E) :
      HasFDerivAt (fun y : E => (c * y 0) • e0) (c • rankOneCoord0 n) x := by
    have hEq : (fun y : E => (c * y 0) • e0) = (c • rankOneCoord0 n : E → E) := by
      funext y
      simp [rankOneCoord0_apply, mul_smul, e0]
    rw [hEq]
    exact (c • rankOneCoord0 n).hasFDerivAt
  have hw_cont : ContinuousOn w U_cl :=
    hu_cont.sub (continuousOn_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.pow 2).continuousOn))
  have hgw_cont : ContinuousOn gw U_cl :=
    hg_cont.sub (((continuousOn_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.continuousOn)).smul
      continuousOn_const)
  have hHw_cont : ContinuousOn Hw U_cl := hH_cont.sub continuousOn_const
  have hw_bd : ∀ x ∈ B_bd, w x = 0 := fun x hx => by
    have hx0 : x 0 = 0 := hx.1
    simp [w, hu_bd x hx, hx0]
  have hgw_bd_refl : ∀ x ∈ B_bd, -reflCoord0 n (gw x) = gw x := by
    intro x hx
    have hx0 : x 0 = 0 := hx.1
    ext i
    by_cases hi : i = 0
    · subst hi; simp [gw, hx0]
    · simp [gw, reflCoord0_apply_ne _ hi, hg_tan x hx i hi, e0, hi]
  have hHw_z_symm : -(refL.comp ((Hw z).comp refL)) = Hw z := by
    refine ContinuousLinearMap.ext fun v => ext_inner_right_basis
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis fun j => ?_
    rw [← (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr v]
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, map_sum, map_smul,
      sum_inner, real_inner_smul_left]
    refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_
    have hcomp : ⟪(-(refL.comp ((Hw z).comp refL))) (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ =
        -⟪Hw z (reflCoord0 n (EuclideanSpace.single i 1)),
          reflCoord0 n (EuclideanSpace.single j 1)⟫_ℝ := by
      simp only [FunLike.coe_neg, Pi.neg_apply, inner_neg_left, neg_inj]
      change ⟪reflCoord0 n (Hw z (reflCoord0 n (EuclideanSpace.single i 1))),
        EuclideanSpace.single j 1⟫_ℝ = _
      exact reflCoord0_selfAdjoint _ _
    rw [hcomp]
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst hi; subst hj
      have htr : traceCLM ℝ E (H z) =
          ∑ k : Fin (n + 1),
            ⟪H z (EuclideanSpace.single k 1), EuclideanSpace.single k 1⟫_ℝ := by
        rw [traceCLM_apply,
          LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [real_inner_comm]
        simp [EuclideanSpace.basisFun_apply]
      have htr0 : traceCLM ℝ E (H z) =
          ⟪H z (EuclideanSpace.single 0 1), EuclideanSpace.single 0 1⟫_ℝ := by
        rw [htr, Finset.sum_eq_single (0 : Fin (n + 1))]
        · intro k _ hk; exact hH_tan z hz_bd k k hk hk
        · intro h; exact absurd (Finset.mem_univ _) h
      have h00 : ⟪Hw z (EuclideanSpace.single 0 1), EuclideanSpace.single 0 1⟫_ℝ = 0 := by
        simp [Hw, c, inner_sub_left, htr0]
      simp [reflCoord0_single_zero, h00]
    · subst hi
      simp [reflCoord0_single_zero, reflCoord0_single_ne hj]
    · subst hj
      simp [reflCoord0_single_zero, reflCoord0_single_ne hi]
    · have hij : ⟪Hw z (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = 0 := by
        have h1 := hH_tan z hz_bd i j hi hj
        simp [Hw, rankOneCoord0_apply, hi, h1]
      simp [reflCoord0_single_ne hi, reflCoord0_single_ne hj, hij]
  -- Step 3: Define the odd reflections `w̃`, `g̃`, and `H̃ = oddReflHess n H z`.
  let wTilde : E → ℝ := fun x => if 0 ≤ x 0 then w x else -w (reflCoord0 n x)
  let gTilde : E → E := fun x => if 0 ≤ x 0 then gw x else -reflCoord0 n (gw (reflCoord0 n x))
  let HTilde : E → E →L[ℝ] E := oddReflHess n H z
  have hHTilde_nonneg (x : E) (hx : 0 ≤ x 0) : HTilde x = Hw x := oddReflHess_of_nonneg hx
  have hHTilde_neg (x : E) (hx : x 0 < 0) :
      HTilde x = -(refL.comp ((Hw (reflCoord0 n x)).comp refL)) := oddReflHess_of_neg hx
  -- Continuity of `wTilde` and `gTilde` on `ball z (2 * R)`.
  have hopen_off : IsOpen (ball z (2 * R) \ boundaryHyperplane n) :=
    isOpen_ball.sdiff isClosed_boundaryHyperplane
  have hwTilde_cont : ContinuousOn wTilde (ball z (2 * R)) := by
    have hoff := continuousOn_refl_off_boundary (T := Neg.neg) hz0 hBz_sub hw_cont continuous_neg
    intro x hx
    by_cases hx0 : x 0 = 0
    · exact (continuousAt_refl_of_fixed (T := Neg.neg) hz0 hx hx0 hBz_sub hw_cont
        (fun a b => by rw [dist_neg_neg])
        (by simp [hw_bd x ⟨hx0, hBz_sub (ball_subset_closedBall hx)⟩])).continuousWithinAt
    · exact (hoff.continuousAt (hopen_off.mem_nhds ⟨hx, hx0⟩)).continuousWithinAt
  have hgTilde_cont : ContinuousOn gTilde (ball z (2 * R)) := by
    have hoff := continuousOn_refl_off_boundary (T := fun v => -reflCoord0 n v)
      hz0 hBz_sub hgw_cont (reflCoord0 n).continuous.neg
    intro x hx
    by_cases hx0 : x 0 = 0
    · exact (continuousAt_refl_of_fixed (T := fun v => -reflCoord0 n v) hz0 hx hx0 hBz_sub
        hgw_cont (fun a b => by rw [dist_neg_neg, (reflCoord0 n).dist_map])
        (hgw_bd_refl x ⟨hx0, hBz_sub (ball_subset_closedBall hx)⟩)).continuousWithinAt
    · exact (hoff.continuousAt (hopen_off.mem_nhds ⟨hx, hx0⟩)).continuousWithinAt
  -- Step 4: Continuity of `HTilde` off `{x 0 = 0}` and at `z`, plus norm and trace bounds.
  let conjT : (E →L[ℝ] E) → (E →L[ℝ] E) := fun A => -(refL.comp (A.comp refL))
  have hconjT_cont : Continuous conjT :=
    (((ContinuousLinearMap.compL ℝ E E E) refL).continuous.comp
      (((ContinuousLinearMap.compL ℝ E E E).flip refL).continuous)).neg
  have hconjT_lip (A B : E →L[ℝ] E) : dist (conjT A) (conjT B) ≤ dist A B := by
    simp only [conjT]
    rw [dist_neg_neg, dist_eq_norm, dist_eq_norm]
    have hsub : refL.comp (A.comp refL) - refL.comp (B.comp refL) =
        refL.comp ((A - B).comp refL) := by
      ext v; simp
    rw [hsub]
    calc ‖refL.comp ((A - B).comp refL)‖
        ≤ ‖refL‖ * ‖(A - B).comp refL‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖A - B‖ * ‖refL‖) := by
          gcongr
          exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖A - B‖ * 1) := by gcongr
      _ = ‖A - B‖ := by ring
  have hHTilde_cont_off : ContinuousOn HTilde (ball z (2 * R) \ boundaryHyperplane n) :=
    continuousOn_refl_off_boundary (T := conjT) hz0 hBz_sub hHw_cont hconjT_cont
  have hHTilde_contAt_z : ContinuousAt HTilde z :=
    continuousAt_refl_of_fixed (T := conjT) hz0 (mem_ball_self (by positivity)) hz0 hBz_sub
      hHw_cont hconjT_lip hHw_z_symm
  have hc_le : |c| ≤ ((n : ℝ) + 1) * M_H := by
    have h1 := ContinuousLinearMap.norm_traceCLM_le (H z)
    rw [Real.norm_eq_abs, finrank_euclideanSpace_fin, Nat.cast_add, Nat.cast_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hM_H z hz_cl) (by positivity))
  have hHw_norm (y : E) (hy : y ∈ U_cl) : ‖Hw y‖ ≤ ((n : ℝ) + 2) * M_H := by
    calc ‖H y - c • rankOneCoord0 n‖
        ≤ ‖H y‖ + ‖c • rankOneCoord0 n‖ := norm_sub_le _ _
      _ = ‖H y‖ + |c| * ‖rankOneCoord0 n‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ M_H + ((n : ℝ) + 1) * M_H * 1 := by
          gcongr
          · exact hM_H y hy
          · exact norm_rankOneCoord0_le
      _ = ((n : ℝ) + 2) * M_H := by ring
  have hHTilde_norm (x : E) (hx : x ∈ ball z (2 * R)) :
      ‖HTilde x‖ ≤ ((n : ℝ) + 2) * M_H := by
    by_cases hx0 : 0 ≤ x 0
    · rw [hHTilde_nonneg x hx0]
      exact hHw_norm x ⟨hx0, hBz_sub (ball_subset_closedBall hx)⟩
    · have hx_neg : x 0 < 0 := not_le.1 hx0
      rw [hHTilde_neg x hx_neg, norm_neg]
      have hrx_cl : reflCoord0 n x ∈ U_cl :=
        ⟨show 0 ≤ (reflCoord0 n x) 0 by simp [hx_neg.le],
          hBz_sub (ball_subset_closedBall (href_ball x hx))⟩
      calc ‖refL.comp ((Hw (reflCoord0 n x)).comp refL)‖
          ≤ ‖refL‖ * (‖Hw (reflCoord0 n x)‖ * ‖refL‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ 1 * ((((n : ℝ) + 2) * M_H) * 1) := by gcongr; exact hHw_norm _ hrx_cl
        _ = ((n : ℝ) + 2) * M_H := by ring
  -- Step 5: Trace bound `|traceCLM (HTilde x)| ≤ K ‖x - z‖^α` off `{x 0 = 0}`.
  have hK_cl : HolderOnWith K α (fun x => traceCLM ℝ E (H x)) U_cl :=
    holderOnWith_closedUpperHalfSpace_of_upperHalfSpace
      ((traceCLM ℝ E).continuous.comp_continuousOn hH_cont) hK
  have htr_bound (x : E) (hx : x ∈ ball z (2 * R)) (hx0 : x 0 ≠ 0) :
      |traceCLM ℝ E (HTilde x)| ≤ K * ‖x - z‖ ^ (α : ℝ) := by
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · rw [hHTilde_neg x hlt, map_neg, abs_neg]
      have hconj : traceCLM ℝ E (refL.comp ((Hw (reflCoord0 n x)).comp refL)) =
          traceCLM ℝ E (Hw (reflCoord0 n x)) := by
        have hsymm : (reflCoord0 n).toContinuousLinearEquiv.symm =
            (reflCoord0 n).toContinuousLinearEquiv := by
          ext v; simp [reflCoord0_symm]
        have h := (reflCoord0 n).toContinuousLinearEquiv.traceCLM_comp_comp_symm
          (Hw (reflCoord0 n x))
        rw [hsymm] at h
        exact h
      rw [hconj]
      have htr_sub : traceCLM ℝ E (Hw (reflCoord0 n x)) =
          traceCLM ℝ E (H (reflCoord0 n x)) - traceCLM ℝ E (H z) := by
        simp only [Hw, map_sub, map_smul, smul_eq_mul, traceCLM_rankOneCoord0, mul_one, c]
      rw [htr_sub]
      have hrx_cl : reflCoord0 n x ∈ U_cl :=
        ⟨show 0 ≤ (reflCoord0 n x) 0 by simp [hlt.le],
          hBz_sub (ball_subset_closedBall (href_ball x hx))⟩
      have hle := hK_cl.dist_le hrx_cl hz_cl
      have hdist : dist (reflCoord0 n x) z = ‖x - z‖ := calc
        dist (reflCoord0 n x) z = dist (reflCoord0 n x) (reflCoord0 n z) := by rw [href_z]
        _ = dist x z := (reflCoord0 n).dist_map x z
        _ = ‖x - z‖ := dist_eq_norm x z
      simpa [Real.dist_eq, hdist] using hle
    · rw [hHTilde_nonneg x hgt.le]
      have htr_sub : traceCLM ℝ E (Hw x) = traceCLM ℝ E (H x) - traceCLM ℝ E (H z) := by
        simp only [Hw, map_sub, map_smul, smul_eq_mul, traceCLM_rankOneCoord0, mul_one, c]
      rw [htr_sub]
      have hx_cl : x ∈ U_cl := ⟨hgt.le, hBz_sub (ball_subset_closedBall hx)⟩
      simpa [Real.dist_eq, dist_eq_norm] using hK_cl.dist_le hx_cl hz_cl
  -- Step 6: Classical Fréchet derivatives off `{x 0 = 0}` and weak derivatives on `Bz`.
  have hwTilde_diff (x : E) (hx : x ∈ ball z (2 * R)) (hx0 : x 0 ≠ 0) :
      HasFDerivAt wTilde (innerSL ℝ (gTilde x)) x := by
    have hx_ball4 : x ∈ ball (0 : E) (4 * R) := hBz_sub (ball_subset_closedBall hx)
    have hrx_ball4 : reflCoord0 n x ∈ ball (0 : E) (4 * R) :=
      hBz_sub (ball_subset_closedBall (href_ball x hx))
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · have hopen : IsOpen {y : E | y 0 < 0} :=
        isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous continuous_const
      have hEq : wTilde =ᶠ[𝓝 x] fun y => -w (reflCoord0 n y) := by
        filter_upwards [hopen.mem_nhds hlt] with y hy
        simp [wTilde, not_le.2 hy]
      have hr_op : reflCoord0 n x ∈ U_op := ⟨by simp [upperHalfSpace, hlt], hrx_ball4⟩
      have hwd : HasFDerivAt w (innerSL ℝ (gw (reflCoord0 n x))) (reflCoord0 n x) := by
        have hsub := (hu_diff _ hr_op).sub (hq_diff (reflCoord0 n x))
        convert hsub using 1
        ext v; simp [gw]
      have hcomp := (hwd.comp x refL.hasFDerivAt).neg
      refine hcomp.congr_of_eventuallyEq hEq |>.congr_fderiv ?_
      ext v
      simp only [gTilde, not_le.2 hlt, ↓reduceIte, innerSL_apply_apply, inner_neg_left]
      change -(⟪gw (reflCoord0 n x), reflCoord0 n v⟫_ℝ) =
        -⟪reflCoord0 n (gw (reflCoord0 n x)), v⟫_ℝ
      rw [reflCoord0_selfAdjoint]
    · have hEq : wTilde =ᶠ[𝓝 x] w := by
        filter_upwards [isOpen_upperHalfSpace.mem_nhds hgt] with y hy
        have hy0 : 0 ≤ y 0 := le_of_lt hy
        simp [wTilde, hy0]
      have hwd : HasFDerivAt w (innerSL ℝ (gw x)) x := by
        have hsub := (hu_diff x ⟨hgt, hx_ball4⟩).sub (hq_diff x)
        convert hsub using 1
        ext v; simp [gw]
      simpa [gTilde, hgt.le] using hwd.congr_of_eventuallyEq hEq
  have hgTilde_diff (x : E) (hx : x ∈ ball z (2 * R)) (hx0 : x 0 ≠ 0) :
      HasFDerivAt gTilde (HTilde x) x := by
    have hx_ball4 : x ∈ ball (0 : E) (4 * R) := hBz_sub (ball_subset_closedBall hx)
    have hrx_ball4 : reflCoord0 n x ∈ ball (0 : E) (4 * R) :=
      hBz_sub (ball_subset_closedBall (href_ball x hx))
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · have hopen : IsOpen {y : E | y 0 < 0} :=
        isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous continuous_const
      have hEq : gTilde =ᶠ[𝓝 x] fun y => -(refL (gw (refL y))) := by
        filter_upwards [hopen.mem_nhds hlt] with y hy
        simp [gTilde, not_le.2 hy, refL]
      have hr_op : reflCoord0 n x ∈ U_op := ⟨by simp [upperHalfSpace, hlt], hrx_ball4⟩
      have hgwd : HasFDerivAt gw (Hw (reflCoord0 n x)) (reflCoord0 n x) :=
        (hg_diff _ hr_op).sub (hqg_diff (reflCoord0 n x))
      have hcomp := ((refL.hasFDerivAt.comp _ hgwd).comp x refL.hasFDerivAt).neg
      rw [hHTilde_neg x hlt]
      exact hcomp.congr_of_eventuallyEq hEq
    · have hEq : gTilde =ᶠ[𝓝 x] gw := by
        filter_upwards [isOpen_upperHalfSpace.mem_nhds hgt] with y hy
        have hy0 : 0 ≤ y 0 := le_of_lt hy
        simp [gTilde, hy0]
      have hgwd : HasFDerivAt gw (Hw x) x := (hg_diff x ⟨hgt, hx_ball4⟩).sub (hqg_diff x)
      rw [hHTilde_nonneg x hgt.le]
      exact hgwd.congr_of_eventuallyEq hEq
  have hweak1 : HasWeakFDerivOn volume Bz wTilde (fun x => innerSL ℝ (gTilde x)) := by
    have hinner_cont : ContinuousOn (fun x => innerSL ℝ (gTilde x)) (ball z (2 * R)) :=
      (innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).continuous.comp_continuousOn hgTilde_cont
    refine hasWeakFDerivOn_of_continuous_piecewise_hasFDerivAt hwTilde_cont
      (hinner_cont.mono Set.sdiff_subset) ?_ hwTilde_diff
    intro K hKsub hKcomp
    exact hKcomp.exists_bound_of_continuousOn (hinner_cont.mono hKsub)
  have hweak2 : HasWeakFDerivOn volume Bz gTilde HTilde := by
    refine hasWeakFDerivOn_of_continuous_piecewise_hasFDerivAt hgTilde_cont hHTilde_cont_off
      (fun K hKsub _ => ⟨((n : ℝ) + 2) * M_H, fun x hx => hHTilde_norm x (hKsub hx)⟩)
      hgTilde_diff
  -- Step 7: Package into `W : Wkp volume Bz 2 2`.
  have hKcl_comp : IsCompact (closedUpperHalfSpace n ∩ closedBall z (2 * R)) :=
    (isCompact_closedBall z (2 * R)).inter_left isClosed_closedUpperHalfSpace
  have hKcl_sub : closedUpperHalfSpace n ∩ closedBall z (2 * R) ⊆ U_cl :=
    fun x hx => ⟨hx.1, hBz_sub hx.2⟩
  obtain ⟨Mw, hMw⟩ := hKcl_comp.exists_bound_of_continuousOn (hw_cont.mono hKcl_sub)
  obtain ⟨Mg, hMg⟩ := hKcl_comp.exists_bound_of_continuousOn (hgw_cont.mono hKcl_sub)
  have : IsFiniteMeasure (volume.restrict (Bz : Set E)) :=
    ⟨by simpa [Bz] using measure_ball_lt_top (x := z) (r := 2 * R)⟩
  have hw_lp : MemLp wTilde 2 (volume.restrict (Bz : Set E)) := by
    refine MemLp.of_bound
      (hwTilde_cont.aestronglyMeasurable isOpen_ball.measurableSet) Mw ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    by_cases hx0 : 0 ≤ x 0
    · simpa [wTilde, hx0] using hMw x ⟨hx0, ball_subset_closedBall hx⟩
    · have hrx0 : 0 ≤ (reflCoord0 n x) 0 := by simp [(not_le.1 hx0).le]
      simpa [wTilde, hx0] using
        hMw (reflCoord0 n x) ⟨hrx0, ball_subset_closedBall (href_ball x hx)⟩
  have hg_lp : MemLp gTilde 2 (volume.restrict (Bz : Set E)) := by
    refine MemLp.of_bound
      (hgTilde_cont.aestronglyMeasurable isOpen_ball.measurableSet) Mg ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    by_cases hx0 : 0 ≤ x 0
    · simpa [gTilde, hx0] using hMg x ⟨hx0, ball_subset_closedBall hx⟩
    · have hrx0 : 0 ≤ (reflCoord0 n x) 0 := by simp [(not_le.1 hx0).le]
      have h1 := hMg (reflCoord0 n x) ⟨hrx0, ball_subset_closedBall (href_ball x hx)⟩
      simpa [gTilde, hx0, (reflCoord0 n).norm_map] using h1
  have hH_meas : AEStronglyMeasurable HTilde (volume.restrict (Bz : Set E)) := by
    have hm' : AEStronglyMeasurable HTilde
        (volume.restrict (ball z (2 * R) \ boundaryHyperplane n)) :=
      hHTilde_cont_off.aestronglyMeasurable
        (isOpen_ball.sdiff isClosed_boundaryHyperplane).measurableSet
    have hEq : volume.restrict (Bz : Set E) =
        volume.restrict (ball z (2 * R) \ boundaryHyperplane n) := by
      refine Measure.restrict_congr_set ?_
      rw [ae_eq_set]
      exact ⟨measure_mono_null (fun x hx => by by_contra h; exact hx.2 ⟨hx.1, h⟩)
        volume_boundaryHyperplane_eq_zero,
        measure_mono_null (fun x hx => absurd hx.1.1 hx.2) volume_boundaryHyperplane_eq_zero⟩
    rwa [hEq]
  have hH_lp : MemLp HTilde 2 (volume.restrict (Bz : Set E)) := by
    refine MemLp.of_bound hH_meas (((n : ℝ) + 2) * M_H) ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    exact hHTilde_norm x hx
  have hw1_weak : HasWeakFDerivOn volume Bz (hw_lp.toLp wTilde : E → ℝ)
      (fun x => innerSL ℝ ((hg_lp.toLp gTilde : E → E) x)) := by
    refine (hweak1.congr_ae hw_lp.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg_lp.coeFn_toLp] with x hx
    rw [hx]
  let W1 : Wkp volume Bz 2 1 := W1p.mk (hw_lp.toLp wTilde) (hg_lp.toLp gTilde) hw1_weak
  have hW1_eq : Wkp.iteratedGradient 0 W1 = hg_lp.toLp gTilde :=
    (Wkp.iteratedGradient_zero W1).trans (W1p.gradient_mk _ _ hw1_weak)
  have hW1_grad : (Wkp.iteratedGradient 0 W1 : E → E) =ᵐ[
      volume.restrict (Bz : Set E)] gTilde := by
    rw [hW1_eq]
    exact hg_lp.coeFn_toLp
  have hw2_weak : HasWeakFDerivOn volume Bz (Wkp.iteratedGradient 0 W1 : E → E)
      (hH_lp.toLp HTilde : E → E →L[ℝ] E) :=
    (hweak2.congr_ae hW1_grad.symm).congr_ae_deriv hH_lp.coeFn_toLp.symm
  let W : Wkp volume Bz 2 2 := Wkp.mk 0 W1 (hH_lp.toLp HTilde) hw2_weak
  have hW_eq : Wkp.iteratedGradient 1 W = hH_lp.toLp HTilde :=
    Wkp.iteratedGradient_mk 0 W1 (hH_lp.toLp HTilde) hw2_weak
  have hW_hess :
      (Wkp.iteratedGradient 1 W : E → E →L[ℝ] E) =ᵐ[volume.restrict (ball z (2 * R))]
        HTilde := by
    change (Wkp.iteratedGradient 1 W : E → E →L[ℝ] E) =ᵐ[volume.restrict (Bz : Set E)]
      HTilde
    rw [hW_eq]
    exact hH_lp.coeFn_toLp
  refine ⟨W, hW_hess, hHTilde_contAt_z, hHTilde_norm, htr_bound, ?_⟩
  filter_upwards [hW_hess] with x hx
  rw [hx, traceCLM_apply,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [EuclideanSpace.basisFun_apply, HTilde]
  · intro j _ hji; simp [Matrix.one_apply_ne' hji]
  · intro h; exact absurd (Finset.mem_univ _) h

end OddReflectionW22

end TauCeti.PDE
