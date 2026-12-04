/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.ProperBallMap.Basic
public import Mathlib.Topology.Maps.Proper.Basic

import PaperLib.Analysis.SeveralComplexVariables.ProperBallMap.BoundaryModulusApprox
import PaperLib.Analysis.SeveralComplexVariables.ProperBallMap.ReynoldsSeparation
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Analysis.Complex.UniformLimit

/-!
# The Løw–Lichtblau Invariant Boundary-Modulus Theorem and Finite Group Realization

This module proves the Løw–Lichtblau invariant continuous boundary-modulus theorem
(`PaperLib.ProperBallMap.loew_lichtblau_exists_invariant_boundaryModulus`) on
`EuclideanSpace ℂ (Fin n)` (`1 ≤ n`) under standard Lean axioms, derives Løw's classical
boundary-modulus theorem (`PaperLib.ProperBallMap.loew_exists_boundaryModulus`) and Lichtblau's
realization of every finite subgroup `G₀ ≤ Matrix.unitaryGroup (Fin n) ℂ` as the exact unitary
invariant subgroup of a proper holomorphic ball map continuous on the closed unit ball
(`PaperLib.ProperBallMap.lichtblau_exists_proper_ball_map_unitaryInvariantSubgroup_eq`), and
proves three base-case and hypothesis-sharpness theorems:

1. **Constant positive boundary modulus**
   (`PaperLib.ProperBallMap.exists_invariant_boundaryModulus_const`): realization under standard
   Lean axioms for `φ(ζ) = c > 0` and any `n : ℕ`, `G₀ ≤ U(n)`.
2. **Sharpness of strict positivity**
   (`PaperLib.ProperBallMap.not_exists_boundaryModulus_of_vanishing_cap`): for `1 ≤ n`, the
   continuous nonnegative cap function `φ(ζ) = max 0 (Re(ζ₀) - 1/2)` with `φ(e₀) = 1/2 > 0`
   cannot be realized as `‖h ζ‖` on `Metric.sphere 0 1` by any ball-algebra map
   `h : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin M)`.
3. **Sharpness of group finiteness**
   (`PaperLib.ProperBallMap.not_exists_invariant_boundaryModulus_of_infinite_compact`): on
   `n = 2`, the infinite compact circle subgroup
   `PaperLib.ProperBallMap.firstCoordCircleSubgroup ≤ U(2)` and strictly positive continuous
   invariant function `φ(z) = 1 + ‖z 0‖²` admit no `G₀`-invariant ball-algebra realization.

## Main definitions

* `PaperLib.ProperBallMap.firstCoordCircleUnitary`,
  `PaperLib.ProperBallMap.firstCoordCircleSubgroup`: compact infinite circle subgroup in `U(2)`.

## Main results

* `PaperLib.ProperBallMap.loew_lichtblau_exists_invariant_boundaryModulus`: existence of
  `G₀`-invariant ball-algebra maps with prescribed positive continuous modulus on
  `Metric.sphere 0 1`.
* `PaperLib.ProperBallMap.loew_exists_boundaryModulus`: specialization to `G₀ = ⊥`.
* `PaperLib.ProperBallMap.lichtblau_exists_proper_ball_map_unitaryInvariantSubgroup_eq`:
  realization of any finite `G₀ ≤ Matrix.unitaryGroup (Fin n) ℂ` as
  `PaperLib.ProperBallMap.unitaryInvariantSubgroup f` for a proper holomorphic ball map
  continuous up to the boundary.
* `PaperLib.ProperBallMap.exists_invariant_boundaryModulus_const`: constant positive modulus
  base case.
* `PaperLib.ProperBallMap.not_exists_boundaryModulus_of_vanishing_cap`: sharpness counterexample
  when strict positivity on `Metric.sphere 0 1` is relaxed to nonnegativity.
* `PaperLib.ProperBallMap.not_exists_invariant_boundaryModulus_of_infinite_compact`: sharpness
  counterexample when finiteness of `G₀` is relaxed to compactness.
-/

public section

open Filter Function Metric Set
open scoped Matrix Topology

namespace PaperLib.ProperBallMap

/-! ### 1. The Løw–Lichtblau invariant boundary-modulus theorem and corollaries -/

section PillarAndCorollaries

/-- **Løw–Lichtblau Invariant Boundary-Modulus Theorem**: for `1 ≤ n`, any finite subgroup
`G₀ ≤ Matrix.unitaryGroup (Fin n) ℂ`, and any continuous strictly positive `G₀`-invariant function
`φ : EuclideanSpace ℂ (Fin n) → ℝ` on the unit sphere `Metric.sphere 0 1`, there exist `M ≥ 1` and
a `G₀`-invariant map `h : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin M)` continuous on
`Metric.closedBall 0 1` and complex differentiable on `Metric.ball 0 1` satisfying
`‖h ζ‖ = φ ζ` for every `ζ ∈ Metric.sphere 0 1`.

References: E. Løw, *Embeddings and proper holomorphic maps of strictly pseudoconvex domains into
polydiscs and balls*, Math. Z. 190 (1985), no. 3, 401–410, Theorem 1; D. Lichtblau, *Invariant
proper holomorphic maps between balls*, Ph.D. Thesis, University of Illinois at Urbana-Champaign
(1991), Theorem 4.3.4. -/
theorem loew_lichtblau_exists_invariant_boundaryModulus {n : ℕ} (hn : 1 ≤ n)
    (G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
    (hG₀ : (G₀ : Set (Matrix.unitaryGroup (Fin n) ℂ)).Finite)
    {φ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hφ_cont : ContinuousOn φ (Metric.sphere 0 1))
    (hφ_pos : ∀ ζ ∈ Metric.sphere 0 1, 0 < φ ζ)
    (hφ_inv : ∀ U ∈ G₀, ∀ ζ ∈ Metric.sphere 0 1,
      φ (unitaryLinearIsometryEquiv U ζ) = φ ζ) :
    ∃ (M : ℕ) (h : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin M)),
      1 ≤ M ∧
      ContinuousOn h (Metric.closedBall 0 1) ∧
      DifferentiableOn ℂ h (Metric.ball 0 1) ∧
      (∀ U ∈ G₀, ∀ z ∈ Metric.closedBall 0 1, h (unitaryLinearIsometryEquiv U z) = h z) ∧
      ∀ ζ ∈ Metric.sphere 0 1, ‖h ζ‖ = φ ζ := by
  classical
  obtain ⟨M, θ, hM_pos, hθ_pos, hθ_lt1, hstep⟩ :=
    exists_invariant_boundaryModulus_step hn G₀ hG₀
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  have h1θ_lt1 : 1 - θ < 1 := by linarith
  have hS_ne : (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1).Nonempty :=
    ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ), by simp⟩
  obtain ⟨ζMax, hζMax_sp, hζMax_le⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℂ (Fin n)) 1).exists_isMaxOn hS_ne (hφ_cont.pow 2)
  let μ₀ : ℝ := φ ζMax ^ 2
  have hμ₀_pos : 0 < μ₀ := sq_pos_of_pos (hφ_pos ζMax hζMax_sp)
  let Inv : ℕ → (EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin M)) → Prop :=
    fun k f ↦
      Differentiable ℂ f ∧
      (∀ U ∈ G₀, ∀ z, f (unitaryLinearIsometryEquiv U z) = f z) ∧
      (∀ ζ ∈ Metric.sphere 0 1, ‖f ζ‖ < φ ζ) ∧
      ∀ ζ ∈ Metric.sphere 0 1, φ ζ ^ 2 - ‖f ζ‖ ^ 2 ≤ (1 - θ) ^ k * μ₀
  let nextStep : ∀ (k : ℕ) (s : { f // Inv k f }),
      { g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin M) //
        Inv (k + 1) (fun z ↦ s.1 z + g z) ∧
        (∀ U ∈ G₀, ∀ z, g (unitaryLinearIsometryEquiv U z) = g z) ∧
        ∀ z ∈ Metric.closedBall 0 1,
          ‖g z‖ ≤ (1 / 4 : ℝ) * Real.sqrt ((1 - θ) ^ k * μ₀) } := fun k s ↦ by
    have hμk_pos : 0 < (1 - θ) ^ k * μ₀ := mul_pos (pow_pos h1θ_pos k) hμ₀_pos
    have hex := hstep s.1 φ ((1 - θ) ^ k * μ₀) s.2.1 s.2.2.1 hφ_cont hφ_inv
      s.2.2.2.1 hμk_pos s.2.2.2.2
    let g := Classical.choose hex
    have hg := Classical.choose_spec hex
    refine ⟨g, ⟨s.2.1.add hg.1,
      fun U hU z ↦ congrArg₂ (· + ·) (s.2.2.1 U hU z) (hg.2.1 U hU z),
      hg.2.2.1, fun ζ hζ ↦ ?_⟩, hg.2.1, hg.2.2.2.2⟩
    · calc
        φ ζ ^ 2 - ‖s.1 ζ + g ζ‖ ^ 2 ≤ (1 - θ) * ((1 - θ) ^ k * μ₀) := hg.2.2.2.1 ζ hζ
        _ = (1 - θ) ^ (k + 1) * μ₀ := by rw [pow_succ']; ring
  let iter : ∀ k : ℕ, { f // Inv k f } :=
    Nat.rec
      ⟨0, differentiable_const 0, fun _ _ _ ↦ rfl,
        fun ζ hζ ↦ by simpa using hφ_pos ζ hζ,
        fun ζ hζ ↦ by simpa [μ₀] using hζMax_le hζ⟩
      fun k s ↦ ⟨fun z ↦ s.1 z + (nextStep k s).1 z, (nextStep k s).2.1⟩
  let gSeq : ℕ → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin M) :=
    fun k ↦ (nextStep k (iter k)).1
  have hsum_eq : ∀ (k : ℕ) (z : EuclideanSpace ℂ (Fin n)),
      (∑ i ∈ Finset.range k, gSeq i z) = (iter k).1 z := by
    intro k z
    induction k with
    | zero => simp [iter]
    | succ k ih => rw [Finset.sum_range_succ, ih]
  let q : ℝ := Real.sqrt (1 - θ)
  have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
  have hq_lt1 : q < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt h1θ_pos.le h1θ_lt1
  let maj : ℕ → ℝ := fun k ↦ ((1 / 4 : ℝ) * Real.sqrt μ₀) * q ^ k
  have hmaj_sum : Summable maj :=
    (summable_geometric_of_lt_one hq_nn hq_lt1).mul_left ((1 / 4 : ℝ) * Real.sqrt μ₀)
  have hsqrt_pow : ∀ k : ℕ, Real.sqrt ((1 - θ) ^ k) = q ^ k := fun k ↦ by
    rw [← Real.sqrt_sq (pow_nonneg hq_nn k), ← pow_mul, mul_comm, pow_mul,
      Real.sq_sqrt h1θ_pos.le]
  have hgSeq_le : ∀ (k : ℕ) (z : EuclideanSpace ℂ (Fin n)),
      z ∈ Metric.closedBall 0 1 → ‖gSeq k z‖ ≤ maj k := by
    intro k z hz
    calc
      ‖gSeq k z‖ ≤ (1 / 4 : ℝ) * Real.sqrt ((1 - θ) ^ k * μ₀) :=
        (nextStep k (iter k)).2.2.2 z hz
      _ = ((1 / 4 : ℝ) * Real.sqrt μ₀) * q ^ k := by
        rw [Real.sqrt_mul (pow_nonneg h1θ_pos.le k), hsqrt_pow k]
        ring
  let h : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin M) :=
    fun z ↦ ∑' k : ℕ, gSeq k z
  have hunif_raw : TendstoUniformlyOn
      (fun k z ↦ ∑ i ∈ Finset.range k, gSeq i z) h atTop (Metric.closedBall 0 1) :=
    tendstoUniformlyOn_tsum_nat hmaj_sum hgSeq_le
  have hunif : TendstoUniformlyOn (fun k ↦ (iter k).1) h atTop (Metric.closedBall 0 1) :=
    hunif_raw.congr (Filter.Eventually.of_forall fun k z _ ↦ hsum_eq k z)
  have hh_cont : ContinuousOn h (Metric.closedBall 0 1) :=
    hunif.continuousOn
      (Filter.Eventually.of_forall fun k ↦ (iter k).2.1.continuous.continuousOn).frequently
  have hh_holo : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    (hunif.mono ball_subset_closedBall).differentiableOn
      (Filter.Eventually.of_forall fun k ↦ (iter k).2.1.differentiableOn) isOpen_ball
  have hh_inv : ∀ U ∈ G₀, ∀ z ∈ Metric.closedBall 0 1,
      h (unitaryLinearIsometryEquiv U z) = h z := by
    intro U hU z _
    dsimp only [h]
    congr 1
    ext k : 1
    exact (nextStep k (iter k)).2.2.1 U hU z
  have hh_sphere : ∀ ζ ∈ Metric.sphere 0 1, ‖h ζ‖ = φ ζ := by
    intro ζ hζ
    have htend_pt : Tendsto (fun k ↦ (iter k).1 ζ) atTop (𝓝 (h ζ)) :=
      hunif.tendsto_at (sphere_subset_closedBall hζ)
    have htend_norm_sq : Tendsto (fun k ↦ ‖(iter k).1 ζ‖ ^ 2) atTop (𝓝 (‖h ζ‖ ^ 2)) :=
      ((continuous_norm.pow 2).tendsto (h ζ)).comp htend_pt
    have htend_geom : Tendsto (fun k ↦ (1 - θ) ^ k * μ₀) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1θ_pos.le h1θ_lt1).mul_const μ₀
    have htend_def : Tendsto (fun k ↦ φ ζ ^ 2 - ‖(iter k).1 ζ‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_geom
        (fun k ↦ by
          have hlt := (iter k).2.2.2.1 ζ hζ
          have hnn := norm_nonneg ((iter k).1 ζ)
          have hsq : ‖(iter k).1 ζ‖ ^ 2 < φ ζ ^ 2 := sq_lt_sq' (by linarith) hlt
          linarith)
        (fun k ↦ (iter k).2.2.2.2 ζ hζ)
    have htend_φsq : Tendsto (fun k ↦ ‖(iter k).1 ζ‖ ^ 2) atTop (𝓝 (φ ζ ^ 2)) := by
      have hsub := tendsto_const_nhds (x := φ ζ ^ 2).sub htend_def
      simpa using hsub
    have hsq_eq : ‖h ζ‖ ^ 2 = φ ζ ^ 2 := tendsto_nhds_unique htend_norm_sq htend_φsq
    have hφζ_pos : 0 < φ ζ := hφ_pos ζ hζ
    nlinarith [norm_nonneg (h ζ)]
  exact ⟨M, h, hM_pos, hh_cont, hh_holo, hh_inv, hh_sphere⟩

/-- **Løw's Continuous Boundary-Modulus Theorem (1985)**: for `1 ≤ n` and any continuous strictly
positive function `φ` on `Metric.sphere 0 1`, there exist `M ≥ 1` and a map
`h : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin M)` continuous on `Metric.closedBall 0 1`
and complex differentiable on `Metric.ball 0 1` such that `‖h ζ‖ = φ ζ` on `Metric.sphere 0 1`. -/
theorem loew_exists_boundaryModulus {n : ℕ} (hn : 1 ≤ n)
    {φ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hφ_cont : ContinuousOn φ (Metric.sphere 0 1))
    (hφ_pos : ∀ ζ ∈ Metric.sphere 0 1, 0 < φ ζ) :
    ∃ (M : ℕ) (h : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin M)),
      1 ≤ M ∧
      ContinuousOn h (Metric.closedBall 0 1) ∧
      DifferentiableOn ℂ h (Metric.ball 0 1) ∧
      ∀ ζ ∈ Metric.sphere 0 1, ‖h ζ‖ = φ ζ := by
  have hbot_fin :
      (((⊥ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) :
        Set (Matrix.unitaryGroup (Fin n) ℂ))).Finite := by
    rw [Subgroup.coe_bot]
    exact Set.finite_singleton 1
  have hbot_inv :
      ∀ U ∈ (⊥ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)),
        ∀ ζ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          φ (unitaryLinearIsometryEquiv U ζ) = φ ζ := by
    intro U hU ζ _
    rw [Subgroup.mem_bot.mp hU]
    simp
  obtain ⟨M, h, hM, hh_cont, hh_holo, _, hh_sp⟩ :=
    loew_lichtblau_exists_invariant_boundaryModulus hn ⊥ hbot_fin hφ_cont hφ_pos hbot_inv
  exact ⟨M, h, hM, hh_cont, hh_holo, hh_sp⟩

/-- **Lichtblau's Finite Unitary Subgroup Realization Theorem**: for every `n : ℕ` and every finite
subgroup `G₀ ≤ Matrix.unitaryGroup (Fin n) ℂ`, there exist `N ≥ 1` and a map
`f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N)` continuous on `Metric.closedBall 0 1`
and complex differentiable on `Metric.ball 0 1` that maps `Metric.ball 0 1` properly into
`Metric.ball 0 1`, satisfies `unitaryInvariantSubgroup f = G₀`, and has `0` as the unique point of
`Metric.ball 0 1` sent to `f 0`. -/
theorem lichtblau_exists_proper_ball_map_unitaryInvariantSubgroup_eq (n : ℕ)
    (G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
    (hG₀ : (G₀ : Set (Matrix.unitaryGroup (Fin n) ℂ)).Finite) :
    ∃ (N : ℕ) (f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N))
      (hf : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1)),
      1 ≤ N ∧
      ContinuousOn f (Metric.closedBall 0 1) ∧
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      IsProperMap (hf.restrict f (Metric.ball 0 1) (Metric.ball 0 1)) ∧
      unitaryInvariantSubgroup f = G₀ ∧
      ∀ z ∈ Metric.ball 0 1, f z = f 0 → z = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let f : EuclideanSpace ℂ (Fin 0) → EuclideanSpace ℂ (Fin 1) := fun _ ↦ 0
    have hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) :=
      fun _ _ ↦ mem_ball_self zero_lt_one
    refine ⟨1, f, hf_maps, le_rfl, continuous_const.continuousOn,
      (differentiable_const 0).differentiableOn, ?_, ?_, ?_⟩
    · have hF_cont : Continuous (hf_maps.restrict f (Metric.ball 0 1) (Metric.ball 0 1)) :=
        continuous_const.continuousOn.mapsToRestrict hf_maps
      refine isProperMap_iff_isCompact_preimage.mpr ⟨hF_cont, fun K hK ↦ ?_⟩
      exact (hK.isClosed.preimage hF_cont).isCompact
    · ext U
      have hU1 : U = 1 := by
        ext i
        exact Fin.elim0 i
      subst hU1
      simp [G₀.one_mem]
    · intro z _ _
      ext i
      exact Fin.elim0 i
  · obtain ⟨K, _, P, hK, _, _, hP_diff, hP_norm, hP_sep⟩ :=
      exists_reynolds_orbit_separating_polyMap n G₀ hG₀
    let φ : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ Real.sqrt (1 - ‖P z‖ ^ 2)
    have hφ_cont : ContinuousOn φ (Metric.sphere 0 1) :=
      (Real.continuous_sqrt.comp
        (continuous_const.sub (hP_diff.continuous.norm.pow 2))).continuousOn
    have hφ_pos : ∀ ζ ∈ Metric.sphere 0 1, 0 < φ ζ := by
      intro ζ hζ
      have hPζ : ‖P ζ‖ ≤ 1 / 2 := hP_norm ζ (sphere_subset_closedBall hζ)
      have hPζ_nn : 0 ≤ ‖P ζ‖ := norm_nonneg _
      exact Real.sqrt_pos.mpr (by nlinarith)
    have hφ_inv : ∀ U ∈ G₀, ∀ ζ ∈ Metric.sphere 0 1,
        φ (unitaryLinearIsometryEquiv U ζ) = φ ζ := by
      intro U hU ζ _
      have hPU : P (unitaryLinearIsometryEquiv U ζ) = P ζ :=
        ((hP_sep ζ (unitaryLinearIsometryEquiv U ζ)).mpr ⟨U, hU, rfl⟩).symm
      simp [φ, hPU]
    obtain ⟨M, h, hM, hh_cont, hh_holo, hh_inv, hh_sp⟩ :=
      loew_lichtblau_exists_invariant_boundaryModulus hn G₀ hG₀ hφ_cont hφ_pos hφ_inv
    obtain ⟨hf_cont, hf_holo, _, hf_maps, hf_prop, hf_grp, hf_zero⟩ :=
      properBallMap_of_orbitSeparating_and_boundaryModulus hn hG₀
        hP_diff.continuous.continuousOn hP_diff.differentiableOn hP_norm
        (fun z _ w _ ↦ hP_sep z w) hh_cont hh_holo hh_inv hh_sp
    exact ⟨K + M, fun z ↦ euclideanDirectSum (P z) (h z), hf_maps, by omega,
      hf_cont, hf_holo, hf_prop, hf_grp, hf_zero⟩

end PillarAndCorollaries

/-! ### 2. Base case and hypothesis-sharpness counterexamples (under standard Lean axioms) -/

section StandardLeanAxiomsWitnesses

/-- **Base Case (under standard Lean axioms)**: any constant positive boundary modulus `c > 0` is
  unconditionally
realized in dimension `M = 1` for every `n : ℕ` and every subgroup
`G₀ ≤ Matrix.unitaryGroup (Fin n) ℂ`. -/
theorem exists_invariant_boundaryModulus_const (n : ℕ)
    (G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) {c : ℝ} (hc : 0 < c) :
    ∃ (M : ℕ) (h : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin M)),
      1 ≤ M ∧
      ContinuousOn h (Metric.closedBall 0 1) ∧
      DifferentiableOn ℂ h (Metric.ball 0 1) ∧
      (∀ U ∈ G₀, ∀ z ∈ Metric.closedBall 0 1, h (unitaryLinearIsometryEquiv U z) = h z) ∧
      ∀ ζ ∈ Metric.sphere 0 1, ‖h ζ‖ = c := by
  let v : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (c : ℂ))
  have hv_norm : ‖v‖ = c := by
    have hsq : ‖v‖ ^ 2 = c ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [v, Complex.norm_real, Real.norm_of_nonneg hc.le]
    nlinarith [norm_nonneg v]
  refine ⟨1, fun _ ↦ v, le_rfl, continuous_const.continuousOn,
    (differentiable_const v).differentiableOn, fun _ _ _ _ ↦ rfl, fun _ _ ↦ hv_norm⟩

/-- **Sharpness of strict positivity**: for `1 ≤ n`, the continuous nonnegative function
`φ(ζ) = max 0 ((ζ ⟨0, hn⟩).re - 1 / 2)` on `Metric.sphere 0 1` satisfies
`φ (EuclideanSpace.single ⟨0, hn⟩ 1) = 1 / 2 > 0`, yet admits no `M : ℕ` and ball-algebra map
`h : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin M)` with `‖h ζ‖ = φ ζ` on
`Metric.sphere 0 1`. -/
theorem not_exists_boundaryModulus_of_vanishing_cap {n : ℕ} (hn : 1 ≤ n) :
    let i₀ : Fin n := ⟨0, hn⟩
    let φ : EuclideanSpace ℂ (Fin n) → ℝ := fun ζ ↦ max 0 ((ζ i₀).re - 1 / 2)
    ContinuousOn φ (Metric.sphere 0 1) ∧
      (∀ ζ ∈ Metric.sphere 0 1, 0 ≤ φ ζ) ∧
      0 < φ (EuclideanSpace.single i₀ 1) ∧
      ¬ ∃ (M : ℕ) (h : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin M)),
        ContinuousOn h (Metric.closedBall 0 1) ∧
        DifferentiableOn ℂ h (Metric.ball 0 1) ∧
        ∀ ζ ∈ Metric.sphere 0 1, ‖h ζ‖ = φ ζ := by
  intro i₀ φ
  let e₀ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i₀ (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_sp : e₀ ∈ Metric.sphere 0 1 := by simp [he₀_norm]
  have he₀_i₀ : e₀ i₀ = 1 := by simp [e₀]
  have hφ_cont : ContinuousOn φ (Metric.sphere 0 1) := by
    have hre : Continuous (fun ζ : EuclideanSpace ℂ (Fin n) ↦ (ζ i₀).re) :=
      Complex.continuous_re.comp
        (EuclideanSpace.proj i₀ : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).continuous
    exact (continuous_const.max (hre.sub continuous_const)).continuousOn
  have hφ_nn : ∀ ζ ∈ Metric.sphere 0 1, 0 ≤ φ ζ := fun _ _ ↦ le_max_left 0 _
  have hφ_e₀ : φ e₀ = 1 / 2 := by
    simp [φ, he₀_i₀]
    norm_num
  refine ⟨hφ_cont, hφ_nn, by linarith, ?_⟩
  rintro ⟨M, h, hh_cont, hh_holo, hh_sp⟩
  have hh_e₀_zero : h e₀ = 0 := by
    ext j
    let ιL : ℂ →L[ℂ] EuclideanSpace ℂ (Fin n) :=
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) e₀
    have hι_apply : ∀ w : ℂ, ιL w = w • e₀ := fun w ↦ by simp [ιL]
    have hι_norm : ∀ w : ℂ, ‖ιL w‖ = ‖w‖ := fun w ↦ by
      rw [hι_apply, norm_smul, he₀_norm, mul_one]
    have hι_ball : Set.MapsTo ιL (Metric.ball 0 1) (Metric.ball 0 1) := fun w hw ↦ by
      simpa [mem_ball_zero_iff, hι_norm] using hw
    have hι_cb : Set.MapsTo ιL (Metric.closedBall 0 1) (Metric.closedBall 0 1) := fun w hw ↦ by
      simpa [mem_closedBall_zero_iff, hι_norm] using hw
    let f : ℂ → ℂ := fun w ↦ h (ιL w) j
    have hf_cont : ContinuousOn f (Metric.closedBall 0 1) := by
      have hcomp : ContinuousOn (fun w : ℂ ↦ h (ιL w)) (Metric.closedBall 0 1) :=
        hh_cont.comp ιL.continuous.continuousOn hι_cb
      exact ((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin M) →L[ℂ] ℂ).continuous.comp_continuousOn
        hcomp).congr fun w _ ↦ rfl
    have hf_holo : DifferentiableOn ℂ f (Metric.ball 0 1) :=
      (differentiableOn_piLp 2).mp (hh_holo.comp ιL.differentiable.differentiableOn hι_ball) j
    let ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hω_norm_sq : ‖ω‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      nlinarith [hsq3]
    have hω_norm : ‖ω‖ = 1 := by nlinarith [norm_nonneg ω]
    have hω_ne : ω ≠ 0 := fun h0 ↦ by simp [h0] at hω_norm
    have hω_sum : 1 + ω + ω ^ 2 = 0 := by
      apply Complex.ext
      · simp only [ω, sq, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.zero_re]
        nlinarith [hsq3]
      · simp only [ω, sq, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.zero_im]
        ring
    let rot : ℂ → ℂ →L[ℂ] ℂ := fun c ↦ c • (1 : ℂ →L[ℂ] ℂ)
    have hrot_ball : ∀ c : ℂ, ‖c‖ = 1 → Set.MapsTo (rot c) (Metric.ball 0 1) (Metric.ball 0 1) :=
      fun c hc w hw ↦ by simpa [rot, mem_ball_zero_iff, hc] using hw
    have hrot_cb : ∀ c : ℂ, ‖c‖ = 1 →
        Set.MapsTo (rot c) (Metric.closedBall 0 1) (Metric.closedBall 0 1) :=
      fun c hc w hw ↦ by simpa [rot, mem_closedBall_zero_iff, hc] using hw
    have hω2_norm : ‖ω ^ 2‖ = 1 := by simp [hω_norm]
    let f₁ : ℂ → ℂ := fun w ↦ f (ω * w)
    let f₂ : ℂ → ℂ := fun w ↦ f (ω ^ 2 * w)
    have hf₁_cont : ContinuousOn f₁ (Metric.closedBall 0 1) :=
      (hf_cont.comp (rot ω).continuous.continuousOn (hrot_cb ω hω_norm)).congr fun w _ ↦ by
        simp [f₁, rot]
    have hf₂_cont : ContinuousOn f₂ (Metric.closedBall 0 1) :=
      (hf_cont.comp (rot (ω ^ 2)).continuous.continuousOn (hrot_cb (ω ^ 2) hω2_norm)).congr
        fun w _ ↦ by simp [f₂, rot]
    have hf₁_holo : DifferentiableOn ℂ f₁ (Metric.ball 0 1) :=
      (hf_holo.comp (rot ω).differentiable.differentiableOn (hrot_ball ω hω_norm)).congr
        fun w _ ↦ by simp [f₁, rot]
    have hf₂_holo : DifferentiableOn ℂ f₂ (Metric.ball 0 1) :=
      (hf_holo.comp (rot (ω ^ 2)).differentiable.differentiableOn
        (hrot_ball (ω ^ 2) hω2_norm)).congr fun w _ ↦ by simp [f₂, rot]
    let g : ℂ → ℂ := fun w ↦ f w * f₁ w * f₂ w
    have hg_cont : ContinuousOn g (Metric.closedBall 0 1) :=
      (hf_cont.mul hf₁_cont).mul hf₂_cont
    have hg_holo : DifferentiableOn ℂ g (Metric.ball 0 1) :=
      (hf_holo.fun_mul hf₁_holo).fun_mul hf₂_holo
    have hf_vanish_of_re_le : ∀ u : ℂ, ‖u‖ = 1 → u.re ≤ 0 → f u = 0 := by
      intro u hu hure
      have hu_sp : ιL u ∈ Metric.sphere 0 1 := by
        rw [mem_sphere_zero_iff_norm, hι_norm, hu]
      have hu_coord : (ιL u i₀).re = u.re := by
        rw [hι_apply, PiLp.smul_apply, he₀_i₀, smul_eq_mul, mul_one]
      have hφ_u : φ (ιL u) = 0 := by
        simp only [φ, hu_coord, max_eq_left_iff]
        linarith
      have hnorm0 : ‖h (ιL u)‖ = 0 := (hh_sp (ιL u) hu_sp).trans hφ_u
      have hh0 : h (ιL u) = 0 := norm_eq_zero.mp hnorm0
      simp [f, hh0]
    have hg_sp : ∀ w ∈ Metric.sphere (0 : ℂ) 1, g w = 0 := by
      intro w hw
      rw [mem_sphere_zero_iff_norm] at hw
      have hre_sum : w.re + (ω * w).re + (ω ^ 2 * w).re = 0 := by
        have hmul0 : (1 + ω + ω ^ 2) * w = 0 := by rw [hω_sum, zero_mul]
        have hre0 := congrArg Complex.re hmul0
        simpa [add_mul, Complex.add_re] using hre0
      have hle : w.re ≤ 0 ∨ (ω * w).re ≤ 0 ∨ (ω ^ 2 * w).re ≤ 0 := by
        by_contra! hpos
        linarith
      rcases hle with hw0 | hωw0 | hω2w0
      · simp [g, hf_vanish_of_re_le w hw hw0]
      · have h1 : ‖ω * w‖ = 1 := by simp [hω_norm, hw]
        simp [g, f₁, hf_vanish_of_re_le (ω * w) h1 hωw0]
      · have h2 : ‖ω ^ 2 * w‖ = 1 := by simp [hω_norm, hw]
        simp [g, f₂, hf_vanish_of_re_le (ω ^ 2 * w) h2 hω2w0]
    have hg_diffCont : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) 1) :=
      ⟨hg_holo, by rwa [closure_ball (0 : ℂ) one_ne_zero]⟩
    have hg_ball : ∀ w ∈ Metric.ball (0 : ℂ) 1, g w = 0 := by
      intro w hw
      have hw_cl : w ∈ closure (Metric.ball (0 : ℂ) 1) := subset_closure hw
      have hle0 : ‖g w‖ ≤ 0 :=
        Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg_diffCont
          (fun ζ hζ ↦ by
            rw [frontier_ball (0 : ℂ) one_ne_zero] at hζ
            simp [hg_sp ζ hζ]) hw_cl
      exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
    have hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 1) :=
      (Complex.analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hf_holo
    have hf₁_an : AnalyticOnNhd ℂ f₁ (Metric.ball 0 1) :=
      (Complex.analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hf₁_holo
    have hf₂_an : AnalyticOnNhd ℂ f₂ (Metric.ball 0 1) :=
      (Complex.analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hf₂_holo
    have hpre : IsPreconnected (Metric.ball (0 : ℂ) 1) := (convex_ball 0 1).isPreconnected
    have hf_zero_ball : ∀ w ∈ Metric.ball (0 : ℂ) 1, f w = 0 := by
      rcases (hf_an.mul hf₁_an).eq_zero_or_eq_zero_of_mul_eq_zero hf₂_an hg_ball hpre with
        hf01 | hf20
      · rcases hf_an.eq_zero_or_eq_zero_of_mul_eq_zero hf₁_an hf01 hpre with hf0 | hf10
        · exact hf0
        · intro w hw
          have hmem : ω⁻¹ * w ∈ Metric.ball (0 : ℂ) 1 := by
            simpa [mem_ball_zero_iff, hω_norm] using hw
          simpa [f₁, mul_inv_cancel_left₀ hω_ne] using hf10 (ω⁻¹ * w) hmem
      · intro w hw
        have hω2_ne : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω_ne
        have hmem : (ω ^ 2)⁻¹ * w ∈ Metric.ball (0 : ℂ) 1 := by
          simpa [mem_ball_zero_iff, hω_norm] using hw
        simpa [f₂, mul_inv_cancel_left₀ hω2_ne] using hf20 ((ω ^ 2)⁻¹ * w) hmem
    have hf_zero_cb : Set.EqOn f 0 (Metric.closedBall (0 : ℂ) 1) := by
      have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall (0 : ℂ) 1 :=
        closure_ball (0 : ℂ) one_ne_zero
      rw [← hcl]
      exact (show Set.EqOn f 0 (Metric.ball 0 1) from hf_zero_ball).of_subset_closure
        (hcl ▸ hf_cont) continuousOn_const subset_closure Subset.rfl
    have hf1 : f 1 = 0 := hf_zero_cb (by simp)
    simpa [f, hι_apply] using hf1
  have hnorm_e₀ := hh_sp e₀ he₀_sp
  rw [hh_e₀_zero, norm_zero, hφ_e₀] at hnorm_e₀
  norm_num at hnorm_e₀

/-- The unitary matrix $\mathrm{diag}(u, 1) \in \mathrm{U}(2)$ for `u : ℂ` with `‖u‖ = 1`. -/
def firstCoordCircleUnitary (u : ℂ) (hu : ‖u‖ = 1) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal ![u, 1], diagonal_mem_unitaryGroup _ fun i ↦ by
    fin_cases i
    · exact hu
    · simp⟩

@[simp]
theorem firstCoordCircleUnitary_val (u : ℂ) (hu : ‖u‖ = 1) :
    (firstCoordCircleUnitary u hu).1 = Matrix.diagonal ![u, 1] := by
  rfl

/-- The compact circle subgroup $\{\mathrm{diag}(u, 1) : |u| = 1\} \le \mathrm{U}(2)$. -/
def firstCoordCircleSubgroup : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) where
  carrier := {U | ∃ (u : ℂ) (hu : ‖u‖ = 1), U = firstCoordCircleUnitary u hu}
  one_mem' := ⟨1, norm_one, by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp⟩
  mul_mem' := by
    rintro _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩
    refine ⟨u₁ * u₂, by simp [hu₁, hu₂], ?_⟩
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  inv_mem' := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨star u, by simp [hu], ?_⟩
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- **Sharpness of group finiteness**: on `n = 2`, the subgroup
`PaperLib.ProperBallMap.firstCoordCircleSubgroup ≤ Matrix.unitaryGroup (Fin 2) ℂ` is compact and
infinite, and the function `φ(z) = 1 + ‖z 0‖ ^ 2` is continuous, strictly positive, and
`firstCoordCircleSubgroup`-invariant on `Metric.sphere 0 1`, yet admits no `M : ℕ` and
`firstCoordCircleSubgroup`-invariant ball-algebra map `h` with `‖h ζ‖ = φ ζ` on
`Metric.sphere 0 1`. -/
theorem not_exists_invariant_boundaryModulus_of_infinite_compact :
    let G₀ := firstCoordCircleSubgroup
    let φ : EuclideanSpace ℂ (Fin 2) → ℝ := fun z ↦ 1 + ‖z 0‖ ^ 2
    IsCompact (G₀ : Set (Matrix.unitaryGroup (Fin 2) ℂ)) ∧
      ¬ (G₀ : Set (Matrix.unitaryGroup (Fin 2) ℂ)).Finite ∧
      ContinuousOn φ (Metric.sphere 0 1) ∧
      (∀ ζ ∈ Metric.sphere 0 1, 0 < φ ζ) ∧
      (∀ U ∈ G₀, ∀ ζ ∈ Metric.sphere 0 1, φ (unitaryLinearIsometryEquiv U ζ) = φ ζ) ∧
      ¬ ∃ (M : ℕ) (h : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin M)),
        ContinuousOn h (Metric.closedBall 0 1) ∧
        DifferentiableOn ℂ h (Metric.ball 0 1) ∧
        (∀ U ∈ G₀, ∀ z ∈ Metric.closedBall 0 1, h (unitaryLinearIsometryEquiv U z) = h z) ∧
        ∀ ζ ∈ Metric.sphere 0 1, ‖h ζ‖ = φ ζ := by
  intro G₀ φ
  let emb : ↥(Metric.sphere (0 : ℂ) 1) → Matrix.unitaryGroup (Fin 2) ℂ :=
    fun s ↦ firstCoordCircleUnitary s.1 (mem_sphere_zero_iff_norm.mp s.2)
  have hemb_cont : Continuous emb := by
    refine Continuous.subtype_mk ?_ _
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [continuous_subtype_val, continuous_const]
  have hrange_eq : Set.range emb = (G₀ : Set (Matrix.unitaryGroup (Fin 2) ℂ)) := by
    ext U
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, mem_sphere_zero_iff_norm.mp s.2, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, mem_sphere_zero_iff_norm.mpr hu⟩, rfl⟩
  have hG₀_compact : IsCompact (G₀ : Set (Matrix.unitaryGroup (Fin 2) ℂ)) := by
    rw [← hrange_eq]
    have : CompactSpace ↥(Metric.sphere (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    exact isCompact_range hemb_cont
  have hG₀_inf : ¬ (G₀ : Set (Matrix.unitaryGroup (Fin 2) ℂ)).Finite := by
    intro hfin
    let stereo : ℕ → ℂ := fun k ↦
      let t : ℝ := (k : ℝ) + 1
      ⟨(1 - t ^ 2) / (1 + t ^ 2), (2 * t) / (1 + t ^ 2)⟩
    have hstereo_norm : ∀ k : ℕ, ‖stereo k‖ = 1 := by
      intro k
      let t : ℝ := (k : ℝ) + 1
      have ht_pos : 0 < 1 + t ^ 2 := by positivity
      have hsq : ‖stereo k‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_mk]
        field_simp [ht_pos.ne']
        ring
      nlinarith [norm_nonneg (stereo k)]
    let seq : ℕ → ↥(G₀ : Set (Matrix.unitaryGroup (Fin 2) ℂ)) := fun k ↦
      ⟨firstCoordCircleUnitary (stereo k) (hstereo_norm k),
        ⟨stereo k, hstereo_norm k, rfl⟩⟩
    have hseq_inj : Function.Injective seq := by
      intro k₁ k₂ hk
      have hmat : (seq k₁).1.1 0 0 = (seq k₂).1.1 0 0 :=
        congrArg (fun x : ↥(G₀ : Set (Matrix.unitaryGroup (Fin 2) ℂ)) ↦ x.1.1 0 0) hk
      simp only [seq, firstCoordCircleUnitary_val, Matrix.diagonal_apply_eq,
        Matrix.cons_val_zero] at hmat
      have hre := congrArg Complex.re hmat
      dsimp [stereo] at hre
      let t₁ : ℝ := (k₁ : ℝ) + 1
      let t₂ : ℝ := (k₂ : ℝ) + 1
      have hd₁ : (0 : ℝ) < 1 + t₁ ^ 2 := by positivity
      have hd₂ : (0 : ℝ) < 1 + t₂ ^ 2 := by positivity
      have hpoly : (1 - t₁ ^ 2) * (1 + t₂ ^ 2) = (1 - t₂ ^ 2) * (1 + t₁ ^ 2) := by
        exact (div_eq_div_iff hd₁.ne' hd₂.ne').mp hre
      have _htsq : t₁ ^ 2 = t₂ ^ 2 := by linarith
      have ht₁_pos : 0 < t₁ := by positivity
      have ht₂_pos : 0 < t₂ := by positivity
      have ht_eq : t₁ = t₂ := by nlinarith
      have hcast : (k₁ : ℝ) = (k₂ : ℝ) := by dsimp [t₁, t₂] at ht_eq; linarith
      exact Nat.cast_injective hcast
    have : Finite ↥(G₀ : Set (Matrix.unitaryGroup (Fin 2) ℂ)) := hfin.to_subtype
    have : Finite ℕ := Finite.of_injective seq hseq_inj
    exact not_finite ℕ
  have hφ_cont : ContinuousOn φ (Metric.sphere 0 1) :=
    (continuous_const.add
      (((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).continuous.norm).pow
        2)).continuousOn
  have hφ_pos : ∀ ζ ∈ Metric.sphere 0 1, 0 < φ ζ := fun ζ _ ↦ by
    dsimp [φ]
    positivity
  have hφ_inv : ∀ U ∈ G₀, ∀ ζ ∈ Metric.sphere 0 1,
      φ (unitaryLinearIsometryEquiv U ζ) = φ ζ := by
    rintro _ ⟨u, hu, rfl⟩ ζ _
    simp [φ, unitaryLinearIsometryEquiv_apply, Matrix.mulVec_diagonal, hu]
  refine ⟨hG₀_compact, hG₀_inf, hφ_cont, hφ_pos, hφ_inv, ?_⟩
  rintro ⟨M, h, hh_cont, hh_holo, hh_inv, hh_sp⟩
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have _he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  -- Step 1: Slice along `(0, w)` shows `‖h (0, 1/2)‖ ≤ 1`.
  let ι₁ : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) e₁
  have hι₁_norm : ∀ w : ℂ, ‖ι₁ w‖ = ‖w‖ := fun w ↦ by
    simp [ι₁, norm_smul, he₁_norm]
  have hι₁_ball : Set.MapsTo ι₁ (Metric.ball 0 1) (Metric.ball 0 1) := fun w hw ↦ by
    simpa [mem_ball_zero_iff, hι₁_norm] using hw
  have hι₁_cb : Set.MapsTo ι₁ (Metric.closedBall 0 1) (Metric.closedBall 0 1) := fun w hw ↦ by
    simpa [mem_closedBall_zero_iff, hι₁_norm] using hw
  let ψ : ℂ → EuclideanSpace ℂ (Fin M) := fun w ↦ h (ι₁ w)
  have hψ_diffCont : DiffContOnCl ℂ ψ (Metric.ball (0 : ℂ) 1) :=
    ⟨hh_holo.comp ι₁.differentiable.differentiableOn hι₁_ball, by
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact hh_cont.comp ι₁.continuous.continuousOn hι₁_cb⟩
  have hψ_half_le : ‖ψ (1 / 2 : ℂ)‖ ≤ 1 := by
    have hmem_cl : (1 / 2 : ℂ) ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff]
      norm_num
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hψ_diffCont
      (fun w hw ↦ ?_) hmem_cl
    rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hw
    have hw_sp : ι₁ w ∈ Metric.sphere 0 1 := by
      rw [mem_sphere_zero_iff_norm, hι₁_norm, hw]
    have hcoord0 : (ι₁ w) 0 = 0 := by simp [ι₁, e₁]
    have hval : ‖ψ w‖ = 1 := by
      simpa [ψ, φ, hcoord0] using hh_sp (ι₁ w) hw_sp
    exact hval.le
  -- Step 2: Slice along `(w, 1/2)` for `|w| ≤ r := √(3/4)` is constant by `G₀`-invariance.
  let r : ℝ := Real.sqrt (3 / 4)
  have hr_sq : r ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr2_pos : 0 < r / 2 := half_pos hr_pos
  let ι₀ : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) e₀
  let σ : ℂ → EuclideanSpace ℂ (Fin 2) := fun w ↦ ι₀ w + (1 / 2 : ℂ) • e₁
  have hσ_diff : Differentiable ℂ σ := ι₀.differentiable.add_const _
  have hσ_norm_sq : ∀ w : ℂ, ‖σ w‖ ^ 2 = ‖w‖ ^ 2 + 1 / 4 := by
    intro w
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hc0 : σ w 0 = w := by simp [σ, ι₀, e₀, e₁]
    have hc1 : σ w 1 = (1 / 2 : ℂ) := by simp [σ, ι₀, e₀, e₁]
    rw [hc0, hc1]
    norm_num
  have hσ_ball : Set.MapsTo σ (Metric.ball 0 r) (Metric.ball 0 1) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    have hsq : ‖σ w‖ ^ 2 < 1 := by
      rw [hσ_norm_sq]
      nlinarith [norm_nonneg w, hr_sq]
    nlinarith [norm_nonneg (σ w)]
  have hσ_cb : Set.MapsTo σ (Metric.closedBall 0 r) (Metric.closedBall 0 1) := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw ⊢
    have hsq : ‖σ w‖ ^ 2 ≤ 1 := by
      rw [hσ_norm_sq]
      nlinarith [norm_nonneg w, hr_sq]
    nlinarith [norm_nonneg (σ w)]
  let w₀ : ℂ := ((r / 2 : ℝ) : ℂ)
  let η : ℂ → EuclideanSpace ℂ (Fin M) := fun w ↦ h (σ w) - h (σ w₀)
  have hη_holo : DifferentiableOn ℂ η (Metric.ball 0 r) :=
    (hh_holo.comp hσ_diff.differentiableOn hσ_ball).sub_const _
  have hη_cont : ContinuousOn η (Metric.closedBall 0 r) :=
    (hh_cont.comp hσ_diff.continuous.continuousOn hσ_cb).sub continuousOn_const
  have hη_sp_half : ∀ w ∈ Metric.sphere (0 : ℂ) (r / 2), η w = 0 := by
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    have hw₀_ne : w₀ ≠ 0 := Complex.ofReal_ne_zero.mpr hr2_pos.ne'
    have hw₀_norm : ‖w₀‖ = r / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr2_pos.le]
    let u : ℂ := w / w₀
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_div, hw, hw₀_norm, div_self hr2_pos.ne']
    have hact : unitaryLinearIsometryEquiv (firstCoordCircleUnitary u hu_norm) (σ w₀) = σ w := by
      ext i
      fin_cases i
      · simp [unitaryLinearIsometryEquiv_apply, Matrix.mulVec_diagonal, σ, ι₀, e₀, e₁, u,
          mul_div_cancel₀ w hw₀_ne]
      · simp [unitaryLinearIsometryEquiv_apply, Matrix.mulVec_diagonal, σ, ι₀, e₀, e₁]
    have hw₀_cb : σ w₀ ∈ Metric.closedBall 0 1 :=
      hσ_cb (by rw [mem_closedBall_zero_iff, hw₀_norm]; linarith)
    have hinv := hh_inv (firstCoordCircleUnitary u hu_norm) ⟨u, hu_norm, rfl⟩ (σ w₀) hw₀_cb
    rw [hact] at hinv
    exact sub_eq_zero.mpr hinv
  have hsub_cb_ball : Metric.closedBall (0 : ℂ) (r / 2) ⊆ Metric.ball (0 : ℂ) r :=
    closedBall_subset_ball (by linarith)
  have hη_diffCont_half : DiffContOnCl ℂ η (Metric.ball (0 : ℂ) (r / 2)) :=
    ⟨hη_holo.mono (ball_subset_ball (by linarith)), by
      rw [closure_ball (0 : ℂ) hr2_pos.ne']
      exact hη_holo.continuousOn.mono hsub_cb_ball⟩
  have hη_ball_half : ∀ w ∈ Metric.ball (0 : ℂ) (r / 2), η w = 0 := by
    intro w hw
    have hle0 : ‖η w‖ ≤ 0 :=
      Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hη_diffCont_half
        (fun ζ hζ ↦ by
          rw [frontier_ball (0 : ℂ) hr2_pos.ne'] at hζ
          simp [hη_sp_half ζ hζ]) (subset_closure hw)
    exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
  have hη_an : AnalyticOnNhd ℂ η (Metric.ball 0 r) :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_ball).mpr hη_holo
  have hη_ev0 : η =ᶠ[𝓝 (0 : ℂ)] 0 :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr2_pos) hη_ball_half
  have hη_ball_r : Set.EqOn η 0 (Metric.ball (0 : ℂ) r) :=
    hη_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 r).isPreconnected
      (mem_ball_self hr_pos) hη_ev0
  have hη_cb_r : Set.EqOn η 0 (Metric.closedBall (0 : ℂ) r) := by
    have hcl : closure (Metric.ball (0 : ℂ) r) = Metric.closedBall (0 : ℂ) r :=
      closure_ball (0 : ℂ) hr_pos.ne'
    rw [← hcl]
    exact hη_ball_r.of_subset_closure (hcl ▸ hη_cont) continuousOn_const subset_closure Subset.rfl
  have hr_mem_cb : ((r : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) r := by
    simp [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have h0_mem_cb : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) r :=
    mem_closedBall_self hr_pos.le
  have hη_r : h (σ r) = h (σ w₀) := sub_eq_zero.mp (hη_cb_r hr_mem_cb)
  have hη_0 : h (σ 0) = h (σ w₀) := sub_eq_zero.mp (hη_cb_r h0_mem_cb)
  have hh_eq : h (σ r) = ψ (1 / 2 : ℂ) := by
    have hσ0 : σ 0 = ι₁ (1 / 2 : ℂ) := by simp [σ, ι₀, ι₁]
    exact hη_r.trans (hη_0.symm.trans (by simp [ψ, hσ0]))
  have hσr_sp : σ r ∈ Metric.sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖σ r‖ ^ 2 = 1 := by
      rw [hσ_norm_sq, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hr_sq]
      norm_num
    nlinarith [norm_nonneg (σ r)]
  have hφ_σr : φ (σ r) = 7 / 4 := by
    have hc0 : (σ r) 0 = (r : ℂ) := by simp [σ, ι₀, e₀, e₁]
    simp only [φ, hc0, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hr_sq]
    norm_num
  have hnorm_σr : ‖h (σ r)‖ = 7 / 4 := (hh_sp (σ r) hσr_sp).trans hφ_σr
  rw [hh_eq] at hnorm_σr
  linarith

end StandardLeanAxiomsWitnesses

end PaperLib.ProperBallMap
