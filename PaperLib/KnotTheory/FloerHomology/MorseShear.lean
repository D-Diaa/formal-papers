/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
import PaperLib.KnotTheory.FloerHomology.MorseBasin
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Morse.Index
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Existence
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Local.Derivative
import TauCeti.Geometry.Manifold.VectorField.ModelChart

/-!
# Explicit Shear and Cancelling Saddle Pairs on Surfaces

Using the saddle target points from `MorseBasin`, this file applies an explicit closed-form shear
inside the saddle's Morse chart to steer both unstable branches directly into two distinct index-0
basins, and lowers the deeper minimum slightly inside its Morse chart if the two minima share the
same critical value.
-/

noncomputable section

open Filter Function Metric Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Local coordinate helpers -/

private lemma weight_eq_one_of_index_zero {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {f : S → ℝ} {m : S} (φ : MorseChart E2 f m)
    (h0 : manifoldMorseIndex (𝓡 2) f m = 0) (i : Fin (finrank ℝ E2)) :
    φ.weight i = 1 := by
  rcases φ.weight_eq_neg_one_or_eq_one i with hneg | hpos
  · exfalso
    have hmem : i ∈ {j | φ.weight j < 0} := by simp [hneg]
    have hcard : {j | φ.weight j < 0}.ncard = 0 := φ.ncard_weight_neg.trans h0
    have hempty : {j | φ.weight j < 0} = ∅ :=
      (Set.ncard_eq_zero (s := {j | φ.weight j < 0}) (Set.toFinite _)).1 hcard
    rw [hempty] at hmem
    exact hmem
  · exact hpos

private def axisVec (i_u i_s : Fin (finrank ℝ E2)) (u s : ℝ) : Fin (finrank ℝ E2) → ℝ :=
  u • Pi.single i_u 1 + s • Pi.single i_s 1

private lemma axisVec_u {i_u i_s : Fin (finrank ℝ E2)} (hne : i_u ≠ i_s) (u s : ℝ) :
    axisVec i_u i_s u s i_u = u := by
  simp [axisVec, Pi.single_eq_same, Pi.single_eq_of_ne hne]

private lemma axisVec_s {i_u i_s : Fin (finrank ℝ E2)} (hne : i_u ≠ i_s) (u s : ℝ) :
    axisVec i_u i_s u s i_s = s := by
  simp [axisVec, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm]

private lemma norm_axisVec {i_u i_s : Fin (finrank ℝ E2)} (hne : i_u ≠ i_s)
    (hall : ∀ i, i = i_u ∨ i = i_s) (u s : ℝ) :
    ‖axisVec i_u i_s u s‖ = max |u| |s| := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg u))]
    intro i
    rcases hall i with rfl | rfl
    · rw [axisVec_u hne, Real.norm_eq_abs]; exact le_max_left _ _
    · rw [axisVec_s hne, Real.norm_eq_abs]; exact le_max_right _ _
  · refine max_le ?_ ?_
    · calc |u| = ‖axisVec i_u i_s u s i_u‖ := by rw [axisVec_u hne, Real.norm_eq_abs]
        _ ≤ ‖axisVec i_u i_s u s‖ := norm_le_pi_norm _ i_u
    · calc |s| = ‖axisVec i_u i_s u s i_s‖ := by rw [axisVec_s hne, Real.norm_eq_abs]
        _ ≤ ‖axisVec i_u i_s u s‖ := norm_le_pi_norm _ i_s

private lemma sum_fin2_eq {α : Type*} [AddCommMonoid α] {i_u i_s : Fin (finrank ℝ E2)}
    (hne : i_u ≠ i_s) (hall : ∀ i, i = i_u ∨ i = i_s) (g : Fin (finrank ℝ E2) → α) :
    ∑ i, g i = g i_u + g i_s := by
  have huniv : (Finset.univ : Finset (Fin (finrank ℝ E2))) = {i_u, i_s} := by
    ext i
    simp [hall i]
  rw [huniv, Finset.sum_pair hne]

private lemma saddle_eq_quadratic {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {f : S → ℝ} {q : S} (φ : MorseChart E2 f q)
    {i_u i_s : Fin (finrank ℝ E2)} (hne : i_u ≠ i_s)
    (hwu : φ.weight i_u = -1) (hws : φ.weight i_s = 1)
    (hall : ∀ i, i = i_u ∨ i = i_s) {y : S} (hy : y ∈ φ.toChart.source) :
    f y = f q + (2 : ℝ)⁻¹ * ((φ.coord (φ.toChart y) i_s) ^ 2 -
      (φ.coord (φ.toChart y) i_u) ^ 2) := by
  rw [φ.eq_quadratic y hy, sum_fin2_eq hne hall, hwu, hws]
  ring

/-! ### Section 2: Smooth shear step and bump functions -/

private def shearStep (r u : ℝ) : ℝ :=
  Real.smoothTransition ((u - r / 4) / (r / 2))

private lemma contDiff_shearStep (r : ℝ) : ContDiff ℝ ∞ (shearStep r) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private lemma shearStep_zero_of_le {r u : ℝ} (hr : 0 < r) (hu : u ≤ r / 4) :
    shearStep r u = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

private lemma shearStep_one_of_ge {r u : ℝ} (hr : 0 < r) (hu : 3 * r / 4 ≤ u) :
    shearStep r u = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [one_le_div (by positivity)]; linarith)

private lemma shearStep_mem_Icc (r u : ℝ) : 0 ≤ shearStep r u ∧ shearStep r u ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma contDiff_deriv_shearStep (r : ℝ) : ContDiff ℝ ∞ (deriv (shearStep r)) :=
  ContDiff.deriv' (n := ∞) (by simpa using contDiff_shearStep r)

private lemma deriv_shearStep_eq_zero_of_le {r u : ℝ} (hr : 0 < r) (hu : u ≤ r / 4) :
    deriv (shearStep r) u = 0 := by
  have hcont : Continuous (deriv (shearStep r)) := (contDiff_deriv_shearStep r).continuous
  have hlt : ∀ v < r / 4, deriv (shearStep r) v = 0 := fun v hv => by
    have hev : shearStep r =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hv] with w hw
      exact shearStep_zero_of_le hr hw.le
    rw [hev.deriv_eq, deriv_const]
  rcases hu.lt_or_eq with h | rfl
  · exact hlt u h
  · have hlim : Tendsto (deriv (shearStep r)) (𝓝[<] (r / 4))
        (𝓝 (deriv (shearStep r) (r / 4))) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim0 : Tendsto (deriv (shearStep r)) (𝓝[<] (r / 4)) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with v hv; exact (hlt v hv).symm)
    exact tendsto_nhds_unique hlim hlim0

private lemma deriv_shearStep_eq_zero_of_ge {r u : ℝ} (hr : 0 < r) (hu : 3 * r / 4 ≤ u) :
    deriv (shearStep r) u = 0 := by
  have hcont : Continuous (deriv (shearStep r)) := (contDiff_deriv_shearStep r).continuous
  have hgt : ∀ v, 3 * r / 4 < v → deriv (shearStep r) v = 0 := fun v hv => by
    have hev : shearStep r =ᶠ[𝓝 v] fun _ => (1 : ℝ) := by
      filter_upwards [lt_mem_nhds hv] with w hw
      exact shearStep_one_of_ge hr hw.le
    rw [hev.deriv_eq, deriv_const]
  rcases hu.lt_or_eq with h | rfl
  · exact hgt u h
  · have hlim : Tendsto (deriv (shearStep r)) (𝓝[>] (3 * r / 4))
        (𝓝 (deriv (shearStep r) (3 * r / 4))) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim0 : Tendsto (deriv (shearStep r)) (𝓝[>] (3 * r / 4)) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with v hv; exact (hgt v hv).symm)
    exact tendsto_nhds_unique hlim hlim0

private def shearBumpS (δ s : ℝ) : ℝ :=
  1 - Real.smoothTransition ((4 * s ^ 2) / (δ ^ 2) - 1)

private lemma contDiff_shearBumpS (δ : ℝ) : ContDiff ℝ ∞ (shearBumpS δ) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_id.pow 2)).div_const _).sub contDiff_const))

private lemma shearBumpS_eq_one {δ s : ℝ} (hδ : 0 < δ) (hs : |s| ≤ δ / 2) :
    shearBumpS δ s = 1 := by
  have hsq : s ^ 2 ≤ (δ / 2) ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
  have hle : (4 * s ^ 2) / (δ ^ 2) - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one (by positivity)]; linarith
  simp [shearBumpS, Real.smoothTransition.zero_of_nonpos hle]

private lemma shearBumpS_eq_zero {δ s : ℝ} (hδ : 0 < δ) (hs : δ * 3 / 4 ≤ |s|) :
    shearBumpS δ s = 0 := by
  have hsq : (δ * 3 / 4) ^ 2 ≤ s ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
  have hge : 1 ≤ (4 * s ^ 2) / (δ ^ 2) - 1 := by
    rw [le_sub_iff_add_le, show (1 : ℝ) + 1 = 2 by norm_num, le_div_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos hδ]
  simp [shearBumpS, Real.smoothTransition.one_of_one_le hge]

private lemma abs_shearBumpS_le_one (δ s : ℝ) : |shearBumpS δ s| ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg ((4 * s ^ 2) / (δ ^ 2) - 1)
  have h1 := Real.smoothTransition.le_one ((4 * s ^ 2) / (δ ^ 2) - 1)
  rw [abs_le]
  dsimp only [shearBumpS]
  constructor <;> linarith

/-! ### Section 3: Explicit closed-form shear connecting `q` directly to `m₁` and `m₂` -/

section Shear

variable {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] [T2Space S]

private lemma shear_stable_transfer
    {f : S → ℝ} (hf : IsMorse (𝓡 2) f)
    {X X₁ : (x : S) → TangentSpace (𝓡 2) x}
    (hX : IsAdaptedPseudoGradient f X) (hX₁ : IsAdaptedPseudoGradient f X₁)
    {q : S} (φ : MorseChart E2 f q)
    {i_u i_s : Fin (finrank ℝ E2)} (hi_ne : i_u ≠ i_s)
    (hwu : φ.weight i_u = -1) (hws : φ.weight i_s = 1) (hall : ∀ i, i = i_u ∨ i = i_s)
    {r : ℝ} (hr : 0 < r)
    (hrT : ∀ z, ‖z‖ < 2 * r → φ.coord.symm z ∈ φ.toChart.target)
    {K_S : Set S} (hX₁_eq : ∀ x ∉ K_S, X₁ x = X x)
    (hK_f_ge : ∀ x ∈ K_S, f q - (9 / 32 : ℝ) * r ^ 2 ≤ f x)
    {sgn s : ℝ} {m : S} (hsgn : sgn = 1 ∨ sgn = -1) (hs_lt : |s| < r / 2)
    (hst : φ.toChart.symm (φ.coord.symm (axisVec i_u i_s (sgn * r) s)) ∈ hX.flow.stableSet m) :
    φ.toChart.symm (φ.coord.symm (axisVec i_u i_s (sgn * r) s)) ∈ hX₁.flow.stableSet m := by
  set y := φ.toChart.symm (φ.coord.symm (axisVec i_u i_s (sgn * r) s))
  have hmem_t : φ.coord.symm (axisVec i_u i_s (sgn * r) s) ∈ φ.toChart.target := by
    refine hrT _ ?_
    rw [norm_axisVec hi_ne hall]
    have habs_sr : |sgn * r| = r := by rcases hsgn with rfl | rfl <;> simp [abs_of_pos hr]
    rw [habs_sr]
    exact max_lt (by linarith) (by linarith)
  have hy_f : f y < f q - (9 / 32 : ℝ) * r ^ 2 := by
    have hsrc := φ.toChart.map_target hmem_t
    rw [saddle_eq_quadratic φ hi_ne hwu hws hall hsrc, φ.toChart.right_inv hmem_t,
      LinearEquiv.apply_symm_apply, axisVec_u hi_ne, axisVec_s hi_ne]
    have hsr_sq : (sgn * r) ^ 2 = r ^ 2 := by rcases hsgn with rfl | rfl <;> ring
    have hs_sq : s ^ 2 < (r / 2) ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
    rw [hsr_sq]; nlinarith
  have hcont_f : Continuous (fun t => f (hX.flow t y)) :=
    hf.contMDiff.continuous.comp (hX.flow.cont'.comp (continuous_id.prodMk continuous_const))
  have hopen_lt : IsOpen {t : ℝ | f (hX.flow t y) < f q - (9 / 32 : ℝ) * r ^ 2} :=
    isOpen_Iio.preimage hcont_f
  obtain ⟨ε₀, hε₀, hε₀_sub⟩ := Metric.isOpen_iff.1 hopen_lt 0 (by simpa using hy_f)
  have hlt_on : ∀ t ∈ Ioi (-ε₀), f (hX.flow t y) < f q - (9 / 32 : ℝ) * r ^ 2 := by
    intro t ht
    rcases le_or_gt 0 t with ht0 | ht0
    · exact (hX.antitone_flow y ht0).trans_lt (by simpa using hy_f)
    · exact hε₀_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg ht0]
        linarith [mem_Ioi.1 ht])
  have hcurve : IsMIntegralCurveOn (fun t => hX.flow t y) X₁ (Ioi (-ε₀)) := by
    intro t ht
    have hnotK : hX.flow t y ∉ K_S := fun hK =>
      not_lt_of_ge (hK_f_ge _ hK) (hlt_on t ht)
    rw [hX₁_eq _ hnotK]
    exact (hX.isMIntegralCurve_flow y t).hasMFDerivWithinAt
  have heqOn := hcurve.eqOn_maximalIntegralCurve_Ioi (hX₁.contMDiff.of_le (by simp))
    (by linarith) (hX.flow.map_zero_apply y)
  rw [Flow.mem_stableSet] at hst ⊢
  refine hst.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [hX₁.flow_apply]
  exact (heqOn (show t ∈ Ioi (-ε₀) from by rw [mem_Ioi]; linarith)).symm

private lemma shear_unstable_curve
    {f : S → ℝ}
    {X₁ : (x : S) → TangentSpace (𝓡 2) x} (hX₁ : IsAdaptedPseudoGradient f X₁)
    {q : S} (φ : MorseChart E2 f q)
    {i_u i_s : Fin (finrank ℝ E2)} (hi_ne : i_u ≠ i_s)
    (hwu : φ.weight i_u = -1) (hws : φ.weight i_s = 1) (hall : ∀ i, i = i_u ∨ i = i_s)
    {r δ s₁ s₂ : ℝ} (hr : 0 < r) (hδ_def : δ = r / 4)
    (hrT : ∀ z, ‖z‖ < 2 * r → φ.coord.symm z ∈ φ.toChart.target)
    (hX₁_coord : ∀ y ∈ φ.toChart.source,
      φ.coord (mfderiv (𝓡 2) (𝓡 2) φ.toChart y (X₁ y)) = fun i =>
        -(φ.weight i * φ.coord (φ.toChart y) i) +
          (((r * s₁ * deriv (shearStep r) (φ.coord (φ.toChart y) i_u) +
            r * s₂ * deriv (shearStep r) (-(φ.coord (φ.toChart y) i_u))) *
            shearBumpS δ (φ.coord (φ.toChart y) i_s)) • Pi.single i_s 1) i)
    (hs₁ : |s₁| < δ / 8) (hs₂ : |s₂| < δ / 8) (b : Bool) :
    φ.toChart.symm (φ.coord.symm
      (axisVec i_u i_s ((if b then (1 : ℝ) else -1) * r) (if b then s₁ else s₂))) ∈
      hX₁.flow.unstableSet q := by
  have hδ : 0 < δ := by linarith
  let sgn : ℝ := if b then 1 else -1
  let s : ℝ := if b then s₁ else s₂
  have hsgn : sgn = 1 ∨ sgn = -1 := by cases b <;> simp [sgn]
  have hs_δ8 : |s| < δ / 8 := by cases b <;> simpa [s] using ‹_›
  let c : ℝ := r * s
  let u_fun : ℝ → ℝ := fun t => sgn * r * Real.exp t
  let s_fun : ℝ → ℝ := fun t => c * shearStep r (r * Real.exp t) / (r * Real.exp t)
  let z_fun : ℝ → Fin (finrank ℝ E2) → ℝ := fun t => axisVec i_u i_s (u_fun t) (s_fun t)
  let γ : ℝ → S := fun t => φ.toChart.symm (φ.coord.symm (z_fun t))
  set Tmax := Real.log (3 / 2)
  have hTmax : 0 < Tmax := Real.log_pos (by norm_num)
  have hs_abs_le : ∀ t < Tmax, |s_fun t| ≤ δ / 2 := by
    intro t _
    dsimp only [s_fun, c]
    by_cases hre : r * Real.exp t ≤ r / 4
    · rw [shearStep_zero_of_le hr hre, mul_zero, zero_div, abs_zero]; positivity
    · push Not at hre
      have hstep := shearStep_mem_Icc r (r * Real.exp t)
      have hexp_pos : 0 < r * Real.exp t := by positivity
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hr, abs_of_pos hexp_pos, abs_of_nonneg hstep.1]
      have hdiv : r / (r * Real.exp t) ≤ 4 := by
        rw [div_le_iff₀ hexp_pos]; linarith
      have h1 : r * |s| * shearStep r (r * Real.exp t) / (r * Real.exp t) ≤
          (r / (r * Real.exp t)) * |s| := by
        have hstep_le : r * |s| * shearStep r (r * Real.exp t) ≤ r * |s| * 1 := by
          gcongr; exact hstep.2
        rw [mul_one] at hstep_le
        calc r * |s| * shearStep r (r * Real.exp t) / (r * Real.exp t)
            ≤ (r * |s|) / (r * Real.exp t) := by gcongr
          _ = (r / (r * Real.exp t)) * |s| := by ring
      calc r * |s| * shearStep r (r * Real.exp t) / (r * Real.exp t)
          ≤ (r / (r * Real.exp t)) * |s| := h1
        _ ≤ 4 * (δ / 8) := by gcongr
        _ = δ / 2 := by ring
  have hmem_t : ∀ t ∈ Iio Tmax, φ.coord.symm (z_fun t) ∈ φ.toChart.target := by
    intro t ht
    refine hrT _ ?_
    rw [norm_axisVec hi_ne hall]
    have hu_abs : |u_fun t| < 2 * r := by
      dsimp only [u_fun]
      rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_pos (Real.exp_pos t)]
      have hsgn1 : |sgn| = 1 := by rcases hsgn with h | h <;> simp [h]
      rw [hsgn1, one_mul]
      have hexp_lt : Real.exp t < 3 / 2 := by
        calc Real.exp t < Real.exp Tmax := Real.exp_lt_exp.2 ht
          _ = 3 / 2 := Real.exp_log (by norm_num)
      nlinarith
    exact max_lt hu_abs (by linarith [hs_abs_le t ht])
  have hderiv_z : ∀ t ∈ Iio Tmax,
      HasDerivAt z_fun (axisVec i_u i_s (u_fun t)
        (-s_fun t + c * deriv (shearStep r) (r * Real.exp t))) t := by
    intro t _
    have hu_d : HasDerivAt u_fun (u_fun t) t := by
      simpa [u_fun] using (Real.hasDerivAt_exp t).const_mul (sgn * r)
    have hre_d : HasDerivAt (fun x => r * Real.exp x) (r * Real.exp t) t := by
      simpa using (Real.hasDerivAt_exp t).const_mul r
    have hA_d : HasDerivAt (fun x => shearStep r (r * Real.exp x))
        (deriv (shearStep r) (r * Real.exp t) * (r * Real.exp t)) t :=
      ((contDiff_shearStep r).differentiable (by simp) _).hasDerivAt.comp t hre_d
    have hnum_d : HasDerivAt (fun x => c * shearStep r (r * Real.exp x))
        (c * (deriv (shearStep r) (r * Real.exp t) * (r * Real.exp t))) t :=
      hA_d.const_mul c
    have hre_ne : r * Real.exp t ≠ 0 := by positivity
    have hs_d : HasDerivAt s_fun
        (-s_fun t + c * deriv (shearStep r) (r * Real.exp t)) t := by
      have hq := hnum_d.div hre_d hre_ne
      convert hq using 1
      dsimp only [s_fun]
      field_simp
      ring
    exact (hu_d.smul_const (Pi.single (M := fun _ => ℝ) i_u (1 : ℝ))).add
      (hs_d.smul_const (Pi.single (M := fun _ => ℝ) i_s (1 : ℝ)))
  have hcurve : IsMIntegralCurveOn γ X₁ (Iio Tmax) := by
    intro t ht
    have htgt := hmem_t t ht
    have hsrc : γ t ∈ φ.toChart.source := φ.toChart.map_target htgt
    have hinv_chart := isInvertible_mfderiv_chart φ.mem_maximalAtlas_one hsrc
    have hmd_symm : MDifferentiableAt (𝓡 2) (𝓡 2) φ.toChart.symm (φ.coord.symm (z_fun t)) :=
      mdifferentiableAt_symm_of_mem_maximalAtlas φ.mem_maximalAtlas_one htgt
    have hz_d := hderiv_z t ht
    let Lsymm : (Fin (finrank ℝ E2) → ℝ) →L[ℝ] E2 :=
      ContinuousLinearMap.mk φ.coord.symm.toLinearMap
        φ.coord.symm.toLinearMap.continuous_of_finiteDimensional
    let v_E : E2 := φ.coord.symm (axisVec i_u i_s (u_fun t)
      (-s_fun t + c * deriv (shearStep r) (r * Real.exp t)))
    have hE_d : HasDerivAt (fun x => φ.coord.symm (z_fun x)) v_E t :=
      Lsymm.hasFDerivAt.comp_hasDerivAt t hz_d
    have hE_mf : HasMFDerivAt 𝓘(ℝ) (𝓡 2) (fun x => φ.coord.symm (z_fun x)) t
        (ContinuousLinearMap.toSpanSingleton ℝ v_E) :=
      hasMFDerivAt_iff_hasFDerivAt.2 hE_d.hasFDerivAt
    have hγ_mf : HasMFDerivAt 𝓘(ℝ) (𝓡 2) γ t
        ((mfderiv (𝓡 2) (𝓡 2) φ.toChart.symm (φ.coord.symm (z_fun t))).comp
          (ContinuousLinearMap.toSpanSingleton ℝ v_E)) :=
      hmd_symm.hasMFDerivAt.comp t hE_mf
    have hderiv_vec : mfderiv (𝓡 2) (𝓡 2) φ.toChart (γ t)
        ((mfderiv (𝓡 2) (𝓡 2) φ.toChart.symm (φ.coord.symm (z_fun t))) v_E) = v_E := by
      have hev_id : (φ.toChart ∘ φ.toChart.symm) =ᶠ[𝓝 (φ.coord.symm (z_fun t))] id := by
        filter_upwards [φ.toChart.open_target.mem_nhds htgt] with v hv
        exact φ.toChart.right_inv hv
      have hcomp_mf := mfderiv_comp (φ.coord.symm (z_fun t))
        (φ.mdifferentiableAt_toChart hsrc) hmd_symm
      have hid_eq : (mfderiv (𝓡 2) (𝓡 2) φ.toChart (γ t)).comp
          (mfderiv (𝓡 2) (𝓡 2) φ.toChart.symm (φ.coord.symm (z_fun t))) =
          mfderiv (𝓡 2) (𝓡 2) id (φ.coord.symm (z_fun t)) :=
        hcomp_mf.symm.trans hev_id.mfderiv_eq
      have h1 := congrArg (fun L => L v_E) hid_eq
      rw [mfderiv_id] at h1
      exact h1
    have hX₁_eq_v : mfderiv (𝓡 2) (𝓡 2) φ.toChart (γ t) (X₁ (γ t)) = v_E := by
      apply φ.coord.injective
      rw [hX₁_coord (γ t) hsrc]
      dsimp only [v_E]
      rw [LinearEquiv.apply_symm_apply]
      have hγc : φ.coord (φ.toChart (γ t)) = z_fun t := by
        rw [φ.toChart.right_inv htgt, LinearEquiv.apply_symm_apply]
      rw [hγc]
      have hbump : shearBumpS δ (s_fun t) = 1 := shearBumpS_eq_one hδ (hs_abs_le t ht)
      ext i
      rcases hall i with rfl | rfl
      · simp [z_fun, axisVec_u hi_ne, hwu, Pi.single_eq_of_ne hi_ne]
      · simp only [z_fun, axisVec_s hi_ne, hws, one_mul, Pi.smul_apply,
          Pi.single_eq_same, smul_eq_mul, mul_one, axisVec_u hi_ne, hbump]
        cases b
        · have hpos_zero : deriv (shearStep r) (-1 * r * Real.exp t) = 0 :=
            deriv_shearStep_eq_zero_of_le hr (by linarith [mul_pos hr (Real.exp_pos t)])
          have hneg_eq : -(-1 * r * Real.exp t) = r * Real.exp t := by ring
          dsimp only [u_fun, sgn, s, c]
          simp only [Bool.false_eq_true, ↓reduceIte, hpos_zero, hneg_eq, mul_zero, zero_add]
        · have hneg_zero : deriv (shearStep r) (-(r * Real.exp t)) = 0 :=
            deriv_shearStep_eq_zero_of_le hr (by linarith [mul_pos hr (Real.exp_pos t)])
          dsimp only [u_fun, sgn, s, c]
          simp only [↓reduceIte, one_mul, hneg_zero, mul_zero, add_zero]
    have hvec_eq : (mfderiv (𝓡 2) (𝓡 2) φ.toChart.symm (φ.coord.symm (z_fun t))) v_E =
        X₁ (γ t) :=
      hinv_chart.injective (hderiv_vec.trans hX₁_eq_v.symm)
    have hmf_final : HasMFDerivAt 𝓘(ℝ) (𝓡 2) γ t
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (X₁ (γ t))) :=
      hγ_mf.congr_mfderiv (ContinuousLinearMap.ext fun (a : ℝ) => by
        let w : TangentSpace (𝓡 2) (φ.coord.symm (z_fun t)) := v_E
        change (mfderiv (𝓡 2) (𝓡 2) φ.toChart.symm (φ.coord.symm (z_fun t))) (a • w) =
          a • X₁ (γ t)
        rw [map_smul]
        exact congrArg (a • ·) hvec_eq)
    exact hmf_final.hasMFDerivWithinAt
  have hγ0 : γ 0 = φ.toChart.symm (φ.coord.symm (axisVec i_u i_s (sgn * r) s)) := by
    dsimp only [γ, z_fun, u_fun, s_fun, c]
    rw [Real.exp_zero, mul_one, mul_one, shearStep_one_of_ge hr (by linarith : 3 * r / 4 ≤ r),
      mul_one, mul_div_cancel_left₀ s hr.ne']
  rw [Flow.mem_unstableSet]
  have htend_z : Tendsto z_fun atBot (𝓝 0) := by
    have hre0 : Tendsto (fun t => r * Real.exp t) atBot (𝓝 0) := by
      simpa using Real.tendsto_exp_atBot.const_mul r
    have hu0 : Tendsto u_fun atBot (𝓝 0) := by
      simpa [u_fun] using Real.tendsto_exp_atBot.const_mul (sgn * r)
    have hs0 : Tendsto s_fun atBot (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hre0.eventually (gt_mem_nhds (show (0 : ℝ) < r / 4 by positivity))]
        with t ht
      simp [s_fun, shearStep_zero_of_le hr ht.le]
    have hsum : Tendsto z_fun atBot
        (𝓝 ((0 : ℝ) • Pi.single (M := fun _ => ℝ) i_u (1 : ℝ) +
          (0 : ℝ) • Pi.single (M := fun _ => ℝ) i_s (1 : ℝ))) :=
      (hu0.smul_const _).add (hs0.smul_const _)
    simpa using hsum
  have htend_γ : Tendsto γ atBot (𝓝 q) :=
    φ.tendsto_toChart_symm_coord_symm_nhds_zero.comp htend_z
  refine htend_γ.congr' ?_
  filter_upwards [eventually_lt_atBot Tmax] with t ht
  rw [hX₁.flow_apply, ← hγ0]
  have hcurve_Ioo : IsMIntegralCurveOn γ X₁ (Ioo (min t 0 - 1) Tmax) :=
    hcurve.mono fun _ h => h.2
  exact (hcurve_Ioo.eqOn_maximalIntegralCurve (hX₁.contMDiff.of_le (by simp))
    ⟨by linarith [min_le_right t 0], hTmax⟩ rfl ⟨by linarith [min_le_left t 0], ht⟩).symm

private lemma exists_sheared_pseudoGradient [ConnectedSpace S]
    {f : S → ℝ} (hf : IsMorse (𝓡 2) f)
    {X : (x : S) → TangentSpace (𝓡 2) x} (hX : IsAdaptedPseudoGradient f X)
    (h2 : 2 ≤ (criticalCount (𝓡 2) f 0).toNat) :
    ∃ (X₁ : (x : S) → TangentSpace (𝓡 2) x) (hX₁ : IsAdaptedPseudoGradient f X₁)
      (q m₁ m₂ : S) (y₁ y₂ : S),
      mfderiv (𝓡 2) 𝓘(ℝ) f q = 0 ∧ manifoldMorseIndex (𝓡 2) f q = 1 ∧
      mfderiv (𝓡 2) 𝓘(ℝ) f m₁ = 0 ∧ manifoldMorseIndex (𝓡 2) f m₁ = 0 ∧
      mfderiv (𝓡 2) 𝓘(ℝ) f m₂ = 0 ∧ manifoldMorseIndex (𝓡 2) f m₂ = 0 ∧
      m₁ ≠ m₂ ∧
      y₁ ∈ hX₁.flow.unstableSet q ∩ hX₁.flow.stableSet m₁ ∧
      y₂ ∈ hX₁.flow.unstableSet q ∩ hX₁.flow.stableSet m₂ := by
  classical
  obtain ⟨q, m₁, m₂, φ, i_u, i_s, r, hq_crit, hq1, hm₁_crit, hm₁_0, hm₂_crit, hm₂_0, hm_ne,
    hi_ne, hwu, hws, hall, hφ, hr, hrT, htarget⟩ :=
    exists_saddle_target_points hf hX h2
  set δ := r / 4 with hδ_def
  have hδ : 0 < δ := by positivity
  have hderiv_cont : Continuous (deriv (shearStep r)) := (contDiff_deriv_shearStep r).continuous
  obtain ⟨M, hMpos, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ u : ℝ, |deriv (shearStep r) u| ≤ M := by
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := r)).exists_bound_of_continuousOn
      hderiv_cont.continuousOn
    refine ⟨max M₀ 1, by positivity, fun u => ?_⟩
    by_cases hu : u ∈ Icc 0 r
    · exact (Real.norm_eq_abs _ ▸ hM₀ u hu).trans (le_max_left _ _)
    · rw [mem_Icc, not_and_or] at hu
      rcases hu with hu0 | hur
      · rw [deriv_shearStep_eq_zero_of_le hr (by linarith), abs_zero]; positivity
      · rw [deriv_shearStep_eq_zero_of_ge hr (by linarith), abs_zero]; positivity
  set η := min (δ / 8) (r / (32 * δ * M))
  have hη : 0 < η := by positivity
  obtain ⟨s₁, s₂, hs₁, hs₂, hy₁_st, hy₂_st⟩ := htarget η hη
  have hη_le_δ8 : η ≤ δ / 8 := min_le_left _ _
  have hη_le_bound : η ≤ r / (32 * δ * M) := min_le_right _ _
  let W_coord : (Fin (finrank ℝ E2) → ℝ) → (Fin (finrank ℝ E2) → ℝ) := fun z =>
    ((r * s₁ * deriv (shearStep r) (z i_u) + r * s₂ * deriv (shearStep r) (-(z i_u))) *
      shearBumpS δ (z i_s)) • Pi.single i_s 1
  let W_E : E2 → E2 := fun v => φ.coord.symm (W_coord (φ.coord v))
  have hW_E_smooth : ContDiff ℝ ∞ W_E := by
    let Lc : E2 →L[ℝ] (Fin (finrank ℝ E2) → ℝ) :=
      ContinuousLinearMap.mk φ.coord.toLinearMap φ.coord.toLinearMap.continuous_of_finiteDimensional
    let Lcs : (Fin (finrank ℝ E2) → ℝ) →L[ℝ] E2 :=
      ContinuousLinearMap.mk φ.coord.symm.toLinearMap
        φ.coord.symm.toLinearMap.continuous_of_finiteDimensional
    have hcu : ContDiff ℝ ∞ (fun v : E2 => φ.coord v i_u) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i_u).contDiff.comp Lc.contDiff
    have hcs : ContDiff ℝ ∞ (fun v : E2 => φ.coord v i_s) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i_s).contDiff.comp Lc.contDiff
    have hdA : ContDiff ℝ ∞ (deriv (shearStep r)) := contDiff_deriv_shearStep r
    have hscal : ContDiff ℝ ∞ (fun v : E2 =>
        (r * s₁ * deriv (shearStep r) (φ.coord v i_u) +
          r * s₂ * deriv (shearStep r) (-(φ.coord v i_u))) *
        shearBumpS δ (φ.coord v i_s)) :=
      ((contDiff_const.mul (hdA.comp hcu)).add
        (contDiff_const.mul (hdA.comp hcu.neg))).mul ((contDiff_shearBumpS δ).comp hcs)
    exact Lcs.contDiff.comp (hscal.smul contDiff_const)
  let K_box : Set (Fin (finrank ℝ E2) → ℝ) :=
    {z | |z i_u| ∈ Icc (r / 4) (3 * r / 4) ∧ |z i_s| ≤ δ}
  have hK_box_comp : IsCompact K_box := by
    have hsub : K_box ⊆ closedBall (0 : Fin (finrank ℝ E2) → ℝ) r := by
      intro z hz
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr.le]
      intro i
      rcases hall i with rfl | rfl
      · rw [Real.norm_eq_abs]; linarith [hz.1.2]
      · rw [Real.norm_eq_abs]; linarith [hz.2, hδ_def]
    have hclosed : IsClosed K_box :=
      (isClosed_Icc.preimage (continuous_apply i_u).abs).inter
        (isClosed_Iic.preimage (continuous_apply i_s).abs)
    exact (isCompact_closedBall _ _).of_isClosed_subset hclosed hsub
  have hK_sub_target : φ.coord.symm '' K_box ⊆ φ.toChart.target := by
    rintro _ ⟨z, hz, rfl⟩
    refine hrT z ?_
    rw [pi_norm_lt_iff (by positivity)]
    intro i
    rcases hall i with rfl | rfl
    · rw [Real.norm_eq_abs]; linarith [hz.1.2]
    · rw [Real.norm_eq_abs]; linarith [hz.2, hδ_def]
  let K_S : Set S := φ.toChart.symm '' (φ.coord.symm '' K_box)
  have hK_S_comp : IsCompact K_S :=
    (hK_box_comp.image
      φ.coord.symm.toLinearMap.continuous_of_finiteDimensional).image_of_continuousOn
      (φ.toChart.continuousOn_symm.mono hK_sub_target)
  have hK_S_closed : IsClosed K_S := hK_S_comp.isClosed
  have hK_S_sub : K_S ⊆ φ.toChart.source := by
    rintro _ ⟨v, hv, rfl⟩; exact φ.toChart.map_target (hK_sub_target hv)
  have hW_zero_notMem : ∀ z : Fin (finrank ℝ E2) → ℝ, z ∉ K_box → W_coord z = 0 := by
    intro z hnot
    dsimp only [W_coord]
    by_cases hs : δ * 3 / 4 ≤ |z i_s|
    · rw [shearBumpS_eq_zero hδ hs, mul_zero, zero_smul]
    · push Not at hs
      have hu : |z i_u| ∉ Icc (r / 4) (3 * r / 4) := fun h => hnot ⟨h, by linarith⟩
      rw [mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with hlt | hgt
      · have h1 : z i_u ≤ r / 4 := (le_abs_self _).trans hlt.le
        have h2 : -(z i_u) ≤ r / 4 := (neg_le_abs _).trans hlt.le
        rw [deriv_shearStep_eq_zero_of_le hr h1, deriv_shearStep_eq_zero_of_le hr h2]
        simp
      · rcases le_or_gt 0 (z i_u) with hpos | hneg
        · have h1 : 3 * r / 4 ≤ z i_u := by rw [abs_of_nonneg hpos] at hgt; exact hgt.le
          have h2 : -(z i_u) ≤ r / 4 := by linarith
          rw [deriv_shearStep_eq_zero_of_ge hr h1, deriv_shearStep_eq_zero_of_le hr h2]
          simp
        · have h1 : z i_u ≤ r / 4 := by linarith
          have h2 : 3 * r / 4 ≤ -(z i_u) := by rw [abs_of_neg hneg] at hgt; exact hgt.le
          rw [deriv_shearStep_eq_zero_of_le hr h1, deriv_shearStep_eq_zero_of_ge hr h2]
          simp
  let W_vf : (v : E2) → TangentSpace (𝓡 2) v := fun v => W_E v
  let V_shear : (x : S) → TangentSpace (𝓡 2) x := fun x =>
    if x ∈ φ.toChart.source then
      VectorField.mpullback (𝓡 2) (𝓡 2) φ.toChart W_vf x
    else 0
  have hV_zero_off : ∀ x, x ∉ K_S → V_shear x = 0 := by
    intro x hx
    dsimp only [V_shear]
    split_ifs with hsrc
    · have hz_not : φ.coord (φ.toChart x) ∉ K_box := by
        intro hz
        exact hx ⟨φ.toChart x, ⟨φ.coord (φ.toChart x), hz, LinearEquiv.symm_apply_apply _ _⟩,
          φ.toChart.left_inv hsrc⟩
      have hW0 : W_vf (φ.toChart x) = 0 := by
        dsimp only [W_vf, W_E]; rw [hW_zero_notMem _ hz_not, map_zero]; rfl
      rw [VectorField.mpullback_apply, hW0, map_zero]
    · rfl
  have hV_smooth : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun x => (⟨x, V_shear x⟩ : TangentBundle (𝓡 2) S)) := by
    intro x
    by_cases hx : x ∈ φ.toChart.source
    · have hpb := (contMDiffOn_mpullback φ.mem_maximalAtlas hW_E_smooth.contDiffOn x hx).contMDiffAt
        (φ.toChart.open_source.mem_nhds hx)
      refine hpb.congr_of_eventuallyEq ?_
      filter_upwards [φ.toChart.open_source.mem_nhds hx] with y hy
      simp [V_shear, W_vf, hy]
    · have hxK : x ∉ K_S := fun h => hx (hK_S_sub h)
      have h0 : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
          (fun y => (⟨y, (0 : TangentSpace (𝓡 2) y)⟩ : TangentBundle (𝓡 2) S)) x :=
        (Bundle.contMDiff_zeroSection (IB := 𝓡 2) (F := E2) (E := TangentSpace (𝓡 2))).contMDiffAt
      refine h0.congr_of_eventuallyEq ?_
      filter_upwards [hK_S_closed.isOpen_compl.mem_nhds hxK] with y hy
      simp [hV_zero_off y hy]
  let X₁ : (x : S) → TangentSpace (𝓡 2) x := fun x => X x + V_shear x
  have hX₁_smooth : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun x => (⟨x, X₁ x⟩ : TangentBundle (𝓡 2) S)) :=
    hX.contMDiff.add_section hV_smooth
  have hX₁_coord : ∀ y ∈ φ.toChart.source,
      φ.coord (mfderiv (𝓡 2) (𝓡 2) φ.toChart y (X₁ y)) =
        fun i => -(φ.weight i * φ.coord (φ.toChart y) i) + W_coord (φ.coord (φ.toChart y)) i := by
    intro y hy
    have hV : mfderiv (𝓡 2) (𝓡 2) φ.toChart y (V_shear y) = W_E (φ.toChart y) := by
      simp only [V_shear, hy, ↓reduceIte]
      exact mfderiv_mpullback_apply φ.mem_maximalAtlas_one W_vf hy
    have hadd : (mfderiv (𝓡 2) (𝓡 2) φ.toChart y (X₁ y) : E2) =
        (mfderiv (𝓡 2) (𝓡 2) φ.toChart y (X y) : E2) +
        (mfderiv (𝓡 2) (𝓡 2) φ.toChart y (V_shear y) : E2) :=
      map_add (mfderiv (𝓡 2) (𝓡 2) φ.toChart y) (X y) (V_shear y)
    calc φ.coord (mfderiv (𝓡 2) (𝓡 2) φ.toChart y (X₁ y))
        = φ.coord ((mfderiv (𝓡 2) (𝓡 2) φ.toChart y (X y) : E2) +
            (mfderiv (𝓡 2) (𝓡 2) φ.toChart y (V_shear y) : E2)) := congrArg φ.coord hadd
      _ = φ.coord (mfderiv (𝓡 2) (𝓡 2) φ.toChart y (X y)) +
            φ.coord (mfderiv (𝓡 2) (𝓡 2) φ.toChart y (V_shear y)) := φ.coord.map_add _ _
      _ = _ := by
        rw [hφ y hy, hV]
        ext i
        dsimp only [W_E]
        rw [LinearEquiv.apply_symm_apply, Pi.add_apply]
  have hX₁_adapted : IsAdaptedPseudoGradient f X₁ := by
    refine ⟨hX₁_smooth, fun y hy_reg => ?_, fun p hp => ?_⟩
    · by_cases hyK : y ∈ K_S
      · have hy_src : y ∈ φ.toChart.source := hK_S_sub hyK
        set z := φ.coord (φ.toChart y)
        have hzK : z ∈ K_box := by
          obtain ⟨v, ⟨z', hz', rfl⟩, hyEq⟩ := hyK
          have hv : φ.toChart y = φ.coord.symm z' := by
            rw [← hyEq, φ.toChart.right_inv (hK_sub_target ⟨z', hz', rfl⟩)]
          simpa [z, hv] using hz'
        have hdfV : mvfderiv (𝓡 2) f y (V_shear y) = z i_s * W_coord z i_s := by
          simp only [V_shear, hy_src, ↓reduceIte]
          rw [mvfderiv_mpullback_apply φ.mem_maximalAtlas_one φ.eqOn_quadratic W_vf hy_src,
            φ.fderiv_quadratic_apply]
          dsimp only [W_vf, W_E, z]
          rw [LinearEquiv.apply_symm_apply, sum_fin2_eq hi_ne hall, hwu, hws]
          have hWu : W_coord (φ.coord (φ.toChart y)) i_u = 0 := by
            simp [W_coord, Pi.single_eq_of_ne hi_ne]
          rw [hWu, mul_zero, zero_add, one_mul]
        have hdfX : mvfderiv (𝓡 2) f y (X y) = -((z i_u) ^ 2 + (z i_s) ^ 2) := by
          have hXeq : X y = φ.field y := by
            have hinv := isInvertible_mfderiv_chart φ.mem_maximalAtlas_one hy_src
            apply hinv.injective
            apply φ.coord.injective
            rw [hφ y hy_src, φ.coord_mfderiv_field hy_src]
          rw [hXeq, φ.mvfderiv_field_apply hy_src, sum_fin2_eq hi_ne hall]
        rw [show X₁ y = X y + V_shear y from rfl, map_add, hdfX, hdfV]
        have hW_abs : |W_coord z i_s| ≤ 2 * r * η * M := by
          dsimp only [W_coord]
          rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, abs_mul]
          have h1 : |r * s₁ * deriv (shearStep r) (z i_u) +
              r * s₂ * deriv (shearStep r) (-(z i_u))| ≤ 2 * r * η * M := by
            calc |r * s₁ * deriv (shearStep r) (z i_u) +
                    r * s₂ * deriv (shearStep r) (-(z i_u))|
                ≤ |r * s₁ * deriv (shearStep r) (z i_u)| +
                  |r * s₂ * deriv (shearStep r) (-(z i_u))| := abs_add_le _ _
              _ = r * |s₁| * |deriv (shearStep r) (z i_u)| +
                  r * |s₂| * |deriv (shearStep r) (-(z i_u))| := by
                simp only [abs_mul, abs_of_pos hr]
              _ ≤ r * η * M + r * η * M := by
                gcongr <;> exact hM _
              _ = 2 * r * η * M := by ring
          calc |r * s₁ * deriv (shearStep r) (z i_u) +
                  r * s₂ * deriv (shearStep r) (-(z i_u))| * |shearBumpS δ (z i_s)|
              ≤ (2 * r * η * M) * 1 := by gcongr; exact abs_shearBumpS_le_one _ _
            _ = 2 * r * η * M := mul_one _
        have hterm : |z i_s * W_coord z i_s| ≤ r ^ 2 / 16 := by
          rw [abs_mul]
          have hηM : η * M ≤ r / (32 * δ) := by
            have := mul_le_mul_of_nonneg_right hη_le_bound hMpos.le
            rwa [show r / (32 * δ * M) * M = r / (32 * δ) by field_simp] at this
          have h2 : δ * (2 * r * η * M) ≤ r ^ 2 / 16 := by
            have h3 : 2 * r * δ * (η * M) ≤ 2 * r * δ * (r / (32 * δ)) := by gcongr
            have h4 : 2 * r * δ * (r / (32 * δ)) = r ^ 2 / 16 := by field_simp; ring
            linarith
          calc |z i_s| * |W_coord z i_s| ≤ δ * (2 * r * η * M) := by gcongr; exact hzK.2
            _ ≤ r ^ 2 / 16 := h2
        have hu_sq : r ^ 2 / 16 ≤ (z i_u) ^ 2 := by
          have := hzK.1.1
          nlinarith [sq_abs (z i_u)]
        have hterm_lt : z i_s * W_coord z i_s < (z i_u) ^ 2 + (z i_s) ^ 2 := by
          by_cases hzs : z i_s = 0
          · rw [hzs, zero_mul]; nlinarith [sq_pos_of_pos hr]
          · have hsq_pos : 0 < (z i_s) ^ 2 := sq_pos_of_ne_zero hzs
            have := (abs_le.1 hterm).2
            linarith
        linarith
      · rw [show X₁ y = X y + V_shear y from rfl, hV_zero_off y hyK, add_zero]
        exact hX.mvfderiv_apply_lt_zero y hy_reg
    · obtain ⟨φp, hφp⟩ := hX.exists_morseChart p hp
      have hp_notK : p ∉ K_S := by
        intro hpK
        have hp_src : p ∈ φ.toChart.source := hK_S_sub hpK
        have hpq : p = q := (φ.mfderiv_eq_zero_iff hp_src).1 hp
        rw [hpq] at hpK
        obtain ⟨v, ⟨z', hz', rfl⟩, hqEq⟩ := hpK
        have hz'0 : z' = 0 := by
          have hv : φ.toChart q = φ.coord.symm z' :=
            (congrArg φ.toChart hqEq).symm.trans
              (φ.toChart.right_inv (hK_sub_target ⟨z', hz', rfl⟩))
          rw [φ.apply_self] at hv
          exact (φ.coord.symm.map_eq_zero_iff.1 hv.symm)
        have := hz'.1.1
        rw [hz'0, Pi.zero_apply, abs_zero] at this
        linarith
      refine ⟨φp.restr hK_S_closed.isOpen_compl hp_notK, fun y hy => ?_⟩
      rw [φp.restr_source] at hy
      rw [show X₁ y = X y + V_shear y from rfl, hV_zero_off y hy.2, add_zero]
      have hsrc : y ∈ φp.toChart.source := hy.1
      have hmf : mfderiv (𝓡 2) (𝓡 2) (φp.restr hK_S_closed.isOpen_compl hp_notK).toChart y =
          mfderiv (𝓡 2) (𝓡 2) φp.toChart y := by
        refine Filter.EventuallyEq.mfderiv_eq ?_
        filter_upwards [(φp.toChart.open_source.inter hK_S_closed.isOpen_compl).mem_nhds hy]
          with w _
        rw [MorseChart.restr_toChart]
        rfl
      rw [MorseChart.restr_coord, MorseChart.restr_weight, hmf, MorseChart.restr_toChart]
      exact hφp y hsrc
  let y₁ : S := φ.toChart.symm (φ.coord.symm (axisVec i_u i_s r s₁))
  let y₂ : S := φ.toChart.symm (φ.coord.symm (axisVec i_u i_s (-r) s₂))
  have hs_small : ∀ s : ℝ, |s| < η → |s| < δ / 8 ∧ |s| < r / 2 := fun s hs =>
    ⟨hs.trans_le hη_le_δ8, by linarith [hs.trans_le hη_le_δ8, hδ_def]⟩
  have hK_f_ge : ∀ x ∈ K_S, f q - (9 / 32 : ℝ) * r ^ 2 ≤ f x := by
    intro x hx
    have hx_src := hK_S_sub hx
    obtain ⟨v, ⟨z', hz', rfl⟩, hxEq⟩ := hx
    have hv : φ.toChart x = φ.coord.symm z' := by
      rw [← hxEq, φ.toChart.right_inv (hK_sub_target ⟨z', hz', rfl⟩)]
    rw [saddle_eq_quadratic φ hi_ne hwu hws hall hx_src, hv, LinearEquiv.apply_symm_apply]
    have hu_sq : (z' i_u) ^ 2 ≤ (3 * r / 4) ^ 2 := by
      have := hz'.1.2; nlinarith [sq_abs (z' i_u), abs_nonneg (z' i_u)]
    nlinarith [sq_nonneg (z' i_s)]
  have hX₁_eq_off : ∀ x ∉ K_S, X₁ x = X x := fun x hx => by
    simp only [X₁, hV_zero_off x hx, add_zero]
  have hy₁_st' : y₁ ∈ hX₁_adapted.flow.stableSet m₁ := by
    simpa [y₁] using shear_stable_transfer hf hX hX₁_adapted φ hi_ne hwu hws hall hr hrT
      hX₁_eq_off hK_f_ge (sgn := 1) (Or.inl rfl) (hs_small s₁ hs₁).2
      (by simpa [axisVec] using hy₁_st)
  have hy₂_st' : y₂ ∈ hX₁_adapted.flow.stableSet m₂ := by
    simpa [y₂] using shear_stable_transfer hf hX hX₁_adapted φ hi_ne hwu hws hall hr hrT
      hX₁_eq_off hK_f_ge (sgn := -1) (Or.inr rfl) (hs_small s₂ hs₂).2
      (by simpa [axisVec] using hy₂_st)
  have hy₁_ust' : y₁ ∈ hX₁_adapted.flow.unstableSet q := by
    simpa [y₁] using shear_unstable_curve hX₁_adapted φ hi_ne hwu hws hall hr hδ_def hrT
      hX₁_coord (hs_small s₁ hs₁).1 (hs_small s₂ hs₂).1 true
  have hy₂_ust' : y₂ ∈ hX₁_adapted.flow.unstableSet q := by
    simpa [y₂] using shear_unstable_curve hX₁_adapted φ hi_ne hwu hws hall hr hδ_def hrT
      hX₁_coord (hs_small s₁ hs₁).1 (hs_small s₂ hs₂).1 false
  exact ⟨X₁, hX₁_adapted, q, m₁, m₂, y₁, y₂, hq_crit, hq1, hm₁_crit, hm₁_0, hm₂_crit, hm₂_0, hm_ne,
    ⟨hy₁_ust', hy₁_st'⟩, ⟨hy₂_ust', hy₂_st'⟩⟩

/-! ### Section 4: Strictly separating the two minimum values -/

private lemma lower_min_strictly
    {f : S → ℝ} (hf : IsMorse (𝓡 2) f)
    {X : (x : S) → TangentSpace (𝓡 2) x} (hX : IsAdaptedPseudoGradient f X)
    {q m₁ m₂ y₁ y₂ : S}
    (hq_crit : mfderiv (𝓡 2) 𝓘(ℝ) f q = 0) (hq1 : manifoldMorseIndex (𝓡 2) f q = 1)
    (hm₁_crit : mfderiv (𝓡 2) 𝓘(ℝ) f m₁ = 0) (hm₁_0 : manifoldMorseIndex (𝓡 2) f m₁ = 0)
    (hm₂_crit : mfderiv (𝓡 2) 𝓘(ℝ) f m₂ = 0) (hm₂_0 : manifoldMorseIndex (𝓡 2) f m₂ = 0)
    (hm_ne : m₁ ≠ m₂)
    (hy₁ : y₁ ∈ hX.flow.unstableSet q ∩ hX.flow.stableSet m₁)
    (hy₂ : y₂ ∈ hX.flow.unstableSet q ∩ hX.flow.stableSet m₂)
    (hle : f m₂ ≤ f m₁) :
    ∃ (f₁ : S → ℝ) (hX₁ : IsAdaptedPseudoGradient f₁ X),
      IsMorse (𝓡 2) f₁ ∧
      (∀ j, criticalCount (𝓡 2) f₁ j = criticalCount (𝓡 2) f j) ∧
      mfderiv (𝓡 2) 𝓘(ℝ) f₁ q = 0 ∧ manifoldMorseIndex (𝓡 2) f₁ q = 1 ∧
      mfderiv (𝓡 2) 𝓘(ℝ) f₁ m₁ = 0 ∧ manifoldMorseIndex (𝓡 2) f₁ m₁ = 0 ∧
      mfderiv (𝓡 2) 𝓘(ℝ) f₁ m₂ = 0 ∧ manifoldMorseIndex (𝓡 2) f₁ m₂ = 0 ∧
      f₁ m₂ < f₁ m₁ ∧ f₁ m₁ < f₁ q ∧
      y₁ ∈ hX₁.flow.unstableSet q ∩ hX₁.flow.stableSet m₁ ∧
      y₂ ∈ hX₁.flow.unstableSet q ∩ hX₁.flow.stableSet m₂ := by
  classical
  have hfm₁_lt_q : f m₁ < f q := by
    have hreg : ∀ t : ℝ, mfderiv (𝓡 2) 𝓘(ℝ) f (hX.flow t y₁) ≠ 0 := by
      intro t h0
      have hfix : ∀ s, hX.flow s (hX.flow t y₁) = hX.flow t y₁ :=
        hX.flow_apply_of_mfderiv_eq_zero h0
      have hst : hX.flow t y₁ ∈ hX.flow.stableSet m₁ :=
        Flow.isInvariant_stableSet hX.flow m₁ t hy₁.2
      have hust : hX.flow t y₁ ∈ hX.flow.unstableSet q :=
        Flow.isInvariant_unstableSet hX.flow q t hy₁.1
      have heqm₁ : hX.flow t y₁ = m₁ :=
        tendsto_nhds_unique (by simp [hfix]) (Flow.mem_stableSet.1 hst)
      have heqq : hX.flow t y₁ = q :=
        tendsto_nhds_unique (by simp [hfix]) (Flow.mem_unstableSet.1 hust)
      have hqm : q = m₁ := heqq.symm.trans heqm₁
      rw [hqm] at hq1; omega
    have hstrict := hX.strictAnti_comp (hX.isMIntegralCurve_flow y₁) hreg
    have h1 : f m₁ ≤ f (hX.flow 1 y₁) :=
      Flow.le_of_mem_stableSet_of_antitone (Flow.isInvariant_stableSet hX.flow m₁ 1 hy₁.2)
        hf.contMDiff.continuous.continuousAt (hX.antitone_flow _)
    have h2 : f (hX.flow 1 y₁) < f (hX.flow 0 y₁) := hstrict zero_lt_one
    have h3 : f (hX.flow 0 y₁) ≤ f q := by
      rw [hX.flow.map_zero_apply]
      exact Flow.le_of_mem_unstableSet_of_antitone hy₁.1 hf.contMDiff.continuous.continuousAt
        (hX.antitone_flow y₁)
    linarith
  rcases hle.lt_or_eq with hlt | heq
  · exact ⟨f, hX, hf, fun _ => rfl, hq_crit, hq1, hm₁_crit, hm₁_0, hm₂_crit, hm₂_0,
      hlt, hfm₁_lt_q, hy₁, hy₂⟩
  · obtain ⟨φ₂, hφ₂⟩ := hX.exists_morseChart m₂ hm₂_crit
    obtain ⟨R, hR, hRT⟩ := φ₂.exists_pos_forall_norm_lt_mem_target
    set ρ := R / 2 with hρ_def
    have hρ : 0 < ρ := by positivity
    let Q : (Fin (finrank ℝ E2) → ℝ) → ℝ := fun z => ∑ i, (z i) ^ 2
    let ψ : ℝ → ℝ := fun s => 1 - Real.smoothTransition (2 * s / (ρ ^ 2) - 1)
    have hψ_cd : ContDiff ℝ ∞ ψ :=
      contDiff_const.sub (Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const))
    have hQ_cd : ContDiff ℝ ∞ Q :=
      ContDiff.sum fun i _ =>
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).contDiff).pow 2
    have hψ_one : ∀ s ≤ ρ ^ 2 / 2, ψ s = 1 := fun s hs => by
      have hle0 : 2 * s / (ρ ^ 2) - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one (by positivity)]; linarith
      simp [ψ, Real.smoothTransition.zero_of_nonpos hle0]
    have hψ_zero : ∀ s, ρ ^ 2 ≤ s → ψ s = 0 := fun s hs => by
      have hge1 : 1 ≤ 2 * s / (ρ ^ 2) - 1 := by
        rw [le_sub_iff_add_le, show (1 : ℝ) + 1 = 2 by norm_num, le_div_iff₀ (by positivity)]
        linarith
      simp [ψ, Real.smoothTransition.one_of_one_le hge1]
    have hψ_deriv_nonpos : ∀ s : ℝ, deriv ψ s ≤ 0 := by
      intro s
      have hmono : Monotone (fun t : ℝ => Real.smoothTransition (2 * t / (ρ ^ 2) - 1)) :=
        fun a b hab => Real.smoothTransition.monotone (by gcongr)
      have hsub : deriv ψ s =
          -deriv (fun t : ℝ => Real.smoothTransition (2 * t / (ρ ^ 2) - 1)) s := by
        have hg_cd : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (2 * t / (ρ ^ 2) - 1)) :=
          Real.smoothTransition.contDiff.comp
            (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const)
        have hd := (hg_cd.differentiable (by simp) s).hasDerivAt
        exact ((hasDerivAt_const s (1 : ℝ)).sub hd).deriv.trans (by ring)
      rw [hsub, neg_nonpos]
      exact hmono.deriv_nonneg
    let K₂_box : Set (Fin (finrank ℝ E2) → ℝ) := {z | Q z ≤ ρ ^ 2}
    have hK₂_sub : K₂_box ⊆ closedBall 0 ρ := by
      intro z hz
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hρ.le]
      intro i
      have hi_le : (z i) ^ 2 ≤ Q z :=
        Finset.single_le_sum (f := fun j => (z j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have hz' : Q z ≤ ρ ^ 2 := hz
      rw [Real.norm_eq_abs]
      nlinarith [sq_abs (z i), abs_nonneg (z i)]
    have hK₂_comp : IsCompact K₂_box :=
      (isCompact_closedBall _ _).of_isClosed_subset
        (isClosed_Iic.preimage hQ_cd.continuous) hK₂_sub
    have hK₂_target : φ₂.coord.symm '' K₂_box ⊆ φ₂.toChart.target := by
      rintro _ ⟨z, hz, rfl⟩
      exact hRT z ((mem_closedBall_zero_iff.1 (hK₂_sub hz)).trans_lt (by linarith [hρ_def]))
    let K₂ : Set S := φ₂.toChart.symm '' (φ₂.coord.symm '' K₂_box)
    have hK₂_S_comp : IsCompact K₂ :=
      (hK₂_comp.image
        φ₂.coord.symm.toLinearMap.continuous_of_finiteDimensional).image_of_continuousOn
        (φ₂.toChart.continuousOn_symm.mono hK₂_target)
    have hK₂_closed : IsClosed K₂ := hK₂_S_comp.isClosed
    have hK₂_src : K₂ ⊆ φ₂.toChart.source := by
      rintro _ ⟨v, hv, rfl⟩; exact φ₂.toChart.map_target (hK₂_target hv)
    let U₂ : Set S := {y ∈ φ₂.toChart.source | Q (φ₂.coord (φ₂.toChart y)) < ρ ^ 2 / 2}
    have hU₂_open : IsOpen U₂ := by
      have hcont : ContinuousOn (fun y => Q (φ₂.coord (φ₂.toChart y))) φ₂.toChart.source :=
        (hQ_cd.continuous.comp φ₂.continuous_coord).comp_continuousOn φ₂.toChart.continuousOn
      exact hcont.isOpen_inter_preimage φ₂.toChart.open_source isOpen_Iio
    have hm₂_U₂ : m₂ ∈ U₂ := by
      refine ⟨φ₂.mem_source, ?_⟩
      simp only [φ₂.apply_self, map_zero, Q, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_const_zero]
      positivity
    let f₁ : S → ℝ := fun y =>
      if y ∈ φ₂.toChart.source then f y - ψ (Q (φ₂.coord (φ₂.toChart y))) else f y
    have hf₁_eq_off : ∀ y, y ∉ K₂ → f₁ y = f y := by
      intro y hy
      dsimp only [f₁]
      split_ifs with hsrc
      · have hz_not : φ₂.coord (φ₂.toChart y) ∉ K₂_box := fun hz =>
          hy ⟨φ₂.toChart y, ⟨φ₂.coord (φ₂.toChart y), hz, LinearEquiv.symm_apply_apply _ _⟩,
            φ₂.toChart.left_inv hsrc⟩
        have hgt : ρ ^ 2 < Q (φ₂.coord (φ₂.toChart y)) := not_le.1 hz_not
        rw [hψ_zero _ hgt.le, sub_zero]
      · rfl
    have hf₁_eq_U₂ : ∀ y ∈ U₂, f₁ y = f y - 1 := by
      intro y hy
      simp only [f₁, hy.1, ↓reduceIte, hψ_one _ hy.2.le]
    let Lc : E2 →L[ℝ] (Fin (finrank ℝ E2) → ℝ) :=
      ContinuousLinearMap.mk φ₂.coord.toLinearMap
        φ₂.coord.toLinearMap.continuous_of_finiteDimensional
    let h_chart : E2 → ℝ := fun v => f m₂ + (2 : ℝ)⁻¹ * Q (φ₂.coord v) - ψ (Q (φ₂.coord v))
    have hh_chart_cd : ContDiff ℝ ∞ h_chart :=
      (contDiff_const.add (contDiff_const.mul (hQ_cd.comp Lc.contDiff))).sub
        (hψ_cd.comp (hQ_cd.comp Lc.contDiff))
    have hf₁_eqOn : EqOn f₁ (h_chart ∘ φ₂.toChart) φ₂.toChart.source := by
      intro y hy
      simp only [f₁, hy, ↓reduceIte, comp_apply, h_chart]
      have hfq := φ₂.eq_quadratic y hy
      have hsum : ∑ i, φ₂.weight i * (φ₂.coord (φ₂.toChart y) i) ^ 2 =
          Q (φ₂.coord (φ₂.toChart y)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [weight_eq_one_of_index_zero φ₂ hm₂_0 i, one_mul]
      rw [hfq, hsum]
    have hf₁_cd : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f₁ := by
      intro y
      by_cases hy : y ∈ φ₂.toChart.source
      · have hcomp : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (h_chart ∘ φ₂.toChart) y :=
          hh_chart_cd.contMDiff.contMDiffAt.comp y
            (contMDiffAt_of_mem_maximalAtlas φ₂.mem_maximalAtlas hy)
        exact hcomp.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (φ₂.toChart.open_source.mem_nhds hy) hf₁_eqOn)
      · have hyK : y ∉ K₂ := fun h => hy (hK₂_src h)
        exact hf.contMDiff.contMDiffAt.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hK₂_closed.isOpen_compl.mem_nhds hyK) hf₁_eq_off)
    have hfderiv_h : ∀ v : E2,
        fderiv ℝ h_chart v = (1 - 2 * deriv ψ (Q (φ₂.coord v))) • fderiv ℝ φ₂.quadratic v := by
      intro v
      have hQv_d : HasFDerivAt (fun w : E2 => Q (φ₂.coord w))
          ((2 : ℝ) • fderiv ℝ φ₂.quadratic v) v := by
        have hterm : ∀ i : Fin (finrank ℝ E2),
            HasFDerivAt (fun w : E2 => (φ₂.coord w i) ^ 2)
              ((2 * φ₂.coord v i) •
                ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).comp Lc)) v := fun i => by
          have hli : HasFDerivAt (fun w : E2 => φ₂.coord w i)
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).comp Lc) v :=
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).comp Lc).hasFDerivAt
          convert hli.pow 2 using 1
          ext w
          simp [pow_one]
        have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hterm i
        convert hsum using 1
        ext w
        simp only [smul_apply, φ₂.fderiv_quadratic_apply,
          sum_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul, Lc, ContinuousLinearMap.coe_mk',
          LinearEquiv.coe_toLinearMap, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [weight_eq_one_of_index_zero φ₂ hm₂_0 i]
        ring
      have hψQ_d : HasFDerivAt (fun w : E2 => ψ (Q (φ₂.coord w)))
          (deriv ψ (Q (φ₂.coord v)) • ((2 : ℝ) • fderiv ℝ φ₂.quadratic v)) v :=
        (hψ_cd.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt v hQv_d
      have hd : HasFDerivAt h_chart
          ((2 : ℝ)⁻¹ • ((2 : ℝ) • fderiv ℝ φ₂.quadratic v) -
            deriv ψ (Q (φ₂.coord v)) • ((2 : ℝ) • fderiv ℝ φ₂.quadratic v)) v :=
        ((hQv_d.const_mul (2 : ℝ)⁻¹).const_add (f m₂)).sub hψQ_d
      rw [hd.fderiv]
      ext w
      simp only [sub_apply, smul_apply, smul_eq_mul]
      ring
    have hmvf_src_scale : ∀ y ∈ φ₂.toChart.source,
        mvfderiv (𝓡 2) f₁ y =
          (1 - 2 * deriv ψ (Q (φ₂.coord (φ₂.toChart y)))) • mvfderiv (𝓡 2) f y := by
      intro y hy
      have h1 := mfderiv_eq_fderiv_comp_of_eqOn φ₂.mem_maximalAtlas_one hf₁_eqOn hy
      have h2 := mfderiv_eq_fderiv_comp_of_eqOn φ₂.mem_maximalAtlas_one φ₂.eqOn_quadratic hy
      ext v
      let w : E2 := mfderiv (𝓡 2) (𝓡 2) φ₂.toChart y v
      have h1v : mvfderiv (𝓡 2) f₁ y v = fderiv ℝ h_chart (φ₂.toChart y) w :=
        congrArg (fun L => (L v : ℝ)) h1
      have h2v : mvfderiv (𝓡 2) f y v = fderiv ℝ φ₂.quadratic (φ₂.toChart y) w :=
        congrArg (fun L => (L v : ℝ)) h2
      rw [h1v, hfderiv_h, smul_apply, smul_apply, h2v]
    have hcrit_iff : ∀ y : S, mfderiv (𝓡 2) 𝓘(ℝ) f₁ y = 0 ↔ mfderiv (𝓡 2) 𝓘(ℝ) f y = 0 := by
      intro y
      rw [← mvfderiv_eq_zero_iff, ← mvfderiv_eq_zero_iff]
      by_cases hy : y ∈ φ₂.toChart.source
      · rw [hmvf_src_scale y hy, smul_eq_zero]
        have hpos : 0 < 1 - 2 * deriv ψ (Q (φ₂.coord (φ₂.toChart y))) := by
          linarith [hψ_deriv_nonpos (Q (φ₂.coord (φ₂.toChart y)))]
        simp [hpos.ne']
      · have hyK : y ∉ K₂ := fun h => hy (hK₂_src h)
        have hev : f₁ =ᶠ[𝓝 y] f :=
          Filter.eventuallyEq_of_mem (hK₂_closed.isOpen_compl.mem_nhds hyK) hf₁_eq_off
        rw [Filter.EventuallyEq.mvfderiv_eq hev]
    have hf₁_eq_nhds_crit : ∀ y : S, mfderiv (𝓡 2) 𝓘(ℝ) f y = 0 →
        ∃ c : ℝ, f₁ =ᶠ[𝓝 y] fun z => f z + c := by
      intro y hy
      by_cases hym₂ : y = m₂
      · subst hym₂
        exact ⟨-1, Filter.eventuallyEq_of_mem (hU₂_open.mem_nhds hm₂_U₂) fun z hz => by
          rw [hf₁_eq_U₂ z hz]; ring⟩
      · have hy_not_src : y ∉ φ₂.toChart.source :=
          fun h => hym₂ ((φ₂.mfderiv_eq_zero_iff h).1 hy)
        have hy_notK : y ∉ K₂ := fun h => hy_not_src (hK₂_src h)
        exact ⟨0, Filter.eventuallyEq_of_mem (hK₂_closed.isOpen_compl.mem_nhds hy_notK)
          fun z hz => by rw [hf₁_eq_off z hz, add_zero]⟩
    have hf₁_morse : IsMorse (𝓡 2) f₁ := by
      refine isMorse_iff.2 ⟨hf₁_cd, fun y hy => ?_⟩
      have hy1 : mfderiv (𝓡 2) 𝓘(ℝ) f₁ y = 0 :=
        mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm.2 hy
      have hyf : mfderiv (𝓡 2) 𝓘(ℝ) f y = 0 := (hcrit_iff y).1 hy1
      obtain ⟨c, hev⟩ := hf₁_eq_nhds_crit y hyf
      have hnd := hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero hyf
      have hnd_add : IsManifoldNondegenerateCriticalPoint (𝓡 2) (fun z => f z + c) y := by
        rw [isManifoldNondegenerateCriticalPoint_iff] at hnd ⊢
        exact (isNondegenerateCriticalPoint_add_const_iff c).2 hnd
      exact hnd_add.congr_of_eventuallyEq hev.symm
    have hind_eq : ∀ y : S, mfderiv (𝓡 2) 𝓘(ℝ) f y = 0 →
        manifoldMorseIndex (𝓡 2) f₁ y = manifoldMorseIndex (𝓡 2) f y := by
      intro y hyf
      obtain ⟨c, hev⟩ := hf₁_eq_nhds_crit y hyf
      rw [manifoldMorseIndex_congr_of_eventuallyEq hev, manifoldMorseIndex_def,
        manifoldMorseIndex_def, morseIndex_def, morseIndex_def]
      congr 1
      ext v
      rw [hessianQuadraticForm_apply, hessianQuadraticForm_apply]
      have hfd : fderiv ℝ ((fun z => f z + c) ∘ (extChartAt (𝓡 2) y).symm) =
          fderiv ℝ (f ∘ (extChartAt (𝓡 2) y).symm) :=
        funext fun w => fderiv_add_const c
      rw [hfd]
    have hcount_eq : ∀ j, criticalCount (𝓡 2) f₁ j = criticalCount (𝓡 2) f j := by
      intro j
      rw [criticalCount_def, criticalCount_def]
      congr 1
      ext y
      simp only [mem_ofPred_eq, criticalPoints_eq_setOf_mfderiv_eq_zero]
      constructor
      · rintro ⟨hy, hj⟩
        have hyf := (hcrit_iff y).1 hy
        exact ⟨hyf, (hind_eq y hyf).symm.trans hj⟩
      · rintro ⟨hyf, hj⟩
        exact ⟨(hcrit_iff y).2 hyf, (hind_eq y hyf).trans hj⟩
    have hX₁_ad : IsAdaptedPseudoGradient f₁ X := by
      refine ⟨hX.contMDiff, fun y hy => ?_, fun p hp => ?_⟩
      · have hyf : mfderiv (𝓡 2) 𝓘(ℝ) f y ≠ 0 := fun h => hy ((hcrit_iff y).2 h)
        by_cases hy_src : y ∈ φ₂.toChart.source
        · have hpos : 0 < 1 - 2 * deriv ψ (Q (φ₂.coord (φ₂.toChart y))) := by
            linarith [hψ_deriv_nonpos (Q (φ₂.coord (φ₂.toChart y)))]
          rw [hmvf_src_scale y hy_src, smul_apply, smul_eq_mul]
          exact mul_neg_of_pos_of_neg hpos (hX.mvfderiv_apply_lt_zero y hyf)
        · have hyK : y ∉ K₂ := fun h => hy_src (hK₂_src h)
          have hev : f₁ =ᶠ[𝓝 y] f :=
            Filter.eventuallyEq_of_mem (hK₂_closed.isOpen_compl.mem_nhds hyK) hf₁_eq_off
          rw [Filter.EventuallyEq.mvfderiv_eq hev]
          exact hX.mvfderiv_apply_lt_zero y hyf
      · have hpf : mfderiv (𝓡 2) 𝓘(ℝ) f p = 0 := (hcrit_iff p).1 hp
        by_cases hpm₂ : p = m₂
        · rcases hpm₂.symm with rfl
          let φ₂' : MorseChart E2 f₁ m₂ :=
            { toChart := φ₂.toChart.restr U₂
              mem_maximalAtlas := restr_mem_maximalAtlas _ φ₂.mem_maximalAtlas hU₂_open
              mem_source := by
                rw [φ₂.toChart.restr_source' U₂ hU₂_open]
                exact ⟨φ₂.mem_source, hm₂_U₂⟩
              apply_self := φ₂.apply_self
              coord := φ₂.coord
              weight := φ₂.weight
              weight_eq_neg_one_or_eq_one := φ₂.weight_eq_neg_one_or_eq_one
              ncard_weight_neg := by rw [hind_eq m₂ hm₂_crit]; exact φ₂.ncard_weight_neg
              eq_quadratic := fun y hy => by
                rw [φ₂.toChart.restr_source' U₂ hU₂_open] at hy
                rw [hf₁_eq_U₂ y hy.2, hf₁_eq_U₂ m₂ hm₂_U₂, φ₂.eq_quadratic y hy.1,
                  OpenPartialHomeomorph.restr_apply]
                ring }
          refine ⟨φ₂', fun y hy => ?_⟩
          have hhy : y ∈ φ₂.toChart.source ∩ U₂ := by
            simpa only [φ₂', φ₂.toChart.restr_source' U₂ hU₂_open] using hy
          have hmf : mfderiv (𝓡 2) (𝓡 2) φ₂'.toChart y = mfderiv (𝓡 2) (𝓡 2) φ₂.toChart y := by
            refine Filter.EventuallyEq.mfderiv_eq ?_
            filter_upwards [(φ₂.toChart.open_source.inter hU₂_open).mem_nhds hhy] with w _
            rfl
          rw [hmf]
          exact hφ₂ y hhy.1
        · have hp_not_src : p ∉ φ₂.toChart.source :=
            fun h => hpm₂ ((φ₂.mfderiv_eq_zero_iff h).1 hpf)
          have hp_notK : p ∉ K₂ := fun h => hp_not_src (hK₂_src h)
          obtain ⟨φp, hφp⟩ := hX.exists_morseChart p hpf
          let φp' : MorseChart E2 f₁ p :=
            { toChart := φp.toChart.restr K₂ᶜ
              mem_maximalAtlas :=
                restr_mem_maximalAtlas _ φp.mem_maximalAtlas hK₂_closed.isOpen_compl
              mem_source := by
                rw [φp.toChart.restr_source' K₂ᶜ hK₂_closed.isOpen_compl]
                exact ⟨φp.mem_source, hp_notK⟩
              apply_self := φp.apply_self
              coord := φp.coord
              weight := φp.weight
              weight_eq_neg_one_or_eq_one := φp.weight_eq_neg_one_or_eq_one
              ncard_weight_neg := by rw [hind_eq p hpf]; exact φp.ncard_weight_neg
              eq_quadratic := fun y hy => by
                rw [φp.toChart.restr_source' K₂ᶜ hK₂_closed.isOpen_compl] at hy
                rw [hf₁_eq_off y hy.2, hf₁_eq_off p hp_notK]
                exact φp.eq_quadratic y hy.1 }
          refine ⟨φp', fun y hy => ?_⟩
          have hhy : y ∈ φp.toChart.source ∩ K₂ᶜ := by
            simpa only [φp', φp.toChart.restr_source' K₂ᶜ hK₂_closed.isOpen_compl] using hy
          have hmf : mfderiv (𝓡 2) (𝓡 2) φp'.toChart y = mfderiv (𝓡 2) (𝓡 2) φp.toChart y := by
            refine Filter.EventuallyEq.mfderiv_eq ?_
            filter_upwards [(φp.toChart.open_source.inter hK₂_closed.isOpen_compl).mem_nhds hhy]
              with w _
            rfl
          rw [hmf]
          exact hφp y hhy.1
    have hm₁_notK : m₁ ∉ K₂ := fun h =>
      hm_ne ((φ₂.mfderiv_eq_zero_iff (hK₂_src h)).1 hm₁_crit)
    have hq_notK : q ∉ K₂ := fun h => by
      have hqm₂ := (φ₂.mfderiv_eq_zero_iff (hK₂_src h)).1 hq_crit
      rw [hqm₂] at hq1; omega
    have hf₁_m₂ : f₁ m₂ = f m₂ - 1 := hf₁_eq_U₂ m₂ hm₂_U₂
    have hf₁_m₁ : f₁ m₁ = f m₁ := hf₁_eq_off m₁ hm₁_notK
    have hf₁_q : f₁ q = f q := hf₁_eq_off q hq_notK
    have hflow_eq : ∀ t y, hX₁_ad.flow t y = hX.flow t y := fun t y => by
      rw [hX₁_ad.flow_apply, hX.flow_apply]
    exact ⟨f₁, hX₁_ad, hf₁_morse, hcount_eq,
      (hcrit_iff q).2 hq_crit, (hind_eq q hq_crit).trans hq1,
      (hcrit_iff m₁).2 hm₁_crit, (hind_eq m₁ hm₁_crit).trans hm₁_0,
      (hcrit_iff m₂).2 hm₂_crit, (hind_eq m₂ hm₂_crit).trans hm₂_0,
      by linarith, by linarith,
      by simpa only [mem_inter_iff, Flow.mem_unstableSet, Flow.mem_stableSet, hflow_eq] using hy₁,
      by simpa only [mem_inter_iff, Flow.mem_unstableSet, Flow.mem_stableSet, hflow_eq] using hy₂⟩

end Shear

/-! ### Section 5: Public main theorem -/

/-- Given a Morse function `f` on a compact connected smooth 2-manifold `S` with at least two
critical points of index `0`, there exist a Morse function `f₁` with the same critical counts in
every index, an adapted pseudo-gradient `X₁` for `f₁`, a saddle `q` of index `1`, and two distinct
minima `m₁ ≠ m₂` of index `0` with `f₁ m₂ < f₁ m₁ < f₁ q`, whose unstable/stable connecting orbits
run directly from `q` to `m₁` and `m₂`. -/
public theorem exists_cancelling_saddle
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {f : S → ℝ} (hf : IsMorse (𝓡 2) f)
    (h2 : 2 ≤ (criticalCount (𝓡 2) f 0).toNat) :
    ∃ (f₁ : S → ℝ) (X₁ : (x : S) → TangentSpace (𝓡 2) x)
      (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (q m₁ m₂ y₁ y₂ : S),
      IsMorse (𝓡 2) f₁ ∧
      (∀ j, criticalCount (𝓡 2) f₁ j = criticalCount (𝓡 2) f j) ∧
      mfderiv (𝓡 2) 𝓘(ℝ) f₁ q = 0 ∧ manifoldMorseIndex (𝓡 2) f₁ q = 1 ∧
      mfderiv (𝓡 2) 𝓘(ℝ) f₁ m₁ = 0 ∧ manifoldMorseIndex (𝓡 2) f₁ m₁ = 0 ∧
      mfderiv (𝓡 2) 𝓘(ℝ) f₁ m₂ = 0 ∧ manifoldMorseIndex (𝓡 2) f₁ m₂ = 0 ∧
      m₁ ≠ m₂ ∧
      f₁ m₂ < f₁ m₁ ∧ f₁ m₁ < f₁ q ∧
      y₁ ∈ hX₁.flow.unstableSet q ∩ hX₁.flow.stableSet m₁ ∧
      y₂ ∈ hX₁.flow.unstableSet q ∩ hX₁.flow.stableSet m₂ := by
  obtain ⟨X, hX⟩ := hf.exists_isAdaptedPseudoGradient
  obtain ⟨X₁, hX₁, q, ma, mb, ya, yb, hq_crit, hq1, hma_crit, hma_0, hmb_crit, hmb_0, hmab,
    hya, hyb⟩ := exists_sheared_pseudoGradient hf hX h2
  rcases le_total (f mb) (f ma) with hle | hle
  · obtain ⟨f₁, hX₁', hf₁, hcnt, hqc, hq1', hm₁c, hm₁0, hm₂c, hm₂0, hlt1, hlt2, hy₁', hy₂'⟩ :=
      lower_min_strictly hf hX₁ hq_crit hq1 hma_crit hma_0 hmb_crit hmb_0 hmab hya hyb hle
    exact ⟨f₁, X₁, hX₁', q, ma, mb, ya, yb, hf₁, hcnt, hqc, hq1', hm₁c, hm₁0, hm₂c, hm₂0,
      hmab, hlt1, hlt2, hy₁', hy₂'⟩
  · obtain ⟨f₁, hX₁', hf₁, hcnt, hqc, hq1', hm₁c, hm₁0, hm₂c, hm₂0, hlt1, hlt2, hy₁', hy₂'⟩ :=
      lower_min_strictly hf hX₁ hq_crit hq1 hmb_crit hmb_0 hma_crit hma_0 hmab.symm hyb hya hle
    exact ⟨f₁, X₁, hX₁', q, mb, ma, yb, ya, hf₁, hcnt, hqc, hq1', hm₁c, hm₁0, hm₂c, hm₂0,
      hmab.symm, hlt1, hlt2, hy₁', hy₂'⟩

end TauCeti
