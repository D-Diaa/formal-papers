module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoEmbed

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Velocity-Localized and Full Phase-Space $L^\infty$ Sobolev Embeddings

1. Velocity-localized Sobolev embedding via `ContDiffBump` and the torus embedding
   `torus_pointwise_le_sobolev`.
2. Full phase-space embedding $H^N(\mathbb{T}^d \times \mathbb{R}^d) \hookrightarrow
   L^\infty(\mathbb{T}^d \times \mathbb{R}^d)$ for $N \ge d + 2$.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Topology

namespace MeasureTheory

section VelocityAndPhaseSobolev

/-- Velocity-only directional coordinate derivative on $\mathbb{R}^d$. -/
noncomputable def velOnlyDeriv {d : ℕ} (j : Fin d)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun s : ℝ ↦ g (v + s • EuclideanSpace.single j 1)) 0

@[simp]
lemma velOnlyDeriv_def {d : ℕ} (j : Fin d)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    velOnlyDeriv j g v = deriv (fun s : ℝ ↦ g (v + s • EuclideanSpace.single j 1)) 0 := rfl

lemma velOnlyDeriv_const {d : ℕ} (j : Fin d) (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    velOnlyDeriv j (fun _ ↦ c) v = 0 := by
  simp [velOnlyDeriv]

private lemma iterate_velOnlyDeriv_eq {d : ℕ} (j : Fin d)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ∀ (r : ℕ) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)),
      (velOnlyDeriv j)^[r] (fun w ↦ h x w) v = (velDeriv j)^[r] h x v
  | 0, _, _ => rfl
  | r + 1, x, v => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change deriv (fun s : ℝ ↦ ((velOnlyDeriv j)^[r] (fun w ↦ h x w))
        (v + s • EuclideanSpace.single j 1)) 0 =
      deriv (fun s : ℝ ↦ (velDeriv j)^[r] h x (v + s • EuclideanSpace.single j 1)) 0
    congr 1; ext s
    exact iterate_velOnlyDeriv_eq j h r x (v + s • EuclideanSpace.single j 1)

private lemma iteratedDeriv_add_left_zero (G : ℝ → ℝ) :
    ∀ (r : ℕ) (t : ℝ), iteratedDeriv r (fun s : ℝ ↦ G (t + s)) 0 = iteratedDeriv r G t
  | 0, t => by simp
  | r + 1, t => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have heq : deriv (fun s : ℝ ↦ G (t + s)) = fun s : ℝ ↦ deriv G (t + s) := by
      ext s; exact deriv_comp_const_add G t s
    rw [heq]
    exact iteratedDeriv_add_left_zero (deriv G) r t

private lemma iterate_velOnlyDeriv_eq_iteratedDeriv {d : ℕ} (j : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∀ (r : ℕ) (w : EuclideanSpace ℝ (Fin d)),
      (velOnlyDeriv j)^[r] f w =
        iteratedDeriv r (fun s : ℝ ↦ f (w + s • EuclideanSpace.single j 1)) 0
  | 0, _ => by simp
  | r + 1, w => by
    rw [Function.iterate_succ_apply']
    change deriv (fun t : ℝ ↦ (velOnlyDeriv j)^[r] f
      (w + t • EuclideanSpace.single j 1)) 0 = _
    have heq : (fun t : ℝ ↦ (velOnlyDeriv j)^[r] f (w + t • EuclideanSpace.single j 1)) =
        fun t : ℝ ↦ iteratedDeriv r (fun s : ℝ ↦ f (w + s • EuclideanSpace.single j 1)) t := by
      ext t
      rw [iterate_velOnlyDeriv_eq_iteratedDeriv j f r]
      have hs : (fun s : ℝ ↦ f ((w + t • EuclideanSpace.single j 1) +
            s • EuclideanSpace.single j 1)) =
          fun s : ℝ ↦ f (w + (t + s) • EuclideanSpace.single j 1) := by
        ext s; rw [add_assoc, ← add_smul]
      rw [hs]
      exact iteratedDeriv_add_left_zero (fun s ↦ f (w + s • EuclideanSpace.single j 1)) r t
    rw [heq, ← iteratedDeriv_succ]

private lemma iterate_velOnlyDeriv_translate {d : ℕ} (j : Fin d)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (v₀ w : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    (velOnlyDeriv j)^[r] (fun z ↦ g (v₀ + z)) w = (velOnlyDeriv j)^[r] g (v₀ + w) := by
  rw [iterate_velOnlyDeriv_eq_iteratedDeriv, iterate_velOnlyDeriv_eq_iteratedDeriv]
  congr 1; ext s; rw [add_assoc]

private lemma contDiff_velOnlyDeriv {d : ℕ} (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {k : ℕ} (hf : ContDiff ℝ (k + 1 : ℕ) f) :
    ContDiff ℝ k (velOnlyDeriv j f) := by
  have heq : velOnlyDeriv j f =
      fun w ↦ fderiv ℝ f w (EuclideanSpace.single j 1) := by
    ext w
    have hd : HasFDerivAt f (fderiv ℝ f w) (w + (0 : ℝ) • EuclideanSpace.single j 1) := by
      simpa only [zero_smul, add_zero] using
        ((hf.differentiable (by simp)).differentiableAt).hasFDerivAt
    have hl : HasDerivAt (fun s : ℝ ↦ w + s • EuclideanSpace.single j (1 : ℝ))
        (0 + (1 : ℝ) • EuclideanSpace.single j (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) w).add
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ)))
    rw [zero_add, one_smul] at hl
    have hcomp := hd.comp_hasDerivAt 0 hl
    simpa [velOnlyDeriv, Function.comp_def] using hcomp.deriv
  rw [heq]
  have hf' : ContDiff ℝ k (fderiv ℝ f) := hf.fderiv_right (m := k) le_rfl
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).contDiff.comp hf'

private lemma contDiff_iterate_velOnlyDeriv {d : ℕ} (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    ∀ (k r : ℕ), ContDiff ℝ (k + r : ℕ) f → ContDiff ℝ k ((velOnlyDeriv j)^[r] f)
  | _, 0, hf => by simpa using hf
  | k, r + 1, hf => by
    rw [Function.iterate_succ_apply']
    have hf1 : ContDiff ℝ ((k + 1) + r : ℕ) f := hf.of_le (by exact_mod_cast by omega)
    exact contDiff_velOnlyDeriv j (contDiff_iterate_velOnlyDeriv j (k + 1) r hf1)

private lemma iterate_velOnlyDeriv_mul {d : ℕ} (j : Fin d)
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ} {r : ℕ}
    (hf₁ : ContDiff ℝ r f₁) (hf₂ : ContDiff ℝ r f₂) (w : EuclideanSpace ℝ (Fin d)) :
    (velOnlyDeriv j)^[r] (fun z ↦ f₁ z * f₂ z) w =
      ∑ k ∈ Finset.range (r + 1),
        (r.choose k : ℝ) * (velOnlyDeriv j)^[k] f₁ w *
          (velOnlyDeriv j)^[r - k] f₂ w := by
  rw [iterate_velOnlyDeriv_eq_iteratedDeriv]
  have hl : ContDiff ℝ r (fun s : ℝ ↦ w + s • EuclideanSpace.single j 1) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have h1 : ContDiffAt ℝ r (fun s : ℝ ↦ f₁ (w + s • EuclideanSpace.single j 1)) 0 :=
    (hf₁.comp hl).contDiffAt
  have h2 : ContDiffAt ℝ r (fun s : ℝ ↦ f₂ (w + s • EuclideanSpace.single j 1)) 0 :=
    (hf₂.comp hl).contDiffAt
  have hmul := iteratedDeriv_fun_mul h1 h2
  rw [hmul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iterate_velOnlyDeriv_eq_iteratedDeriv, iterate_velOnlyDeriv_eq_iteratedDeriv]

private noncomputable def torusLift {d : ℕ} (y : UnitAddTorus (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (y i) : ℝ))

private lemma toUnitAddTorus_torusLift {d : ℕ} (y : UnitAddTorus (Fin d)) :
    toUnitAddTorus (torusLift y) = y := by
  ext i
  rw [toUnitAddTorus_apply]
  exact AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := (-1 / 2 : ℝ))

private lemma torusLift_toUnitAddTorus_of_mem_Q {d : ℕ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : ∀ i : Fin d, w i ∈ Ioc (-1 / 2 : ℝ) (1 / 2)) :
    torusLift (toUnitAddTorus w) = w := by
  ext i
  change (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (toUnitAddTorus w i) : ℝ) = w i
  rw [toUnitAddTorus_apply]
  have hmem : w i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := by
    have := hw i; norm_num at this ⊢; exact this
  exact AddCircle.equivIoc_coe_of_mem (p := (1 : ℝ)) (a := (-1 / 2 : ℝ)) hmem

private lemma norm_lt_half_mem_Q {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ < 1 / 2) :
    ∀ i : Fin d, w i ∈ Ioc (-1 / 2 : ℝ) (1 / 2) := fun i ↦ by
  have hi : |w i| ≤ ‖w‖ := PiLp.norm_apply_le w i
  have hlt : |w i| < 1 / 2 := hi.trans_lt hw
  rw [abs_lt] at hlt
  exact ⟨by linarith, by linarith⟩

private lemma norm_le_quarter_mem_Q {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ ≤ 1 / 4) :
    ∀ i : Fin d, w i ∈ Ioc (-1 / 2 : ℝ) (1 / 2) :=
  norm_lt_half_mem_Q (hw.trans_lt (by norm_num))

private lemma torusLift_zero {d : ℕ} : torusLift (0 : UnitAddTorus (Fin d)) = 0 := by
  have h0 : toUnitAddTorus (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
    ext i; simp [toUnitAddTorus_apply]
  have hmem : ∀ i : Fin d, (0 : EuclideanSpace ℝ (Fin d)) i ∈ Ioc (-1 / 2 : ℝ) (1 / 2) :=
    fun i ↦ by simp; norm_num
  simpa only [h0] using torusLift_toUnitAddTorus_of_mem_Q hmem

/-- Smooth radial bump function on $\mathbb{R}^d$ supported inside $\overline{B}(0, 1/4)$. -/
noncomputable def velBump (d : ℕ) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

@[simp]
lemma velBump_rIn (d : ℕ) : (velBump d).rIn = 1 / 8 := rfl

@[simp]
lemma velBump_rOut (d : ℕ) : (velBump d).rOut = 1 / 4 := rfl

private lemma velBump_eq_zero_of_norm_ge {d : ℕ} {w : EuclideanSpace ℝ (Fin d)}
    (hw : 1 / 4 ≤ ‖w‖) : velBump d w = 0 :=
  (velBump d).zero_of_le_dist (by simpa [velBump, dist_zero_right] using hw)

private lemma iterate_velOnlyDeriv_eq_zero_of_open {d : ℕ} (j : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hf : ∀ w ∈ U, f w = 0) :
    ∀ (r : ℕ) (w : EuclideanSpace ℝ (Fin d)), w ∈ U → (velOnlyDeriv j)^[r] f w = 0
  | 0, w, hw => hf w hw
  | r + 1, w, hw => by
    rw [Function.iterate_succ_apply']
    change deriv (fun s : ℝ ↦ (velOnlyDeriv j)^[r] f (w + s • EuclideanSpace.single j 1)) 0 = 0
    have hcont : ContinuousAt (fun s : ℝ ↦ w + s • EuclideanSpace.single j (1 : ℝ)) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), w + s • EuclideanSpace.single j (1 : ℝ) ∈ U :=
      hcont.preimage_mem_nhds (by simpa using hU.mem_nhds hw)
    have hzero : (fun s : ℝ ↦ (velOnlyDeriv j)^[r] f (w + s • EuclideanSpace.single j 1)) =ᶠ[𝓝 0]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hmem] with s hs
      exact iterate_velOnlyDeriv_eq_zero_of_open j f hU hf r _ hs
    rw [hzero.deriv_eq, deriv_const]

lemma exists_velBump_bound (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : Fin d) (k : ℕ), k ≤ d / 2 + 1 →
      ∀ w : EuclideanSpace ℝ (Fin d), |(velOnlyDeriv j)^[k] (velBump d) w| ≤ C := by
  let S := Finset.univ (α := Fin d) ×ˢ Finset.range (d / 2 + 2)
  have hbd : ∀ p ∈ S, ∃ M : ℝ, 0 ≤ M ∧
      ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
        |(velOnlyDeriv p.1)^[p.2] (velBump d) w| ≤ M := fun p _ ↦ by
    have hcd : ContDiff ℝ (0 + p.2 : ℕ) (velBump d) :=
      (velBump d).contDiff (n := (0 + p.2 : ℕ))
    have hcont : Continuous (fun w ↦ |(velOnlyDeriv p.1)^[p.2] (velBump d) w|) :=
      (contDiff_iterate_velOnlyDeriv p.1 0 p.2 hcd).continuous.abs
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)).exists_bound_of_continuousOn
        hcont.continuousOn
    refine ⟨max 0 M, le_max_left 0 M, fun w hw ↦ ?_⟩
    have h1 := hM w hw
    rw [Real.norm_eq_abs, abs_abs] at h1
    exact h1.trans (le_max_right 0 M)
  choose M hM_nn hM_le using fun p (hp : p ∈ S) ↦ hbd p hp
  refine ⟨∑ p ∈ S.attach, M p.1 p.2,
    Finset.sum_nonneg fun p _ ↦ hM_nn p.1 p.2, fun j k hk w ↦ ?_⟩
  have hpS : (j, k) ∈ S := Finset.mem_product.mpr
    ⟨Finset.mem_univ j, Finset.mem_range.mpr (by omega)⟩
  by_cases hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)
  · have hsingle : M (j, k) hpS ≤ ∑ p ∈ S.attach, M p.1 p.2 :=
      Finset.single_le_sum (f := fun p : {x // x ∈ S} ↦ M p.1 p.2)
        (fun p _ ↦ hM_nn p.1 p.2) (Finset.mem_attach S ⟨(j, k), hpS⟩)
    exact (hM_le (j, k) hpS w hw).trans hsingle
  · have hU : IsOpen (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 4))ᶜ :=
      Metric.isClosed_closedBall.isOpen_compl
    have hw_gt : 1 / 2 < ‖w‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hw
    have hwU : w ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 4))ᶜ := by
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
      linarith
    have hzero : (velOnlyDeriv j)^[k] (velBump d) w = 0 :=
      iterate_velOnlyDeriv_eq_zero_of_open j (velBump d) hU
        (fun z hz ↦ velBump_eq_zero_of_norm_ge (by
          simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
          exact hz.le))
        k w hwU
    rw [hzero, abs_zero]
    exact Finset.sum_nonneg fun p _ ↦ hM_nn p.1 p.2

/-- Uniform $L^\infty$ bound on velocity derivatives of `velBump d` up to order `d / 2 + 1`. -/
noncomputable def velBumpBound (d : ℕ) : ℝ :=
  Classical.choose (exists_velBump_bound d)

private lemma velBumpBound_nonneg (d : ℕ) : 0 ≤ velBumpBound d :=
  (Classical.choose_spec (exists_velBump_bound d)).1

private lemma abs_iterate_velOnlyDeriv_velBump_le {d : ℕ} (j : Fin d) {k : ℕ}
    (hk : k ≤ d / 2 + 1) (w : EuclideanSpace ℝ (Fin d)) :
    |(velOnlyDeriv j)^[k] (velBump d) w| ≤ velBumpBound d :=
  (Classical.choose_spec (exists_velBump_bound d)).2 j k hk w

/-- Explicit velocity-localized Sobolev embedding constant. -/
noncomputable def velSobolevConst (d : ℕ) : ℝ :=
  torusSobolevConst d * (1 + ((d / 2 + 2 : ℕ) : ℝ) *
    ∑ k ∈ Finset.range (d / 2 + 2), (((d / 2 + 1).choose k : ℝ) * velBumpBound d) ^ 2)

lemma velSobolevConst_pos (d : ℕ) : 0 < velSobolevConst d := by
  unfold velSobolevConst
  have ht := torusSobolevConst_pos d
  have hsum : 0 ≤ ∑ k ∈ Finset.range (d / 2 + 2),
      (((d / 2 + 1).choose k : ℝ) * velBumpBound d) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpos : 0 < 1 + ((d / 2 + 2 : ℕ) : ℝ) *
      ∑ k ∈ Finset.range (d / 2 + 2), (((d / 2 + 1).choose k : ℝ) * velBumpBound d) ^ 2 := by
    positivity
  exact mul_pos ht hpos

private lemma torus_bump_zero_outside {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) :
    let K : Set (UnitAddTorus (Fin d)) :=
      toUnitAddTorus '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 4)
    ∀ y ∉ K, velBump d (torusLift y) * g (v₀ + torusLift y) = 0 := by
  intro K y hy
  have hnot : torusLift y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 4) := by
    intro hmem
    exact hy ⟨torusLift y, hmem, toUnitAddTorus_torusLift y⟩
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
  rw [velBump_eq_zero_of_norm_ge hnot.le, zero_mul]

private lemma iterate_torusOnlyDeriv_eq_zero_of_open {d : ℕ} (j : Fin d)
    (F : UnitAddTorus (Fin d) → ℝ) {U : Set (UnitAddTorus (Fin d))}
    (hU : IsOpen U) (hF : ∀ y ∈ U, F y = 0) :
    ∀ (r : ℕ) (y : UnitAddTorus (Fin d)), y ∈ U → (torusOnlyDeriv j)^[r] F y = 0
  | 0, y, hy => hF y hy
  | r + 1, y, hy => by
    rw [Function.iterate_succ_apply']
    change deriv (fun s : ℝ ↦ (torusOnlyDeriv j)^[r] F
      (y + toUnitAddTorus (s • EuclideanSpace.single j 1))) 0 = 0
    have hcont : ContinuousAt
        (fun s : ℝ ↦ y + toUnitAddTorus (s • EuclideanSpace.single j (1 : ℝ))) 0 :=
      (continuous_const.add (continuous_toUnitAddTorus.comp
        (continuous_id.smul continuous_const))).continuousAt
    have hmem : ∀ᶠ s in 𝓝 (0 : ℝ),
        y + toUnitAddTorus (s • EuclideanSpace.single j (1 : ℝ)) ∈ U :=
      hcont.preimage_mem_nhds (by simpa using hU.mem_nhds hy)
    have hzero : (fun s : ℝ ↦ (torusOnlyDeriv j)^[r] F
        (y + toUnitAddTorus (s • EuclideanSpace.single j 1))) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hmem] with s hs
      exact iterate_torusOnlyDeriv_eq_zero_of_open j F hU hF r _ hs
    rw [hzero.deriv_eq, deriv_const]

private lemma iterate_torusOnlyDeriv_eq_velOnlyDeriv_on_ball {d : ℕ} (j : Fin d)
    (F : UnitAddTorus (Fin d) → ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hagree : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      F (toUnitAddTorus w) = ψ w) :
    ∀ (r : ℕ) (w : EuclideanSpace ℝ (Fin d)),
      w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
      (torusOnlyDeriv j)^[r] F (toUnitAddTorus w) = (velOnlyDeriv j)^[r] ψ w
  | 0, w, hw => hagree w hw
  | r + 1, w, hw => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change deriv (fun s : ℝ ↦ (torusOnlyDeriv j)^[r] F
        (toUnitAddTorus w + toUnitAddTorus (s • EuclideanSpace.single j 1))) 0 =
      deriv (fun s : ℝ ↦ (velOnlyDeriv j)^[r] ψ (w + s • EuclideanSpace.single j 1)) 0
    have hcont : ContinuousAt (fun s : ℝ ↦ w + s • EuclideanSpace.single j (1 : ℝ)) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hmem : ∀ᶠ s in 𝓝 (0 : ℝ),
        w + s • EuclideanSpace.single j (1 : ℝ) ∈
          Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) :=
      hcont.preimage_mem_nhds (by simpa using Metric.isOpen_ball.mem_nhds hw)
    have hev : (fun s : ℝ ↦ (torusOnlyDeriv j)^[r] F
          (toUnitAddTorus w + toUnitAddTorus (s • EuclideanSpace.single j 1))) =ᶠ[𝓝 0]
        fun s : ℝ ↦ (velOnlyDeriv j)^[r] ψ (w + s • EuclideanSpace.single j 1) := by
      filter_upwards [hmem] with s hs
      rw [← toUnitAddTorus_add]
      exact iterate_torusOnlyDeriv_eq_velOnlyDeriv_on_ball j F ψ hagree r _ hs
    exact hev.deriv_eq

private lemma contDiff_torus_bump_lift {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ (d / 2 + 1 : ℕ) g)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    let φ : UnitAddTorus (Fin d) → ℝ := fun y ↦ velBump d (torusLift y) * g (v₀ + torusLift y)
    ∀ x₀ : UnitAddTorus (Fin d), ContDiff ℝ (d / 2 + 1 : ℕ)
      (fun u : EuclideanSpace ℝ (Fin d) ↦ φ (x₀ + toUnitAddTorus u)) := by
  intro φ x₀
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ velBump d w * g (v₀ + w)
  have hψ_cd : ContDiff ℝ (d / 2 + 1 : ℕ) ψ :=
    ((velBump d).contDiff (n := (d / 2 + 1 : ℕ))).mul
      (hg.comp (contDiff_const.add contDiff_id))
  have hat0 : ∀ y₀ : UnitAddTorus (Fin d), ContDiffAt ℝ (d / 2 + 1 : ℕ)
      (fun u : EuclideanSpace ℝ (Fin d) ↦ φ (y₀ + toUnitAddTorus u)) 0 := fun y₀ ↦ by
    let K : Set (UnitAddTorus (Fin d)) :=
      toUnitAddTorus '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 4)
    by_cases hyK : y₀ ∈ K
    · obtain ⟨w₀, hw₀, rfl⟩ := hyK
      have hw₀_norm : ‖w₀‖ ≤ 1 / 4 := by simpa [dist_zero_right] using hw₀
      have hev : (fun u : EuclideanSpace ℝ (Fin d) ↦
            φ (toUnitAddTorus w₀ + toUnitAddTorus u)) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin d))]
          fun u ↦ ψ (w₀ + u) := by
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d))
          (by norm_num : (0 : ℝ) < 1 / 8)] with u hu
        have hu_norm : ‖u‖ < 1 / 8 := by simpa [dist_zero_right] using hu
        have hsum_norm : ‖w₀ + u‖ < 1 / 2 :=
          (norm_add_le w₀ u).trans_lt (by linarith)
        rw [← toUnitAddTorus_add]
        have hl : torusLift (toUnitAddTorus (w₀ + u)) = w₀ + u :=
          torusLift_toUnitAddTorus_of_mem_Q (norm_lt_half_mem_Q hsum_norm)
        simp only [φ, ψ, hl]
      exact ((hψ_cd.comp (contDiff_const.add contDiff_id)).contDiffAt).congr_of_eventuallyEq hev
    · have hK_closed : IsClosed K :=
        ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 4)).image
          continuous_toUnitAddTorus).isClosed
      have hcont : ContinuousAt
          (fun u : EuclideanSpace ℝ (Fin d) ↦ y₀ + toUnitAddTorus u) 0 :=
        (continuous_const.add continuous_toUnitAddTorus).continuousAt
      have hmem : ∀ᶠ u in 𝓝 (0 : EuclideanSpace ℝ (Fin d)), y₀ + toUnitAddTorus u ∈ Kᶜ :=
        hcont.preimage_mem_nhds (by simpa using hK_closed.isOpen_compl.mem_nhds hyK)
      have hev : (fun u : EuclideanSpace ℝ (Fin d) ↦ φ (y₀ + toUnitAddTorus u)) =ᶠ[𝓝 0]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [hmem] with u hu
        exact torus_bump_zero_outside g v₀ _ hu
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  rw [contDiff_iff_contDiffAt]
  intro u₀
  have hshift : (fun u : EuclideanSpace ℝ (Fin d) ↦ φ (x₀ + toUnitAddTorus u)) =
      fun u ↦ φ ((x₀ + toUnitAddTorus u₀) + toUnitAddTorus (u - u₀)) := by
    ext u
    rw [add_assoc, ← toUnitAddTorus_add, add_sub_cancel]
  rw [hshift]
  have hlin : ContDiffAt ℝ (d / 2 + 1 : ℕ)
      (fun u : EuclideanSpace ℝ (Fin d) ↦ u - u₀) u₀ :=
    (contDiff_id.sub contDiff_const).contDiffAt
  have hat' : ContDiffAt ℝ (d / 2 + 1 : ℕ)
      (fun w : EuclideanSpace ℝ (Fin d) ↦ φ ((x₀ + toUnitAddTorus u₀) + toUnitAddTorus w)) 0 :=
    hat0 (x₀ + toUnitAddTorus u₀)
  rw [← sub_self u₀] at hat'
  exact hat'.comp (f := fun u : EuclideanSpace ℝ (Fin d) ↦ u - u₀) u₀ hlin

private lemma integrable_finset_sum_vel {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a s)
    have hs_int := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine (ha_int.add hs_int).congr (.of_forall fun x ↦ ?_)
    simp [Finset.sum_insert ha]

private lemma integral_finset_sum_vel {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a s)
    have hs_int := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int := integrable_finset_sum_vel s hs_int
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int hsum_int, ih hs_int]

private lemma integral_torus_eq_setIntegral_Q {d : ℕ} (F : UnitAddTorus (Fin d) → ℝ)
    (hF : Continuous F) :
    (∫ y : UnitAddTorus (Fin d), F y) =
      ∫ w in {w : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, w i ∈ Ioc (-1 / 2 : ℝ) (1 / 2)},
        F (toUnitAddTorus w) := by
  let f : (Fin d → ℝ) → UnitAddTorus (Fin d) :=
    fun x ↦ toUnitAddTorus (MeasurableEquiv.toLp 2 (Fin d → ℝ) x)
  have hf_eq : f = fun x i ↦ (x i : UnitAddCircle) := by
    ext x i; rfl
  have hmp1 : MeasurePreserving f
      (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)))
      (Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle) := by
    rw [hf_eq]
    exact measurePreserving_pi _ _ fun _ ↦ by
      simpa [AddCircle.volume_eq_smul_haarAddCircle] using
        UnitAddCircle.measurePreserving_mk (-1 / 2)
  have hvol : (volume : Measure (UnitAddTorus (Fin d))) =
      Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle :=
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle
  have hres : (Measure.pi fun _ : Fin d ↦
        (volume : Measure ℝ).restrict (Ioc (-1 / 2 : ℝ) (-1 / 2 + 1))) =
      (volume : Measure (Fin d → ℝ)).restrict
        {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Ioc (-1 / 2 : ℝ) (1 / 2)} := by
    rw [← Measure.restrict_pi_pi (fun _ : Fin d ↦ (volume : Measure ℝ))
      (fun _ : Fin d ↦ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1))]
    congr 2
    ext x
    simp only [Set.mem_univ_pi]
    norm_num
  have hf_meas : Measurable f :=
    continuous_toUnitAddTorus.measurable.comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable
  have h1 : (∫ y : UnitAddTorus (Fin d), F y) =
      ∫ x in {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Ioc (-1 / 2 : ℝ) (1 / 2)}, F (f x) := by
    rw [hvol, ← hmp1.map_eq, integral_map hf_meas.aemeasurable hF.aestronglyMeasurable, hres]
  have hQ_eq : {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Ioc (-1 / 2 : ℝ) (1 / 2)} =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)) ⁻¹'
        {w : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, w i ∈ Ioc (-1 / 2 : ℝ) (1 / 2)} := by
    ext x; rfl
  rw [h1, hQ_eq]
  have hmp2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  have hset := hmp2.setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
    (fun w : EuclideanSpace ℝ (Fin d) ↦ F (toUnitAddTorus w))
    {w : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, w i ∈ Ioc (-1 / 2 : ℝ) (1 / 2)}
  dsimp only [f]
  exact hset

/-- Velocity-localized Sobolev embedding on $\mathbb{R}^d$: for any `g` of class
$C^{d/2+1}$ whose coordinate derivatives `(velOnlyDeriv j)^[r] g` ($r \le d/2 + 1$) are
square-integrable, `(g v₀)^2 ≤ velSobolevConst d *
(∫ g^2 + ∑ j, ∑ r ≤ d/2+1, ∫ (∂_{v_j}^r g)^2)`. -/
theorem vel_pointwise_le_sobolev {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ (d / 2 + 1 : ℕ) g)
    (hint0 : Integrable (fun v ↦ (g v) ^ 2) volume)
    (hint : ∀ (j : Fin d) (r : ℕ), r ≤ d / 2 + 1 →
      Integrable (fun v ↦ ((velOnlyDeriv j)^[r] g v) ^ 2) volume)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    (g v₀) ^ 2 ≤ velSobolevConst d *
      ((∫ v : EuclideanSpace ℝ (Fin d), (g v) ^ 2) +
        ∑ j : Fin d, ∑ r ∈ Finset.range (d / 2 + 2),
          ∫ v : EuclideanSpace ℝ (Fin d), ((velOnlyDeriv j)^[r] g v) ^ 2) := by
  let Q : Set (EuclideanSpace ℝ (Fin d)) :=
    {w : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, w i ∈ Ioc (-1 / 2 : ℝ) (1 / 2)}
  have hQ_meas : MeasurableSet Q :=
    (MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc).preimage
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
  let φ : UnitAddTorus (Fin d) → ℝ := fun y ↦ velBump d (torusLift y) * g (v₀ + torusLift y)
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ velBump d w * g (v₀ + w)
  have hφ_cd := contDiff_torus_bump_lift hg v₀
  have hφ_sm : IsPhaseSmooth d (d / 2 + 1 : ℕ) (fun y (_ : EuclideanSpace ℝ (Fin d)) ↦ φ y) := by
    intro x₀
    exact (hφ_cd x₀).comp contDiff_fst
  have hφ_cont : Continuous φ :=
    hφ_sm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := (0 : EuclideanSpace ℝ (Fin d)))))
  have hφ0 : φ 0 = g v₀ := by
    have hb0 : velBump d (0 : EuclideanSpace ℝ (Fin d)) = 1 :=
      (velBump d).one_of_mem_closedBall (Metric.mem_closedBall_self (velBump d).rIn_pos.le)
    simp only [φ, torusLift_zero, add_zero, hb0, one_mul]
  have htor := torus_pointwise_le_sobolev φ hφ_cd 0
  rw [hφ0] at htor
  have h0_eq : (∫ y : UnitAddTorus (Fin d), (φ y) ^ 2) =
      ∫ w in Q, (ψ w) ^ 2 := by
    rw [integral_torus_eq_setIntegral_Q (fun y ↦ (φ y) ^ 2) (hφ_cont.pow 2)]
    refine setIntegral_congr_fun hQ_meas fun w hw ↦ ?_
    change (velBump d (torusLift (toUnitAddTorus w)) *
      g (v₀ + torusLift (toUnitAddTorus w))) ^ 2 = (ψ w) ^ 2
    rw [torusLift_toUnitAddTorus_of_mem_Q hw]
  have h0_le : (∫ y : UnitAddTorus (Fin d), (φ y) ^ 2) ≤
      ∫ v : EuclideanSpace ℝ (Fin d), (g v) ^ 2 := by
    rw [h0_eq]
    have hg_shift : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ (g (v₀ + w)) ^ 2) volume :=
      hint0.comp_add_left v₀
    have hψ_le_g : ∀ w, (ψ w) ^ 2 ≤ (g (v₀ + w)) ^ 2 := fun w ↦ by
      have hb0 : 0 ≤ velBump d w := (velBump d).nonneg' w
      have hb1 : velBump d w ≤ 1 := (velBump d).le_one
      have hsq_b : (velBump d w) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one, abs_of_nonneg hb0]; exact hb1
      dsimp only [ψ]
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) hsq_b
    have hψ_cont : Continuous (fun w ↦ (ψ w) ^ 2) :=
      (((velBump d).continuous.mul (hg.continuous.comp
        (continuous_const.add continuous_id))).pow 2)
    have hψ_int : Integrable (fun w ↦ (ψ w) ^ 2) volume := by
      refine hg_shift.mono' hψ_cont.aestronglyMeasurable (.of_forall fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hψ_le_g w
    calc (∫ w in Q, (ψ w) ^ 2)
        ≤ ∫ w : EuclideanSpace ℝ (Fin d), (ψ w) ^ 2 :=
          setIntegral_le_integral hψ_int (.of_forall fun _ ↦ sq_nonneg _)
      _ ≤ ∫ w : EuclideanSpace ℝ (Fin d), (g (v₀ + w)) ^ 2 :=
          integral_mono hψ_int hg_shift hψ_le_g
      _ = ∫ v : EuclideanSpace ℝ (Fin d), (g v) ^ 2 :=
          integral_add_left_eq_self (fun v ↦ (g v) ^ 2) v₀
  let Ck : ℕ → ℝ := fun k ↦ ((d / 2 + 1).choose k : ℝ) * velBumpBound d
  let K : ℝ := ((d / 2 + 2 : ℕ) : ℝ) * ∑ k ∈ Finset.range (d / 2 + 2), (Ck k) ^ 2
  have hK_nn : 0 ≤ K := by positivity
  have hj_le : ∀ j : Fin d,
      (∫ y : UnitAddTorus (Fin d), ((torusOnlyDeriv j)^[d / 2 + 1] φ y) ^ 2) ≤
        K * (∑ r ∈ Finset.range (d / 2 + 2),
          ∫ v : EuclideanSpace ℝ (Fin d), ((velOnlyDeriv j)^[r] g v) ^ 2) := fun j ↦ by
    have hK_closed : IsClosed
        (toUnitAddTorus '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 4)) :=
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 4)).image
        continuous_toUnitAddTorus).isClosed
    have hU_open : IsOpen (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 4))ᶜ :=
      Metric.isClosed_closedBall.isOpen_compl
    have hag : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
        φ (toUnitAddTorus w) = ψ w :=
      fun w hw ↦ by
        have hl : torusLift (toUnitAddTorus w) = w :=
          torusLift_toUnitAddTorus_of_mem_Q
            (norm_lt_half_mem_Q (by simpa [dist_zero_right] using hw))
        simp only [φ, ψ, hl]
    have hagree_Q : ∀ w ∈ Q, (torusOnlyDeriv j)^[d / 2 + 1] φ (toUnitAddTorus w) =
        (velOnlyDeriv j)^[d / 2 + 1] ψ w := fun w hw ↦ by
      by_cases hw_ball : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)
      · exact iterate_torusOnlyDeriv_eq_velOnlyDeriv_on_ball j φ ψ hag (d / 2 + 1) w hw_ball
      · have hw_norm : 1 / 2 ≤ ‖w‖ := by
          simpa [Metric.mem_ball, dist_zero_right, not_lt] using hw_ball
        have hnotK : toUnitAddTorus w ∉
            toUnitAddTorus '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 4) := by
          rintro ⟨z, hz, heq⟩
          have hz_norm : ‖z‖ ≤ 1 / 4 := by simpa [dist_zero_right] using hz
          have hz_Q := norm_le_quarter_mem_Q hz_norm
          have hlift : torusLift (toUnitAddTorus z) = torusLift (toUnitAddTorus w) := by rw [heq]
          rw [torusLift_toUnitAddTorus_of_mem_Q hz_Q, torusLift_toUnitAddTorus_of_mem_Q hw] at hlift
          subst hlift; linarith
        have htor_0 : (torusOnlyDeriv j)^[d / 2 + 1] φ (toUnitAddTorus w) = 0 :=
          iterate_torusOnlyDeriv_eq_zero_of_open j φ hK_closed.isOpen_compl
            (fun y hy ↦ torus_bump_zero_outside g v₀ y hy) (d / 2 + 1) (toUnitAddTorus w) hnotK
        have hwU : w ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 4))ᶜ := by
          simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
          linarith
        have hvel_0 : (velOnlyDeriv j)^[d / 2 + 1] ψ w = 0 :=
          iterate_velOnlyDeriv_eq_zero_of_open j ψ hU_open
            (fun z hz ↦ by
              simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
              simp only [ψ, velBump_eq_zero_of_norm_ge hz.le, zero_mul])
            (d / 2 + 1) w hwU
        rw [htor_0, hvel_0]
    have htor_cont : Continuous (fun y : UnitAddTorus (Fin d) ↦
        ((torusOnlyDeriv j)^[d / 2 + 1] φ y) ^ 2) := by
      have heq_f : (fun y : UnitAddTorus (Fin d) ↦ (torusOnlyDeriv j)^[d / 2 + 1] φ y) =
          fun y ↦ (torusDeriv j)^[d / 2 + 1]
            (fun y (_ : EuclideanSpace ℝ (Fin d)) ↦ φ y) y 0 := by
        ext y; exact iterate_torusOnlyDeriv_eq j (d / 2 + 1) (fun y _ ↦ φ y) y 0
      have hiter_sm : IsPhaseSmooth d (0 : ℕ) ((torusDeriv j)^[d / 2 + 1]
          (fun y (_ : EuclideanSpace ℝ (Fin d)) ↦ φ y)) := by
        have hind : ∀ (r m : ℕ) (F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
            IsPhaseSmooth d (m + r : ℕ) F → IsPhaseSmooth d m ((torusDeriv j)^[r] F) := by
          intro r
          induction r with
          | zero => intro m F hF; simpa using hF
          | succ r ih =>
            intro m F hF
            rw [Function.iterate_succ_apply']
            exact (ih (m + 1) F (hF.of_le (by exact_mod_cast by omega))).torusDeriv_smooth j
        exact hind (d / 2 + 1) 0 _ (by simpa using hφ_sm :
          IsPhaseSmooth d (0 + (d / 2 + 1) : ℕ) (fun y (_ : EuclideanSpace ℝ (Fin d)) ↦ φ y))
      have hc0 : Continuous (fun y : UnitAddTorus (Fin d) ↦
          (torusOnlyDeriv j)^[d / 2 + 1] φ y) := by
        rw [heq_f]
        exact hiter_sm.continuous.comp
          (continuous_id.prodMk (continuous_const (y := (0 : EuclideanSpace ℝ (Fin d)))))
      exact hc0.pow 2
    have htor_eq_Q : (∫ y : UnitAddTorus (Fin d), ((torusOnlyDeriv j)^[d / 2 + 1] φ y) ^ 2) =
        ∫ w in Q, ((velOnlyDeriv j)^[d / 2 + 1] ψ w) ^ 2 := by
      rw [integral_torus_eq_setIntegral_Q
        (fun y ↦ ((torusOnlyDeriv j)^[d / 2 + 1] φ y) ^ 2) htor_cont]
      refine setIntegral_congr_fun hQ_meas fun w hw ↦ by rw [hagree_Q w hw]
    have hψ_cd : ContDiff ℝ (0 + (d / 2 + 1) : ℕ) ψ :=
      (((velBump d).contDiff (n := (d / 2 + 1 : ℕ))).mul
        (hg.comp (contDiff_const.add contDiff_id))).of_le (by simp)
    have hψ_cont : Continuous (fun w ↦ ((velOnlyDeriv j)^[d / 2 + 1] ψ w) ^ 2) :=
      (contDiff_iterate_velOnlyDeriv j 0 (d / 2 + 1) hψ_cd).continuous.pow 2
    have hleib : ∀ w : EuclideanSpace ℝ (Fin d),
        ((velOnlyDeriv j)^[d / 2 + 1] ψ w) ^ 2 ≤
          ((d / 2 + 2 : ℕ) : ℝ) * ∑ k ∈ Finset.range (d / 2 + 2),
            (Ck k) ^ 2 * ((velOnlyDeriv j)^[d / 2 + 1 - k] g (v₀ + w)) ^ 2 := fun w ↦ by
      have hg_shift : ContDiff ℝ (d / 2 + 1 : ℕ) (fun z : EuclideanSpace ℝ (Fin d) ↦ g (v₀ + z)) :=
        hg.comp (contDiff_const.add contDiff_id)
      have hm := iterate_velOnlyDeriv_mul j
        ((velBump d).contDiff (n := (d / 2 + 1 : ℕ))) hg_shift w
      change ((velOnlyDeriv j)^[d / 2 + 1] ψ w) ^ 2 ≤ _
      rw [hm]
      have habs : |∑ k ∈ Finset.range (d / 2 + 2),
            ((d / 2 + 1).choose k : ℝ) * (velOnlyDeriv j)^[k] (velBump d) w *
              (velOnlyDeriv j)^[d / 2 + 1 - k] (fun z ↦ g (v₀ + z)) w| ≤
          ∑ k ∈ Finset.range (d / 2 + 2),
            Ck k * |(velOnlyDeriv j)^[d / 2 + 1 - k] g (v₀ + w)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
        have hk_le : k ≤ d / 2 + 1 := by
          have := Finset.mem_range.mp hk; omega
        rw [iterate_velOnlyDeriv_translate, abs_mul, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
        dsimp only [Ck]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (abs_iterate_velOnlyDeriv_velBump_le j hk_le w) (abs_nonneg _))
          (Nat.cast_nonneg _)
      have hsq1 : (∑ k ∈ Finset.range (d / 2 + 2),
            ((d / 2 + 1).choose k : ℝ) * (velOnlyDeriv j)^[k] (velBump d) w *
              (velOnlyDeriv j)^[d / 2 + 1 - k] (fun z ↦ g (v₀ + z)) w) ^ 2 ≤
          (∑ k ∈ Finset.range (d / 2 + 2),
            Ck k * |(velOnlyDeriv j)^[d / 2 + 1 - k] g (v₀ + w)|) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hsq2 : (∑ k ∈ Finset.range (d / 2 + 2),
            Ck k * |(velOnlyDeriv j)^[d / 2 + 1 - k] g (v₀ + w)|) ^ 2 ≤
          ((d / 2 + 2 : ℕ) : ℝ) * ∑ k ∈ Finset.range (d / 2 + 2),
            (Ck k * |(velOnlyDeriv j)^[d / 2 + 1 - k] g (v₀ + w)|) ^ 2 := by
        simpa [Finset.card_range] using sq_sum_le_card_mul_sum_sq
          (s := Finset.range (d / 2 + 2))
          (f := fun k ↦ Ck k * |(velOnlyDeriv j)^[d / 2 + 1 - k] g (v₀ + w)|)
      refine hsq1.trans (hsq2.trans_eq ?_)
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, sq_abs]
    have hterm_int : ∀ k ∈ Finset.range (d / 2 + 2),
        Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
          (Ck k) ^ 2 * ((velOnlyDeriv j)^[d / 2 + 1 - k] g (v₀ + w)) ^ 2) volume := fun k hk ↦ by
      have hr : d / 2 + 1 - k ≤ d / 2 + 1 := Nat.sub_le _ _
      have hsh : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
          ((velOnlyDeriv j)^[d / 2 + 1 - k] g (v₀ + w)) ^ 2) volume :=
        (hint j _ hr).comp_add_left v₀
      exact hsh.const_mul _
    have hrhs_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        ((d / 2 + 2 : ℕ) : ℝ) * ∑ k ∈ Finset.range (d / 2 + 2),
          (Ck k) ^ 2 * ((velOnlyDeriv j)^[d / 2 + 1 - k] g (v₀ + w)) ^ 2) volume :=
      (integrable_finset_sum_vel (Finset.range (d / 2 + 2)) hterm_int).const_mul _
    have hψ_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        ((velOnlyDeriv j)^[d / 2 + 1] ψ w) ^ 2) volume := by
      refine hrhs_int.mono' hψ_cont.aestronglyMeasurable (.of_forall fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hleib w
    have hmono := calc (∫ w in Q, ((velOnlyDeriv j)^[d / 2 + 1] ψ w) ^ 2)
        ≤ ∫ w : EuclideanSpace ℝ (Fin d), ((velOnlyDeriv j)^[d / 2 + 1] ψ w) ^ 2 :=
          setIntegral_le_integral hψ_int (.of_forall fun _ ↦ sq_nonneg _)
      _ ≤ ∫ w : EuclideanSpace ℝ (Fin d),
            ((d / 2 + 2 : ℕ) : ℝ) * ∑ k ∈ Finset.range (d / 2 + 2),
              (Ck k) ^ 2 * ((velOnlyDeriv j)^[d / 2 + 1 - k] g (v₀ + w)) ^ 2 :=
          integral_mono hψ_int hrhs_int hleib
    have hrhs_eq : (∫ w : EuclideanSpace ℝ (Fin d),
          ((d / 2 + 2 : ℕ) : ℝ) * ∑ k ∈ Finset.range (d / 2 + 2),
            (Ck k) ^ 2 * ((velOnlyDeriv j)^[d / 2 + 1 - k] g (v₀ + w)) ^ 2) =
        ((d / 2 + 2 : ℕ) : ℝ) * ∑ k ∈ Finset.range (d / 2 + 2),
          (Ck k) ^ 2 * ∫ v : EuclideanSpace ℝ (Fin d),
            ((velOnlyDeriv j)^[d / 2 + 1 - k] g v) ^ 2 := by
      rw [integral_const_mul, integral_finset_sum_vel (Finset.range (d / 2 + 2)) hterm_int]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, integral_add_left_eq_self
        (fun v ↦ ((velOnlyDeriv j)^[d / 2 + 1 - k] g v) ^ 2) v₀]
    have hsum_bd : ∑ k ∈ Finset.range (d / 2 + 2),
          (Ck k) ^ 2 * ∫ v : EuclideanSpace ℝ (Fin d), ((velOnlyDeriv j)^[d / 2 + 1 - k] g v) ^ 2 ≤
        (∑ k ∈ Finset.range (d / 2 + 2), (Ck k) ^ 2) *
          (∑ r ∈ Finset.range (d / 2 + 2),
            ∫ v : EuclideanSpace ℝ (Fin d), ((velOnlyDeriv j)^[r] g v) ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hmem : d / 2 + 1 - k ∈ Finset.range (d / 2 + 2) := by
        rw [Finset.mem_range]; omega
      exact Finset.single_le_sum (f := fun r ↦ ∫ v, ((velOnlyDeriv j)^[r] g v) ^ 2)
        (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hmem
    rw [htor_eq_Q]
    refine hmono.trans ((hrhs_eq ▸ mul_le_mul_of_nonneg_left hsum_bd (Nat.cast_nonneg _)).trans_eq
      ?_)
    dsimp only [K]; ring
  have hsum_j : ∑ j : Fin d,
        ∫ y : UnitAddTorus (Fin d), ((torusOnlyDeriv j)^[d / 2 + 1] φ y) ^ 2 ≤
      K * ∑ j : Fin d, ∑ r ∈ Finset.range (d / 2 + 2),
        ∫ v : EuclideanSpace ℝ (Fin d), ((velOnlyDeriv j)^[r] g v) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ hj_le j
  have h0_nn : 0 ≤ ∫ v : EuclideanSpace ℝ (Fin d), (g v) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hr_nn : 0 ≤ ∑ j : Fin d, ∑ r ∈ Finset.range (d / 2 + 2),
      ∫ v : EuclideanSpace ℝ (Fin d), ((velOnlyDeriv j)^[r] g v) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hcomb : (∫ y : UnitAddTorus (Fin d), (φ y) ^ 2) +
        ∑ j : Fin d, ∫ y : UnitAddTorus (Fin d), ((torusOnlyDeriv j)^[d / 2 + 1] φ y) ^ 2 ≤
      (1 + K) * ((∫ v : EuclideanSpace ℝ (Fin d), (g v) ^ 2) +
        ∑ j : Fin d, ∑ r ∈ Finset.range (d / 2 + 2),
          ∫ v : EuclideanSpace ℝ (Fin d), ((velOnlyDeriv j)^[r] g v) ^ 2) := by
    have h1 := add_le_add h0_le hsum_j
    nlinarith
  refine htor.trans ((mul_le_mul_of_nonneg_left hcomb (torusSobolevConst_pos d).le).trans_eq ?_)
  dsimp only [velSobolevConst, K, Ck]
  ring

private lemma foldr_smul_single {A : Type*} :
    ∀ (n : ℕ) (D : Fin n → A → A) (i : Fin n) (a : ℕ) (g : A),
      Fin.foldr n (fun k r ↦ (D k)^[(a • (Pi.single i 1 : Fin n → ℕ)) k] r) g = (D i)^[a] g
  | 0, _, i, _, _ => i.elim0
  | n + 1, D, i, a, g => by
    rw [Fin.foldr_succ]
    refine Fin.cases ?_ ?_ i
    · have h0 : Fin.foldr n
          (fun k r ↦ (D k.succ)^[(a • (Pi.single (0 : Fin (n + 1)) 1 :
            Fin (n + 1) → ℕ)) k.succ] r) g = g := by
        have hz : ∀ k : Fin n, (a • (Pi.single (0 : Fin (n + 1)) 1 :
            Fin (n + 1) → ℕ)) k.succ = 0 := fun k ↦ by
          simp [Fin.succ_ne_zero]
        have h1 : ∀ {m : ℕ} (F : Fin m → A → A), (∀ k r, F k r = r) → Fin.foldr m F g = g := by
          intro m F hF
          induction m with
          | zero => rfl
          | succ p ihp => rw [Fin.foldr_succ, hF 0 _, ihp (fun k ↦ F k.succ) (fun k ↦ hF k.succ)]
        exact h1 _ (fun k r ↦ by simp [hz])
      have hval : (a • (Pi.single (0 : Fin (n + 1)) 1 : Fin (n + 1) → ℕ)) 0 = a := by simp
      rw [h0, hval]
    · intro i'
      have hz0 : (a • (Pi.single i'.succ 1 : Fin (n + 1) → ℕ)) (0 : Fin (n + 1)) = 0 := by
        simp [(Fin.succ_ne_zero i').symm]
      rw [hz0, Function.iterate_zero, id_eq]
      have hsucc : (fun k : Fin n ↦ fun r : A ↦
            (D k.succ)^[(a • (Pi.single i'.succ 1 : Fin (n + 1) → ℕ)) k.succ] r) =
          fun k : Fin n ↦ fun r : A ↦
            (D k.succ)^[(a • (Pi.single i' 1 : Fin n → ℕ)) k] r := by
        ext k r
        simp [Pi.single_apply, Fin.succ_inj]
      rw [hsucc]
      exact foldr_smul_single n (fun k ↦ D k.succ) i' a g

private lemma phasePartialDeriv_smul_single {d : ℕ} (a b : ℕ) (i j : Fin d)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phasePartialDeriv (a • Pi.single i 1) (b • Pi.single j 1) h =
      (torusDeriv i)^[a] ((velDeriv j)^[b] h) := by
  rw [phasePartialDeriv_eq_foldr]
  rw [foldr_smul_single d velDeriv j b h, foldr_smul_single d torusDeriv i a ((velDeriv j)^[b] h)]

private lemma phasePartialDeriv_zero_smul_single {d : ℕ} (b : ℕ) (j : Fin d)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phasePartialDeriv 0 (b • Pi.single j 1) h = (velDeriv j)^[b] h := by
  simpa using phasePartialDeriv_smul_single 0 b j j h

/-- Explicit constant for the phase-space Sobolev embedding $H^N \hookrightarrow L^\infty$
when $N \ge d + 2$. -/
noncomputable def phaseSobolevLinfConst (d : ℕ) : ℝ :=
  Real.sqrt (velSobolevConst d * (torusSobolevConst d * (1 + (d : ℝ)) *
    (1 + (d : ℝ) * ((d / 2 + 2 : ℕ) : ℝ))))

lemma phaseSobolevLinfConst_nonneg (d : ℕ) : 0 ≤ phaseSobolevLinfConst d :=
  Real.sqrt_nonneg _

/-- Full phase-space Sobolev embedding $H^N(\mathbb{T}^d \times \mathbb{R}^d) \hookrightarrow
L^\infty(\mathbb{T}^d \times \mathbb{R}^d)$ for $N \ge d + 2$:
$\lvert h(x, v) \rvert \le C_d \lVert h \rVert_{H^N}$. -/
theorem abs_le_phaseSobolevNorm {d N : ℕ} (hN : d + 2 ≤ N)
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d N h) (hfin : phaseSobolevENorm N h ≠ ⊤)
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    |h x v| ≤ phaseSobolevLinfConst d * phaseSobolevNorm N h := by
  have hfin_lt : phaseSobolevENorm N h < ⊤ := lt_top_iff_ne_top.mpr hfin
  have hk0_N : d / 2 + 1 + (d / 2 + 1) ≤ N := by omega
  have hg_cd : ContDiff ℝ (d / 2 + 1 : ℕ) (fun w : EuclideanSpace ℝ (Fin d) ↦ h x w) := by
    have hcd_x : ContDiff ℝ N (fun w : EuclideanSpace ℝ (Fin d) ↦ h x w) := by
      have h1 := (hh x).comp (contDiff_const (c := (0 : EuclideanSpace ℝ (Fin d)))
        |>.prodMk contDiff_id)
      simpa only [Function.comp_def, id_def, add_zero, toUnitAddTorus_zero] using h1
    exact hcd_x.of_le (by exact_mod_cast by omega)
  have hsum_single : ∀ (i : Fin d) (a : ℕ), ∑ k : Fin d, (a • Pi.single i 1) k = a := by
    intro i a
    simp [Pi.single_apply]
  have hslice_bound : ∀ (j : Fin d) (r : ℕ), r ≤ d / 2 + 1 →
      Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ ((velOnlyDeriv j)^[r] (h x) w) ^ 2) volume ∧
      (∫ w : EuclideanSpace ℝ (Fin d), ((velOnlyDeriv j)^[r] (h x) w) ^ 2) ≤
        torusSobolevConst d * (1 + (d : ℝ)) * (phaseSobolevNorm N h) ^ 2 := by
    intro j r hr
    let hr_fn := (velDeriv j)^[r] h
    have hsm_hr : IsPhaseSmooth d (d / 2 + 1 : ℕ) hr_fn := by
      have heq : hr_fn = phasePartialDeriv 0 (r • Pi.single j 1) h :=
        (phasePartialDeriv_zero_smul_single r j h).symm
      rw [heq]
      refine IsPhaseSmooth.phasePartialDeriv_smooth 0 (r • Pi.single j 1)
        (hh.of_le (by
          exact_mod_cast (show (d / 2 + 1) + ∑ k, (0 : Fin d → ℕ) k +
            ∑ k, (r • Pi.single j 1) k ≤ N by
              simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]
              rw [hsum_single]; omega)))
    have hint0_hr : Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (hr_fn p.1 p.2) ^ 2) (volume.prod volume) ∧
        (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (hr_fn p.1 p.2) ^ 2) ≤
          (phaseSobolevNorm N h) ^ 2 := by
      have heq : hr_fn = phasePartialDeriv 0 (r • Pi.single j 1) h :=
        (phasePartialDeriv_zero_smul_single r j h).symm
      simp_rw [heq]
      refine integral_phasePartialDeriv_sq_le hh hfin_lt ?_
      simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add]
      rw [hsum_single]; omega
    have hinti_hr : ∀ i : Fin d,
        Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ((torusDeriv i)^[d / 2 + 1] hr_fn p.1 p.2) ^ 2) (volume.prod volume) ∧
        (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          ((torusDeriv i)^[d / 2 + 1] hr_fn p.1 p.2) ^ 2) ≤ (phaseSobolevNorm N h) ^ 2 := by
      intro i
      have heq : (torusDeriv i)^[d / 2 + 1] hr_fn =
          phasePartialDeriv ((d / 2 + 1) • Pi.single i 1) (r • Pi.single j 1) h :=
        (phasePartialDeriv_smul_single (d / 2 + 1) r i j h).symm
      simp_rw [heq]
      refine integral_phasePartialDeriv_sq_le hh hfin_lt ?_
      rw [hsum_single, hsum_single]; omega
    obtain ⟨hint_x, hle_x⟩ :=
      integral_vel_sq_le_torus hsm_hr hint0_hr.1 (fun i ↦ (hinti_hr i).1) x
    have heq_vel : (fun w : EuclideanSpace ℝ (Fin d) ↦ ((velOnlyDeriv j)^[r] (h x) w) ^ 2) =
        fun w : EuclideanSpace ℝ (Fin d) ↦ (hr_fn x w) ^ 2 := by
      ext w; rw [iterate_velOnlyDeriv_eq j h r x w]
    rw [heq_vel]
    refine ⟨hint_x, hle_x.trans ?_⟩
    have hsum_le : (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (hr_fn p.1 p.2) ^ 2) +
          ∑ i : Fin d, ∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            ((torusDeriv i)^[d / 2 + 1] hr_fn p.1 p.2) ^ 2 ≤
        (1 + (d : ℝ)) * (phaseSobolevNorm N h) ^ 2 := by
      have hs : ∑ i : Fin d, ∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            ((torusDeriv i)^[d / 2 + 1] hr_fn p.1 p.2) ^ 2 ≤
          ∑ _i : Fin d, (phaseSobolevNorm N h) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ (hinti_hr i).2
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hs
      linarith [hint0_hr.2]
    calc torusSobolevConst d *
          ((∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (hr_fn p.1 p.2) ^ 2) +
            ∑ i : Fin d, ∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              ((torusDeriv i)^[d / 2 + 1] hr_fn p.1 p.2) ^ 2)
        ≤ torusSobolevConst d * ((1 + (d : ℝ)) * (phaseSobolevNorm N h) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (torusSobolevConst_pos d).le
      _ = torusSobolevConst d * (1 + (d : ℝ)) * (phaseSobolevNorm N h) ^ 2 := by ring
  have hint0_x : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ (h x w) ^ 2) volume ∧
      (∫ w : EuclideanSpace ℝ (Fin d), (h x w) ^ 2) ≤
        torusSobolevConst d * (1 + (d : ℝ)) * (phaseSobolevNorm N h) ^ 2 := by
    have hsm_0 : IsPhaseSmooth d (d / 2 + 1 : ℕ) h :=
      hh.of_le (by exact_mod_cast by omega)
    have hint0_0 := integral_phasePartialDeriv_sq_le hh hfin_lt
      (α := 0) (β := 0) (by simp)
    simp_rw [phasePartialDeriv_zero_zero] at hint0_0
    have hinti_0 : ∀ i : Fin d,
        Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ((torusDeriv i)^[d / 2 + 1] h p.1 p.2) ^ 2) (volume.prod volume) ∧
        (∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          ((torusDeriv i)^[d / 2 + 1] h p.1 p.2) ^ 2) ≤ (phaseSobolevNorm N h) ^ 2 := by
      intro i
      have heq : (torusDeriv i)^[d / 2 + 1] h =
          phasePartialDeriv ((d / 2 + 1) • Pi.single i 1) 0 h := by
        simpa using (phasePartialDeriv_smul_single (d / 2 + 1) 0 i i h).symm
      simp_rw [heq]
      refine integral_phasePartialDeriv_sq_le hh hfin_lt ?_
      simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]
      rw [hsum_single]; omega
    obtain ⟨hx_int, hx_le⟩ :=
      integral_vel_sq_le_torus hsm_0 hint0_0.1 (fun i ↦ (hinti_0 i).1) x
    refine ⟨hx_int, hx_le.trans ?_⟩
    have hs : ∑ i : Fin d, ∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          ((torusDeriv i)^[d / 2 + 1] h p.1 p.2) ^ 2 ≤
        (d : ℝ) * (phaseSobolevNorm N h) ^ 2 := by
      have hs1 : ∑ i : Fin d, ∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            ((torusDeriv i)^[d / 2 + 1] h p.1 p.2) ^ 2 ≤
          ∑ _i : Fin d, (phaseSobolevNorm N h) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ (hinti_0 i).2
      simpa [Finset.sum_const, nsmul_eq_mul] using hs1
    calc torusSobolevConst d *
          ((∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (h p.1 p.2) ^ 2) +
            ∑ i : Fin d, ∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              ((torusDeriv i)^[d / 2 + 1] h p.1 p.2) ^ 2)
        ≤ torusSobolevConst d * ((1 + (d : ℝ)) * (phaseSobolevNorm N h) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [hint0_0.2]) (torusSobolevConst_pos d).le
      _ = torusSobolevConst d * (1 + (d : ℝ)) * (phaseSobolevNorm N h) ^ 2 := by ring
  have hvel := vel_pointwise_le_sobolev hg_cd hint0_x.1
    (fun j r hr ↦ (hslice_bound j r hr).1) v
  have hsum_jr : ∑ j : Fin d, ∑ r ∈ Finset.range (d / 2 + 2),
        ∫ w : EuclideanSpace ℝ (Fin d), ((velOnlyDeriv j)^[r] (h x) w) ^ 2 ≤
      (d : ℝ) * ((d / 2 + 2 : ℕ) : ℝ) *
        (torusSobolevConst d * (1 + (d : ℝ)) * (phaseSobolevNorm N h) ^ 2) := by
    have h1 : ∀ j : Fin d, ∑ r ∈ Finset.range (d / 2 + 2),
          ∫ w : EuclideanSpace ℝ (Fin d), ((velOnlyDeriv j)^[r] (h x) w) ^ 2 ≤
        ((d / 2 + 2 : ℕ) : ℝ) *
          (torusSobolevConst d * (1 + (d : ℝ)) * (phaseSobolevNorm N h) ^ 2) := fun j ↦ by
      have hs1 : ∑ r ∈ Finset.range (d / 2 + 2),
            ∫ w : EuclideanSpace ℝ (Fin d), ((velOnlyDeriv j)^[r] (h x) w) ^ 2 ≤
          ∑ _r ∈ Finset.range (d / 2 + 2),
            (torusSobolevConst d * (1 + (d : ℝ)) * (phaseSobolevNorm N h) ^ 2) :=
        Finset.sum_le_sum fun r hr ↦
          (hslice_bound j r (by have := Finset.mem_range.mp hr; omega)).2
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hs1
    have h2 : ∑ j : Fin d, ∑ r ∈ Finset.range (d / 2 + 2),
          ∫ w : EuclideanSpace ℝ (Fin d), ((velOnlyDeriv j)^[r] (h x) w) ^ 2 ≤
        ∑ _j : Fin d, ((d / 2 + 2 : ℕ) : ℝ) *
          (torusSobolevConst d * (1 + (d : ℝ)) * (phaseSobolevNorm N h) ^ 2) :=
      Finset.sum_le_sum fun j _ ↦ h1 j
    simpa [Finset.sum_const, nsmul_eq_mul, mul_assoc] using h2
  have hsq_le : (h x v) ^ 2 ≤
      velSobolevConst d * (torusSobolevConst d * (1 + (d : ℝ)) *
        (1 + (d : ℝ) * ((d / 2 + 2 : ℕ) : ℝ))) * (phaseSobolevNorm N h) ^ 2 := by
    have hcomb : (∫ w : EuclideanSpace ℝ (Fin d), (h x w) ^ 2) +
          ∑ j : Fin d, ∑ r ∈ Finset.range (d / 2 + 2),
            ∫ w : EuclideanSpace ℝ (Fin d), ((velOnlyDeriv j)^[r] (h x) w) ^ 2 ≤
        torusSobolevConst d * (1 + (d : ℝ)) * (1 + (d : ℝ) * ((d / 2 + 2 : ℕ) : ℝ)) *
          (phaseSobolevNorm N h) ^ 2 := by
      linarith [hint0_x.2]
    refine hvel.trans ((mul_le_mul_of_nonneg_left hcomb (velSobolevConst_pos d).le).trans_eq ?_)
    ring
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  have hfac_nn : 0 ≤ velSobolevConst d * (torusSobolevConst d * (1 + (d : ℝ)) *
      (1 + (d : ℝ) * ((d / 2 + 2 : ℕ) : ℝ))) :=
    mul_nonneg (velSobolevConst_pos d).le (mul_nonneg (mul_nonneg (torusSobolevConst_pos d).le
      (by positivity)) (by positivity))
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hfac_nn,
    Real.sqrt_sq (phaseSobolevNorm_nonneg N h)] at hsqrt
  exact hsqrt

end VelocityAndPhaseSobolev

end MeasureTheory
