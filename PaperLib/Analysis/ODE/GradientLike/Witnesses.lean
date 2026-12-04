/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.GradientLike.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Active and Sharpness Witnesses for Gradient-Like Flows and Global Stability

Provides concrete active and sharpness witnesses for `PaperLib.Analysis.ODE.GradientLike.Basic`:

1. `ODE.isGloballyStable_expFlow_reverse_witness`: global stability of `Dynamics.expFlow.reverse`
   on `ℝ` via $V(x) = -\frac{1}{2} x^2$.
2. `ODE.isGloballyStable_expContraction_witness`: global stability of exponential contraction on
   arbitrary (possibly infinite-dimensional) real Hilbert spaces via $V(x) = -\frac{1}{2}\|x\|^2$.
3. `ODE.planarRotation` & `ODE.planarRotation_witness`: boundedness of individual trajectories
   without uniform Levinson dissipativity, gradient-like behavior, or global stability.
4. `ODE.hopfLimitCycle` & `ODE.hopfLimitCycle_witness`: a smooth global planar limit-cycle flow
   that IS Levinson dissipative yet fails gradient-like behavior and global stability.
5. `ODE.isGradientLike_not_isGloballyStable_expFlow_witness`: `Dynamics.expFlow` is gradient-like
   via $V(x) = \frac{1}{2} x^2$ yet fails Levinson dissipativity and global stability.
6. `ODE.not_eq_zero_of_not_nonneg_orbitalDeriv_witness`: nonnegativity of the lower bound `g`
   cannot be dropped from `ODE.eq_zero_of_mem_omegaLimitSet_of_orbitalDeriv_le`.

## Main declarations

* `ODE.isGloballyStable_expFlow_reverse_witness`,
  `ODE.isGloballyStable_expContraction_witness`,
  `ODE.planarRotation`, `ODE.planarRotation_apply`, `ODE.isFlowOf_planarRotation`,
  `ODE.planarRotation_witness`,
  `ODE.hopfScale`, `ODE.hopfLimitCycle`, `ODE.hopfLimitCycle_apply`, `ODE.isFlowOf_hopfLimitCycle`,
  `ODE.hopfLimitCycle_witness`,
  `ODE.isGradientLike_not_isGloballyStable_expFlow_witness`,
  `ODE.not_eq_zero_of_not_nonneg_orbitalDeriv_witness`.
-/

@[expose] public section

open Filter Function Set Topology
open scoped InnerProductSpace

namespace ODE

private lemma orbitalDeriv_real_eq {f V : ℝ → ℝ} {z d : ℝ} (hV : HasDerivAt V d z) :
    Dynamics.orbitalDeriv f V z = f z * d := by
  rw [Dynamics.orbitalDeriv_def, hV.hasFDerivAt.fderiv]
  simp [smul_eq_mul]

/-- **Active global stability witness on `ℝ`**: the reversed exponential flow
`Dynamics.expFlow.reverse` ($x'(t) = -x(t)$) admits $V(x) = -\frac{1}{2} x^2$ with
`D_f V(x) = x^2 = ‖f x‖^2`, hence is gradient-like, Levinson dissipative, and globally stable with
`limitSet = {0}` and `expFlow.reverse t x → 0` for every $x \in \mathbb{R}$. -/
theorem isGloballyStable_expFlow_reverse_witness :
    let φ : Flow ℝ ℝ := Dynamics.expFlow.reverse
    let f : ℝ → ℝ := fun x ↦ -x
    let V : ℝ → ℝ := fun x ↦ -(1 / 2 : ℝ) * x ^ 2
    Dynamics.IsFlowOf φ f ∧
      (∀ z : ℝ, ‖f z‖ ^ 2 ≤ Dynamics.orbitalDeriv f V z) ∧
      IsGradientLike φ f ∧
      IsLevinsonDissipative (φ : ℝ → ℝ → ℝ) ∧
      IsGloballyStable φ f ∧
      limitSet (φ : ℝ → ℝ → ℝ) = {0} ∧
      (∀ x : ℝ, Tendsto (fun t ↦ φ t x) atTop (𝓝 0)) := by
  intro φ f V
  have hφ : Dynamics.IsFlowOf φ f := Dynamics.isFlowOf_expFlow.reverse
  have hV : Differentiable ℝ V := (differentiable_pow 2).const_mul (-(1 / 2 : ℝ))
  have hle : ∀ z : ℝ, ‖f z‖ ^ 2 ≤ Dynamics.orbitalDeriv f V z := by
    intro z
    have hVd : HasDerivAt V (-z) z := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * z) z := by
        simpa using hasDerivAt_pow 2 z
      have hmul := hsq.const_mul (-(1 / 2 : ℝ))
      convert hmul using 1
      ring
    rw [orbitalDeriv_real_eq hVd]
    simp only [f, Real.norm_eq_abs, sq_abs]
    linarith
  have hdiss : IsLevinsonDissipative (φ : ℝ → ℝ → ℝ) := by
    refine ⟨1, fun x ↦ ?_⟩
    have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-t) * x) atTop (𝓝 0) := by
      simpa only [zero_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const x
    have hnorm : Tendsto (fun t : ℝ ↦ ‖φ t x‖) atTop (𝓝 0) := by
      simpa only [φ, Flow.reverse_apply, Dynamics.expFlow_apply, norm_zero] using hlim.norm
    exact hnorm.eventually (Iio_mem_nhds zero_lt_one)
  have hgrad : IsGradientLike φ f :=
    isGradientLike_of_norm_sq_le_orbitalDeriv hφ continuous_neg hV hle
  have hglob : IsGloballyStable φ f :=
    isGloballyStable_of_isGradientLike_of_isLevinsonDissipative hgrad hdiss
  have hlim_set : limitSet (φ : ℝ → ℝ → ℝ) = {0} := by
    rw [limitSet_eq_zeroSet_of_norm_sq_le_orbitalDeriv_of_contDiff hφ contDiff_neg hV hle]
    ext y
    simp [f]
  have hconv : ∀ x : ℝ, Tendsto (fun t ↦ φ t x) atTop (𝓝 0) := fun x ↦ by
    simpa only [φ, Flow.reverse_apply, Dynamics.expFlow_apply, zero_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.mul_const x
  exact ⟨hφ, hle, hgrad, hdiss, hglob, hlim_set, hconv⟩

/-- **Hilbert-space active witness**: on any real Hilbert space `H` (finite- or
infinite-dimensional), the exponential contraction flow $t \mapsto e^{-t} x$ solves
$x'(t) = -x(t)$, satisfies `‖-z‖ ^ 2 ≤ ⟪gradient V z, -z⟫_ℝ` for $V(z) = -\frac{1}{2}\|z\|^2$,
and is gradient-like, Levinson dissipative, and globally stable with `limitSet = {0}`. -/
theorem isGloballyStable_expContraction_witness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    ∃ φ : Flow ℝ H,
      (∀ t x, φ t x = PaperLib.Dynamics.Semigroup.expContractionFlow 1 t x) ∧
      Dynamics.IsFlowOf φ (fun x : H ↦ -x) ∧
      IsGradientLike φ (fun x : H ↦ -x) ∧
      IsLevinsonDissipative (φ : ℝ → H → H) ∧
      IsGloballyStable φ (fun x : H ↦ -x) ∧
      limitSet (φ : ℝ → H → H) = {0} := by
  let φ : Flow ℝ H :=
    { toFun := PaperLib.Dynamics.Semigroup.expContractionFlow 1
      cont' := by
        have hfun : uncurry (PaperLib.Dynamics.Semigroup.expContractionFlow (E := H) 1) =
            fun p : ℝ × H ↦ Real.exp (-1 * p.1) • p.2 := by
          ext p
          exact PaperLib.Dynamics.Semigroup.expContractionFlow_apply 1 p.1 p.2
        rw [hfun]
        fun_prop
      map_add' := PaperLib.Dynamics.Semigroup.expContractionFlow_add 1
      map_zero' := PaperLib.Dynamics.Semigroup.expContractionFlow_zero 1 }
  have hφ : Dynamics.IsFlowOf φ (fun x : H ↦ -x) := by
    intro x t
    have hfun : (fun s : ℝ ↦ φ s x) = fun s : ℝ ↦ Real.exp (-1 * s) • x := by
      ext s
      exact PaperLib.Dynamics.Semigroup.expContractionFlow_apply 1 s x
    have hφt : φ t x = Real.exp (-1 * t) • x :=
      PaperLib.Dynamics.Semigroup.expContractionFlow_apply 1 t x
    rw [hfun, hφt]
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-1 * s)) (-Real.exp (-1 * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -1 * s) (-1) t := by
        convert (hasDerivAt_id' t).const_mul (-1 : ℝ)
        ring
      simpa only [mul_neg, mul_one] using hlin.exp
    simpa only [neg_smul] using hexp.smul_const x
  let V : H → ℝ := fun x ↦ -(1 / 2 : ℝ) * ‖x‖ ^ 2
  have hVd : ∀ z : H, HasFDerivAt V (-(1 / 2 : ℝ) • (2 • innerSL ℝ z)) z := fun z ↦
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (-(1 / 2 : ℝ))
  have hV : Differentiable ℝ V := fun z ↦ (hVd z).differentiableAt
  have hle : ∀ z : H, ‖-z‖ ^ 2 ≤ ⟪gradient V z, -z⟫_ℝ := by
    intro z
    rw [← Dynamics.orbitalDeriv_eq_inner_gradient, Dynamics.orbitalDeriv_def, (hVd z).fderiv]
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, inner_neg_right,
      real_inner_self_eq_norm_sq, norm_neg, nsmul_eq_mul, Nat.cast_ofNat]
    linarith
  have hdiss : IsLevinsonDissipative (φ : ℝ → H → H) :=
    isLevinsonDissipative_of_isUltimatelyDissipative
      (Dynamics.Semigroup.isUltimatelyDissipative_expContractionFlow zero_lt_one)
  have hgrad : IsGradientLike φ (fun x : H ↦ -x) :=
    isGradientLike_of_norm_sq_le_inner_gradient hφ continuous_neg hV hle
  have hglob : IsGloballyStable φ (fun x : H ↦ -x) :=
    isGloballyStable_of_isGradientLike_of_isLevinsonDissipative hgrad hdiss
  have hlim : limitSet (φ : ℝ → H → H) = {0} := by
    rw [limitSet_eq_zeroSet_of_norm_sq_le_inner_gradient hφ contDiff_neg hV hle]
    ext y
    simp
  exact ⟨φ, fun _ _ ↦ rfl, hφ, hgrad, hdiss, hglob, hlim⟩

/-- Bundled `Flow ℝ (ℝ × ℝ)` wrapper for `Dynamics.Semigroup.planarRotationFlow`. -/
noncomputable def planarRotation : Flow ℝ (ℝ × ℝ) where
  toFun := Dynamics.Semigroup.planarRotationFlow
  cont' := by
    have hfun : uncurry Dynamics.Semigroup.planarRotationFlow =
        fun q : ℝ × (ℝ × ℝ) ↦
          (q.2.1 * Real.cos q.1 - q.2.2 * Real.sin q.1,
            q.2.1 * Real.sin q.1 + q.2.2 * Real.cos q.1) := by
      ext q
      · exact congr_arg Prod.fst (Dynamics.Semigroup.planarRotationFlow_apply q.1 q.2)
      · exact congr_arg Prod.snd (Dynamics.Semigroup.planarRotationFlow_apply q.1 q.2)
    rw [hfun]
    fun_prop
  map_add' := Dynamics.Semigroup.planarRotationFlow_add
  map_zero' := Dynamics.Semigroup.planarRotationFlow_zero

/-- Pointwise evaluation of `ODE.planarRotation`. -/
@[simp, grind =]
theorem planarRotation_apply (t : ℝ) (p : ℝ × ℝ) :
    planarRotation t p = Dynamics.Semigroup.planarRotationFlow t p := rfl

/-- `ODE.planarRotation` is generated by the linear rotation field `(x₁, x₂) ↦ (-x₂, x₁)`. -/
theorem isFlowOf_planarRotation :
    Dynamics.IsFlowOf planarRotation (fun p : ℝ × ℝ ↦ (-p.2, p.1)) := by
  intro p t
  have h1 : HasDerivAt (fun s : ℝ ↦ (planarRotation s p).1) (-(planarRotation t p).2) t := by
    simp only [planarRotation_apply, Dynamics.Semigroup.planarRotationFlow_fst,
      Dynamics.Semigroup.planarRotationFlow_snd]
    have hc := (Real.hasDerivAt_cos t).const_mul p.1
    have hs := (Real.hasDerivAt_sin t).const_mul p.2
    convert hc.sub hs using 1
    ring
  have h2 : HasDerivAt (fun s : ℝ ↦ (planarRotation s p).2) (planarRotation t p).1 t := by
    simp only [planarRotation_apply, Dynamics.Semigroup.planarRotationFlow_fst,
      Dynamics.Semigroup.planarRotationFlow_snd]
    have hs := (Real.hasDerivAt_sin t).const_mul p.1
    have hc := (Real.hasDerivAt_cos t).const_mul p.2
    convert hs.add hc using 1
    ring
  exact h1.prodMk h2

/-- **Sharpness witness 1 (`planarRotation`)**: every individual trajectory of
`ODE.planarRotation` is bounded and `(1, 0)` is a periodic point of period `2π` belonging to its
own $\omega$-limit set, yet `ODE.planarRotation` is neither Levinson dissipative (uniformity over
initial conditions fails), nor gradient-like, nor globally stable. -/
theorem planarRotation_witness :
    let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-p.2, p.1)
    (∀ p : ℝ × ℝ, Bornology.IsBounded ((fun t ↦ planarRotation t p) '' Ici 0)) ∧
      ¬ IsLevinsonDissipative (planarRotation : ℝ → ℝ × ℝ → ℝ × ℝ) ∧
      planarRotation (2 * Real.pi) (1, 0) = (1, 0) ∧
      ((1, 0) : ℝ × ℝ) ∈ omegaLimitSet (fun t ↦ planarRotation t (1, 0)) ∧
      ¬ IsGradientLike planarRotation f ∧
      ¬ IsGloballyStable planarRotation f := by
  intro f
  have h_bdd : ∀ p : ℝ × ℝ, Bornology.IsBounded ((fun t ↦ planarRotation t p) '' Ici 0) := by
    intro p
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
    refine ⟨|p.1| + |p.2|, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    dsimp only
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
      planarRotation_apply, Dynamics.Semigroup.planarRotationFlow_fst,
      Dynamics.Semigroup.planarRotationFlow_snd]
    refine max_le ?_ ?_
    · calc
        |p.1 * Real.cos t - p.2 * Real.sin t|
          ≤ |p.1 * Real.cos t| + |p.2 * Real.sin t| := abs_sub _ _
        _ = |p.1| * |Real.cos t| + |p.2| * |Real.sin t| := by rw [abs_mul, abs_mul]
        _ ≤ |p.1| * 1 + |p.2| * 1 := by
          gcongr <;> [exact Real.abs_cos_le_one t; exact Real.abs_sin_le_one t]
        _ = |p.1| + |p.2| := by ring
    · calc
        |p.1 * Real.sin t + p.2 * Real.cos t|
          ≤ |p.1 * Real.sin t| + |p.2 * Real.cos t| := abs_add_le _ _
        _ = |p.1| * |Real.sin t| + |p.2| * |Real.cos t| := by rw [abs_mul, abs_mul]
        _ ≤ |p.1| * 1 + |p.2| * 1 := by
          gcongr <;> [exact Real.abs_sin_le_one t; exact Real.abs_cos_le_one t]
        _ = |p.1| + |p.2| := by ring
  have h_not_diss : ¬ IsLevinsonDissipative (planarRotation : ℝ → ℝ × ℝ → ℝ × ℝ) := by
    rintro ⟨R, hR⟩
    let p : ℝ × ℝ := (max R 0 + 1, 0)
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hR p)
    obtain ⟨n, hn⟩ := exists_nat_gt (T / (2 * Real.pi))
    have ht_ge : T ≤ (n : ℝ) * (2 * Real.pi) :=
      ((div_lt_iff₀ (by positivity)).mp hn).le
    have hlt := hT ((n : ℝ) * (2 * Real.pi)) ht_ge
    rw [planarRotation_apply, Dynamics.Semigroup.planarRotationFlow_nat_mul_two_pi] at hlt
    have hp_norm : max R 0 + 1 ≤ ‖p‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact le_trans (le_abs_self _) (le_max_left _ _)
    linarith [le_max_left R 0]
  have h_per : planarRotation (2 * Real.pi) (1, 0) = (1, 0) :=
    Dynamics.Semigroup.planarRotationFlow_two_pi (1, 0)
  have h_omega : ((1, 0) : ℝ × ℝ) ∈ omegaLimitSet (fun t ↦ planarRotation t (1, 0)) := by
    rw [mem_omegaLimitSet_iff_exists_seq]
    refine ⟨fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi),
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity), ?_⟩
    have hconst : ((fun t ↦ planarRotation t (1, 0)) ∘ fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi)) =
        fun _ ↦ (1, 0) := by
      ext n <;> simp [Dynamics.Semigroup.planarRotationFlow_nat_mul_two_pi]
    rw [hconst]
    exact tendsto_const_nhds
  have h_not_grad : ¬ IsGradientLike planarRotation f := by
    intro hgrad
    have hf0 := hgrad.eq_zero_of_mem_omegaLimitSet h_omega
    have h1 : (1 : ℝ) = 0 := congr_arg Prod.snd hf0
    exact one_ne_zero h1
  have h_not_glob : ¬ IsGloballyStable planarRotation f :=
    fun hglob ↦ h_not_grad hglob.isGradientLike
  exact ⟨h_bdd, h_not_diss, h_per, h_omega, h_not_grad, h_not_glob⟩

/-- Radial scaling factor for the explicit planar Hopf limit-cycle flow `ODE.hopfLimitCycle`. -/
noncomputable def hopfScale (t ρ : ℝ) : ℝ :=
  2 / (Real.sqrt ((Real.exp (-t) * (ρ - 1)) ^ 2 + 4 * ρ) - Real.exp (-t) * (ρ - 1))

private lemma hopfScale_denom_pos (t : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 < Real.sqrt ((Real.exp (-t) * (ρ - 1)) ^ 2 + 4 * ρ) - Real.exp (-t) * (ρ - 1) := by
  let B : ℝ := Real.exp (-t) * (ρ - 1)
  let S : ℝ := Real.sqrt (B ^ 2 + 4 * ρ)
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · have hB : B = -Real.exp (-t) := by dsimp [B]; ring
    have hS : S = Real.exp (-t) := by
      dsimp [S]
      rw [hB, mul_zero, add_zero, neg_sq, Real.sqrt_sq (Real.exp_pos _).le]
    dsimp [B, S] at hB hS ⊢
    linarith [Real.exp_pos (-t)]
  · have hlt : B ^ 2 < B ^ 2 + 4 * ρ := by linarith
    have habs : |B| < S := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg B) hlt
    exact sub_pos.mpr (lt_of_le_of_lt (le_abs_self B) habs)

private lemma hopfScale_pos (t : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < hopfScale t ρ :=
  div_pos zero_lt_two (hopfScale_denom_pos t hρ)

private lemma hopfScale_zero {ρ : ℝ} (hρ : 0 ≤ ρ) : hopfScale 0 ρ = 1 := by
  dsimp [hopfScale]
  rw [neg_zero, Real.exp_zero, one_mul]
  have hsq : (ρ - 1) ^ 2 + 4 * ρ = (ρ + 1) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by linarith)]
  have h2 : ρ + 1 - (ρ - 1) = 2 := by ring
  rw [h2, div_self two_ne_zero]

private lemma hopfScale_sq_mul_sub_one (t : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    hopfScale t ρ ^ 2 * ρ - 1 = hopfScale t ρ * (Real.exp (-t) * (ρ - 1)) := by
  let B : ℝ := Real.exp (-t) * (ρ - 1)
  let S : ℝ := Real.sqrt (B ^ 2 + 4 * ρ)
  have hden : S - B ≠ 0 := (hopfScale_denom_pos t hρ).ne'
  have hS_sq : S ^ 2 = (Real.exp (-t) * (ρ - 1)) ^ 2 + 4 * ρ := Real.sq_sqrt (by positivity)
  change (2 / (S - B)) ^ 2 * ρ - 1 = (2 / (S - B)) * B
  field_simp [hden]
  linear_combination -hS_sq

private lemma hopfScale_add (t₁ t₂ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    hopfScale (t₁ + t₂) ρ =
      hopfScale t₁ (hopfScale t₂ ρ ^ 2 * ρ) * hopfScale t₂ ρ := by
  let c : ℝ := hopfScale t₂ ρ
  have hc_pos : 0 < c := hopfScale_pos t₂ hρ
  let ρ₂ : ℝ := c ^ 2 * ρ
  have hdiff : ρ₂ - 1 = c * (Real.exp (-t₂) * (ρ - 1)) := hopfScale_sq_mul_sub_one t₂ hρ
  let B₁₂ : ℝ := Real.exp (-(t₁ + t₂)) * (ρ - 1)
  have hB₁ : Real.exp (-t₁) * (ρ₂ - 1) = c * B₁₂ := by
    rw [hdiff]
    dsimp [B₁₂]
    rw [neg_add, Real.exp_add]
    ring
  have hS₁ : Real.sqrt ((Real.exp (-t₁) * (ρ₂ - 1)) ^ 2 + 4 * ρ₂) =
      c * Real.sqrt (B₁₂ ^ 2 + 4 * ρ) := by
    rw [hB₁]
    have hrad : (c * B₁₂) ^ 2 + 4 * ρ₂ = c ^ 2 * (B₁₂ ^ 2 + 4 * ρ) := by
      dsimp [ρ₂]; ring
    rw [hrad, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_pos.le]
  have hden₁ : Real.sqrt ((Real.exp (-t₁) * (ρ₂ - 1)) ^ 2 + 4 * ρ₂) - Real.exp (-t₁) * (ρ₂ - 1) =
      c * (Real.sqrt (B₁₂ ^ 2 + 4 * ρ) - B₁₂) := by
    rw [hS₁, hB₁]
    ring
  have hden_pos : 0 < Real.sqrt (B₁₂ ^ 2 + 4 * ρ) - B₁₂ := hopfScale_denom_pos (t₁ + t₂) hρ
  dsimp [hopfScale]
  change 2 / (Real.sqrt (B₁₂ ^ 2 + 4 * ρ) - B₁₂) =
    2 / (Real.sqrt ((Real.exp (-t₁) * (ρ₂ - 1)) ^ 2 + 4 * ρ₂) - Real.exp (-t₁) * (ρ₂ - 1)) * c
  rw [hden₁]
  field_simp [hc_pos.ne', hden_pos.ne']

private lemma planarRotation_smul (t c : ℝ) (p : ℝ × ℝ) :
    Dynamics.Semigroup.planarRotationFlow t (c • p) =
      c • Dynamics.Semigroup.planarRotationFlow t p := by
  ext <;> simp [Dynamics.Semigroup.planarRotationFlow_fst,
    Dynamics.Semigroup.planarRotationFlow_snd] <;> ring

private lemma planarRotation_norm_sq (t : ℝ) (p : ℝ × ℝ) :
    (Dynamics.Semigroup.planarRotationFlow t p).1 ^ 2 +
        (Dynamics.Semigroup.planarRotationFlow t p).2 ^ 2 =
      p.1 ^ 2 + p.2 ^ 2 := by
  simp only [Dynamics.Semigroup.planarRotationFlow_fst, Dynamics.Semigroup.planarRotationFlow_snd]
  linear_combination (p.1 ^ 2 + p.2 ^ 2) * Real.sin_sq_add_cos_sq t

/-- Smooth global planar limit-cycle flow on `ℝ × ℝ` solving
`x' = ((1 - (x^2 + y^2)) / (1 + (x^2 + y^2))) * x - y`,
`y' = ((1 - (x^2 + y^2)) / (1 + (x^2 + y^2))) * y + x`. -/
noncomputable def hopfLimitCycle : Flow ℝ (ℝ × ℝ) where
  toFun t p := hopfScale t (p.1 ^ 2 + p.2 ^ 2) • Dynamics.Semigroup.planarRotationFlow t p
  cont' := by
    have hcont_rot : Continuous (uncurry Dynamics.Semigroup.planarRotationFlow) :=
      planarRotation.cont'
    have hcont_den : Continuous (fun q : ℝ × (ℝ × ℝ) ↦
        Real.sqrt ((Real.exp (-q.1) * (q.2.1 ^ 2 + q.2.2 ^ 2 - 1)) ^ 2 +
          4 * (q.2.1 ^ 2 + q.2.2 ^ 2)) -
          Real.exp (-q.1) * (q.2.1 ^ 2 + q.2.2 ^ 2 - 1)) := by
      fun_prop
    have hne_den : ∀ q : ℝ × (ℝ × ℝ),
        Real.sqrt ((Real.exp (-q.1) * (q.2.1 ^ 2 + q.2.2 ^ 2 - 1)) ^ 2 +
          4 * (q.2.1 ^ 2 + q.2.2 ^ 2)) -
          Real.exp (-q.1) * (q.2.1 ^ 2 + q.2.2 ^ 2 - 1) ≠ 0 := fun q ↦
      (hopfScale_denom_pos q.1 (by positivity)).ne'
    have hcont_scale : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ hopfScale q.1 (q.2.1 ^ 2 + q.2.2 ^ 2)) :=
      continuous_const.div hcont_den hne_den
    exact hcont_scale.smul hcont_rot
  map_add' t₁ t₂ p := by
    let ρ : ℝ := p.1 ^ 2 + p.2 ^ 2
    have hρ : 0 ≤ ρ := by positivity
    let q := hopfScale t₂ ρ • Dynamics.Semigroup.planarRotationFlow t₂ p
    have hq_sq : q.1 ^ 2 + q.2 ^ 2 = hopfScale t₂ ρ ^ 2 * ρ := by
      dsimp [q, ρ, Dynamics.Semigroup.planarRotationFlow_fst,
        Dynamics.Semigroup.planarRotationFlow_snd]
      linear_combination (hopfScale t₂ ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) * Real.sin_sq_add_cos_sq t₂
    change hopfScale (t₁ + t₂) ρ • Dynamics.Semigroup.planarRotationFlow (t₁ + t₂) p =
      hopfScale t₁ (q.1 ^ 2 + q.2 ^ 2) • Dynamics.Semigroup.planarRotationFlow t₁ q
    rw [hq_sq, Dynamics.Semigroup.planarRotationFlow_add]
    dsimp [q]
    rw [planarRotation_smul, smul_smul, hopfScale_add t₁ t₂ hρ]
  map_zero' p := by
    rw [hopfScale_zero (by positivity), one_smul, Dynamics.Semigroup.planarRotationFlow_zero]

/-- Pointwise evaluation of `ODE.hopfLimitCycle`. -/
@[simp, grind =]
theorem hopfLimitCycle_apply (t : ℝ) (p : ℝ × ℝ) :
    hopfLimitCycle t p =
      hopfScale t (p.1 ^ 2 + p.2 ^ 2) • Dynamics.Semigroup.planarRotationFlow t p := rfl

private lemma hasDerivAt_hopfScale_zero {ρ : ℝ} (hρ : 0 ≤ ρ) :
    HasDerivAt (fun s : ℝ ↦ hopfScale s ρ) ((1 - ρ) / (1 + ρ)) 0 := by
  let B : ℝ → ℝ := fun s ↦ Real.exp (-s) * (ρ - 1)
  have hB : HasDerivAt B (-(ρ - 1)) 0 := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-1) 0 := by
      simpa only [neg_zero, Real.exp_zero, mul_neg, mul_one] using (hasDerivAt_neg 0).exp
    simpa only [neg_one_mul] using hexp.mul_const (ρ - 1)
  let D : ℝ → ℝ := fun s ↦ B s ^ 2 + 4 * ρ
  have hB0 : B 0 = ρ - 1 := by simp [B]
  have hD0 : D 0 = (ρ + 1) ^ 2 := by dsimp [D]; rw [hB0]; ring
  have hD : HasDerivAt D (2 * (ρ - 1) * (-(ρ - 1))) 0 := by
    have hsq : HasDerivAt (fun s ↦ B s ^ 2) (2 * B 0 * (-(ρ - 1))) 0 := by
      convert hB.pow 2
      norm_num
    rw [hB0] at hsq
    exact hsq.add_const (4 * ρ)
  have hD_ne : D 0 ≠ 0 := by rw [hD0]; positivity
  let S : ℝ → ℝ := fun s ↦ Real.sqrt (D s)
  have hS0 : S 0 = ρ + 1 := by dsimp [S]; rw [hD0, Real.sqrt_sq (by linarith)]
  have hS : HasDerivAt S ((2 * (ρ - 1) * (-(ρ - 1))) / (2 * (ρ + 1))) 0 := by
    have hsqrt := hD.sqrt hD_ne
    simpa only [S, hS0] using hsqrt
  have hden0 : S 0 - B 0 = 2 := by rw [hS0, hB0]; ring
  have hden : HasDerivAt (fun s ↦ S s - B s) (2 * (ρ - 1) / (ρ + 1)) 0 := by
    convert hS.sub hB using 1
    have hp1 : ρ + 1 ≠ 0 := by linarith
    field_simp [hp1]
    ring
  have hdiv := (hasDerivAt_const 0 (2 : ℝ)).div hden (by rw [hden0]; exact two_ne_zero)
  have hfun : (fun s : ℝ ↦ hopfScale s ρ) = (fun _ ↦ (2 : ℝ)) / (fun s ↦ S s - B s) := rfl
  rw [hfun]
  convert hdiv using 1
  rw [hden0]
  have hp1 : ρ + 1 ≠ 0 := by linarith
  field_simp [hp1]
  ring

/-- `ODE.hopfLimitCycle` is generated by the planar Hopf limit-cycle vector field. -/
theorem isFlowOf_hopfLimitCycle :
    Dynamics.IsFlowOf hopfLimitCycle (fun p : ℝ × ℝ ↦
      let ρ := p.1 ^ 2 + p.2 ^ 2
      ((1 - ρ) / (1 + ρ) * p.1 - p.2, (1 - ρ) / (1 + ρ) * p.2 + p.1)) := by
  intro p t
  let q : ℝ × ℝ := hopfLimitCycle t p
  let ρ : ℝ := q.1 ^ 2 + q.2 ^ 2
  have hρ : 0 ≤ ρ := by positivity
  have h0_scale : HasDerivAt (fun s : ℝ ↦ hopfScale s ρ) ((1 - ρ) / (1 + ρ)) 0 :=
    hasDerivAt_hopfScale_zero hρ
  have h0_rot : HasDerivAt (fun s : ℝ ↦ planarRotation s q) (-q.2, q.1) 0 := by
    simpa only [planarRotation.map_zero_apply] using isFlowOf_planarRotation q 0
  have h0 : HasDerivAt (fun s : ℝ ↦ hopfLimitCycle s q)
      (((1 - ρ) / (1 + ρ) * q.1 - q.2, (1 - ρ) / (1 + ρ) * q.2 + q.1)) 0 := by
    have hsmul := h0_scale.smul h0_rot
    rw [hopfScale_zero hρ, planarRotation.map_zero_apply, one_smul] at hsmul
    have hfun : (fun s : ℝ ↦ hopfLimitCycle s q) =
        (fun s ↦ hopfScale s ρ) • (fun s ↦ planarRotation s q) := rfl
    rw [hfun]
    convert hsmul using 1
    ext <;> simp <;> ring
  have hcomp : HasDerivAt (fun s : ℝ ↦ hopfLimitCycle (s - t) q)
      (((1 - ρ) / (1 + ρ) * q.1 - q.2, (1 - ρ) / (1 + ρ) * q.2 + q.1)) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
    have h0' : HasDerivAt (fun s : ℝ ↦ hopfLimitCycle s q)
        (((1 - ρ) / (1 + ρ) * q.1 - q.2, (1 - ρ) / (1 + ρ) * q.2 + q.1)) (t - t) := by
      simpa only [sub_self] using h0
    convert HasDerivAt.scomp (h := fun s : ℝ ↦ s - t)
      (g₁ := fun s : ℝ ↦ hopfLimitCycle s q) t h0' hsub using 1
    · rfl
    · simp only [one_smul]
  have heq : (fun s : ℝ ↦ hopfLimitCycle s p) = fun s : ℝ ↦ hopfLimitCycle (s - t) q := by
    funext s
    dsimp only [q]
    rw [← hopfLimitCycle.map_add, sub_add_cancel]
  simpa only [heq] using hcomp

/-- **Sharpness witness 1b (`hopfLimitCycle`)**: `ODE.hopfLimitCycle` IS genuinely Levinson
dissipative (`R = 2`) with a periodic orbit of period `2π` at `(1, 0)`, yet is neither
gradient-like nor globally stable. -/
theorem hopfLimitCycle_witness :
    let f : ℝ × ℝ → ℝ × ℝ := fun p ↦
      let ρ := p.1 ^ 2 + p.2 ^ 2
      ((1 - ρ) / (1 + ρ) * p.1 - p.2, (1 - ρ) / (1 + ρ) * p.2 + p.1)
    IsLevinsonDissipative (hopfLimitCycle : ℝ → ℝ × ℝ → ℝ × ℝ) ∧
      hopfLimitCycle (2 * Real.pi) (1, 0) = (1, 0) ∧
      ((1, 0) : ℝ × ℝ) ∈ omegaLimitSet (fun t ↦ hopfLimitCycle t (1, 0)) ∧
      ¬ IsGradientLike hopfLimitCycle f ∧
      ¬ IsGloballyStable hopfLimitCycle f := by
  intro f
  have hdiss : IsLevinsonDissipative (hopfLimitCycle : ℝ → ℝ × ℝ → ℝ × ℝ) := by
    refine ⟨2, fun p ↦ ?_⟩
    let ρ : ℝ := p.1 ^ 2 + p.2 ^ 2
    rcases eq_or_lt_of_le (by positivity : 0 ≤ ρ) with hρ0 | hρ_pos
    · have hp1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have hp2 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      refine Eventually.of_forall fun t ↦ ?_
      have hp0 : p = (0, 0) := Prod.ext hp1 hp2
      rw [hp0, hopfLimitCycle_apply, Dynamics.Semigroup.planarRotationFlow_apply]
      norm_num
    · have hB_lim : Tendsto (fun t : ℝ ↦ Real.exp (-t) * (ρ - 1)) atTop (𝓝 0) := by
        simpa only [zero_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (ρ - 1)
      have hden_lim : Tendsto (fun t : ℝ ↦
          Real.sqrt ((Real.exp (-t) * (ρ - 1)) ^ 2 + 4 * ρ) - Real.exp (-t) * (ρ - 1))
          atTop (𝓝 (2 * Real.sqrt ρ)) := by
        have h1 : Tendsto (fun t : ℝ ↦ (Real.exp (-t) * (ρ - 1)) ^ 2 + 4 * ρ) atTop
            (𝓝 (4 * ρ)) := by
          simpa only [zero_pow two_ne_zero, zero_add] using (hB_lim.pow 2).add_const (4 * ρ)
        have h2 : Tendsto (fun t : ℝ ↦ Real.sqrt ((Real.exp (-t) * (ρ - 1)) ^ 2 + 4 * ρ))
            atTop (𝓝 (Real.sqrt (4 * ρ))) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp h1
        have h4 : Real.sqrt (4 * ρ) = 2 * Real.sqrt ρ := by
          rw [show (4 : ℝ) * ρ = 2 ^ 2 * ρ by ring, Real.sqrt_mul (by positivity),
            Real.sqrt_sq zero_le_two]
        simpa only [h4, sub_zero] using h2.sub hB_lim
      have hscale_lim : Tendsto (fun t : ℝ ↦ hopfScale t ρ * Real.sqrt ρ) atTop (𝓝 1) := by
        have hdiv := (tendsto_const_nhds (x := (2 : ℝ))).div hden_lim
          (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hρ_pos).ne')
        have hmul := hdiv.mul_const (Real.sqrt ρ)
        have hsqrt_ne : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρ_pos).ne'
        have htarget : (2 : ℝ) / (2 * Real.sqrt ρ) * Real.sqrt ρ = 1 := by field_simp [hsqrt_ne]
        simpa only [hopfScale, Pi.div_apply, htarget] using hmul
      filter_upwards [hscale_lim.eventually (Iio_mem_nhds one_lt_two)] with t ht
      have hnorm_le : ‖hopfLimitCycle t p‖ ≤ hopfScale t ρ * Real.sqrt ρ := by
        have hsq : (hopfLimitCycle t p).1 ^ 2 + (hopfLimitCycle t p).2 ^ 2 =
            (hopfScale t ρ * Real.sqrt ρ) ^ 2 := by
          rw [hopfLimitCycle_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul]
          calc
            (hopfScale t ρ * (Dynamics.Semigroup.planarRotationFlow t p).1) ^ 2 +
                (hopfScale t ρ * (Dynamics.Semigroup.planarRotationFlow t p).2) ^ 2
              = hopfScale t ρ ^ 2 *
                  ((Dynamics.Semigroup.planarRotationFlow t p).1 ^ 2 +
                    (Dynamics.Semigroup.planarRotationFlow t p).2 ^ 2) := by ring
            _ = hopfScale t ρ ^ 2 * ρ := by rw [planarRotation_norm_sq]
            _ = (hopfScale t ρ * Real.sqrt ρ) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hρ_pos.le]
        have hnonneg : 0 ≤ hopfScale t ρ * Real.sqrt ρ :=
          mul_nonneg (hopfScale_pos t hρ_pos.le).le (Real.sqrt_nonneg ρ)
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        refine max_le ?_ ?_
        · rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hnonneg, ← hsq]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (hopfLimitCycle t p).2])
        · rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hnonneg, ← hsq]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (hopfLimitCycle t p).1])
      exact hnorm_le.trans_lt ht
  have h1_scale : ∀ t : ℝ, hopfScale t 1 = 1 := fun t ↦ by
    simp only [hopfScale, sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, mul_one, sub_zero]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    norm_num
  have h_per : hopfLimitCycle (2 * Real.pi) (1, 0) = (1, 0) := by
    simp [h1_scale, Dynamics.Semigroup.planarRotationFlow_two_pi]
  have h_omega : ((1, 0) : ℝ × ℝ) ∈ omegaLimitSet (fun t ↦ hopfLimitCycle t (1, 0)) := by
    rw [mem_omegaLimitSet_iff_exists_seq]
    refine ⟨fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi),
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity), ?_⟩
    have hconst : ((fun t ↦ hopfLimitCycle t (1, 0)) ∘ fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi)) =
        fun _ ↦ (1, 0) := by
      funext n
      simp [h1_scale, Dynamics.Semigroup.planarRotationFlow_nat_mul_two_pi]
    rw [hconst]
    exact tendsto_const_nhds
  have h_not_grad : ¬ IsGradientLike hopfLimitCycle f := by
    intro hgrad
    have hf0 := hgrad.eq_zero_of_mem_omegaLimitSet h_omega
    have h1 : (1 : ℝ) = 0 := by simpa [f] using congr_arg Prod.snd hf0
    exact one_ne_zero h1
  have h_not_glob : ¬ IsGloballyStable hopfLimitCycle f :=
    fun hglob ↦ h_not_grad hglob.isGradientLike
  exact ⟨hdiss, h_per, h_omega, h_not_grad, h_not_glob⟩

/-- **Sharpness witness 2 (`expFlow`)**: the linear expanding flow `Dynamics.expFlow`
($x'(t) = x(t)$) admits $V(x) = \frac{1}{2} x^2$ with `D_f V(x) = x^2 = ‖f x‖^2`, hence is
gradient-like with `limitSet = {0}`, yet fails both Levinson dissipativity and global stability. -/
theorem isGradientLike_not_isGloballyStable_expFlow_witness :
    let V : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    Dynamics.IsFlowOf Dynamics.expFlow (fun x ↦ x) ∧
      (∀ z : ℝ, ‖z‖ ^ 2 ≤ Dynamics.orbitalDeriv (fun x ↦ x) V z) ∧
      IsGradientLike Dynamics.expFlow (fun x ↦ x) ∧
      limitSet (Dynamics.expFlow : ℝ → ℝ → ℝ) = {0} ∧
      ¬ IsLevinsonDissipative (Dynamics.expFlow : ℝ → ℝ → ℝ) ∧
      ¬ IsGloballyStable Dynamics.expFlow (fun x ↦ x) := by
  intro V
  have hφ := Dynamics.isFlowOf_expFlow
  have hV : Differentiable ℝ V := (differentiable_pow 2).const_mul (1 / 2 : ℝ)
  have hle : ∀ z : ℝ, ‖z‖ ^ 2 ≤ Dynamics.orbitalDeriv (fun x ↦ x) V z := by
    intro z
    have hVd : HasDerivAt V z z := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * z) z := by
        simpa using hasDerivAt_pow 2 z
      have hmul := hsq.const_mul (1 / 2 : ℝ)
      convert hmul using 1
      ring
    rw [orbitalDeriv_real_eq hVd]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith
  have hgrad : IsGradientLike Dynamics.expFlow (fun x ↦ x) :=
    isGradientLike_of_norm_sq_le_orbitalDeriv hφ continuous_id hV hle
  have hlim : limitSet (Dynamics.expFlow : ℝ → ℝ → ℝ) = {0} := by
    rw [limitSet_eq_zeroSet_of_norm_sq_le_orbitalDeriv_of_contDiff hφ contDiff_id hV hle]
    ext y
    simp
  have h_not_glob : ¬ IsGloballyStable Dynamics.expFlow (fun x ↦ x) := by
    intro hglob
    obtain ⟨R, hR⟩ := (hglob.isBounded_image_Ici 1).subset_closedBall 0
    obtain ⟨t, ht0, htR⟩ : ∃ t : ℝ, 0 ≤ t ∧ R < Real.exp t := by
      refine ⟨max 0 (Real.log (max R 1) + 1), le_max_left _ _, ?_⟩
      have harg : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
      have hlt : max R 1 < Real.exp (Real.log (max R 1) + 1) := by
        rw [Real.exp_add, Real.exp_log harg]
        simp
      exact (le_max_left R 1).trans_lt (hlt.trans_le (Real.exp_le_exp.mpr (le_max_right _ _)))
    have hmem := hR ⟨t, ht0, rfl⟩
    dsimp only at hmem
    rw [Dynamics.expFlow_apply, mul_one, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos t)] at hmem
    linarith
  have h_not_diss : ¬ IsLevinsonDissipative (Dynamics.expFlow : ℝ → ℝ → ℝ) :=
    fun hdiss ↦ h_not_glob (isGloballyStable_of_isGradientLike_of_isLevinsonDissipative hgrad hdiss)
  exact ⟨hφ, hle, hgrad, hlim, h_not_diss, h_not_glob⟩

/-- **Sharpness witness 3 (nonnegativity of `g` is essential)**: for
`Dynamics.expFlow.reverse` ($x' = -x$), $V(x) = -\frac{1}{2} x^2$, and the continuous function
$g(z) = z^2 - 1$, one has $g(z) \le D_f V(z)$ everywhere and $0 \in \omega(1, \varphi)$, yet
$g(0) = -1 \ne 0$. -/
theorem not_eq_zero_of_not_nonneg_orbitalDeriv_witness :
    let φ : Flow ℝ ℝ := Dynamics.expFlow.reverse
    let f : ℝ → ℝ := fun x ↦ -x
    let V : ℝ → ℝ := fun x ↦ -(1 / 2 : ℝ) * x ^ 2
    let g : ℝ → ℝ := fun z ↦ z ^ 2 - 1
    Dynamics.IsFlowOf φ f ∧
      Continuous f ∧
      Differentiable ℝ V ∧
      (∀ z : ℝ, g z ≤ Dynamics.orbitalDeriv f V z) ∧
      Continuous g ∧
      (0 : ℝ) ∈ omegaLimitSet (fun t ↦ φ t 1) ∧
      g 0 ≠ 0 := by
  intro φ f V g
  obtain ⟨hφ, hle, _, _, _, _, hconv⟩ := isGloballyStable_expFlow_reverse_witness
  refine ⟨hφ, continuous_neg, (differentiable_pow 2).const_mul (-(1 / 2 : ℝ)), fun z ↦ ?_,
    (continuous_pow 2).sub continuous_const, mem_omegaLimitSet_of_tendsto (hconv 1),
    by norm_num [g]⟩
  have hle_z := hle z
  simp only [Real.norm_eq_abs, sq_abs] at hle_z
  dsimp [g]
  linarith

end ODE
