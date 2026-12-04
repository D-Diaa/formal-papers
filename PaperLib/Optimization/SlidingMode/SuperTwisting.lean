module

public import PaperLib.Analysis.ODE.FilippovSignum
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Super-Twisting Second-Order Sliding Mode Control and Moreno–Osorio Lyapunov Analysis

This module develops continuous-time second-order sliding mode control via Levant's Super-Twisting
Algorithm (STA) in the Filippov differential-inclusion framework, together with Moreno and Osorio's
strict quadratic Lyapunov function and unconditional finite-time convergence guarantees:

1. **Super-Twisting control law and Filippov trajectories**
   (`SlidingMode.superTwistingControl`, `SlidingMode.IsSuperTwistingSolFrom`):
   the chattering-free control law $u(h, z) = -K_1 |h|^{1/2} \mathrm{sgn}(h) + z$, joint
   continuity on $\mathbb{R} \times \mathbb{R}$, odd symmetry, Carathéodory–Filippov trajectory
   characterization on $[t_0, \infty)$ with $\dot{h} = u(h, z)$ and
   $\dot{z} \in -K_2 \mathrm{Sgn}(h)$, continuity of $h$, $z$, and the closed-loop control signal,
   and exact classical differentiability (`HasDerivWithinAt` on $[t_0, \infty)$ and `HasDerivAt`
   on $(t_0, \infty)$) recovered via the fundamental theorem of calculus.
2. **Moreno–Osorio quadratic Lyapunov function and decay rate**
   (`SlidingMode.morenoOsorioLyapunov`, `SlidingMode.superTwistingRate`):
   the nonsmooth quadratic form
   $V(h, z) = 2 K_2 |h| + \frac{1}{2} z^2 + \frac{1}{2}(K_1 |h|^{1/2}\mathrm{sgn}(h) - z)^2$,
   positive definiteness for $K_2 > 0$, joint continuity, even symmetry, and the explicit Lyapunov
   decay constant $\gamma(K_1, K_2) > 0$ together with simplified closed-form expressions when
   $K_1 \ge \sqrt{K_2}$ and $K_1 = \frac{3}{2}\sqrt{K_2}$.
3. **Unconditional finite-time convergence**
   (`SlidingMode.IsSuperTwistingSolFrom.sqrt_morenoOsorioLyapunov_le`,
   `SlidingMode.superTwisting_eq_zero_of_ge`,
   `SlidingMode.superTwisting_eq_zero_of_two_mul_sqrt_lt`,
   `SlidingMode.superTwisting_eq_zero_three_halves_mul_sqrt`):
   exact linear decay of $\sqrt{V(h(t), z(t))}$ across isolated switching zeros, forward invariance
   of the origin $(h, z) = (0, 0)$, and unconditional finite-time convergence of $h(t)$, $z(t)$,
   the control signal, and $\dot{h}(t)$ to $0$ for every $K_1 > 0$ and $K_2 > 0$.
4. **Nontrivial trajectory and gain-sharpness witnesses**
   (`SlidingMode.exists_nontrivial_superTwistingSol`,
   `SlidingMode.exists_superTwisting_no_convergence_of_zero_K₂`):
   an explicit nontrivial finite-time-convergent parabolic STA trajectory from $(1, 1)$ reaching
   $(0, 0)$ at $t = 1$ for $(K_1, K_2) = (3, 1)$, and a constant nonzero equilibrium counterexample
   showing that $K_2 > 0$ cannot be relaxed to $K_2 \ge 0$.

## Main declarations

- `SlidingMode.superTwistingControl`, `SlidingMode.continuous_superTwistingControl`,
  `SlidingMode.IsSuperTwistingSolFrom`, `SlidingMode.IsSuperTwistingSolFrom.continuousOn_fst`,
  `SlidingMode.IsSuperTwistingSolFrom.continuousOn_snd`,
  `SlidingMode.IsSuperTwistingSolFrom.continuousOn_control`,
  `SlidingMode.IsSuperTwistingSolFrom.fst_eq_add_intervalIntegral`,
  `SlidingMode.IsSuperTwistingSolFrom.hasDerivWithinAt_fst`,
  `SlidingMode.IsSuperTwistingSolFrom.hasDerivAt_fst`.
- `SlidingMode.morenoOsorioLyapunov`, `SlidingMode.morenoOsorioLyapunov_nonneg`,
  `SlidingMode.morenoOsorioLyapunov_eq_zero_iff`, `SlidingMode.continuous_morenoOsorioLyapunov`,
  `SlidingMode.superTwistingRate`, `SlidingMode.superTwistingRate_pos`,
  `SlidingMode.superTwistingRate_of_sqrt_le`,
  `SlidingMode.superTwistingRate_three_halves_mul_sqrt`.
- `SlidingMode.IsSuperTwistingSolFrom.sqrt_morenoOsorioLyapunov_le`,
  `SlidingMode.superTwisting_eq_zero_of_ge`,
  `SlidingMode.superTwisting_hasDerivAt_zero_of_gt`,
  `SlidingMode.superTwisting_eq_zero_of_two_mul_sqrt_lt`,
  `SlidingMode.superTwisting_eq_zero_three_halves_mul_sqrt`.
- `SlidingMode.exists_nontrivial_superTwistingSol`,
  `SlidingMode.exists_not_isSuperTwistingSolFrom`,
  `SlidingMode.exists_superTwisting_no_convergence_of_zero_K₂`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace SlidingMode

/-! ### 1. Super-Twisting Control Law and Filippov Trajectories -/

section ControlAndTrajectories

private theorem continuous_sqrt_abs_mul_scalarSgn :
    Continuous (fun h : ℝ ↦ Real.sqrt |h| * ODE.scalarSgn h) := by
  rw [← continuousOn_univ]
  have huniv : (Set.univ : Set ℝ) = Set.Ici 0 ∪ Set.Iic 0 := by ext x; simp
  rw [huniv]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Ici isClosed_Iic
  · refine Real.continuous_sqrt.continuousOn.congr fun x hx ↦ ?_
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hpos
    · simp
    · rw [ODE.scalarSgn_of_pos hpos, abs_of_pos hpos, mul_one]
  · refine (continuous_neg.comp (Real.continuous_sqrt.comp continuous_neg)).continuousOn.congr
      fun x hx ↦ ?_
    rcases eq_or_lt_of_le (Set.mem_Iic.mp hx) with rfl | hneg
    · simp
    · rw [ODE.scalarSgn_of_neg hneg, abs_of_neg hneg]; dsimp only [Function.comp_apply]; ring

/-- The Super-Twisting sliding mode control law
$u(h, z) = -K_1 |h|^{1/2} \mathrm{sgn}(h) + z$, where $z$ is the continuous integral state. -/
noncomputable def superTwistingControl (K₁ h z : ℝ) : ℝ :=
  -K₁ * Real.sqrt |h| * ODE.scalarSgn h + z

/-- Definitional unfolding of `SlidingMode.superTwistingControl`. -/
theorem superTwistingControl_def (K₁ h z : ℝ) :
    superTwistingControl K₁ h z = -K₁ * Real.sqrt |h| * ODE.scalarSgn h + z := rfl

@[simp, grind =]
theorem superTwistingControl_zero_left (K₁ z : ℝ) : superTwistingControl K₁ 0 z = z := by
  simp [superTwistingControl_def]

/-- Odd symmetry of `SlidingMode.superTwistingControl` in `(h, z)`. -/
@[simp, grind =]
theorem superTwistingControl_neg (K₁ h z : ℝ) :
    superTwistingControl K₁ (-h) (-z) = -superTwistingControl K₁ h z := by
  rw [superTwistingControl_def, superTwistingControl_def, abs_neg, ODE.scalarSgn_neg]; ring

/-- The Super-Twisting control law `(h, z) ↦ superTwistingControl K₁ h z` is jointly continuous
on `ℝ × ℝ`, eliminating high-frequency chattering in the control channel. -/
theorem continuous_superTwistingControl (K₁ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ superTwistingControl K₁ p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ superTwistingControl K₁ p.1 p.2) =
      fun p : ℝ × ℝ ↦ -K₁ * (Real.sqrt |p.1| * ODE.scalarSgn p.1) + p.2 := by
    ext p; rw [superTwistingControl_def, mul_assoc]
  rw [heq]
  exact (continuous_const.mul (continuous_sqrt_abs_mul_scalarSgn.comp continuous_fst)).add
    continuous_snd

/-- A forward Filippov trajectory `(h, z)` of the unperturbed Super-Twisting system
$\dot{h} = -K_1 |h|^{1/2}\mathrm{sgn}(h) + z$, $\dot{z} \in -K_2\,\mathrm{Sgn}(h)$ on
`[t₀, ∞)`: both components are absolutely continuous on every compact subinterval `[a, b]`
(`t₀ ≤ a ≤ b`) and satisfy the coupled differential equation and set-valued signum inclusion
almost everywhere on `[t₀, ∞)`. -/
def IsSuperTwistingSolFrom (K₁ K₂ t₀ : ℝ) (h z : ℝ → ℝ) : Prop :=
  (∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval h a b) ∧
  (∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval z a b) ∧
  (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t₀),
    deriv h t = superTwistingControl K₁ (h t) (z t)) ∧
  (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t₀),
    deriv z t ∈ (fun u ↦ -K₂ * u) '' ODE.setValuedSgn (h t))

/-- Definitional unfolding of `SlidingMode.IsSuperTwistingSolFrom`. -/
theorem isSuperTwistingSolFrom_def (K₁ K₂ t₀ : ℝ) (h z : ℝ → ℝ) :
    IsSuperTwistingSolFrom K₁ K₂ t₀ h z =
      ((∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval h a b) ∧
      (∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval z a b) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t₀),
        deriv h t = superTwistingControl K₁ (h t) (z t)) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t₀),
        deriv z t ∈ (fun u ↦ -K₂ * u) '' ODE.setValuedSgn (h t))) := rfl

/-- Characterization of `SlidingMode.IsSuperTwistingSolFrom`. -/
@[simp, grind =]
theorem isSuperTwistingSolFrom_iff {K₁ K₂ t₀ : ℝ} {h z : ℝ → ℝ} :
    IsSuperTwistingSolFrom K₁ K₂ t₀ h z ↔
      (∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval h a b) ∧
      (∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval z a b) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t₀),
        deriv h t = superTwistingControl K₁ (h t) (z t)) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t₀),
        deriv z t ∈ (fun u ↦ -K₂ * u) '' ODE.setValuedSgn (h t)) := Iff.rfl

private theorem continuousOn_Ici_of_ac {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval f a b) :
    ContinuousOn f (Set.Ici t₀) := by
  intro t ht
  have ht₀ : t₀ ≤ t + 1 := by linarith [Set.mem_Ici.mp ht]
  have hcont : ContinuousOn f (Set.Icc t₀ (t + 1)) := by
    simpa [Set.uIcc_of_le ht₀] using (hf t₀ (t + 1) le_rfl ht₀).continuousOn
  have hnhds : Set.Icc t₀ (t + 1) ∈ 𝓝[Set.Ici t₀] t := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Set.Iio (t + 1), Iio_mem_nhds (by linarith), fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact (hcont t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hnhds

/-- Reflections `(h, z) ↦ (-h, -z)` preserve Super-Twisting Filippov solutions. -/
theorem IsSuperTwistingSolFrom.neg {K₁ K₂ t₀ : ℝ} {h z : ℝ → ℝ}
    (hsol : IsSuperTwistingSolFrom K₁ K₂ t₀ h z) :
    IsSuperTwistingSolFrom K₁ K₂ t₀ (fun t ↦ -h t) (fun t ↦ -z t) := by
  refine ⟨fun a b ha hab ↦ (hsol.1 a b ha hab).fun_neg,
    fun a b ha hab ↦ (hsol.2.1 a b ha hab).fun_neg, ?_, ?_⟩
  · filter_upwards [hsol.2.2.1] with t ht
    rw [deriv.fun_neg, ht, superTwistingControl_neg]
  · filter_upwards [hsol.2.2.2] with t ⟨u, hu, hdz⟩
    refine ⟨-u, ODE.neg_mem_setValuedSgn_neg hu, ?_⟩
    rw [deriv.fun_neg, ← hdz]
    ring

/-- Restricting a Super-Twisting Filippov solution from `[t₀, ∞)` to `[t₁, ∞)` (`t₀ ≤ t₁`). -/
theorem IsSuperTwistingSolFrom.mono {K₁ K₂ t₀ t₁ : ℝ} {h z : ℝ → ℝ}
    (hsol : IsSuperTwistingSolFrom K₁ K₂ t₀ h z) (ht : t₀ ≤ t₁) :
    IsSuperTwistingSolFrom K₁ K₂ t₁ h z := by
  have hsub : Set.Ici t₁ ⊆ Set.Ici t₀ := Set.Ici_subset_Ici.mpr ht
  exact ⟨fun a b ha hab ↦ hsol.1 a b (ht.trans ha) hab,
    fun a b ha hab ↦ hsol.2.1 a b (ht.trans ha) hab,
    ae_restrict_of_ae_restrict_of_subset hsub hsol.2.2.1,
    ae_restrict_of_ae_restrict_of_subset hsub hsol.2.2.2⟩

/-- The sliding variable `h` of a Super-Twisting solution is continuous on `[t₀, ∞)`. -/
theorem IsSuperTwistingSolFrom.continuousOn_fst {K₁ K₂ t₀ : ℝ} {h z : ℝ → ℝ}
    (hsol : IsSuperTwistingSolFrom K₁ K₂ t₀ h z) :
    ContinuousOn h (Set.Ici t₀) :=
  continuousOn_Ici_of_ac hsol.1

/-- The integral state `z` of a Super-Twisting solution is continuous on `[t₀, ∞)`. -/
theorem IsSuperTwistingSolFrom.continuousOn_snd {K₁ K₂ t₀ : ℝ} {h z : ℝ → ℝ}
    (hsol : IsSuperTwistingSolFrom K₁ K₂ t₀ h z) :
    ContinuousOn z (Set.Ici t₀) :=
  continuousOn_Ici_of_ac hsol.2.1

/-- The closed-loop Super-Twisting control signal `t ↦ superTwistingControl K₁ (h t) (z t)` is
continuous on `[t₀, ∞)` along every Filippov solution `(h, z)`. -/
theorem IsSuperTwistingSolFrom.continuousOn_control {K₁ K₂ t₀ : ℝ} {h z : ℝ → ℝ}
    (hsol : IsSuperTwistingSolFrom K₁ K₂ t₀ h z) :
    ContinuousOn (fun t ↦ superTwistingControl K₁ (h t) (z t)) (Set.Ici t₀) :=
  (continuous_superTwistingControl K₁).comp_continuousOn
    (hsol.continuousOn_fst.prodMk hsol.continuousOn_snd)

/-- Integral representation of `h` on `[t₀, ∞)` along a Super-Twisting solution. -/
theorem IsSuperTwistingSolFrom.fst_eq_add_intervalIntegral {K₁ K₂ t₀ t : ℝ} {h z : ℝ → ℝ}
    (hsol : IsSuperTwistingSolFrom K₁ K₂ t₀ h z) (ht : t₀ ≤ t) :
    h t = h t₀ + ∫ s in t₀..t, superTwistingControl K₁ (h s) (z s) := by
  have hftc := (hsol.1 t₀ t le_rfl ht).integral_deriv_eq_sub
  have hsub : Set.uIoc t₀ t ⊆ Set.Ici t₀ := fun s hs ↦ (Set.uIoc_of_le ht ▸ hs).1.le
  have hcongr := intervalIntegral.integral_congr_ae_restrict
    (ae_restrict_of_ae_restrict_of_subset hsub hsol.2.2.1)
  linarith

/-- Classical right-hand / within-`[t₀, ∞)` differentiability upgrade: because the Super-Twisting
control signal is continuous, `h` has classical derivative `superTwistingControl K₁ (h t) (z t)`
within `Set.Ici t₀` at *every* time `t ≥ t₀` (not merely almost everywhere). -/
theorem IsSuperTwistingSolFrom.hasDerivWithinAt_fst {K₁ K₂ t₀ t : ℝ} {h z : ℝ → ℝ}
    (hsol : IsSuperTwistingSolFrom K₁ K₂ t₀ h z) (ht : t₀ ≤ t) :
    HasDerivWithinAt h (superTwistingControl K₁ (h t) (z t)) (Set.Ici t₀) t := by
  let u₀ : ℝ → ℝ := fun s ↦ superTwistingControl K₁ (h (max s t₀)) (z (max s t₀))
  have hu₀_cont : Continuous u₀ :=
    hsol.continuousOn_control.comp_continuous (continuous_id.max continuous_const)
      fun s ↦ le_max_right s t₀
  let g : ℝ → ℝ := fun x ↦ h t₀ + ∫ s in t₀..x, u₀ s
  have hg_deriv : HasDerivAt g (superTwistingControl K₁ (h t) (z t)) t := by
    have hd := (intervalIntegral.integral_hasDerivAt_right (hu₀_cont.intervalIntegrable t₀ t)
      hu₀_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hu₀_cont.continuousAt).const_add
      (h t₀)
    simpa [g, u₀, max_eq_left ht] using hd
  have h_eq_g : ∀ x ∈ Set.Ici t₀, h x = g x := fun x hx ↦ by
    rw [hsol.fst_eq_add_intervalIntegral hx]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs₀ : t₀ ≤ s := (Set.uIcc_of_le (Set.mem_Ici.mp hx) ▸ hs).1
    simp [u₀, max_eq_left hs₀]
  exact hg_deriv.hasDerivWithinAt.congr h_eq_g (h_eq_g t ht)

/-- Classical two-sided differentiability upgrade: along any Super-Twisting solution from `t₀`,
`h` is everywhere classically differentiable on `(t₀, ∞)` with derivative
`superTwistingControl K₁ (h t) (z t)`. -/
theorem IsSuperTwistingSolFrom.hasDerivAt_fst {K₁ K₂ t₀ t : ℝ} {h z : ℝ → ℝ}
    (hsol : IsSuperTwistingSolFrom K₁ K₂ t₀ h z) (ht : t₀ < t) :
    HasDerivAt h (superTwistingControl K₁ (h t) (z t)) t :=
  (hsol.hasDerivWithinAt_fst ht.le).hasDerivAt (Ici_mem_nhds ht)

end ControlAndTrajectories

/-! ### 2. Moreno–Osorio Quadratic Lyapunov Function and Decay Rate -/

section MorenoOsorioLyapunov

/-- Moreno and Osorio's nonsmooth quadratic Lyapunov function for the Super-Twisting Algorithm:
$V(h, z) = 2 K_2 |h| + \frac{1}{2} z^2 + \frac{1}{2}(K_1 |h|^{1/2}\mathrm{sgn}(h) - z)^2$. -/
noncomputable def morenoOsorioLyapunov (K₁ K₂ h z : ℝ) : ℝ :=
  2 * K₂ * |h| + (1 / 2) * z ^ 2 + (1 / 2) * (K₁ * Real.sqrt |h| * ODE.scalarSgn h - z) ^ 2

/-- Definitional unfolding of `SlidingMode.morenoOsorioLyapunov`. -/
theorem morenoOsorioLyapunov_def (K₁ K₂ h z : ℝ) :
    morenoOsorioLyapunov K₁ K₂ h z =
      2 * K₂ * |h| + (1 / 2) * z ^ 2 +
        (1 / 2) * (K₁ * Real.sqrt |h| * ODE.scalarSgn h - z) ^ 2 := rfl

@[simp, grind =]
theorem morenoOsorioLyapunov_zero_left (K₁ K₂ z : ℝ) :
    morenoOsorioLyapunov K₁ K₂ 0 z = z ^ 2 := by
  rw [morenoOsorioLyapunov_def]; simp; ring

theorem morenoOsorioLyapunov_zero_zero (K₁ K₂ : ℝ) :
    morenoOsorioLyapunov K₁ K₂ 0 0 = 0 := by simp

/-- Even symmetry of `SlidingMode.morenoOsorioLyapunov` under `(h, z) ↦ (-h, -z)`. -/
@[simp, grind =]
theorem morenoOsorioLyapunov_neg (K₁ K₂ h z : ℝ) :
    morenoOsorioLyapunov K₁ K₂ (-h) (-z) = morenoOsorioLyapunov K₁ K₂ h z := by
  rw [morenoOsorioLyapunov_def, morenoOsorioLyapunov_def, abs_neg, ODE.scalarSgn_neg]; ring

/-- Whenever `0 ≤ K₂`, `morenoOsorioLyapunov K₁ K₂ h z` is nonnegative. -/
theorem morenoOsorioLyapunov_nonneg {K₁ K₂ h z : ℝ} (hK₂ : 0 ≤ K₂) :
    0 ≤ morenoOsorioLyapunov K₁ K₂ h z := by
  rw [morenoOsorioLyapunov_def]; positivity

/-- Positive definiteness: for `0 < K₂`, `morenoOsorioLyapunov K₁ K₂ h z = 0` if and only if
`h = 0` and `z = 0`. -/
theorem morenoOsorioLyapunov_eq_zero_iff {K₁ K₂ h z : ℝ} (hK₂ : 0 < K₂) :
    morenoOsorioLyapunov K₁ K₂ h z = 0 ↔ h = 0 ∧ z = 0 := by
  constructor
  · intro hV
    rw [morenoOsorioLyapunov_def] at hV
    have h1 : 0 ≤ 2 * K₂ * |h| := by positivity
    have h2 : 0 ≤ (1 / 2 : ℝ) * z ^ 2 := by positivity
    have h3 : 0 ≤ (1 / 2 : ℝ) * (K₁ * Real.sqrt |h| * ODE.scalarSgn h - z) ^ 2 := by positivity
    exact ⟨abs_nonpos_iff.mp (by nlinarith),
      sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg z))⟩
  · rintro ⟨rfl, rfl⟩; exact morenoOsorioLyapunov_zero_zero K₁ K₂

/-- Joint continuity of `(h, z) ↦ morenoOsorioLyapunov K₁ K₂ h z` on `ℝ × ℝ`. -/
theorem continuous_morenoOsorioLyapunov (K₁ K₂ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ morenoOsorioLyapunov K₁ K₂ p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ morenoOsorioLyapunov K₁ K₂ p.1 p.2) =
      fun p : ℝ × ℝ ↦ 2 * K₂ * |p.1| + (1 / 2) * p.2 ^ 2 +
        (1 / 2) * (K₁ * (Real.sqrt |p.1| * ODE.scalarSgn p.1) - p.2) ^ 2 := by
    ext p; rw [morenoOsorioLyapunov_def, mul_assoc K₁]
  rw [heq]
  exact ((continuous_const.mul (continuous_abs.comp continuous_fst)).add
    (continuous_const.mul (continuous_snd.pow 2))).add (continuous_const.mul
      (((continuous_const.mul (continuous_sqrt_abs_mul_scalarSgn.comp continuous_fst)).sub
        continuous_snd).pow 2))

/-- Explicit finite-time Lyapunov decay rate for the unperturbed Super-Twisting Algorithm:
$\gamma(K_1, K_2) = \frac{\sqrt{2 K_2}}{\max\bigl((2 K_2 + K_1^2)/(K_1 K_2),\, 3 / K_1\bigr)}$. -/
noncomputable def superTwistingRate (K₁ K₂ : ℝ) : ℝ :=
  Real.sqrt (2 * K₂) / max ((2 * K₂ + K₁ ^ 2) / (K₁ * K₂)) (3 / K₁)

/-- Definitional unfolding of `SlidingMode.superTwistingRate`. -/
theorem superTwistingRate_def (K₁ K₂ : ℝ) :
    superTwistingRate K₁ K₂ =
      Real.sqrt (2 * K₂) / max ((2 * K₂ + K₁ ^ 2) / (K₁ * K₂)) (3 / K₁) := rfl

/-- For every `0 < K₁` and `0 < K₂`, the Super-Twisting decay rate is strictly positive. -/
theorem superTwistingRate_pos {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    0 < superTwistingRate K₁ K₂ := by
  rw [superTwistingRate_def]
  exact div_pos (Real.sqrt_pos.mpr (by positivity))
    (lt_of_lt_of_le (by positivity) (le_max_right _ _))

/-- Whenever `0 < K₂` and `Real.sqrt K₂ ≤ K₁`, the maximum in `superTwistingRate K₁ K₂` is
attained by `(2 * K₂ + K₁ ^ 2) / (K₁ * K₂)`, yielding the closed-form rate
`K₁ * K₂ * Real.sqrt (2 * K₂) / (2 * K₂ + K₁ ^ 2)`. -/
theorem superTwistingRate_of_sqrt_le {K₁ K₂ : ℝ} (hK₂ : 0 < K₂) (hK₁ : Real.sqrt K₂ ≤ K₁) :
    superTwistingRate K₁ K₂ = K₁ * K₂ * Real.sqrt (2 * K₂) / (2 * K₂ + K₁ ^ 2) := by
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le (Real.sqrt_pos.mpr hK₂) hK₁
  have hsq : K₂ ≤ K₁ ^ 2 := by
    calc K₂ = Real.sqrt K₂ ^ 2 := (Real.sq_sqrt hK₂.le).symm
      _ ≤ K₁ ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg K₂]) hK₁
  have hle : 3 / K₁ ≤ (2 * K₂ + K₁ ^ 2) / (K₁ * K₂) := by
    rw [div_le_div_iff₀ hK₁_pos (mul_pos hK₁_pos hK₂)]; nlinarith
  rw [superTwistingRate_def, max_eq_left hle, div_div_eq_mul_div]; ring

/-- Explicit decay rate `(6 * Real.sqrt 2 / 17) * K₂` under the standard gain tuning
`K₁ = (3 / 2) * Real.sqrt K₂` (`0 < K₂`). -/
theorem superTwistingRate_three_halves_mul_sqrt {K₂ : ℝ} (hK₂ : 0 < K₂) :
    superTwistingRate ((3 / 2) * Real.sqrt K₂) K₂ = (6 * Real.sqrt 2 / 17) * K₂ := by
  have hsK₂ : 0 < Real.sqrt K₂ := Real.sqrt_pos.mpr hK₂
  rw [superTwistingRate_of_sqrt_le hK₂ (by linarith), Real.sqrt_mul (by norm_num) K₂]
  have hsq : ((3 / 2 : ℝ) * Real.sqrt K₂) ^ 2 = (9 / 4) * K₂ := by
    rw [mul_pow, Real.sq_sqrt hK₂.le]; ring
  have hnum : (3 / 2 : ℝ) * Real.sqrt K₂ * K₂ * (Real.sqrt 2 * Real.sqrt K₂) =
      (3 / 2) * Real.sqrt 2 * K₂ ^ 2 := by
    calc (3 / 2 : ℝ) * Real.sqrt K₂ * K₂ * (Real.sqrt 2 * Real.sqrt K₂)
        = (3 / 2) * Real.sqrt 2 * K₂ * (Real.sqrt K₂ * Real.sqrt K₂) := by ring
      _ = (3 / 2) * Real.sqrt 2 * K₂ ^ 2 := by rw [Real.mul_self_sqrt hK₂.le]; ring
  rw [hsq, hnum]; field_simp [hK₂.ne']; ring

end MorenoOsorioLyapunov

/-! ### 3. Unconditional Finite-Time Convergence -/

section FiniteTimeConvergence

private theorem sqrt_morenoOsorio_deriv_bound {K₁ K₂ h : ℝ} (z : ℝ) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hh : 0 < h) :
    (-((K₁ * K₂ * h + (K₁ / 2) * (K₁ * Real.sqrt h - z) ^ 2) / Real.sqrt h)) /
      (2 * Real.sqrt (2 * K₂ * h + (1 / 2) * z ^ 2 + (1 / 2) * (K₁ * Real.sqrt h - z) ^ 2)) ≤
        -(superTwistingRate K₁ K₂ / 2) := by
  set w := K₁ * Real.sqrt h - z
  set V := 2 * K₂ * h + (1 / 2) * z ^ 2 + (1 / 2) * w ^ 2
  set D := K₁ * K₂ * h + (K₁ / 2) * w ^ 2
  set M := max ((2 * K₂ + K₁ ^ 2) / (K₁ * K₂)) (3 / K₁)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hV_ge : 2 * K₂ * h ≤ V := by dsimp only [V]; nlinarith [sq_nonneg z, sq_nonneg w]
  have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hV_ge
  have hz_sq : z ^ 2 ≤ 2 * K₁ ^ 2 * h + 2 * w ^ 2 := by
    have hz_eq : z = K₁ * Real.sqrt h - w := by dsimp only [w]; ring
    nlinarith [sq_nonneg (K₁ * Real.sqrt h + w), Real.sq_sqrt hh.le]
  have hM1 : 2 * K₂ + K₁ ^ 2 ≤ M * (K₁ * K₂) :=
    (div_le_iff₀ (mul_pos hK₁ hK₂)).mp (le_max_left _ _)
  have hM2 : 3 ≤ M * K₁ := (div_le_iff₀ hK₁).mp (le_max_right _ _)
  have hV_le_MD : V ≤ M * D := by
    dsimp only [V, D]
    have hterm1 : (2 * K₂ + K₁ ^ 2) * h ≤ M * (K₁ * K₂) * h :=
      mul_le_mul_of_nonneg_right hM1 hh.le
    nlinarith [sq_nonneg w]
  have hsqrt_le : Real.sqrt (2 * K₂) * Real.sqrt h ≤ Real.sqrt V := by
    rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hV_ge
  have hprod_le : Real.sqrt (2 * K₂) * Real.sqrt h * Real.sqrt V ≤ M * D :=
    (mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg V)).trans
      ((Real.mul_self_sqrt hV_pos.le).le.trans hV_le_MD)
  have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hsV_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV_pos
  rw [superTwistingRate_def, neg_div, div_div, div_div, neg_le_neg_iff,
    div_le_div_iff₀ (by positivity) (by positivity)]
  change Real.sqrt (2 * K₂) * (Real.sqrt h * (2 * Real.sqrt V)) ≤ D * (M * 2)
  linarith

private theorem morenoOsorio_deriv_ident {K₁ K₂ h z : ℝ} (hh : 0 < h) :
    let w := K₁ * Real.sqrt h - z
    let D := K₁ * K₂ * h + (K₁ / 2) * w ^ 2
    2 * K₂ * (-w) + (1 / 2 : ℝ) * (-K₂ * z + z * (-K₂)) +
      (1 / 2 : ℝ) * ((K₁ * ((-w) / (2 * Real.sqrt h)) - (-K₂)) * w +
        w * (K₁ * ((-w) / (2 * Real.sqrt h)) - (-K₂))) =
      -D / Real.sqrt h := by
  intro w D
  have hsh_ne : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  have hz_rel : z = K₁ * Real.sqrt h - w := by dsimp only [w]; ring
  have hsq_sh : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh.le
  dsimp only [D]
  rw [hz_rel]
  field_simp [hsh_ne]
  linear_combination -4 * K₁ * K₂ * hsq_sh

private theorem sqrt_morenoOsorio_sub_le_of_pos {K₁ K₂ t₀ a b : ℝ} {h z : ℝ → ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hsol : IsSuperTwistingSolFrom K₁ K₂ t₀ h z)
    (ht₀a : t₀ ≤ a) (hab : a ≤ b) (hpos : ∀ s ∈ Set.Icc a b, 0 < h s) :
    Real.sqrt (morenoOsorioLyapunov K₁ K₂ (h b) (z b)) -
      Real.sqrt (morenoOsorioLyapunov K₁ K₂ (h a) (z a)) ≤
        -(superTwistingRate K₁ K₂ / 2) * (b - a) := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  let V : ℝ → ℝ := fun s ↦ morenoOsorioLyapunov K₁ K₂ (h s) (z s)
  let wfn : ℝ → ℝ := fun s ↦ K₁ * Real.sqrt (h s) - z s
  let Vpos : ℝ → ℝ := fun s ↦
    2 * K₂ * h s + (1 / 2) * (z s * z s) + (1 / 2) * (wfn s * wfn s)
  have hV_eq_Icc : ∀ s ∈ Set.Icc a b, V s = Vpos s := fun s hs ↦ by
    have hhs := hpos s hs
    simp only [V, Vpos, wfn, morenoOsorioLyapunov_def, abs_of_pos hhs,
      ODE.scalarSgn_of_pos hhs, mul_one, sq]
  have hh_ac : AbsolutelyContinuousOnInterval h a b := hsol.1 a b ht₀a hab
  have hz_ac : AbsolutelyContinuousOnInterval z a b := hsol.2.1 a b ht₀a hab
  have hsh_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.sqrt (h s)) a b :=
    hh_ac.comp_of_contDiffAt (φ := Real.sqrt) fun x ⟨s, hs, hsx⟩ ↦ by
      rw [← hsx]
      exact Real.contDiffAt_sqrt (hpos s (Set.uIcc_of_le hab ▸ hs)).ne'
  have hw_ac : AbsolutelyContinuousOnInterval wfn a b :=
    (hsh_ac.const_mul K₁).fun_sub hz_ac
  have hVpos_ac : AbsolutelyContinuousOnInterval Vpos a b :=
    ((hh_ac.const_mul (2 * K₂)).fun_add ((hz_ac.fun_mul hz_ac).const_mul (1 / 2))).fun_add
      ((hw_ac.fun_mul hw_ac).const_mul (1 / 2))
  have hV_ac : AbsolutelyContinuousOnInterval V a b :=
    hVpos_ac.congr fun s hs ↦ (hV_eq_Icc s (Set.uIcc_of_le hab ▸ hs)).symm
  have hV_pos_Icc : ∀ s ∈ Set.Icc a b, 0 < V s := fun s hs ↦ by
    have hhs := hpos s hs
    rw [hV_eq_Icc s hs]
    dsimp only [Vpos]
    have h1 : 0 < 2 * K₂ * h s := mul_pos (mul_pos zero_lt_two hK₂) hhs
    have h2 : 0 ≤ (1 / 2 : ℝ) * (z s * z s) := mul_nonneg (by norm_num) (mul_self_nonneg _)
    have h3 : 0 ≤ (1 / 2 : ℝ) * (wfn s * wfn s) := mul_nonneg (by norm_num) (mul_self_nonneg _)
    linarith
  have hsV_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.sqrt (V s)) a b :=
    hV_ac.comp_of_contDiffAt (φ := Real.sqrt) fun x ⟨s, hs, hsx⟩ ↦ by
      rw [← hsx]
      exact Real.contDiffAt_sqrt (hV_pos_Icc s (Set.uIcc_of_le hab ▸ hs)).ne'
  have hsub_Ici : Set.Icc a b ⊆ Set.Ici t₀ := fun s hs ↦ ht₀a.trans hs.1
  have hae_dh : ∀ᵐ s ∂volume.restrict (Set.Icc a b),
      deriv h s = superTwistingControl K₁ (h s) (z s) :=
    ae_restrict_of_ae_restrict_of_subset hsub_Ici hsol.2.2.1
  have hae_dz : ∀ᵐ s ∂volume.restrict (Set.Icc a b),
      deriv z s ∈ (fun u ↦ -K₂ * u) '' ODE.setValuedSgn (h s) :=
    ae_restrict_of_ae_restrict_of_subset hsub_Ici hsol.2.2.2
  have hae_diff_h : ∀ᵐ s ∂volume.restrict (Set.Icc a b), DifferentiableAt ℝ h s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hh_ac.ae_differentiableAt] with s hs hsmem
    exact hs (Set.uIcc_of_le hab ▸ hsmem)
  have hae_diff_z : ∀ᵐ s ∂volume.restrict (Set.Icc a b), DifferentiableAt ℝ z s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hz_ac.ae_differentiableAt] with s hs hsmem
    exact hs (Set.uIcc_of_le hab ▸ hsmem)
  have hae_not_end : ∀ᵐ s ∂volume.restrict (Set.Icc a b), s ≠ a ∧ s ≠ b := by
    have h1 : ∀ᵐ s : ℝ, s ≠ a := by simp [ae_iff]
    have h2 : ∀ᵐ s : ℝ, s ≠ b := by simp [ae_iff]
    exact ae_restrict_of_ae (h1.and h2)
  have hae_bound : ∀ᵐ s ∂volume.restrict (Set.Icc a b),
      deriv (fun u ↦ Real.sqrt (V u)) s ≤ -(superTwistingRate K₁ K₂ / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_not_end, hae_diff_h, hae_diff_z,
      hae_dh, hae_dz] with s hs_mem ⟨hsa, hsb⟩ hdh_diff hdz_diff hdh_eq hdz_mem
    have hs_ioo : s ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hs_mem.1 hsa.symm, lt_of_le_of_ne hs_mem.2 hsb⟩
    have hhs_pos : 0 < h s := hpos s hs_mem
    rw [ODE.setValuedSgn_of_pos hhs_pos, Set.image_singleton, Set.mem_singleton_iff, mul_one]
      at hdz_mem
    have hdh_val : deriv h s = -wfn s := by
      rw [hdh_eq, superTwistingControl_def, abs_of_pos hhs_pos, ODE.scalarSgn_of_pos hhs_pos]
      dsimp only [wfn]
      ring
    have hd_h : HasDerivAt h (-wfn s) s := hdh_val ▸ hdh_diff.hasDerivAt
    have hd_z : HasDerivAt z (-K₂) s := hdz_mem ▸ hdz_diff.hasDerivAt
    have hd_sh : HasDerivAt (fun u ↦ Real.sqrt (h u)) ((-wfn s) / (2 * Real.sqrt (h s))) s :=
      hd_h.sqrt hhs_pos.ne'
    have hd_w : HasDerivAt wfn (K₁ * ((-wfn s) / (2 * Real.sqrt (h s))) - (-K₂)) s :=
      (hd_sh.const_mul K₁).fun_sub hd_z
    have hd_z2 : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * (z u * z u))
        ((1 / 2 : ℝ) * (-K₂ * z s + z s * (-K₂))) s :=
      (hd_z.fun_mul hd_z).const_mul (1 / 2 : ℝ)
    have hd_w2 : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * (wfn u * wfn u))
        ((1 / 2 : ℝ) * ((K₁ * ((-wfn s) / (2 * Real.sqrt (h s))) - (-K₂)) * wfn s +
          wfn s * (K₁ * ((-wfn s) / (2 * Real.sqrt (h s))) - (-K₂)))) s :=
      (hd_w.fun_mul hd_w).const_mul (1 / 2 : ℝ)
    have hd_Vpos_raw : HasDerivAt Vpos
        (2 * K₂ * (-wfn s) + (1 / 2 : ℝ) * (-K₂ * z s + z s * (-K₂)) +
          (1 / 2 : ℝ) * ((K₁ * ((-wfn s) / (2 * Real.sqrt (h s))) - (-K₂)) * wfn s +
            wfn s * (K₁ * ((-wfn s) / (2 * Real.sqrt (h s))) - (-K₂)))) s :=
      ((hd_h.const_mul (2 * K₂)).fun_add hd_z2).fun_add hd_w2
    have hd_Vpos : HasDerivAt Vpos
        (-(K₁ * K₂ * h s + (K₁ / 2) * wfn s ^ 2) / Real.sqrt (h s)) s :=
      hd_Vpos_raw.congr_deriv (morenoOsorio_deriv_ident hhs_pos)
    have hVpos_pos : 0 < Vpos s := hV_eq_Icc s hs_mem ▸ hV_pos_Icc s hs_mem
    have hd_sVpos : HasDerivAt (fun u ↦ Real.sqrt (Vpos u))
        ((-(K₁ * K₂ * h s + (K₁ / 2) * wfn s ^ 2) / Real.sqrt (h s)) /
          (2 * Real.sqrt (Vpos s))) s :=
      hd_Vpos.sqrt hVpos_pos.ne'
    have hev_eq : (fun u ↦ Real.sqrt (V u)) =ᶠ[𝓝 s] (fun u ↦ Real.sqrt (Vpos u)) := by
      filter_upwards [Ioo_mem_nhds hs_ioo.1 hs_ioo.2] with u hu
      rw [hV_eq_Icc u ⟨hu.1.le, hu.2.le⟩]
    have hd_sV := hd_sVpos.congr_of_eventuallyEq hev_eq
    rw [hd_sV.deriv, neg_div]
    have hVpos_sq : Vpos s = 2 * K₂ * h s + (1 / 2) * z s ^ 2 + (1 / 2) * wfn s ^ 2 := by
      simp only [Vpos, sq]
    rw [hVpos_sq]
    exact sqrt_morenoOsorio_deriv_bound (z s) hK₁ hK₂ hhs_pos
  have hint_eq := hsV_ac.integral_deriv_eq_sub
  have hint_le : ∫ s in a..b, deriv (fun u ↦ Real.sqrt (V u)) s ≤
      ∫ _ in a..b, -(superTwistingRate K₁ K₂ / 2) :=
    intervalIntegral.integral_mono_ae_restrict hab hsV_ac.intervalIntegrable_deriv
      intervalIntegrable_const hae_bound
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
  linarith

private theorem sqrt_morenoOsorio_sub_le_of_ne_zero_Icc {K₁ K₂ t₀ a b : ℝ} {h z : ℝ → ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hsol : IsSuperTwistingSolFrom K₁ K₂ t₀ h z)
    (ht₀a : t₀ ≤ a) (hab : a ≤ b) (hne : ∀ s ∈ Set.Icc a b, h s ≠ 0) :
    Real.sqrt (morenoOsorioLyapunov K₁ K₂ (h b) (z b)) -
      Real.sqrt (morenoOsorioLyapunov K₁ K₂ (h a) (z a)) ≤
        -(superTwistingRate K₁ K₂ / 2) * (b - a) := by
  have hcont_Icc : ContinuousOn h (Set.Icc a b) :=
    hsol.continuousOn_fst.mono fun s hs ↦ ht₀a.trans hs.1
  rcases lt_or_gt_of_ne (hne a ⟨le_rfl, hab⟩) with hneg_a | hpos_a
  · have hneg_all : ∀ s ∈ Set.Icc a b, h s < 0 := fun s hs ↦ by
      rcases lt_or_gt_of_ne (hne s hs) with hlt | hgt
      · exact hlt
      · have h0 : (0 : ℝ) ∈ Set.Icc (h a) (h s) := ⟨hneg_a.le, hgt.le⟩
        obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hs.1
          (hcont_Icc.mono (Set.Icc_subset_Icc_right hs.2)) h0
        exact False.elim (hne c ⟨hc.1, hc.2.trans hs.2⟩ hfc)
    have hpos_neg : ∀ s ∈ Set.Icc a b, 0 < -h s := fun s hs ↦ neg_pos.mpr (hneg_all s hs)
    have hbound := sqrt_morenoOsorio_sub_le_of_pos hK₁ hK₂ hsol.neg ht₀a hab hpos_neg
    simpa only [morenoOsorioLyapunov_neg] using hbound
  · have hpos_all : ∀ s ∈ Set.Icc a b, 0 < h s := fun s hs ↦ by
      rcases lt_or_gt_of_ne (hne s hs) with hlt | hgt
      · have h0 : (0 : ℝ) ∈ Set.Icc (h s) (h a) := ⟨hlt.le, hpos_a.le⟩
        obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hs.1
          (hcont_Icc.mono (Set.Icc_subset_Icc_right hs.2)) h0
        exact False.elim (hne c ⟨hc.1, hc.2.trans hs.2⟩ hfc)
      · exact hgt
    exact sqrt_morenoOsorio_sub_le_of_pos hK₁ hK₂ hsol ht₀a hab hpos_all

private theorem continuous_morenoOsorio_clamped {K₁ K₂ t₀ : ℝ} {h z : ℝ → ℝ}
    (hsol : IsSuperTwistingSolFrom K₁ K₂ t₀ h z) :
    Continuous (fun s ↦ morenoOsorioLyapunov K₁ K₂ (h (max s t₀)) (z (max s t₀))) := by
  have hclamp : ContinuousOn (fun s ↦ (h s, z s)) (Set.Ici t₀) :=
    hsol.continuousOn_fst.prodMk hsol.continuousOn_snd
  have hp : Continuous (fun s ↦ (h (max s t₀), z (max s t₀))) :=
    hclamp.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s t₀
  exact (continuous_morenoOsorioLyapunov K₁ K₂).comp hp

private theorem sqrt_morenoOsorio_sub_le_of_ne_zero_Ioo {K₁ K₂ t₀ a b : ℝ} {h z : ℝ → ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hsol : IsSuperTwistingSolFrom K₁ K₂ t₀ h z)
    (ht₀a : t₀ ≤ a) (hab : a ≤ b) (hne : ∀ s ∈ Set.Ioo a b, h s ≠ 0) :
    Real.sqrt (morenoOsorioLyapunov K₁ K₂ (h b) (z b)) -
      Real.sqrt (morenoOsorioLyapunov K₁ K₂ (h a) (z a)) ≤
        -(superTwistingRate K₁ K₂ / 2) * (b - a) := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  let Vc : ℝ → ℝ := fun s ↦ morenoOsorioLyapunov K₁ K₂ (h (max s t₀)) (z (max s t₀))
  have hVc_cont : Continuous (fun s ↦ Real.sqrt (Vc s)) :=
    Real.continuous_sqrt.comp (continuous_morenoOsorio_clamped hsol)
  have hlim_lhs : Tendsto (fun ε : ℝ ↦ Real.sqrt (Vc (b - ε)) - Real.sqrt (Vc (a + ε)))
      (𝓝[>] 0) (𝓝 (Real.sqrt (Vc b) - Real.sqrt (Vc a))) := by
    have hb_cont : Continuous (fun ε : ℝ ↦ Real.sqrt (Vc (b - ε))) :=
      hVc_cont.comp (continuous_const.sub continuous_id)
    have ha_cont : Continuous (fun ε : ℝ ↦ Real.sqrt (Vc (a + ε))) :=
      hVc_cont.comp (continuous_const.add continuous_id)
    have hb : Tendsto (fun ε : ℝ ↦ Real.sqrt (Vc (b - ε))) (𝓝 0) (𝓝 (Real.sqrt (Vc b))) := by
      simpa using hb_cont.tendsto (0 : ℝ)
    have ha : Tendsto (fun ε : ℝ ↦ Real.sqrt (Vc (a + ε))) (𝓝 0) (𝓝 (Real.sqrt (Vc a))) := by
      simpa using ha_cont.tendsto (0 : ℝ)
    exact (hb.sub ha).mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ -(superTwistingRate K₁ K₂ / 2) * ((b - ε) - (a + ε)))
      (𝓝[>] 0) (𝓝 (-(superTwistingRate K₁ K₂ / 2) * (b - a))) := by
    have hc : Continuous (fun ε : ℝ ↦ -(superTwistingRate K₁ K₂ / 2) * ((b - ε) - (a + ε))) :=
      continuous_const.mul ((continuous_const.sub continuous_id).sub
        (continuous_const.add continuous_id))
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      Real.sqrt (Vc (b - ε)) - Real.sqrt (Vc (a + ε)) ≤
        -(superTwistingRate K₁ K₂ / 2) * ((b - ε) - (a + ε)) := by
    have hpos_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := eventually_mem_nhdsWithin
    have hlt_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < (b - a) / 2 :=
      (Iio_mem_nhds (by linarith : (0 : ℝ) < (b - a) / 2)) |> mem_nhdsWithin_of_mem_nhds
    filter_upwards [hpos_ev, hlt_ev] with ε hε_pos hε_lt
    have haε : t₀ ≤ a + ε := by linarith
    have hbε : t₀ ≤ b - ε := by linarith
    have habε : a + ε ≤ b - ε := by linarith
    have hne_sub : ∀ s ∈ Set.Icc (a + ε) (b - ε), h s ≠ 0 := fun s hs ↦
      hne s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hstep := sqrt_morenoOsorio_sub_le_of_ne_zero_Icc hK₁ hK₂ hsol haε habε hne_sub
    simpa only [Vc, max_eq_left haε, max_eq_left hbε] using hstep
  have hres := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev
  simpa only [Vc, max_eq_left ht₀a, max_eq_left (ht₀a.trans hab)] using hres

private theorem finite_zeros_of_pos_lyapunov {K₁ K₂ t₀ a b : ℝ} {h z : ℝ → ℝ}
    (hsol : IsSuperTwistingSolFrom K₁ K₂ t₀ h z) (ht₀a : t₀ ≤ a)
    (hV : ∀ s ∈ Set.Icc a b, 0 < morenoOsorioLyapunov K₁ K₂ (h s) (z s)) :
    {s ∈ Set.Icc a b | h s = 0}.Finite := by
  set Z : Set ℝ := {s ∈ Set.Icc a b | h s = 0}
  let hc : ℝ → ℝ := fun s ↦ h (max s t₀)
  have hhc_cont : Continuous hc :=
    hsol.continuousOn_fst.comp_continuous (continuous_id.max continuous_const)
      fun s ↦ le_max_right s t₀
  have hZ_eq : Z = Set.Icc a b ∩ hc ⁻¹' {0} := by
    ext s
    simp only [Z, Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage, Set.mem_singleton_iff, hc]
    refine ⟨fun ⟨hs, h0⟩ ↦ ⟨hs, by rw [max_eq_left (ht₀a.trans hs.1), h0]⟩,
      fun ⟨hs, h0⟩ ↦ ⟨hs, by rwa [max_eq_left (ht₀a.trans hs.1)] at h0⟩⟩
  have hZ_compact : IsCompact Z :=
    hZ_eq ▸ isCompact_Icc.inter_right (isClosed_singleton.preimage hhc_cont)
  by_contra hZ_inf
  obtain ⟨τ, hτZ, hneBot⟩ := exists_nhds_ne_inf_principal_neBot hZ_compact hZ_inf
  have hτ_t₀ : t₀ ≤ τ := ht₀a.trans hτZ.1.1
  have hzτ_pos : 0 < z τ ^ 2 := by
    have hv := hV τ hτZ.1
    rwa [hτZ.2, morenoOsorioLyapunov_zero_left] at hv
  have hzτ_ne : z τ ≠ 0 := fun hz0 ↦ by simp [hz0] at hzτ_pos
  have hderiv : HasDerivWithinAt h (z τ) (Set.Ici t₀) τ := by
    simpa [hτZ.2] using hsol.hasDerivWithinAt_fst hτ_t₀
  have hev_ne : ∀ᶠ y in 𝓝[Set.Ici t₀ \ {τ}] τ, h y ≠ 0 := hderiv.eventually_ne hzτ_ne
  have hle_filter : 𝓝[≠] τ ⊓ 𝓟 Z ≤ 𝓝[Set.Ici t₀ \ {τ}] τ := by
    rw [nhdsWithin, nhdsWithin, inf_assoc]
    refine inf_le_inf_left _ ?_
    rw [Filter.inf_principal, principal_mono]
    exact fun y ⟨hy_ne, hyZ⟩ ↦ ⟨ht₀a.trans hyZ.1.1, hy_ne⟩
  have hev_ne' : ∀ᶠ y in 𝓝[≠] τ ⊓ 𝓟 Z, h y ≠ 0 := hev_ne.filter_mono hle_filter
  have hev_eq' : ∀ᶠ y in 𝓝[≠] τ ⊓ 𝓟 Z, h y = 0 :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hyZ ↦ hyZ.2)
  have hfalse : ∀ᶠ _ in 𝓝[≠] τ ⊓ 𝓟 Z, False :=
    (hev_ne'.and hev_eq').mp (Eventually.of_forall fun _ ⟨h1, h2⟩ ↦ h1 h2)
  exact hneBot.ne (eventually_false_iff_eq_bot.mp hfalse)

private theorem sqrt_morenoOsorio_sub_le_of_pos_lyapunov_aux {K₁ K₂ t₀ : ℝ} {h z : ℝ → ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hsol : IsSuperTwistingSolFrom K₁ K₂ t₀ h z) :
    ∀ (n : ℕ) {a b : ℝ}, t₀ ≤ a → a ≤ b →
      ∀ (hfin : {s ∈ Set.Ioo a b | h s = 0}.Finite),
      hfin.toFinset.card ≤ n →
      Real.sqrt (morenoOsorioLyapunov K₁ K₂ (h b) (z b)) -
        Real.sqrt (morenoOsorioLyapunov K₁ K₂ (h a) (z a)) ≤
          -(superTwistingRate K₁ K₂ / 2) * (b - a)
  | 0, a, b, ht₀a, hab, hfin, hcard => by
      have hempty : hfin.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      refine sqrt_morenoOsorio_sub_le_of_ne_zero_Ioo hK₁ hK₂ hsol ht₀a hab fun s hs h0 ↦ ?_
      have hmem : s ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hs, h0⟩
      rw [hempty] at hmem; exact Finset.notMem_empty s hmem
  | n + 1, a, b, ht₀a, hab, hfin, hcard => by
      by_cases hne_all : ∀ s ∈ Set.Ioo a b, h s ≠ 0
      · exact sqrt_morenoOsorio_sub_le_of_ne_zero_Ioo hK₁ hK₂ hsol ht₀a hab hne_all
      · push Not at hne_all
        obtain ⟨c, hc_ioo, hc0⟩ := hne_all
        have hc_mem : c ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hc_ioo, hc0⟩
        have hfin1 : {s ∈ Set.Ioo a c | h s = 0}.Finite :=
          hfin.subset fun s hs ↦ ⟨⟨hs.1.1, hs.1.2.trans hc_ioo.2⟩, hs.2⟩
        have hfin2 : {s ∈ Set.Ioo c b | h s = 0}.Finite :=
          hfin.subset fun s hs ↦ ⟨⟨hc_ioo.1.trans hs.1.1, hs.1.2⟩, hs.2⟩
        have hs1 : hfin1.toFinset ⊂ hfin.toFinset := Finset.ssubset_iff_subset_ne.mpr
          ⟨fun s hs ↦ by
            rw [Set.Finite.mem_toFinset] at hs ⊢; exact ⟨⟨hs.1.1, hs.1.2.trans hc_ioo.2⟩, hs.2⟩,
            fun heq ↦ (hfin1.mem_toFinset.mp (heq ▸ hc_mem)).1.2.false⟩
        have hs2 : hfin2.toFinset ⊂ hfin.toFinset := Finset.ssubset_iff_subset_ne.mpr
          ⟨fun s hs ↦ by
            rw [Set.Finite.mem_toFinset] at hs ⊢; exact ⟨⟨hc_ioo.1.trans hs.1.1, hs.1.2⟩, hs.2⟩,
            fun heq ↦ (hfin2.mem_toFinset.mp (heq ▸ hc_mem)).1.1.false⟩
        have hb1 := sqrt_morenoOsorio_sub_le_of_pos_lyapunov_aux hK₁ hK₂ hsol n ht₀a hc_ioo.1.le
          hfin1 (Nat.le_of_lt_succ ((Finset.card_lt_card hs1).trans_le hcard))
        have hb2 := sqrt_morenoOsorio_sub_le_of_pos_lyapunov_aux hK₁ hK₂ hsol n
          (ht₀a.trans hc_ioo.1.le) hc_ioo.2.le hfin2
          (Nat.le_of_lt_succ ((Finset.card_lt_card hs2).trans_le hcard))
        linarith

private theorem sqrt_morenoOsorio_sub_le_of_pos_lyapunov {K₁ K₂ t₀ a b : ℝ} {h z : ℝ → ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hsol : IsSuperTwistingSolFrom K₁ K₂ t₀ h z)
    (ht₀a : t₀ ≤ a) (hab : a ≤ b)
    (hV : ∀ s ∈ Set.Icc a b, 0 < morenoOsorioLyapunov K₁ K₂ (h s) (z s)) :
    Real.sqrt (morenoOsorioLyapunov K₁ K₂ (h b) (z b)) -
      Real.sqrt (morenoOsorioLyapunov K₁ K₂ (h a) (z a)) ≤
        -(superTwistingRate K₁ K₂ / 2) * (b - a) := by
  have hfin_ioo : {s ∈ Set.Ioo a b | h s = 0}.Finite :=
    (finite_zeros_of_pos_lyapunov hsol ht₀a hV).subset fun s hs ↦ ⟨⟨hs.1.1.le, hs.1.2.le⟩, hs.2⟩
  exact sqrt_morenoOsorio_sub_le_of_pos_lyapunov_aux hK₁ hK₂ hsol
    hfin_ioo.toFinset.card ht₀a hab hfin_ioo le_rfl

private theorem morenoOsorioLyapunov_eq_zero_of_ge_zero {K₁ K₂ t₀ t₁ t₂ : ℝ} {h z : ℝ → ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hsol : IsSuperTwistingSolFrom K₁ K₂ t₀ h z)
    (ht₁ : t₀ ≤ t₁) (hV₁ : morenoOsorioLyapunov K₁ K₂ (h t₁) (z t₁) = 0) (ht₂ : t₁ ≤ t₂) :
    morenoOsorioLyapunov K₁ K₂ (h t₂) (z t₂) = 0 := by
  let V : ℝ → ℝ := fun s ↦ morenoOsorioLyapunov K₁ K₂ (h s) (z s)
  have hV₂_nonneg : 0 ≤ V t₂ := morenoOsorioLyapunov_nonneg hK₂.le
  by_contra hV₂_ne
  have hV₂_pos : 0 < V t₂ := lt_of_le_of_ne hV₂_nonneg (Ne.symm hV₂_ne)
  let Vc : ℝ → ℝ := fun s ↦ morenoOsorioLyapunov K₁ K₂ (h (max s t₀)) (z (max s t₀))
  have hVc_cont : Continuous Vc := continuous_morenoOsorio_clamped hsol
  let S : Set ℝ := {s ∈ Set.Icc t₁ t₂ | V s = 0}
  have hS_eq : S = Set.Icc t₁ t₂ ∩ Vc ⁻¹' {0} := by
    ext s; simp only [S, V, Vc, Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨hs, h0⟩ ↦ ⟨hs, by rw [max_eq_left (ht₁.trans hs.1), h0]⟩,
      fun ⟨hs, h0⟩ ↦ ⟨hs, by rwa [max_eq_left (ht₁.trans hs.1)] at h0⟩⟩
  have hS_closed : IsClosed S := hS_eq ▸ isClosed_Icc.inter (isClosed_singleton.preimage hVc_cont)
  have hS_bdd : BddAbove S := ⟨t₂, fun s hs ↦ hs.1.2⟩
  set s₀ : ℝ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem ⟨t₁, ⟨le_rfl, ht₂⟩, hV₁⟩ hS_bdd
  have hs₀_lt : s₀ < t₂ := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ (heq ▸ hV₂_pos).ne' hs₀_mem.2
  have hpos_ioc : ∀ s ∈ Set.Ioc s₀ t₂, 0 < V s := fun s hs ↦
    lt_of_le_of_ne (morenoOsorioLyapunov_nonneg hK₂.le) fun h0 ↦
      hs.1.not_ge (le_csSup hS_bdd ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2⟩, h0.symm⟩)
  have hγ_pos : 0 < superTwistingRate K₁ K₂ := superTwistingRate_pos hK₁ hK₂
  have hlim : Tendsto (fun ε : ℝ ↦ Real.sqrt (Vc (s₀ + ε))) (𝓝[>] 0) (𝓝 0) := by
    have hcont_s : Continuous (fun ε : ℝ ↦ Real.sqrt (Vc (s₀ + ε))) :=
      Real.continuous_sqrt.comp (hVc_cont.comp (continuous_const.add continuous_id))
    convert (hcont_s.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simp [Vc, max_eq_left (ht₁.trans hs₀_mem.1.1), V, hs₀_mem.2]
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, Real.sqrt (V t₂) ≤ Real.sqrt (Vc (s₀ + ε)) := by
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hs₀_lt))] with ε hε_pos hε_lt
    rw [Set.mem_Ioi] at hε_pos; rw [Set.mem_Iio] at hε_lt
    have hs₀ε_t₀ : t₀ ≤ s₀ + ε := by linarith [hs₀_mem.1.1]
    have hstep := sqrt_morenoOsorio_sub_le_of_pos_lyapunov hK₁ hK₂ hsol hs₀ε_t₀ (by linarith)
      fun s hs ↦ hpos_ioc s ⟨by linarith [hs.1], hs.2⟩
    have hnonpos : -(superTwistingRate K₁ K₂ / 2) * (t₂ - (s₀ + ε)) ≤ 0 := by nlinarith
    simpa only [Vc, max_eq_left hs₀ε_t₀] using (by linarith : Real.sqrt (V t₂) ≤ Real.sqrt (V _))
  exact (not_lt_of_ge (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev))
    (Real.sqrt_pos.mpr hV₂_pos)

/-- Global finite-time envelope decay of the Moreno–Osorio Lyapunov square root along any
Super-Twisting trajectory (`0 < K₁`, `0 < K₂`): for every `t₀ ≤ a ≤ b`,
$\sqrt{V(b)} \le \max\bigl(\sqrt{V(a)} - \frac{\gamma}{2}(b - a),\, 0\bigr)$. -/
theorem IsSuperTwistingSolFrom.sqrt_morenoOsorioLyapunov_le {K₁ K₂ t₀ a b : ℝ} {h z : ℝ → ℝ}
    (hsol : IsSuperTwistingSolFrom K₁ K₂ t₀ h z) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (ht₀a : t₀ ≤ a) (hab : a ≤ b) :
    Real.sqrt (morenoOsorioLyapunov K₁ K₂ (h b) (z b)) ≤
      max (Real.sqrt (morenoOsorioLyapunov K₁ K₂ (h a) (z a)) -
        (superTwistingRate K₁ K₂ / 2) * (b - a)) 0 := by
  by_cases hall : ∀ s ∈ Set.Icc a b, 0 < morenoOsorioLyapunov K₁ K₂ (h s) (z s)
  · have hstep := sqrt_morenoOsorio_sub_le_of_pos_lyapunov hK₁ hK₂ hsol ht₀a hab hall
    exact le_trans (by linarith) (le_max_left _ _)
  · push Not at hall
    obtain ⟨s, hs_mem, hs_le⟩ := hall
    have hb_zero := morenoOsorioLyapunov_eq_zero_of_ge_zero hK₁ hK₂ hsol (ht₀a.trans hs_mem.1)
      (le_antisymm hs_le (morenoOsorioLyapunov_nonneg hK₂.le)) hs_mem.2
    rw [hb_zero, Real.sqrt_zero]; exact le_max_right _ _

/-- **Unconditional finite-time convergence of the Super-Twisting Algorithm.**
For every `0 < K₁`, `0 < K₂`, and forward Filippov trajectory
`IsSuperTwistingSolFrom K₁ K₂ t₀ h z`, both states `h t` and `z t` as well as the continuous
control signal `superTwistingControl K₁ (h t) (z t)` vanish identically for all
`t ≥ t₀ + 2 * Real.sqrt (morenoOsorioLyapunov K₁ K₂ (h t₀) (z t₀)) / superTwistingRate K₁ K₂`. -/
theorem superTwisting_eq_zero_of_ge {K₁ K₂ t₀ t : ℝ} {h z : ℝ → ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hsol : IsSuperTwistingSolFrom K₁ K₂ t₀ h z)
    (ht : t₀ + 2 * Real.sqrt (morenoOsorioLyapunov K₁ K₂ (h t₀) (z t₀)) /
      superTwistingRate K₁ K₂ ≤ t) :
    h t = 0 ∧ z t = 0 ∧ superTwistingControl K₁ (h t) (z t) = 0 := by
  have hγ : 0 < superTwistingRate K₁ K₂ := superTwistingRate_pos hK₁ hK₂
  have ht₀t : t₀ ≤ t := by
    linarith [div_nonneg (mul_nonneg zero_le_two
      (Real.sqrt_nonneg (morenoOsorioLyapunov K₁ K₂ (h t₀) (z t₀)))) hγ.le]
  have henv := hsol.sqrt_morenoOsorioLyapunov_le hK₁ hK₂ le_rfl ht₀t
  have hlin : Real.sqrt (morenoOsorioLyapunov K₁ K₂ (h t₀) (z t₀)) -
      (superTwistingRate K₁ K₂ / 2) * (t - t₀) ≤ 0 := by
    have h2 := (div_le_iff₀ hγ).mp (by linarith :
      2 * Real.sqrt (morenoOsorioLyapunov K₁ K₂ (h t₀) (z t₀)) / superTwistingRate K₁ K₂ ≤ t - t₀)
    linarith
  rw [max_eq_right hlin] at henv
  have hVt_nonneg : 0 ≤ morenoOsorioLyapunov K₁ K₂ (h t) (z t) :=
    morenoOsorioLyapunov_nonneg hK₂.le
  have hVt_zero : morenoOsorioLyapunov K₁ K₂ (h t) (z t) = 0 := by
    by_contra hne
    exact (not_lt_of_ge henv) (Real.sqrt_pos.mpr (lt_of_le_of_ne hVt_nonneg (Ne.symm hne)))
  obtain ⟨hh0, hz0⟩ := (morenoOsorioLyapunov_eq_zero_iff hK₂).mp hVt_zero
  exact ⟨hh0, hz0, by simp [hh0, hz0]⟩

/-- After the finite-time reaching bound (at any strict interior time `t > t₀` at or past the
reaching horizon), `h` is classically differentiable with `HasDerivAt h 0 t` and `deriv h t = 0`. -/
theorem superTwisting_hasDerivAt_zero_of_gt {K₁ K₂ t₀ t : ℝ} {h z : ℝ → ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hsol : IsSuperTwistingSolFrom K₁ K₂ t₀ h z) (ht₀ : t₀ < t)
    (ht : t₀ + 2 * Real.sqrt (morenoOsorioLyapunov K₁ K₂ (h t₀) (z t₀)) /
      superTwistingRate K₁ K₂ ≤ t) :
    HasDerivAt h 0 t ∧ deriv h t = 0 := by
  obtain ⟨_, _, hu0⟩ := superTwisting_eq_zero_of_ge hK₁ hK₂ hsol ht
  have hd : HasDerivAt h 0 t := hu0 ▸ hsol.hasDerivAt_fst ht₀
  exact ⟨hd, hd.deriv⟩

/-- Finite-time convergence specialization under the classical high-gain condition
`0 < K₂` and `2 * Real.sqrt K₂ < K₁`, with explicit reaching-time bound
`t₀ + 2 * (2 * K₂ + K₁ ^ 2) * Real.sqrt (V t₀) / (K₁ * K₂ * Real.sqrt (2 * K₂))`. -/
theorem superTwisting_eq_zero_of_two_mul_sqrt_lt {K₁ K₂ t₀ t : ℝ} {h z : ℝ → ℝ}
    (hK₂ : 0 < K₂) (hK₁ : 2 * Real.sqrt K₂ < K₁) (hsol : IsSuperTwistingSolFrom K₁ K₂ t₀ h z)
    (ht : t₀ + 2 * (2 * K₂ + K₁ ^ 2) *
      Real.sqrt (morenoOsorioLyapunov K₁ K₂ (h t₀) (z t₀)) /
        (K₁ * K₂ * Real.sqrt (2 * K₂)) ≤ t) :
    h t = 0 ∧ z t = 0 ∧ superTwistingControl K₁ (h t) (z t) = 0 := by
  have hsK₂ : 0 < Real.sqrt K₂ := Real.sqrt_pos.mpr hK₂
  apply superTwisting_eq_zero_of_ge (by linarith) hK₂ hsol
  rw [superTwistingRate_of_sqrt_le hK₂ (by linarith), div_div_eq_mul_div]
  linarith [show 2 * Real.sqrt (morenoOsorioLyapunov K₁ K₂ (h t₀) (z t₀)) * (2 * K₂ + K₁ ^ 2) /
      (K₁ * K₂ * Real.sqrt (2 * K₂)) =
    2 * (2 * K₂ + K₁ ^ 2) * Real.sqrt (morenoOsorioLyapunov K₁ K₂ (h t₀) (z t₀)) /
      (K₁ * K₂ * Real.sqrt (2 * K₂)) by ring]

/-- Finite-time convergence specialization under Levant's practical gain tuning
`K₁ = (3 / 2) * Real.sqrt K₂` (`0 < K₂`), with explicit reaching-time bound
`t₀ + 17 * Real.sqrt (V t₀) / (3 * Real.sqrt 2 * K₂)`. -/
theorem superTwisting_eq_zero_three_halves_mul_sqrt {K₂ t₀ t : ℝ} {h z : ℝ → ℝ}
    (hK₂ : 0 < K₂) (hsol : IsSuperTwistingSolFrom ((3 / 2) * Real.sqrt K₂) K₂ t₀ h z)
    (ht : t₀ + 17 * Real.sqrt
      (morenoOsorioLyapunov ((3 / 2) * Real.sqrt K₂) K₂ (h t₀) (z t₀)) /
        (3 * Real.sqrt 2 * K₂) ≤ t) :
    h t = 0 ∧ z t = 0 ∧ superTwistingControl ((3 / 2) * Real.sqrt K₂) (h t) (z t) = 0 := by
  have hsK₂ : 0 < Real.sqrt K₂ := Real.sqrt_pos.mpr hK₂
  apply superTwisting_eq_zero_of_ge (by positivity) hK₂ hsol
  rw [superTwistingRate_three_halves_mul_sqrt hK₂]
  have hs2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hRewrite : 2 * Real.sqrt
      (morenoOsorioLyapunov ((3 / 2) * Real.sqrt K₂) K₂ (h t₀) (z t₀)) /
        ((6 * Real.sqrt 2 / 17) * K₂) =
      17 * Real.sqrt
        (morenoOsorioLyapunov ((3 / 2) * Real.sqrt K₂) K₂ (h t₀) (z t₀)) /
          (3 * Real.sqrt 2 * K₂) := by field_simp [hK₂.ne', hs2]; ring
  linarith

end FiniteTimeConvergence

/-! ### 4. Nontrivial Witnesses and Gain-Positivity Sharpness -/

section Witnesses

/-- **Nontrivial finite-time-convergent Super-Twisting trajectory witness.**
For `K₁ = 3` and `K₂ = 1`, the parabolic trajectory `h(t) = (max (1 - t) 0) ^ 2` and ramp
integral state `z(t) = max (1 - t) 0` form a forward Filippov solution on `[0, ∞)` starting from
`(h 0, z 0) = (1, 1) ≠ (0, 0)` and reaching `(0, 0)` identically at `t = 1`. -/
theorem exists_nontrivial_superTwistingSol :
    ∃ h z : ℝ → ℝ, IsSuperTwistingSolFrom 3 1 0 h z ∧
      h 0 = 1 ∧ z 0 = 1 ∧ (h 0, z 0) ≠ (0, 0) ∧ ∀ t ≥ 1, h t = 0 ∧ z t = 0 := by
  let z : ℝ → ℝ := fun t ↦ max (1 - t) 0
  let h : ℝ → ℝ := fun t ↦ z t ^ 2
  have hz_lip : LipschitzWith 1 z :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [z, Real.dist_eq, one_mul, sub_sub_sub_cancel_left, abs_sub_comm] using
        abs_max_sub_max_le_abs (1 - x) (1 - y) 0
  have hz_ac : ∀ a b : ℝ, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval z a b :=
    fun _ _ _ _ ↦ hz_lip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hh_ac : ∀ a b : ℝ, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval h a b :=
    fun a b ha hab ↦ by
      simpa only [h, sq] using (hz_ac a b ha hab).fun_mul (hz_ac a b ha hab)
  have hae_ne1 : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)), t ≠ 1 :=
    ae_restrict_of_ae (by simp [ae_iff])
  refine ⟨h, z, ⟨hh_ac, hz_ac, ?_, ?_⟩, by simp [h, z], by simp [z], by simp [h, z], fun t ht ↦ ?_⟩
  · filter_upwards [hae_ne1] with t ht_ne1
    rcases lt_or_gt_of_ne ht_ne1 with ht_lt1 | ht_gt1
    · have h1mt : 0 < 1 - t := sub_pos.mpr ht_lt1
      have hev : h =ᶠ[𝓝 t] fun s ↦ (1 - s) * (1 - s) := by
        filter_upwards [Iio_mem_nhds ht_lt1] with s hs
        simp [h, z, sq, max_eq_left (sub_pos.mpr hs).le]
      have hd : HasDerivAt h (-2 * (1 - t)) t := by
        have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) t :=
          (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        exact ((hd1.fun_mul hd1).congr_deriv (by ring)).congr_of_eventuallyEq hev
      have hht_pos : 0 < h t := by
        simp only [h, z, max_eq_left h1mt.le]
        exact sq_pos_of_pos h1mt
      rw [hd.deriv, superTwistingControl_def, ODE.scalarSgn_of_pos hht_pos, abs_of_pos hht_pos]
      simp only [h, z, max_eq_left h1mt.le, Real.sqrt_sq h1mt.le]
      ring
    · have hev : h =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht_gt1] with s hs
        simp [h, z, max_eq_right (sub_nonpos.mpr hs.le)]
      have hd : HasDerivAt h 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
      have hz0 : z t = 0 := max_eq_right (sub_nonpos.mpr ht_gt1.le)
      have hh0 : h t = 0 := by simp [h, hz0]
      rw [hd.deriv, hh0, hz0, superTwistingControl_zero_left]
  · filter_upwards [hae_ne1] with t ht_ne1
    rcases lt_or_gt_of_ne ht_ne1 with ht_lt1 | ht_gt1
    · have h1mt : 0 < 1 - t := sub_pos.mpr ht_lt1
      have hev : z =ᶠ[𝓝 t] fun s ↦ 1 - s := by
        filter_upwards [Iio_mem_nhds ht_lt1] with s hs
        simp [z, max_eq_left (sub_pos.mpr hs).le]
      have hd : HasDerivAt z (-1) t := by
        have hd0 : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) t :=
          (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        exact (hd0.congr_deriv (by ring)).congr_of_eventuallyEq hev
      have hht_pos : 0 < h t := by
        simp only [h, z, max_eq_left h1mt.le]
        exact sq_pos_of_pos h1mt
      rw [hd.deriv, ODE.setValuedSgn_of_pos hht_pos]
      exact ⟨1, rfl, by ring⟩
    · have hev : z =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht_gt1] with s hs
        simp [z, max_eq_right (sub_nonpos.mpr hs.le)]
      have hd : HasDerivAt z 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
      have hh0 : h t = 0 := by simp [h, z, max_eq_right (sub_nonpos.mpr ht_gt1.le)]
      rw [hd.deriv, hh0, ODE.setValuedSgn_zero]
      exact ⟨0, ⟨by norm_num, by norm_num⟩, by ring⟩
  · have hz0 : z t = 0 := max_eq_right (by linarith)
    exact ⟨by simp [h, hz0], hz0⟩

/-- Non-tautology witness: for `K₁ = 3` and `K₂ = 1`, the constant pair `(1, 1)` violates
`IsSuperTwistingSolFrom 3 1 0`. -/
theorem exists_not_isSuperTwistingSolFrom :
    ∃ h z : ℝ → ℝ, ¬ IsSuperTwistingSolFrom 3 1 0 h z := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun hsol ↦ ?_⟩
  have hd := (hsol.hasDerivAt_fst zero_lt_one).deriv
  rw [deriv_const, superTwistingControl_def, ODE.scalarSgn_of_pos zero_lt_one] at hd
  norm_num at hd

/-- **Sharpness counterexample for `0 < K₂`.**
When `K₂ = 0` and `K₁ = 1`, the constant pair `(h, z) = (1, 1)` satisfies
`IsSuperTwistingSolFrom 1 0 0 h z`, yet `h t = 1 ≠ 0` for all `t ≥ 0`. -/
theorem exists_superTwisting_no_convergence_of_zero_K₂ :
    ∃ h z : ℝ → ℝ, IsSuperTwistingSolFrom 1 0 0 h z ∧ ∀ t ≥ 0, h t ≠ 0 := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, ⟨?_, ?_, ?_, ?_⟩, fun _ _ ↦ one_ne_zero⟩
  · exact fun _ _ _ _ ↦ (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  · exact fun _ _ _ _ ↦ (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  · refine Eventually.of_forall fun t ↦ ?_
    rw [deriv_const, superTwistingControl_def, ODE.scalarSgn_of_pos zero_lt_one]; simp
  · refine Eventually.of_forall fun t ↦ ?_
    rw [deriv_const, ODE.setValuedSgn_of_pos zero_lt_one]; exact ⟨1, rfl, by ring⟩

end Witnesses

end SlidingMode
