module

public import PaperLib.Analysis.ODE.ControlBarrier

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lambert-$W$ Rational-Saturating Comparison and Class-$\mathcal{KL}$ Trajectory Bounds

Reusable nonlinear comparison and Lyapunov stability infrastructure for autonomous ordinary
differential equations $\dot{x} = v(x)$ on real normed spaces, developing the Lambert-$W$
rational-saturating pair $(\Phi_\mu, \Psi_\mu)$, Dini differential comparison under rational and
saturated-min dissipation, and explicit class-$\mathcal{KL}$ trajectory bounds:

1. **Lambert-$W$ rational-saturating comparison functions (`ODE.lambertPhi`, `ODE.lambertPsi`)**:
   the scaled exponential map `lambertPhi μ w = w * Real.exp (μ * w)` and its nonnegative inverse
   `lambertPsi μ z` (solving $\Psi_\mu(z) e^{\mu \Psi_\mu(z)} = z$ on $[0, \infty)$ for
   $\mu \ge 0$ and vanishing for $z < 0$), together with nonnegativity, positivity, contraction
   `lambertPsi_le_self`, global `1`-Lipschitz continuity on `[0, ∞)` (`lipschitzOnWith_lambertPsi`),
   continuity, class-$\mathcal{K}_\infty$ membership, inverse-function derivatives
   `hasDerivAt_lambertPhi` and `hasDerivAt_lambertPsi`, and the rational-saturating
   class-$\mathcal{KL}$ family `isClassKL_rationalSaturating` for
   `(r, t) ↦ lambertPsi μ (lambertPhi μ r * Real.exp (-lam * t))`.
2. **Differential inequality comparison and class-$\mathcal{KL}$ trajectory theorems**:
   - `ODE.le_lambertPsi_of_deriv_rational_le` and `ODE.le_lambertPsi_of_deriv_rational_le_Ici`:
     comparison for $(1 + \mu V(t)) D_+ V(t) + \lambda V(t) \le 0$ via Zygmund–Scheeffer–Dini
     antitonicity (`Real.antitoneOn_of_lowerRightDini_nonpos_off_countable`) of
     $t \mapsto V(t) \exp(\mu V(t) + \lambda t)$.
   - `ODE.le_lambertPsi_of_deriv_min_le_Ici`: algebraic bridge from saturated-min dissipation
     $D_+ V(t) \le -\min(a V(t), b)$ ($a, b > 0$) to rational comparison with $\mu = 1$ and
     $\lambda = \min(a, b)$.
   - `ODE.classKL_bound_of_rational_dissipation`, `ODE.classKL_bound_of_min_dissipation`, and
     their Fréchet-differentiable corollaries: explicit class-$\mathcal{KL}$ state-gauge bounds
     $N(x(t)) \le \beta(N(x_0), t)$ along `ODE.IsGlobalForwardODESol v Ω x₀ x`.
3. **Active exact-equality trajectory and hypothesis sharpness witnesses**:
   `ODE.rationalSaturating_witness_and_sharpness` exhibits an exact closed-form global forward
   solution of $\dot{x} = -x / (1 + x)$ on $(0, \infty)$ attaining equality in both the
   rational comparison inequality and class-$\mathcal{KL}$ trajectory bound, alongside
   counterexamples showing sharpness of `0 ≤ μ`, `0 < lam`, and `ContinuousOn V`.

## Main declarations

* `ODE.lambertPhi`, `ODE.lambertPhi_def`, `ODE.lambertPhi_zero`, `ODE.lambertPhi_nonneg`,
  `ODE.lambertPhi_pos`, `ODE.strictMonoOn_lambertPhi`, `ODE.monotoneOn_lambertPhi`,
  `ODE.continuousOn_lambertPhi`, `ODE.isClassKInf_lambertPhi`, `ODE.hasDerivAt_lambertPhi`.
* `ODE.lambertPsi`, `ODE.lambertPsi_def`, `ODE.lambertPsi_zero`, `ODE.lambertPsi_nonneg`,
  `ODE.lambertPsi_pos`, `ODE.lambertPhi_lambertPsi`, `ODE.lambertPsi_lambertPhi`,
  `ODE.lambertPsi_le_self`, `ODE.monotoneOn_lambertPsi`, `ODE.strictMonoOn_lambertPsi`,
  `ODE.lipschitzOnWith_lambertPsi`, `ODE.continuousOn_lambertPsi`,
  `ODE.isClassKInf_lambertPsi`, `ODE.tendsto_lambertPsi_zero`,
  `ODE.tendsto_lambertPsi_zero_within`, `ODE.tendsto_lambertPsi_zero_gt`,
  `ODE.hasDerivAt_lambertPsi`, `ODE.isClassKL_rationalSaturating`.
* `ODE.le_lambertPsi_of_deriv_rational_le`, `ODE.le_lambertPsi_of_deriv_rational_le_Ici`,
  `ODE.le_lambertPsi_of_deriv_min_le_Ici`, `ODE.classKL_bound_of_rational_dissipation`,
  `ODE.classKL_bound_of_min_dissipation`,
  `ODE.classKL_bound_of_rational_dissipation_hasFDerivAt`,
  `ODE.classKL_bound_of_min_dissipation_hasFDerivAt`.
* `ODE.rationalSaturating_witness_and_sharpness`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped NNReal

namespace ODE

/-! ## 1. Private Class-$\mathcal{K}_\infty$ Inverse Helpers -/

section ClassKInfInverse

private noncomputable def classKInfInvAux (α : ℝ → ℝ) (y : ℝ) : ℝ :=
  if 0 ≤ y then sSup {r ∈ Set.Ici (0 : ℝ) | α r ≤ y} else 0

private lemma bddAbove_classKInfInvAux_set {α : ℝ → ℝ} (hα : IsClassKInf α) (y : ℝ) :
    BddAbove {r ∈ Ici (0 : ℝ) | α r ≤ y} := by
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hα.tendsto_atTop.eventually_gt_atTop y)
  refine ⟨R, fun r hr ↦ by_contra fun hlt ↦ ?_⟩
  exact not_lt_of_ge hr.2 (hR r (not_le.mp hlt).le)

private lemma zero_mem_classKInfInvAux_set {α : ℝ → ℝ} (hα : IsClassKInf α) {y : ℝ} (hy : 0 ≤ y) :
    (0 : ℝ) ∈ {r ∈ Ici (0 : ℝ) | α r ≤ y} :=
  ⟨le_rfl, by rw [hα.isClassK.map_zero]; exact hy⟩

private lemma classKInfInvAux_nonneg {α : ℝ → ℝ} (hα : IsClassKInf α) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ classKInfInvAux α y := by
  rw [classKInfInvAux, ite_eq_left hy]
  exact le_csSup (bddAbove_classKInfInvAux_set hα y) (zero_mem_classKInfInvAux_set hα hy)

private lemma le_classKInfInvAux_of_le {α : ℝ → ℝ} (hα : IsClassKInf α) {r y : ℝ}
    (hr : 0 ≤ r) (hy : 0 ≤ y) (hle : α r ≤ y) : r ≤ classKInfInvAux α y := by
  rw [classKInfInvAux, ite_eq_left hy]
  exact le_csSup (bddAbove_classKInfInvAux_set hα y) ⟨hr, hle⟩

private lemma apply_classKInfInvAux_eq {α : ℝ → ℝ} (hα : IsClassKInf α) {y : ℝ} (hy : 0 ≤ y) :
    α (classKInfInvAux α y) = y := by
  let S : Set ℝ := {r ∈ Ici (0 : ℝ) | α r ≤ y}
  have hS_closed : IsClosed S :=
    hα.isClassK.continuousOn.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
  have hS_bdd : BddAbove S := bddAbove_classKInfInvAux_set hα y
  have hmem_sSup : sSup S ∈ S :=
    hS_closed.csSup_mem ⟨0, zero_mem_classKInfInvAux_set hα hy⟩ hS_bdd
  have hinv_eq : classKInfInvAux α y = sSup S := by
    rw [classKInfInvAux, ite_eq_left hy]
  have hmem : classKInfInvAux α y ∈ S := hinv_eq ▸ hmem_sSup
  refine le_antisymm hmem.2 (by_contra fun hlt ↦ ?_)
  have hlt' : α (classKInfInvAux α y) < y := not_le.mp hlt
  have htend : Tendsto α (𝓝[Ici 0] (classKInfInvAux α y)) (𝓝 (α (classKInfInvAux α y))) :=
    (hα.isClassK.continuousOn (classKInfInvAux α y) hmem.1).tendsto
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (htend (Iio_mem_nhds hlt'))
  let r₁ : ℝ := classKInfInvAux α y + δ / 2
  have hr₁_mem_Ici : r₁ ∈ Ici (0 : ℝ) := by
    change 0 ≤ classKInfInvAux α y + δ / 2
    linarith [show 0 ≤ classKInfInvAux α y from hmem.1]
  have hr₁_ball : r₁ ∈ Metric.ball (classKInfInvAux α y) δ := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hr₁_mem_S : r₁ ∈ S := ⟨hr₁_mem_Ici, (hball ⟨hr₁_ball, hr₁_mem_Ici⟩).le⟩
  have hle : r₁ ≤ classKInfInvAux α y := hinv_eq ▸ le_csSup hS_bdd hr₁_mem_S
  dsimp [r₁] at hle
  linarith

private lemma classKInfInvAux_apply_eq {α : ℝ → ℝ} (hα : IsClassKInf α) {r : ℝ} (hr : 0 ≤ r) :
    classKInfInvAux α (α r) = r := by
  have hy : 0 ≤ α r := hα.isClassK.nonneg hr
  exact hα.isClassK.strictMonoOn.injOn (classKInfInvAux_nonneg hα hy) hr
    (apply_classKInfInvAux_eq hα hy)

private lemma classKInfInvAux_zero {α : ℝ → ℝ} (hα : IsClassKInf α) : classKInfInvAux α 0 = 0 := by
  simpa [hα.isClassK.map_zero] using classKInfInvAux_apply_eq hα le_rfl

private lemma strictMonoOn_classKInfInvAux {α : ℝ → ℝ} (hα : IsClassKInf α) :
    StrictMonoOn (classKInfInvAux α) (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hnot
  have hmono := hα.isClassK.monotoneOn (classKInfInvAux_nonneg hα hy₂)
    (classKInfInvAux_nonneg hα hy₁) (not_lt.mp hnot)
  rw [apply_classKInfInvAux_eq hα hy₂, apply_classKInfInvAux_eq hα hy₁] at hmono
  linarith

private lemma monotoneOn_classKInfInvAux {α : ℝ → ℝ} (hα : IsClassKInf α) :
    MonotoneOn (classKInfInvAux α) (Ici 0) :=
  (strictMonoOn_classKInfInvAux hα).monotoneOn

private lemma classKInfInvAux_pos {α : ℝ → ℝ} (hα : IsClassKInf α) {y : ℝ} (hy : 0 < y) :
    0 < classKInfInvAux α y :=
  classKInfInvAux_zero hα ▸ strictMonoOn_classKInfInvAux hα le_rfl hy.le hy

private lemma continuousOn_classKInfInvAux {α : ℝ → ℝ} (hα : IsClassKInf α) :
    ContinuousOn (classKInfInvAux α) (Ici 0) := by
  intro y₀ hy₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let r₀ : ℝ := classKInfInvAux α y₀
  have hr₀ : 0 ≤ r₀ := classKInfInvAux_nonneg hα hy₀
  have hr₀_app : α r₀ = y₀ := apply_classKInfInvAux_eq hα hy₀
  rcases eq_or_lt_of_le hy₀ with rfl | hy₀_pos
  · refine ⟨α ε, hα.isClassK.pos hε, fun y hy hdist ↦ ?_⟩
    have hy_lt : y < α ε := by
      have h1 : |y - 0| < α ε := by simpa [Real.dist_eq] using hdist
      rwa [sub_zero, abs_of_nonneg hy] at h1
    have hlt := strictMonoOn_classKInfInvAux hα hy (hα.isClassK.nonneg hε.le) hy_lt
    rw [classKInfInvAux_apply_eq hα hε.le] at hlt
    rw [Real.dist_eq, classKInfInvAux_zero hα, sub_zero,
      abs_of_nonneg (classKInfInvAux_nonneg hα hy)]
    exact hlt
  · have hr₀_pos : 0 < r₀ := classKInfInvAux_pos hα hy₀_pos
    let a : ℝ := max 0 (r₀ - ε / 2)
    let b : ℝ := r₀ + ε / 2
    have ha0 : 0 ≤ a := le_max_left _ _
    have hb0 : 0 ≤ b := by dsimp [b]; linarith
    have hα_a : α a < y₀ := by
      simpa [hr₀_app] using hα.isClassK.strictMonoOn ha0 hr₀ (max_lt hr₀_pos (by linarith))
    have hα_b : y₀ < α b := by
      simpa [hr₀_app] using hα.isClassK.strictMonoOn hr₀ hb0 (by dsimp [b]; linarith)
    refine ⟨min (y₀ - α a) (α b - y₀), lt_min (sub_pos.mpr hα_a) (sub_pos.mpr hα_b),
      fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist
    have hy_lo : α a < y := by linarith [min_le_left (y₀ - α a) (α b - y₀)]
    have hy_hi : y < α b := by linarith [min_le_right (y₀ - α a) (α b - y₀)]
    have hlt_lo : a < classKInfInvAux α y := by
      simpa [classKInfInvAux_apply_eq hα ha0] using
        strictMonoOn_classKInfInvAux hα (hα.isClassK.nonneg ha0) hy hy_lo
    have hlt_hi : classKInfInvAux α y < b := by
      simpa [classKInfInvAux_apply_eq hα hb0] using
        strictMonoOn_classKInfInvAux hα hy (hα.isClassK.nonneg hb0) hy_hi
    rw [Real.dist_eq, abs_lt]
    have hr₀_le : r₀ - ε / 2 ≤ a := le_max_right _ _
    change -ε < classKInfInvAux α y - r₀ ∧ classKInfInvAux α y - r₀ < ε
    exact ⟨by linarith, by dsimp [b] at hlt_hi; linarith⟩

private lemma isClassKInf_classKInfInvAux {α : ℝ → ℝ} (hα : IsClassKInf α) :
    IsClassKInf (classKInfInvAux α) := by
  refine ⟨⟨continuousOn_classKInfInvAux hα, classKInfInvAux_zero hα,
    strictMonoOn_classKInfInvAux hα⟩, Filter.tendsto_atTop_atTop.mpr fun M ↦ ?_⟩
  let N : ℝ := max M 0
  have hN : 0 ≤ N := le_max_right M 0
  refine ⟨α N, fun y hy ↦ (le_max_left M 0).trans ?_⟩
  exact le_classKInfInvAux_of_le hα hN ((hα.isClassK.nonneg hN).trans hy) hy

end ClassKInfInverse

/-! ## 2. Lambert-$W$ Rational-Saturating Comparison Functions -/

section LambertComparison

/-- The scaled exponential map `lambertPhi μ w = w * Real.exp (μ * w)`. -/
noncomputable def lambertPhi (μ w : ℝ) : ℝ :=
  w * Real.exp (μ * w)

/-- Definitional equality for `ODE.lambertPhi`. -/
theorem lambertPhi_def (μ w : ℝ) : lambertPhi μ w = w * Real.exp (μ * w) :=
  rfl

/-- `ODE.lambertPhi μ 0 = 0`. -/
@[simp, grind =]
theorem lambertPhi_zero (μ : ℝ) : lambertPhi μ 0 = 0 := by
  simp [lambertPhi]

/-- Nonnegativity of `ODE.lambertPhi μ w` for `0 ≤ w`. -/
theorem lambertPhi_nonneg {μ w : ℝ} (hw : 0 ≤ w) : 0 ≤ lambertPhi μ w :=
  mul_nonneg hw (Real.exp_pos _).le

/-- Positivity of `ODE.lambertPhi μ w` for `0 < w`. -/
theorem lambertPhi_pos {μ w : ℝ} (hw : 0 < w) : 0 < lambertPhi μ w :=
  mul_pos hw (Real.exp_pos _)

/-- Strict monotonicity of `ODE.lambertPhi μ` on `[0, ∞)` when `0 ≤ μ`. -/
theorem strictMonoOn_lambertPhi {μ : ℝ} (hμ : 0 ≤ μ) :
    StrictMonoOn (lambertPhi μ) (Ici 0) := by
  intro a ha b _ hab
  have h1 : a * Real.exp (μ * a) < b * Real.exp (μ * a) :=
    mul_lt_mul_of_pos_right hab (Real.exp_pos (μ * a))
  have h2 : b * Real.exp (μ * a) ≤ b * Real.exp (μ * b) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab.le hμ))
      (ha.trans hab.le)
  exact h1.trans_le h2

/-- Monotonicity of `ODE.lambertPhi μ` on `[0, ∞)` when `0 ≤ μ`. -/
theorem monotoneOn_lambertPhi {μ : ℝ} (hμ : 0 ≤ μ) :
    MonotoneOn (lambertPhi μ) (Ici 0) :=
  (strictMonoOn_lambertPhi hμ).monotoneOn

/-- Continuity of `ODE.lambertPhi μ` on `[0, ∞)`. -/
theorem continuousOn_lambertPhi (μ : ℝ) : ContinuousOn (lambertPhi μ) (Ici 0) :=
  (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn

/-- Membership of `ODE.lambertPhi μ` in `ODE.IsClassKInf` when `0 ≤ μ`. -/
theorem isClassKInf_lambertPhi {μ : ℝ} (hμ : 0 ≤ μ) : IsClassKInf (lambertPhi μ) := by
  refine ⟨⟨continuousOn_lambertPhi μ, lambertPhi_zero μ, strictMonoOn_lambertPhi hμ⟩, ?_⟩
  refine Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨max M 0, fun w hw ↦ (le_max_left M 0).trans ?_⟩
  have hw0 : 0 ≤ w := (le_max_right M 0).trans hw
  exact hw.trans (le_mul_of_one_le_right hw0 (Real.one_le_exp (mul_nonneg hμ hw0)))

/-- Two-sided derivative of `ODE.lambertPhi μ`:
`HasDerivAt (lambertPhi μ) ((1 + μ * w) * Real.exp (μ * w)) w`. -/
theorem hasDerivAt_lambertPhi (μ w : ℝ) :
    HasDerivAt (lambertPhi μ) ((1 + μ * w) * Real.exp (μ * w)) w := by
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (μ * u)) (Real.exp (μ * w) * μ) w := by
    simpa only [mul_one] using ((hasDerivAt_id' w).const_mul μ).exp
  exact ((hasDerivAt_id' w).mul hexp).congr_deriv (by ring)

/-- The Lambert-$W$ rational-saturating comparison function
`lambertPsi μ z`, solving `lambertPsi μ z * Real.exp (μ * lambertPsi μ z) = z` for `0 ≤ μ` and
`0 ≤ z` and vanishing for `z < 0`. -/
noncomputable def lambertPsi (μ z : ℝ) : ℝ :=
  if 0 ≤ z then sSup {w ∈ Set.Ici (0 : ℝ) | lambertPhi μ w ≤ z} else 0

/-- Definitional equality for `ODE.lambertPsi`. -/
theorem lambertPsi_def (μ z : ℝ) :
    lambertPsi μ z =
      if 0 ≤ z then sSup {w ∈ Set.Ici (0 : ℝ) | lambertPhi μ w ≤ z} else 0 :=
  rfl

private lemma lambertPsi_eq_aux (μ : ℝ) : lambertPsi μ = classKInfInvAux (lambertPhi μ) :=
  rfl

/-- `ODE.lambertPsi μ 0 = 0` for any `μ : ℝ`. -/
@[simp, grind =]
theorem lambertPsi_zero (μ : ℝ) : lambertPsi μ 0 = 0 := by
  have hset : {w ∈ Ici (0 : ℝ) | lambertPhi μ w ≤ 0} = {0} := by
    ext w
    simp only [mem_ofPred_eq, mem_Ici, mem_singleton_iff, lambertPhi_def]
    refine ⟨fun ⟨hw0, hwle⟩ ↦ le_antisymm ?_ hw0, ?_⟩
    · exact nonpos_of_mul_nonpos_left hwle (Real.exp_pos (μ * w))
    · rintro rfl
      simp
  rw [lambertPsi_def, ite_eq_left le_rfl, hset, csSup_singleton]

/-- Nonnegativity of `ODE.lambertPsi μ z` for `0 ≤ μ` and `0 ≤ z`. -/
theorem lambertPsi_nonneg {μ : ℝ} (hμ : 0 ≤ μ) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ lambertPsi μ z := by
  rw [lambertPsi_eq_aux]
  exact classKInfInvAux_nonneg (isClassKInf_lambertPhi hμ) hz

/-- Positivity of `ODE.lambertPsi μ z` for `0 ≤ μ` and `0 < z`. -/
theorem lambertPsi_pos {μ : ℝ} (hμ : 0 ≤ μ) {z : ℝ} (hz : 0 < z) :
    0 < lambertPsi μ z := by
  rw [lambertPsi_eq_aux]
  exact classKInfInvAux_pos (isClassKInf_lambertPhi hμ) hz

/-- Right-inverse identity `lambertPhi μ (lambertPsi μ z) = z` for `0 ≤ μ` and `0 ≤ z`. -/
theorem lambertPhi_lambertPsi {μ : ℝ} (hμ : 0 ≤ μ) {z : ℝ} (hz : 0 ≤ z) :
    lambertPhi μ (lambertPsi μ z) = z := by
  rw [lambertPsi_eq_aux]
  exact apply_classKInfInvAux_eq (isClassKInf_lambertPhi hμ) hz

/-- Left-inverse identity `lambertPsi μ (lambertPhi μ w) = w` for `0 ≤ μ` and `0 ≤ w`. -/
theorem lambertPsi_lambertPhi {μ : ℝ} (hμ : 0 ≤ μ) {w : ℝ} (hw : 0 ≤ w) :
    lambertPsi μ (lambertPhi μ w) = w := by
  rw [lambertPsi_eq_aux]
  exact classKInfInvAux_apply_eq (isClassKInf_lambertPhi hμ) hw

/-- Sub-identity bound `lambertPsi μ z ≤ z` for `0 ≤ μ` and `0 ≤ z`. -/
theorem lambertPsi_le_self {μ : ℝ} (hμ : 0 ≤ μ) {z : ℝ} (hz : 0 ≤ z) :
    lambertPsi μ z ≤ z := by
  have hw : 0 ≤ lambertPsi μ z := lambertPsi_nonneg hμ hz
  have hexp : 1 ≤ Real.exp (μ * lambertPsi μ z) := Real.one_le_exp (mul_nonneg hμ hw)
  calc
    lambertPsi μ z = lambertPsi μ z * 1 := (mul_one _).symm
    _ ≤ lambertPsi μ z * Real.exp (μ * lambertPsi μ z) := mul_le_mul_of_nonneg_left hexp hw
    _ = z := lambertPhi_lambertPsi hμ hz

/-- Monotonicity of `ODE.lambertPsi μ` on `[0, ∞)` when `0 ≤ μ`. -/
theorem monotoneOn_lambertPsi {μ : ℝ} (hμ : 0 ≤ μ) :
    MonotoneOn (lambertPsi μ) (Ici 0) := by
  rw [lambertPsi_eq_aux]
  exact monotoneOn_classKInfInvAux (isClassKInf_lambertPhi hμ)

/-- Strict monotonicity of `ODE.lambertPsi μ` on `[0, ∞)` when `0 ≤ μ`. -/
theorem strictMonoOn_lambertPsi {μ : ℝ} (hμ : 0 ≤ μ) :
    StrictMonoOn (lambertPsi μ) (Ici 0) := by
  rw [lambertPsi_eq_aux]
  exact strictMonoOn_classKInfInvAux (isClassKInf_lambertPhi hμ)

/-- Global `1`-Lipschitz bound for `ODE.lambertPsi μ` on `[0, ∞)` when `0 ≤ μ`. -/
theorem lipschitzOnWith_lambertPsi {μ : ℝ} (hμ : 0 ≤ μ) :
    LipschitzOnWith 1 (lambertPsi μ) (Ici 0) := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun z₁ hz₁ z₂ hz₂ ↦ ?_
  wlog hle : z₁ ≤ z₂ generalizing z₁ z₂
  · rw [dist_comm (lambertPsi μ z₁), dist_comm z₁]
    exact this z₂ hz₂ z₁ hz₁ (le_of_not_ge hle)
  let w₁ : ℝ := lambertPsi μ z₁
  let w₂ : ℝ := lambertPsi μ z₂
  have hw₁ : 0 ≤ w₁ := lambertPsi_nonneg hμ hz₁
  have hw₁₂ : w₁ ≤ w₂ := monotoneOn_lambertPsi hμ hz₁ hz₂ hle
  have hz₁_eq : z₁ = w₁ * Real.exp (μ * w₁) := (lambertPhi_lambertPsi hμ hz₁).symm
  have hz₂_eq : z₂ = w₂ * Real.exp (μ * w₂) := (lambertPhi_lambertPsi hμ hz₂).symm
  have hterm1 : w₂ - w₁ ≤ (w₂ - w₁) * Real.exp (μ * w₂) := by
    have hexp : 1 ≤ Real.exp (μ * w₂) := Real.one_le_exp (mul_nonneg hμ (hw₁.trans hw₁₂))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (sub_nonneg.mpr hw₁₂)
  have hterm2 : 0 ≤ w₁ * (Real.exp (μ * w₂) - Real.exp (μ * w₁)) :=
    mul_nonneg hw₁ (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw₁₂ hμ)))
  have hdiff : w₂ - w₁ ≤ z₂ - z₁ := by
    rw [hz₂_eq, hz₁_eq]
    linarith [show w₂ * Real.exp (μ * w₂) - w₁ * Real.exp (μ * w₁) =
      (w₂ - w₁) * Real.exp (μ * w₂) + w₁ * (Real.exp (μ * w₂) - Real.exp (μ * w₁)) by ring]
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_comm w₁ w₂,
    abs_sub_comm z₁ z₂, abs_of_nonneg (sub_nonneg.mpr hw₁₂), abs_of_nonneg (sub_nonneg.mpr hle)]
  exact hdiff

/-- Continuity of `ODE.lambertPsi μ` on `[0, ∞)` when `0 ≤ μ`. -/
theorem continuousOn_lambertPsi {μ : ℝ} (hμ : 0 ≤ μ) :
    ContinuousOn (lambertPsi μ) (Ici 0) := by
  rw [lambertPsi_eq_aux]
  exact continuousOn_classKInfInvAux (isClassKInf_lambertPhi hμ)

/-- Membership of `ODE.lambertPsi μ` in `ODE.IsClassKInf` when `0 ≤ μ`. -/
theorem isClassKInf_lambertPsi {μ : ℝ} (hμ : 0 ≤ μ) :
    IsClassKInf (lambertPsi μ) := by
  rw [lambertPsi_eq_aux]
  exact isClassKInf_classKInfInvAux (isClassKInf_lambertPhi hμ)

/-- Continuity at `0` on `ℝ`: `Tendsto (lambertPsi μ) (𝓝 0) (𝓝 0)` for `0 ≤ μ`. -/
theorem tendsto_lambertPsi_zero {μ : ℝ} (hμ : 0 ≤ μ) :
    Tendsto (lambertPsi μ) (𝓝 0) (𝓝 0) := by
  refine Metric.tendsto_nhds_nhds.mpr fun ε hε ↦ ⟨ε, hε, fun z hz ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hz
  rw [Real.dist_eq, sub_zero]
  rcases le_total 0 z with hz0 | hz0
  · rw [abs_of_nonneg hz0] at hz
    rw [abs_of_nonneg (lambertPsi_nonneg hμ hz0)]
    exact (lambertPsi_le_self hμ hz0).trans_lt hz
  · rcases eq_or_lt_of_le hz0 with rfl | hz_neg
    · simpa [lambertPsi_zero] using hε
    · have hpsi0 : lambertPsi μ z = 0 := by
        rw [lambertPsi_def, ite_eq_right hz_neg.not_ge]
      simpa [hpsi0] using hε

/-- Right-neighborhood limit `Tendsto (lambertPsi μ) (𝓝[Ici 0] 0) (𝓝 0)` for `0 ≤ μ`. -/
theorem tendsto_lambertPsi_zero_within {μ : ℝ} (hμ : 0 ≤ μ) :
    Tendsto (lambertPsi μ) (𝓝[Ici 0] 0) (𝓝 0) :=
  (tendsto_lambertPsi_zero hμ).mono_left nhdsWithin_le_nhds

/-- Punctured right-neighborhood limit `Tendsto (lambertPsi μ) (𝓝[>] 0) (𝓝 0)` for `0 ≤ μ`. -/
theorem tendsto_lambertPsi_zero_gt {μ : ℝ} (hμ : 0 ≤ μ) :
    Tendsto (lambertPsi μ) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_lambertPsi_zero hμ).mono_left nhdsWithin_le_nhds

/-- Two-sided derivative of `ODE.lambertPsi μ` at any `0 < z` when `0 ≤ μ`:
`HasDerivAt (lambertPsi μ) ((1 + μ * lambertPsi μ z) * Real.exp (μ * lambertPsi μ z))⁻¹ z`. -/
theorem hasDerivAt_lambertPsi {μ : ℝ} (hμ : 0 ≤ μ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (lambertPsi μ)
      ((1 + μ * lambertPsi μ z) * Real.exp (μ * lambertPsi μ z))⁻¹ z := by
  have hcont : ContinuousAt (lambertPsi μ) z :=
    ((continuousOn_lambertPsi hμ).mono Ioi_subset_Ici_self).continuousAt (Ioi_mem_nhds hz)
  have hne : (1 + μ * lambertPsi μ z) * Real.exp (μ * lambertPsi μ z) ≠ 0 := by
    have h1 : 0 < 1 + μ * lambertPsi μ z := by
      linarith [mul_nonneg hμ (lambertPsi_nonneg hμ hz.le)]
    exact mul_ne_zero h1.ne' (Real.exp_ne_zero _)
  have hinv : ∀ᶠ y in 𝓝 z, lambertPhi μ (lambertPsi μ y) = y := by
    filter_upwards [Ioi_mem_nhds hz] with y hy
    exact lambertPhi_lambertPsi hμ hy.le
  exact (hasDerivAt_lambertPhi μ (lambertPsi μ z)).of_local_left_inverse hcont hne hinv

/-- **Rational-saturating class-$\mathcal{KL}$ comparison family**: for `0 < lam` and `0 ≤ μ`,
`(r, t) ↦ lambertPsi μ (lambertPhi μ r * Real.exp (-lam * t))` belongs to `ODE.IsClassKL`. -/
theorem isClassKL_rationalSaturating {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ) :
    IsClassKL (fun r t ↦ lambertPsi μ (lambertPhi μ r * Real.exp (-lam * t))) := by
  refine ⟨fun t _ ↦ ⟨?_, ?_, ?_⟩, fun r hr ↦ ⟨?_, ?_⟩⟩
  · refine (continuousOn_lambertPsi hμ).comp
      ((continuousOn_lambertPhi μ).mul continuousOn_const) fun r hr ↦ ?_
    exact mul_nonneg (lambertPhi_nonneg hr) (Real.exp_pos _).le
  · simp only [lambertPhi_zero, zero_mul, lambertPsi_zero]
  · intro a ha b hb hab
    have hlt : lambertPhi μ a * Real.exp (-lam * t) < lambertPhi μ b * Real.exp (-lam * t) :=
      mul_lt_mul_of_pos_right (strictMonoOn_lambertPhi hμ ha hb hab) (Real.exp_pos _)
    exact strictMonoOn_lambertPsi hμ (mul_nonneg (lambertPhi_nonneg ha) (Real.exp_pos _).le)
      (mul_nonneg (lambertPhi_nonneg hb) (Real.exp_pos _).le) hlt
  · intro t₁ _ t₂ _ ht
    have hexp : Real.exp (-lam * t₂) ≤ Real.exp (-lam * t₁) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hle : lambertPhi μ r * Real.exp (-lam * t₂) ≤ lambertPhi μ r * Real.exp (-lam * t₁) :=
      mul_le_mul_of_nonneg_left hexp (lambertPhi_nonneg hr)
    exact monotoneOn_lambertPsi hμ (mul_nonneg (lambertPhi_nonneg hr) (Real.exp_pos _).le)
      (mul_nonneg (lambertPhi_nonneg hr) (Real.exp_pos _).le) hle
  · have hneg : Tendsto (fun t : ℝ ↦ -lam * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id
    have hexp : Tendsto (fun t : ℝ ↦ lambertPhi μ r * Real.exp (-lam * t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul
        (lambertPhi μ r)
    exact (tendsto_lambertPsi_zero hμ).comp hexp

end LambertComparison

/-! ## 3. Differential Inequality Comparison and Class-$\mathcal{KL}$ Trajectory Theorems -/

section DifferentialComparison

private lemma lowerRightDini_le_zero_of_hasDerivWithinAt {f : ℝ → ℝ} {d t : ℝ}
    (hd : HasDerivWithinAt f d (Ici t) t) (hle : d ≤ 0) :
    Real.lowerRightDini f t ≤ 0 := by
  rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp (hd.mono Ioi_subset_Ici_self)).2]
  exact EReal.coe_nonpos.mpr hle

private lemma rational_le_of_min_le {a b v d : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 ≤ v)
    (hd : d ≤ -min (a * v) b) :
    (1 + 1 * v) * d + min a b * v ≤ 0 := by
  have h1v : 0 < 1 + 1 * v := by linarith
  have hprod : (1 + 1 * v) * d ≤ -((1 + 1 * v) * min (a * v) b) := by
    have hmul := mul_le_mul_of_nonneg_left hd h1v.le
    linarith
  have hmin_bound : min a b * v ≤ (1 + 1 * v) * min (a * v) b := by
    rcases le_total (a * v) b with hle | hle
    · rw [min_eq_left hle]
      have h1 : min a b * v ≤ a * v := mul_le_mul_of_nonneg_right (min_le_left a b) hv
      have h2 : a * v ≤ (1 + 1 * v) * (a * v) :=
        le_mul_of_one_le_left (mul_nonneg ha.le hv) (by linarith)
      exact h1.trans h2
    · rw [min_eq_right hle]
      have h1 : min a b * v ≤ b * v := mul_le_mul_of_nonneg_right (min_le_right a b) hv
      have h2 : b * v ≤ (1 + 1 * v) * b := by nlinarith [hb.le]
      exact h1.trans h2
  linarith

/-- **Finite-horizon rational-saturating Dini differential comparison**: if `0 ≤ lam`, `0 ≤ μ`,
`0 ≤ T`, `V` is continuous and nonnegative on `[0, T]`, and `(1 + μ * V t) * d + lam * V t ≤ 0`
for a right derivative `d` of `V` at every `t ∈ [0, T)`, then
`V t ≤ lambertPsi μ (lambertPhi μ (V 0) * Real.exp (-lam * t))` for all `t ∈ [0, T]`. -/
theorem le_lambertPsi_of_deriv_rational_le {V : ℝ → ℝ} {lam μ T : ℝ}
    (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) (hT : 0 ≤ T)
    (hV_cont : ContinuousOn V (Icc 0 T)) (hV_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ V t)
    (hV_deriv : ∀ t ∈ Ico 0 T, ∃ d : ℝ, HasDerivWithinAt V d (Ici t) t ∧
      (1 + μ * V t) * d + lam * V t ≤ 0) :
    ∀ t ∈ Icc 0 T, V t ≤ lambertPsi μ (lambertPhi μ (V 0) * Real.exp (-lam * t)) := by
  let W : ℝ → ℝ := fun t ↦ V t * Real.exp (μ * V t + lam * t)
  have hW_cont : ContinuousOn W (Icc 0 T) :=
    hV_cont.mul (Real.continuous_exp.continuousOn.comp
      ((continuousOn_const.mul hV_cont).add (continuousOn_const.mul continuousOn_id))
      (mapsTo_univ _ _))
  have hW_anti : AntitoneOn W (Icc 0 T) := by
    refine Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc 0 T) hW_cont
      (countable_singleton T) fun t ht ↦ ?_
    have ht_lt : t < T := lt_of_le_of_ne ht.1.2 (by simpa using ht.2)
    obtain ⟨d, hd, hd_ineq⟩ := hV_deriv t ⟨ht.1.1, ht_lt⟩
    have hexp_deriv : HasDerivWithinAt (fun u : ℝ ↦ Real.exp (μ * V u + lam * u))
        (Real.exp (μ * V t + lam * t) * (μ * d + lam)) (Ici t) t := by
      have hlin : HasDerivWithinAt (fun u : ℝ ↦ μ * V u + lam * u) (μ * d + lam) (Ici t) t :=
        ((hd.const_mul μ).add (((hasDerivAt_id' t).const_mul lam).hasDerivWithinAt)).congr_deriv
          (by ring)
      exact hlin.exp
    have hW_deriv : HasDerivWithinAt W
        (((1 + μ * V t) * d + lam * V t) * Real.exp (μ * V t + lam * t)) (Ici t) t :=
      (hd.mul hexp_deriv).congr_deriv (by ring)
    exact lowerRightDini_le_zero_of_hasDerivWithinAt hW_deriv
      (mul_nonpos_of_nonpos_of_nonneg hd_ineq (Real.exp_pos _).le)
  intro t ht
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hWt : W t ≤ W 0 := hW_anti h0_mem ht ht.1
  have hW0_eq : W 0 = lambertPhi μ (V 0) := by
    simp [W, lambertPhi_def]
  have hWt_eq : W t = lambertPhi μ (V t) * Real.exp (lam * t) := by
    simp only [W, lambertPhi_def, Real.exp_add]
    ring
  rw [hW0_eq, hWt_eq] at hWt
  have hphi_le : lambertPhi μ (V t) ≤ lambertPhi μ (V 0) * Real.exp (-lam * t) := by
    have hexp_ge : 1 ≤ Real.exp (lam * t) := Real.one_le_exp (mul_nonneg hlam ht.1)
    have hexp_pos : 0 < Real.exp (lam * t) := lt_of_lt_of_le zero_lt_one hexp_ge
    have hmul := mul_le_mul_of_nonneg_right hWt (inv_nonneg.mpr hexp_pos.le)
    rw [mul_assoc, mul_inv_cancel₀ hexp_pos.ne', mul_one, ← Real.exp_neg] at hmul
    simpa only [neg_mul] using hmul
  have hV0_nonneg : 0 ≤ V 0 := hV_nonneg 0 h0_mem
  have hrhs_nonneg : 0 ≤ lambertPhi μ (V 0) * Real.exp (-lam * t) :=
    mul_nonneg (lambertPhi_nonneg hV0_nonneg) (Real.exp_pos _).le
  have hpsi_le := monotoneOn_lambertPsi hμ (lambertPhi_nonneg (hV_nonneg t ht))
    hrhs_nonneg hphi_le
  rwa [lambertPsi_lambertPhi hμ (hV_nonneg t ht)] at hpsi_le

/-- **Global `[0, ∞)` rational-saturating Dini differential comparison**: if `0 ≤ lam`, `0 ≤ μ`,
`V` is continuous and nonnegative on `[0, ∞)`, and `(1 + μ * V t) * d + lam * V t ≤ 0` for a
right derivative `d` of `V` at every `t ∈ [0, ∞)`, then
`V t ≤ lambertPsi μ (lambertPhi μ (V 0) * Real.exp (-lam * t))` for all `t ∈ [0, ∞)`. -/
theorem le_lambertPsi_of_deriv_rational_le_Ici {V : ℝ → ℝ} {lam μ : ℝ}
    (hlam : 0 ≤ lam) (hμ : 0 ≤ μ)
    (hV_cont : ContinuousOn V (Ici 0)) (hV_nonneg : ∀ t ∈ Ici 0, 0 ≤ V t)
    (hV_deriv : ∀ t ∈ Ici 0, ∃ d : ℝ, HasDerivWithinAt V d (Ici t) t ∧
      (1 + μ * V t) * d + lam * V t ≤ 0) :
    ∀ t ∈ Ici 0, V t ≤ lambertPsi μ (lambertPhi μ (V 0) * Real.exp (-lam * t)) :=
  fun t ht ↦ le_lambertPsi_of_deriv_rational_le hlam hμ ht (hV_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ hV_nonneg s hs.1) (fun s hs ↦ hV_deriv s hs.1) t ⟨ht, le_rfl⟩

/-- **Saturated-min differential comparison on `[0, ∞)`**: if `0 < a`, `0 < b`, `V` is continuous
and nonnegative on `[0, ∞)`, and `d ≤ -min (a * V t) b` for a right derivative `d` of `V` at
every `t ∈ [0, ∞)`, then
`V t ≤ lambertPsi 1 (lambertPhi 1 (V 0) * Real.exp (-min a b * t))` for all `t ∈ [0, ∞)`. -/
theorem le_lambertPsi_of_deriv_min_le_Ici {V : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hV_cont : ContinuousOn V (Ici 0)) (hV_nonneg : ∀ t ∈ Ici 0, 0 ≤ V t)
    (hV_deriv : ∀ t ∈ Ici 0, ∃ d : ℝ, HasDerivWithinAt V d (Ici t) t ∧
      d ≤ -min (a * V t) b) :
    ∀ t ∈ Ici 0, V t ≤ lambertPsi 1 (lambertPhi 1 (V 0) * Real.exp (-min a b * t)) := by
  refine le_lambertPsi_of_deriv_rational_le_Ici (lt_min ha hb).le zero_le_one hV_cont hV_nonneg
    fun t ht ↦ ?_
  obtain ⟨d, hd, hdle⟩ := hV_deriv t ht
  exact ⟨d, hd, rational_le_of_min_le ha hb (hV_nonneg t ht) hdle⟩

/-- **Global class-$\mathcal{KL}$ trajectory comparison under rational Lyapunov dissipation**:
given a Lyapunov function `V : E → ℝ` sandwiched between `α₁ ∘ N` (`IsClassKInf α₁`) and
`α₂ ∘ N` (`IsClassK α₂`) with nonnegative state gauge `N : E → ℝ` on `Ω`, if every global
forward ODE solution `x` satisfies `(1 + μ * V (x t)) * d + lam * V (x t) ≤ 0` (`0 < lam`,
`0 ≤ μ`), then there exists a class-$\mathcal{KL}$ function `β : ℝ → ℝ → ℝ` (constructed
explicitly via the order-theoretic inverse of `α₁` composed with
`lambertPsi μ (lambertPhi μ (α₂ r) * Real.exp (-lam * t))`) such that
`N (x t) ≤ β (N x₀) t` for all `t ≥ 0`. -/
theorem classKL_bound_of_rational_dissipation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {Ω : Set E} {V N : E → ℝ} {α₁ α₂ : ℝ → ℝ} {lam μ : ℝ}
    (hlam : 0 < lam) (hμ : 0 ≤ μ) (hV : ContinuousOn V Ω) (hN : ∀ z ∈ Ω, 0 ≤ N z)
    (hα₁ : IsClassKInf α₁) (hα₂ : IsClassK α₂)
    (hbounds : ∀ z ∈ Ω, α₁ (N z) ≤ V z ∧ V z ≤ α₂ (N z))
    (hdiss : ∀ x₀ ∈ Ω, ∀ x : ℝ → E, IsGlobalForwardODESol v Ω x₀ x →
      ∀ t, 0 ≤ t → ∃ d : ℝ, HasDerivWithinAt (V ∘ x) d (Ici t) t ∧
        (1 + μ * V (x t)) * d + lam * V (x t) ≤ 0) :
    ∃ β : ℝ → ℝ → ℝ, IsClassKL β ∧
      ∀ x₀ ∈ Ω, ∀ x : ℝ → E, IsGlobalForwardODESol v Ω x₀ x →
        ∀ t, 0 ≤ t → N (x t) ≤ β (N x₀) t := by
  let β : ℝ → ℝ → ℝ :=
    fun r t ↦ classKInfInvAux α₁ (lambertPsi μ (lambertPhi μ (α₂ r) * Real.exp (-lam * t)))
  have hβ : IsClassKL β :=
    ((isClassKL_rationalSaturating hlam hμ).comp_left hα₂).comp_outer
      (isClassKInf_classKInfInvAux hα₁).isClassK
  refine ⟨β, hβ, fun x₀ hx₀ x hx t ht ↦ ?_⟩
  have hVx_cont : ContinuousOn (V ∘ x) (Ici 0) :=
    hV.comp hx.continuousOn fun _ hs ↦ hx.mem_domain hs
  have hVx_nonneg : ∀ s ∈ Ici (0 : ℝ), 0 ≤ V (x s) := fun s hs ↦
    (hα₁.isClassK.nonneg (hN (x s) (hx.mem_domain hs))).trans
      (hbounds (x s) (hx.mem_domain hs)).1
  have hV_le : V (x t) ≤ lambertPsi μ (lambertPhi μ (V x₀) * Real.exp (-lam * t)) := by
    simpa only [Function.comp_def, hx.apply_zero] using
      le_lambertPsi_of_deriv_rational_le_Ici hlam.le hμ hVx_cont hVx_nonneg
        (fun s hs ↦ hdiss x₀ hx₀ x hx s hs) t ht
  have hNx₀ : 0 ≤ N x₀ := hN x₀ hx₀
  have hVx₀_nonneg : 0 ≤ V x₀ := (hα₁.isClassK.nonneg hNx₀).trans (hbounds x₀ hx₀).1
  have hVx₀_le : V x₀ ≤ α₂ (N x₀) := (hbounds x₀ hx₀).2
  have hphi_le : lambertPhi μ (V x₀) * Real.exp (-lam * t) ≤
      lambertPhi μ (α₂ (N x₀)) * Real.exp (-lam * t) :=
    mul_le_mul_of_nonneg_right
      (monotoneOn_lambertPhi hμ hVx₀_nonneg (hα₂.nonneg hNx₀) hVx₀_le) (Real.exp_pos _).le
  have hpsi_le : V (x t) ≤ lambertPsi μ (lambertPhi μ (α₂ (N x₀)) * Real.exp (-lam * t)) :=
    hV_le.trans (monotoneOn_lambertPsi hμ
      (mul_nonneg (lambertPhi_nonneg hVx₀_nonneg) (Real.exp_pos _).le)
      (mul_nonneg (lambertPhi_nonneg (hα₂.nonneg hNx₀)) (Real.exp_pos _).le) hphi_le)
  have hNxt : 0 ≤ N (x t) := hN (x t) (hx.mem_domain ht)
  have hN_le : N (x t) ≤ classKInfInvAux α₁ (V (x t)) :=
    le_classKInfInvAux_of_le hα₁ hNxt (hVx_nonneg t ht) (hbounds (x t) (hx.mem_domain ht)).1
  have hpsi_nonneg : 0 ≤ lambertPsi μ (lambertPhi μ (α₂ (N x₀)) * Real.exp (-lam * t)) :=
    lambertPsi_nonneg hμ (mul_nonneg (lambertPhi_nonneg (hα₂.nonneg hNx₀)) (Real.exp_pos _).le)
  exact hN_le.trans (monotoneOn_classKInfInvAux hα₁ (hVx_nonneg t ht) hpsi_nonneg hpsi_le)

/-- **Global class-$\mathcal{KL}$ trajectory comparison under saturated-min dissipation**:
given a Lyapunov function `V : E → ℝ` sandwiched between `α₁ ∘ N` (`IsClassKInf α₁`) and
`α₂ ∘ N` (`IsClassK α₂`) with nonnegative state gauge `N : E → ℝ` on `Ω`, if every global
forward ODE solution `x` satisfies `d ≤ -min (a * V (x t)) b` (`0 < a`, `0 < b`), then there
exists `β : ℝ → ℝ → ℝ` with `IsClassKL β` such that `N (x t) ≤ β (N x₀) t` for all `t ≥ 0`. -/
theorem classKL_bound_of_min_dissipation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} {Ω : Set E} {V N : E → ℝ} {α₁ α₂ : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hV : ContinuousOn V Ω) (hN : ∀ z ∈ Ω, 0 ≤ N z)
    (hα₁ : IsClassKInf α₁) (hα₂ : IsClassK α₂)
    (hbounds : ∀ z ∈ Ω, α₁ (N z) ≤ V z ∧ V z ≤ α₂ (N z))
    (hdiss : ∀ x₀ ∈ Ω, ∀ x : ℝ → E, IsGlobalForwardODESol v Ω x₀ x →
      ∀ t, 0 ≤ t → ∃ d : ℝ, HasDerivWithinAt (V ∘ x) d (Ici t) t ∧
        d ≤ -min (a * V (x t)) b) :
    ∃ β : ℝ → ℝ → ℝ, IsClassKL β ∧
      ∀ x₀ ∈ Ω, ∀ x : ℝ → E, IsGlobalForwardODESol v Ω x₀ x →
        ∀ t, 0 ≤ t → N (x t) ≤ β (N x₀) t := by
  refine classKL_bound_of_rational_dissipation (lt_min ha hb) zero_le_one hV hN hα₁ hα₂
    hbounds fun x₀ hx₀ x hx t ht ↦ ?_
  obtain ⟨d, hd, hdle⟩ := hdiss x₀ hx₀ x hx t ht
  have hVxt : 0 ≤ V (x t) := (hα₁.isClassK.nonneg (hN (x t) (hx.mem_domain ht))).trans
    (hbounds (x t) (hx.mem_domain ht)).1
  exact ⟨d, hd, rational_le_of_min_le ha hb hVxt hdle⟩

/-- **Fréchet-differentiable class-$\mathcal{KL}$ trajectory comparison under rational
dissipation**: specialization of `ODE.classKL_bound_of_rational_dissipation` when `V` has
Fréchet derivative `V' z` on `Ω` satisfying `(1 + μ * V z) * V' z (v z) + lam * V z ≤ 0`. -/
theorem classKL_bound_of_rational_dissipation_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {Ω : Set E} {V N : E → ℝ} {V' : E → E →L[ℝ] ℝ}
    {α₁ α₂ : ℝ → ℝ} {lam μ : ℝ}
    (hlam : 0 < lam) (hμ : 0 ≤ μ) (hN : ∀ z ∈ Ω, 0 ≤ N z)
    (hα₁ : IsClassKInf α₁) (hα₂ : IsClassK α₂)
    (hbounds : ∀ z ∈ Ω, α₁ (N z) ≤ V z ∧ V z ≤ α₂ (N z))
    (hV' : ∀ z ∈ Ω, HasFDerivAt V (V' z) z)
    (hdiss : ∀ z ∈ Ω, (1 + μ * V z) * V' z (v z) + lam * V z ≤ 0) :
    ∃ β : ℝ → ℝ → ℝ, IsClassKL β ∧
      ∀ x₀ ∈ Ω, ∀ x : ℝ → E, IsGlobalForwardODESol v Ω x₀ x →
        ∀ t, 0 ≤ t → N (x t) ≤ β (N x₀) t :=
  classKL_bound_of_rational_dissipation hlam hμ
    (fun z hz ↦ (hV' z hz).continuousAt.continuousWithinAt) hN hα₁ hα₂ hbounds
    fun _ _ x hx t ht ↦ ⟨V' (x t) (v (x t)),
      (hV' (x t) (hx.mem_domain ht)).comp_hasDerivWithinAt t (hx.hasDerivWithinAt_Ici ht),
      hdiss (x t) (hx.mem_domain ht)⟩

/-- **Fréchet-differentiable class-$\mathcal{KL}$ trajectory comparison under saturated-min
dissipation**: specialization of `ODE.classKL_bound_of_min_dissipation` when `V` has Fréchet
derivative `V' z` on `Ω` satisfying `V' z (v z) ≤ -min (a * V z) b`. -/
theorem classKL_bound_of_min_dissipation_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {Ω : Set E} {V N : E → ℝ} {V' : E → E →L[ℝ] ℝ}
    {α₁ α₂ : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hN : ∀ z ∈ Ω, 0 ≤ N z)
    (hα₁ : IsClassKInf α₁) (hα₂ : IsClassK α₂)
    (hbounds : ∀ z ∈ Ω, α₁ (N z) ≤ V z ∧ V z ≤ α₂ (N z))
    (hV' : ∀ z ∈ Ω, HasFDerivAt V (V' z) z)
    (hdiss : ∀ z ∈ Ω, V' z (v z) ≤ -min (a * V z) b) :
    ∃ β : ℝ → ℝ → ℝ, IsClassKL β ∧
      ∀ x₀ ∈ Ω, ∀ x : ℝ → E, IsGlobalForwardODESol v Ω x₀ x →
        ∀ t, 0 ≤ t → N (x t) ≤ β (N x₀) t :=
  classKL_bound_of_min_dissipation ha hb
    (fun z hz ↦ (hV' z hz).continuousAt.continuousWithinAt) hN hα₁ hα₂ hbounds
    fun _ _ x hx t ht ↦ ⟨V' (x t) (v (x t)),
      (hV' (x t) (hx.mem_domain ht)).comp_hasDerivWithinAt t (hx.hasDerivWithinAt_Ici ht),
      hdiss (x t) (hx.mem_domain ht)⟩

end DifferentialComparison

/-! ## 4. Active Exact-Equality Trajectory and Hypothesis Sharpness Witnesses -/

section Witnesses

private noncomputable def rationalFlowCurve (x₀ t : ℝ) : ℝ :=
  lambertPsi 1 (lambertPhi 1 x₀ * Real.exp (-t))

private lemma rationalFlowCurve_pos {x₀ : ℝ} (hx₀ : 0 < x₀) (t : ℝ) :
    0 < rationalFlowCurve x₀ t :=
  lambertPsi_pos zero_le_one (mul_pos (lambertPhi_pos hx₀) (Real.exp_pos (-t)))

private lemma hasDerivAt_rationalFlowCurve {x₀ : ℝ} (hx₀ : 0 < x₀) (t : ℝ) :
    HasDerivAt (rationalFlowCurve x₀)
      (-rationalFlowCurve x₀ t / (1 + rationalFlowCurve x₀ t)) t := by
  let g : ℝ → ℝ := fun u ↦ lambertPhi 1 x₀ * Real.exp (-u)
  have hg_pos : 0 < g t := mul_pos (lambertPhi_pos hx₀) (Real.exp_pos (-t))
  have hg_deriv : HasDerivAt g (-g t) t :=
    (((hasDerivAt_id' t).neg.exp).const_mul (lambertPhi 1 x₀)).congr_deriv (by simp [g])
  have hpsi_deriv := hasDerivAt_lambertPsi zero_le_one hg_pos
  have hcomp : HasDerivAt (rationalFlowCurve x₀)
      (((1 + 1 * lambertPsi 1 (g t)) * Real.exp (1 * lambertPsi 1 (g t)))⁻¹ * (-g t)) t :=
    hpsi_deriv.comp t hg_deriv
  refine hcomp.congr_deriv ?_
  have hphi_eq : lambertPsi 1 (g t) * Real.exp (1 * lambertPsi 1 (g t)) = g t := by
    simpa only [lambertPhi_def] using lambertPhi_lambertPsi zero_le_one hg_pos.le
  have h1x : 1 + rationalFlowCurve x₀ t ≠ 0 := by linarith [rationalFlowCurve_pos hx₀ t]
  have hexp : Real.exp (rationalFlowCurve x₀ t) ≠ 0 := Real.exp_ne_zero _
  change ((1 + 1 * rationalFlowCurve x₀ t) * Real.exp (1 * rationalFlowCurve x₀ t))⁻¹ * (-g t) =
    -rationalFlowCurve x₀ t / (1 + rationalFlowCurve x₀ t)
  rw [← hphi_eq]
  change ((1 + 1 * rationalFlowCurve x₀ t) * Real.exp (1 * rationalFlowCurve x₀ t))⁻¹ *
      (-(rationalFlowCurve x₀ t * Real.exp (1 * rationalFlowCurve x₀ t))) =
    -rationalFlowCurve x₀ t / (1 + rationalFlowCurve x₀ t)
  simp only [one_mul]
  field_simp [h1x, hexp]

/-- **Active exact-equality trajectory and hypothesis sharpness witnesses**:
1. The closed-form curve `x(t) = lambertPsi 1 (lambertPhi 1 1 * Real.exp (-t))` is a global
   forward solution of `ẋ = -x / (1 + x)` on `(0, ∞)` starting at `x(0) = 1`, satisfies the
   rational dissipation identity `(1 + 1 * x t) * (-x t / (1 + x t)) + 1 * x t = 0` and
   saturated-min inequality `-x t / (1 + x t) ≤ -min ((1 / 2) * x t) (1 / 2)`, attains exact
   equality in `ODE.le_lambertPsi_of_deriv_rational_le_Ici`, and converges to `0` as `t → +∞`.
2. Necessity of `0 ≤ μ`: `¬ IsClassKInf (lambertPhi (-1))`.
3. Necessity of `0 < lam`:
   `¬ IsClassKL (fun r t ↦ lambertPsi 1 (lambertPhi 1 r * Real.exp (-0 * t)))`.
4. Necessity of `ContinuousOn V`: `V(t) = if t < 1 then 1 else 2` satisfies `0 ≤ V t` and
   right-derivative rational dissipation at `lam = 0`, `μ = 1` on `[0, ∞)` yet violates the
   comparison bound at `t = 1`. -/
theorem rationalSaturating_witness_and_sharpness :
    (∃ x : ℝ → ℝ,
      IsGlobalForwardODESol (fun z : ℝ ↦ -z / (1 + z)) (Ioi 0) 1 x ∧
      (∀ t, 0 ≤ t → (1 + 1 * x t) * (-x t / (1 + x t)) + 1 * x t = 0) ∧
      (∀ t, 0 ≤ t → -x t / (1 + x t) ≤ -min ((1 / 2 : ℝ) * x t) (1 / 2)) ∧
      (∀ t, 0 ≤ t → x t = lambertPsi 1 (lambertPhi 1 (x 0) * Real.exp (-1 * t))) ∧
      Tendsto x atTop (𝓝 0)) ∧
    ¬ IsClassKInf (lambertPhi (-1)) ∧
    ¬ IsClassKL (fun r t ↦ lambertPsi 1 (lambertPhi 1 r * Real.exp (-0 * t))) ∧
    (∃ V : ℝ → ℝ,
      (∀ t ∈ Ici (0 : ℝ), 0 ≤ V t) ∧
      (∀ t ∈ Ici (0 : ℝ), ∃ d : ℝ, HasDerivWithinAt V d (Ici t) t ∧
        (1 + 1 * V t) * d + 0 * V t ≤ 0) ∧
      ∃ t ∈ Ici (0 : ℝ), lambertPsi 1 (lambertPhi 1 (V 0) * Real.exp (-0 * t)) < V t) := by
  refine ⟨⟨rationalFlowCurve 1, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨by simp [rationalFlowCurve, lambertPsi_lambertPhi zero_le_one zero_le_one],
      fun t _ ↦ rationalFlowCurve_pos zero_lt_one t,
      fun t _ ↦ (hasDerivAt_rationalFlowCurve zero_lt_one t).hasDerivWithinAt⟩
  · intro t _
    have h1x : 1 + rationalFlowCurve 1 t ≠ 0 := by linarith [rationalFlowCurve_pos zero_lt_one t]
    field_simp [h1x]
    ring
  · intro t _
    have hx_pos := rationalFlowCurve_pos zero_lt_one t
    rw [neg_div, neg_le_neg_iff]
    rcases le_total (rationalFlowCurve 1 t) 1 with hx1 | hx1
    · have hle : min ((1 / 2 : ℝ) * rationalFlowCurve 1 t) (1 / 2) ≤
          rationalFlowCurve 1 t / 2 := by
        simpa only [one_div, inv_mul_eq_div] using min_le_left _ _
      have hdiv : rationalFlowCurve 1 t / 2 ≤
          rationalFlowCurve 1 t / (1 + rationalFlowCurve 1 t) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        nlinarith
      exact hle.trans hdiv
    · have hle : min ((1 / 2 : ℝ) * rationalFlowCurve 1 t) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      have hdiv : (1 / 2 : ℝ) ≤ rationalFlowCurve 1 t / (1 + rationalFlowCurve 1 t) := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      exact hle.trans hdiv
  · intro t _
    have hx0 : rationalFlowCurve 1 0 = 1 := by
      simp [rationalFlowCurve, lambertPsi_lambertPhi zero_le_one zero_le_one]
    rw [hx0]
    simp [rationalFlowCurve]
  · have hkl := isClassKL_rationalSaturating (lam := 1) (μ := 1) zero_lt_one zero_le_one
    have htend := hkl.tendsto_right zero_le_one
    simp only [neg_mul, one_mul] at htend
    exact htend
  · intro hinf
    have hlt : (1 : ℝ) < 2 := by norm_num
    have hmono := hinf.isClassK.strictMonoOn (by norm_num : (1 : ℝ) ∈ Ici 0)
      (by norm_num : (2 : ℝ) ∈ Ici 0) hlt
    have hexp : Real.exp (-2 : ℝ) * 2 ≤ Real.exp (-1 : ℝ) := by
      have h2 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        have h1 := Real.add_one_le_exp (1 : ℝ)
        have hpos : 0 < Real.exp (1 : ℝ) := Real.exp_pos 1
        rw [Real.exp_neg, one_div, inv_le_inv₀ hpos (by norm_num)]
        linarith
      have heq : Real.exp (-2 : ℝ) = Real.exp (-1 : ℝ) * Real.exp (-1 : ℝ) := by
        rw [← Real.exp_add]; ring_nf
      rw [heq]
      nlinarith [Real.exp_pos (-1 : ℝ)]
    have hle : lambertPhi (-1) 2 ≤ lambertPhi (-1) 1 := by
      simp only [lambertPhi_def, neg_mul, one_mul]
      linarith
    linarith
  · intro hkl
    have htend := hkl.tendsto_right zero_le_one
    have hconst : (fun t : ℝ ↦ lambertPsi 1 (lambertPhi 1 1 * Real.exp (-0 * t))) =
        fun _ : ℝ ↦ (1 : ℝ) := by
      ext t
      simp [lambertPsi_lambertPhi zero_le_one zero_le_one]
    rw [hconst] at htend
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds htend
    norm_num at h10
  · let V : ℝ → ℝ := fun t ↦ if t < 1 then 1 else 2
    refine ⟨V, fun t _ ↦ by dsimp [V]; split_ifs <;> norm_num, fun t _ ↦ ⟨0, ?_, by simp⟩,
      1, zero_le_one, ?_⟩
    · rcases lt_or_ge t 1 with ht1 | ht1
      · have hev : V =ᶠ[𝓝 t] fun _ : ℝ ↦ (1 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds ht1) fun s (hs : s < 1) ↦ by
            dsimp [V]; split_ifs; rfl
        exact ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev).hasDerivWithinAt
      · refine (hasDerivWithinAt_const t (Ici t) (2 : ℝ)).congr (fun s (hs : t ≤ s) ↦ ?_)
          (by dsimp [V]; split_ifs <;> first | rfl | linarith)
        dsimp [V]; split_ifs <;> first | rfl | linarith
    · have hV0 : V 0 = 1 := by dsimp [V]; split_ifs <;> linarith
      have hV1 : V 1 = 2 := by dsimp [V]; split_ifs <;> linarith
      rw [hV0, hV1]
      simp [lambertPsi_lambertPhi zero_le_one zero_le_one]

end Witnesses

end ODE
