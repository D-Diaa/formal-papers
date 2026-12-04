module

public import PaperLib.Analysis.LaplaceTransform.PaleyWiener.TwoSided

/-!
# One-Sided Laplace Transform, Schwarz Reflection, and Forward Paley--Wiener Bounds

This module develops the one-sided Laplace transform, Schwarz reflection, the one-sided
Paley--Wiener space $\mathcal{Y}$, and the forward quantitative Paley--Wiener theorem on
compact subintervals $[a_0, a] \subset (0, \infty)$, following:
1. The one-sided Laplace transform `PaleyWiener.oneSidedLaplace`, integration by parts
   `PaleyWiener.oneSidedLaplace_iteratedDeriv`, and Schwarz reflection symmetry
   `PaleyWiener.oneSidedLaplace_star_eq_schwarzReflect`.
2. Fixed-interval and existential one-sided Paley--Wiener predicates
   `PaleyWiener.IsOneSidedPaleyWienerOn` and `PaleyWiener.IsOneSidedPaleyWiener`, product and
   Schwarz reflection closure, and the complex vector space `PaleyWiener.OneSidedPaleyWienerSpace`.
3. Quantitative left and right half-plane polynomial-exponential bounds
   `PaleyWiener.norm_oneSidedLaplace_left_le` and `PaleyWiener.norm_oneSidedLaplace_right_le`, the
   forward Paley--Wiener theorem `PaleyWiener.isOneSidedPaleyWienerOn_oneSidedLaplace`, and
   centering reduction `PaleyWiener.isRapidPaleyWiener_centered_of_isOneSidedPaleyWienerOn` to the
   two-sided rapid Paley--Wiener class.

## Main declarations

- `PaleyWiener.oneSidedLaplace`, `PaleyWiener.schwarzReflect`,
  `PaleyWiener.oneSidedLaplace_iteratedDeriv`, `PaleyWiener.oneSidedLaplace_star_eq_schwarzReflect`
- `PaleyWiener.IsOneSidedPaleyWienerOn`, `PaleyWiener.IsOneSidedPaleyWiener`,
  `PaleyWiener.oneSidedPaleyWienerSubmodule`, `PaleyWiener.OneSidedPaleyWienerSpace`
- `PaleyWiener.norm_oneSidedLaplace_left_le`, `PaleyWiener.norm_oneSidedLaplace_right_le`,
  `PaleyWiener.isOneSidedPaleyWienerOn_oneSidedLaplace`,
  `PaleyWiener.isRapidPaleyWiener_centered_of_isOneSidedPaleyWienerOn`
-/

@[expose] public section

section OneSidedPaleyWienerBasic

open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Distributions Topology

namespace PaleyWiener

/-- The one-sided Laplace transform
$(\mathcal{L}f)(z) = \int_0^\infty \mathrm{e}^{-z t} f(t)\,\mathrm{d}t$ for
$f : \mathbb{R} \to \mathbb{C}$ and $z \in \mathbb{C}$. -/
noncomputable def oneSidedLaplace (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) * f t

/-- Definitional unfolding of `oneSidedLaplace`. -/
lemma oneSidedLaplace_def (f : ℝ → ℂ) (z : ℂ) :
    oneSidedLaplace f z = ∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) * f t := rfl

/-- The one-sided Laplace transform of the zero function vanishes identically. -/
@[simp, grind =]
lemma oneSidedLaplace_zero_left (z : ℂ) : oneSidedLaplace 0 z = 0 := by simp [oneSidedLaplace_def]

/-- Homogeneity of `oneSidedLaplace` under complex scalar multiplication. -/
lemma oneSidedLaplace_smul (c : ℂ) (f : ℝ → ℂ) (z : ℂ) :
    oneSidedLaplace (c • f) z = c * oneSidedLaplace f z := by
  simp only [oneSidedLaplace_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  exact integral_const_mul c _

/-- If $0 < a_0$ and `IsSupportedOnIcc f a₀ a`, then `oneSidedLaplace f z` equals the full-line
integral $\int_{\mathbb{R}} \mathrm{e}^{-z t} f(t)\,\mathrm{d}t$. -/
lemma oneSidedLaplace_eq_integral_of_isSupportedOnIcc {f : ℝ → ℂ} {a₀ a : ℝ} (ha₀ : 0 < a₀)
    (hf : IsSupportedOnIcc f a₀ a) (z : ℂ) :
    oneSidedLaplace f z = ∫ t : ℝ, Complex.exp (-z * t) * f t := by
  rw [oneSidedLaplace_def]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  rw [mem_Ioi, not_lt] at ht
  simp [hf.eq_zero_of_nonpos ha₀ ht]

/-- Additivity of `oneSidedLaplace` for continuous functions supported on compact intervals. -/
lemma oneSidedLaplace_add {f g : ℝ → ℂ} {a₀₁ a₁ a₀₂ a₂ : ℝ}
    (hf_supp : IsSupportedOnIcc f a₀₁ a₁) (hf_cont : Continuous f)
    (hg_supp : IsSupportedOnIcc g a₀₂ a₂) (hg_cont : Continuous g) (z : ℂ) :
    oneSidedLaplace (f + g) z = oneSidedLaplace f z + oneSidedLaplace g z := by
  have hint : ∀ {h : ℝ → ℂ} {b₀ b : ℝ}, IsSupportedOnIcc h b₀ b → Continuous h →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t) * h t) (Ioi (0 : ℝ)) volume := by
    intro h b₀ b hh_supp hh_cont
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := b₀) (b := b)) ?_)).integrableOn
    intro t ht
    by_contra hmem
    exact ht (by simp [hh_supp t hmem])
  simp only [oneSidedLaplace_def, Pi.add_apply, mul_add]
  exact integral_add (hint hf_supp hf_cont) (hint hg_supp hg_cont)

private lemma contDiff_top_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (_root_.deriv f) :=
  contDiff_infty.mpr fun m ↦ by simpa using (hf.of_le (by simp)).iterate_deriv' m 1

/-- Integration by parts for `oneSidedLaplace`: if $0 < a_0$ and $f$ is smooth and supported on
$[a_0, a]$, then $(\mathcal{L} f^{(n)})(z) = z^n (\mathcal{L} f)(z)$. -/
theorem oneSidedLaplace_iteratedDeriv {f : ℝ → ℂ} {a₀ a : ℝ} (ha₀ : 0 < a₀)
    (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : IsSupportedOnIcc f a₀ a) (n : ℕ) (z : ℂ) :
    oneSidedLaplace (_root_.iteratedDeriv n f) z = z ^ n * oneSidedLaplace f z := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', ih (contDiff_top_deriv hf_smooth) hf_supp.deriv, pow_succ,
      mul_assoc]
    congr 1
    rw [oneSidedLaplace_eq_integral_of_isSupportedOnIcc ha₀ hf_supp.deriv,
      oneSidedLaplace_eq_integral_of_isSupportedOnIcc ha₀ hf_supp]
    let Φ : 𝓓((⊤ : Opens ℝ), ℂ) := ⟨fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * f t,
      (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)).mul hf_smooth,
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a₀) (b := a))
        fun t ht ↦ by_contra fun hmem ↦ ht (by simp [hf_supp t hmem]),
      subset_univ _⟩
    have h0 := TestFunction.integral_deriv Φ
    have hderiv_Φ : ∀ t : ℝ, _root_.deriv (Φ : ℝ → ℂ) t =
        -z * (Complex.exp (-z * (t : ℂ)) * f t) +
          Complex.exp (-z * (t : ℂ)) * _root_.deriv f t := fun t ↦ by
      have hd1 := (Complex.hasDerivAt_exp (-z * (t : ℂ))).comp t
        (Complex.ofRealCLM.hasDerivAt.const_mul (-z))
      have hp := (hd1.mul (hf_smooth.differentiable (by decide) t).hasDerivAt).deriv
      change _root_.deriv (Φ : ℝ → ℂ) t = _ at hp
      rw [hp]; simp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_one]; ring
    simp_rw [hderiv_Φ] at h0
    have hint1 : Integrable (fun t : ℝ ↦ -z * (Complex.exp (-z * (t : ℂ)) * f t)) volume :=
      (Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a₀) (b := a))
          fun t ht ↦ by_contra fun hmem ↦ ht (by simp [hf_supp t hmem]))).const_mul (-z)
    have hint2 : Integrable (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * _root_.deriv f t) volume :=
      Continuous.integrable_of_hasCompactSupport
        ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-z * (t : ℂ))).mul
          (hf_smooth.continuous_deriv (by decide)))
        (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a₀) (b := a))
          fun t ht ↦ by_contra fun hmem ↦ ht (by simp [hf_supp.deriv t hmem]))
    rw [integral_add hint1 hint2, integral_const_mul] at h0
    linear_combination h0

/-- Schwarz reflection $w^\#(z) = \overline{w(\overline{z})}$ of $w : \mathbb{C} \to \mathbb{C}$. -/
def schwarzReflect (w : ℂ → ℂ) (z : ℂ) : ℂ := Star.star (w (Star.star z))

/-- Evaluating `schwarzReflect w` at $z \in \mathbb{C}$ gives $\overline{w(\overline{z})}$. -/
@[simp, grind =]
lemma schwarzReflect_apply (w : ℂ → ℂ) (z : ℂ) :
    schwarzReflect w z = Star.star (w (Star.star z)) := rfl

/-- Definitional unfolding of `schwarzReflect`. -/
lemma schwarzReflect_def (w : ℂ → ℂ) :
    schwarzReflect w = fun z ↦ Star.star (w (Star.star z)) := rfl

/-- Schwarz reflection is an involution on functions $\mathbb{C} \to \mathbb{C}$. -/
@[simp]
theorem schwarzReflect_schwarzReflect (w : ℂ → ℂ) :
    schwarzReflect (schwarzReflect w) = w := by ext z; simp [schwarzReflect]

/-- Complex derivative of `schwarzReflect w` at $z_0$ given `HasDerivAt w w' (star z₀)`. -/
lemma hasDerivAt_schwarzReflect {w : ℂ → ℂ} {w' z₀ : ℂ} (hw : HasDerivAt w w' (Star.star z₀)) :
    HasDerivAt (schwarzReflect w) (Star.star w') z₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hw ⊢
  have hstar_nhds : Tendsto (Star.star : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((by simpa using Complex.continuous_conj.tendsto (0 : ℂ) :
        Tendsto (Star.star : ℂ → ℂ) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht ↦ star_ne_zero.mpr ht)
  refine ((Complex.continuous_conj.tendsto w').comp (hw.comp hstar_nhds)).congr'
    (Eventually.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_apply, schwarzReflect]
  simp only [smul_eq_mul, Complex.star_def, map_mul, map_inv₀, Complex.conj_conj, map_sub,
    ← map_add]

/-- Schwarz reflection preserves entire holomorphy (`Differentiable ℂ`). -/
lemma differentiable_schwarzReflect {w : ℂ → ℂ} (hw : Differentiable ℂ w) :
    Differentiable ℂ (schwarzReflect w) :=
  fun z ↦ (hasDerivAt_schwarzReflect (hw (Star.star z)).hasDerivAt).differentiableAt

private lemma exp_neg_mul_star_eq (f : ℝ → ℂ) (z : ℂ) (t : ℝ) :
    Complex.exp (-z * (t : ℂ)) * Star.star (f t) =
      Star.star (Complex.exp (-(Star.star z) * (t : ℂ)) * f t) := by
  simp only [Complex.star_def, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_conj,
    Complex.conj_ofReal]

/-- If $t \mapsto \mathrm{e}^{-\overline{z} t} f(t)$ is integrable on $(0, \infty)$, then
$t \mapsto \mathrm{e}^{-z t} \overline{f(t)}$ is integrable on $(0, \infty)$. -/
theorem integrableOn_Ioi_exp_neg_mul_star {f : ℝ → ℂ} {z : ℂ}
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(Star.star z) * (t : ℂ)) * f t)
      (Ioi (0 : ℝ)) volume) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * Star.star (f t))
      (Ioi (0 : ℝ)) volume := by
  have heq : (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * Star.star (f t)) =
      fun t : ℝ ↦ Complex.conjCLE (Complex.exp (-(Star.star z) * (t : ℂ)) * f t) :=
    funext (exp_neg_mul_star_eq f z)
  rw [heq]
  exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hf

/-- The one-sided Laplace transform intertwines pointwise conjugation with Schwarz reflection:
$(\mathcal{L} f^*)(z) = \overline{(\mathcal{L}f)(\overline{z})}$. -/
theorem oneSidedLaplace_star_eq_schwarzReflect (f : ℝ → ℂ) (z : ℂ) :
    oneSidedLaplace (fun t ↦ Star.star (f t)) z = schwarzReflect (oneSidedLaplace f) z := by
  simp only [oneSidedLaplace_def, schwarzReflect_apply]
  rw [funext (exp_neg_mul_star_eq f z)]
  simp only [Complex.star_def, integral_conj]

/-- Expressing `oneSidedLaplace f z` via the centered two-sided transform
`fourierLaplaceInterval` on $[-(a - a_0)/2, (a - a_0)/2]$ when $0 < a_0$ and
`IsSupportedOnIcc f a₀ a`. -/
lemma oneSidedLaplace_eq_exp_mul_fourierLaplaceInterval {f : ℝ → ℂ} {a₀ a : ℝ}
    (ha₀ : 0 < a₀) (hf : IsSupportedOnIcc f a₀ a) (z : ℂ) :
    oneSidedLaplace f z =
      Complex.exp (-(((a₀ + a) / 2 : ℝ) : ℂ) * z) *
        fourierLaplaceInterval ((a - a₀) / 2) (fun x ↦ f (x + (a₀ + a) / 2))
          (z / (2 * Real.pi * Complex.I)) := by
  let c : ℝ := (a₀ + a) / 2
  let R : ℝ := (a - a₀) / 2
  have hsupp_g : IsSupportedInIcc R (fun x ↦ f (x + c)) := fun x hx ↦
    hf (x + c) fun hmem ↦ hx.not_ge <| abs_le.mpr
      ⟨by dsimp [c, R] at *; linarith [hmem.1], by dsimp [c, R] at *; linarith [hmem.2]⟩
  rw [oneSidedLaplace_eq_integral_of_isSupportedOnIcc ha₀ hf,
    fourierLaplaceInterval_eq_integral hsupp_g, ← integral_const_mul,
    ← integral_add_right_eq_self (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * f t) c]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [fourierLaplacePhase_apply]
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') Complex.I_ne_zero
  have hexp : -z * ((x + c : ℝ) : ℂ) = -(c : ℂ) * z +
      (-2 * (Real.pi : ℂ) * Complex.I * (z / (2 * Real.pi * Complex.I)) * (x : ℂ)) := by
    push_cast; field_simp [hpi]; ring
  rw [hexp, Complex.exp_add]; ring

/-- Fixed-interval one-sided Paley--Wiener class $\mathcal{Y}_{a_0, a}$. -/
def IsOneSidedPaleyWienerOn (w : ℂ → ℂ) (a₀ a : ℝ) : Prop :=
  Differentiable ℂ w ∧ ∀ N : ℕ, ∃ C ≥ 0,
    (∀ z : ℂ, z.re ≤ 0 → (1 + ‖z‖) ^ N * Real.exp (a * z.re) * ‖w z‖ ≤ C) ∧
    (∀ z : ℂ, 0 ≤ z.re → (1 + ‖z‖) ^ N * Real.exp (a₀ * z.re) * ‖w z‖ ≤ C)

/-- Unfolding characterization of `IsOneSidedPaleyWienerOn w a₀ a`. -/
@[simp, grind =]
theorem isOneSidedPaleyWienerOn_iff {w : ℂ → ℂ} {a₀ a : ℝ} :
    IsOneSidedPaleyWienerOn w a₀ a ↔
      Differentiable ℂ w ∧ ∀ N : ℕ, ∃ C ≥ 0,
        (∀ z : ℂ, z.re ≤ 0 → (1 + ‖z‖) ^ N * Real.exp (a * z.re) * ‖w z‖ ≤ C) ∧
        (∀ z : ℂ, 0 ≤ z.re → (1 + ‖z‖) ^ N * Real.exp (a₀ * z.re) * ‖w z‖ ≤ C) := Iff.rfl

/-- Existential one-sided Paley--Wiener class $\mathcal{Y} = \bigcup_{0 < a_0 \le a}
\mathcal{Y}_{a_0, a}$. -/
def IsOneSidedPaleyWiener (w : ℂ → ℂ) : Prop :=
  Differentiable ℂ w ∧ ∃ a₀ > 0, ∃ a ≥ a₀, ∀ N : ℕ, ∃ C ≥ 0,
    (∀ z : ℂ, z.re ≤ 0 → (1 + ‖z‖) ^ N * Real.exp (a * z.re) * ‖w z‖ ≤ C) ∧
    (∀ z : ℂ, 0 ≤ z.re → (1 + ‖z‖) ^ N * Real.exp (a₀ * z.re) * ‖w z‖ ≤ C)

/-- Unfolding characterization of `IsOneSidedPaleyWiener w`. -/
@[simp, grind =]
theorem isOneSidedPaleyWiener_iff {w : ℂ → ℂ} :
    IsOneSidedPaleyWiener w ↔
      Differentiable ℂ w ∧ ∃ a₀ > 0, ∃ a ≥ a₀, ∀ N : ℕ, ∃ C ≥ 0,
        (∀ z : ℂ, z.re ≤ 0 → (1 + ‖z‖) ^ N * Real.exp (a * z.re) * ‖w z‖ ≤ C) ∧
        (∀ z : ℂ, 0 ≤ z.re → (1 + ‖z‖) ^ N * Real.exp (a₀ * z.re) * ‖w z‖ ≤ C) := Iff.rfl

/-- `IsOneSidedPaleyWiener w` holds if and only if `IsOneSidedPaleyWienerOn w a₀ a` holds for
some $0 < a_0 \le a$. -/
theorem isOneSidedPaleyWiener_iff_exists_on {w : ℂ → ℂ} :
    IsOneSidedPaleyWiener w ↔ ∃ a₀ > 0, ∃ a ≥ a₀, IsOneSidedPaleyWienerOn w a₀ a :=
  ⟨fun ⟨hw, a₀, ha₀, a, ha, hb⟩ ↦ ⟨a₀, ha₀, a, ha, hw, hb⟩,
   fun ⟨a₀, ha₀, a, ha, hw, hb⟩ ↦ ⟨hw, a₀, ha₀, a, ha, hb⟩⟩

/-- The zero function satisfies `IsOneSidedPaleyWienerOn 0 a₀ a` for every
$a_0, a \in \mathbb{R}$. -/
lemma isOneSidedPaleyWienerOn_zero (a₀ a : ℝ) : IsOneSidedPaleyWienerOn 0 a₀ a :=
  ⟨differentiable_const 0, fun _ ↦ ⟨0, le_rfl, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩⟩

/-- Monotonicity of `IsOneSidedPaleyWienerOn` under enlarging $[a_0, a] \subseteq [b_0, b]$. -/
lemma IsOneSidedPaleyWienerOn.mono {w : ℂ → ℂ} {a₀ a b₀ b : ℝ}
    (hw : IsOneSidedPaleyWienerOn w a₀ a) (h₀ : b₀ ≤ a₀) (h₁ : a ≤ b) :
    IsOneSidedPaleyWienerOn w b₀ b := by
  refine ⟨hw.1, fun N ↦ ?_⟩
  obtain ⟨C, hC0, hleft, hright⟩ := hw.2 N
  exact ⟨C, hC0,
    fun z hz ↦ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right h₁ hz)) (by positivity))
      (norm_nonneg _)).trans (hleft z hz),
    fun z hz ↦ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h₀ hz)) (by positivity))
      (norm_nonneg _)).trans (hright z hz)⟩

/-- Pointwise addition preserves `IsOneSidedPaleyWienerOn` on a common interval $[a_0, a]$. -/
lemma IsOneSidedPaleyWienerOn.add {w₁ w₂ : ℂ → ℂ} {a₀ a : ℝ}
    (hw₁ : IsOneSidedPaleyWienerOn w₁ a₀ a) (hw₂ : IsOneSidedPaleyWienerOn w₂ a₀ a) :
    IsOneSidedPaleyWienerOn (w₁ + w₂) a₀ a := by
  refine ⟨hw₁.1.add hw₂.1, fun N ↦ ?_⟩
  obtain ⟨C₁, hC₁, hl₁, hr₁⟩ := hw₁.2 N
  obtain ⟨C₂, hC₂, hl₂, hr₂⟩ := hw₂.2 N
  exact ⟨C₁ + C₂, add_nonneg hC₁ hC₂,
    fun z hz ↦ (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
      ((mul_add _ _ _).le.trans (add_le_add (hl₁ z hz) (hl₂ z hz))),
    fun z hz ↦ (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
      ((mul_add _ _ _).le.trans (add_le_add (hr₁ z hz) (hr₂ z hz)))⟩

/-- Complex scalar multiplication preserves `IsOneSidedPaleyWienerOn` on $[a_0, a]$. -/
lemma IsOneSidedPaleyWienerOn.smul (c : ℂ) {w : ℂ → ℂ} {a₀ a : ℝ}
    (hw : IsOneSidedPaleyWienerOn w a₀ a) : IsOneSidedPaleyWienerOn (c • w) a₀ a := by
  refine ⟨hw.1.const_smul c, fun N ↦ ?_⟩
  obtain ⟨C, hC, hl, hr⟩ := hw.2 N
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul]
    linarith [mul_le_mul_of_nonneg_left (hl z hz) (norm_nonneg c)]
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul]
    linarith [mul_le_mul_of_nonneg_left (hr z hz) (norm_nonneg c)]

/-- Pointwise subtraction preserves `IsOneSidedPaleyWienerOn` on a common interval $[a_0, a]$. -/
lemma IsOneSidedPaleyWienerOn.sub {w₁ w₂ : ℂ → ℂ} {a₀ a : ℝ}
    (hw₁ : IsOneSidedPaleyWienerOn w₁ a₀ a) (hw₂ : IsOneSidedPaleyWienerOn w₂ a₀ a) :
    IsOneSidedPaleyWienerOn (w₁ - w₂) a₀ a := by
  have heq : w₁ - w₂ = w₁ + (-1 : ℂ) • w₂ := by ext z; simp [sub_eq_add_neg]
  rw [heq]; exact hw₁.add (hw₂.smul (-1))

/-- Pointwise multiplication of one-sided Paley--Wiener functions adds their support-interval
endpoints: $\mathcal{Y}_{a_0, b_0} \cdot \mathcal{Y}_{a_1, b_1} \subseteq
\mathcal{Y}_{a_0 + a_1, b_0 + b_1}$. -/
theorem IsOneSidedPaleyWienerOn.mul {w₁ w₂ : ℂ → ℂ} {a₀ b₀ a₁ b₁ : ℝ}
    (hw₁ : IsOneSidedPaleyWienerOn w₁ a₀ b₀) (hw₂ : IsOneSidedPaleyWienerOn w₂ a₁ b₁) :
    IsOneSidedPaleyWienerOn (w₁ * w₂) (a₀ + a₁) (b₀ + b₁) := by
  refine ⟨hw₁.1.mul hw₂.1, fun N ↦ ?_⟩
  obtain ⟨C₁, hC₁, hl₁, hr₁⟩ := hw₁.2 N
  obtain ⟨C₂, hC₂, hl₂, hr₂⟩ := hw₂.2 0
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · calc (1 + ‖z‖) ^ N * Real.exp ((b₀ + b₁) * z.re) * ‖(w₁ * w₂) z‖
      _ = ((1 + ‖z‖) ^ N * Real.exp (b₀ * z.re) * ‖w₁ z‖) *
            ((1 + ‖z‖) ^ 0 * Real.exp (b₁ * z.re) * ‖w₂ z‖) := by
        rw [Pi.mul_apply, norm_mul, add_mul, Real.exp_add, pow_zero, one_mul]; ring
      _ ≤ C₁ * C₂ := mul_le_mul (hl₁ z hz) (hl₂ z hz) (by positivity) hC₁
  · calc (1 + ‖z‖) ^ N * Real.exp ((a₀ + a₁) * z.re) * ‖(w₁ * w₂) z‖
      _ = ((1 + ‖z‖) ^ N * Real.exp (a₀ * z.re) * ‖w₁ z‖) *
            ((1 + ‖z‖) ^ 0 * Real.exp (a₁ * z.re) * ‖w₂ z‖) := by
        rw [Pi.mul_apply, norm_mul, add_mul, Real.exp_add, pow_zero, one_mul]; ring
      _ ≤ C₁ * C₂ := mul_le_mul (hr₁ z hz) (hr₂ z hz) (by positivity) hC₁

/-- Schwarz reflection $z \mapsto \overline{w(\overline{z})}$ preserves
`IsOneSidedPaleyWienerOn` with identical interval parameters $(a_0, a)$. -/
theorem IsOneSidedPaleyWienerOn.schwarzReflect {w : ℂ → ℂ} {a₀ a : ℝ}
    (hw : IsOneSidedPaleyWienerOn w a₀ a) :
    IsOneSidedPaleyWienerOn (PaleyWiener.schwarzReflect w) a₀ a := by
  refine ⟨differentiable_schwarzReflect hw.1, fun N ↦ ?_⟩
  obtain ⟨C, hC, hl, hr⟩ := hw.2 N
  exact ⟨C, hC, fun z hz ↦ by simpa [PaleyWiener.schwarzReflect] using hl (Star.star z) hz,
    fun z hz ↦ by simpa [PaleyWiener.schwarzReflect] using hr (Star.star z) hz⟩

/-- Pointwise multiplication preserves `IsOneSidedPaleyWiener`. -/
theorem IsOneSidedPaleyWiener.mul {w₁ w₂ : ℂ → ℂ} (hw₁ : IsOneSidedPaleyWiener w₁)
    (hw₂ : IsOneSidedPaleyWiener w₂) : IsOneSidedPaleyWiener (w₁ * w₂) := by
  rw [isOneSidedPaleyWiener_iff_exists_on] at hw₁ hw₂ ⊢
  obtain ⟨a₀₁, ha₀₁, a₁, ha₁, h₁⟩ := hw₁
  obtain ⟨a₀₂, ha₀₂, a₂, ha₂, h₂⟩ := hw₂
  exact ⟨a₀₁ + a₀₂, add_pos ha₀₁ ha₀₂, a₁ + a₂, add_le_add ha₁ ha₂, h₁.mul h₂⟩

/-- Schwarz reflection preserves `IsOneSidedPaleyWiener`. -/
theorem IsOneSidedPaleyWiener.schwarzReflect {w : ℂ → ℂ} (hw : IsOneSidedPaleyWiener w) :
    IsOneSidedPaleyWiener (PaleyWiener.schwarzReflect w) := by
  rw [isOneSidedPaleyWiener_iff_exists_on] at hw ⊢
  obtain ⟨a₀, ha₀, a, ha, h⟩ := hw
  exact ⟨a₀, ha₀, a, ha, h.schwarzReflect⟩

/-- The complex vector space $\mathcal{Y}$ of one-sided Paley--Wiener entire functions as a
`Submodule ℂ (ℂ → ℂ)`. -/
noncomputable def oneSidedPaleyWienerSubmodule : Submodule ℂ (ℂ → ℂ) where
  carrier := {w | IsOneSidedPaleyWiener w}
  zero_mem' := isOneSidedPaleyWiener_iff_exists_on.mpr
    ⟨1, zero_lt_one, 1, le_rfl, isOneSidedPaleyWienerOn_zero 1 1⟩
  add_mem' hw₁ hw₂ := by
    change IsOneSidedPaleyWiener _ at hw₁ hw₂ ⊢
    rw [isOneSidedPaleyWiener_iff_exists_on] at hw₁ hw₂ ⊢
    obtain ⟨a₀₁, ha₀₁, a₁, ha₁, h₁⟩ := hw₁
    obtain ⟨a₀₂, ha₀₂, a₂, ha₂, h₂⟩ := hw₂
    exact ⟨min a₀₁ a₀₂, lt_min ha₀₁ ha₀₂, max a₁ a₂,
      (min_le_left _ _).trans (ha₁.trans (le_max_left _ _)),
      (h₁.mono (min_le_left _ _) (le_max_left _ _)).add
        (h₂.mono (min_le_right _ _) (le_max_right _ _))⟩
  smul_mem' c _ hw := by
    change IsOneSidedPaleyWiener _ at hw ⊢
    rw [isOneSidedPaleyWiener_iff_exists_on] at hw ⊢
    obtain ⟨a₀, ha₀, a, ha, h⟩ := hw
    exact ⟨a₀, ha₀, a, ha, h.smul c⟩

/-- Membership in `oneSidedPaleyWienerSubmodule` is equivalent to `IsOneSidedPaleyWiener`. -/
@[simp, grind =]
theorem mem_oneSidedPaleyWienerSubmodule_iff {w : ℂ → ℂ} :
    w ∈ oneSidedPaleyWienerSubmodule ↔ IsOneSidedPaleyWiener w := Iff.rfl

/-- Type alias for the complex vector space $\mathcal{Y}$ of one-sided Paley--Wiener entire
functions. -/
abbrev OneSidedPaleyWienerSpace : Type := oneSidedPaleyWienerSubmodule

/-- Iterated differentiation commutes with real translation:
$\frac{\mathrm{d}^m}{\mathrm{d}x^m} f(x + c) = f^{(m)}(x + c)$. -/
lemma iteratedDeriv_shift_eq (m : ℕ) (f : ℝ → ℂ) (c x : ℝ) :
    iteratedDeriv m (fun y ↦ f (y + c)) x = iteratedDeriv m f (x + c) := by
  induction m generalizing f x with
  | zero => rfl
  | succ m ih =>
    have hd : _root_.deriv (fun y ↦ f (y + c)) = fun y ↦ _root_.deriv f (y + c) :=
      funext fun y ↦ deriv_comp_add_const f c y
    rw [iteratedDeriv_succ', hd, ih (_root_.deriv f) x, ← iteratedDeriv_succ']

/-- Core centered exponential-polynomial bound on `oneSidedLaplace f` in terms of
`derivSupSeminorm 0 f` and `derivSupSeminorm N f`. -/
lemma norm_oneSidedLaplace_le_centered {f : ℝ → ℂ} {a₀ a : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a)
    (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : IsSupportedOnIcc f a₀ a) (N : ℕ) (z : ℂ) :
    (1 + ‖z‖) ^ N * ‖oneSidedLaplace f z‖ ≤
      (4 * Real.pi) ^ N * (a - a₀) *
        (derivSupSeminorm 0 f + (2 * Real.pi)⁻¹ ^ N * derivSupSeminorm N f) *
        Real.exp (-((a₀ + a) / 2) * z.re + ((a - a₀) / 2) * |z.re|) := by
  let c : ℝ := (a₀ + a) / 2
  let R : ℝ := (a - a₀) / 2
  have hR : 0 ≤ R := by dsimp [R]; linarith
  let g : ℝ → ℂ := fun x ↦ f (x + c)
  have hg_supp : IsSupportedInIcc R g := fun x hx ↦ hf_supp (x + c) fun hmem ↦ hx.not_ge <|
    abs_le.mpr ⟨by dsimp [c, R] at *; linarith [hmem.1], by dsimp [c, R] at *; linarith [hmem.2]⟩
  have hg_smooth_top : ContDiff ℝ ∞ g := hf_smooth.comp (contDiff_id.add contDiff_const)
  have hint_bound : ∀ m : ℕ, (∫ x in Icc (-R) R, ‖iteratedDeriv m g x‖) ≤
      (a - a₀) * derivSupSeminorm m f := fun m ↦ by
    have hcont_m : Continuous (fun x : ℝ ↦ ‖iteratedDeriv m g x‖) :=
      continuous_norm.comp (hg_smooth_top.continuous_iteratedDeriv m (by simp))
    have hmono := setIntegral_mono_on (s := Icc (-R) R)
      (hcont_m.continuousOn.integrableOn_compact isCompact_Icc)
      (integrableOn_const (μ := volume) (C := derivSupSeminorm m f)
        (hs := (measure_Icc_lt_top (a := -R) (b := R)).ne))
      measurableSet_Icc fun x _ ↦ by
        change ‖iteratedDeriv m (fun y ↦ f (y + c)) x‖ ≤ derivSupSeminorm m f
        rw [iteratedDeriv_shift_eq m f c x]
        exact norm_iteratedDeriv_le_derivSupSeminorm hf_smooth hf_supp.hasCompactSupport m (x + c)
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith)] at hmono
    have hlen : R - -R = a - a₀ := by dsimp [R]; ring
    simpa [smul_eq_mul, hlen] using hmono
  let ζ : ℂ := z / (2 * Real.pi * Complex.I)
  have hnorm_z : ‖z‖ = 2 * Real.pi * ‖ζ‖ := by
    dsimp [ζ]; rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      mul_div_cancel₀ _ (by positivity)]
  have hpow_z : (1 + ‖z‖) ^ N ≤ (2 * Real.pi) ^ N * (1 + ‖ζ‖) ^ N := by
    rw [← mul_pow]; gcongr; rw [hnorm_z]; nlinarith [norm_nonneg ζ, Real.two_le_pi]
  have him_ζ : 2 * Real.pi * R * |ζ.im| = R * |z.re| := by
    have hζ_eq : ζ = -(z * Complex.I) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
      dsimp [ζ]; push_cast
      have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      field_simp [hpi, Complex.I_ne_zero]; ring_nf; simp
    have him : ζ.im = -z.re / (2 * Real.pi) := by
      rw [hζ_eq, mul_comm, Complex.im_ofReal_mul]
      simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, mul_zero, Complex.I_im, mul_one,
        div_eq_mul_inv, mul_inv_rev]
      ring
    rw [him, abs_div, abs_neg, abs_of_pos Real.two_pi_pos]; field_simp [Real.two_pi_pos.ne']
  rw [oneSidedLaplace_eq_exp_mul_fourierLaplaceInterval ha₀ hf_supp z, norm_mul,
    Complex.norm_exp]
  have hre_exp : (-(c : ℂ) * z).re = -c * z.re := by simp
  rw [hre_exp]
  have hpw := one_add_norm_pow_mul_fourierLaplaceInterval_le hR hg_supp
    (hg_smooth_top.of_le (by simp) : ContDiff ℝ N g) ζ
  rw [him_ζ] at hpw
  have hpw' : (1 + ‖ζ‖) ^ N * ‖fourierLaplaceInterval R g ζ‖ ≤
      (2 : ℝ) ^ N * (a - a₀) *
        (derivSupSeminorm 0 f + (2 * Real.pi)⁻¹ ^ N * derivSupSeminorm N f) *
        Real.exp (R * |z.re|) := by
    refine hpw.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    calc (2 : ℝ) ^ N * ((∫ x in Icc (-R) R, ‖iteratedDeriv 0 g x‖) +
          (2 * Real.pi)⁻¹ ^ N * ∫ x in Icc (-R) R, ‖iteratedDeriv N g x‖)
      _ ≤ (2 : ℝ) ^ N * ((a - a₀) * derivSupSeminorm 0 f +
            (2 * Real.pi)⁻¹ ^ N * ((a - a₀) * derivSupSeminorm N f)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hint_bound 0)
          (mul_le_mul_of_nonneg_left (hint_bound N) (by positivity))) (by positivity)
      _ = (2 : ℝ) ^ N * (a - a₀) *
            (derivSupSeminorm 0 f + (2 * Real.pi)⁻¹ ^ N * derivSupSeminorm N f) := by ring
  have h4pi : (2 * Real.pi) ^ N * (2 : ℝ) ^ N = (4 * Real.pi) ^ N := by rw [← mul_pow]; ring_nf
  calc (1 + ‖z‖) ^ N * (Real.exp (-c * z.re) * ‖fourierLaplaceInterval R g ζ‖)
    _ = Real.exp (-c * z.re) * ((1 + ‖z‖) ^ N * ‖fourierLaplaceInterval R g ζ‖) := by ring
    _ ≤ Real.exp (-c * z.re) *
          ((2 * Real.pi) ^ N * ((1 + ‖ζ‖) ^ N * ‖fourierLaplaceInterval R g ζ‖)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow_z (norm_nonneg _)
    _ ≤ Real.exp (-c * z.re) * ((2 * Real.pi) ^ N * ((2 : ℝ) ^ N * (a - a₀) *
          (derivSupSeminorm 0 f + (2 * Real.pi)⁻¹ ^ N * derivSupSeminorm N f) *
          Real.exp (R * |z.re|))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpw' (by positivity))
        (Real.exp_nonneg _)
    _ = (4 * Real.pi) ^ N * (a - a₀) *
          (derivSupSeminorm 0 f + (2 * Real.pi)⁻¹ ^ N * derivSupSeminorm N f) *
          Real.exp (-c * z.re + R * |z.re|) := by
      rw [Real.exp_add, ← h4pi]; ring

/-- Quantitative left half-plane Paley--Wiener bound on `oneSidedLaplace f`. -/
theorem norm_oneSidedLaplace_left_le {f : ℝ → ℂ} {a₀ a : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a)
    (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : IsSupportedOnIcc f a₀ a) (N : ℕ)
    {z : ℂ} (hz : z.re ≤ 0) :
    (1 + ‖z‖) ^ N * Real.exp (a * z.re) * ‖oneSidedLaplace f z‖ ≤
      (4 * Real.pi) ^ N * (a - a₀) *
        (derivSupSeminorm 0 f + (2 * Real.pi)⁻¹ ^ N * derivSupSeminorm N f) := by
  have hexp0 : Real.exp (a * z.re) *
      Real.exp (-((a₀ + a) / 2) * z.re + ((a - a₀) / 2) * |z.re|) = 1 := by
    rw [abs_of_nonpos hz, ← Real.exp_add]
    have h0 : a * z.re + (-((a₀ + a) / 2) * z.re + ((a - a₀) / 2) * -z.re) = 0 := by ring
    rw [h0, Real.exp_zero]
  have hm := mul_le_mul_of_nonneg_left
    (norm_oneSidedLaplace_le_centered ha₀ ha hf_smooth hf_supp N z) (Real.exp_nonneg (a * z.re))
  calc (1 + ‖z‖) ^ N * Real.exp (a * z.re) * ‖oneSidedLaplace f z‖
    _ = Real.exp (a * z.re) * ((1 + ‖z‖) ^ N * ‖oneSidedLaplace f z‖) := by ring
    _ ≤ _ := hm
    _ = (4 * Real.pi) ^ N * (a - a₀) *
          (derivSupSeminorm 0 f + (2 * Real.pi)⁻¹ ^ N * derivSupSeminorm N f) *
          (Real.exp (a * z.re) *
            Real.exp (-((a₀ + a) / 2) * z.re + ((a - a₀) / 2) * |z.re|)) := by ring
    _ = _ := by rw [hexp0, mul_one]

/-- Quantitative right half-plane Paley--Wiener bound on `oneSidedLaplace f`. -/
theorem norm_oneSidedLaplace_right_le {f : ℝ → ℂ} {a₀ a : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a)
    (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : IsSupportedOnIcc f a₀ a) (N : ℕ)
    {z : ℂ} (hz : 0 ≤ z.re) :
    (1 + ‖z‖) ^ N * Real.exp (a₀ * z.re) * ‖oneSidedLaplace f z‖ ≤
      (4 * Real.pi) ^ N * (a - a₀) *
        (derivSupSeminorm 0 f + (2 * Real.pi)⁻¹ ^ N * derivSupSeminorm N f) := by
  have hexp0 : Real.exp (a₀ * z.re) *
      Real.exp (-((a₀ + a) / 2) * z.re + ((a - a₀) / 2) * |z.re|) = 1 := by
    rw [abs_of_nonneg hz, ← Real.exp_add]
    have h0 : a₀ * z.re + (-((a₀ + a) / 2) * z.re + ((a - a₀) / 2) * z.re) = 0 := by ring
    rw [h0, Real.exp_zero]
  have hm := mul_le_mul_of_nonneg_left
    (norm_oneSidedLaplace_le_centered ha₀ ha hf_smooth hf_supp N z) (Real.exp_nonneg (a₀ * z.re))
  calc (1 + ‖z‖) ^ N * Real.exp (a₀ * z.re) * ‖oneSidedLaplace f z‖
    _ = Real.exp (a₀ * z.re) * ((1 + ‖z‖) ^ N * ‖oneSidedLaplace f z‖) := by ring
    _ ≤ _ := hm
    _ = (4 * Real.pi) ^ N * (a - a₀) *
          (derivSupSeminorm 0 f + (2 * Real.pi)⁻¹ ^ N * derivSupSeminorm N f) *
          (Real.exp (a₀ * z.re) *
            Real.exp (-((a₀ + a) / 2) * z.re + ((a - a₀) / 2) * |z.re|)) := by ring
    _ = _ := by rw [hexp0, mul_one]

/-- Forward one-sided Paley--Wiener theorem: if $0 < a_0 \le a$ and $f : \mathbb{R} \to \mathbb{C}$
is smooth and supported on $[a_0, a]$, then `oneSidedLaplace f` belongs to
`IsOneSidedPaleyWienerOn` on $[a_0, a]$. -/
theorem isOneSidedPaleyWienerOn_oneSidedLaplace {f : ℝ → ℂ} {a₀ a : ℝ} (ha₀ : 0 < a₀)
    (ha : a₀ ≤ a) (hf_smooth : ContDiff ℝ ∞ f) (hf_supp : IsSupportedOnIcc f a₀ a) :
    IsOneSidedPaleyWienerOn (oneSidedLaplace f) a₀ a := by
  refine ⟨?_, fun N ↦ ?_⟩
  · have heq : oneSidedLaplace f = fun z : ℂ ↦
        Complex.exp (-(((a₀ + a) / 2 : ℝ) : ℂ) * z) *
          fourierLaplaceInterval ((a - a₀) / 2) (fun x ↦ f (x + (a₀ + a) / 2))
            (z / (2 * Real.pi * Complex.I)) :=
      funext (oneSidedLaplace_eq_exp_mul_fourierLaplaceInterval ha₀ hf_supp)
    rw [heq]
    have hdiff_fl := differentiable_fourierLaplaceInterval ((a - a₀) / 2)
      (fun x ↦ f (x + (a₀ + a) / 2))
    exact (by fun_prop : Differentiable ℂ fun z : ℂ ↦
      Complex.exp (-(((a₀ + a) / 2 : ℝ) : ℂ) * z)).mul
      (hdiff_fl.comp (differentiable_id.div_const _))
  · refine ⟨(4 * Real.pi) ^ N * (a - a₀) *
      (derivSupSeminorm 0 f + (2 * Real.pi)⁻¹ ^ N * derivSupSeminorm N f), ?_,
      fun _ hz ↦ norm_oneSidedLaplace_left_le ha₀ ha hf_smooth hf_supp N hz,
      fun _ hz ↦ norm_oneSidedLaplace_right_le ha₀ ha hf_smooth hf_supp N hz⟩
    have h0 := derivSupSeminorm_nonneg hf_smooth hf_supp.hasCompactSupport 0
    have hN := derivSupSeminorm_nonneg hf_smooth hf_supp.hasCompactSupport N
    have hsub : 0 ≤ a - a₀ := sub_nonneg.mpr ha
    positivity

/-- For every test function $\varphi \in \mathcal{D}(\mathbb{R}_+, \mathbb{C})$, its one-sided
Laplace transform `oneSidedLaplace φ` satisfies `IsOneSidedPaleyWiener`. -/
lemma isOneSidedPaleyWiener_oneSidedLaplace (φ : 𝓓(posHalfLine, ℂ)) :
    IsOneSidedPaleyWiener (oneSidedLaplace φ) := by
  obtain ⟨a₀, ha₀, a, ha, hsupp⟩ := exists_isSupportedOnIcc_of_posTest φ
  exact isOneSidedPaleyWiener_iff_exists_on.mpr
    ⟨a₀, ha₀, a, ha, isOneSidedPaleyWienerOn_oneSidedLaplace ha₀ ha φ.contDiff hsupp⟩

/-- The one-sided Laplace transform of `posBump12` belongs to `IsOneSidedPaleyWienerOn` on
$[1, 2]$. -/
theorem isOneSidedPaleyWienerOn_posBump12 :
    IsOneSidedPaleyWienerOn (oneSidedLaplace posBump12) 1 2 :=
  isOneSidedPaleyWienerOn_oneSidedLaplace zero_lt_one one_le_two contDiff_posBump12
    isSupportedOnIcc_posBump12

/-- The one-sided Laplace transform of `posBump12` is nonzero at $0$. -/
lemma oneSidedLaplace_posBump12_zero_ne_zero : oneSidedLaplace posBump12 0 ≠ 0 := by
  rw [oneSidedLaplace_eq_integral_of_isSupportedOnIcc zero_lt_one isSupportedOnIcc_posBump12]
  simp only [neg_zero, zero_mul, Complex.exp_zero, one_mul]
  intro h0
  have hint := isSupportedOnIcc_posBump12.integrable_of_continuous contDiff_posBump12.continuous
  have hre : (∫ t : ℝ, (posBump12Bump t : ℝ)) = 0 := by
    have hc := Complex.reCLM.integral_comp_comm hint
    rw [h0] at hc
    simpa [posBump12_apply] using hc
  have hpos : 0 < ∫ t : ℝ, (posBump12Bump t : ℝ) := by
    have hint_r : Integrable (posBump12Bump : ℝ → ℝ) volume := by
      simpa [posBump12_apply] using Complex.reCLM.integrable_comp hint
    refine (integral_pos_iff_support_of_nonneg (fun t ↦ posBump12Bump.nonneg' t) hint_r).mpr ?_
    rw [posBump12Bump.support_eq, Real.volume_ball]
    exact ENNReal.ofReal_pos.mpr (by
      rw [posBump12Bump_rOut]
      norm_num)
  exact hpos.ne' hre

/-- The one-sided Laplace transform of `posBump12` is not identically zero. -/
lemma oneSidedLaplace_posBump12_ne_zero : oneSidedLaplace posBump12 ≠ 0 :=
  fun h ↦ oneSidedLaplace_posBump12_zero_ne_zero (congr_fun h 0)

/-- Non-triviality of `oneSidedPaleyWienerSubmodule` (and hence `OneSidedPaleyWienerSpace`). -/
instance instNontrivialOneSidedPaleyWienerSubmodule : Nontrivial oneSidedPaleyWienerSubmodule :=
  ⟨⟨⟨oneSidedLaplace posBump12, isOneSidedPaleyWiener_oneSidedLaplace posBump12Test⟩, 0,
    fun h ↦ oneSidedLaplace_posBump12_ne_zero (congr_arg Subtype.val h)⟩⟩

/-- The constant function $1$ fails `IsOneSidedPaleyWienerOn` on $[a_0, a]$ for all
$a_0, a \in \mathbb{R}$. -/
lemma not_isOneSidedPaleyWienerOn_const_one (a₀ a : ℝ) :
    ¬ IsOneSidedPaleyWienerOn (fun _ : ℂ ↦ (1 : ℂ)) a₀ a := by
  rintro ⟨_, hb⟩
  obtain ⟨C, _, hl, _⟩ := hb 1
  have h := hl (((C + 1 : ℝ) : ℂ) * Complex.I) (by simp)
  have hnorm : ‖((C + 1 : ℝ) : ℂ) * Complex.I‖ = |C + 1| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  simp only [pow_one, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Real.exp_zero, norm_one, hnorm] at h
  linarith [le_abs_self (C + 1)]

/-- The constant function $1$ does not belong to `IsOneSidedPaleyWiener`. -/
theorem not_isOneSidedPaleyWiener_const_one :
    ¬ IsOneSidedPaleyWiener (fun _ : ℂ ↦ (1 : ℂ)) := fun h ↦ by
  obtain ⟨a₀, _, a, _, hon⟩ := isOneSidedPaleyWiener_iff_exists_on.mp h
  exact not_isOneSidedPaleyWienerOn_const_one a₀ a hon

/-- Centering reduction: if `IsOneSidedPaleyWienerOn w a₀ a`, then
$\zeta \mapsto \mathrm{e}^{2\pi\mathrm{i}((a_0 + a)/2)\zeta} w(2\pi\mathrm{i}\zeta)$ belongs to
`IsRapidPaleyWiener ((a - a₀) / 2)`. -/
lemma isRapidPaleyWiener_centered_of_isOneSidedPaleyWienerOn {w : ℂ → ℂ} {a₀ a : ℝ}
    (hw : IsOneSidedPaleyWienerOn w a₀ a) :
    IsRapidPaleyWiener ((a - a₀) / 2) (fun ζ : ℂ ↦
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((a₀ + a) / 2 : ℝ) : ℂ) * ζ) *
        w (2 * (Real.pi : ℂ) * Complex.I * ζ)) := by
  intro k
  let c : ℝ := (a₀ + a) / 2
  let R : ℝ := (a - a₀) / 2
  obtain ⟨C, hC, hl, hr⟩ := hw.2 k
  have hdiff : Differentiable ℂ (fun ζ : ℂ ↦ ζ ^ k *
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) * ζ) *
        w (2 * (Real.pi : ℂ) * Complex.I * ζ))) :=
    (differentiable_id.pow k).mul
      ((Complex.differentiable_exp.comp (differentiable_id.const_mul _)).mul
        (hw.1.comp (differentiable_id.const_mul _)))
  refine ⟨hdiff, C, hC, fun ζ ↦ ?_⟩
  let z : ℂ := 2 * (Real.pi : ℂ) * Complex.I * ζ
  have hz_re : z.re = -2 * Real.pi * ζ.im := by dsimp [z]; simp
  have hnorm_le : ‖ζ‖ ≤ 1 + ‖z‖ := by
    have hz_norm : ‖z‖ = 2 * Real.pi * ‖ζ‖ := by
      dsimp [z]; simp [abs_of_pos Real.pi_pos]
    nlinarith [norm_nonneg ζ, Real.two_le_pi]
  have hpow : ‖ζ‖ ^ k ≤ (1 + ‖z‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) hnorm_le k
  have hexp_norm : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) * ζ)‖ =
      Real.exp (c * z.re) := by
    rw [Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) * ζ).re = c * z.re := by
      rw [hz_re]; simp; ring
    rw [hre]
  dsimp only
  rw [norm_mul, norm_pow, norm_mul, hexp_norm]
  rcases le_total z.re 0 with hz | hz
  · have hzeta_im : 0 ≤ ζ.im := by nlinarith [Real.pi_pos]
    have hc_eq : c * z.re = a * z.re + 2 * Real.pi * R * |ζ.im| := by
      rw [abs_of_nonneg hzeta_im, hz_re]; dsimp [c, R]; ring
    rw [hc_eq, Real.exp_add]
    calc ‖ζ‖ ^ k * (Real.exp (a * z.re) * Real.exp (2 * Real.pi * R * |ζ.im|) * ‖w z‖)
      _ ≤ (1 + ‖z‖) ^ k * (Real.exp (a * z.re) * Real.exp (2 * Real.pi * R * |ζ.im|) * ‖w z‖) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = ((1 + ‖z‖) ^ k * Real.exp (a * z.re) * ‖w z‖) *
            Real.exp (2 * Real.pi * R * |ζ.im|) := by ring
      _ ≤ C * Real.exp (2 * Real.pi * R * |ζ.im|) :=
        mul_le_mul_of_nonneg_right (hl z hz) (Real.exp_nonneg _)
  · have hzeta_im : ζ.im ≤ 0 := by nlinarith [Real.pi_pos]
    have hc_eq : c * z.re = a₀ * z.re + 2 * Real.pi * R * |ζ.im| := by
      rw [abs_of_nonpos hzeta_im, hz_re]; dsimp [c, R]; ring
    rw [hc_eq, Real.exp_add]
    calc ‖ζ‖ ^ k * (Real.exp (a₀ * z.re) * Real.exp (2 * Real.pi * R * |ζ.im|) * ‖w z‖)
      _ ≤ (1 + ‖z‖) ^ k * (Real.exp (a₀ * z.re) * Real.exp (2 * Real.pi * R * |ζ.im|) * ‖w z‖) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = ((1 + ‖z‖) ^ k * Real.exp (a₀ * z.re) * ‖w z‖) *
            Real.exp (2 * Real.pi * R * |ζ.im|) := by ring
      _ ≤ C * Real.exp (2 * Real.pi * R * |ζ.im|) :=
        mul_le_mul_of_nonneg_right (hr z hz) (Real.exp_nonneg _)

/-- Non-zero positive witness for `IsRapidPaleyWiener (1 / 2)` obtained by centering the one-sided
Laplace transform of `posBump12` on $[1, 2]$. -/
theorem isRapidPaleyWiener_centered_posBump12 :
    IsRapidPaleyWiener (1 / 2) (fun ζ : ℂ ↦
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (3 / 2 : ℂ) * ζ) *
        oneSidedLaplace posBump12 (2 * (Real.pi : ℂ) * Complex.I * ζ)) := by
  have h := isRapidPaleyWiener_centered_of_isOneSidedPaleyWienerOn isOneSidedPaleyWienerOn_posBump12
  have h1 : ((2 - 1 : ℝ) / 2) = 1 / 2 := by norm_num
  have h2 : (((1 + 2 : ℝ) / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) := by norm_num
  rwa [h1, h2] at h

end PaleyWiener

end OneSidedPaleyWienerBasic
