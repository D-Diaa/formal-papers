module

public import PaperLib.Analysis.FixedPoint.DifferenceCoordinates
public import PaperLib.Analysis.FixedPoint.SimplexMixing

/-!
# Adaptive $\gamma$-Safeguarding and Superlinear Order Preservation

This module formalizes adaptive $\gamma$-safeguarding for depth-$1$ Anderson acceleration and
perturbed Newton methods, branch invariants and sharp safeguarding bounds, safeguarded gain bounds,
and local superlinear order preservation (both pointwise and in set distance `Metric.infDist`),
together with concrete `EuclideanSpace ℝ (Fin 2)` positive witnesses and sharpness counterexamples.

## Main declarations

- `FixedPoint.adaptiveGammaPow`, `FixedPoint.adaptiveGamma`, `FixedPoint.safeguardedGain`,
  `FixedPoint.adaptiveGammaStepPow`, `FixedPoint.adaptiveGammaStep`: adaptive $\gamma$-safeguarding
  factor $\lambda_p(r, \eta, \gamma)$ with $\beta = \min(\eta, r)\,\eta^{p-1}$, safeguarded
  optimization gain $\tilde{\theta}$, and depth-$1$ safeguarded updates.
- `FixedPoint.adaptiveGammaPow_mem_Icc`, `FixedPoint.abs_adaptiveGammaPow_mul_le`,
  `FixedPoint.abs_adaptiveGammaPow_mul_eq`, `FixedPoint.not_abs_adaptiveGamma_mul_eq_of_ge_one`,
  `FixedPoint.safeguardedGain_le_one`, `FixedPoint.safeguardedGain_sq_eq`,
  `FixedPoint.div_le_safeguardedGain`: branch invariants, sharp
  $|\lambda \gamma| \le \beta / (1 - \beta)$ and exact equality for $0 < \lambda < 1$,
  $\gamma = 2$ failure of equality at $\lambda = 0$, and $(1 - r)/(1 + r) \le \tilde{\theta} \le 1$.
- `FixedPoint.norm_adaptiveGammaStepPow_sub_le`,
  `FixedPoint.infDist_adaptiveGammaStepPow_singleton_le`,
  `FixedPoint.infDist_adaptiveGammaStepPow_le`: superlinear order preservation of order
  $\mu \in (1, p]$ when $C \rho^{\mu - 1} < 1$ and $r \in (0, 1)$, singleton and general
  set-distance preservation for $p \ge \mu + 1$, concrete `EuclideanSpace ℝ (Fin 2)` witness, and
  $g(x) = 2x^2$ sharpness counterexample at $C \rho^{\mu - 1} = 1$.
-/

@[expose] public section

namespace FixedPoint

section AdaptiveGammaDefinitions

/-- Adaptive $\gamma$-safeguarding factor $\lambda_p(r, \eta, \gamma)$ with threshold
$\beta = \min(\eta, r)\,\eta^{p - 1}$. Returns $0$ when $\gamma = 0$ or $\gamma \ge 1$, clamps
$|\lambda \gamma|$ via $\beta / (1 + \mathrm{sgn}(\gamma)\,\beta)$ when
$|\gamma| / |1 - \gamma| > \beta$, and returns $1$ otherwise. -/
noncomputable def adaptiveGammaPow (p r η γ : ℝ) : ℝ :=
  let β := min η r * η ^ (p - 1)
  if γ = 0 ∨ 1 ≤ γ then 0
  else if |γ| / |1 - γ| > β then β / (γ * (β + if 0 < γ then 1 else -1))
  else 1

/-- Explicit formula unfolding `adaptiveGammaPow`. -/
lemma adaptiveGammaPow_def (p r η γ : ℝ) :
    adaptiveGammaPow p r η γ =
      let β := min η r * η ^ (p - 1)
      if γ = 0 ∨ 1 ≤ γ then 0
      else if |γ| / |1 - γ| > β then β / (γ * (β + if 0 < γ then 1 else -1))
      else 1 := rfl

/-- At $\gamma = 0$, `adaptiveGammaPow` vanishes identically. -/
@[simp, grind =]
lemma adaptiveGammaPow_zero_right (p r η : ℝ) : adaptiveGammaPow p r η 0 = 0 := by
  simp [adaptiveGammaPow_def]

/-- Whenever $\gamma \ge 1$, `adaptiveGammaPow` vanishes identically. -/
@[simp, grind =]
lemma adaptiveGammaPow_of_one_le {p r η γ : ℝ} (hγ : 1 ≤ γ) :
    adaptiveGammaPow p r η γ = 0 := by simp [adaptiveGammaPow_def, hγ]

/-- Whenever $r \ge 0$ and $\eta = 0$, `adaptiveGammaPow` vanishes identically. -/
@[simp, grind =]
lemma adaptiveGammaPow_zero_eta (p : ℝ) {r : ℝ} (hr : 0 ≤ r) (γ : ℝ) :
    adaptiveGammaPow p r 0 γ = 0 := by
  rw [adaptiveGammaPow_def]; simp only [min_eq_left hr, zero_mul]
  by_cases h0 : γ = 0 ∨ 1 ≤ γ
  · simp [h0]
  · have h1mγ : 1 - γ ≠ 0 := sub_ne_zero.mpr (not_le.mp (not_or.mp h0).2).ne'
    simp [h0, div_pos (abs_pos.mpr (not_or.mp h0).1) (abs_pos.mpr h1mγ)]

/-- Quadratic ($p = 2$) adaptive $\gamma$-safeguarding factor $\lambda(r, \eta, \gamma)$ with
$\beta = \min(\eta, r)\,\eta$. -/
noncomputable def adaptiveGamma (r η γ : ℝ) : ℝ := adaptiveGammaPow 2 r η γ

/-- Explicit formula unfolding `adaptiveGamma` to `adaptiveGammaPow 2`. -/
lemma adaptiveGamma_def (r η γ : ℝ) : adaptiveGamma r η γ = adaptiveGammaPow 2 r η γ := rfl

/-- At $\gamma = 0$, `adaptiveGamma` vanishes identically. -/
@[simp, grind =]
lemma adaptiveGamma_zero_right (r η : ℝ) : adaptiveGamma r η 0 = 0 := by simp [adaptiveGamma_def]

/-- Whenever $\gamma \ge 1$, `adaptiveGamma` vanishes identically. -/
@[simp, grind =]
lemma adaptiveGamma_of_one_le {r η γ : ℝ} (hγ : 1 ≤ γ) : adaptiveGamma r η γ = 0 := by
  simp [adaptiveGamma_def, hγ]

/-- Whenever $r \ge 0$ and $\eta = 0$, `adaptiveGamma` vanishes identically. -/
@[simp, grind =]
lemma adaptiveGamma_zero_eta {r : ℝ} (hr : 0 ≤ r) (γ : ℝ) : adaptiveGamma r 0 γ = 0 := by
  simp [adaptiveGamma_def, hr]

section VectorSpaceDefinitions

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Safeguarded depth-$1$ optimization gain
$\tilde{\theta}_B(w_{\mathrm{curr}}, w_{\mathrm{prev}}, \lambda) =
\|w_{\mathrm{curr}} - \lambda \gamma (w_{\mathrm{curr}} - w_{\mathrm{prev}})\|_B /
\|w_{\mathrm{curr}}\|_B$, where $\gamma = \mathrm{andersonOneWeight}(B, w_{\mathrm{curr}},
w_{\mathrm{prev}})$ (equal to $0$ when $\|w_{\mathrm{curr}}\|_B = 0$ by real division). -/
noncomputable def safeguardedGain (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (wCurr wPrev : E) (lam : ℝ) : ℝ :=
  formNorm B (wCurr - (lam * andersonOneWeight B wCurr wPrev) • (wCurr - wPrev)) /
    formNorm B wCurr

/-- Explicit formula unfolding `safeguardedGain`. -/
lemma safeguardedGain_def (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (wCurr wPrev : E) (lam : ℝ) :
    safeguardedGain B wCurr wPrev lam =
      formNorm B (wCurr - (lam * andersonOneWeight B wCurr wPrev) • (wCurr - wPrev)) /
        formNorm B wCurr := rfl

/-- At $w_{\mathrm{curr}} = 0$, `safeguardedGain` vanishes identically. -/
@[simp, grind =]
lemma safeguardedGain_zero_left (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (wPrev : E) (lam : ℝ) :
    safeguardedGain B 0 wPrev lam = 0 := by simp [safeguardedGain_def]

/-- At $\lambda = 0$, `safeguardedGain` simplifies to $\|w_{\mathrm{curr}}\|_B /
\|w_{\mathrm{curr}}\|_B$. -/
@[simp, grind =]
lemma safeguardedGain_zero_lam (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (wCurr wPrev : E) :
    safeguardedGain B wCurr wPrev 0 = formNorm B wCurr / formNorm B wCurr := by
  simp [safeguardedGain_def]

/-- At equal residuals $w_{\mathrm{prev}} = w_{\mathrm{curr}}$, `safeguardedGain` simplifies to
$\|w_{\mathrm{curr}}\|_B / \|w_{\mathrm{curr}}\|_B$. -/
@[simp, grind =]
lemma safeguardedGain_self (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (wCurr : E) (lam : ℝ) :
    safeguardedGain B wCurr wCurr lam = formNorm B wCurr / formNorm B wCurr := by
  simp [safeguardedGain_def]

/-- At $\lambda = 0$ with an inner-product form $B$ and $w_{\mathrm{curr}} \ne 0$,
`safeguardedGain` equals $1$. -/
lemma safeguardedGain_zero_lam_eq_one {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B)
    {wCurr : E} (hw : wCurr ≠ 0) (wPrev : E) : safeguardedGain B wCurr wPrev 0 = 1 := by
  rw [safeguardedGain_zero_lam, div_self ((formNorm_pos_iff hB).mpr hw).ne']

/-- At $\lambda = 1$, `safeguardedGain` coincides with the unsafeguarded depth-$1$ `andersonGain`
at weight $(1 - \gamma, \gamma)$. -/
lemma safeguardedGain_one_lam (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (wCurr wPrev : E) :
    safeguardedGain B wCurr wPrev 1 =
      andersonGain B ![wCurr, wPrev]
        ![1 - andersonOneWeight B wCurr wPrev, andersonOneWeight B wCurr wPrev] := by
  have hw : IsAffineWeight
      ![1 - andersonOneWeight B wCurr wPrev, andersonOneWeight B wCurr wPrev] := by
    simp [isAffineWeight_iff, Fin.sum_univ_two]
  have hcomb := affineComb_eq_sub_sum_sub ![wCurr, wPrev] hw
  simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ] at hcomb
  rw [safeguardedGain_def, andersonGain_def, one_mul, hcomb]; rfl

/-- Nonnegativity of `safeguardedGain`. -/
lemma safeguardedGain_nonneg (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (wCurr wPrev : E) (lam : ℝ) :
    0 ≤ safeguardedGain B wCurr wPrev lam :=
  div_nonneg (formNorm_nonneg B _) (formNorm_nonneg B _)

/-- Depth-$1$ adaptive $\gamma$-safeguarded Anderson / perturbed-Newton step of power $p$:
$(x_{\mathrm{curr}} + w_{\mathrm{curr}}) - \lambda \gamma ((x_{\mathrm{curr}} - x_{\mathrm{prev}})
+ (w_{\mathrm{curr}} - w_{\mathrm{prev}}))$, where $\eta = \|w_{\mathrm{curr}}\|_B /
\|w_{\mathrm{prev}}\|_B$, $\gamma = \mathrm{andersonOneWeight}(B, w_{\mathrm{curr}},
w_{\mathrm{prev}})$, and $\lambda = \mathrm{adaptiveGammaPow}(p, r, \eta, \gamma)$. -/
noncomputable def adaptiveGammaStepPow (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (p r : ℝ)
    (xCurr xPrev wCurr wPrev : E) : E :=
  let η := formNorm B wCurr / formNorm B wPrev
  let γ := andersonOneWeight B wCurr wPrev
  let lam := adaptiveGammaPow p r η γ
  (xCurr + wCurr) - (lam * γ) • ((xCurr - xPrev) + (wCurr - wPrev))

/-- Explicit formula unfolding `adaptiveGammaStepPow`. -/
lemma adaptiveGammaStepPow_def (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (p r : ℝ)
    (xCurr xPrev wCurr wPrev : E) :
    adaptiveGammaStepPow B p r xCurr xPrev wCurr wPrev =
      let η := formNorm B wCurr / formNorm B wPrev
      let γ := andersonOneWeight B wCurr wPrev
      let lam := adaptiveGammaPow p r η γ
      (xCurr + wCurr) - (lam * γ) • ((xCurr - xPrev) + (wCurr - wPrev)) := rfl

/-- At $w_{\mathrm{curr}} = 0$, `adaptiveGammaStepPow` leaves $x_{\mathrm{curr}}$ fixed. -/
@[simp, grind =]
lemma adaptiveGammaStepPow_zero_curr (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (p r : ℝ)
    (xCurr xPrev wPrev : E) : adaptiveGammaStepPow B p r xCurr xPrev 0 wPrev = xCurr := by
  have hγ : andersonOneWeight B 0 wPrev = 0 := by simp [andersonOneWeight_def]
  simp [adaptiveGammaStepPow_def, hγ]

/-- At equal residuals $w_{\mathrm{prev}} = w_{\mathrm{curr}}$, `adaptiveGammaStepPow` reduces
to the unsafeguarded step $x_{\mathrm{curr}} + w_{\mathrm{curr}}$. -/
@[simp, grind =]
lemma adaptiveGammaStepPow_self_residual (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (p r : ℝ)
    (xCurr xPrev wCurr : E) :
    adaptiveGammaStepPow B p r xCurr xPrev wCurr wCurr = xCurr + wCurr := by
  simp [adaptiveGammaStepPow_def]

/-- Quadratic ($p = 2$) depth-$1$ adaptive $\gamma$-safeguarded update. -/
noncomputable def adaptiveGammaStep (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (r : ℝ)
    (xCurr xPrev wCurr wPrev : E) : E := adaptiveGammaStepPow B 2 r xCurr xPrev wCurr wPrev

/-- Explicit formula unfolding `adaptiveGammaStep` to `adaptiveGammaStepPow B 2`. -/
lemma adaptiveGammaStep_def (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (r : ℝ) (xCurr xPrev wCurr wPrev : E) :
    adaptiveGammaStep B r xCurr xPrev wCurr wPrev =
      adaptiveGammaStepPow B 2 r xCurr xPrev wCurr wPrev := rfl

/-- At $w_{\mathrm{curr}} = 0$, `adaptiveGammaStep` leaves $x_{\mathrm{curr}}$ fixed. -/
@[simp, grind =]
lemma adaptiveGammaStep_zero_curr (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (r : ℝ) (xCurr xPrev wPrev : E) :
    adaptiveGammaStep B r xCurr xPrev 0 wPrev = xCurr := by simp [adaptiveGammaStep_def]

/-- At equal residuals $w_{\mathrm{prev}} = w_{\mathrm{curr}}$, `adaptiveGammaStep` reduces to
$x_{\mathrm{curr}} + w_{\mathrm{curr}}$. -/
@[simp, grind =]
lemma adaptiveGammaStep_self_residual (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (r : ℝ) (xCurr xPrev wCurr : E) :
    adaptiveGammaStep B r xCurr xPrev wCurr wCurr = xCurr + wCurr := by simp [adaptiveGammaStep_def]

/-- Fixed-point update expression: for $w = \mathrm{andersonResidual}(g, \cdot)$,
`adaptiveGammaStepPow` equals $g(x_{\mathrm{curr}}) - (\lambda \gamma)(g(x_{\mathrm{curr}}) -
g(x_{\mathrm{prev}}))$. -/
lemma adaptiveGammaStepPow_andersonResidual (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (p r : ℝ) (g : E → E)
    (xCurr xPrev : E) :
    adaptiveGammaStepPow B p r xCurr xPrev
        (andersonResidual g xCurr) (andersonResidual g xPrev) =
      g xCurr -
        (adaptiveGammaPow p r
            (formNorm B (andersonResidual g xCurr) / formNorm B (andersonResidual g xPrev))
            (andersonOneWeight B (andersonResidual g xCurr) (andersonResidual g xPrev)) *
          andersonOneWeight B (andersonResidual g xCurr) (andersonResidual g xPrev)) •
            (g xCurr - g xPrev) := by
  rw [adaptiveGammaStepPow_def]
  rw [show xCurr + andersonResidual g xCurr = g xCurr by rw [andersonResidual_apply]; abel,
    show (xCurr - xPrev) + (andersonResidual g xCurr - andersonResidual g xPrev) =
      g xCurr - g xPrev by simp only [andersonResidual_apply]; abel]

/-- Bridge expressing `adaptiveGammaStepPow` on `andersonResidual g` as an undamped `andersonStep`
with affine weights $(1 - \lambda \gamma, \lambda \gamma)$. -/
theorem adaptiveGammaStepPow_andersonResidual_eq_andersonStep (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (p r : ℝ)
    (g : E → E) (xCurr xPrev : E) :
    adaptiveGammaStepPow B p r xCurr xPrev
        (andersonResidual g xCurr) (andersonResidual g xPrev) =
      andersonStep g ![xCurr, xPrev]
        ![1 - adaptiveGammaPow p r
              (formNorm B (andersonResidual g xCurr) / formNorm B (andersonResidual g xPrev))
              (andersonOneWeight B (andersonResidual g xCurr) (andersonResidual g xPrev)) *
            andersonOneWeight B (andersonResidual g xCurr) (andersonResidual g xPrev),
          adaptiveGammaPow p r
              (formNorm B (andersonResidual g xCurr) / formNorm B (andersonResidual g xPrev))
              (andersonOneWeight B (andersonResidual g xCurr) (andersonResidual g xPrev)) *
            andersonOneWeight B (andersonResidual g xCurr) (andersonResidual g xPrev)] 1 := by
  rw [adaptiveGammaStepPow_andersonResidual, andersonStep_one, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [sub_smul, one_smul, smul_sub]; abel

/-- Bridge expressing `adaptiveGammaStepPow` on `andersonResidual g` in consecutive-difference
coordinates `andersonDiffStep`. -/
theorem adaptiveGammaStepPow_andersonResidual_eq_andersonDiffStep (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (p r : ℝ) (g : E → E) (xCurr xPrev : E) :
    adaptiveGammaStepPow B p r xCurr xPrev
        (andersonResidual g xCurr) (andersonResidual g xPrev) =
      andersonDiffStep g ![xPrev, xCurr]
        ![adaptiveGammaPow p r
            (formNorm B (andersonResidual g xCurr) / formNorm B (andersonResidual g xPrev))
            (andersonOneWeight B (andersonResidual g xCurr) (andersonResidual g xPrev)) *
          andersonOneWeight B (andersonResidual g xCurr) (andersonResidual g xPrev)] := by
  rw [adaptiveGammaStepPow_andersonResidual, andersonDiffStep_apply, Fin.sum_univ_one]; rfl

/-- Fixed-point invariance: if $g(x^*) = x^*$ and $x_{\mathrm{curr}} = x^*$, then
`adaptiveGammaStepPow` returns $x^*$. -/
theorem adaptiveGammaStepPow_eq_of_fixedPt (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (p r : ℝ) {g : E → E}
    {xStar : E} (hg : g xStar = xStar) (xPrev : E) :
    adaptiveGammaStepPow B p r xStar xPrev
        (andersonResidual g xStar) (andersonResidual g xPrev) = xStar := by
  rw [show andersonResidual g xStar = 0 by rw [andersonResidual_apply, hg, sub_self],
    adaptiveGammaStepPow_zero_curr]

end VectorSpaceDefinitions

end AdaptiveGammaDefinitions

section AdaptiveGammaBounds

private lemma rpow_sub_one_mul_self {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) :
    x ^ p = x ^ (p - 1) * x := by
  rcases hx.eq_or_lt with rfl | hpos
  · rw [Real.zero_rpow hp.ne', mul_zero]
  · calc
      x ^ p = x ^ ((p - 1) + 1) := by ring_nf
      _ = x ^ (p - 1) * x ^ (1 : ℝ) := Real.rpow_add hpos _ _
      _ = x ^ (p - 1) * x := by rw [Real.rpow_one]

private lemma rpow_le_rpow_sub_one_mul {x ρ μ : ℝ} (hx : 0 ≤ x) (hxρ : x ≤ ρ) (hμ : 1 < μ) :
    x ^ μ ≤ ρ ^ (μ - 1) * x := by
  rw [rpow_sub_one_mul_self hx (lt_trans zero_lt_one hμ)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx hxρ (sub_pos.mpr hμ).le) hx

private lemma safeguarding_beta_nonneg {p r η : ℝ} (hr : 0 ≤ r) (hη0 : 0 ≤ η) :
    0 ≤ min η r * η ^ (p - 1) :=
  mul_nonneg (le_min hη0 hr) (Real.rpow_nonneg hη0 _)

private lemma safeguarding_beta_lt_one {p r η : ℝ} (hp : 1 ≤ p) (hr : 0 ≤ r)
    (hη0 : 0 ≤ η) (hη1 : η < 1) : min η r * η ^ (p - 1) < 1 :=
  (mul_le_mul_of_nonneg_left (Real.rpow_le_one hη0 hη1.le (sub_nonneg.mpr hp))
    (le_min hη0 hr)).trans_lt (by simpa using lt_of_le_of_lt (min_le_left η r) hη1)

private lemma eta_mul_le_ratio {wCurr wPrev dCurr dPrev K₁ K₂ : ℝ} (hK₁ : 0 < K₁)
    (hwPrev : 0 < wPrev) (hwCurr : 0 ≤ wCurr) (hCurr : wCurr ≤ K₂ * dCurr)
    (hPrev : K₁ * dPrev ≤ wPrev) : (wCurr / wPrev) * dPrev ≤ (K₂ / K₁) * dCurr := by
  have h1 : K₁ * ((wCurr / wPrev) * dPrev) ≤ K₂ * dCurr :=
    (by ring : K₁ * ((wCurr / wPrev) * dPrev) = (wCurr / wPrev) * (K₁ * dPrev)).trans_le
      ((mul_le_mul_of_nonneg_left hPrev (div_nonneg hwCurr hwPrev.le)).trans
        ((div_mul_cancel₀ _ hwPrev.ne').le.trans hCurr))
  rw [show (K₂ / K₁) * dCurr = (K₂ * dCurr) / K₁ by ring, le_div_iff₀ hK₁]
  linarith

private lemma formNorm_sub_smul_sub_ge {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) (wCurr wPrev : E) {c : ℝ}
    (hc : c ≤ 1) :
    (1 - c) * formNorm B wCurr - |c| * formNorm B wPrev ≤
      formNorm B (wCurr - c • (wCurr - wPrev)) := by
  have hcomb : wCurr - c • (wCurr - wPrev) = (1 - c) • wCurr - (-c) • wPrev := by
    rw [sub_smul, one_smul, smul_sub, neg_smul]; abel
  rw [hcomb]
  have htri := formNorm_sub_formNorm_le hB ((1 - c) • wCurr) ((-c) • wPrev)
  rwa [formNorm_smul, formNorm_smul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hc)] at htri

/-- Unit-interval membership `adaptiveGammaPow p r η γ ∈ [0, 1]` for $p \ge 1$, $r \ge 0$, and
$\eta \in [0, 1)$. -/
theorem adaptiveGammaPow_mem_Icc {p r η : ℝ} (hp : 1 ≤ p) (hr : 0 ≤ r)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (γ : ℝ) : adaptiveGammaPow p r η γ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [adaptiveGammaPow_def]
  set β := min η r * η ^ (p - 1)
  have hβ0 : 0 ≤ β := safeguarding_beta_nonneg hr hη0
  have hβ1 : β < 1 := safeguarding_beta_lt_one hp hr hη0 hη1
  by_cases h0 : γ = 0 ∨ 1 ≤ γ
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have h1mγ : 0 < 1 - γ := sub_pos.mpr (not_le.mp (not_or.mp h0).2)
    by_cases hgt : |γ| / |1 - γ| > β
    · simp only [hgt, ↓reduceIte]
      by_cases hpos : 0 < γ
      · simp only [hpos, ↓reduceIte]
        have hmul := (lt_div_iff₀ h1mγ).mp
          (by simpa [abs_of_pos hpos, abs_of_pos h1mγ] using hgt : β < γ / (1 - γ))
        have hden : 0 < γ * (β + 1) := mul_pos hpos (by linarith)
        exact ⟨div_nonneg hβ0 hden.le, (div_le_one hden).mpr (by linarith)⟩
      · simp only [hpos, ↓reduceIte]
        have hneg : γ < 0 := lt_of_le_of_ne (not_lt.mp hpos) (not_or.mp h0).1
        have hmul := (lt_div_iff₀ h1mγ).mp
          (by simpa [abs_of_neg hneg, abs_of_pos h1mγ] using hgt : β < -γ / (1 - γ))
        have hden : 0 < γ * (β + -1) := mul_pos_of_neg_of_neg hneg (by linarith)
        exact ⟨div_nonneg hβ0 hden.le, (div_le_one hden).mpr (by linarith)⟩
    · simp [hgt]

/-- Nonnegativity of `adaptiveGammaPow` when $p \ge 1$, $r \ge 0$, and $\eta \in [0, 1)$. -/
theorem adaptiveGammaPow_nonneg {p r η : ℝ} (hp : 1 ≤ p) (hr : 0 ≤ r)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (γ : ℝ) : 0 ≤ adaptiveGammaPow p r η γ :=
  (adaptiveGammaPow_mem_Icc hp hr hη0 hη1 γ).1

/-- Upper bound `adaptiveGammaPow p r η γ ≤ 1` when $p \ge 1$, $r \ge 0$, and $\eta \in [0, 1)$. -/
theorem adaptiveGammaPow_le_one {p r η : ℝ} (hp : 1 ≤ p) (hr : 0 ≤ r)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (γ : ℝ) : adaptiveGammaPow p r η γ ≤ 1 :=
  (adaptiveGammaPow_mem_Icc hp hr hη0 hη1 γ).2

/-- Sharp safeguarding product bound: whenever $p \ge 1$, $r \ge 0$, and $\eta \in [0, 1)$, letting
$\beta = \min(\eta, r)\,\eta^{p - 1}$, one has
$|\mathrm{adaptiveGammaPow}(p, r, \eta, \gamma)\,\gamma| \le \beta / (1 - \beta)$. -/
theorem abs_adaptiveGammaPow_mul_le {p r η : ℝ} (hp : 1 ≤ p) (hr : 0 ≤ r)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (γ : ℝ) :
    |adaptiveGammaPow p r η γ * γ| ≤
      (min η r * η ^ (p - 1)) / (1 - min η r * η ^ (p - 1)) := by
  rw [adaptiveGammaPow_def]
  set β := min η r * η ^ (p - 1)
  have hβ0 : 0 ≤ β := safeguarding_beta_nonneg hr hη0
  have h1mβ : 0 < 1 - β := sub_pos.mpr (safeguarding_beta_lt_one hp hr hη0 hη1)
  by_cases h0 : γ = 0 ∨ 1 ≤ γ
  · simp [h0, div_nonneg hβ0 h1mβ.le]
  · simp only [h0, ↓reduceIte]
    have hne : γ ≠ 0 := (not_or.mp h0).1
    have h1mγ : 0 < 1 - γ := sub_pos.mpr (not_le.mp (not_or.mp h0).2)
    by_cases hgt : |γ| / |1 - γ| > β
    · simp only [hgt, ↓reduceIte]
      by_cases hpos : 0 < γ
      · simp only [hpos, ↓reduceIte]
        rw [show β / (γ * (β + 1)) * γ = β / (β + 1) by field_simp [hpos.ne'],
          abs_of_nonneg (div_nonneg hβ0 (by linarith))]
        exact div_le_div_of_nonneg_left hβ0 h1mβ (by linarith)
      · simp only [hpos, ↓reduceIte]
        have hmul : β / (γ * (β + -1)) * γ = -(β / (1 - β)) := by
          have hden : β + -1 ≠ 0 := by linarith
          field_simp [hne, hden]; ring
        rw [hmul, abs_neg, abs_of_nonneg (div_nonneg hβ0 h1mβ.le)]
    · simp only [hgt, ↓reduceIte, one_mul]
      have hle : |γ| ≤ β * (1 - γ) := by
        have := not_lt.mp hgt; rwa [abs_of_pos h1mγ, div_le_iff₀ h1mγ] at this
      have h1mγ_le : 1 - γ ≤ 1 + |γ| := by
        rcases le_total 0 γ with hγ0 | hγ0 <;>
          [rw [abs_of_nonneg hγ0]; rw [abs_of_nonpos hγ0]] <;> linarith
      exact (le_div_iff₀ h1mβ).mpr
        (by linarith [hle.trans (mul_le_mul_of_nonneg_left h1mγ_le hβ0)])

/-- Monotonicity corollary of `abs_adaptiveGammaPow_mul_le` when $\eta \le r < 1$ and $p \ge 1$:
$\beta = \eta^p \le r^p < 1$ and
$|\mathrm{adaptiveGammaPow}(p, r, \eta, \gamma)\,\gamma| \le \eta^p / (1 - r^p)$. -/
lemma abs_adaptiveGammaPow_mul_le_rpow {p r η : ℝ} (hp : 1 ≤ p) (hr1 : r < 1)
    (hη0 : 0 ≤ η) (hηr : η ≤ r) (γ : ℝ) :
    |adaptiveGammaPow p r η γ * γ| ≤ η ^ p / (1 - r ^ p) := by
  have hr0 : 0 ≤ r := hη0.trans hηr
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hβ_eq : min η r * η ^ (p - 1) = η ^ p := by
    rw [min_eq_left hηr, mul_comm, ← rpow_sub_one_mul_self hη0 hp0]
  have hηp_le : η ^ p ≤ r ^ p := Real.rpow_le_rpow hη0 hηr hp0.le
  have h1mrp : 0 < 1 - r ^ p := sub_pos.mpr (Real.rpow_lt_one hr0 hr1 hp0)
  have hle := abs_adaptiveGammaPow_mul_le hp hr0 hη0 (hηr.trans_lt hr1) γ
  rw [hβ_eq] at hle
  exact hle.trans (div_le_div_of_nonneg_left (Real.rpow_nonneg hη0 p) h1mrp (by linarith))

/-- Exact equality when $0 < \lambda < 1$: if $p \ge 1$, $r \ge 0$, $\eta \in [0, 1)$, and
$0 < \lambda < 1$ where $\lambda = \mathrm{adaptiveGammaPow}(p, r, \eta, \gamma)$, then
$|\lambda \gamma| = \beta / (1 + \mathrm{sgn}(\gamma)\,\beta)$ with
$\beta = \min(\eta, r)\,\eta^{p - 1}$. -/
theorem abs_adaptiveGammaPow_mul_eq {p r η γ : ℝ} (hp : 1 ≤ p) (hr : 0 ≤ r)
    (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hpos : 0 < adaptiveGammaPow p r η γ) (hlt : adaptiveGammaPow p r η γ < 1) :
    |adaptiveGammaPow p r η γ * γ| =
      (min η r * η ^ (p - 1)) /
        (1 + (if 0 < γ then (1 : ℝ) else -1) * (min η r * η ^ (p - 1))) := by
  rw [adaptiveGammaPow_def] at hpos hlt ⊢
  set β := min η r * η ^ (p - 1)
  have hβ0 : 0 ≤ β := safeguarding_beta_nonneg hr hη0
  have h1mβ : 0 < 1 - β := sub_pos.mpr (safeguarding_beta_lt_one hp hr hη0 hη1)
  by_cases h0 : γ = 0 ∨ 1 ≤ γ
  · simp [h0] at hpos
  · simp only [h0, ↓reduceIte] at hpos hlt ⊢
    have hne : γ ≠ 0 := (not_or.mp h0).1
    by_cases hgt : |γ| / |1 - γ| > β
    · simp only [hgt, ↓reduceIte]
      by_cases hγ_pos : 0 < γ
      · simp only [hγ_pos, ↓reduceIte]
        rw [show β / (γ * (β + 1)) * γ = β / (β + 1) by field_simp [hγ_pos.ne'],
          abs_of_nonneg (div_nonneg hβ0 (by linarith)), one_mul, add_comm]
      · simp only [hγ_pos, ↓reduceIte]
        have hmul : β / (γ * (β + -1)) * γ = -(β / (1 - β)) := by
          have hden : β + -1 ≠ 0 := by linarith
          field_simp [hne, hden]; ring
        rw [hmul, abs_neg, abs_of_nonneg (div_nonneg hβ0 h1mβ.le)]; congr 1; ring
    · simp [hgt] at hlt

/-- Counterexample showing necessity of $0 < \lambda$ in `abs_adaptiveGammaPow_mul_eq`: for any
$r > 0$, $\eta \in (0, 1)$, and $\gamma \ge 1$ (in particular $\gamma = 2$),
$\lambda = \mathrm{adaptiveGamma}(r, \eta, \gamma) = 0 < 1$, yet $|\lambda \gamma| = 0 \ne
\beta / (1 + \beta)$. -/
theorem not_abs_adaptiveGamma_mul_eq_of_ge_one {r η γ : ℝ} (hr : 0 < r)
    (hη0 : 0 < η) (hη1 : η < 1) (hγ : 1 ≤ γ) :
    adaptiveGamma r η γ < 1 ∧
      |adaptiveGamma r η γ * γ| ≠
        (min η r * η) / (1 + (if 0 < γ then (1 : ℝ) else -1) * (min η r * η)) := by
  have hlam : adaptiveGamma r η γ = 0 := adaptiveGamma_of_one_le hγ
  have hγpos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ
  have hβpos : 0 < min η r * η := mul_pos (lt_min hη0 hr) hη0
  have hite : (if 0 < γ then (1 : ℝ) else -1) = 1 := by simp [hγpos]
  refine ⟨by rw [hlam]; exact zero_lt_one, ?_⟩
  rw [hlam, zero_mul, abs_zero, hite, one_mul]
  exact (div_pos hβpos (by linarith)).ne

/-- Concrete $\gamma = 2$ counterexample to the unguarded $\lambda < 1$ equality claim. -/
theorem exists_not_abs_adaptiveGamma_mul_eq :
    ∃ (r η γ : ℝ), 0 < r ∧ 0 < η ∧ η < 1 ∧ adaptiveGamma r η γ < 1 ∧
      |adaptiveGamma r η γ * γ| ≠
        (min η r * η) / (1 + (if 0 < γ then (1 : ℝ) else -1) * (min η r * η)) :=
  ⟨1 / 2, 1 / 2, 2, by norm_num, by norm_num, by norm_num,
    not_abs_adaptiveGamma_mul_eq_of_ge_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num : (1 : ℝ) ≤ 2)⟩

private lemma lam_mul_oneWeight_le_div_one_add {p r η γ : ℝ} (hr : 0 ≤ r)
    (hη0 : 0 ≤ η) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    adaptiveGammaPow p r η γ * γ ≤ (min η r * η ^ (p - 1)) / (1 + min η r * η ^ (p - 1)) := by
  rw [adaptiveGammaPow_def]
  set β := min η r * η ^ (p - 1)
  have hβ0 : 0 ≤ β := safeguarding_beta_nonneg hr hη0
  have hnot : ¬ (γ = 0 ∨ 1 ≤ γ) := not_or.mpr ⟨hγ0.ne', not_le.mpr hγ1⟩
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ1
  simp only [hnot, ↓reduceIte, hγ0]
  by_cases hgt : |γ| / |1 - γ| > β
  · simp only [hgt, ↓reduceIte]
    rw [show β / (γ * (β + 1)) * γ = β / (β + 1) by field_simp [hγ0.ne'], add_comm]
  · simp only [hgt, ↓reduceIte, one_mul]
    have hle : γ ≤ β * (1 - γ) := by
      have := not_lt.mp hgt; rwa [abs_of_pos hγ0, abs_of_pos h1mγ, div_le_iff₀ h1mγ] at this
    exact (le_div_iff₀ (by linarith : 0 < 1 + β)).mpr (by linarith)

/-- Exact squared residual norm identity for safeguarded depth-$1$ combinations under an
inner-product form $B$:
$\|w_{\mathrm{curr}} - \lambda \gamma (w_{\mathrm{curr}} - w_{\mathrm{prev}})\|_B^2 =
\|w_{\mathrm{curr}}\|_B^2 - (2\lambda - \lambda^2)\gamma^2 \|w_{\mathrm{curr}} -
w_{\mathrm{prev}}\|_B^2$. -/
theorem formNorm_sub_adaptiveGamma_sq_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) (wCurr wPrev : E) (lam : ℝ) :
    formNorm B (wCurr - (lam * andersonOneWeight B wCurr wPrev) • (wCurr - wPrev)) ^ 2 =
      formNorm B wCurr ^ 2 -
        (2 * lam - lam ^ 2) * andersonOneWeight B wCurr wPrev ^ 2 *
          formNorm B (wCurr - wPrev) ^ 2 := by
  set γ := andersonOneWeight B wCurr wPrev
  have hnorm_eq : γ * formNorm B (wCurr - wPrev) ^ 2 = B wCurr (wCurr - wPrev) :=
    (isAndersonMinimizer_andersonOneWeight hB wCurr wPrev).mul_formNorm_sub_sq_eq hB
  rw [formNorm_sub_sq hB, formNorm_smul, mul_pow, sq_abs, map_smul, smul_eq_mul]
  have hcross : 2 * (lam * γ * B wCurr (wCurr - wPrev)) =
      2 * lam * γ ^ 2 * formNorm B (wCurr - wPrev) ^ 2 := by rw [← hnorm_eq]; ring
  linarith

/-- Exact squared identity for `safeguardedGain` when $w_{\mathrm{curr}} \ne 0$:
$\tilde{\theta}^2 = 1 - (2\lambda - \lambda^2) \gamma^2 \|w_{\mathrm{curr}} -
w_{\mathrm{prev}}\|_B^2 / \|w_{\mathrm{curr}}\|_B^2$. -/
theorem safeguardedGain_sq_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) {wCurr : E} (hw : wCurr ≠ 0)
    (wPrev : E) (lam : ℝ) :
    safeguardedGain B wCurr wPrev lam ^ 2 =
      1 - (2 * lam - lam ^ 2) * andersonOneWeight B wCurr wPrev ^ 2 *
        formNorm B (wCurr - wPrev) ^ 2 / formNorm B wCurr ^ 2 := by
  have hpos : 0 < formNorm B wCurr ^ 2 := sq_pos_of_pos ((formNorm_pos_iff hB).mpr hw)
  rw [safeguardedGain_def, div_pow, formNorm_sub_adaptiveGamma_sq_eq hB, sub_div, div_self hpos.ne']

/-- Upper bound $\tilde{\theta}_B(w_{\mathrm{curr}}, w_{\mathrm{prev}}, \lambda) \le 1$ for every
inner-product form $B$ and $\lambda \in [0, 2]$ (in particular $\lambda \in [0, 1]$). -/
theorem safeguardedGain_le_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) (wCurr wPrev : E) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam2 : lam ≤ 2) : safeguardedGain B wCurr wPrev lam ≤ 1 := by
  rw [safeguardedGain_def]
  rcases (formNorm_nonneg B wCurr).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · refine (div_le_one hpos).mpr ?_
    have hcoeff : 0 ≤ 2 * lam - lam ^ 2 := by nlinarith
    have hsq : formNorm B (wCurr - (lam * andersonOneWeight B wCurr wPrev) •
        (wCurr - wPrev)) ^ 2 ≤ formNorm B wCurr ^ 2 := by
      rw [formNorm_sub_adaptiveGamma_sq_eq hB]
      have hterm : 0 ≤ (2 * lam - lam ^ 2) * andersonOneWeight B wCurr wPrev ^ 2 *
          formNorm B (wCurr - wPrev) ^ 2 := by positivity
      linarith
    exact nonneg_le_nonneg_of_sq_le_sq (formNorm_nonneg B wCurr) (by simpa [sq] using hsq)

/-- Lower bound on the safeguarded gain factor: for $p \ge 2$, $r \in (0, 1)$, an inner-product
form $B$, $w_{\mathrm{curr}} \ne 0$, and $\eta = \|w_{\mathrm{curr}}\|_B / \|w_{\mathrm{prev}}\|_B
< 1$, letting $\gamma = \mathrm{andersonOneWeight}(B, w_{\mathrm{curr}}, w_{\mathrm{prev}})$ and
$\lambda = \mathrm{adaptiveGammaPow}(p, r, \eta, \gamma)$, one has
$\frac{1 - r}{1 + r} \le \tilde{\theta}_B(w_{\mathrm{curr}}, w_{\mathrm{prev}}, \lambda)$. -/
theorem div_le_safeguardedGain {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) {p r : ℝ} (hp : 2 ≤ p)
    (hr0 : 0 < r) (hr1 : r < 1) {wCurr wPrev : E} (hwCurr : wCurr ≠ 0)
    (hη : formNorm B wCurr / formNorm B wPrev < 1) :
    (1 - r) / (1 + r) ≤
      safeguardedGain B wCurr wPrev
        (adaptiveGammaPow p r (formNorm B wCurr / formNorm B wPrev)
          (andersonOneWeight B wCurr wPrev)) := by
  have hwCurr_pos : 0 < formNorm B wCurr := (formNorm_pos_iff hB).mpr hwCurr
  have hgoal_lt_one : (1 - r) / (1 + r) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  by_cases hwPrev : wPrev = 0
  · have hγ1 : andersonOneWeight B wCurr wPrev = 1 := by
      rw [hwPrev, andersonOneWeight_def, sub_zero, ← formNorm_sq hB wCurr,
        div_self (sq_pos_of_pos hwCurr_pos).ne']
    rw [hγ1, adaptiveGammaPow_of_one_le le_rfl, safeguardedGain_zero_lam_eq_one hB hwCurr]
    exact hgoal_lt_one
  · set η := formNorm B wCurr / formNorm B wPrev
    set γ := andersonOneWeight B wCurr wPrev
    set lam := adaptiveGammaPow p r η γ
    set m := min η r
    have hwPrev_pos : 0 < formNorm B wPrev := (formNorm_pos_iff hB).mpr hwPrev
    have hη_pos : 0 < η := div_pos hwCurr_pos hwPrev_pos
    have hm_nn : 0 ≤ m := le_min hη_pos.le hr0.le
    have hm_le_η : m ≤ η := min_le_left η r
    have hm_le_r : m ≤ r := min_le_right η r
    have hm_lt1 : m < 1 := hm_le_r.trans_lt hr1
    have hβ_le : m * η ^ (p - 1) ≤ m * η := mul_le_mul_of_nonneg_left
      (by conv_rhs => rw [← Real.rpow_one η]
          exact Real.rpow_le_rpow_of_exponent_ge hη_pos hη.le (by linarith)) hm_nn
    have hp1 : 1 ≤ p := by linarith
    have hlam_mem := adaptiveGammaPow_mem_Icc hp1 hr0.le hη_pos.le hη γ
    have hprev_eq : formNorm B wPrev = formNorm B wCurr / η := by
      dsimp only [η]; field_simp [hwCurr_pos.ne', hwPrev_pos.ne']
    rcases le_or_gt 1 γ with hγ_ge1 | hγ_lt1
    · dsimp only [lam]
      rw [adaptiveGammaPow_of_one_le hγ_ge1, safeguardedGain_zero_lam_eq_one hB hwCurr]
      exact hgoal_lt_one
    · rcases lt_trichotomy γ 0 with hγ_neg | hγ_zero | hγ_pos
      · have hβ_lt1 : m * η ^ (p - 1) < 1 := safeguarding_beta_lt_one hp1 hr0.le hη_pos.le hη
        have hprod_nonpos : lam * γ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam_mem.1 hγ_neg.le
        have habs_le : -(lam * γ) ≤ m * η / (1 - m * η) := by
          have h1 := abs_adaptiveGammaPow_mul_le hp1 hr0.le hη_pos.le hη γ
          rw [abs_of_nonpos hprod_nonpos] at h1
          exact h1.trans (by rw [div_le_div_iff₀ (sub_pos.mpr hβ_lt1) (sub_pos.mpr (by nlinarith))]
                             nlinarith)
        have hrev := formNorm_sub_smul_sub_ge hB wCurr wPrev (by linarith : lam * γ ≤ 1)
        rw [abs_of_nonpos hprod_nonpos] at hrev
        have hlow : (1 - r) / (1 + r) * formNorm B wCurr ≤
            (1 - lam * γ) * formNorm B wCurr - (-(lam * γ)) * formNorm B wPrev := by
          rw [hprev_eq, show (1 - lam * γ) * formNorm B wCurr -
              (-(lam * γ)) * (formNorm B wCurr / η) =
              (1 - (-(lam * γ)) * ((1 - η) / η)) * formNorm B wCurr by
            field_simp [hη_pos.ne']; ring]
          refine mul_le_mul_of_nonneg_right ?_ hwCurr_pos.le
          have hstep1 : (-(lam * γ)) * ((1 - η) / η) ≤ m * (1 - η) / (1 - m * η) :=
            (mul_le_mul_of_nonneg_right habs_le
              (div_nonneg (sub_nonneg.mpr hη.le) hη_pos.le)).trans_eq
              (by field_simp [hη_pos.ne'])
          have hstep2 : m * (1 - η) / (1 - m * η) ≤ m / (1 + m) := by
            rw [div_le_div_iff₀ (sub_pos.mpr (by nlinarith)) (by linarith)]; nlinarith
          have hstep3 : m / (1 + m) ≤ r / (1 + r) := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
          have hfrac : (1 - r) / (1 + r) ≤ 1 - r / (1 + r) :=
            (div_le_div_of_nonneg_right (by linarith : 1 - r ≤ 1) (by linarith)).trans_eq
              (by field_simp [(by linarith : 1 + r ≠ 0)]; ring)
          linarith
        rw [safeguardedGain_def]; exact (le_div_iff₀ hwCurr_pos).mpr (hlow.trans hrev)
      · have hlam0 : lam = 0 := by dsimp only [lam]; rw [hγ_zero, adaptiveGammaPow_zero_right]
        rw [hlam0, safeguardedGain_zero_lam_eq_one hB hwCurr]; exact hgoal_lt_one
      · have hprod_nn : 0 ≤ lam * γ := mul_nonneg hlam_mem.1 hγ_pos.le
        have hprod_lt1 : lam * γ < 1 :=
          (mul_le_mul_of_nonneg_right hlam_mem.2 hγ_pos.le).trans_lt (by simpa using hγ_lt1)
        have hprod_le : lam * γ ≤ m * η / (1 + m * η) := by
          have h1 := lam_mul_oneWeight_le_div_one_add (p := p) hr0.le hη_pos.le hγ_pos hγ_lt1
          have hβ_nn : 0 ≤ m * η ^ (p - 1) := safeguarding_beta_nonneg hr0.le hη_pos.le
          exact h1.trans (by rw [div_le_div_iff₀ (by linarith) (by nlinarith)]; nlinarith)
        have hrev := formNorm_sub_smul_sub_ge hB wCurr wPrev hprod_lt1.le
        rw [abs_of_nonneg hprod_nn] at hrev
        have hlow : (1 - r) / (1 + r) * formNorm B wCurr ≤
            (1 - lam * γ) * formNorm B wCurr - (lam * γ) * formNorm B wPrev := by
          rw [hprev_eq, show (1 - lam * γ) * formNorm B wCurr -
              (lam * γ) * (formNorm B wCurr / η) =
              (1 - (lam * γ) * ((1 + η) / η)) * formNorm B wCurr by
            field_simp [hη_pos.ne']; ring]
          refine mul_le_mul_of_nonneg_right ?_ hwCurr_pos.le
          have hstep1 : (lam * γ) * ((1 + η) / η) ≤ (m * η / (1 + m * η)) * ((1 + η) / η) :=
            mul_le_mul_of_nonneg_right hprod_le (div_nonneg (by linarith) hη_pos.le)
          have hstep2 : 1 - (m * η / (1 + m * η)) * ((1 + η) / η) = (1 - m) / (1 + m * η) := by
            field_simp [hη_pos.ne', (by nlinarith : 1 + m * η ≠ 0)]; ring
          have hstep3 : (1 - m) / (1 + m) ≤ (1 - m) / (1 + m * η) :=
            div_le_div_of_nonneg_left (sub_nonneg.mpr hm_lt1.le) (by nlinarith) (by nlinarith)
          have hstep4 : (1 - r) / (1 + r) ≤ (1 - m) / (1 + m) := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
          linarith
        rw [safeguardedGain_def]; exact (le_div_iff₀ hwCurr_pos).mpr (hlow.trans hrev)

end AdaptiveGammaBounds

section SuperlinearOrderPreservation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Superlinear order preservation for `adaptiveGammaStepPow` on a real inner-product space $H$:
if $1 < \mu \le p$ (in particular $p \ge 2$ and $\mu \in (1, p]$), $C \ge 0$, $\rho > 0$,
$C \rho^{\mu - 1} < 1$, $r \in (0, 1)$, $\|x_{\mathrm{curr}} - x^*\| \le \rho$,
$\|x_{\mathrm{prev}} - x^*\| \le \rho$,
$\|(x_{\mathrm{curr}} + w_{\mathrm{curr}}) - x^*\| \le C \|x_{\mathrm{curr}} - x^*\|^\mu$,
$\|(x_{\mathrm{prev}} + w_{\mathrm{prev}}) - x^*\| \le C \|x_{\mathrm{prev}} - x^*\|^\mu$,
$\|w_{\mathrm{curr}}\| \le r \|w_{\mathrm{prev}}\|$, and $w_{\mathrm{prev}} \ne 0$, then
$\|\mathrm{adaptiveGammaStepPow}(\langle\cdot,\cdot\rangle, p, r, x_{\mathrm{curr}},
x_{\mathrm{prev}}, w_{\mathrm{curr}}, w_{\mathrm{prev}}) - x^*\| \le \hat{C}
\|x_{\mathrm{curr}} - x^*\|^\mu$, where $\hat{C}$ depends only on $(C, \rho, \mu, p, r)$. -/
theorem norm_adaptiveGammaStepPow_sub_le {p μ r C ρ : ℝ} (hμ1 : 1 < μ) (hμp : μ ≤ p)
    (hρ : 0 < ρ) (hC0 : 0 ≤ C) (hCρ : C * ρ ^ (μ - 1) < 1) (hr0 : 0 < r) (hr1 : r < 1)
    {xStar xCurr xPrev wCurr wPrev : H}
    (hxCurr : ‖xCurr - xStar‖ ≤ ρ) (hxPrev : ‖xPrev - xStar‖ ≤ ρ)
    (hfpCurr : ‖(xCurr + wCurr) - xStar‖ ≤ C * ‖xCurr - xStar‖ ^ μ)
    (hfpPrev : ‖(xPrev + wPrev) - xStar‖ ≤ C * ‖xPrev - xStar‖ ^ μ)
    (hwRatio : ‖wCurr‖ ≤ r * ‖wPrev‖) (hwPrev : wPrev ≠ 0) :
    ‖adaptiveGammaStepPow (innerₗ H) p r xCurr xPrev wCurr wPrev - xStar‖ ≤
      C * ((1 + ((1 + C * ρ ^ (μ - 1)) / (1 - C * ρ ^ (μ - 1))) ^ μ * r ^ (p - μ)) /
        (1 - r ^ p)) * ‖xCurr - xStar‖ ^ μ := by
  have hμ0 : 0 < μ := lt_trans zero_lt_one hμ1
  have hp1 : 1 ≤ p := hμ1.le.trans hμp
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hK1_pos : 0 < 1 - C * ρ ^ (μ - 1) := sub_pos.mpr hCρ
  set C₁ : ℝ := (1 + C * ρ ^ (μ - 1)) / (1 - C * ρ ^ (μ - 1))
  have hC1_nn : 0 ≤ C₁ := div_nonneg (by linarith [mul_nonneg hC0 (Real.rpow_nonneg hρ.le (μ - 1))])
    hK1_pos.le
  have h1mrp_pos : 0 < 1 - r ^ p := sub_pos.mpr (Real.rpow_lt_one hr0.le hr1 hp0)
  have hwPrev_pos : 0 < ‖wPrev‖ := norm_pos_iff.mpr hwPrev
  set η : ℝ := ‖wCurr‖ / ‖wPrev‖
  have hη_eq : formNorm (innerₗ H) wCurr / formNorm (innerₗ H) wPrev = η := by
    simp only [formNorm_innerₗ, η]
  have hη_nn : 0 ≤ η := div_nonneg (norm_nonneg _) hwPrev_pos.le
  have hη_le_r : η ≤ r := (div_le_iff₀ hwPrev_pos).mpr hwRatio
  set γ : ℝ := andersonOneWeight (innerₗ H) wCurr wPrev
  set lam : ℝ := adaptiveGammaPow p r η γ
  have hlam_bound : |lam * γ| ≤ η ^ p / (1 - r ^ p) :=
    abs_adaptiveGammaPow_mul_le_rpow hp1 hr1 hη_nn hη_le_r γ
  have hlam_r : |lam * γ| ≤ r ^ p / (1 - r ^ p) := hlam_bound.trans
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow hη_nn hη_le_r hp0.le) h1mrp_pos.le)
  have hfpCurr_r : ‖(xCurr + wCurr) - xStar‖ ≤ C * ρ ^ (μ - 1) * ‖xCurr - xStar‖ := hfpCurr.trans
    ((mul_le_mul_of_nonneg_left (rpow_le_rpow_sub_one_mul (norm_nonneg _) hxCurr hμ1) hC0).trans_eq
      (by ring))
  have hfpPrev_r : ‖(xPrev + wPrev) - xStar‖ ≤ C * ρ ^ (μ - 1) * ‖xPrev - xStar‖ := hfpPrev.trans
    ((mul_le_mul_of_nonneg_left (rpow_le_rpow_sub_one_mul (norm_nonneg _) hxPrev hμ1) hC0).trans_eq
      (by ring))
  have hwCurr_le : ‖wCurr‖ ≤ (1 + C * ρ ^ (μ - 1)) * ‖xCurr - xStar‖ := by
    rw [show wCurr = ((xCurr + wCurr) - xStar) - (xCurr - xStar) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have hwPrev_ge : (1 - C * ρ ^ (μ - 1)) * ‖xPrev - xStar‖ ≤ ‖wPrev‖ := by
    have htri := norm_sub_norm_le (xPrev - xStar) ((xPrev + wPrev) - xStar)
    rw [show (xPrev - xStar) - ((xPrev + wPrev) - xStar) = -wPrev by abel, norm_neg] at htri
    linarith
  have hη_mul : η * ‖xPrev - xStar‖ ≤ C₁ * ‖xCurr - xStar‖ :=
    eta_mul_le_ratio hK1_pos hwPrev_pos (norm_nonneg _) hwCurr_le hwPrev_ge
  have hη_pow_prev : η ^ p * ‖xPrev - xStar‖ ^ μ ≤ C₁ ^ μ * r ^ (p - μ) * ‖xCurr - xStar‖ ^ μ := by
    have hμ_part : η ^ μ * ‖xPrev - xStar‖ ^ μ ≤ C₁ ^ μ * ‖xCurr - xStar‖ ^ μ := by
      rw [← Real.mul_rpow hη_nn (norm_nonneg _), ← Real.mul_rpow hC1_nn (norm_nonneg _)]
      exact Real.rpow_le_rpow (mul_nonneg hη_nn (norm_nonneg _)) hη_mul hμ0.le
    have hsplit : η ^ p = η ^ (p - μ) * η ^ μ := by
      rcases hη_nn.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow hp0.ne', Real.zero_rpow hμ0.ne', mul_zero]
      · rw [← Real.rpow_add hpos, sub_add_cancel]
    calc η ^ p * ‖xPrev - xStar‖ ^ μ
        = η ^ (p - μ) * (η ^ μ * ‖xPrev - xStar‖ ^ μ) := by rw [hsplit, mul_assoc]
      _ ≤ r ^ (p - μ) * (C₁ ^ μ * ‖xCurr - xStar‖ ^ μ) :=
          mul_le_mul (Real.rpow_le_rpow hη_nn hη_le_r (sub_nonneg.mpr hμp)) hμ_part
            (mul_nonneg (Real.rpow_nonneg hη_nn _) (Real.rpow_nonneg (norm_nonneg _) _))
            (Real.rpow_nonneg hr0.le _)
      _ = C₁ ^ μ * r ^ (p - μ) * ‖xCurr - xStar‖ ^ μ := by ring
  have hstep_sub : adaptiveGammaStepPow (innerₗ H) p r xCurr xPrev wCurr wPrev - xStar =
      ((xCurr + wCurr) - xStar) -
        (lam * γ) • (((xCurr + wCurr) - xStar) - ((xPrev + wPrev) - xStar)) := by
    rw [adaptiveGammaStepPow_def]; dsimp only; rw [hη_eq]
    change (xCurr + wCurr) - (lam * γ) • ((xCurr - xPrev) + (wCurr - wPrev)) - xStar = _
    rw [show (xCurr - xPrev) + (wCurr - wPrev) =
      ((xCurr + wCurr) - xStar) - ((xPrev + wPrev) - xStar) by abel]; abel
  rw [hstep_sub]
  have htri : ‖((xCurr + wCurr) - xStar) -
      (lam * γ) • (((xCurr + wCurr) - xStar) - ((xPrev + wPrev) - xStar))‖ ≤
      ‖(xCurr + wCurr) - xStar‖ + |lam * γ| * ‖(xCurr + wCurr) - xStar‖ +
        |lam * γ| * ‖(xPrev + wPrev) - xStar‖ := by
    have h1 := norm_sub_le ((xCurr + wCurr) - xStar)
      ((lam * γ) • (((xCurr + wCurr) - xStar) - ((xPrev + wPrev) - xStar)))
    rw [norm_smul, Real.norm_eq_abs] at h1
    have h2 := mul_le_mul_of_nonneg_left
      (norm_sub_le ((xCurr + wCurr) - xStar) ((xPrev + wPrev) - xStar)) (abs_nonneg (lam * γ))
    linarith
  have hterm1 : |lam * γ| * ‖(xCurr + wCurr) - xStar‖ ≤
      r ^ p / (1 - r ^ p) * (C * ‖xCurr - xStar‖ ^ μ) :=
    mul_le_mul hlam_r hfpCurr (norm_nonneg _) (div_nonneg (Real.rpow_nonneg hr0.le _) h1mrp_pos.le)
  have hterm2 : |lam * γ| * ‖(xPrev + wPrev) - xStar‖ ≤
      C / (1 - r ^ p) * (C₁ ^ μ * r ^ (p - μ) * ‖xCurr - xStar‖ ^ μ) :=
    (mul_le_mul hlam_bound hfpPrev (norm_nonneg _)
      (div_nonneg (Real.rpow_nonneg hη_nn _) h1mrp_pos.le)).trans
      ((by ring : η ^ p / (1 - r ^ p) * (C * ‖xPrev - xStar‖ ^ μ) =
          C / (1 - r ^ p) * (η ^ p * ‖xPrev - xStar‖ ^ μ)).trans_le
        (mul_le_mul_of_nonneg_left hη_pow_prev (div_nonneg hC0 h1mrp_pos.le)))
  exact htri.trans ((add_le_add (add_le_add hfpCurr hterm1) hterm2).trans_eq
    (by field_simp [h1mrp_pos.ne']; ring))

/-- Quadratic ($p = 2$) specialization of `norm_adaptiveGammaStepPow_sub_le` for
`adaptiveGammaStep`. -/
theorem norm_adaptiveGammaStep_sub_le {μ r C ρ : ℝ} (hμ1 : 1 < μ) (hμ2 : μ ≤ 2)
    (hρ : 0 < ρ) (hC0 : 0 ≤ C) (hCρ : C * ρ ^ (μ - 1) < 1) (hr0 : 0 < r) (hr1 : r < 1)
    {xStar xCurr xPrev wCurr wPrev : H}
    (hxCurr : ‖xCurr - xStar‖ ≤ ρ) (hxPrev : ‖xPrev - xStar‖ ≤ ρ)
    (hfpCurr : ‖(xCurr + wCurr) - xStar‖ ≤ C * ‖xCurr - xStar‖ ^ μ)
    (hfpPrev : ‖(xPrev + wPrev) - xStar‖ ≤ C * ‖xPrev - xStar‖ ^ μ)
    (hwRatio : ‖wCurr‖ ≤ r * ‖wPrev‖) (hwPrev : wPrev ≠ 0) :
    ‖adaptiveGammaStep (innerₗ H) r xCurr xPrev wCurr wPrev - xStar‖ ≤
      C * ((1 + ((1 + C * ρ ^ (μ - 1)) / (1 - C * ρ ^ (μ - 1))) ^ μ * r ^ (2 - μ)) /
        (1 - r ^ (2 : ℝ))) * ‖xCurr - xStar‖ ^ μ :=
  norm_adaptiveGammaStepPow_sub_le hμ1 hμ2 hρ hC0 hCρ hr0 hr1 hxCurr hxPrev hfpCurr hfpPrev
    hwRatio hwPrev

/-- Fixed-point map specialization of `norm_adaptiveGammaStepPow_sub_le` for
$w = \mathrm{andersonResidual}(g, \cdot)$. -/
theorem norm_adaptiveGammaStepPow_andersonResidual_sub_le {p μ r C ρ : ℝ} (hμ1 : 1 < μ)
    (hμp : μ ≤ p) (hρ : 0 < ρ) (hC0 : 0 ≤ C) (hCρ : C * ρ ^ (μ - 1) < 1)
    (hr0 : 0 < r) (hr1 : r < 1) {g : H → H} {xStar xCurr xPrev : H}
    (hxCurr : ‖xCurr - xStar‖ ≤ ρ) (hxPrev : ‖xPrev - xStar‖ ≤ ρ)
    (hgCurr : ‖g xCurr - xStar‖ ≤ C * ‖xCurr - xStar‖ ^ μ)
    (hgPrev : ‖g xPrev - xStar‖ ≤ C * ‖xPrev - xStar‖ ^ μ)
    (hwRatio : ‖andersonResidual g xCurr‖ ≤ r * ‖andersonResidual g xPrev‖)
    (hwPrev : andersonResidual g xPrev ≠ 0) :
    ‖adaptiveGammaStepPow (innerₗ H) p r xCurr xPrev
        (andersonResidual g xCurr) (andersonResidual g xPrev) - xStar‖ ≤
      C * ((1 + ((1 + C * ρ ^ (μ - 1)) / (1 - C * ρ ^ (μ - 1))) ^ μ * r ^ (p - μ)) /
        (1 - r ^ p)) * ‖xCurr - xStar‖ ^ μ :=
  norm_adaptiveGammaStepPow_sub_le hμ1 hμp hρ hC0 hCρ hr0 hr1 hxCurr hxPrev
    (by simpa [andersonResidual_apply] using hgCurr)
    (by simpa [andersonResidual_apply] using hgPrev) hwRatio hwPrev

/-- Singleton solution-set specialization $X^* = \{x^*\}$ of set-distance order preservation. -/
theorem infDist_adaptiveGammaStepPow_singleton_le {p μ r C ρ : ℝ} (hμ1 : 1 < μ) (hμp : μ ≤ p)
    (hρ : 0 < ρ) (hC0 : 0 ≤ C) (hCρ : C * ρ ^ (μ - 1) < 1) (hr0 : 0 < r) (hr1 : r < 1)
    {xStar xCurr xPrev wCurr wPrev : H}
    (hxCurr : Metric.infDist xCurr {xStar} ≤ ρ) (hxPrev : Metric.infDist xPrev {xStar} ≤ ρ)
    (hfpCurr : Metric.infDist (xCurr + wCurr) {xStar} ≤ C * Metric.infDist xCurr {xStar} ^ μ)
    (hfpPrev : Metric.infDist (xPrev + wPrev) {xStar} ≤ C * Metric.infDist xPrev {xStar} ^ μ)
    (hwRatio : ‖wCurr‖ ≤ r * ‖wPrev‖) (hwPrev : wPrev ≠ 0) :
    Metric.infDist (adaptiveGammaStepPow (innerₗ H) p r xCurr xPrev wCurr wPrev) {xStar} ≤
      C * ((1 + ((1 + C * ρ ^ (μ - 1)) / (1 - C * ρ ^ (μ - 1))) ^ μ * r ^ (p - μ)) /
        (1 - r ^ p)) * Metric.infDist xCurr {xStar} ^ μ := by
  simp only [Metric.infDist_singleton, dist_eq_norm] at hxCurr hxPrev hfpCurr hfpPrev ⊢
  exact norm_adaptiveGammaStepPow_sub_le hμ1 hμp hρ hC0 hCρ hr0 hr1 hxCurr hxPrev hfpCurr
    hfpPrev hwRatio hwPrev

/-- General nonempty solution-set `Metric.infDist` order preservation for $p \ge \mu + 1$:
if $\mu > 1$, $p \ge \mu + 1$, $C \rho^{\mu - 1} < 1$, $r \in (0, 1)$,
$\mathrm{dist}(x_{\mathrm{curr}}, X^*) \le \rho$,
$\mathrm{dist}(x_{\mathrm{prev}}, X^*) \le \rho$,
$\mathrm{dist}(x_{\mathrm{curr}} + w_{\mathrm{curr}}, X^*) \le
C\,\mathrm{dist}(x_{\mathrm{curr}}, X^*)^\mu$,
$\mathrm{dist}(x_{\mathrm{prev}} + w_{\mathrm{prev}}, X^*) \le
C\,\mathrm{dist}(x_{\mathrm{prev}}, X^*)^\mu$,
$\|w_{\mathrm{curr}}\| \le K_w\,\mathrm{dist}(x_{\mathrm{curr}}, X^*)$,
$\|(x_{\mathrm{curr}} - x_{\mathrm{prev}}) + (w_{\mathrm{curr}} - w_{\mathrm{prev}})\| \le
K_d\,\mathrm{dist}(x_{\mathrm{prev}}, X^*)$,
$\mathrm{dist}(x_{\mathrm{curr}}, X^*) \le C_0\,\mathrm{dist}(x_{\mathrm{prev}}, X^*)^\mu$,
$\|w_{\mathrm{curr}}\| \le r \|w_{\mathrm{prev}}\|$, and $w_{\mathrm{prev}} \ne 0$, then
$\mathrm{dist}(\mathrm{adaptiveGammaStepPow}(\langle\cdot,\cdot\rangle, p, r, x_{\mathrm{curr}},
x_{\mathrm{prev}}, w_{\mathrm{curr}}, w_{\mathrm{prev}}), X^*) \le \hat{C}\,
\mathrm{dist}(x_{\mathrm{curr}}, X^*)^\mu$ with an explicit uniform constant $\hat{C}$
independent of $x_{\mathrm{curr}}, x_{\mathrm{prev}}, w_{\mathrm{curr}}, w_{\mathrm{prev}}$. -/
theorem infDist_adaptiveGammaStepPow_le {p μ r C ρ K_w K_d C₀ : ℝ} {XStar : Set H}
    (hX : XStar.Nonempty) (hμ1 : 1 < μ) (hμp : μ + 1 ≤ p) (hρ : 0 < ρ)
    (hC0 : 0 ≤ C) (hCρ : C * ρ ^ (μ - 1) < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hKw : 0 ≤ K_w) (hKd : 0 ≤ K_d) (hC0' : 0 ≤ C₀)
    {xCurr xPrev wCurr wPrev : H}
    (hxCurr : Metric.infDist xCurr XStar ≤ ρ) (hxPrev : Metric.infDist xPrev XStar ≤ ρ)
    (hfpCurr : Metric.infDist (xCurr + wCurr) XStar ≤ C * Metric.infDist xCurr XStar ^ μ)
    (hfpPrev : Metric.infDist (xPrev + wPrev) XStar ≤ C * Metric.infDist xPrev XStar ^ μ)
    (hwCurr : ‖wCurr‖ ≤ K_w * Metric.infDist xCurr XStar)
    (hGap : ‖(xCurr - xPrev) + (wCurr - wPrev)‖ ≤ K_d * Metric.infDist xPrev XStar)
    (hStep : Metric.infDist xCurr XStar ≤ C₀ * Metric.infDist xPrev XStar ^ μ)
    (hwRatio : ‖wCurr‖ ≤ r * ‖wPrev‖) (hwPrev : wPrev ≠ 0) :
    Metric.infDist (adaptiveGammaStepPow (innerₗ H) p r xCurr xPrev wCurr wPrev) XStar ≤
      (C + ((K_w / (1 - C * ρ ^ (μ - 1))) ^ p * K_d / (1 - r ^ p)) *
          ρ ^ ((μ * (p - μ) - (p - 1)) / μ) * C₀ ^ ((p - 1) / μ)) *
        Metric.infDist xCurr XStar ^ μ := by
  have hμ0 : 0 < μ := lt_trans zero_lt_one hμ1
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hK1_pos : 0 < 1 - C * ρ ^ (μ - 1) := sub_pos.mpr hCρ
  set M_w : ℝ := K_w / (1 - C * ρ ^ (μ - 1))
  have hMw_nn : 0 ≤ M_w := div_nonneg hKw hK1_pos.le
  have h1mrp_pos : 0 < 1 - r ^ p := sub_pos.mpr (Real.rpow_lt_one hr0.le hr1 hp0)
  set θ₁ : ℝ := (p - 1) / μ
  set θ₂ : ℝ := (μ * (p - μ) - (p - 1)) / μ
  have hθ1_pos : 0 < θ₁ := div_pos (by linarith) hμ0
  have hθ2_nn : 0 ≤ θ₂ := div_nonneg ((show μ * (p - μ) - (p - 1) =
    (μ - 1) * (p - (μ + 1)) by ring) ▸ mul_nonneg (by linarith) (by linarith)) hμ0.le
  have hθ_sum : μ + θ₂ + θ₁ = p := by dsimp only [θ₁, θ₂]; field_simp [hμ0.ne']; ring
  have hextra_nn : 0 ≤ (M_w ^ p * K_d / (1 - r ^ p)) * ρ ^ θ₂ * C₀ ^ θ₁ :=
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg hMw_nn _) hKd) h1mrp_pos.le)
      (Real.rpow_nonneg hρ.le _)) (Real.rpow_nonneg hC0' _)
  set dCurr : ℝ := Metric.infDist xCurr XStar
  set dPrev : ℝ := Metric.infDist xPrev XStar
  have hdCurr_nn : 0 ≤ dCurr := Metric.infDist_nonneg
  have hdPrev_nn : 0 ≤ dPrev := Metric.infDist_nonneg
  rcases hdPrev_nn.eq_or_lt with hdPrev0 | hdPrev_pos
  · have hvec0 : (xCurr - xPrev) + (wCurr - wPrev) = 0 :=
      norm_le_zero_iff.mp (by simpa [dPrev, ← hdPrev0] using hGap)
    have hxNext_eq :
        adaptiveGammaStepPow (innerₗ H) p r xCurr xPrev wCurr wPrev = xCurr + wCurr := by
      rw [adaptiveGammaStepPow_def]; dsimp only; rw [hvec0, smul_zero, sub_zero]
    rw [hxNext_eq]
    exact hfpCurr.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hextra_nn)
      (Real.rpow_nonneg hdCurr_nn _))
  · have hwPrev_pos : 0 < ‖wPrev‖ := norm_pos_iff.mpr hwPrev
    set η : ℝ := ‖wCurr‖ / ‖wPrev‖
    have hη_eq : formNorm (innerₗ H) wCurr / formNorm (innerₗ H) wPrev = η := by
      simp only [formNorm_innerₗ, η]
    have hη_nn : 0 ≤ η := div_nonneg (norm_nonneg _) hwPrev_pos.le
    have hη_le_r : η ≤ r := (div_le_iff₀ hwPrev_pos).mpr hwRatio
    set γ : ℝ := andersonOneWeight (innerₗ H) wCurr wPrev
    set lam : ℝ := adaptiveGammaPow p r η γ
    have hlam_bound : |lam * γ| ≤ η ^ p / (1 - r ^ p) :=
      abs_adaptiveGammaPow_mul_le_rpow hp1 hr1 hη_nn hη_le_r γ
    have hdPrev_le : dPrev ≤ Metric.infDist (xPrev + wPrev) XStar + ‖wPrev‖ := by
      have hsub_le : dPrev - ‖wPrev‖ ≤ Metric.infDist (xPrev + wPrev) XStar := by
        refine (Metric.le_infDist hX).mpr fun y hy ↦ ?_
        have hdist_w : dist xPrev (xPrev + wPrev) = ‖wPrev‖ := by
          rw [dist_eq_norm, show xPrev - (xPrev + wPrev) = -wPrev by abel, norm_neg]
        linarith [Metric.infDist_le_dist_of_mem (x := xPrev) hy,
          dist_triangle xPrev (xPrev + wPrev) y]
      linarith
    have hfpPrev_r : Metric.infDist (xPrev + wPrev) XStar ≤ C * ρ ^ (μ - 1) * dPrev :=
      hfpPrev.trans ((mul_le_mul_of_nonneg_left
        (rpow_le_rpow_sub_one_mul hdPrev_pos.le hxPrev hμ1) hC0).trans_eq (by ring))
    have hη_mul : η * dPrev ≤ M_w * dCurr :=
      eta_mul_le_ratio hK1_pos hwPrev_pos (norm_nonneg _) hwCurr (by linarith)
    have hηp_dPrev : η ^ p * dPrev ≤ M_w ^ p * ρ ^ θ₂ * C₀ ^ θ₁ * dCurr ^ μ := by
      have hpow : η ^ p * dPrev ^ p ≤ M_w ^ p * dCurr ^ p := by
        rw [← Real.mul_rpow hη_nn hdPrev_pos.le, ← Real.mul_rpow hMw_nn hdCurr_nn]
        exact Real.rpow_le_rpow (mul_nonneg hη_nn hdPrev_pos.le) hη_mul hp0.le
      have hdPrev_pm1_pos : 0 < dPrev ^ (p - 1) := Real.rpow_pos_of_pos hdPrev_pos _
      have hηp_le : η ^ p * dPrev ≤ M_w ^ p * dCurr ^ p / dPrev ^ (p - 1) := by
        rw [le_div_iff₀ hdPrev_pm1_pos, mul_assoc, mul_comm dPrev (dPrev ^ (p - 1)),
          ← rpow_sub_one_mul_self hdPrev_pos.le hp0]
        exact hpow
      have hstep2 : dCurr ^ θ₁ ≤ C₀ ^ θ₁ * dPrev ^ (p - 1) := by
        have h1 := Real.rpow_le_rpow hdCurr_nn hStep hθ1_pos.le
        rwa [Real.mul_rpow hC0' (Real.rpow_nonneg hdPrev_pos.le _), ← Real.rpow_mul hdPrev_pos.le,
          show μ * θ₁ = p - 1 by dsimp only [θ₁]; field_simp [hμ0.ne']] at h1
      have hsplit_curr : dCurr ^ p = dCurr ^ μ * dCurr ^ θ₂ * dCurr ^ θ₁ := by
        rcases hdCurr_nn.eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow hp0.ne', Real.zero_rpow hμ0.ne', zero_mul, zero_mul]
        · rw [← Real.rpow_add hpos, ← Real.rpow_add hpos, hθ_sum]
      have hdCurr_pow : dCurr ^ p ≤ dCurr ^ μ * ρ ^ θ₂ * C₀ ^ θ₁ * dPrev ^ (p - 1) := by
        rw [hsplit_curr]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hdCurr_nn hxCurr hθ2_nn)
          (Real.rpow_nonneg hdCurr_nn _)) hstep2 (Real.rpow_nonneg hdCurr_nn _)
          (mul_nonneg (Real.rpow_nonneg hdCurr_nn _) (Real.rpow_nonneg hρ.le _))).trans_eq (by ring)
      exact hηp_le.trans ((div_le_iff₀ hdPrev_pm1_pos).mpr
        ((mul_le_mul_of_nonneg_left hdCurr_pow (Real.rpow_nonneg hMw_nn _)).trans_eq (by ring)))
    have htri : Metric.infDist (adaptiveGammaStepPow (innerₗ H) p r xCurr xPrev wCurr wPrev) XStar ≤
        Metric.infDist (xCurr + wCurr) XStar + |lam * γ| * ‖(xCurr - xPrev) + (wCurr - wPrev)‖ := by
      have h1 := Metric.infDist_le_infDist_add_dist (s := XStar)
        (x := adaptiveGammaStepPow (innerₗ H) p r xCurr xPrev wCurr wPrev) (y := xCurr + wCurr)
      have hdist : dist (adaptiveGammaStepPow (innerₗ H) p r xCurr xPrev wCurr wPrev)
          (xCurr + wCurr) = |lam * γ| * ‖(xCurr - xPrev) + (wCurr - wPrev)‖ := by
        rw [adaptiveGammaStepPow_def, hη_eq, dist_eq_norm,
          show (xCurr + wCurr) - (lam * γ) • ((xCurr - xPrev) + (wCurr - wPrev)) -
            (xCurr + wCurr) = -((lam * γ) • ((xCurr - xPrev) + (wCurr - wPrev))) by abel,
          norm_neg, norm_smul, Real.norm_eq_abs]
      rwa [hdist] at h1
    have hgap_bound : |lam * γ| * ‖(xCurr - xPrev) + (wCurr - wPrev)‖ ≤
        (M_w ^ p * K_d / (1 - r ^ p)) * ρ ^ θ₂ * C₀ ^ θ₁ * dCurr ^ μ :=
      (mul_le_mul hlam_bound hGap (norm_nonneg _)
        (div_nonneg (Real.rpow_nonneg hη_nn _) h1mrp_pos.le)).trans
        ((by ring : η ^ p / (1 - r ^ p) * (K_d * dPrev) =
            (K_d / (1 - r ^ p)) * (η ^ p * dPrev)).trans_le
          ((mul_le_mul_of_nonneg_left hηp_dPrev (div_nonneg hKd h1mrp_pos.le)).trans_eq (by ring)))
    exact htri.trans ((add_le_add hfpCurr hgap_bound).trans_eq (by ring))

/-- Fixed-point map specialization of `infDist_adaptiveGammaStepPow_le` for general nonempty
solution sets $X^*$ and $p \ge \mu + 1$. -/
theorem infDist_adaptiveGammaStepPow_andersonResidual_le {p μ r C ρ K_w K_d C₀ : ℝ}
    {XStar : Set H} (hX : XStar.Nonempty) (hμ1 : 1 < μ) (hμp : μ + 1 ≤ p) (hρ : 0 < ρ)
    (hC0 : 0 ≤ C) (hCρ : C * ρ ^ (μ - 1) < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hKw : 0 ≤ K_w) (hKd : 0 ≤ K_d) (hC0' : 0 ≤ C₀)
    {g : H → H} {xCurr xPrev : H}
    (hxCurr : Metric.infDist xCurr XStar ≤ ρ) (hxPrev : Metric.infDist xPrev XStar ≤ ρ)
    (hgCurr : Metric.infDist (g xCurr) XStar ≤ C * Metric.infDist xCurr XStar ^ μ)
    (hgPrev : Metric.infDist (g xPrev) XStar ≤ C * Metric.infDist xPrev XStar ^ μ)
    (hwCurr : ‖andersonResidual g xCurr‖ ≤ K_w * Metric.infDist xCurr XStar)
    (hGap : ‖g xCurr - g xPrev‖ ≤ K_d * Metric.infDist xPrev XStar)
    (hStep : Metric.infDist xCurr XStar ≤ C₀ * Metric.infDist xPrev XStar ^ μ)
    (hwRatio : ‖andersonResidual g xCurr‖ ≤ r * ‖andersonResidual g xPrev‖)
    (hwPrev : andersonResidual g xPrev ≠ 0) :
    Metric.infDist (adaptiveGammaStepPow (innerₗ H) p r xCurr xPrev
        (andersonResidual g xCurr) (andersonResidual g xPrev)) XStar ≤
      (C + ((K_w / (1 - C * ρ ^ (μ - 1))) ^ p * K_d / (1 - r ^ p)) *
          ρ ^ ((μ * (p - μ) - (p - 1)) / μ) * C₀ ^ ((p - 1) / μ)) *
        Metric.infDist xCurr XStar ^ μ :=
  infDist_adaptiveGammaStepPow_le hX hμ1 hμp hρ hC0 hCρ hr0 hr1 hKw hKd hC0'
    hxCurr hxPrev
    (by simpa [andersonResidual_apply] using hgCurr)
    (by simpa [andersonResidual_apply] using hgPrev)
    hwCurr (by
      have heq : (xCurr - xPrev) + (andersonResidual g xCurr - andersonResidual g xPrev) =
          g xCurr - g xPrev := by simp only [andersonResidual_apply]; abel
      rw [heq]; exact hGap)
    hStep hwRatio hwPrev

end SuperlinearOrderPreservation

section WitnessesAndSharpness

private lemma norm_euclid2_pair (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private noncomputable def euclid2QuadMap (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[x 0 ^ 2, x 1 ^ 2]

private lemma norm_euclid2QuadMap_le (x : EuclideanSpace ℝ (Fin 2)) :
    ‖euclid2QuadMap x - 0‖ ≤ 1 * ‖x - 0‖ ^ (2 : ℝ) := by
  rw [sub_zero, sub_zero, one_mul, Real.rpow_two, EuclideanSpace.norm_eq,
    EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [euclid2QuadMap, Real.norm_eq_abs, sq_abs]
  have hsq : ((x 0 ^ 2) ^ 2 + (x 1 ^ 2) ^ 2) ≤ (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (add_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- Positive non-vacuity witness in `EuclideanSpace ℝ (Fin 2)`: for $g(x_1, x_2) = (x_1^2, x_2^2)$
with $x^* = 0$, $C = 1$, $\mu = 2$, $\rho = 1/2$, $r = 1/2$, and non-collinear iterates
$x_{\mathrm{prev}} = (1/4, 0)$ and $x_{\mathrm{curr}} = (0, 1/32)$, we have $C \rho^{\mu - 1} = 1/2
< 1$, $\|w_{\mathrm{curr}}\| \le r \|w_{\mathrm{prev}}\|$, interior safeguarding
$0 < \lambda_3 < 1$ with exact equality `abs_adaptiveGammaPow_mul_eq`, safeguarded gain bounds
$(1 - r)/(1 + r) \le \tilde{\theta} \le 1$, and order-$2$ preservation
`norm_adaptiveGammaStepPow_sub_le` at both $p = 2$ and $p = 3$. -/
theorem exists_adaptiveGammaStep_euclid2_witness :
    ∃ (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xStar xCurr xPrev : EuclideanSpace ℝ (Fin 2)),
      let wCurr := andersonResidual g xCurr
      let wPrev := andersonResidual g xPrev
      let B := innerₗ (EuclideanSpace ℝ (Fin 2))
      let η := formNorm B wCurr / formNorm B wPrev
      let γ := andersonOneWeight B wCurr wPrev
      let lam3 := adaptiveGammaPow 3 (1 / 2) η γ
      g xStar = xStar ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), ‖x - xStar‖ ≤ 1 / 2 →
        ‖g x - xStar‖ ≤ 1 * ‖x - xStar‖ ^ (2 : ℝ)) ∧
      ‖xCurr - xStar‖ ≤ 1 / 2 ∧ ‖xPrev - xStar‖ ≤ 1 / 2 ∧
      ‖wCurr‖ ≤ (1 / 2 : ℝ) * ‖wPrev‖ ∧ wPrev ≠ 0 ∧
      0 < lam3 ∧ lam3 < 1 ∧
      (1 - (1 / 2 : ℝ)) / (1 + 1 / 2) ≤ safeguardedGain B wCurr wPrev lam3 ∧
      safeguardedGain B wCurr wPrev lam3 ≤ 1 ∧
      ‖adaptiveGammaStep B (1 / 2) xCurr xPrev wCurr wPrev - xStar‖ ≤
        1 * ((1 + ((1 + 1 * (1 / 2 : ℝ) ^ ((2 : ℝ) - 1)) /
          (1 - 1 * (1 / 2 : ℝ) ^ ((2 : ℝ) - 1))) ^ (2 : ℝ) * (1 / 2 : ℝ) ^ ((2 : ℝ) - 2)) /
          (1 - (1 / 2 : ℝ) ^ (2 : ℝ))) * ‖xCurr - xStar‖ ^ (2 : ℝ) := by
  let xPrev : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ) / 4, 0]
  let xCurr : EuclideanSpace ℝ (Fin 2) := !₂[0, (1 : ℝ) / 32]
  let wPrev := andersonResidual euclid2QuadMap xPrev
  let wCurr := andersonResidual euclid2QuadMap xCurr
  let B := innerₗ (EuclideanSpace ℝ (Fin 2))
  have hFix : euclid2QuadMap 0 = 0 := by ext i; fin_cases i <;> simp [euclid2QuadMap]
  have hwPrev_val : wPrev = !₂[-(3 : ℝ) / 16, 0] := by
    ext i; fin_cases i <;>
      · simp only [wPrev, andersonResidual_apply, euclid2QuadMap, xPrev, Matrix.cons_val_zero,
          Matrix.cons_val_one]; norm_num
  have hwCurr_val : wCurr = !₂[0, -(31 : ℝ) / 1024] := by
    ext i; fin_cases i <;>
      · simp only [wCurr, andersonResidual_apply, euclid2QuadMap, xCurr, Matrix.cons_val_zero,
          Matrix.cons_val_one]; norm_num
  have hnorm_xPrev : ‖xPrev‖ = 1 / 4 := by
    rw [norm_euclid2_pair, show (1 / 4 : ℝ) ^ 2 + 0 ^ 2 = (1 / 4 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hnorm_xCurr : ‖xCurr‖ = 1 / 32 := by
    rw [norm_euclid2_pair, show (0 : ℝ) ^ 2 + (1 / 32 : ℝ) ^ 2 = (1 / 32 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hnorm_wPrev : ‖wPrev‖ = 3 / 16 := by
    rw [hwPrev_val, norm_euclid2_pair,
      show (-(3 : ℝ) / 16) ^ 2 + 0 ^ 2 = (3 / 16 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnorm_wCurr : ‖wCurr‖ = 31 / 1024 := by
    rw [hwCurr_val, norm_euclid2_pair,
      show (0 : ℝ) ^ 2 + (-(31 : ℝ) / 1024) ^ 2 = (31 / 1024 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hwPrev_ne : wPrev ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnorm_wPrev; norm_num at hnorm_wPrev
  have hwCurr_ne : wCurr ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnorm_wCurr; norm_num at hnorm_wCurr
  have hη_val : formNorm B wCurr / formNorm B wPrev = 31 / 192 := by
    simp only [B, formNorm_innerₗ, hnorm_wCurr, hnorm_wPrev]; norm_num
  have hinner_eq : B wCurr (wCurr - wPrev) = (31 / 1024 : ℝ) ^ 2 := by
    have heq : B wCurr (wCurr - wPrev) = ∑ i : Fin 2, wCurr i * (wCurr - wPrev) i := by
      change inner ℝ wCurr (wCurr - wPrev) = _
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _
    rw [heq, Fin.sum_univ_two, hwCurr_val, hwPrev_val]; norm_num
  have hdiff_sq : formNorm B (wCurr - wPrev) ^ 2 = (31 / 1024 : ℝ) ^ 2 + (3 / 16 : ℝ) ^ 2 := by
    rw [formNorm_innerₗ, EuclideanSpace.norm_eq, Real.sq_sqrt
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two, hwCurr_val, hwPrev_val]
    norm_num [Real.norm_eq_abs]
  have hγ_val : andersonOneWeight B wCurr wPrev = 961 / 37825 := by
    rw [andersonOneWeight_def, hinner_eq, hdiff_sq]; norm_num
  have hlam3_pos : 0 < adaptiveGammaPow 3 (1 / 2)
      (formNorm B wCurr / formNorm B wPrev) (andersonOneWeight B wCurr wPrev) := by
    rw [hη_val, hγ_val, adaptiveGammaPow_def]; norm_num
  have hlam3_lt : adaptiveGammaPow 3 (1 / 2)
      (formNorm B wCurr / formNorm B wPrev) (andersonOneWeight B wCurr wPrev) < 1 := by
    rw [hη_val, hγ_val, adaptiveGammaPow_def]; norm_num
  have hB_form : IsInnerProductForm B := isInnerProductForm_innerₗ _
  refine ⟨euclid2QuadMap, 0, xCurr, xPrev, hFix, fun x _ ↦ norm_euclid2QuadMap_le x,
    by simpa [hnorm_xCurr] using (by norm_num : (1 / 32 : ℝ) ≤ 1 / 2),
    by simpa [hnorm_xPrev] using (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2),
    by rw [hnorm_wCurr, hnorm_wPrev]; norm_num, hwPrev_ne, hlam3_pos, hlam3_lt,
    div_le_safeguardedGain hB_form (by norm_num : (2 : ℝ) ≤ 3) (by norm_num) (by norm_num)
      hwCurr_ne (by rw [hη_val]; norm_num),
    safeguardedGain_le_one hB_form wCurr wPrev hlam3_pos.le (hlam3_lt.le.trans (by norm_num)),
    norm_adaptiveGammaStep_sub_le (by norm_num) le_rfl (by norm_num) zero_le_one (by norm_num)
      (by norm_num) (by norm_num)
      (by simpa [hnorm_xCurr] using (by norm_num : (1 / 32 : ℝ) ≤ 1 / 2))
      (by simpa [hnorm_xPrev] using (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2))
      (by simpa [andersonResidual_apply] using norm_euclid2QuadMap_le xCurr)
      (by simpa [andersonResidual_apply] using norm_euclid2QuadMap_le xPrev)
      (by rw [hnorm_wCurr, hnorm_wPrev]; norm_num) hwPrev_ne⟩

/-- Sharpness counterexample for $C \rho^{\mu - 1} = 1$: for $g(x) = 2x^2$ on $\mathbb{R}$,
$x^* = 0$, $C = 2$, $\mu = 2$, $\rho = 1/2$ (so $C \rho^{\mu - 1} = 1$), and $r = 1/2$, we have
$g(0) = 0$ and $\|g(x) - 0\| \le 2 \|x - 0\|^2$ everywhere, yet no uniform constant $\hat{C}$
bounds $\|x_{\mathrm{next}} - 0\| \le \hat{C} \|x_{\mathrm{curr}} - 0\|^2$ across all
$x_{\mathrm{curr}}, x_{\mathrm{prev}} \in B_{1/2}(0)$ satisfying $\|w_{\mathrm{curr}}\| \le
\frac{1}{2} \|w_{\mathrm{prev}}\|$ and $w_{\mathrm{prev}} \ne 0$. -/
theorem not_uniform_adaptiveGammaStep_sub_le_two_sq :
    let g : ℝ → ℝ := fun x ↦ 2 * x ^ 2
    g 0 = 0 ∧
    (∀ x : ℝ, ‖g x - 0‖ ≤ 2 * ‖x - 0‖ ^ (2 : ℝ)) ∧
    ((2 : ℝ) * (1 / 2 : ℝ) ^ ((2 : ℝ) - 1) = 1) ∧
    ∀ C_hat : ℝ, ∃ xCurr xPrev : ℝ,
      xCurr ∈ Metric.ball (0 : ℝ) (1 / 2) ∧
      xPrev ∈ Metric.ball (0 : ℝ) (1 / 2) ∧
      ‖andersonResidual g xCurr‖ ≤ (1 / 2 : ℝ) * ‖andersonResidual g xPrev‖ ∧
      andersonResidual g xPrev ≠ 0 ∧
      C_hat * ‖xCurr - 0‖ ^ (2 : ℝ) <
        ‖adaptiveGammaStep (innerₗ ℝ) (1 / 2) xCurr xPrev
          (andersonResidual g xCurr) (andersonResidual g xPrev) - 0‖ := by
  dsimp only
  refine ⟨by norm_num, fun x ↦ ?_, by norm_num, fun C_hat ↦ ?_⟩
  · rw [sub_zero, sub_zero, Real.rpow_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow, sq_abs]
  · set M : ℝ := max C_hat 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C_hat 1)
    set ε : ℝ := min (1 / 100) (1 / (1000 * M))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos one_pos (by positivity))
    have hε_le_100 : ε ≤ 1 / 100 := min_le_left _ _
    have hε_le_M : ε ≤ 1 / (1000 * M) := min_le_right _ _
    set xCurr : ℝ := ε / 4
    set xPrev : ℝ := 1 / 2 - ε
    set g : ℝ → ℝ := fun x ↦ 2 * x ^ 2
    set wCurr : ℝ := andersonResidual g xCurr
    set wPrev : ℝ := andersonResidual g xPrev
    have hwCurr_eq : wCurr = -(ε / 4) * (1 - ε / 2) := by
      simp only [wCurr, andersonResidual_apply, g, xCurr]; ring
    have hwPrev_eq : wPrev = -ε * (1 - 2 * ε) := by
      simp only [wPrev, andersonResidual_apply, g, xPrev]; ring
    have hwCurr_neg : wCurr < 0 := by rw [hwCurr_eq]; nlinarith
    have hwPrev_neg : wPrev < 0 := by rw [hwPrev_eq]; nlinarith
    have hnorm_wCurr : ‖wCurr‖ = (ε / 4) * (1 - ε / 2) := by
      rw [Real.norm_eq_abs, abs_of_neg hwCurr_neg, hwCurr_eq]; ring
    have hnorm_wPrev : ‖wPrev‖ = ε * (1 - 2 * ε) := by
      rw [Real.norm_eq_abs, abs_of_neg hwPrev_neg, hwPrev_eq]; ring
    have hwRatio : ‖wCurr‖ ≤ (1 / 2 : ℝ) * ‖wPrev‖ := by rw [hnorm_wCurr, hnorm_wPrev]; nlinarith
    set η : ℝ := formNorm (innerₗ ℝ) wCurr / formNorm (innerₗ ℝ) wPrev
    have hη_eq : η = (1 - ε / 2) / (4 * (1 - 2 * ε)) := by
      simp only [η, formNorm_innerₗ, hnorm_wCurr, hnorm_wPrev]; field_simp [hε_pos.ne']
    have hη_ge : 1 / 4 ≤ η := by rw [hη_eq, le_div_iff₀ (by linarith)]; nlinarith
    have hη_le : η ≤ 1 / 3 := by rw [hη_eq, div_le_iff₀ (by linarith)]; nlinarith
    have hwCurr_sub_pos : 0 < wCurr - wPrev := by rw [hwCurr_eq, hwPrev_eq]; nlinarith
    set γ : ℝ := andersonOneWeight (innerₗ ℝ) wCurr wPrev
    have hγ_eq : γ = wCurr / (wCurr - wPrev) := by
      dsimp only [γ]; rw [andersonOneWeight_def, formNorm_innerₗ, Real.norm_eq_abs, sq_abs]
      change inner ℝ wCurr (wCurr - wPrev) / (wCurr - wPrev) ^ 2 = _
      rw [RCLike.inner_apply, conj_trivial]; field_simp [hwCurr_sub_pos.ne']
    have hγ_neg : γ < 0 := by rw [hγ_eq]; exact div_neg_of_neg_of_pos hwCurr_neg hwCurr_sub_pos
    have h1mγ_eq : 1 - γ = -wPrev / (wCurr - wPrev) := by
      rw [hγ_eq]; field_simp [hwCurr_sub_pos.ne']; ring
    have hratio_eq : |γ| / |1 - γ| = η := by
      rw [h1mγ_eq, hγ_eq, abs_div, abs_div, abs_of_neg hwCurr_neg, abs_neg,
        abs_of_neg hwPrev_neg, abs_of_pos hwCurr_sub_pos]
      have hnorm_c : ‖wCurr‖ = -wCurr := by rw [Real.norm_eq_abs, abs_of_neg hwCurr_neg]
      have hnorm_p : ‖wPrev‖ = -wPrev := by rw [Real.norm_eq_abs, abs_of_neg hwPrev_neg]
      simp only [η, formNorm_innerₗ, hnorm_c, hnorm_p]
      field_simp [hwCurr_sub_pos.ne', hwPrev_neg.ne]
    have hlamγ_eq : adaptiveGammaPow 2 (1 / 2) η γ * γ = -(η ^ 2 / (1 - η ^ 2)) := by
      have hβ_eq : min η (1 / 2) * η ^ ((2 : ℝ) - 1) = η ^ 2 := by
        rw [min_eq_left (by linarith), show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, sq]
      have hlam_eq : adaptiveGammaPow 2 (1 / 2) η γ = η ^ 2 / (γ * (η ^ 2 + -1)) := by
        rw [adaptiveGammaPow_def, hβ_eq, hratio_eq]
        have hnot : ¬ (γ = 0 ∨ 1 ≤ γ) := not_or.mpr ⟨hγ_neg.ne, by linarith⟩
        have hgt : η > η ^ 2 := by nlinarith
        have hnpos : ¬ 0 < γ := not_lt.mpr hγ_neg.le
        simp [hnot, hgt, hnpos]
      rw [hlam_eq, show η ^ 2 + -1 = -(1 - η ^ 2) by ring]
      field_simp [hγ_neg.ne, (by nlinarith : 1 - η ^ 2 ≠ 0)]
    have hneg_lamγ_ge : 1 / 15 ≤ -(adaptiveGammaPow 2 (1 / 2) η γ * γ) := by
      rw [hlamγ_eq, neg_neg, le_div_iff₀ (by nlinarith)]; nlinarith
    have hxNext_le :
        adaptiveGammaStep (innerₗ ℝ) (1 / 2) xCurr xPrev wCurr wPrev ≤ -(1 / 100) := by
      rw [adaptiveGammaStep_def]
      change adaptiveGammaStepPow (innerₗ ℝ) 2 (1 / 2) xCurr xPrev
        (andersonResidual g xCurr) (andersonResidual g xPrev) ≤ -(1 / 100)
      rw [adaptiveGammaStepPow_andersonResidual]; simp only [smul_eq_mul]
      set t := adaptiveGammaPow 2 (1 / 2) η γ * γ
      have hg_diff : 1 / 4 ≤ g xPrev - g xCurr := by simp only [g, xPrev, xCurr]; nlinarith
      have hg_curr_le : g xCurr ≤ 1 / 80000 := by simp only [g, xCurr]; nlinarith
      have hprod : (1 / 15 : ℝ) * (1 / 4) ≤ (-t) * (g xPrev - g xCurr) :=
        mul_le_mul hneg_lamγ_ge hg_diff (by norm_num) (by linarith)
      change g xCurr - t * (g xCurr - g xPrev) ≤ -(1 / 100)
      rw [show g xCurr - t * (g xCurr - g xPrev) = g xCurr - (-t) * (g xPrev - g xCurr) by ring]
      linarith
    refine ⟨xCurr, xPrev,
      by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
         dsimp only [xCurr]; linarith,
      by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
           abs_of_pos (by dsimp only [xPrev]; linarith)]
         dsimp only [xPrev]; linarith,
      hwRatio, hwPrev_neg.ne, ?_⟩
    have hnorm_curr : ‖xCurr - 0‖ ^ (2 : ℝ) = (ε / 4) ^ 2 := by
      rw [sub_zero, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    have hnorm_next :
        1 / 100 ≤ ‖adaptiveGammaStep (innerₗ ℝ) (1 / 2) xCurr xPrev wCurr wPrev - 0‖ := by
      rw [sub_zero, Real.norm_eq_abs]; exact le_trans (by linarith) (neg_le_abs _)
    have hChat_le : C_hat * (ε / 4) ^ 2 < 1 / 100 := by
      have h1 : C_hat * (ε / 4) ^ 2 ≤ M * (ε / 4) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left C_hat 1) (sq_nonneg _)
      have hεM : M * ε ≤ 1 / 1000 := by
        have := (le_div_iff₀ (by positivity : 0 < 1000 * M)).mp hε_le_M; linarith
      have h2 : M * (ε / 4) ^ 2 = (M * ε) * ε / 16 := by ring
      have h3 : (M * ε) * ε / 16 ≤ (1 / 1000 : ℝ) * (1 / 100) / 16 :=
        div_le_div_of_nonneg_right (mul_le_mul hεM hε_le_100 hε_pos.le (by norm_num)) (by norm_num)
      linarith
    rw [hnorm_curr]; exact hChat_le.trans_le hnorm_next

end WitnessesAndSharpness

end FixedPoint
