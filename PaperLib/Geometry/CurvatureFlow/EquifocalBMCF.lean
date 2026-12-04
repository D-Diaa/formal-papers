module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Backward Mean Curvature Flow for Equifocal Hypersurfaces

Under standard Lean axioms, analytic theory of one-dimensional backward mean curvature flow (BMCF)
for parallel
families of equifocal hypersurfaces in a compact symmetric space of positive Einstein constant
$\kappa > 0$. Taking raw focal parameters $(l, \kappa, g_F, m_1, m_2)$ directly, this module
establishes:

1. Focal invariants $\delta_F, \varepsilon_F$, scaled angle $\bar{\theta}$, minimal angle
   $\theta_{\min}$, curvature functionals $H(\theta)$, $\|A(\theta)\|^2$,
   $\|\mathring{A}(\theta)\|^2$, and the Riccati law $(-H)'(\theta) = \|A(\theta)\|^2 + \kappa$.
2. Exact closed-form BMCF trajectory $\theta(t)$ for $t \ge 0$, ODE verification
   $\theta'(t) = H(\theta(t))$, uniqueness among interior solutions, and convergence
   $\theta(t) \to \theta_{\min}$.
3. Long-time asymptotics for $H(\theta(t))^2 e^{t / \varepsilon_F}$ and $\|A(\theta(t))\|^2$,
   ratio constancy and nonnegativity rigidity at $\varepsilon_F = (2\kappa)^{-1}$, global upper
   bounds and two-sided late-time pinching for $\|A(\theta(t))\|^2 / H(\theta(t))^2$, and
   five-case signed pinching estimates for $\|\mathring{A}(\theta(t))\|^2$ near $\theta_{\min}$.
4. Einstein-rescaled constants $\alpha, \beta, \gamma, \psi_F$, transfer corollaries, and the
   unit-sphere specialization $\varepsilon_F = (2 n g_F)^{-1}$.

## Main declarations

- **Focal invariants & minimal angle**: `TauCeti.equifocalDelta`, `TauCeti.equifocalEpsilon`,
  `TauCeti.equifocalScaledAngle`, `TauCeti.equifocalMinimalScaledAngle`,
  `TauCeti.equifocalMinimalAngle`, `TauCeti.equifocalDelta_add_cos_eq_zero_iff`,
  `TauCeti.one_sub_equifocalDelta_sq_eq`, `TauCeti.one_add_abs_equifocalDelta`.
- **Curvature functionals & BMCF flow**: `TauCeti.equifocalMeanCurvature`,
  `TauCeti.equifocalShapeNormSq`, `TauCeti.equifocalTracelessNormSq`,
  `TauCeti.hasDerivAt_neg_equifocalMeanCurvature`, `TauCeti.equifocalBMCFCos`,
  `TauCeti.equifocalBMCFAngle`, `TauCeti.hasDerivAt_equifocalBMCFAngle`,
  `TauCeti.eq_equifocalBMCFAngle_of_hasDerivAt`, `TauCeti.tendsto_equifocalBMCFAngle`.
- **Asymptotics & pinching**: `TauCeti.tendsto_equifocalMeanCurvature_sq_mul_exp`,
  `TauCeti.tendsto_equifocalShapeNormSq`,
  `TauCeti.equifocalShapeNormSq_div_meanCurvature_sq_eq_of_eps_eq`,
  `TauCeti.equifocalDelta_eq_zero_of_shapeNormSq_nonneg_of_eps_eq`,
  `TauCeti.equifocalShapeNormSq_div_meanCurvature_sq_lt`,
  `TauCeti.exists_equifocalShapeNormSq_div_meanCurvature_sq_pinching`,
  `TauCeti.equifocalTracelessNormSq_sub_limit_eq`,
  `TauCeti.equifocalTracelessNormSq_pinching_zero`,
  `TauCeti.equifocalTracelessNormSq_pinching_pos`, `_pos_lt`, `_pos_gt`,
  `TauCeti.equifocalTracelessNormSq_pinching_neg`, `_neg_lt`, `_neg_gt`.
- **Einstein-rescaled constants & sphere specialization**: `TauCeti.equifocalAlpha`,
  `TauCeti.equifocalBeta`, `TauCeti.equifocalGamma`, `TauCeti.equifocalPsi`,
  `TauCeti.equifocalEpsilon_sphere`, `TauCeti.equifocal_nonvacuity_witnesses`.
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti

/-! ### Focal Invariants and Minimal Hypersurface Angle -/

section FocalInvariants

/-- The multiplicity asymmetry invariant $\delta_F = \frac{m_1 - m_2}{m_1 + m_2}$ of an equifocal
hypersurface with alternating focal multiplicities $m_1, m_2 \in \mathbb{N}$. -/
def equifocalDelta (m₁ m₂ : ℕ) : ℝ :=
  ((m₁ : ℝ) - (m₂ : ℝ)) / ((m₁ : ℝ) + (m₂ : ℝ))

/-- Definitional expansion of `equifocalDelta`. -/
theorem equifocalDelta_def (m₁ m₂ : ℕ) :
    equifocalDelta m₁ m₂ = ((m₁ : ℝ) - (m₂ : ℝ)) / ((m₁ : ℝ) + (m₂ : ℝ)) := by rfl

/-- For positive focal multiplicities $m_1, m_2 > 0$, $|\delta_F| < 1$. -/
theorem abs_equifocalDelta_lt_one {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    |equifocalDelta m₁ m₂| < 1 := by
  have h1 : (0 : ℝ) < m₁ := Nat.cast_pos.mpr hm₁
  have h2 : (0 : ℝ) < m₂ := Nat.cast_pos.mpr hm₂
  have hsum : (0 : ℝ) < (m₁ : ℝ) + (m₂ : ℝ) := by linarith
  rw [equifocalDelta_def, abs_div, abs_of_pos hsum, div_lt_one hsum]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- For positive focal multiplicities $m_1, m_2 > 0$, $\delta_F^2 < 1$. -/
theorem equifocalDelta_sq_lt_one {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (equifocalDelta m₁ m₂) ^ 2 < 1 := by
  have h := abs_equifocalDelta_lt_one hm₁ hm₂
  nlinarith [sq_abs (equifocalDelta m₁ m₂), abs_nonneg (equifocalDelta m₁ m₂)]

/-- For positive focal multiplicities $m_1, m_2 > 0$, $1 - \delta_F^2 > 0$. -/
theorem one_sub_equifocalDelta_sq_pos {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    0 < 1 - (equifocalDelta m₁ m₂) ^ 2 :=
  sub_pos.mpr (equifocalDelta_sq_lt_one hm₁ hm₂)

/-- Exact factorization $1 - \delta_F^2 = \frac{4 m_1 m_2}{(m_1 + m_2)^2}$ for $m_1 + m_2 > 0$. -/
theorem one_sub_equifocalDelta_sq_eq {m₁ m₂ : ℕ} (hm : 0 < m₁ + m₂) :
    1 - (equifocalDelta m₁ m₂) ^ 2 =
      4 * (m₁ : ℝ) * (m₂ : ℝ) / ((m₁ : ℝ) + (m₂ : ℝ)) ^ 2 := by
  have hsum : (m₁ : ℝ) + (m₂ : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [equifocalDelta_def]; field_simp [hsum]; ring

/-- The asymmetry invariant $\delta_F$ vanishes if and only if $m_1 = m_2$. -/
theorem equifocalDelta_eq_zero_iff (m₁ m₂ : ℕ) : equifocalDelta m₁ m₂ = 0 ↔ m₁ = m₂ := by
  rw [equifocalDelta_def, div_eq_zero_iff]
  refine ⟨?_, fun h ↦ by subst h; exact Or.inl (sub_self _)⟩
  rintro (h | h)
  · exact_mod_cast sub_eq_zero.mp h
  · have h0 : m₁ + m₂ = 0 := by exact_mod_cast h
    omega

/-- The asymmetry invariant $\delta_F$ is positive if and only if $m_2 < m_1$. -/
theorem equifocalDelta_pos_iff (m₁ m₂ : ℕ) : 0 < equifocalDelta m₁ m₂ ↔ m₂ < m₁ := by
  rw [equifocalDelta_def]
  by_cases hsum : m₁ + m₂ = 0
  · obtain ⟨rfl, rfl⟩ : m₁ = 0 ∧ m₂ = 0 := by omega
    simp
  · have hpos : (0 : ℝ) < (m₁ : ℝ) + (m₂ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hsum
    rw [div_pos_iff_of_pos_right hpos, sub_pos]; exact_mod_cast Iff.rfl

/-- The asymmetry invariant $\delta_F$ is negative if and only if $m_1 < m_2$. -/
theorem equifocalDelta_neg_iff (m₁ m₂ : ℕ) : equifocalDelta m₁ m₂ < 0 ↔ m₁ < m₂ := by
  rw [equifocalDelta_def]
  by_cases hsum : m₁ + m₂ = 0
  · obtain ⟨rfl, rfl⟩ : m₁ = 0 ∧ m₂ = 0 := by omega
    simp
  · have hpos : (0 : ℝ) < (m₁ : ℝ) + (m₂ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hsum
    rw [div_neg_iff]
    refine ⟨?_, fun h ↦ Or.inr ⟨sub_neg.mpr (Nat.cast_lt.mpr h), hpos⟩⟩
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · linarith
    · exact_mod_cast sub_neg.mp h

/-- Whenever $m_1 + m_2 > 0$, $1 + |\delta_F| = \frac{2 \max(m_1, m_2)}{m_1 + m_2}$. -/
theorem one_add_abs_equifocalDelta {m₁ m₂ : ℕ} (hm : 0 < m₁ + m₂) :
    1 + |equifocalDelta m₁ m₂| = 2 * (max m₁ m₂ : ℝ) / ((m₁ : ℝ) + (m₂ : ℝ)) := by
  have hpos : (0 : ℝ) < (m₁ : ℝ) + (m₂ : ℝ) := by exact_mod_cast hm
  rw [equifocalDelta_def, abs_div, abs_of_pos hpos]
  rcases le_total (m₁ : ℝ) (m₂ : ℝ) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h]; field_simp [hpos.ne']; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h]; field_simp [hpos.ne']; ring

/-- The decay-scale invariant $\varepsilon_F = \left(\frac{l}{2 g_F \pi}\right)^2 / (m_1 + m_2)$. -/
def equifocalEpsilon (l : ℝ) (gF m₁ m₂ : ℕ) : ℝ :=
  (l / (2 * (gF : ℝ) * Real.pi)) ^ 2 / ((m₁ : ℝ) + (m₂ : ℝ))

/-- Definitional expansion of `equifocalEpsilon`. -/
theorem equifocalEpsilon_def (l : ℝ) (gF m₁ m₂ : ℕ) :
    equifocalEpsilon l gF m₁ m₂ =
      (l / (2 * (gF : ℝ) * Real.pi)) ^ 2 / ((m₁ : ℝ) + (m₂ : ℝ)) := by rfl

/-- Positivity of $\varepsilon_F$ for $l > 0$, $g_F > 0$, and $m_1 + m_2 > 0$. -/
theorem equifocalEpsilon_pos {l : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l) (hg : 0 < gF)
    (hm : 0 < m₁ + m₂) : 0 < equifocalEpsilon l gF m₁ m₂ := by
  have hg' : (0 : ℝ) < gF := Nat.cast_pos.mpr hg
  have hm' : (0 : ℝ) < (m₁ : ℝ) + (m₂ : ℝ) := by exact_mod_cast hm
  rw [equifocalEpsilon_def]; positivity

/-- The rescaled focal angle $\bar{\theta} = \pi \frac{2 g_F}{l} \theta$. -/
def equifocalScaledAngle (l : ℝ) (gF : ℕ) (θ : ℝ) : ℝ :=
  Real.pi * (2 * (gF : ℝ) / l) * θ

/-- Definitional expansion of `equifocalScaledAngle`. -/
theorem equifocalScaledAngle_def (l : ℝ) (gF : ℕ) (θ : ℝ) :
    equifocalScaledAngle l gF θ = Real.pi * (2 * (gF : ℝ) / l) * θ := by rfl

/-- Positivity of the scaled angle $\bar{\theta}$ on $\theta > 0$ when $l > 0$ and $g_F > 0$. -/
theorem equifocalScaledAngle_pos {l θ : ℝ} {gF : ℕ} (hl : 0 < l) (hg : 0 < gF) (hθ : 0 < θ) :
    0 < equifocalScaledAngle l gF θ := by
  have hg' : (0 : ℝ) < gF := Nat.cast_pos.mpr hg
  rw [equifocalScaledAngle_def]; positivity

/-- Upper bound $\bar{\theta} < \pi$ for $\theta < l / (2 g_F)$ when $l > 0$ and $g_F > 0$. -/
theorem equifocalScaledAngle_lt_pi {l θ : ℝ} {gF : ℕ} (hl : 0 < l) (hg : 0 < gF)
    (hθ : θ < l / (2 * (gF : ℝ))) : equifocalScaledAngle l gF θ < Real.pi := by
  have hg' : (0 : ℝ) < gF := Nat.cast_pos.mpr hg
  have h1 : θ * (2 * (gF : ℝ)) < l := (lt_div_iff₀ (show (0 : ℝ) < 2 * gF by positivity)).mp hθ
  have hmul : 2 * (gF : ℝ) / l * θ < 1 := by rw [div_mul_eq_mul_div, div_lt_one hl]; linarith
  rw [equifocalScaledAngle_def]; nlinarith [Real.pi_pos]

/-- Transfer identity $\delta_F + \cos(\bar{\theta}_0) = \delta_F - \cos a$ when
$\bar{\theta}_0 = \pi - a$. -/
theorem equifocalDelta_add_cos_of_scaledAngle_eq_pi_sub {l θ₀ a : ℝ} {gF m₁ m₂ : ℕ}
    (h : equifocalScaledAngle l gF θ₀ = Real.pi - a) :
    equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ₀) =
      equifocalDelta m₁ m₂ - Real.cos a := by
  rw [h, Real.cos_pi_sub, sub_eq_add_neg]

/-- The minimal scaled angle $\bar{\theta}_{\min} = \arccos(-\delta_F) \in (0, \pi)$. -/
def equifocalMinimalScaledAngle (m₁ m₂ : ℕ) : ℝ :=
  Real.arccos (-equifocalDelta m₁ m₂)

/-- Definitional expansion of `equifocalMinimalScaledAngle`. -/
theorem equifocalMinimalScaledAngle_def (m₁ m₂ : ℕ) :
    equifocalMinimalScaledAngle m₁ m₂ = Real.arccos (-equifocalDelta m₁ m₂) := by rfl

/-- For positive multiplicities $m_1, m_2 > 0$, $\bar{\theta}_{\min} > 0$. -/
theorem equifocalMinimalScaledAngle_pos {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    0 < equifocalMinimalScaledAngle m₁ m₂ :=
  Real.arccos_pos.mpr (by linarith [(abs_lt.mp (abs_equifocalDelta_lt_one hm₁ hm₂)).1])

/-- For positive multiplicities $m_1, m_2 > 0$, $\bar{\theta}_{\min} < \pi$. -/
theorem equifocalMinimalScaledAngle_lt_pi {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    equifocalMinimalScaledAngle m₁ m₂ < Real.pi :=
  Real.arccos_lt_pi.mpr (by linarith [(abs_lt.mp (abs_equifocalDelta_lt_one hm₁ hm₂)).2])

/-- The minimal scaled angle satisfies $\delta_F + \cos(\bar{\theta}_{\min}) = 0$. -/
theorem equifocalDelta_add_cos_equifocalMinimalScaledAngle {m₁ m₂ : ℕ} (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) :
    equifocalDelta m₁ m₂ + Real.cos (equifocalMinimalScaledAngle m₁ m₂) = 0 := by
  have h := abs_lt.mp (abs_equifocalDelta_lt_one hm₁ hm₂)
  rw [equifocalMinimalScaledAngle_def, Real.cos_arccos (by linarith) (by linarith)]; ring

/-- The focal distance $\theta_{\min} = \frac{l}{2 g_F \pi} \arccos(-\delta_F)$ of the unique
minimal hypersurface in the parallel equifocal family. -/
def equifocalMinimalAngle (l : ℝ) (gF m₁ m₂ : ℕ) : ℝ :=
  (l / (2 * (gF : ℝ) * Real.pi)) * Real.arccos (-equifocalDelta m₁ m₂)

/-- Definitional expansion of `equifocalMinimalAngle`. -/
theorem equifocalMinimalAngle_def (l : ℝ) (gF m₁ m₂ : ℕ) :
    equifocalMinimalAngle l gF m₁ m₂ =
      (l / (2 * (gF : ℝ) * Real.pi)) * Real.arccos (-equifocalDelta m₁ m₂) := by rfl

/-- For $l > 0$, $g_F > 0$, and $m_1, m_2 > 0$, $\theta_{\min} > 0$. -/
theorem equifocalMinimalAngle_pos {l : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l) (hg : 0 < gF)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) : 0 < equifocalMinimalAngle l gF m₁ m₂ := by
  have hg' : (0 : ℝ) < gF := Nat.cast_pos.mpr hg
  rw [equifocalMinimalAngle_def]
  exact mul_pos (by positivity) (equifocalMinimalScaledAngle_pos hm₁ hm₂)

/-- For $l > 0$, $g_F > 0$, and $m_1, m_2 > 0$, $\theta_{\min} < l / (2 g_F)$. -/
theorem equifocalMinimalAngle_lt {l : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l) (hg : 0 < gF)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) : equifocalMinimalAngle l gF m₁ m₂ < l / (2 * (gF : ℝ)) := by
  have hg' : (0 : ℝ) < gF := Nat.cast_pos.mpr hg
  rw [equifocalMinimalAngle_def]
  calc (l / (2 * (gF : ℝ) * Real.pi)) * Real.arccos (-equifocalDelta m₁ m₂)
      < (l / (2 * (gF : ℝ) * Real.pi)) * Real.pi :=
        mul_lt_mul_of_pos_left (equifocalMinimalScaledAngle_lt_pi hm₁ hm₂) (by positivity)
    _ = l / (2 * (gF : ℝ)) := by field_simp [Real.pi_ne_zero, hg'.ne']

/-- Scaling $\theta_{\min}$ recovers $\bar{\theta}_{\min}$ whenever $l \ne 0$ and $g_F \ne 0$. -/
theorem equifocalScaledAngle_equifocalMinimalAngle {l : ℝ} {gF m₁ m₂ : ℕ} (hl : l ≠ 0)
    (hg : gF ≠ 0) :
    equifocalScaledAngle l gF (equifocalMinimalAngle l gF m₁ m₂) =
      equifocalMinimalScaledAngle m₁ m₂ := by
  have hg' : (gF : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg
  rw [equifocalScaledAngle_def, equifocalMinimalAngle_def, equifocalMinimalScaledAngle_def]
  field_simp [hl, hg', Real.pi_ne_zero]

/-- Uniqueness of the minimal hypersurface angle: for $\theta \in (0, l / (2 g_F))$,
$\delta_F + \cos(\bar{\theta}) = 0$ holds if and only if $\theta = \theta_{\min}$. -/
theorem equifocalDelta_add_cos_eq_zero_iff {l θ : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l) (hg : 0 < gF)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hθ0 : 0 < θ) (hθ1 : θ < l / (2 * (gF : ℝ))) :
    equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ) = 0 ↔
      θ = equifocalMinimalAngle l gF m₁ m₂ := by
  have hg' : (0 : ℝ) < gF := Nat.cast_pos.mpr hg
  constructor
  · intro h
    have harc : equifocalScaledAngle l gF θ = Real.arccos (-equifocalDelta m₁ m₂) := by
      rw [show -equifocalDelta m₁ m₂ = Real.cos (equifocalScaledAngle l gF θ) by linarith,
        Real.arccos_cos (equifocalScaledAngle_pos hl hg hθ0).le
          (equifocalScaledAngle_lt_pi hl hg hθ1).le]
    rw [equifocalScaledAngle_def] at harc
    rw [equifocalMinimalAngle_def, ← harc]
    field_simp [hl.ne', hg'.ne', Real.pi_ne_zero]
  · rintro rfl
    rw [equifocalScaledAngle_equifocalMinimalAngle hl.ne' hg.ne']
    exact equifocalDelta_add_cos_equifocalMinimalScaledAngle hm₁ hm₂

/-- For $0 < \theta < \theta_{\min}$, $\delta_F + \cos(\bar{\theta}) > 0$. -/
theorem equifocalDelta_add_cos_pos_of_lt {l θ : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l) (hg : 0 < gF)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hθ0 : 0 < θ)
    (hθm : θ < equifocalMinimalAngle l gF m₁ m₂) :
    0 < equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ) := by
  have hg' : (0 : ℝ) < gF := Nat.cast_pos.mpr hg
  have hθ1 : θ < l / (2 * (gF : ℝ)) := lt_trans hθm (equifocalMinimalAngle_lt hl hg hm₁ hm₂)
  have hs_lt : equifocalScaledAngle l gF θ < equifocalMinimalScaledAngle m₁ m₂ := by
    rw [← equifocalScaledAngle_equifocalMinimalAngle hl.ne' hg.ne', equifocalScaledAngle_def,
      equifocalScaledAngle_def]
    exact mul_lt_mul_of_pos_left hθm (by positivity)
  have hcos := Real.strictAntiOn_cos
    ⟨(equifocalScaledAngle_pos hl hg hθ0).le, (equifocalScaledAngle_lt_pi hl hg hθ1).le⟩
    ⟨(equifocalMinimalScaledAngle_pos hm₁ hm₂).le, (equifocalMinimalScaledAngle_lt_pi hm₁ hm₂).le⟩
    hs_lt
  linarith [equifocalDelta_add_cos_equifocalMinimalScaledAngle hm₁ hm₂]

/-- For $\theta_{\min} < \theta < l / (2 g_F)$, $\delta_F + \cos(\bar{\theta}) < 0$. -/
theorem equifocalDelta_add_cos_neg_of_gt {l θ : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l) (hg : 0 < gF)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hθm : equifocalMinimalAngle l gF m₁ m₂ < θ)
    (hθ1 : θ < l / (2 * (gF : ℝ))) :
    equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ) < 0 := by
  have hg' : (0 : ℝ) < gF := Nat.cast_pos.mpr hg
  have hθ0 : 0 < θ := lt_trans (equifocalMinimalAngle_pos hl hg hm₁ hm₂) hθm
  have hs_lt : equifocalMinimalScaledAngle m₁ m₂ < equifocalScaledAngle l gF θ := by
    rw [← equifocalScaledAngle_equifocalMinimalAngle hl.ne' hg.ne', equifocalScaledAngle_def,
      equifocalScaledAngle_def]
    exact mul_lt_mul_of_pos_left hθm (by positivity)
  have hcos := Real.strictAntiOn_cos
    ⟨(equifocalMinimalScaledAngle_pos hm₁ hm₂).le, (equifocalMinimalScaledAngle_lt_pi hm₁ hm₂).le⟩
    ⟨(equifocalScaledAngle_pos hl hg hθ0).le, (equifocalScaledAngle_lt_pi hl hg hθ1).le⟩ hs_lt
  linarith [equifocalDelta_add_cos_equifocalMinimalScaledAngle hm₁ hm₂]

end FocalInvariants

/-! ### Equifocal Curvature Functionals and Exact BMCF Solution -/

section CurvaturesAndFlow

/-- The mean curvature
$H(\theta) = \frac{\pi g_F (m_1 + m_2)}{l}
  \frac{\delta_F + \cos(\bar{\theta})}{\sin(\bar{\theta})}$. -/
def equifocalMeanCurvature (l : ℝ) (gF m₁ m₂ : ℕ) (θ : ℝ) : ℝ :=
  (Real.pi * (gF : ℝ) * ((m₁ : ℝ) + (m₂ : ℝ)) / l) *
    (equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ)) /
      Real.sin (equifocalScaledAngle l gF θ)

/-- Definitional expansion of `equifocalMeanCurvature`. -/
theorem equifocalMeanCurvature_def (l : ℝ) (gF m₁ m₂ : ℕ) (θ : ℝ) :
    equifocalMeanCurvature l gF m₁ m₂ θ =
      (Real.pi * (gF : ℝ) * ((m₁ : ℝ) + (m₂ : ℝ)) / l) *
        (equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ)) /
          Real.sin (equifocalScaledAngle l gF θ) := by rfl

/-- The squared Hilbert–Schmidt norm of the shape operator
$\|A(\theta)\|^2 = \frac{1}{2 \varepsilon_F}
  \frac{1 + \delta_F \cos(\bar{\theta})}{\sin^2(\bar{\theta})} - \kappa$. -/
def equifocalShapeNormSq (l κ : ℝ) (gF m₁ m₂ : ℕ) (θ : ℝ) : ℝ :=
  (1 / (2 * equifocalEpsilon l gF m₁ m₂)) *
    (1 + equifocalDelta m₁ m₂ * Real.cos (equifocalScaledAngle l gF θ)) /
      (Real.sin (equifocalScaledAngle l gF θ)) ^ 2 - κ

/-- Definitional expansion of `equifocalShapeNormSq`. -/
theorem equifocalShapeNormSq_def (l κ : ℝ) (gF m₁ m₂ : ℕ) (θ : ℝ) :
    equifocalShapeNormSq l κ gF m₁ m₂ θ =
      (1 / (2 * equifocalEpsilon l gF m₁ m₂)) *
        (1 + equifocalDelta m₁ m₂ * Real.cos (equifocalScaledAngle l gF θ)) /
          (Real.sin (equifocalScaledAngle l gF θ)) ^ 2 - κ := by rfl

/-- The squared norm $\|\mathring{A}(\theta)\|^2 = \|A(\theta)\|^2 - \frac{1}{d} H(\theta)^2$ of
the traceless shape operator of a $d$-dimensional equifocal hypersurface. -/
def equifocalTracelessNormSq (l κ : ℝ) (gF m₁ m₂ d : ℕ) (θ : ℝ) : ℝ :=
  equifocalShapeNormSq l κ gF m₁ m₂ θ - (equifocalMeanCurvature l gF m₁ m₂ θ) ^ 2 / (d : ℝ)

/-- Definitional expansion of `equifocalTracelessNormSq`. -/
theorem equifocalTracelessNormSq_def (l κ : ℝ) (gF m₁ m₂ d : ℕ) (θ : ℝ) :
    equifocalTracelessNormSq l κ gF m₁ m₂ d θ =
      equifocalShapeNormSq l κ gF m₁ m₂ θ -
        (equifocalMeanCurvature l gF m₁ m₂ θ) ^ 2 / (d : ℝ) := by rfl

/-- For $\theta \in (0, l / (2 g_F))$, $H(\theta) = 0 \iff \delta_F + \cos(\bar{\theta}) = 0$. -/
theorem equifocalMeanCurvature_eq_zero_iff_delta_add_cos {l θ : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l)
    (hg : 0 < gF) (hm : 0 < m₁ + m₂) (hθ0 : 0 < θ) (hθ1 : θ < l / (2 * (gF : ℝ))) :
    equifocalMeanCurvature l gF m₁ m₂ θ = 0 ↔
      equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ) = 0 := by
  have hg' : (0 : ℝ) < gF := Nat.cast_pos.mpr hg
  have hm' : (0 : ℝ) < (m₁ : ℝ) + (m₂ : ℝ) := by exact_mod_cast hm
  have hsin := Real.sin_pos_of_pos_of_lt_pi (equifocalScaledAngle_pos hl hg hθ0)
    (equifocalScaledAngle_lt_pi hl hg hθ1)
  have hpref : Real.pi * (gF : ℝ) * ((m₁ : ℝ) + (m₂ : ℝ)) / l ≠ 0 := by positivity
  rw [equifocalMeanCurvature_def, div_eq_zero_iff]; simp [hsin.ne', hpref]

/-- For $\theta \in (0, l / (2 g_F))$ with $m_1, m_2 > 0$,
$H(\theta) = 0 \iff \theta = \theta_{\min}$. -/
theorem equifocalMeanCurvature_eq_zero_iff {l θ : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l) (hg : 0 < gF)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hθ0 : 0 < θ) (hθ1 : θ < l / (2 * (gF : ℝ))) :
    equifocalMeanCurvature l gF m₁ m₂ θ = 0 ↔ θ = equifocalMinimalAngle l gF m₁ m₂ :=
  (equifocalMeanCurvature_eq_zero_iff_delta_add_cos hl hg (by omega) hθ0 hθ1).trans
    (equifocalDelta_add_cos_eq_zero_iff hl hg hm₁ hm₂ hθ0 hθ1)

/-- Exact squared mean curvature identity
$H(\theta)^2 = \frac{m_1 + m_2}{4 \varepsilon_F}
  \frac{(\delta_F + \cos(\bar{\theta}))^2}{1 - \cos^2(\bar{\theta})}$. -/
theorem equifocalMeanCurvature_sq_eq {l : ℝ} {gF m₁ m₂ : ℕ} (hl : l ≠ 0) (hg : gF ≠ 0)
    (hm : 0 < m₁ + m₂) (θ : ℝ) :
    (equifocalMeanCurvature l gF m₁ m₂ θ) ^ 2 =
      (((m₁ : ℝ) + (m₂ : ℝ)) / (4 * equifocalEpsilon l gF m₁ m₂)) *
        (equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ)) ^ 2 /
          (1 - (Real.cos (equifocalScaledAngle l gF θ)) ^ 2) := by
  have hg' : (gF : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg
  have hm' : (m₁ : ℝ) + (m₂ : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [equifocalMeanCurvature_def, equifocalEpsilon_def, div_pow, mul_pow, Real.sin_sq]
  by_cases hden : 1 - (Real.cos (equifocalScaledAngle l gF θ)) ^ 2 = 0
  · simp [hden]
  · field_simp [hl, hg', hm', Real.pi_ne_zero, hden]; ring

/-- The parallel-hypersurface Riccati derivative identity
$\frac{d}{d\theta}(-H(\theta)) = \|A(\theta)\|^2 + \kappa$ whenever $\sin(\bar{\theta}) \ne 0$. -/
theorem hasDerivAt_neg_equifocalMeanCurvature {l κ θ : ℝ} {gF m₁ m₂ : ℕ} (hl : l ≠ 0)
    (hg : gF ≠ 0) (hm : 0 < m₁ + m₂) (hsin : Real.sin (equifocalScaledAngle l gF θ) ≠ 0) :
    HasDerivAt (fun x ↦ -equifocalMeanCurvature l gF m₁ m₂ x)
      (equifocalShapeNormSq l κ gF m₁ m₂ θ + κ) θ := by
  have hg' : (gF : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg
  have hm' : (m₁ : ℝ) + (m₂ : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  set ω : ℝ := Real.pi * (2 * (gF : ℝ) / l)
  set c₀ : ℝ := Real.pi * (gF : ℝ) * ((m₁ : ℝ) + (m₂ : ℝ)) / l
  have hlin : HasDerivAt (fun x ↦ equifocalScaledAngle l gF x) ω θ := by
    simpa [equifocalScaledAngle_def, ω] using (hasDerivAt_id θ).const_mul ω
  have hnum : HasDerivAt
      (fun x ↦ c₀ * (equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF x)))
      (c₀ * (-Real.sin (equifocalScaledAngle l gF θ) * ω)) θ :=
    (((Real.hasDerivAt_cos _).comp θ hlin).const_add _).const_mul c₀
  have hden : HasDerivAt (fun x ↦ Real.sin (equifocalScaledAngle l gF x))
      (Real.cos (equifocalScaledAngle l gF θ) * ω) θ :=
    (Real.hasDerivAt_sin _).comp θ hlin
  have hfun : (fun x ↦ -equifocalMeanCurvature l gF m₁ m₂ x) =
      fun x ↦ -((c₀ * (equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF x))) /
        Real.sin (equifocalScaledAngle l gF x)) :=
    funext fun x ↦ by rw [equifocalMeanCurvature_def]
  rw [hfun]
  refine (hnum.div hden hsin).neg.congr_deriv ?_
  rw [equifocalShapeNormSq_def, equifocalEpsilon_def, sub_add_cancel]
  simp only [ω, c₀]
  field_simp [hl, hg', hm', Real.pi_ne_zero, hsin]
  rw [Real.sin_sq]; ring

/-- The cosine trajectory
$c(t) = -\delta_F + (\delta_F + \cos(\bar{\theta}_0)) e^{-t / (2 \varepsilon_F)}$. -/
def equifocalBMCFCos (l : ℝ) (gF m₁ m₂ : ℕ) (θ₀ t : ℝ) : ℝ :=
  -equifocalDelta m₁ m₂ +
    (equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ₀)) *
      Real.exp (-t / (2 * equifocalEpsilon l gF m₁ m₂))

/-- Definitional expansion of `equifocalBMCFCos`. -/
theorem equifocalBMCFCos_def (l : ℝ) (gF m₁ m₂ : ℕ) (θ₀ t : ℝ) :
    equifocalBMCFCos l gF m₁ m₂ θ₀ t =
      -equifocalDelta m₁ m₂ +
        (equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ₀)) *
          Real.exp (-t / (2 * equifocalEpsilon l gF m₁ m₂)) := by rfl

/-- At $t = 0$, the BMCF cosine trajectory equals $\cos(\bar{\theta}_0)$. -/
@[simp, grind =]
theorem equifocalBMCFCos_zero (l : ℝ) (gF m₁ m₂ : ℕ) (θ₀ : ℝ) :
    equifocalBMCFCos l gF m₁ m₂ θ₀ 0 = Real.cos (equifocalScaledAngle l gF θ₀) := by
  simp [equifocalBMCFCos_def]

private lemma equifocalBMCFCos_mem_Ioo {l θ₀ t : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l) (hg : 0 < gF)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hθ0 : 0 < θ₀) (hθ1 : θ₀ < l / (2 * (gF : ℝ))) (ht : 0 ≤ t) :
    -1 < equifocalBMCFCos l gF m₁ m₂ θ₀ t ∧ equifocalBMCFCos l gF m₁ m₂ θ₀ t < 1 := by
  have hε := equifocalEpsilon_pos hl hg (by omega : 0 < m₁ + m₂)
  have hδ := abs_lt.mp (abs_equifocalDelta_lt_one hm₁ hm₂)
  have hs0 := equifocalScaledAngle_pos hl hg hθ0
  have hs1 := equifocalScaledAngle_lt_pi hl hg hθ1
  have hcos_gt : -1 < Real.cos (equifocalScaledAngle l gF θ₀) := by
    simpa [Real.cos_pi] using Real.strictAntiOn_cos ⟨hs0.le, hs1.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hs1
  have hcos_lt : Real.cos (equifocalScaledAngle l gF θ₀) < 1 := by
    simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hs0.le, hs1.le⟩ hs0
  set lam : ℝ := Real.exp (-t / (2 * equifocalEpsilon l gF m₁ m₂))
  have hlam_pos : 0 < lam := Real.exp_pos _
  have hlam_le : lam ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  rw [show equifocalBMCFCos l gF m₁ m₂ θ₀ t =
      (1 - lam) * (-equifocalDelta m₁ m₂) + lam * Real.cos (equifocalScaledAngle l gF θ₀)
    by rw [equifocalBMCFCos_def]; ring]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Lower bound $-1 < c(t)$ along the BMCF cosine trajectory for $t \ge 0$. -/
theorem neg_one_lt_equifocalBMCFCos {l θ₀ t : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l) (hg : 0 < gF)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hθ0 : 0 < θ₀) (hθ1 : θ₀ < l / (2 * (gF : ℝ))) (ht : 0 ≤ t) :
    -1 < equifocalBMCFCos l gF m₁ m₂ θ₀ t :=
  (equifocalBMCFCos_mem_Ioo hl hg hm₁ hm₂ hθ0 hθ1 ht).1

/-- Upper bound $c(t) < 1$ along the BMCF cosine trajectory for $t \ge 0$. -/
theorem equifocalBMCFCos_lt_one {l θ₀ t : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l) (hg : 0 < gF)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hθ0 : 0 < θ₀) (hθ1 : θ₀ < l / (2 * (gF : ℝ))) (ht : 0 ≤ t) :
    equifocalBMCFCos l gF m₁ m₂ θ₀ t < 1 :=
  (equifocalBMCFCos_mem_Ioo hl hg hm₁ hm₂ hθ0 hθ1 ht).2

/-- Positivity of $1 - c(t)^2$ along the BMCF cosine trajectory for $t \ge 0$. -/
theorem one_sub_equifocalBMCFCos_sq_pos {l θ₀ t : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l) (hg : 0 < gF)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hθ0 : 0 < θ₀) (hθ1 : θ₀ < l / (2 * (gF : ℝ))) (ht : 0 ≤ t) :
    0 < 1 - (equifocalBMCFCos l gF m₁ m₂ θ₀ t) ^ 2 := by
  obtain ⟨h1, h2⟩ := equifocalBMCFCos_mem_Ioo hl hg hm₁ hm₂ hθ0 hθ1 ht; nlinarith

/-- The closed-form focal distance trajectory $\theta(t) = \frac{l}{2 g_F \pi} \arccos(c(t))$
solving the equifocal BMCF ODE $\theta'(t) = H(\theta(t))$ with $\theta(0) = \theta_0$. -/
def equifocalBMCFAngle (l : ℝ) (gF m₁ m₂ : ℕ) (θ₀ t : ℝ) : ℝ :=
  (l / (2 * (gF : ℝ) * Real.pi)) * Real.arccos (equifocalBMCFCos l gF m₁ m₂ θ₀ t)

/-- Definitional expansion of `equifocalBMCFAngle`. -/
theorem equifocalBMCFAngle_def (l : ℝ) (gF m₁ m₂ : ℕ) (θ₀ t : ℝ) :
    equifocalBMCFAngle l gF m₁ m₂ θ₀ t =
      (l / (2 * (gF : ℝ) * Real.pi)) * Real.arccos (equifocalBMCFCos l gF m₁ m₂ θ₀ t) := by rfl

/-- Positivity $\theta(t) > 0$ along the closed-form BMCF trajectory for $t \ge 0$. -/
theorem equifocalBMCFAngle_pos {l θ₀ t : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l) (hg : 0 < gF)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hθ0 : 0 < θ₀) (hθ1 : θ₀ < l / (2 * (gF : ℝ))) (ht : 0 ≤ t) :
    0 < equifocalBMCFAngle l gF m₁ m₂ θ₀ t := by
  have hg' : (0 : ℝ) < gF := Nat.cast_pos.mpr hg
  rw [equifocalBMCFAngle_def]
  exact mul_pos (by positivity)
    (Real.arccos_pos.mpr (equifocalBMCFCos_lt_one hl hg hm₁ hm₂ hθ0 hθ1 ht))

/-- Upper bound $\theta(t) < l / (2 g_F)$ along the closed-form BMCF trajectory for $t \ge 0$. -/
theorem equifocalBMCFAngle_lt {l θ₀ t : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l) (hg : 0 < gF)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hθ0 : 0 < θ₀) (hθ1 : θ₀ < l / (2 * (gF : ℝ))) (ht : 0 ≤ t) :
    equifocalBMCFAngle l gF m₁ m₂ θ₀ t < l / (2 * (gF : ℝ)) := by
  have hg' : (0 : ℝ) < gF := Nat.cast_pos.mpr hg
  rw [equifocalBMCFAngle_def]
  calc (l / (2 * (gF : ℝ) * Real.pi)) * Real.arccos (equifocalBMCFCos l gF m₁ m₂ θ₀ t)
      < (l / (2 * (gF : ℝ) * Real.pi)) * Real.pi :=
        mul_lt_mul_of_pos_left (Real.arccos_lt_pi.mpr
          (neg_one_lt_equifocalBMCFCos hl hg hm₁ hm₂ hθ0 hθ1 ht)) (by positivity)
    _ = l / (2 * (gF : ℝ)) := by field_simp [Real.pi_ne_zero, hg'.ne']

/-- Initial condition $\theta(0) = \theta_0$ for $\theta_0 \in (0, l / (2 g_F))$. -/
theorem equifocalBMCFAngle_zero {l θ₀ : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l) (hg : 0 < gF)
    (hθ0 : 0 < θ₀) (hθ1 : θ₀ < l / (2 * (gF : ℝ))) :
    equifocalBMCFAngle l gF m₁ m₂ θ₀ 0 = θ₀ := by
  have hg' : (0 : ℝ) < gF := Nat.cast_pos.mpr hg
  rw [equifocalBMCFAngle_def, equifocalBMCFCos_zero,
    Real.arccos_cos (equifocalScaledAngle_pos hl hg hθ0).le
      (equifocalScaledAngle_lt_pi hl hg hθ1).le, equifocalScaledAngle_def]
  field_simp [hl.ne', hg'.ne', Real.pi_ne_zero]

private lemma equifocalScaledAngle_bmcf {l θ₀ t : ℝ} {gF m₁ m₂ : ℕ} (hl : l ≠ 0) (hg : gF ≠ 0) :
    equifocalScaledAngle l gF (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) =
      Real.arccos (equifocalBMCFCos l gF m₁ m₂ θ₀ t) := by
  have hg' : (gF : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg
  rw [equifocalScaledAngle_def, equifocalBMCFAngle_def]
  field_simp [hl, hg', Real.pi_ne_zero]

/-- Recovery of the cosine trajectory: $\cos(\bar{\theta}(t)) = c(t)$ for all $t \ge 0$. -/
theorem cos_equifocalScaledAngle_equifocalBMCFAngle {l θ₀ t : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l)
    (hg : 0 < gF) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hθ0 : 0 < θ₀)
    (hθ1 : θ₀ < l / (2 * (gF : ℝ))) (ht : 0 ≤ t) :
    Real.cos (equifocalScaledAngle l gF (equifocalBMCFAngle l gF m₁ m₂ θ₀ t)) =
      equifocalBMCFCos l gF m₁ m₂ θ₀ t := by
  obtain ⟨h1, h2⟩ := equifocalBMCFCos_mem_Ioo hl hg hm₁ hm₂ hθ0 hθ1 ht
  rw [equifocalScaledAngle_bmcf hl.ne' hg.ne', Real.cos_arccos h1.le h2.le]

/-- Positivity of $\sin(\bar{\theta}(t))$ along the closed-form BMCF trajectory for $t \ge 0$. -/
theorem sin_equifocalScaledAngle_equifocalBMCFAngle_pos {l θ₀ t : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l)
    (hg : 0 < gF) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hθ0 : 0 < θ₀)
    (hθ1 : θ₀ < l / (2 * (gF : ℝ))) (ht : 0 ≤ t) :
    0 < Real.sin (equifocalScaledAngle l gF (equifocalBMCFAngle l gF m₁ m₂ θ₀ t)) :=
  Real.sin_pos_of_pos_of_lt_pi
    (equifocalScaledAngle_pos hl hg (equifocalBMCFAngle_pos hl hg hm₁ hm₂ hθ0 hθ1 ht))
    (equifocalScaledAngle_lt_pi hl hg (equifocalBMCFAngle_lt hl hg hm₁ hm₂ hθ0 hθ1 ht))

private lemma equifocalDelta_add_cos_bmcf_eq {l θ₀ t : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l)
    (hg : 0 < gF) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hθ0 : 0 < θ₀)
    (hθ1 : θ₀ < l / (2 * (gF : ℝ))) (ht : 0 ≤ t) :
    equifocalDelta m₁ m₂ +
        Real.cos (equifocalScaledAngle l gF (equifocalBMCFAngle l gF m₁ m₂ θ₀ t)) =
      (equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ₀)) *
        Real.exp (-t / (2 * equifocalEpsilon l gF m₁ m₂)) := by
  rw [cos_equifocalScaledAngle_equifocalBMCFAngle hl hg hm₁ hm₂ hθ0 hθ1 ht, equifocalBMCFCos_def]
  ring

private lemma equifocalBMCF_exp_sq_mul_exp {ε t : ℝ} (hε : ε ≠ 0) :
    (Real.exp (-t / (2 * ε))) ^ 2 * Real.exp (t / ε) = 1 := by
  rw [sq, ← Real.exp_add, ← Real.exp_add,
    show -t / (2 * ε) + -t / (2 * ε) + t / ε = 0 by field_simp [hε]; ring, Real.exp_zero]

/-- Exact ODE verification: for all $t \ge 0$, `equifocalBMCFAngle` satisfies
$\theta'(t) = H(\theta(t))$. -/
theorem hasDerivAt_equifocalBMCFAngle {l θ₀ t : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l) (hg : 0 < gF)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hθ0 : 0 < θ₀) (hθ1 : θ₀ < l / (2 * (gF : ℝ))) (ht : 0 ≤ t) :
    HasDerivAt (equifocalBMCFAngle l gF m₁ m₂ θ₀)
      (equifocalMeanCurvature l gF m₁ m₂ (equifocalBMCFAngle l gF m₁ m₂ θ₀ t)) t := by
  have hg' : (0 : ℝ) < gF := Nat.cast_pos.mpr hg
  have hm' : (0 : ℝ) < (m₁ : ℝ) + (m₂ : ℝ) := by exact_mod_cast (show 0 < m₁ + m₂ by omega)
  obtain ⟨hc1, hc2⟩ := equifocalBMCFCos_mem_Ioo hl hg hm₁ hm₂ hθ0 hθ1 ht
  set u₀ : ℝ := equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ₀)
  set r : ℝ := 2 * equifocalEpsilon l gF m₁ m₂
  have hc_deriv : HasDerivAt (equifocalBMCFCos l gF m₁ m₂ θ₀)
      (u₀ * (Real.exp (-t / r) * (-1 / r))) t := by
    rw [funext (equifocalBMCFCos_def l gF m₁ m₂ θ₀)]
    have hlin : HasDerivAt (fun s ↦ -s / r) (-1 / r) t := by
      simpa using (hasDerivAt_id t).neg.div_const r
    exact (hlin.exp.const_mul u₀).const_add (-equifocalDelta m₁ m₂)
  have harc := (Real.hasDerivAt_arccos hc1.ne' hc2.ne).comp t hc_deriv
  have hθ_deriv : HasDerivAt (equifocalBMCFAngle l gF m₁ m₂ θ₀)
      ((l / (2 * (gF : ℝ) * Real.pi)) *
        (-(1 / √(1 - (equifocalBMCFCos l gF m₁ m₂ θ₀ t) ^ 2)) *
          (u₀ * (Real.exp (-t / r) * (-1 / r))))) t := by
    rw [funext (equifocalBMCFAngle_def l gF m₁ m₂ θ₀)]
    exact harc.const_mul (l / (2 * (gF : ℝ) * Real.pi))
  refine hθ_deriv.congr_deriv ?_
  have hsqrt_ne : √(1 - (equifocalBMCFCos l gF m₁ m₂ θ₀ t) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (one_sub_equifocalBMCFCos_sq_pos hl hg hm₁ hm₂ hθ0 hθ1 ht)).ne'
  rw [equifocalMeanCurvature_def, equifocalDelta_add_cos_bmcf_eq hl hg hm₁ hm₂ hθ0 hθ1 ht,
    equifocalScaledAngle_bmcf hl.ne' hg.ne', Real.sin_arccos]
  simp only [u₀, r, equifocalEpsilon_def]
  field_simp [hl.ne', hg'.ne', hm'.ne', Real.pi_ne_zero, hsqrt_ne]

/-- Uniqueness of interior solutions to the equifocal BMCF ODE on $[0, \infty)$. -/
theorem eq_equifocalBMCFAngle_of_hasDerivAt {l θ₀ : ℝ} {gF m₁ m₂ : ℕ} {θ : ℝ → ℝ}
    (hl : 0 < l) (hg : 0 < gF) (hm : 0 < m₁ + m₂)
    (h0 : θ 0 = θ₀)
    (hpos : ∀ t, 0 ≤ t → 0 < θ t)
    (hlt : ∀ t, 0 ≤ t → θ t < l / (2 * (gF : ℝ)))
    (hderiv : ∀ t, 0 ≤ t → HasDerivAt θ (equifocalMeanCurvature l gF m₁ m₂ (θ t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    θ t = equifocalBMCFAngle l gF m₁ m₂ θ₀ t := by
  have hg' : (0 : ℝ) < gF := Nat.cast_pos.mpr hg
  have hm' : (0 : ℝ) < (m₁ : ℝ) + (m₂ : ℝ) := by exact_mod_cast hm
  set r : ℝ := 2 * equifocalEpsilon l gF m₁ m₂
  set ω : ℝ := Real.pi * (2 * (gF : ℝ) / l)
  set w : ℝ → ℝ := fun s ↦
    (equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF (θ s))) * Real.exp (s / r)
  have hw_deriv : ∀ s, 0 ≤ s → HasDerivAt w 0 s := fun s hs ↦ by
    have hsin : Real.sin (equifocalScaledAngle l gF (θ s)) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (equifocalScaledAngle_pos hl hg (hpos s hs))
        (equifocalScaledAngle_lt_pi hl hg (hlt s hs))).ne'
    have hsc : HasDerivAt (fun x ↦ equifocalScaledAngle l gF (θ x))
        (ω * equifocalMeanCurvature l gF m₁ m₂ (θ s)) s := by
      simpa [equifocalScaledAngle_def, ω] using (hderiv s hs).const_mul ω
    have h1 := ((Real.hasDerivAt_cos _).comp s hsc).const_add (equifocalDelta m₁ m₂)
    have h2 : HasDerivAt (fun x ↦ Real.exp (x / r)) (Real.exp (s / r) * (1 / r)) s := by
      have hl' : HasDerivAt (fun x ↦ x / r) (1 / r) s := by
        simpa using (hasDerivAt_id s).div_const r
      exact hl'.exp
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [Function.comp_apply]
    rw [equifocalMeanCurvature_def]; simp only [r, ω, equifocalEpsilon_def]
    field_simp [hl.ne', hg'.ne', hm'.ne', Real.pi_ne_zero, hsin]; ring
  have hw_eq : w t = w 0 := by
    rcases ht.eq_or_lt with rfl | ht_pos
    · rfl
    · obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope w (fun _ ↦ 0) ht_pos
        (fun s hs ↦ (hw_deriv s hs.1).continuousAt.continuousWithinAt)
        (fun s hs ↦ hw_deriv s hs.1.le)
      have h1 : (w t - w 0) / (t - 0) = 0 := hc.symm
      rw [sub_zero, div_eq_zero_iff, or_iff_left ht_pos.ne'] at h1; linarith
  have hcos_eq : Real.cos (equifocalScaledAngle l gF (θ t)) = equifocalBMCFCos l gF m₁ m₂ θ₀ t := by
    have h1 : (equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF (θ t))) *
        Real.exp (t / r) = equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ₀) := by
      simpa [w, h0] using hw_eq
    have hexp_mul : Real.exp (t / r) * Real.exp (-t / r) = 1 := by
      rw [← Real.exp_add, show t / r + -t / r = 0 by ring, Real.exp_zero]
    have h2 : equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF (θ t)) =
        (equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ₀)) * Real.exp (-t / r) := by
      rw [← h1, mul_assoc, hexp_mul, mul_one]
    rw [equifocalBMCFCos_def]; linarith
  have harc : equifocalScaledAngle l gF (θ t) = Real.arccos (equifocalBMCFCos l gF m₁ m₂ θ₀ t) := by
    rw [← hcos_eq, Real.arccos_cos (equifocalScaledAngle_pos hl hg (hpos t ht)).le
      (equifocalScaledAngle_lt_pi hl hg (hlt t ht)).le]
  rw [equifocalScaledAngle_def] at harc
  rw [equifocalBMCFAngle_def, ← harc]; field_simp [hl.ne', hg'.ne', Real.pi_ne_zero]

/-- Long-time convergence of the cosine trajectory $c(t) \to -\delta_F$ as $t \to \infty$. -/
theorem tendsto_equifocalBMCFCos {l : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l) (hg : 0 < gF)
    (hm : 0 < m₁ + m₂) (θ₀ : ℝ) :
    Tendsto (equifocalBMCFCos l gF m₁ m₂ θ₀) atTop (𝓝 (-equifocalDelta m₁ m₂)) := by
  have hε := equifocalEpsilon_pos hl hg hm
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t / (2 * equifocalEpsilon l gF m₁ m₂))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const (by positivity))
  have hadd := (hexp.const_mul
    (equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ₀))).const_add
    (-equifocalDelta m₁ m₂)
  rw [funext (equifocalBMCFCos_def l gF m₁ m₂ θ₀)]
  simpa using hadd

/-- Long-time convergence of the equifocal BMCF focal distance $\theta(t) \to \theta_{\min}$. -/
theorem tendsto_equifocalBMCFAngle {l : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l) (hg : 0 < gF)
    (hm : 0 < m₁ + m₂) (θ₀ : ℝ) :
    Tendsto (equifocalBMCFAngle l gF m₁ m₂ θ₀) atTop (𝓝 (equifocalMinimalAngle l gF m₁ m₂)) := by
  have harc := (Real.continuous_arccos.tendsto (-equifocalDelta m₁ m₂)).comp
    (tendsto_equifocalBMCFCos hl hg hm θ₀)
  rw [funext (equifocalBMCFAngle_def l gF m₁ m₂ θ₀), equifocalMinimalAngle_def]
  exact harc.const_mul (l / (2 * (gF : ℝ) * Real.pi))

end CurvaturesAndFlow

/-! ### Long-Time Asymptotics and Pinching Estimates -/

section AsymptoticsAndPinching

/-- Exponential decay asymptotics of the squared mean curvature along equifocal BMCF:
$\lim_{t \to \infty} H(\theta(t))^2 e^{t / \varepsilon_F}
  = \frac{m_1 + m_2}{4 \varepsilon_F (1 - \delta_F^2)} (\delta_F + \cos(\bar{\theta}_0))^2$. -/
theorem tendsto_equifocalMeanCurvature_sq_mul_exp {l θ₀ : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l)
    (hg : 0 < gF) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hθ0 : 0 < θ₀)
    (hθ1 : θ₀ < l / (2 * (gF : ℝ))) :
    Tendsto
      (fun t ↦ (equifocalMeanCurvature l gF m₁ m₂ (equifocalBMCFAngle l gF m₁ m₂ θ₀ t)) ^ 2 *
        Real.exp (t / equifocalEpsilon l gF m₁ m₂))
      atTop
      (𝓝 ((((m₁ : ℝ) + (m₂ : ℝ)) /
          (4 * equifocalEpsilon l gF m₁ m₂ * (1 - (equifocalDelta m₁ m₂) ^ 2))) *
        (equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ₀)) ^ 2)) := by
  have hm : 0 < m₁ + m₂ := by omega
  have hε := equifocalEpsilon_pos hl hg hm
  have h1δ : 1 - (equifocalDelta m₁ m₂) ^ 2 ≠ 0 := (one_sub_equifocalDelta_sq_pos hm₁ hm₂).ne'
  have hden : Tendsto (fun t ↦ 1 - (equifocalBMCFCos l gF m₁ m₂ θ₀ t) ^ 2) atTop
      (𝓝 (1 - (equifocalDelta m₁ m₂) ^ 2)) := by
    simpa [neg_sq] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_equifocalBMCFCos hl hg hm θ₀).pow 2)
  set C : ℝ := (((m₁ : ℝ) + (m₂ : ℝ)) / (4 * equifocalEpsilon l gF m₁ m₂)) *
    (equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ₀)) ^ 2
  have hlim := (tendsto_const_nhds (x := C)).div hden h1δ
  rw [show (((m₁ : ℝ) + (m₂ : ℝ)) /
      (4 * equifocalEpsilon l gF m₁ m₂ * (1 - (equifocalDelta m₁ m₂) ^ 2))) *
      (equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ₀)) ^ 2 =
      C / (1 - (equifocalDelta m₁ m₂) ^ 2) by simp only [C]; field_simp [hε.ne', h1δ]]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [equifocalMeanCurvature_sq_eq hl.ne' hg.ne' hm,
    equifocalDelta_add_cos_bmcf_eq hl hg hm₁ hm₂ hθ0 hθ1 ht,
    cos_equifocalScaledAngle_equifocalBMCFAngle hl hg hm₁ hm₂ hθ0 hθ1 ht, mul_pow]
  have hexp := equifocalBMCF_exp_sq_mul_exp (t := t) hε.ne'
  simp only [C]
  calc (((m₁ : ℝ) + (m₂ : ℝ)) / (4 * equifocalEpsilon l gF m₁ m₂)) *
        (equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ₀)) ^ 2 /
        (1 - (equifocalBMCFCos l gF m₁ m₂ θ₀ t) ^ 2)
      = (((m₁ : ℝ) + (m₂ : ℝ)) / (4 * equifocalEpsilon l gF m₁ m₂)) *
        ((equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ₀)) ^ 2 *
          ((Real.exp (-t / (2 * equifocalEpsilon l gF m₁ m₂))) ^ 2 *
            Real.exp (t / equifocalEpsilon l gF m₁ m₂))) /
        (1 - (equifocalBMCFCos l gF m₁ m₂ θ₀ t) ^ 2) := by rw [hexp, mul_one]
    _ = _ := by ring

/-- Long-time convergence of the squared shape-operator norm along equifocal BMCF:
$\lim_{t \to \infty} \|A(\theta(t))\|^2 = \frac{1 - 2 \kappa \varepsilon_F}{2 \varepsilon_F}$. -/
theorem tendsto_equifocalShapeNormSq {l κ θ₀ : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l) (hg : 0 < gF)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hθ0 : 0 < θ₀) (hθ1 : θ₀ < l / (2 * (gF : ℝ))) :
    Tendsto
      (fun t ↦ equifocalShapeNormSq l κ gF m₁ m₂ (equifocalBMCFAngle l gF m₁ m₂ θ₀ t))
      atTop
      (𝓝 ((1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * equifocalEpsilon l gF m₁ m₂))) := by
  have hm : 0 < m₁ + m₂ := by omega
  have hε := equifocalEpsilon_pos hl hg hm
  have h1δ : 1 - (equifocalDelta m₁ m₂) ^ 2 ≠ 0 := (one_sub_equifocalDelta_sq_pos hm₁ hm₂).ne'
  have hc := tendsto_equifocalBMCFCos hl hg hm θ₀
  have hnum : Tendsto (fun t ↦ 1 + equifocalDelta m₁ m₂ * equifocalBMCFCos l gF m₁ m₂ θ₀ t)
      atTop (𝓝 (1 - (equifocalDelta m₁ m₂) ^ 2)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add (hc.const_mul (equifocalDelta m₁ m₂))
    rwa [show 1 + equifocalDelta m₁ m₂ * -equifocalDelta m₁ m₂ =
      1 - (equifocalDelta m₁ m₂) ^ 2 by ring] at h
  have hden : Tendsto (fun t ↦ 1 - (equifocalBMCFCos l gF m₁ m₂ θ₀ t) ^ 2) atTop
      (𝓝 (1 - (equifocalDelta m₁ m₂) ^ 2)) := by
    simpa [neg_sq] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hc.pow 2)
  have hquot := ((hnum.const_mul (1 / (2 * equifocalEpsilon l gF m₁ m₂))).div hden h1δ).sub
    (tendsto_const_nhds (x := κ))
  rw [show (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * equifocalEpsilon l gF m₁ m₂) =
    (1 / (2 * equifocalEpsilon l gF m₁ m₂)) *
      (1 - (equifocalDelta m₁ m₂) ^ 2) / (1 - (equifocalDelta m₁ m₂) ^ 2) - κ
    by field_simp [hε.ne', h1δ]]
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp only [Pi.div_apply]
  rw [equifocalShapeNormSq_def, Real.sin_sq,
    cos_equifocalScaledAngle_equifocalBMCFAngle hl hg hm₁ hm₂ hθ0 hθ1 ht]

/-- Exact algebraic formula for the curvature ratio $\|A(\theta)\|^2 / H(\theta)^2$ at any
non-minimal angle $\theta \in (0, l / (2 g_F))$. -/
theorem equifocalShapeNormSq_div_meanCurvature_sq_eq {l κ θ : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l)
    (hg : 0 < gF) (hm : 0 < m₁ + m₂) (hθ0 : 0 < θ) (hθ1 : θ < l / (2 * (gF : ℝ)))
    (hu : equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ) ≠ 0) :
    equifocalShapeNormSq l κ gF m₁ m₂ θ / (equifocalMeanCurvature l gF m₁ m₂ θ) ^ 2 =
      (2 / ((m₁ : ℝ) + (m₂ : ℝ))) *
        ((1 + equifocalDelta m₁ m₂ * Real.cos (equifocalScaledAngle l gF θ) -
          2 * κ * equifocalEpsilon l gF m₁ m₂ *
            (1 - (Real.cos (equifocalScaledAngle l gF θ)) ^ 2)) /
          (equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ)) ^ 2) := by
  have hε := equifocalEpsilon_pos hl hg hm
  have hm' : (m₁ : ℝ) + (m₂ : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hsin := (Real.sin_pos_of_pos_of_lt_pi (equifocalScaledAngle_pos hl hg hθ0)
    (equifocalScaledAngle_lt_pi hl hg hθ1)).ne'
  have h1c : 1 - (Real.cos (equifocalScaledAngle l gF θ)) ^ 2 ≠ 0 := by
    rw [← Real.sin_sq]; exact pow_ne_zero 2 hsin
  rw [equifocalShapeNormSq_def, equifocalMeanCurvature_sq_eq hl.ne' hg.ne' hm, Real.sin_sq]
  field_simp [hε.ne', hm', h1c, hu]; ring

/-- Constancy of the curvature ratio when $\varepsilon_F = (2 \kappa)^{-1}$ and $m_1 = m_2$:
$\|A(\theta(t))\|^2 / H(\theta(t))^2 = 2 / (m_1 + m_2)$ for all $t \ge 0$. -/
theorem equifocalShapeNormSq_div_meanCurvature_sq_eq_of_eps_eq {l κ θ₀ t : ℝ} {gF m₁ m₂ : ℕ}
    (hl : 0 < l) (hκ : κ ≠ 0) (hg : 0 < gF) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hθ0 : 0 < θ₀) (hθ1 : θ₀ < l / (2 * (gF : ℝ))) (hmin : θ₀ ≠ equifocalMinimalAngle l gF m₁ m₂)
    (heps : equifocalEpsilon l gF m₁ m₂ = 1 / (2 * κ)) (hm_eq : m₁ = m₂) (ht : 0 ≤ t) :
    equifocalShapeNormSq l κ gF m₁ m₂ (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) /
      (equifocalMeanCurvature l gF m₁ m₂ (equifocalBMCFAngle l gF m₁ m₂ θ₀ t)) ^ 2 =
        2 / ((m₁ : ℝ) + (m₂ : ℝ)) := by
  have hm : 0 < m₁ + m₂ := by omega
  have hδ : equifocalDelta m₁ m₂ = 0 := (equifocalDelta_eq_zero_iff m₁ m₂).mpr hm_eq
  have hu₀ : equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ₀) ≠ 0 :=
    mt (equifocalDelta_add_cos_eq_zero_iff hl hg hm₁ hm₂ hθ0 hθ1).mp hmin
  have hu_t : equifocalDelta m₁ m₂ +
      Real.cos (equifocalScaledAngle l gF (equifocalBMCFAngle l gF m₁ m₂ θ₀ t)) ≠ 0 := by
    rw [equifocalDelta_add_cos_bmcf_eq hl hg hm₁ hm₂ hθ0 hθ1 ht]
    exact mul_ne_zero hu₀ (Real.exp_pos _).ne'
  rw [equifocalShapeNormSq_div_meanCurvature_sq_eq hl hg hm
    (equifocalBMCFAngle_pos hl hg hm₁ hm₂ hθ0 hθ1 ht)
    (equifocalBMCFAngle_lt hl hg hm₁ hm₂ hθ0 hθ1 ht) hu_t]
  have h2ke : 2 * κ * equifocalEpsilon l gF m₁ m₂ = 1 := by rw [heps]; field_simp [hκ]
  rw [hδ] at hu_t ⊢; rw [h2ke]
  simp only [zero_mul, add_zero, one_mul, zero_add] at hu_t ⊢
  rw [show 1 - (1 - (Real.cos (equifocalScaledAngle l gF (equifocalBMCFAngle l gF m₁ m₂ θ₀ t))) ^ 2)
      = (Real.cos (equifocalScaledAngle l gF (equifocalBMCFAngle l gF m₁ m₂ θ₀ t))) ^ 2 by ring,
    div_self (pow_ne_zero 2 hu_t), mul_one]

/-- When $\varepsilon_F = (2 \kappa)^{-1}$, nonnegativity of $\|A(\theta)\|^2$ on
$(0, l / (2 g_F))$ forces $\delta_F = 0$ (equivalently $m_1 = m_2$). -/
theorem equifocalDelta_eq_zero_of_shapeNormSq_nonneg_of_eps_eq {l κ : ℝ} {gF m₁ m₂ : ℕ}
    (hl : 0 < l) (hκ : κ ≠ 0) (hg : 0 < gF) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (heps : equifocalEpsilon l gF m₁ m₂ = 1 / (2 * κ))
    (hnonneg : ∀ θ, 0 < θ → θ < l / (2 * (gF : ℝ)) →
      0 ≤ equifocalShapeNormSq l κ gF m₁ m₂ θ) :
    equifocalDelta m₁ m₂ = 0 := by
  by_contra hδ_ne
  have hg' : (0 : ℝ) < gF := Nat.cast_pos.mpr hg
  have hε := equifocalEpsilon_pos hl hg (by omega : 0 < m₁ + m₂)
  have hδ := abs_lt.mp (abs_equifocalDelta_lt_one hm₁ hm₂)
  set c : ℝ := -equifocalDelta m₁ m₂ / 2
  have hc1 : -1 < c := by simp only [c]; linarith
  have hc2 : c < 1 := by simp only [c]; linarith
  set θ : ℝ := (l / (2 * (gF : ℝ) * Real.pi)) * Real.arccos c
  have hθ0 : 0 < θ := mul_pos (by positivity) (Real.arccos_pos.mpr hc2)
  have hθ1 : θ < l / (2 * (gF : ℝ)) := by
    calc (l / (2 * (gF : ℝ) * Real.pi)) * Real.arccos c
        < (l / (2 * (gF : ℝ) * Real.pi)) * Real.pi :=
          mul_lt_mul_of_pos_left (Real.arccos_lt_pi.mpr hc1) (by positivity)
      _ = l / (2 * (gF : ℝ)) := by field_simp [Real.pi_ne_zero, hg'.ne']
  have hcos : Real.cos (equifocalScaledAngle l gF θ) = c := by
    have hsc : equifocalScaledAngle l gF θ = Real.arccos c := by
      rw [equifocalScaledAngle_def]; simp only [θ]; field_simp [hl.ne', hg'.ne', Real.pi_ne_zero]
    rw [hsc, Real.cos_arccos hc1.le hc2.le]
  have hge := hnonneg θ hθ0 hθ1
  rw [equifocalShapeNormSq_def, Real.sin_sq, hcos] at hge
  have h1c_pos : 0 < 1 - c ^ 2 := by nlinarith
  have hκ_eq : κ = 1 / (2 * equifocalEpsilon l gF m₁ m₂) := by
    have : 2 * κ * equifocalEpsilon l gF m₁ m₂ = 1 := by rw [heps]; field_simp [hκ]
    have h2e : 2 * equifocalEpsilon l gF m₁ m₂ ≠ 0 := by positivity
    field_simp [h2e]; linarith
  have hval : (1 / (2 * equifocalEpsilon l gF m₁ m₂)) * (1 + equifocalDelta m₁ m₂ * c) /
      (1 - c ^ 2) - κ =
      -(equifocalDelta m₁ m₂) ^ 2 / (8 * equifocalEpsilon l gF m₁ m₂ * (1 - c ^ 2)) := by
    rw [hκ_eq]; field_simp [hε.ne', h1c_pos.ne']; simp only [c]; ring
  rw [hval] at hge
  have hneg : -(equifocalDelta m₁ m₂) ^ 2 / (8 * equifocalEpsilon l gF m₁ m₂ * (1 - c ^ 2)) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hδ_ne)) (by positivity)
  linarith

/-- Global exponential upper bound on the curvature ratio along equifocal BMCF for $\kappa > 0$,
non-minimal $\theta_0 \in (0, l / (2 g_F))$, and $t \ge 0$. -/
theorem equifocalShapeNormSq_div_meanCurvature_sq_lt {l κ θ₀ t : ℝ} {gF m₁ m₂ : ℕ}
    (hl : 0 < l) (hκ : 0 < κ) (hg : 0 < gF) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hθ0 : 0 < θ₀) (hθ1 : θ₀ < l / (2 * (gF : ℝ)))
    (hmin : θ₀ ≠ equifocalMinimalAngle l gF m₁ m₂) (ht : 0 ≤ t) :
    equifocalShapeNormSq l κ gF m₁ m₂ (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) /
      (equifocalMeanCurvature l gF m₁ m₂ (equifocalBMCFAngle l gF m₁ m₂ θ₀ t)) ^ 2 <
        (4 * (max m₁ m₂ : ℝ) / ((m₁ : ℝ) + (m₂ : ℝ)) ^ 2) *
          (1 / (equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ₀)) ^ 2) *
            Real.exp (t / equifocalEpsilon l gF m₁ m₂) := by
  have hm : 0 < m₁ + m₂ := by omega
  have hm' : (0 : ℝ) < (m₁ : ℝ) + (m₂ : ℝ) := by exact_mod_cast hm
  have hε := equifocalEpsilon_pos hl hg hm
  have hu₀ : equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ₀) ≠ 0 :=
    mt (equifocalDelta_add_cos_eq_zero_iff hl hg hm₁ hm₂ hθ0 hθ1).mp hmin
  have hcos_t := cos_equifocalScaledAngle_equifocalBMCFAngle hl hg hm₁ hm₂ hθ0 hθ1 ht
  set c : ℝ := equifocalBMCFCos l gF m₁ m₂ θ₀ t
  obtain ⟨hc1, hc2⟩ := equifocalBMCFCos_mem_Ioo hl hg hm₁ hm₂ hθ0 hθ1 ht
  have h1c : 0 < 1 - c ^ 2 := by nlinarith
  have hu_eq : equifocalDelta m₁ m₂ + c =
      (equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ₀)) *
        Real.exp (-t / (2 * equifocalEpsilon l gF m₁ m₂)) := by
    rw [← hcos_t]; exact equifocalDelta_add_cos_bmcf_eq hl hg hm₁ hm₂ hθ0 hθ1 ht
  have hu_t : equifocalDelta m₁ m₂ +
      Real.cos (equifocalScaledAngle l gF (equifocalBMCFAngle l gF m₁ m₂ θ₀ t)) ≠ 0 := by
    rw [hcos_t, hu_eq]; exact mul_ne_zero hu₀ (Real.exp_pos _).ne'
  rw [equifocalShapeNormSq_div_meanCurvature_sq_eq hl hg hm
    (equifocalBMCFAngle_pos hl hg hm₁ hm₂ hθ0 hθ1 ht)
    (equifocalBMCFAngle_lt hl hg hm₁ hm₂ hθ0 hθ1 ht) hu_t, hcos_t]
  have hnum_lt : 1 + equifocalDelta m₁ m₂ * c -
      2 * κ * equifocalEpsilon l gF m₁ m₂ * (1 - c ^ 2) < 1 + |equifocalDelta m₁ m₂| := by
    have hprod : equifocalDelta m₁ m₂ * c ≤ |equifocalDelta m₁ m₂| :=
      le_trans (le_abs_self _) (by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨hc1.le, hc2.le⟩))
    have hneg : 0 < 2 * κ * equifocalEpsilon l gF m₁ m₂ * (1 - c ^ 2) := by positivity
    linarith
  have hu_sq_pos : 0 < (equifocalDelta m₁ m₂ + c) ^ 2 := by
    rw [hu_eq]; exact sq_pos_of_ne_zero (mul_ne_zero hu₀ (Real.exp_pos _).ne')
  refine lt_of_lt_of_eq
    (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hnum_lt hu_sq_pos) (by positivity)) ?_
  rw [one_add_abs_equifocalDelta hm, hu_eq, mul_pow]
  have hexp_ne : (Real.exp (-t / (2 * equifocalEpsilon l gF m₁ m₂))) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Real.exp_pos _).ne'
  rw [← inv_eq_of_mul_eq_one_right (equifocalBMCF_exp_sq_mul_exp (t := t) hε.ne')]
  field_simp [hm'.ne', hu₀, hexp_ne]; ring

/-- Two-sided late-time exponential pinching of $\|A(\theta(t))\|^2 / H(\theta(t))^2$ when
$\kappa > 0$, $\varepsilon_F < (2 \kappa)^{-1}$, and $\theta_0 \neq \theta_{\min}$. -/
theorem exists_equifocalShapeNormSq_div_meanCurvature_sq_pinching {l κ θ₀ : ℝ} {gF m₁ m₂ : ℕ}
    (hl : 0 < l) (hκ : 0 < κ) (hg : 0 < gF) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hθ0 : 0 < θ₀) (hθ1 : θ₀ < l / (2 * (gF : ℝ)))
    (hmin : θ₀ ≠ equifocalMinimalAngle l gF m₁ m₂)
    (heps : equifocalEpsilon l gF m₁ m₂ < 1 / (2 * κ)) :
    ∃ t₀ > 0, ∃ c₁ > 0, ∃ c₂ > 0, ∀ t, t₀ < t →
      c₂ * Real.exp (t / equifocalEpsilon l gF m₁ m₂) ≤
        equifocalShapeNormSq l κ gF m₁ m₂ (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) /
          (equifocalMeanCurvature l gF m₁ m₂ (equifocalBMCFAngle l gF m₁ m₂ θ₀ t)) ^ 2 ∧
      equifocalShapeNormSq l κ gF m₁ m₂ (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) /
        (equifocalMeanCurvature l gF m₁ m₂ (equifocalBMCFAngle l gF m₁ m₂ θ₀ t)) ^ 2 ≤
          c₁ * Real.exp (t / equifocalEpsilon l gF m₁ m₂) := by
  have hm : 0 < m₁ + m₂ := by omega
  have hm' : (0 : ℝ) < (m₁ : ℝ) + (m₂ : ℝ) := by exact_mod_cast hm
  have hε := equifocalEpsilon_pos hl hg hm
  have h1δ := one_sub_equifocalDelta_sq_pos hm₁ hm₂
  have hu₀ : equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ₀) ≠ 0 :=
    mt (equifocalDelta_add_cos_eq_zero_iff hl hg hm₁ hm₂ hθ0 hθ1).mp hmin
  have h2ke : 2 * κ * equifocalEpsilon l gF m₁ m₂ < 1 := by
    linarith [(lt_div_iff₀ (show (0 : ℝ) < 2 * κ by positivity)).mp heps]
  set LA : ℝ := (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * equifocalEpsilon l gF m₁ m₂)
  set LH : ℝ := (((m₁ : ℝ) + (m₂ : ℝ)) /
      (4 * equifocalEpsilon l gF m₁ m₂ * (1 - (equifocalDelta m₁ m₂) ^ 2))) *
    (equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ₀)) ^ 2
  have hLA : 0 < LA := div_pos (by linarith) (by positivity)
  have hLH : 0 < LH := mul_pos (div_pos hm' (by positivity)) (sq_pos_of_ne_zero hu₀)
  have hQ := (tendsto_equifocalShapeNormSq (κ := κ) hl hg hm₁ hm₂ hθ0 hθ1).div
    (tendsto_equifocalMeanCurvature_sq_mul_exp hl hg hm₁ hm₂ hθ0 hθ1) hLH.ne'
  set L : ℝ := LA / LH
  have hL : 0 < L := div_pos hLA hLH
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    (hQ.eventually (Icc_mem_nhds (show L / 2 < L by linarith) (show L < 2 * L by linarith)))
  refine ⟨max T 1, lt_of_lt_of_le zero_lt_one (le_max_right T 1), 2 * L, by linarith, L / 2,
    by linarith, fun t ht ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hT t (le_trans (le_max_left T 1) ht.le)
  dsimp only [Pi.div_apply] at hlo hhi
  have hexp : 0 < Real.exp (t / equifocalEpsilon l gF m₁ m₂) := Real.exp_pos _
  rw [div_mul_eq_div_div, le_div_iff₀ hexp] at hlo
  rw [div_mul_eq_div_div, div_le_iff₀ hexp] at hhi
  exact ⟨hlo, hhi⟩

/-- Exact algebraic decomposition of $\|\mathring{A}(\theta)\|^2 - \frac{1 - 2\kappa\varepsilon_F}
{2\varepsilon_F}$ whenever $\sin(\bar{\theta}) \ne 0$. -/
theorem equifocalTracelessNormSq_sub_limit_eq {l κ : ℝ} {gF m₁ m₂ d : ℕ} (hl : l ≠ 0)
    (hg : gF ≠ 0) (hm : 0 < m₁ + m₂) (hd : 0 < d) {θ : ℝ}
    (hsin : Real.sin (equifocalScaledAngle l gF θ) ≠ 0) :
    equifocalTracelessNormSq l κ gF m₁ m₂ d θ -
      (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * equifocalEpsilon l gF m₁ m₂) =
        ((equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ)) *
          (-equifocalDelta m₁ m₂ +
            (1 - ((m₁ : ℝ) + (m₂ : ℝ)) / (2 * (d : ℝ))) *
              (equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ)))) /
          (2 * equifocalEpsilon l gF m₁ m₂ *
            (1 - (Real.cos (equifocalScaledAngle l gF θ)) ^ 2)) := by
  have hg' : (gF : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg
  have hm' : (m₁ : ℝ) + (m₂ : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hε_ne : equifocalEpsilon l gF m₁ m₂ ≠ 0 := by
    rw [equifocalEpsilon_def]
    exact div_ne_zero (pow_ne_zero 2 (div_ne_zero hl (mul_ne_zero (mul_ne_zero two_ne_zero hg')
      Real.pi_ne_zero))) hm'
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h1c : 1 - (Real.cos (equifocalScaledAngle l gF θ)) ^ 2 ≠ 0 := by
    rw [← Real.sin_sq]; exact pow_ne_zero 2 hsin
  rw [equifocalTracelessNormSq_def, equifocalShapeNormSq_def,
    equifocalMeanCurvature_sq_eq hl hg hm, Real.sin_sq]
  field_simp [hε_ne, hd', h1c]; ring

private lemma equifocalTracelessNormSq_abs_sub_le_of_rho {l κ h ρ : ℝ} {gF m₁ m₂ d : ℕ}
    (hl : 0 < l) (hg : 0 < gF) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hd : 0 < d)
    (hmd : m₁ + m₂ ≤ 2 * d) (hh : 0 < h) (hρ : 0 < ρ) :
    ∃ c₀ > 0, ∀ θ₀,
      equifocalMinimalAngle l gF m₁ m₂ - c₀ < θ₀ →
      θ₀ < equifocalMinimalAngle l gF m₁ m₂ + c₀ →
      0 < θ₀ ∧ θ₀ < l / (2 * (gF : ℝ)) ∧
      ∀ t, 0 ≤ t →
        |equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF
            (equifocalBMCFAngle l gF m₁ m₂ θ₀ t))| < ρ ∧
        |equifocalTracelessNormSq l κ gF m₁ m₂ d (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) -
          (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * equifocalEpsilon l gF m₁ m₂)| ≤ h := by
  have hm : 0 < m₁ + m₂ := by omega
  have hg' : (0 : ℝ) < gF := Nat.cast_pos.mpr hg
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hε := equifocalEpsilon_pos hl hg hm; have hδ := abs_equifocalDelta_lt_one hm₁ hm₂
  set ω : ℝ := Real.pi * (2 * (gF : ℝ) / l); have hω : 0 < ω := by positivity
  set s : ℝ := (1 + |equifocalDelta m₁ m₂|) / 2
  have hs_lt : s < 1 := by simp only [s]; linarith
  have hs_nonneg : 0 ≤ s := by simp only [s]; linarith [abs_nonneg (equifocalDelta m₁ m₂)]
  set η : ℝ := 1 - s ^ 2; have hη : 0 < η := by simp only [η]; nlinarith
  set r₁ : ℝ := (1 - |equifocalDelta m₁ m₂|) / 2; have hr₁ : 0 < r₁ := by simp only [r₁]; linarith
  have hδ1 : 0 < |equifocalDelta m₁ m₂| + 1 := by linarith [abs_nonneg (equifocalDelta m₁ m₂)]
  set r₂ : ℝ := 2 * equifocalEpsilon l gF m₁ m₂ * η * h / (|equifocalDelta m₁ m₂| + 1)
  have hr₂ : 0 < r₂ := by positivity
  set r : ℝ := min ρ (min r₁ r₂); have hr : 0 < r := lt_min hρ (lt_min hr₁ hr₂)
  set c₀ : ℝ := min (r / ω) (min (equifocalMinimalAngle l gF m₁ m₂)
    (l / (2 * (gF : ℝ)) - equifocalMinimalAngle l gF m₁ m₂))
  have hc₀ : 0 < c₀ := lt_min (div_pos hr hω)
    (lt_min (equifocalMinimalAngle_pos hl hg hm₁ hm₂)
      (sub_pos.mpr (equifocalMinimalAngle_lt hl hg hm₁ hm₂)))
  have hc₀_m : c₀ ≤ equifocalMinimalAngle l gF m₁ m₂ :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hc₀_u : c₀ ≤ l / (2 * (gF : ℝ)) - equifocalMinimalAngle l gF m₁ m₂ :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨c₀, hc₀, fun θ₀ hlo hhi ↦ ?_⟩
  have hθ0 : 0 < θ₀ := by linarith
  have hθ1 : θ₀ < l / (2 * (gF : ℝ)) := by linarith
  refine ⟨hθ0, hθ1, fun t ht ↦ ?_⟩
  have hcos_min : Real.cos (equifocalScaledAngle l gF (equifocalMinimalAngle l gF m₁ m₂)) =
      -equifocalDelta m₁ m₂ := by
    rw [equifocalScaledAngle_equifocalMinimalAngle hl.ne' hg.ne']
    linarith [equifocalDelta_add_cos_equifocalMinimalScaledAngle hm₁ hm₂]
  have hu₀_lt : |equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ₀)| < r := by
    rw [show equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ₀) =
        Real.cos (equifocalScaledAngle l gF θ₀) -
          Real.cos (equifocalScaledAngle l gF (equifocalMinimalAngle l gF m₁ m₂))
      by rw [hcos_min]; ring]
    calc |Real.cos (equifocalScaledAngle l gF θ₀) -
            Real.cos (equifocalScaledAngle l gF (equifocalMinimalAngle l gF m₁ m₂))|
        ≤ |equifocalScaledAngle l gF θ₀ -
            equifocalScaledAngle l gF (equifocalMinimalAngle l gF m₁ m₂)| :=
          Real.abs_cos_sub_cos_le _ _
      _ = ω * |θ₀ - equifocalMinimalAngle l gF m₁ m₂| := by
          rw [equifocalScaledAngle_def, equifocalScaledAngle_def, ← mul_sub, abs_mul, abs_of_pos hω]
      _ < ω * c₀ := mul_lt_mul_of_pos_left (abs_lt.mpr ⟨by linarith, by linarith⟩) hω
      _ ≤ ω * (r / ω) := mul_le_mul_of_nonneg_left (min_le_left _ _) hω.le
      _ = r := mul_div_cancel₀ r hω.ne'
  set c : ℝ := Real.cos (equifocalScaledAngle l gF (equifocalBMCFAngle l gF m₁ m₂ θ₀ t))
  set u : ℝ := equifocalDelta m₁ m₂ + c
  have hu_lt_r : |u| < r := by
    refine lt_of_le_of_lt ?_ hu₀_lt
    rw [show u = (equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ₀)) *
        Real.exp (-t / (2 * equifocalEpsilon l gF m₁ m₂))
      from equifocalDelta_add_cos_bmcf_eq hl hg hm₁ hm₂ hθ0 hθ1 ht,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
  have hu_lt_r₁ : |u| < r₁ := lt_of_lt_of_le hu_lt_r (le_trans (min_le_right _ _) (min_le_left _ _))
  have hu_lt_r₂ : |u| < r₂ :=
    lt_of_lt_of_le hu_lt_r (le_trans (min_le_right _ _) (min_le_right _ _))
  refine ⟨lt_of_lt_of_le hu_lt_r (min_le_left _ _), ?_⟩
  rw [equifocalTracelessNormSq_sub_limit_eq hl.ne' hg.ne' hm hd
    (sin_equifocalScaledAngle_equifocalBMCFAngle_pos hl hg hm₁ hm₂ hθ0 hθ1 ht).ne']
  have hc_abs : |c| ≤ s := by
    rw [show c = u - equifocalDelta m₁ m₂ by simp only [u]; ring]
    linarith [abs_sub u (equifocalDelta m₁ m₂), show r₁ + |equifocalDelta m₁ m₂| = s by
      simp only [r₁, s]; ring]
  have h1c_ge : η ≤ 1 - c ^ 2 := by
    have : c ^ 2 ≤ s ^ 2 := by rw [← sq_abs c]; nlinarith [abs_nonneg c]
    simp only [η]; linarith
  have hden_ge : 2 * equifocalEpsilon l gF m₁ m₂ * η ≤
      2 * equifocalEpsilon l gF m₁ m₂ * (1 - c ^ 2) :=
    mul_le_mul_of_nonneg_left h1c_ge (by positivity)
  have hden_pos : 0 < 2 * equifocalEpsilon l gF m₁ m₂ * (1 - c ^ 2) :=
    lt_of_lt_of_le (by positivity) hden_ge
  set K : ℝ := 1 - ((m₁ : ℝ) + (m₂ : ℝ)) / (2 * (d : ℝ))
  have hK0 : 0 ≤ K := by
    have hmd' : (m₁ : ℝ) + (m₂ : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hmd
    simp only [K]; linarith [(div_le_one (by positivity : (0 : ℝ) < 2 * (d : ℝ))).mpr hmd']
  have hK1 : K ≤ 1 := by
    have : 0 ≤ ((m₁ : ℝ) + (m₂ : ℝ)) / (2 * (d : ℝ)) := by positivity
    simp only [K]; linarith
  have hfac_le : |-equifocalDelta m₁ m₂ + K * u| ≤ |equifocalDelta m₁ m₂| + 1 := by
    have hu1 : |u| ≤ 1 := by
      simp only [r₁] at hu_lt_r₁; linarith [abs_nonneg (equifocalDelta m₁ m₂)]
    have h1 := abs_add_le (-equifocalDelta m₁ m₂) (K * u)
    rw [abs_neg, abs_mul, abs_of_nonneg hK0] at h1; nlinarith [abs_nonneg u]
  rw [abs_div, abs_of_pos hden_pos, abs_mul]
  calc |u| * |-equifocalDelta m₁ m₂ + K * u| / (2 * equifocalEpsilon l gF m₁ m₂ * (1 - c ^ 2))
      ≤ r₂ * (|equifocalDelta m₁ m₂| + 1) / (2 * equifocalEpsilon l gF m₁ m₂ * η) :=
        div_le_div₀ (by positivity) (mul_le_mul hu_lt_r₂.le hfac_le (abs_nonneg _) hr₂.le)
          (by positivity) hden_ge
    _ = h := by simp only [r₂]; field_simp [hε.ne', hη.ne', hδ1.ne']

/-- Traceless shape-operator pinching in the symmetric case $\delta_F = 0$ ($m_1 = m_2$). -/
theorem equifocalTracelessNormSq_pinching_zero {l κ h : ℝ} {gF m₁ m₂ d : ℕ}
    (hl : 0 < l) (hg : 0 < gF) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hd : 0 < d)
    (hmd : m₁ + m₂ ≤ 2 * d) (hδ : equifocalDelta m₁ m₂ = 0) (hh : 0 < h) :
    ∃ c₀ > 0, ∀ θ₀,
      equifocalMinimalAngle l gF m₁ m₂ - c₀ < θ₀ → θ₀ < equifocalMinimalAngle l gF m₁ m₂ + c₀ →
      ∀ t, 0 ≤ t →
        (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * equifocalEpsilon l gF m₁ m₂) ≤
          equifocalTracelessNormSq l κ gF m₁ m₂ d (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) ∧
        equifocalTracelessNormSq l κ gF m₁ m₂ d (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) ≤
          (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * equifocalEpsilon l gF m₁ m₂) + h := by
  have hm : 0 < m₁ + m₂ := by omega
  have hε := equifocalEpsilon_pos hl hg hm
  obtain ⟨c₀, hc₀, hbound⟩ :=
    equifocalTracelessNormSq_abs_sub_le_of_rho (κ := κ) hl hg hm₁ hm₂ hd hmd hh zero_lt_one
  refine ⟨c₀, hc₀, fun θ₀ hlo hhi t ht ↦ ?_⟩
  obtain ⟨hθ0, hθ1, hpt⟩ := hbound θ₀ hlo hhi; obtain ⟨_, habs⟩ := hpt t ht
  have hsin := (sin_equifocalScaledAngle_equifocalBMCFAngle_pos hl hg hm₁ hm₂ hθ0 hθ1 ht).ne'
  set c : ℝ := Real.cos (equifocalScaledAngle l gF (equifocalBMCFAngle l gF m₁ m₂ θ₀ t))
  have h1c : 0 < 1 - c ^ 2 := by
    simp only [c, cos_equifocalScaledAngle_equifocalBMCFAngle hl hg hm₁ hm₂ hθ0 hθ1 ht]
    exact one_sub_equifocalBMCFCos_sq_pos hl hg hm₁ hm₂ hθ0 hθ1 ht
  have hK : 0 ≤ 1 - ((m₁ : ℝ) + (m₂ : ℝ)) / (2 * (d : ℝ)) := by
    have hmd' : (m₁ : ℝ) + (m₂ : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hmd
    linarith [(div_le_one (by positivity : (0 : ℝ) < 2 * (d : ℝ))).mpr hmd']
  have hnonneg : 0 ≤ equifocalTracelessNormSq l κ gF m₁ m₂ d
      (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) -
      (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * equifocalEpsilon l gF m₁ m₂) := by
    rw [equifocalTracelessNormSq_sub_limit_eq hl.ne' hg.ne' hm hd hsin, hδ]
    simp only [zero_add, neg_zero]; exact div_nonneg (by nlinarith [sq_nonneg c]) (by positivity)
  exact ⟨by linarith, by linarith [(abs_le.mp habs).2]⟩

private lemma equifocalTracelessNormSq_diff_sign {l κ θ₀ t : ℝ} {gF m₁ m₂ d : ℕ}
    (hl : 0 < l) (hg : 0 < gF) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hd : 0 < d)
    (hmd : m₁ + m₂ ≤ 2 * d) (hθ0 : 0 < θ₀) (hθ1 : θ₀ < l / (2 * (gF : ℝ))) (ht : 0 ≤ t)
    (hu_small : |equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF
      (equifocalBMCFAngle l gF m₁ m₂ θ₀ t))| < |equifocalDelta m₁ m₂|) :
    let diff := equifocalTracelessNormSq l κ gF m₁ m₂ d (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) -
      (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * equifocalEpsilon l gF m₁ m₂)
    (0 < equifocalDelta m₁ m₂ → θ₀ < equifocalMinimalAngle l gF m₁ m₂ → diff ≤ 0) ∧
    (0 < equifocalDelta m₁ m₂ → equifocalMinimalAngle l gF m₁ m₂ < θ₀ → 0 ≤ diff) ∧
    (equifocalDelta m₁ m₂ < 0 → θ₀ < equifocalMinimalAngle l gF m₁ m₂ → 0 ≤ diff) ∧
    (equifocalDelta m₁ m₂ < 0 → equifocalMinimalAngle l gF m₁ m₂ < θ₀ → diff ≤ 0) := by
  have hm : 0 < m₁ + m₂ := by omega
  have hε := equifocalEpsilon_pos hl hg hm; have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hK0 : 0 ≤ 1 - ((m₁ : ℝ) + (m₂ : ℝ)) / (2 * (d : ℝ)) := by
    have hmd' : (m₁ : ℝ) + (m₂ : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hmd
    linarith [(div_le_one (by positivity : (0 : ℝ) < 2 * (d : ℝ))).mpr hmd']
  have hK1 : 1 - ((m₁ : ℝ) + (m₂ : ℝ)) / (2 * (d : ℝ)) ≤ 1 := by
    linarith [show 0 ≤ ((m₁ : ℝ) + (m₂ : ℝ)) / (2 * (d : ℝ)) by positivity]
  have hsin := (sin_equifocalScaledAngle_equifocalBMCFAngle_pos hl hg hm₁ hm₂ hθ0 hθ1 ht).ne'
  have h1c : 0 < 1 - (Real.cos (equifocalScaledAngle l gF
      (equifocalBMCFAngle l gF m₁ m₂ θ₀ t))) ^ 2 := by
    rw [cos_equifocalScaledAngle_equifocalBMCFAngle hl hg hm₁ hm₂ hθ0 hθ1 ht]
    exact one_sub_equifocalBMCFCos_sq_pos hl hg hm₁ hm₂ hθ0 hθ1 ht
  set u : ℝ := equifocalDelta m₁ m₂ +
    Real.cos (equifocalScaledAngle l gF (equifocalBMCFAngle l gF m₁ m₂ θ₀ t))
  have hu_pos : θ₀ < equifocalMinimalAngle l gF m₁ m₂ → 0 < u := fun hlt ↦ by
    rw [show u = (equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ₀)) *
        Real.exp (-t / (2 * equifocalEpsilon l gF m₁ m₂))
      from equifocalDelta_add_cos_bmcf_eq hl hg hm₁ hm₂ hθ0 hθ1 ht]
    exact mul_pos (equifocalDelta_add_cos_pos_of_lt hl hg hm₁ hm₂ hθ0 hlt) (Real.exp_pos _)
  have hu_neg : equifocalMinimalAngle l gF m₁ m₂ < θ₀ → u < 0 := fun hgt ↦ by
    rw [show u = (equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ₀)) *
        Real.exp (-t / (2 * equifocalEpsilon l gF m₁ m₂))
      from equifocalDelta_add_cos_bmcf_eq hl hg hm₁ hm₂ hθ0 hθ1 ht]
    exact mul_neg_of_neg_of_pos (equifocalDelta_add_cos_neg_of_gt hl hg hm₁ hm₂ hgt hθ1)
      (Real.exp_pos _)
  dsimp only; rw [equifocalTracelessNormSq_sub_limit_eq (κ := κ) hl.ne' hg.ne' hm hd hsin]
  refine ⟨fun hδ hlt ↦ ?_, fun hδ hgt ↦ ?_, fun hδ hlt ↦ ?_, fun hδ hgt ↦ ?_⟩
  · have hu := hu_pos hlt
    have hu_lt : u < equifocalDelta m₁ m₂ := by
      rw [abs_of_pos hδ] at hu_small; exact (abs_lt.mp hu_small).2
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hu.le (by nlinarith)) (by positivity)
  · have hu := hu_neg hgt
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos hu.le (by nlinarith)) (by positivity)
  · have hu := hu_pos hlt; exact div_nonneg (mul_nonneg hu.le (by nlinarith)) (by positivity)
  · have hu := hu_neg hgt
    have hu_gt : equifocalDelta m₁ m₂ < u := by
      rw [abs_of_neg hδ] at hu_small; linarith [(abs_lt.mp hu_small).1]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hu.le (by nlinarith)) (by positivity)

/-- Two-sided traceless shape-operator pinching for $\delta_F > 0$ ($m_2 < m_1$). -/
theorem equifocalTracelessNormSq_pinching_pos {l κ h : ℝ} {gF m₁ m₂ d : ℕ}
    (hl : 0 < l) (hg : 0 < gF) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hd : 0 < d)
    (hmd : m₁ + m₂ ≤ 2 * d) (hδ : 0 < equifocalDelta m₁ m₂) (hh : 0 < h) :
    ∃ c₀ > 0,
      (∀ θ₀, equifocalMinimalAngle l gF m₁ m₂ - c₀ < θ₀ →
        θ₀ < equifocalMinimalAngle l gF m₁ m₂ → ∀ t, 0 ≤ t →
          (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * equifocalEpsilon l gF m₁ m₂) - h ≤
            equifocalTracelessNormSq l κ gF m₁ m₂ d (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) ∧
          equifocalTracelessNormSq l κ gF m₁ m₂ d (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) ≤
            (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * equifocalEpsilon l gF m₁ m₂)) ∧
      (∀ θ₀, equifocalMinimalAngle l gF m₁ m₂ < θ₀ →
        θ₀ < equifocalMinimalAngle l gF m₁ m₂ + c₀ → ∀ t, 0 ≤ t →
          (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * equifocalEpsilon l gF m₁ m₂) ≤
            equifocalTracelessNormSq l κ gF m₁ m₂ d (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) ∧
          equifocalTracelessNormSq l κ gF m₁ m₂ d (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) ≤
            (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * equifocalEpsilon l gF m₁ m₂) + h) := by
  obtain ⟨c₀, hc₀, hbound⟩ :=
    equifocalTracelessNormSq_abs_sub_le_of_rho (κ := κ) hl hg hm₁ hm₂ hd hmd hh hδ
  refine ⟨c₀, hc₀, fun θ₀ hlo hhi t ht ↦ ?_, fun θ₀ hlo hhi t ht ↦ ?_⟩
  · obtain ⟨hθ0, hθ1, hpt⟩ := hbound θ₀ hlo (by linarith); obtain ⟨_, habs⟩ := hpt t ht
    have hs := (equifocalTracelessNormSq_diff_sign (κ := κ) hl hg hm₁ hm₂ hd hmd hθ0 hθ1 ht
      (by rwa [abs_of_pos hδ])).1 hδ hhi
    exact ⟨by linarith [(abs_le.mp habs).1], by linarith⟩
  · obtain ⟨hθ0, hθ1, hpt⟩ := hbound θ₀ (by linarith) hhi; obtain ⟨_, habs⟩ := hpt t ht
    have hs := (equifocalTracelessNormSq_diff_sign (κ := κ) hl hg hm₁ hm₂ hd hmd hθ0 hθ1 ht
      (by rwa [abs_of_pos hδ])).2.1 hδ hlo
    exact ⟨by linarith, by linarith [(abs_le.mp habs).2]⟩

/-- Downward traceless pinching for $\delta_F > 0$ and $\theta_0 \in (\theta_{\min} - c_0,
\theta_{\min})$. -/
theorem equifocalTracelessNormSq_pinching_pos_lt {l κ h : ℝ} {gF m₁ m₂ d : ℕ}
    (hl : 0 < l) (hg : 0 < gF) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hd : 0 < d)
    (hmd : m₁ + m₂ ≤ 2 * d) (hδ : 0 < equifocalDelta m₁ m₂) (hh : 0 < h) :
    ∃ c₀ > 0, ∀ θ₀,
      equifocalMinimalAngle l gF m₁ m₂ - c₀ < θ₀ → θ₀ < equifocalMinimalAngle l gF m₁ m₂ →
      ∀ t, 0 ≤ t →
        (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * equifocalEpsilon l gF m₁ m₂) - h ≤
          equifocalTracelessNormSq l κ gF m₁ m₂ d (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) ∧
        equifocalTracelessNormSq l κ gF m₁ m₂ d (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) ≤
          (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * equifocalEpsilon l gF m₁ m₂) :=
  let ⟨c₀, hc₀, hlt, _⟩ :=
    equifocalTracelessNormSq_pinching_pos (κ := κ) hl hg hm₁ hm₂ hd hmd hδ hh
  ⟨c₀, hc₀, hlt⟩

/-- Upward traceless pinching for $\delta_F > 0$ and $\theta_0 \in (\theta_{\min},
\theta_{\min} + c_0)$. -/
theorem equifocalTracelessNormSq_pinching_pos_gt {l κ h : ℝ} {gF m₁ m₂ d : ℕ}
    (hl : 0 < l) (hg : 0 < gF) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hd : 0 < d)
    (hmd : m₁ + m₂ ≤ 2 * d) (hδ : 0 < equifocalDelta m₁ m₂) (hh : 0 < h) :
    ∃ c₀ > 0, ∀ θ₀,
      equifocalMinimalAngle l gF m₁ m₂ < θ₀ → θ₀ < equifocalMinimalAngle l gF m₁ m₂ + c₀ →
      ∀ t, 0 ≤ t →
        (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * equifocalEpsilon l gF m₁ m₂) ≤
          equifocalTracelessNormSq l κ gF m₁ m₂ d (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) ∧
        equifocalTracelessNormSq l κ gF m₁ m₂ d (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) ≤
          (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * equifocalEpsilon l gF m₁ m₂) + h :=
  let ⟨c₀, hc₀, _, hgt⟩ :=
    equifocalTracelessNormSq_pinching_pos (κ := κ) hl hg hm₁ hm₂ hd hmd hδ hh
  ⟨c₀, hc₀, hgt⟩

/-- Two-sided traceless shape-operator pinching for $\delta_F < 0$ ($m_1 < m_2$). -/
theorem equifocalTracelessNormSq_pinching_neg {l κ h : ℝ} {gF m₁ m₂ d : ℕ}
    (hl : 0 < l) (hg : 0 < gF) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hd : 0 < d)
    (hmd : m₁ + m₂ ≤ 2 * d) (hδ : equifocalDelta m₁ m₂ < 0) (hh : 0 < h) :
    ∃ c₀ > 0,
      (∀ θ₀, equifocalMinimalAngle l gF m₁ m₂ - c₀ < θ₀ →
        θ₀ < equifocalMinimalAngle l gF m₁ m₂ → ∀ t, 0 ≤ t →
          (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * equifocalEpsilon l gF m₁ m₂) ≤
            equifocalTracelessNormSq l κ gF m₁ m₂ d (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) ∧
          equifocalTracelessNormSq l κ gF m₁ m₂ d (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) ≤
            (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * equifocalEpsilon l gF m₁ m₂) + h) ∧
      (∀ θ₀, equifocalMinimalAngle l gF m₁ m₂ < θ₀ →
        θ₀ < equifocalMinimalAngle l gF m₁ m₂ + c₀ → ∀ t, 0 ≤ t →
          (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * equifocalEpsilon l gF m₁ m₂) - h ≤
            equifocalTracelessNormSq l κ gF m₁ m₂ d (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) ∧
          equifocalTracelessNormSq l κ gF m₁ m₂ d (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) ≤
            (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * equifocalEpsilon l gF m₁ m₂)) := by
  obtain ⟨c₀, hc₀, hbound⟩ :=
    equifocalTracelessNormSq_abs_sub_le_of_rho (κ := κ) hl hg hm₁ hm₂ hd hmd hh (neg_pos.mpr hδ)
  refine ⟨c₀, hc₀, fun θ₀ hlo hhi t ht ↦ ?_, fun θ₀ hlo hhi t ht ↦ ?_⟩
  · obtain ⟨hθ0, hθ1, hpt⟩ := hbound θ₀ hlo (by linarith); obtain ⟨_, habs⟩ := hpt t ht
    have hs := (equifocalTracelessNormSq_diff_sign (κ := κ) hl hg hm₁ hm₂ hd hmd hθ0 hθ1 ht
      (by rwa [abs_of_neg hδ])).2.2.1 hδ hhi
    exact ⟨by linarith, by linarith [(abs_le.mp habs).2]⟩
  · obtain ⟨hθ0, hθ1, hpt⟩ := hbound θ₀ (by linarith) hhi; obtain ⟨_, habs⟩ := hpt t ht
    have hs := (equifocalTracelessNormSq_diff_sign (κ := κ) hl hg hm₁ hm₂ hd hmd hθ0 hθ1 ht
      (by rwa [abs_of_neg hδ])).2.2.2 hδ hlo
    exact ⟨by linarith [(abs_le.mp habs).1], by linarith⟩

/-- Upward traceless pinching for $\delta_F < 0$ and $\theta_0 \in (\theta_{\min} - c_0,
\theta_{\min})$. -/
theorem equifocalTracelessNormSq_pinching_neg_lt {l κ h : ℝ} {gF m₁ m₂ d : ℕ}
    (hl : 0 < l) (hg : 0 < gF) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hd : 0 < d)
    (hmd : m₁ + m₂ ≤ 2 * d) (hδ : equifocalDelta m₁ m₂ < 0) (hh : 0 < h) :
    ∃ c₀ > 0, ∀ θ₀,
      equifocalMinimalAngle l gF m₁ m₂ - c₀ < θ₀ → θ₀ < equifocalMinimalAngle l gF m₁ m₂ →
      ∀ t, 0 ≤ t →
        (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * equifocalEpsilon l gF m₁ m₂) ≤
          equifocalTracelessNormSq l κ gF m₁ m₂ d (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) ∧
        equifocalTracelessNormSq l κ gF m₁ m₂ d (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) ≤
          (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * equifocalEpsilon l gF m₁ m₂) + h :=
  let ⟨c₀, hc₀, hlt, _⟩ :=
    equifocalTracelessNormSq_pinching_neg (κ := κ) hl hg hm₁ hm₂ hd hmd hδ hh
  ⟨c₀, hc₀, hlt⟩

/-- Downward traceless pinching for $\delta_F < 0$ and $\theta_0 \in (\theta_{\min},
\theta_{\min} + c_0)$. -/
theorem equifocalTracelessNormSq_pinching_neg_gt {l κ h : ℝ} {gF m₁ m₂ d : ℕ}
    (hl : 0 < l) (hg : 0 < gF) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hd : 0 < d)
    (hmd : m₁ + m₂ ≤ 2 * d) (hδ : equifocalDelta m₁ m₂ < 0) (hh : 0 < h) :
    ∃ c₀ > 0, ∀ θ₀,
      equifocalMinimalAngle l gF m₁ m₂ < θ₀ → θ₀ < equifocalMinimalAngle l gF m₁ m₂ + c₀ →
      ∀ t, 0 ≤ t →
        (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * equifocalEpsilon l gF m₁ m₂) - h ≤
          equifocalTracelessNormSq l κ gF m₁ m₂ d (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) ∧
        equifocalTracelessNormSq l κ gF m₁ m₂ d (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) ≤
          (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * equifocalEpsilon l gF m₁ m₂) :=
  let ⟨c₀, hc₀, _, hgt⟩ :=
    equifocalTracelessNormSq_pinching_neg (κ := κ) hl hg hm₁ hm₂ hd hmd hδ hh
  ⟨c₀, hc₀, hgt⟩

end AsymptoticsAndPinching

/-! ### Einstein-Rescaled Constants and Unit-Sphere Specialization -/

section RescaledConstants

/-- The Einstein-rescaled exponential decay rate $\alpha = (\kappa \varepsilon_F)^{-1}$. -/
def equifocalAlpha (l κ : ℝ) (gF m₁ m₂ : ℕ) : ℝ := 1 / (κ * equifocalEpsilon l gF m₁ m₂)

/-- Definitional expansion of `equifocalAlpha`. -/
theorem equifocalAlpha_def (l κ : ℝ) (gF m₁ m₂ : ℕ) :
    equifocalAlpha l κ gF m₁ m₂ = 1 / (κ * equifocalEpsilon l gF m₁ m₂) := by rfl

/-- The Einstein-rescaled asymptotic mean-curvature coefficient
$\beta = \frac{m_1 + m_2}{\kappa \varepsilon_F (1 - \delta_F^2)}$. -/
def equifocalBeta (l κ : ℝ) (gF m₁ m₂ : ℕ) : ℝ :=
  ((m₁ : ℝ) + (m₂ : ℝ)) / (κ * equifocalEpsilon l gF m₁ m₂ * (1 - (equifocalDelta m₁ m₂) ^ 2))

/-- Definitional expansion of `equifocalBeta`. -/
theorem equifocalBeta_def (l κ : ℝ) (gF m₁ m₂ : ℕ) :
    equifocalBeta l κ gF m₁ m₂ =
      ((m₁ : ℝ) + (m₂ : ℝ)) /
        (κ * equifocalEpsilon l gF m₁ m₂ * (1 - (equifocalDelta m₁ m₂) ^ 2)) := by rfl

/-- The Einstein-rescaled asymptotic squared shape-operator norm
$\gamma = \frac{1 - 2 \kappa \varepsilon_F}{2 \kappa \varepsilon_F}$. -/
def equifocalGamma (l κ : ℝ) (gF m₁ m₂ : ℕ) : ℝ :=
  (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * κ * equifocalEpsilon l gF m₁ m₂)

/-- Definitional expansion of `equifocalGamma`. -/
theorem equifocalGamma_def (l κ : ℝ) (gF m₁ m₂ : ℕ) :
    equifocalGamma l κ gF m₁ m₂ =
      (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * κ * equifocalEpsilon l gF m₁ m₂) := by rfl

/-- The multiplicity ratio constant $\psi_F = \frac{4 \max(m_1, m_2)}{(m_1 + m_2)^2}$. -/
def equifocalPsi (m₁ m₂ : ℕ) : ℝ := 4 * (max m₁ m₂ : ℝ) / ((m₁ : ℝ) + (m₂ : ℝ)) ^ 2

/-- Definitional expansion of `equifocalPsi`. -/
theorem equifocalPsi_def (m₁ m₂ : ℕ) :
    equifocalPsi m₁ m₂ = 4 * (max m₁ m₂ : ℝ) / ((m₁ : ℝ) + (m₂ : ℝ)) ^ 2 := by rfl

/-- Algebraic rescaling $\alpha \kappa = \varepsilon_F^{-1}$ for $\kappa \ne 0$. -/
theorem equifocalAlpha_mul_kappa {l κ : ℝ} {gF m₁ m₂ : ℕ} (hκ : κ ≠ 0) :
    equifocalAlpha l κ gF m₁ m₂ * κ = 1 / equifocalEpsilon l gF m₁ m₂ := by
  rw [equifocalAlpha_def]; field_simp [hκ]

/-- Algebraic rescaling
$\frac{\beta \kappa}{4} = \frac{m_1 + m_2}{4 \varepsilon_F (1 - \delta_F^2)}$ for $\kappa \ne 0$. -/
theorem equifocalBeta_mul_kappa_div_four {l κ : ℝ} {gF m₁ m₂ : ℕ} (hκ : κ ≠ 0) :
    equifocalBeta l κ gF m₁ m₂ * κ / 4 =
      ((m₁ : ℝ) + (m₂ : ℝ)) /
        (4 * equifocalEpsilon l gF m₁ m₂ * (1 - (equifocalDelta m₁ m₂) ^ 2)) := by
  rw [equifocalBeta_def]; field_simp [hκ]

/-- Algebraic rescaling $\gamma \kappa = \frac{1 - 2 \kappa \varepsilon_F}{2 \varepsilon_F}$ for
$\kappa \ne 0$. -/
theorem equifocalGamma_mul_kappa {l κ : ℝ} {gF m₁ m₂ : ℕ} (hκ : κ ≠ 0) :
    equifocalGamma l κ gF m₁ m₂ * κ =
      (1 - 2 * κ * equifocalEpsilon l gF m₁ m₂) / (2 * equifocalEpsilon l gF m₁ m₂) := by
  rw [equifocalGamma_def]; field_simp [hκ]

/-- Positivity of $\alpha$ for $l, \kappa > 0$, $g_F > 0$, and $m_1 + m_2 > 0$. -/
theorem equifocalAlpha_pos {l κ : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l) (hκ : 0 < κ) (hg : 0 < gF)
    (hm : 0 < m₁ + m₂) : 0 < equifocalAlpha l κ gF m₁ m₂ := by
  have hε := equifocalEpsilon_pos hl hg hm; rw [equifocalAlpha_def]; positivity

/-- Positivity of $\beta$ for $l, \kappa > 0$ and $g_F, m_1, m_2 > 0$. -/
theorem equifocalBeta_pos {l κ : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l) (hκ : 0 < κ) (hg : 0 < gF)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) : 0 < equifocalBeta l κ gF m₁ m₂ := by
  have hε := equifocalEpsilon_pos hl hg (by omega : 0 < m₁ + m₂)
  have h1δ := one_sub_equifocalDelta_sq_pos hm₁ hm₂; rw [equifocalBeta_def]; positivity

/-- Positivity of $\psi_F$ whenever $m_1 + m_2 > 0$. -/
theorem equifocalPsi_pos {m₁ m₂ : ℕ} (hm : 0 < m₁ + m₂) : 0 < equifocalPsi m₁ m₂ := by
  have hmax : (0 : ℝ) < (max m₁ m₂ : ℝ) := by exact_mod_cast (show 0 < max m₁ m₂ by omega)
  have hm' : (0 : ℝ) < (m₁ : ℝ) + (m₂ : ℝ) := by exact_mod_cast hm
  rw [equifocalPsi_def]; positivity

/-- Vanishing characterization $\gamma = 0 \iff \varepsilon_F = (2 \kappa)^{-1}$. -/
theorem equifocalGamma_eq_zero_iff {l κ : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l) (hκ : 0 < κ)
    (hg : 0 < gF) (hm : 0 < m₁ + m₂) :
    equifocalGamma l κ gF m₁ m₂ = 0 ↔ equifocalEpsilon l gF m₁ m₂ = 1 / (2 * κ) := by
  have hε := equifocalEpsilon_pos hl hg hm
  rw [equifocalGamma_def, div_eq_zero_iff, or_iff_left (by positivity), sub_eq_zero,
    eq_div_iff (show (2 : ℝ) * κ ≠ 0 by positivity)]; constructor <;> intro h <;> linarith

/-- Positivity characterization $\gamma > 0 \iff \varepsilon_F < (2 \kappa)^{-1}$. -/
theorem equifocalGamma_pos_iff {l κ : ℝ} {gF m₁ m₂ : ℕ} (hl : 0 < l) (hκ : 0 < κ)
    (hg : 0 < gF) (hm : 0 < m₁ + m₂) :
    0 < equifocalGamma l κ gF m₁ m₂ ↔ equifocalEpsilon l gF m₁ m₂ < 1 / (2 * κ) := by
  have hε := equifocalEpsilon_pos hl hg hm
  rw [equifocalGamma_def, div_pos_iff_of_pos_right (by positivity), sub_pos,
    lt_div_iff₀ (show (0 : ℝ) < 2 * κ by positivity)]; constructor <;> intro h <;> linarith

/-- Simplified expression $\beta = \frac{(m_1 + m_2)^3}{4 m_1 m_2 \kappa \varepsilon_F}$ for
$m_1, m_2 > 0$. -/
theorem equifocalBeta_eq_cube_div {l κ : ℝ} {gF m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    equifocalBeta l κ gF m₁ m₂ =
      ((m₁ : ℝ) + (m₂ : ℝ)) ^ 3 / (4 * (m₁ : ℝ) * (m₂ : ℝ) * κ * equifocalEpsilon l gF m₁ m₂) := by
  have hm : 0 < m₁ + m₂ := by omega
  have hm' : (m₁ : ℝ) + (m₂ : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [equifocalBeta_def, one_sub_equifocalDelta_sq_eq hm]; field_simp [hm']

/-- Einstein-rescaled mean-curvature asymptotics:
$\lim_{t \to \infty} H(\theta(t))^2 e^{\alpha \kappa t}
  = \frac{\beta \kappa}{4} (\delta_F + \cos(\bar{\theta}_0))^2$. -/
theorem tendsto_equifocalMeanCurvature_sq_mul_exp_alpha {l κ θ₀ : ℝ} {gF m₁ m₂ : ℕ}
    (hl : 0 < l) (hκ : κ ≠ 0) (hg : 0 < gF) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hθ0 : 0 < θ₀) (hθ1 : θ₀ < l / (2 * (gF : ℝ))) :
    Tendsto
      (fun t ↦ (equifocalMeanCurvature l gF m₁ m₂ (equifocalBMCFAngle l gF m₁ m₂ θ₀ t)) ^ 2 *
        Real.exp (equifocalAlpha l κ gF m₁ m₂ * κ * t))
      atTop
      (𝓝 ((equifocalBeta l κ gF m₁ m₂ * κ / 4) *
        (equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ₀)) ^ 2)) := by
  have h := tendsto_equifocalMeanCurvature_sq_mul_exp hl hg hm₁ hm₂ hθ0 hθ1
  rw [← equifocalBeta_mul_kappa_div_four hκ] at h
  simpa [equifocalAlpha_mul_kappa hκ, one_div_mul_eq_div, inv_mul_eq_div] using h

/-- Einstein-rescaled shape-operator norm asymptotics:
$\lim_{t \to \infty} \|A(\theta(t))\|^2 = \gamma \kappa$. -/
theorem tendsto_equifocalShapeNormSq_gamma {l κ θ₀ : ℝ} {gF m₁ m₂ : ℕ}
    (hl : 0 < l) (hκ : κ ≠ 0) (hg : 0 < gF) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hθ0 : 0 < θ₀) (hθ1 : θ₀ < l / (2 * (gF : ℝ))) :
    Tendsto
      (fun t ↦ equifocalShapeNormSq l κ gF m₁ m₂ (equifocalBMCFAngle l gF m₁ m₂ θ₀ t))
      atTop (𝓝 (equifocalGamma l κ gF m₁ m₂ * κ)) := by
  rw [equifocalGamma_mul_kappa hκ]; exact tendsto_equifocalShapeNormSq hl hg hm₁ hm₂ hθ0 hθ1

/-- Einstein-rescaled global curvature-ratio upper bound with $\psi_F$ and $\alpha \kappa$. -/
theorem equifocalShapeNormSq_div_meanCurvature_sq_lt_psi {l κ θ₀ t : ℝ} {gF m₁ m₂ : ℕ}
    (hl : 0 < l) (hκ : 0 < κ) (hg : 0 < gF) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hθ0 : 0 < θ₀) (hθ1 : θ₀ < l / (2 * (gF : ℝ)))
    (hmin : θ₀ ≠ equifocalMinimalAngle l gF m₁ m₂) (ht : 0 ≤ t) :
    equifocalShapeNormSq l κ gF m₁ m₂ (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) /
      (equifocalMeanCurvature l gF m₁ m₂ (equifocalBMCFAngle l gF m₁ m₂ θ₀ t)) ^ 2 <
        (equifocalPsi m₁ m₂ /
          (equifocalDelta m₁ m₂ + Real.cos (equifocalScaledAngle l gF θ₀)) ^ 2) *
            Real.exp (equifocalAlpha l κ gF m₁ m₂ * κ * t) := by
  have h := equifocalShapeNormSq_div_meanCurvature_sq_lt hl hκ hg hm₁ hm₂ hθ0 hθ1 hmin ht
  rw [equifocalPsi_def, equifocalAlpha_mul_kappa hκ.ne']
  simpa [div_eq_mul_inv, mul_assoc, mul_comm (equifocalEpsilon l gF m₁ m₂)⁻¹ t] using h

/-- Einstein-rescaled two-sided late-time pinching of $\|A(\theta(t))\|^2 / H(\theta(t))^2$ when
$\gamma > 0$. -/
theorem exists_equifocalShapeNormSq_div_meanCurvature_sq_pinching_alpha {l κ θ₀ : ℝ}
    {gF m₁ m₂ : ℕ} (hl : 0 < l) (hκ : 0 < κ) (hg : 0 < gF) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hθ0 : 0 < θ₀) (hθ1 : θ₀ < l / (2 * (gF : ℝ)))
    (hmin : θ₀ ≠ equifocalMinimalAngle l gF m₁ m₂) (hγ : 0 < equifocalGamma l κ gF m₁ m₂) :
    ∃ t₀ > 0, ∃ c₁ > 0, ∃ c₂ > 0, ∀ t, t₀ < t →
      c₂ * Real.exp (equifocalAlpha l κ gF m₁ m₂ * κ * t) ≤
        equifocalShapeNormSq l κ gF m₁ m₂ (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) /
          (equifocalMeanCurvature l gF m₁ m₂ (equifocalBMCFAngle l gF m₁ m₂ θ₀ t)) ^ 2 ∧
      equifocalShapeNormSq l κ gF m₁ m₂ (equifocalBMCFAngle l gF m₁ m₂ θ₀ t) /
        (equifocalMeanCurvature l gF m₁ m₂ (equifocalBMCFAngle l gF m₁ m₂ θ₀ t)) ^ 2 ≤
          c₁ * Real.exp (equifocalAlpha l κ gF m₁ m₂ * κ * t) := by
  obtain ⟨t₀, ht₀, c₁, hc₁, c₂, hc₂, hpinch⟩ :=
    exists_equifocalShapeNormSq_div_meanCurvature_sq_pinching hl hκ hg hm₁ hm₂ hθ0 hθ1 hmin
      ((equifocalGamma_pos_iff hl hκ hg (by omega)).mp hγ)
  refine ⟨t₀, ht₀, c₁, hc₁, c₂, hc₂, fun t ht ↦ ?_⟩
  simpa [equifocalAlpha_mul_kappa hκ.ne', one_div_mul_eq_div, inv_mul_eq_div] using hpinch t ht

/-- Unit-sphere specialization: for an isoparametric hypersurface $M^n \subset S^{n+1}$ with great
circle length $l = 2 \pi$ and $g_F (m_1 + m_2) = 2 n$, $\varepsilon_F = (2 n g_F)^{-1}$. -/
theorem equifocalEpsilon_sphere {gF m₁ m₂ n : ℕ} (hg : 0 < gF) (hn : 0 < n)
    (hdim : gF * (m₁ + m₂) = 2 * n) :
    equifocalEpsilon (2 * Real.pi) gF m₁ m₂ = (2 * (n : ℝ) * (gF : ℝ))⁻¹ := by
  have hg' : (gF : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdim' : (gF : ℝ) * ((m₁ : ℝ) + (m₂ : ℝ)) = 2 * (n : ℝ) := by exact_mod_cast hdim
  have hm' : (m₁ : ℝ) + (m₂ : ℝ) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hdim'; exact hn' (by linarith)
  rw [equifocalEpsilon_def]; field_simp [Real.pi_ne_zero, hg', hm', hn']; linear_combination -hdim'

/-- Concrete non-vacuity witnesses: Clifford torus ($g_F = 2, m_1 = m_2 = 1$ in $S^3$, $\kappa = 2$)
gives $\delta_F = 0$, $\varepsilon_F = 1/8$, and $\gamma > 0$; geodesic sphere ($g_F = 1$,
$m_1 = m_2 = 2$ in $S^3$, $\kappa = 2$) gives $\varepsilon_F = 1/4$ and $\gamma = 0$; unequal
multiplicities $(1, 3)$ give $\delta_F = -1/2 \ne 0$. -/
theorem equifocal_nonvacuity_witnesses :
    equifocalDelta 1 1 = 0 ∧ equifocalDelta 1 3 = -(1 / 2) ∧ equifocalDelta 3 1 = 1 / 2 ∧
      equifocalEpsilon (2 * Real.pi) 2 1 1 = 1 / 8 ∧ 0 < equifocalGamma (2 * Real.pi) 2 2 1 1 ∧
      equifocalEpsilon (2 * Real.pi) 1 2 2 = 1 / 4 ∧ equifocalGamma (2 * Real.pi) 2 1 2 2 = 0 := by
  have h8 : equifocalEpsilon (2 * Real.pi) 2 1 1 = 1 / 8 := by
    rw [equifocalEpsilon_sphere (gF := 2) (m₁ := 1) (m₂ := 1) (n := 2)
      (by omega) (by omega) (by decide)]; norm_num
  have h4 : equifocalEpsilon (2 * Real.pi) 1 2 2 = 1 / 4 := by
    rw [equifocalEpsilon_sphere (gF := 1) (m₁ := 2) (m₂ := 2) (n := 2)
      (by omega) (by omega) (by decide)]; norm_num
  refine ⟨by norm_num [equifocalDelta_def], by norm_num [equifocalDelta_def],
    by norm_num [equifocalDelta_def], h8, by rw [equifocalGamma_def, h8]; norm_num, h4,
    by rw [equifocalGamma_def, h4]; norm_num⟩
end RescaledConstants
end TauCeti
