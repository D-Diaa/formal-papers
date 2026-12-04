module

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Positivity

/-!
# Self-Similar Compressible Euler Phase Plane

This module develops the algebraic phase-plane structure of radially symmetric self-similar flows
for the ideal-gas compressible Euler equations in real dimension parameter $n$, adiabatic exponent
$\gamma$, and similarity exponents $(\lambda, \kappa)$.

In similarity coordinates $(V, C)$, the reduced autonomous phase-plane ODE $dC/dV = F(V, C)/G(V, C)$
is governed by the sonic denominator $D(V, C) = (1 + V)^2 - C^2$ and the rational functions
$G(V, C)$ and $F(V, C)$. Along the critical (sonic) lines $C = \pm (1 + V)$, $F$ is a scalar
multiple of $G$, and eliminating $C^2$ between $F = 0$ and $G = 0$ yields the Lazarus cubic
polynomial in $W = 1 + V$, which factors into the off-axis equilibrium root $V_4$ and the sonic
quadratic whose roots $V_\pm$ lie on the critical lines. At the isentropic exponent
$\kappa = \hat\kappa = 2(1 - \lambda)/(\gamma - 1)$, both the entropy-integral exponent $q$ and the
parameter $\alpha$ vanish, and the sonic roots simplify to $\frac{1}{2}(a \pm \sqrt{Q})$.

## Main declarations

- Dimension and exponent shorthands and phase-plane functions: `CompressibleEuler.simM`,
  `CompressibleEuler.simMu`, `CompressibleEuler.simVStar`, `CompressibleEuler.simAlpha`,
  `CompressibleEuler.simK1`, `CompressibleEuler.simK2`, `CompressibleEuler.simK3`,
  `CompressibleEuler.simD`, `CompressibleEuler.simG`, `CompressibleEuler.simF`,
  `CompressibleEuler.simQExp`, `CompressibleEuler.isentropicKappa`.
- Critical lines, equilibria, reflection symmetries, and linear-combination identity:
  `CompressibleEuler.IsOnUpperCritLine`, `CompressibleEuler.IsOnLowerCritLine`,
  `CompressibleEuler.IsSimEquilibrium`, `CompressibleEuler.simD_eq_zero_iff`,
  `CompressibleEuler.simD_neg_right`, `CompressibleEuler.simG_neg_right`,
  `CompressibleEuler.simF_neg_right`, `CompressibleEuler.isSimEquilibrium_neg_right_iff`,
  `CompressibleEuler.simF_eq_linear_comb_simG_simD`,
  `CompressibleEuler.simF_on_upperCritLine`, `CompressibleEuler.simF_on_lowerCritLine`.
- Lazarus cubic eliminant, sonic quadratic, roots, and isentropic specializations:
  `CompressibleEuler.simCSqOfG`, `CompressibleEuler.simBeta`,
  `CompressibleEuler.simCubicEliminant`, `CompressibleEuler.simV4`,
  `CompressibleEuler.simKConst`, `CompressibleEuler.simSonicQuad`,
  `CompressibleEuler.simRadicandGen`, `CompressibleEuler.simVPlusGen`,
  `CompressibleEuler.simVMinusGen`, `CompressibleEuler.isentropicA`,
  `CompressibleEuler.isentropicQ`, `CompressibleEuler.isentropicVPlus`,
  `CompressibleEuler.isentropicVMinus`, `CompressibleEuler.inftyCoeffA`,
  `CompressibleEuler.inftyCoeffB`, `CompressibleEuler.lazarusNodeWronskian`,
  `CompressibleEuler.simSonicQuad_eq_mul_sub_roots`,
  `CompressibleEuler.simG_on_upperCritLine_eq_mul_simSonicQuad`,
  `CompressibleEuler.simCubicEliminant_one_add_eq_mul`,
  `CompressibleEuler.simCubicEliminant_one_add_simV4`,
  `CompressibleEuler.simG_on_upperCritLine_isentropic_eq_mul_roots`.
-/

@[expose] public section

noncomputable section

namespace CompressibleEuler

/-! ### Self-similar dimension/exponent shorthands and phase-plane functions -/

/-- The radial geometric factor $m = n - 1$ for space dimension parameter $n$. -/
def simM (n : ℝ) : ℝ := n - 1

theorem simM_def (n : ℝ) : simM n = n - 1 := rfl

/-- The shifted similarity exponent $\mu = \lambda - 1$. -/
def simMu (lam : ℝ) : ℝ := lam - 1

theorem simMu_def (lam : ℝ) : simMu lam = lam - 1 := rfl

/-- The vertical asymptote $V_* = \frac{\kappa - 2(\lambda - 1)}{n\gamma}$ of the zero-level set
of `simG`. -/
def simVStar (n γ lam κ : ℝ) : ℝ := (κ - 2 * (lam - 1)) / (n * γ)

theorem simVStar_def (n γ lam κ : ℝ) :
    simVStar n γ lam κ = (κ - 2 * (lam - 1)) / (n * γ) := rfl

/-- The phase-plane entropy parameter
$\alpha = \frac{\kappa(\gamma - 1) + 2(\lambda - 1)}{2\gamma}$. -/
def simAlpha (γ lam κ : ℝ) : ℝ := (κ * (γ - 1) + 2 * (lam - 1)) / (2 * γ)

theorem simAlpha_def (γ lam κ : ℝ) :
    simAlpha γ lam κ = (κ * (γ - 1) + 2 * (lam - 1)) / (2 * γ) := rfl

/-- The coefficient $k_1 = 1 + \frac{(n - 1)(\gamma - 1)}{2}$ in `simF`. -/
def simK1 (n γ : ℝ) : ℝ := 1 + (n - 1) * (γ - 1) / 2

theorem simK1_def (n γ : ℝ) : simK1 n γ = 1 + (n - 1) * (γ - 1) / 2 := rfl

/-- The coefficient $k_2 = \frac{(n - 1)(\gamma - 1) + (\gamma - 3)(\lambda - 1)}{2}$ in
`simF`. -/
def simK2 (n γ lam : ℝ) : ℝ := ((n - 1) * (γ - 1) + (γ - 3) * (lam - 1)) / 2

theorem simK2_def (n γ lam : ℝ) :
    simK2 n γ lam = ((n - 1) * (γ - 1) + (γ - 3) * (lam - 1)) / 2 := rfl

/-- The coefficient $k_3 = \frac{(\gamma - 1)(\lambda - 1)}{2}$ in `simF`. -/
def simK3 (γ lam : ℝ) : ℝ := (γ - 1) * (lam - 1) / 2

theorem simK3_def (γ lam : ℝ) : simK3 γ lam = (γ - 1) * (lam - 1) / 2 := rfl

/-- The sonic denominator $D(V, C) = (1 + V)^2 - C^2$ of the self-similar Euler ODEs. -/
def simD (V C : ℝ) : ℝ := (1 + V) ^ 2 - C ^ 2

theorem simD_def (V C : ℝ) : simD V C = (1 + V) ^ 2 - C ^ 2 := rfl

/-- The $V$-equation numerator
$G(V, C) = n C^2 (V - V_*) - V (1 + V)(\lambda + V)$ of the self-similar Euler ODEs. -/
def simG (n γ lam κ V C : ℝ) : ℝ :=
  n * C ^ 2 * (V - simVStar n γ lam κ) - V * (1 + V) * (lam + V)

theorem simG_def (n γ lam κ V C : ℝ) :
    simG n γ lam κ V C = n * C ^ 2 * (V - simVStar n γ lam κ) - V * (1 + V) * (lam + V) := rfl

/-- The $C$-equation numerator
$F(V, C) = C \bigl(C^2 (1 + \frac{\alpha}{1 + V}) - k_1 (1 + V)^2 + k_2 (1 + V) - k_3\bigr)$
of the self-similar Euler ODEs. -/
def simF (n γ lam κ V C : ℝ) : ℝ :=
  C * (C ^ 2 * (1 + simAlpha γ lam κ / (1 + V)) - simK1 n γ * (1 + V) ^ 2 +
    simK2 n γ lam * (1 + V) - simK3 γ lam)

theorem simF_def (n γ lam κ V C : ℝ) :
    simF n γ lam κ V C =
      C * (C ^ 2 * (1 + simAlpha γ lam κ / (1 + V)) - simK1 n γ * (1 + V) ^ 2 +
        simK2 n γ lam * (1 + V) - simK3 γ lam) := rfl

/-- The entropy-integral exponent $q = \frac{\kappa(\gamma - 1) + 2(\lambda - 1)}{\kappa + n}$. -/
def simQExp (n γ lam κ : ℝ) : ℝ := (κ * (γ - 1) + 2 * (lam - 1)) / (κ + n)

theorem simQExp_def (n γ lam κ : ℝ) :
    simQExp n γ lam κ = (κ * (γ - 1) + 2 * (lam - 1)) / (κ + n) := rfl

/-- The isentropic density exponent $\hat\kappa = \frac{2(1 - \lambda)}{\gamma - 1}$ at which
both `simAlpha` and `simQExp` vanish. -/
def isentropicKappa (γ lam : ℝ) : ℝ := 2 * (1 - lam) / (γ - 1)

theorem isentropicKappa_def (γ lam : ℝ) :
    isentropicKappa γ lam = 2 * (1 - lam) / (γ - 1) := rfl

@[simp]
theorem simD_zero_right (V : ℝ) : simD V 0 = (1 + V) ^ 2 := by
  simp [simD_def]

@[simp]
theorem simF_zero_right (n γ lam κ V : ℝ) : simF n γ lam κ V 0 = 0 := by
  simp [simF_def]

@[simp]
theorem simG_zero_right (n γ lam κ V : ℝ) :
    simG n γ lam κ V 0 = -(V * (1 + V) * (lam + V)) := by
  simp [simG_def]

/-! ### Critical lines, equilibria, and reflection symmetries -/

/-- Predicate asserting that $(V, C)$ lies on the upper critical (sonic) line $C = 1 + V$. -/
def IsOnUpperCritLine (V C : ℝ) : Prop := C = 1 + V

@[simp, grind =]
theorem isOnUpperCritLine_iff (V C : ℝ) : IsOnUpperCritLine V C ↔ C = 1 + V := Iff.rfl

/-- Witness showing that the upper critical line is nonempty on $\mathbb{R}^2$. -/
theorem exists_isOnUpperCritLine : ∃ V C : ℝ, IsOnUpperCritLine V C :=
  ⟨0, 1, by simp⟩

/-- Witness showing that the upper critical line is a proper subset of $\mathbb{R}^2$. -/
theorem exists_not_isOnUpperCritLine : ∃ V C : ℝ, ¬ IsOnUpperCritLine V C :=
  ⟨0, 0, by simp⟩

/-- Predicate asserting that $(V, C)$ lies on the lower critical (sonic) line $C = -(1 + V)$. -/
def IsOnLowerCritLine (V C : ℝ) : Prop := C = -(1 + V)

@[simp, grind =]
theorem isOnLowerCritLine_iff (V C : ℝ) : IsOnLowerCritLine V C ↔ C = -(1 + V) := Iff.rfl

/-- Witness showing that the lower critical line is nonempty on $\mathbb{R}^2$. -/
theorem exists_isOnLowerCritLine : ∃ V C : ℝ, IsOnLowerCritLine V C :=
  ⟨0, -1, by simp⟩

/-- Witness showing that the lower critical line is a proper subset of $\mathbb{R}^2$. -/
theorem exists_not_isOnLowerCritLine : ∃ V C : ℝ, ¬ IsOnLowerCritLine V C :=
  ⟨0, 0, by simp⟩

/-- Predicate asserting that $(V, C)$ is a finite equilibrium (critical point) of the
self-similar phase-plane ODE, i.e., $F(V, C) = 0$ and $G(V, C) = 0$. -/
def IsSimEquilibrium (n γ lam κ V C : ℝ) : Prop :=
  simF n γ lam κ V C = 0 ∧ simG n γ lam κ V C = 0

@[simp, grind =]
theorem isSimEquilibrium_iff (n γ lam κ V C : ℝ) :
    IsSimEquilibrium n γ lam κ V C ↔ simF n γ lam κ V C = 0 ∧ simG n γ lam κ V C = 0 := Iff.rfl

/-- The origin $(0, 0)$ is always an equilibrium of the self-similar phase-plane ODE. -/
theorem isSimEquilibrium_origin (n γ lam κ : ℝ) : IsSimEquilibrium n γ lam κ 0 0 := by
  simp

/-- The point $(-1, 0)$ is always an equilibrium of the self-similar phase-plane ODE. -/
theorem isSimEquilibrium_neg_one_zero (n γ lam κ : ℝ) : IsSimEquilibrium n γ lam κ (-1) 0 := by
  simp

/-- The point $(-\lambda, 0)$ is always an equilibrium of the self-similar phase-plane ODE. -/
theorem isSimEquilibrium_neg_lam_zero (n γ lam κ : ℝ) : IsSimEquilibrium n γ lam κ (-lam) 0 := by
  simp

/-- Witness showing that every self-similar phase plane admits at least one equilibrium. -/
theorem exists_isSimEquilibrium (n γ lam κ : ℝ) : ∃ V C : ℝ, IsSimEquilibrium n γ lam κ V C :=
  ⟨0, 0, isSimEquilibrium_origin n γ lam κ⟩

/-- Witness showing that no self-similar phase plane has every point as an equilibrium. -/
theorem exists_not_isSimEquilibrium (n γ lam κ : ℝ) :
    ∃ V C : ℝ, ¬ IsSimEquilibrium n γ lam κ V C := by
  refine ⟨max 1 (|lam| + 1), 0, ?_⟩
  rw [isSimEquilibrium_iff]
  rintro ⟨-, hG⟩
  rw [simG_zero_right, neg_eq_zero] at hG
  have hV : 0 < max 1 (|lam| + 1) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1V : 0 < 1 + max 1 (|lam| + 1) := by linarith
  have hlamV : 0 < lam + max 1 (|lam| + 1) := by
    have h1 : |lam| + 1 ≤ max 1 (|lam| + 1) := le_max_right _ _
    have h2 : -lam ≤ |lam| := neg_le_abs lam
    linarith
  have hpos : 0 < max 1 (|lam| + 1) * (1 + max 1 (|lam| + 1)) * (lam + max 1 (|lam| + 1)) := by
    positivity
  linarith

/-- The sonic denominator `simD` vanishes along the upper critical line. -/
theorem simD_eq_zero_of_isOnUpperCritLine {V C : ℝ} (h : IsOnUpperCritLine V C) :
    simD V C = 0 := by
  rw [isOnUpperCritLine_iff] at h
  rw [simD_def, h, sub_self]

/-- The sonic denominator `simD` vanishes along the lower critical line. -/
theorem simD_eq_zero_of_isOnLowerCritLine {V C : ℝ} (h : IsOnLowerCritLine V C) :
    simD V C = 0 := by
  rw [isOnLowerCritLine_iff] at h
  rw [simD_def, h, neg_sq, sub_self]

/-- The sonic denominator `simD V C` vanishes if and only if $(V, C)$ lies on the upper or lower
critical line. -/
theorem simD_eq_zero_iff (V C : ℝ) :
    simD V C = 0 ↔ IsOnUpperCritLine V C ∨ IsOnLowerCritLine V C := by
  rw [simD_def, sub_eq_zero, eq_comm, sq_eq_sq_iff_eq_or_eq_neg,
    isOnUpperCritLine_iff, isOnLowerCritLine_iff]

/-- Even symmetry of `simD` under reflection $C \mapsto -C$. -/
@[simp]
theorem simD_neg_right (V C : ℝ) : simD V (-C) = simD V C := by
  simp [simD_def]

/-- Even symmetry of `simG` under reflection $C \mapsto -C$. -/
@[simp]
theorem simG_neg_right (n γ lam κ V C : ℝ) :
    simG n γ lam κ V (-C) = simG n γ lam κ V C := by
  simp [simG_def]

/-- Odd symmetry of `simF` under reflection $C \mapsto -C$. -/
@[simp]
theorem simF_neg_right (n γ lam κ V C : ℝ) :
    simF n γ lam κ V (-C) = -simF n γ lam κ V C := by
  simp [simF_def]

/-- Reflection invariance of equilibria under $C \mapsto -C$. -/
theorem isSimEquilibrium_neg_right_iff (n γ lam κ V C : ℝ) :
    IsSimEquilibrium n γ lam κ V (-C) ↔ IsSimEquilibrium n γ lam κ V C := by
  simp

/-- Fundamental algebraic identity expressing `simF` as a linear combination of `simG` and `simD`
away from the vertical line $V = -1$, for nonzero $n$ and $\gamma$. -/
theorem simF_eq_linear_comb_simG_simD {n γ lam κ V C : ℝ}
    (hn : n ≠ 0) (hγ : γ ≠ 0) (hV : 1 + V ≠ 0) :
    simF n γ lam κ V C =
      -((γ - 1) / 2) * (C / (1 + V)) * simG n γ lam κ V C -
        (C / (1 + V)) * ((1 + n / 2 * (γ - 1)) * V + lam) * simD V C := by
  rw [simF_def, simG_def, simD_def, simVStar_def, simAlpha_def, simK1_def, simK2_def, simK3_def]
  field_simp [hn, hγ, hV]
  ring

/-- Along the upper critical line $C = 1 + V$, `simF` equals $-\frac{\gamma - 1}{2}$ times `simG`
whenever $n \ne 0$ and $\gamma \ne 0$. -/
theorem simF_on_upperCritLine {n γ lam κ V : ℝ} (hn : n ≠ 0) (hγ : γ ≠ 0) :
    simF n γ lam κ V (1 + V) = -((γ - 1) / 2) * simG n γ lam κ V (1 + V) := by
  by_cases hV : 1 + V = 0
  · simp [hV]
  · rw [simF_eq_linear_comb_simG_simD hn hγ hV,
      simD_eq_zero_of_isOnUpperCritLine (V := V) (C := 1 + V) rfl, div_self hV]
    ring

/-- Along the lower critical line $C = -(1 + V)$, `simF` equals $\frac{\gamma - 1}{2}$ times
`simG` whenever $n \ne 0$ and $\gamma \ne 0$. -/
theorem simF_on_lowerCritLine {n γ lam κ V : ℝ} (hn : n ≠ 0) (hγ : γ ≠ 0) :
    simF n γ lam κ V (-(1 + V)) = (γ - 1) / 2 * simG n γ lam κ V (-(1 + V)) := by
  rw [simF_neg_right, simG_neg_right, simF_on_upperCritLine hn hγ]
  ring

/-- On the upper critical line $C = 1 + V$, vanishing of `simG` alone characterizes equilibria
whenever $n \ne 0$ and $\gamma \ne 0$. -/
theorem isSimEquilibrium_upperCritLine_iff {n γ lam κ V : ℝ} (hn : n ≠ 0) (hγ : γ ≠ 0) :
    IsSimEquilibrium n γ lam κ V (1 + V) ↔ simG n γ lam κ V (1 + V) = 0 := by
  rw [isSimEquilibrium_iff, simF_on_upperCritLine hn hγ]
  exact ⟨And.right, fun hG ↦ ⟨by simp [hG], hG⟩⟩

/-- On the lower critical line $C = -(1 + V)$, vanishing of `simG` alone characterizes equilibria
whenever $n \ne 0$ and $\gamma \ne 0$. -/
theorem isSimEquilibrium_lowerCritLine_iff {n γ lam κ V : ℝ} (hn : n ≠ 0) (hγ : γ ≠ 0) :
    IsSimEquilibrium n γ lam κ V (-(1 + V)) ↔ simG n γ lam κ V (-(1 + V)) = 0 := by
  rw [isSimEquilibrium_neg_right_iff, simG_neg_right, isSimEquilibrium_upperCritLine_iff hn hγ]

/-! ### Lazarus cubic eliminant, off-axis roots, and isentropic specializations -/

/-- The explicit value of $C^2 = \frac{V(1 + V)(\lambda + V)}{n(V - V_*)}$ obtained by solving
$G(V, C) = 0$ for $C^2$. -/
def simCSqOfG (n γ lam κ V : ℝ) : ℝ :=
  V * (1 + V) * (lam + V) / (n * (V - simVStar n γ lam κ))

theorem simCSqOfG_def (n γ lam κ V : ℝ) :
    simCSqOfG n γ lam κ V = V * (1 + V) * (lam + V) / (n * (V - simVStar n γ lam κ)) := rfl

/-- Solving $G(V, C) = 0$ for $C^2$ away from the vertical asymptote $n(V - V_*) = 0$. -/
theorem simG_eq_zero_iff_cSq_eq {n γ lam κ V C : ℝ} (hden : n * (V - simVStar n γ lam κ) ≠ 0) :
    simG n γ lam κ V C = 0 ↔ C ^ 2 = simCSqOfG n γ lam κ V := by
  rw [simG_def, simCSqOfG_def, sub_eq_zero, eq_div_iff hden]
  constructor <;> intro h <;> linarith

/-- The auxiliary parameter $\beta = -n(1 + V_*)$ appearing in the Lazarus cubic eliminant. -/
def simBeta (n γ lam κ : ℝ) : ℝ := -n * (1 + simVStar n γ lam κ)

theorem simBeta_def (n γ lam κ : ℝ) :
    simBeta n γ lam κ = -n * (1 + simVStar n γ lam κ) := rfl

/-- The Lazarus cubic polynomial in $W = 1 + V$ obtained by eliminating $C^2$ between
$F(V, C) = 0$ and $G(V, C) = 0$ off the $V$-axis. -/
def simCubicEliminant (n γ lam κ W : ℝ) : ℝ :=
  (n * simK1 n γ - 1) * W ^ 3 -
    (n * simK2 n γ lam - simBeta n γ lam κ * simK1 n γ + simAlpha γ lam κ + (lam - 2)) * W ^ 2 +
    (n * simK3 γ lam - simBeta n γ lam κ * simK2 n γ lam -
      (lam - 2) * simAlpha γ lam κ + (lam - 1)) * W +
    (simBeta n γ lam κ * simK3 γ lam + (lam - 1) * simAlpha γ lam κ)

theorem simCubicEliminant_def (n γ lam κ W : ℝ) :
    simCubicEliminant n γ lam κ W =
      (n * simK1 n γ - 1) * W ^ 3 -
        (n * simK2 n γ lam - simBeta n γ lam κ * simK1 n γ +
          simAlpha γ lam κ + (lam - 2)) * W ^ 2 +
        (n * simK3 γ lam - simBeta n γ lam κ * simK2 n γ lam -
          (lam - 2) * simAlpha γ lam κ + (lam - 1)) * W +
        (simBeta n γ lam κ * simK3 γ lam + (lam - 1) * simAlpha γ lam κ) := rfl

/-- The off-axis, off-sonic equilibrium abscissa
$V_4 = -\frac{\lambda}{1 + \frac{n}{2}(\gamma - 1)}$, independent of $\kappa$. -/
def simV4 (n γ lam : ℝ) : ℝ := -lam / (1 + n / 2 * (γ - 1))

theorem simV4_def (n γ lam : ℝ) : simV4 n γ lam = -lam / (1 + n / 2 * (γ - 1)) := rfl

/-- The Lazarus constant $k = \frac{m}{2}(n(\gamma - 1) + 2)$, equal to the leading coefficient
$n k_1 - 1$ of the Lazarus cubic eliminant. -/
def simKConst (n γ : ℝ) : ℝ := simM n / 2 * (n * (γ - 1) + 2)

theorem simKConst_def (n γ : ℝ) : simKConst n γ = simM n / 2 * (n * (γ - 1) + 2) := rfl

/-- The sonic quadratic polynomial in $V$ governing critical points on $C = \pm(1 + V)$:
$m \gamma V^2 - \bigl((\gamma - 2)\mu + \kappa - m\gamma\bigr) V - (\kappa - 2\mu)$. -/
def simSonicQuad (n γ lam κ V : ℝ) : ℝ :=
  simM n * γ * V ^ 2 - ((γ - 2) * simMu lam + κ - simM n * γ) * V - (κ - 2 * simMu lam)

theorem simSonicQuad_def (n γ lam κ V : ℝ) :
    simSonicQuad n γ lam κ V =
      simM n * γ * V ^ 2 - ((γ - 2) * simMu lam + κ - simM n * γ) * V -
        (κ - 2 * simMu lam) := rfl

/-- The discriminant (radicand) of `simSonicQuad` for general parameters $(n, \gamma, \lambda,
\kappa)$. -/
def simRadicandGen (n γ lam κ : ℝ) : ℝ :=
  (γ - 2) ^ 2 * simMu lam ^ 2 -
    2 * (γ * simM n * (γ + 2) - κ * (γ - 2)) * simMu lam + (γ * simM n + κ) ^ 2

theorem simRadicandGen_def (n γ lam κ : ℝ) :
    simRadicandGen n γ lam κ =
      (γ - 2) ^ 2 * simMu lam ^ 2 -
        2 * (γ * simM n * (γ + 2) - κ * (γ - 2)) * simMu lam + (γ * simM n + κ) ^ 2 := rfl

/-- The plus-branch sonic-line equilibrium abscissa $V_+$ (corresponding to $P_8 / P_9$) for
general parameters $(n, \gamma, \lambda, \kappa)$. -/
def simVPlusGen (n γ lam κ : ℝ) : ℝ :=
  ((γ - 2) * simMu lam + κ - simM n * γ + Real.sqrt (simRadicandGen n γ lam κ)) /
    (2 * simM n * γ)

theorem simVPlusGen_def (n γ lam κ : ℝ) :
    simVPlusGen n γ lam κ =
      ((γ - 2) * simMu lam + κ - simM n * γ + Real.sqrt (simRadicandGen n γ lam κ)) /
        (2 * simM n * γ) := rfl

/-- The minus-branch sonic-line equilibrium abscissa $V_-$ (corresponding to $P_6 / P_7$) for
general parameters $(n, \gamma, \lambda, \kappa)$. -/
def simVMinusGen (n γ lam κ : ℝ) : ℝ :=
  ((γ - 2) * simMu lam + κ - simM n * γ - Real.sqrt (simRadicandGen n γ lam κ)) /
    (2 * simM n * γ)

theorem simVMinusGen_def (n γ lam κ : ℝ) :
    simVMinusGen n γ lam κ =
      ((γ - 2) * simMu lam + κ - simM n * γ - Real.sqrt (simRadicandGen n γ lam κ)) /
        (2 * simM n * γ) := rfl

/-- The isentropic trace coefficient $a = \frac{\gamma - 3}{m(\gamma - 1)}\mu - 1$. -/
def isentropicA (n γ lam : ℝ) : ℝ := (γ - 3) / (simM n * (γ - 1)) * simMu lam - 1

theorem isentropicA_def (n γ lam : ℝ) :
    isentropicA n γ lam = (γ - 3) / (simM n * (γ - 1)) * simMu lam - 1 := rfl

/-- The isentropic discriminant
$Q = \bigl(\frac{\gamma - 3}{m(\gamma - 1)}\bigr)^2 \mu^2 - 2\frac{\gamma + 1}{m(\gamma - 1)}\mu +
1$. -/
def isentropicQ (n γ lam : ℝ) : ℝ :=
  ((γ - 3) / (simM n * (γ - 1))) ^ 2 * simMu lam ^ 2 -
    2 * ((γ + 1) / (simM n * (γ - 1))) * simMu lam + 1

theorem isentropicQ_def (n γ lam : ℝ) :
    isentropicQ n γ lam =
      ((γ - 3) / (simM n * (γ - 1))) ^ 2 * simMu lam ^ 2 -
        2 * ((γ + 1) / (simM n * (γ - 1))) * simMu lam + 1 := rfl

/-- The isentropic sonic root $V_+ = \frac{1}{2}(a + \sqrt{Q})$. -/
def isentropicVPlus (n γ lam : ℝ) : ℝ := (isentropicA n γ lam + Real.sqrt (isentropicQ n γ lam)) / 2

theorem isentropicVPlus_def (n γ lam : ℝ) :
    isentropicVPlus n γ lam = (isentropicA n γ lam + Real.sqrt (isentropicQ n γ lam)) / 2 := rfl

/-- The isentropic sonic root $V_- = \frac{1}{2}(a - \sqrt{Q})$. -/
def isentropicVMinus (n γ lam : ℝ) : ℝ :=
  (isentropicA n γ lam - Real.sqrt (isentropicQ n γ lam)) / 2

theorem isentropicVMinus_def (n γ lam : ℝ) :
    isentropicVMinus n γ lam = (isentropicA n γ lam - Real.sqrt (isentropicQ n γ lam)) / 2 := rfl

/-- The linearization coefficient $A = 2\bigl(1 + \frac{\alpha}{1 + V_*}\bigr)$ at the critical
points at infinity $P_{\pm\infty} = (V_*, \pm\infty)$. -/
def inftyCoeffA (n γ lam κ : ℝ) : ℝ := 2 * (1 + simAlpha γ lam κ / (1 + simVStar n γ lam κ))

theorem inftyCoeffA_def (n γ lam κ : ℝ) :
    inftyCoeffA n γ lam κ = 2 * (1 + simAlpha γ lam κ / (1 + simVStar n γ lam κ)) := rfl

/-- The linearization coefficient $B = V_*(1 + V_*)(\lambda + V_*)$ at the critical points at
infinity $P_{\pm\infty} = (V_*, \pm\infty)$. -/
def inftyCoeffB (n γ lam κ : ℝ) : ℝ :=
  simVStar n γ lam κ * (1 + simVStar n γ lam κ) * (lam + simVStar n γ lam κ)

theorem inftyCoeffB_def (n γ lam κ : ℝ) :
    inftyCoeffB n γ lam κ =
      simVStar n γ lam κ * (1 + simVStar n γ lam κ) * (lam + simVStar n γ lam κ) := rfl

/-- The Lazarus Wronskian formula $W = 2 k C^2 (V - V_a)(V - V_b)$ at a sonic equilibrium with
remaining Lazarus cubic roots $V_a, V_b$. -/
def lazarusNodeWronskian (n γ C V Va Vb : ℝ) : ℝ :=
  2 * simKConst n γ * C ^ 2 * (V - Va) * (V - Vb)

theorem lazarusNodeWronskian_def (n γ C V Va Vb : ℝ) :
    lazarusNodeWronskian n γ C V Va Vb = 2 * simKConst n γ * C ^ 2 * (V - Va) * (V - Vb) := rfl

/-! ### Factorizations and isentropic identities -/

/-- Quadratic factorization of `simSonicQuad` over its roots `simVPlusGen` and `simVMinusGen`
whenever the leading coefficient `simM n * γ` is nonzero and the radicand is nonnegative. -/
theorem simSonicQuad_eq_mul_sub_roots {n γ lam κ V : ℝ}
    (h : simM n * γ ≠ 0) (hΔ : 0 ≤ simRadicandGen n γ lam κ) :
    simSonicQuad n γ lam κ V =
      simM n * γ * (V - simVPlusGen n γ lam κ) * (V - simVMinusGen n γ lam κ) := by
  have hm : simM n ≠ 0 := left_ne_zero_of_mul h
  have hγ : γ ≠ 0 := right_ne_zero_of_mul h
  rw [simSonicQuad_def, simVPlusGen_def, simVMinusGen_def]
  have hsq : Real.sqrt (simRadicandGen n γ lam κ) ^ 2 = simRadicandGen n γ lam κ :=
    Real.sq_sqrt hΔ
  have h1 :
      simM n * γ *
          (V - ((γ - 2) * simMu lam + κ - simM n * γ +
            Real.sqrt (simRadicandGen n γ lam κ)) / (2 * simM n * γ)) *
          (V - ((γ - 2) * simMu lam + κ - simM n * γ -
            Real.sqrt (simRadicandGen n γ lam κ)) / (2 * simM n * γ)) =
        simM n * γ * V ^ 2 - ((γ - 2) * simMu lam + κ - simM n * γ) * V +
          (((γ - 2) * simMu lam + κ - simM n * γ) ^ 2 -
            Real.sqrt (simRadicandGen n γ lam κ) ^ 2) / (4 * simM n * γ) := by
    field_simp [hm, hγ]
    ring
  rw [h1, hsq, simRadicandGen_def]
  field_simp [hm, hγ]
  ring

/-- Along the upper critical line $C = 1 + V$, `simG` factors into $(1 + V)/\gamma$ times
`simSonicQuad` whenever $n \ne 0$ and $\gamma \ne 0$. -/
theorem simG_on_upperCritLine_eq_mul_simSonicQuad {n γ lam κ V : ℝ} (hn : n ≠ 0) (hγ : γ ≠ 0) :
    simG n γ lam κ V (1 + V) = (1 + V) / γ * simSonicQuad n γ lam κ V := by
  rw [simG_def, simVStar_def, simSonicQuad_def, simM_def, simMu_def]
  field_simp [hn, hγ]
  ring

/-- Factorization of the Lazarus cubic eliminant evaluated at $W = 1 + V$ into $(V - V_4)$ times
`simSonicQuad` whenever $n \ne 0$, $\gamma \ne 0$, and $1 + \frac{n}{2}(\gamma - 1) \ne 0$. -/
theorem simCubicEliminant_one_add_eq_mul {n γ lam κ V : ℝ}
    (hn : n ≠ 0) (hγ : γ ≠ 0) (hden : 1 + n / 2 * (γ - 1) ≠ 0) :
    simCubicEliminant n γ lam κ (1 + V) =
      (1 + n / 2 * (γ - 1)) / γ * (V - simV4 n γ lam) * simSonicQuad n γ lam κ V := by
  have hV4 : (1 + n / 2 * (γ - 1)) * (V - simV4 n γ lam) = (1 + n / 2 * (γ - 1)) * V + lam := by
    rw [simV4_def, mul_sub, mul_div_cancel₀ _ hden]
    ring
  rw [div_mul_eq_mul_div, hV4, simCubicEliminant_def, simK1_def, simK2_def, simK3_def,
    simBeta_def, simVStar_def, simAlpha_def, simSonicQuad_def, simM_def, simMu_def]
  field_simp [hn, hγ]
  ring

/-- The off-axis abscissa $V_4$ gives a root $W = 1 + V_4$ of the Lazarus cubic eliminant whenever
$n \ne 0$, $\gamma \ne 0$, and $1 + \frac{n}{2}(\gamma - 1) \ne 0$. -/
theorem simCubicEliminant_one_add_simV4 {n γ lam κ : ℝ}
    (hn : n ≠ 0) (hγ : γ ≠ 0) (hden : 1 + n / 2 * (γ - 1) ≠ 0) :
    simCubicEliminant n γ lam κ (1 + simV4 n γ lam) = 0 := by
  rw [simCubicEliminant_one_add_eq_mul hn hγ hden, sub_self, mul_zero, zero_mul]

/-- Factoring the Lazarus constant $k$ as $m (1 + \frac{n}{2}(\gamma - 1))$. -/
theorem simKConst_eq_simM_mul (n γ : ℝ) :
    simKConst n γ = simM n * (1 + n / 2 * (γ - 1)) := by
  rw [simKConst_def]
  ring

/-- Positivity of the Lazarus constant $k$ for space dimension $n > 1$ and adiabatic exponent
$\gamma > 1$. -/
theorem simKConst_pos {n γ : ℝ} (hn : 1 < n) (hγ : 1 < γ) : 0 < simKConst n γ := by
  rw [simKConst_def, simM_def]
  have hm : 0 < n - 1 := by linarith
  have hγ' : 0 < γ - 1 := by linarith
  have hn0 : 0 < n := by linarith
  positivity

/-- Expression of $V_4$ in terms of $m$ and the Lazarus constant $k$ whenever $m \ne 0$. -/
theorem simV4_eq_neg_simM_div_simKConst {n γ lam : ℝ} (hm : simM n ≠ 0) :
    simV4 n γ lam = -simM n / simKConst n γ * lam := by
  rw [simV4_def, simKConst_eq_simM_mul]
  by_cases hden : 1 + n / 2 * (γ - 1) = 0
  · simp [hden]
  · field_simp [hm, hden]

/-- Relation $q = \frac{2\gamma}{\kappa + n}\alpha$ between the entropy-integral exponent `simQExp`
and `simAlpha` whenever $\gamma \ne 0$. -/
theorem simQExp_eq_two_mul_gamma_mul_simAlpha_div {n γ lam κ : ℝ} (hγ : γ ≠ 0) :
    simQExp n γ lam κ = 2 * γ * simAlpha γ lam κ / (κ + n) := by
  rw [simQExp_def, simAlpha_def]
  have h2γ : 2 * γ ≠ 0 := mul_ne_zero two_ne_zero hγ
  rw [mul_div_cancel₀ _ h2γ]

/-- At the isentropic density exponent $\kappa = \hat\kappa$, the parameter `simAlpha` vanishes
whenever $\gamma \ne 1$. -/
@[simp]
theorem simAlpha_isentropicKappa (γ lam : ℝ) (hγ : γ ≠ 1) :
    simAlpha γ lam (isentropicKappa γ lam) = 0 := by
  rw [simAlpha_def, isentropicKappa_def]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [div_mul_cancel₀ _ hγ1]
  have hnum : 2 * (1 - lam) + 2 * (lam - 1) = 0 := by ring
  rw [hnum, zero_div]

/-- At the isentropic density exponent $\kappa = \hat\kappa$, the entropy-integral exponent
`simQExp` vanishes whenever $\gamma \ne 1$. -/
@[simp]
theorem simQExp_isentropicKappa (n γ lam : ℝ) (hγ : γ ≠ 1) :
    simQExp n γ lam (isentropicKappa γ lam) = 0 := by
  rw [simQExp_def, isentropicKappa_def]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [div_mul_cancel₀ _ hγ1]
  have hnum : 2 * (1 - lam) + 2 * (lam - 1) = 0 := by ring
  rw [hnum, zero_div]

/-- For $\gamma \ne 0$ and $\gamma \ne 1$, `simAlpha` vanishes if and only if
$\kappa = \hat\kappa$. -/
theorem simAlpha_eq_zero_iff_eq_isentropicKappa {γ lam κ : ℝ} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) :
    simAlpha γ lam κ = 0 ↔ κ = isentropicKappa γ lam := by
  have h2γ : 2 * γ ≠ 0 := mul_ne_zero two_ne_zero hγ0
  have hγ1' : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ1
  rw [simAlpha_def, isentropicKappa_def, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · rw [eq_div_iff hγ1']
      linarith
    · exact absurd h h2γ
  · intro hκ
    left
    rw [hκ, div_mul_cancel₀ _ hγ1']
    ring

/-- For $\kappa + n \ne 0$ and $\gamma \ne 1$, `simQExp` vanishes if and only if
$\kappa = \hat\kappa$. -/
theorem simQExp_eq_zero_iff_eq_isentropicKappa {n γ lam κ : ℝ}
    (hκn : κ + n ≠ 0) (hγ1 : γ ≠ 1) :
    simQExp n γ lam κ = 0 ↔ κ = isentropicKappa γ lam := by
  have hγ1' : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ1
  rw [simQExp_def, isentropicKappa_def, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · rw [eq_div_iff hγ1']
      linarith
    · exact absurd h hκn
  · intro hκ
    left
    rw [hκ, div_mul_cancel₀ _ hγ1']
    ring

/-- Specialization of the vertical asymptote $V_*$ at $\kappa = \hat\kappa$ for $\gamma \ne 0$ and
$\gamma \ne 1$. -/
theorem simVStar_isentropicKappa {n γ lam : ℝ} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) :
    simVStar n γ lam (isentropicKappa γ lam) = -2 * simMu lam / (n * (γ - 1)) := by
  have hγ1' : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ1
  rw [simVStar_def, isentropicKappa_def, simMu_def]
  by_cases hn : n = 0
  · simp [hn]
  · field_simp [hn, hγ0, hγ1']
    ring

/-- At the isentropic exponent $\kappa = \hat\kappa$ (with $\gamma \ne 1$), the linearization
coefficient $A$ at $P_{\pm\infty}$ equals $2$. -/
@[simp]
theorem inftyCoeffA_isentropicKappa (n γ lam : ℝ) (hγ : γ ≠ 1) :
    inftyCoeffA n γ lam (isentropicKappa γ lam) = 2 := by
  rw [inftyCoeffA_def, simAlpha_isentropicKappa γ lam hγ]
  ring

/-- Difference of the isentropic sonic roots: $V_+ - V_- = \sqrt{Q}$. -/
theorem isentropicVPlus_sub_isentropicVMinus (n γ lam : ℝ) :
    isentropicVPlus n γ lam - isentropicVMinus n γ lam = Real.sqrt (isentropicQ n γ lam) := by
  rw [isentropicVPlus_def, isentropicVMinus_def]
  ring

/-- Sum of the isentropic sonic roots: $V_+ + V_- = a$. -/
theorem isentropicVPlus_add_isentropicVMinus (n γ lam : ℝ) :
    isentropicVPlus n γ lam + isentropicVMinus n γ lam = isentropicA n γ lam := by
  rw [isentropicVPlus_def, isentropicVMinus_def]
  ring

/-- Specialization of the general sonic radicand at $\kappa = \hat\kappa$ for $m \ne 0$ and
$\gamma \ne 1$: $\Delta = (m\gamma)^2 Q$. -/
theorem simRadicandGen_isentropicKappa {n γ lam : ℝ} (hm : simM n ≠ 0) (hγ1 : γ ≠ 1) :
    simRadicandGen n γ lam (isentropicKappa γ lam) =
      (simM n * γ) ^ 2 * isentropicQ n γ lam := by
  have hγ1' : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ1
  rw [simRadicandGen_def, isentropicKappa_def, isentropicQ_def, simMu_def]
  field_simp [hm, hγ1']
  ring

/-- Specialization of $V_+$ to the isentropic formula `isentropicVPlus` when $m\gamma > 0$ and
$\gamma \ne 1$. -/
theorem simVPlusGen_isentropicKappa {n γ lam : ℝ} (hmγ : 0 < simM n * γ) (hγ1 : γ ≠ 1) :
    simVPlusGen n γ lam (isentropicKappa γ lam) = isentropicVPlus n γ lam := by
  have hne : simM n * γ ≠ 0 := ne_of_gt hmγ
  have hm : simM n ≠ 0 := left_ne_zero_of_mul hne
  have hγ0 : γ ≠ 0 := right_ne_zero_of_mul hne
  have hγ1' : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ1
  rw [simVPlusGen_def, simRadicandGen_isentropicKappa hm hγ1,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hmγ.le,
    isentropicVPlus_def, isentropicA_def, isentropicKappa_def, simMu_def]
  field_simp [hm, hγ0, hγ1']
  ring

/-- Specialization of $V_-$ to the isentropic formula `isentropicVMinus` when $m\gamma > 0$ and
$\gamma \ne 1$. -/
theorem simVMinusGen_isentropicKappa {n γ lam : ℝ} (hmγ : 0 < simM n * γ) (hγ1 : γ ≠ 1) :
    simVMinusGen n γ lam (isentropicKappa γ lam) = isentropicVMinus n γ lam := by
  have hne : simM n * γ ≠ 0 := ne_of_gt hmγ
  have hm : simM n ≠ 0 := left_ne_zero_of_mul hne
  have hγ0 : γ ≠ 0 := right_ne_zero_of_mul hne
  have hγ1' : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ1
  rw [simVMinusGen_def, simRadicandGen_isentropicKappa hm hγ1,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hmγ.le,
    isentropicVMinus_def, isentropicA_def, isentropicKappa_def, simMu_def]
  field_simp [hm, hγ0, hγ1']
  ring

/-- Isentropic factorization of `simG` along the upper critical line $C = 1 + V$ in terms of the
isentropic sonic roots `isentropicVPlus` and `isentropicVMinus`. -/
theorem simG_on_upperCritLine_isentropic_eq_mul_roots {n γ lam V : ℝ}
    (hm : simM n ≠ 0) (hn : n ≠ 0) (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1) (hQ : 0 ≤ isentropicQ n γ lam) :
    simG n γ lam (isentropicKappa γ lam) V (1 + V) =
      simM n * (1 + V) * (V - isentropicVPlus n γ lam) * (V - isentropicVMinus n γ lam) := by
  have hγ1' : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ1
  have hsq : Real.sqrt (isentropicQ n γ lam) ^ 2 = isentropicQ n γ lam := Real.sq_sqrt hQ
  rw [simG_on_upperCritLine_eq_mul_simSonicQuad hn hγ0,
    simSonicQuad_def, isentropicVPlus_def, isentropicVMinus_def]
  have hprod :
      (V - (isentropicA n γ lam + Real.sqrt (isentropicQ n γ lam)) / 2) *
          (V - (isentropicA n γ lam - Real.sqrt (isentropicQ n γ lam)) / 2) =
        V ^ 2 - isentropicA n γ lam * V +
          (isentropicA n γ lam ^ 2 - Real.sqrt (isentropicQ n γ lam) ^ 2) / 4 := by
    ring
  rw [mul_assoc (simM n * (1 + V)), hprod, hsq,
    isentropicA_def, isentropicQ_def, isentropicKappa_def, simMu_def]
  field_simp [hm, hγ0, hγ1']
  ring

end CompressibleEuler

end
