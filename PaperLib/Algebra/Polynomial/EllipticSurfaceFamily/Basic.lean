module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quadratic Elliptic Surfaces, Weierstrass Transformations, and Nagao Sums

This module provides general foundations for non-split elliptic surfaces over $\mathbb{Q}$ in
short Weierstrass form and quadratic families of cubic curves over $\mathbb{Q}(T)$:

- **Elliptic surface families and Nagao sums**: `Polynomial.EllipticSurfaceFamily` models a
  non-split elliptic surface $\mathcal{E} \to \mathbb{P}^1$ over $\mathbb{Q}$ given by a short
  Weierstrass equation $y^2 = x^3 + A(T)x + B(T)$ with $A, B \in \mathbb{Z}[T]$ and non-vanishing
  discriminant polynomial $\Delta(T) = 4A(T)^3 + 27B(T)^2 \ne 0$, together with rational and
  modulo-$p$ fiber curves $\mathcal{E}_t$, local Frobenius traces $a_p(\mathcal{E}_t)$, fiber
  averages $A_p(\mathcal{E}) = \frac{1}{p} \sum_{t \in \mathbb{F}_p} a_p(\mathcal{E}_t)$, Nagao
  prime-weighted sums $S(X, \mathcal{E}) = \frac{1}{X} \sum_{p \le X} -A_p(\mathcal{E}) \log p$,
  and the Rosen–Silverman rationality degree/order criterion (`IsRationalCriteria`, cf.
  Rosen–Silverman, *Invent. Math.* **133** (1998), 43–67, Remark 1.3.1).
- **Quadratic families of elliptic curves**: `Polynomial.QuadraticCubicFamily` models families
  $y^2 = a_3(T)x^3 + a_2(T)x^2 + a_1(T)x + a_0(T)$ with $a_i(T) \in \mathbb{Z}[T]$ of degree at most
  $2$, constructs the short Weierstrass transformation over $\mathbb{Q}[T]$ and cleared-denominator
  form over $\mathbb{Z}[T]$, establishes the discriminant identities and the rationality criterion
  at infinity (`rationality_criterion_at_infinity`), defines the transposed coefficient polynomials
  $A(x), B(x), C(x) \in \mathbb{Z}[x]$ and conic discriminant $D(x) = B(x)^2 - 4A(x)C(x)$,
  characterizes quadratic elliptic surfaces (`IsQuadraticEllipticSurface`), and provides a
  non-vacuity witness (`unitShiftFamily_isQuadraticEllipticSurface`).

## Main declarations

- `Polynomial.EllipticSurfaceFamily`: short Weierstrass elliptic surface family over $\mathbb{Q}$.
- `Polynomial.EllipticSurfaceFamily.discrPoly`, `Polynomial.EllipticSurfaceFamily.fiberCurve`,
  `Polynomial.EllipticSurfaceFamily.fiberCurveZMod`, `Polynomial.EllipticSurfaceFamily.apFiber`,
  `Polynomial.EllipticSurfaceFamily.avgAp`, `Polynomial.EllipticSurfaceFamily.nagaoSum`,
  `Polynomial.EllipticSurfaceFamily.IsRationalCriteria`: fiber curves, local Frobenius traces,
  Nagao sums, and rationality criteria.
- `Polynomial.QuadraticCubicFamily`: quadratic family $y^2 = \sum_{i=0}^3 a_i(T) x^i$ with
  $\deg a_i \le 2$.
- `Polynomial.QuadraticCubicFamily.shortA`, `Polynomial.QuadraticCubicFamily.shortB`,
  `Polynomial.QuadraticCubicFamily.intShortA`, `Polynomial.QuadraticCubicFamily.intShortB`,
  `Polynomial.QuadraticCubicFamily.cubicDiscrPoly`,
  `Polynomial.QuadraticCubicFamily.four_shortA_cubed_add_twentySeven_shortB_sq`,
  `Polynomial.QuadraticCubicFamily.four_mul_intShortA_cubed_add_twentySeven_mul_intShortB_sq`:
  short Weierstrass transformation and discriminant identities.
- `Polynomial.QuadraticCubicFamily.discrAtInfinity`,
  `Polynomial.QuadraticCubicFamily.fiberAtInfinity`,
  `Polynomial.QuadraticCubicFamily.rationality_criterion_at_infinity`: fiber at infinity and
  rationality degree criterion.
- `Polynomial.QuadraticCubicFamily.dualA`, `Polynomial.QuadraticCubicFamily.dualB`,
  `Polynomial.QuadraticCubicFamily.dualC`, `Polynomial.QuadraticCubicFamily.conicDiscr`,
  `Polynomial.QuadraticCubicFamily.eval₂_cubic_eq_quad_in_T`,
  `Polynomial.QuadraticCubicFamily.IsQuadraticEllipticSurface`: transposed conic family, conic
  discriminant, and quadratic elliptic surface predicate.
- `Polynomial.QuadraticCubicFamily.unitShiftFamily`,
  `Polynomial.QuadraticCubicFamily.unitShiftFamily_isQuadraticEllipticSurface`,
  `Polynomial.QuadraticCubicFamily.exists_isQuadraticEllipticSurface`: non-vacuity witnesses.

## Formalization notes

None.
-/

@[expose] public section

namespace Polynomial

/-! ### Short Weierstrass elliptic surface families and Nagao sums -/

/-- A non-split elliptic surface $\mathcal{E} \to \mathbb{P}^1$ over $\mathbb{Q}$ given by a short
Weierstrass equation $y^2 = x^3 + A(T)x + B(T)$ with $A, B \in \mathbb{Z}[T]$ and non-vanishing
discriminant polynomial $\Delta(T) = 4A(T)^3 + 27B(T)^2 \ne 0$. -/
@[ext]
structure EllipticSurfaceFamily where
  /-- The linear coefficient polynomial $A(T) \in \mathbb{Z}[T]$. -/
  A : ℤ[X]
  /-- The constant coefficient polynomial $B(T) \in \mathbb{Z}[T]$. -/
  B : ℤ[X]
  /-- Non-vanishing of the discriminant polynomial $4A(T)^3 + 27B(T)^2$. -/
  discr_ne_zero : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0

namespace EllipticSurfaceFamily

/-- The discriminant polynomial $\Delta(T) = 4A(T)^3 + 27B(T)^2 \in \mathbb{Z}[T]$. -/
noncomputable def discrPoly (E : EllipticSurfaceFamily) : ℤ[X] :=
  4 * E.A ^ 3 + 27 * E.B ^ 2

/-- Definitional unfolding of `EllipticSurfaceFamily.discrPoly`. -/
theorem discrPoly_def (E : EllipticSurfaceFamily) :
    E.discrPoly = 4 * E.A ^ 3 + 27 * E.B ^ 2 := rfl

/-- The rational fiber Weierstrass curve $\mathcal{E}_t : y^2 = x^3 + A(t)x + B(t)$ at
$t \in \mathbb{Z}$. -/
noncomputable def fiberCurve (E : EllipticSurfaceFamily) (t : ℤ) : WeierstrassCurve ℚ :=
  WeierstrassCurve.shortCurve ((E.A.eval t : ℤ) : ℚ) ((E.B.eval t : ℤ) : ℚ)

/-- Definitional unfolding of `EllipticSurfaceFamily.fiberCurve`. -/
theorem fiberCurve_def (E : EllipticSurfaceFamily) (t : ℤ) :
    E.fiberCurve t =
      WeierstrassCurve.shortCurve ((E.A.eval t : ℤ) : ℚ) ((E.B.eval t : ℤ) : ℚ) := rfl

/-- The $a_4$-coefficient of the rational fiber curve $\mathcal{E}_t$. -/
@[simp]
theorem fiberCurve_a₄ (E : EllipticSurfaceFamily) (t : ℤ) :
    (E.fiberCurve t).a₄ = ((E.A.eval t : ℤ) : ℚ) := by
  rw [fiberCurve_def, WeierstrassCurve.shortCurve_a₄]

/-- The $a_6$-coefficient of the rational fiber curve $\mathcal{E}_t$. -/
@[simp]
theorem fiberCurve_a₆ (E : EllipticSurfaceFamily) (t : ℤ) :
    (E.fiberCurve t).a₆ = ((E.B.eval t : ℤ) : ℚ) := by
  rw [fiberCurve_def, WeierstrassCurve.shortCurve_a₆]

/-- The modulo-$p$ reduction of the fiber curve $\mathcal{E}_t$ at $t \in \mathbb{F}_p$. -/
noncomputable def fiberCurveZMod (E : EllipticSurfaceFamily) (p : ℕ) (t : ZMod p) :
    WeierstrassCurve (ZMod p) :=
  WeierstrassCurve.shortCurve
    (E.A.eval₂ (Int.castRingHom (ZMod p)) t)
    (E.B.eval₂ (Int.castRingHom (ZMod p)) t)

/-- Definitional unfolding of `EllipticSurfaceFamily.fiberCurveZMod`. -/
theorem fiberCurveZMod_def (E : EllipticSurfaceFamily) (p : ℕ) (t : ZMod p) :
    E.fiberCurveZMod p t =
      WeierstrassCurve.shortCurve
        (E.A.eval₂ (Int.castRingHom (ZMod p)) t)
        (E.B.eval₂ (Int.castRingHom (ZMod p)) t) := rfl

/-- The $a_4$-coefficient of the modulo-$p$ fiber curve $\mathcal{E}_t \bmod p$. -/
@[simp]
theorem fiberCurveZMod_a₄ (E : EllipticSurfaceFamily) (p : ℕ) (t : ZMod p) :
    (E.fiberCurveZMod p t).a₄ = E.A.eval₂ (Int.castRingHom (ZMod p)) t := by
  rw [fiberCurveZMod_def, WeierstrassCurve.shortCurve_a₄]

/-- The $a_6$-coefficient of the modulo-$p$ fiber curve $\mathcal{E}_t \bmod p$. -/
@[simp]
theorem fiberCurveZMod_a₆ (E : EllipticSurfaceFamily) (p : ℕ) (t : ZMod p) :
    (E.fiberCurveZMod p t).a₆ = E.B.eval₂ (Int.castRingHom (ZMod p)) t := by
  rw [fiberCurveZMod_def, WeierstrassCurve.shortCurve_a₆]

/-- The local trace $a_p(\mathcal{E}_t)$ at a prime $p$ and $t \in \mathbb{F}_p$: $0$ if
$p \mid \Delta(t)$, and the Frobenius trace of $\mathcal{E}_t \bmod p$ otherwise. -/
noncomputable def apFiber (E : EllipticSurfaceFamily) (p : ℕ) [Fact p.Prime] (t : ZMod p) : ℤ :=
  if E.discrPoly.eval₂ (Int.castRingHom (ZMod p)) t = 0 then 0
  else (E.fiberCurveZMod p t).frobeniusTrace

/-- Definitional unfolding of `EllipticSurfaceFamily.apFiber`. -/
theorem apFiber_def (E : EllipticSurfaceFamily) (p : ℕ) [Fact p.Prime] (t : ZMod p) :
    E.apFiber p t =
      if E.discrPoly.eval₂ (Int.castRingHom (ZMod p)) t = 0 then 0
      else (E.fiberCurveZMod p t).frobeniusTrace := rfl

/-- The average of $a_p(\mathcal{E}_t)$ over the $p$ fibers modulo $p$:
$A_p(\mathcal{E}) = \frac{1}{p} \sum_{t \in \mathbb{F}_p} a_p(\mathcal{E}_t)$. -/
noncomputable def avgAp (E : EllipticSurfaceFamily) (p : ℕ) [Fact p.Prime] : ℝ :=
  (1 / (p : ℝ)) * ∑ t : ZMod p, (E.apFiber p t : ℝ)

/-- Definitional unfolding of `EllipticSurfaceFamily.avgAp`. -/
theorem avgAp_def (E : EllipticSurfaceFamily) (p : ℕ) [Fact p.Prime] :
    E.avgAp p = (1 / (p : ℝ)) * ∑ t : ZMod p, (E.apFiber p t : ℝ) := rfl

/-- Summing $a_p(\mathcal{E}_t)$ over $t \in \{1, \dots, p\}$ agrees with summing over
$t \in \mathbb{F}_p$. -/
theorem sum_Icc_apFiber_eq_sum_zmod (E : EllipticSurfaceFamily) (p : ℕ) [Fact p.Prime] :
    (∑ t ∈ Finset.Icc 1 p, (E.apFiber p (t : ZMod p) : ℝ)) =
      ∑ t : ZMod p, (E.apFiber p t : ℝ) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp.ne'⟩
  refine Finset.sum_bij (fun (t : ℕ) _ ↦ (t : ZMod p)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    (fun _ _ ↦ rfl)
  · intro a ha b hb hab
    rw [Finset.mem_Icc] at ha hb
    have hmod : a % p = b % p := by
      simpa only [ZMod.natCast_eq_natCast_iff'] using hab
    rcases eq_or_lt_of_le ha.2 with rfl | hap
    · rcases eq_or_lt_of_le hb.2 with rfl | hbp
      · rfl
      · rw [Nat.mod_self, Nat.mod_eq_of_lt hbp] at hmod
        omega
    · rcases eq_or_lt_of_le hb.2 with rfl | hbp
      · rw [Nat.mod_eq_of_lt hap, Nat.mod_self] at hmod
        omega
      · rw [Nat.mod_eq_of_lt hap, Nat.mod_eq_of_lt hbp] at hmod
        exact hmod
  · intro u _
    rcases eq_or_ne u.val 0 with hu0 | hune
    · refine ⟨p, Finset.mem_Icc.mpr ⟨hp, le_rfl⟩, ?_⟩
      have hu : u = 0 := (ZMod.val_eq_zero u).mp hu0
      simp [hu]
    · refine ⟨u.val, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hune, (ZMod.val_lt u).le⟩, ?_⟩
      exact ZMod.natCast_zmod_val u

/-- The Nagao prime-weighted sum $S(X, \mathcal{E}) = \frac{1}{X} \sum_{p \le X} -A_p(\mathcal{E})
\log p$. -/
noncomputable def nagaoSum (E : EllipticSurfaceFamily) (X : ℝ) : ℝ :=
  (1 / X) * ∑ p ∈ Nat.primesBelow (⌊X⌋₊ + 1),
    if hp : p.Prime then -(@avgAp E p ⟨hp⟩) * Real.log (p : ℝ) else 0

/-- Definitional unfolding of `EllipticSurfaceFamily.nagaoSum`. -/
theorem nagaoSum_def (E : EllipticSurfaceFamily) (X : ℝ) :
    E.nagaoSum X =
      (1 / X) * ∑ p ∈ Nat.primesBelow (⌊X⌋₊ + 1),
        if hp : p.Prime then -(@avgAp E p ⟨hp⟩) * Real.log (p : ℝ) else 0 := rfl

/-- The rationality criterion for a minimal Weierstrass surface $y^2 = x^3 + A(T)x + B(T)$
(Rosen–Silverman Remark 1.3.1): either (i) $0 < \max\{3\deg A, 2\deg B\} < 12$, or
(ii) $3\deg A = 2\deg B = 12$ and $\mathrm{ord}_{T=0}(T^{12}\Delta(T^{-1})) = 0$ (i.e., the
degree-$12$ coefficient of $\Delta(T)$ is nonzero). -/
def IsRationalCriteria (E : EllipticSurfaceFamily) : Prop :=
  (0 < max (3 * E.A.natDegree) (2 * E.B.natDegree) ∧
    max (3 * E.A.natDegree) (2 * E.B.natDegree) < 12) ∨
  (3 * E.A.natDegree = 12 ∧ 2 * E.B.natDegree = 12 ∧ E.discrPoly.coeff 12 ≠ 0)

end EllipticSurfaceFamily

/-! ### Quadratic families of elliptic curves -/

/-- A quadratic family of cubic curves
$y^2 = a_3(T)x^3 + a_2(T)x^2 + a_1(T)x + a_0(T)$ over $\mathbb{Q}$, where each
$a_i(T) \in \mathbb{Z}[T]$ has degree at most $2$. -/
@[ext]
structure QuadraticCubicFamily where
  /-- Leading cubic coefficient $a_3(T) \in \mathbb{Z}[T]$. -/
  a₃ : ℤ[X]
  /-- Quadratic coefficient $a_2(T) \in \mathbb{Z}[T]$. -/
  a₂ : ℤ[X]
  /-- Linear coefficient $a_1(T) \in \mathbb{Z}[T]$. -/
  a₁ : ℤ[X]
  /-- Constant coefficient $a_0(T) \in \mathbb{Z}[T]$. -/
  a₀ : ℤ[X]
  /-- Degree bound $\deg a_3 \le 2$. -/
  deg_a₃ : a₃.natDegree ≤ 2
  /-- Degree bound $\deg a_2 \le 2$. -/
  deg_a₂ : a₂.natDegree ≤ 2
  /-- Degree bound $\deg a_1 \le 2$. -/
  deg_a₁ : a₁.natDegree ≤ 2
  /-- Degree bound $\deg a_0 \le 2$. -/
  deg_a₀ : a₀.natDegree ≤ 2

namespace QuadraticCubicFamily

/-- Rational short Weierstrass coefficient $A_{\mathrm{short}}(T) = a_1(T)a_3(T) - a_2(T)^2/3 \in
\mathbb{Q}[T]$ obtained via $(x, y) \mapsto (x/a_3(T) - a_2(T)/3, y/a_3(T))$. -/
noncomputable def shortA (Q : QuadraticCubicFamily) : ℚ[X] :=
  let f₃ := Q.a₃.map (Int.castRingHom ℚ)
  let f₂ := Q.a₂.map (Int.castRingHom ℚ)
  let f₁ := Q.a₁.map (Int.castRingHom ℚ)
  f₁ * f₃ - C (1 / 3 : ℚ) * f₂ ^ 2

/-- Definitional unfolding of `QuadraticCubicFamily.shortA`. -/
theorem shortA_def (Q : QuadraticCubicFamily) :
    Q.shortA = Q.a₁.map (Int.castRingHom ℚ) * Q.a₃.map (Int.castRingHom ℚ) -
      C (1 / 3 : ℚ) * (Q.a₂.map (Int.castRingHom ℚ)) ^ 2 := rfl

/-- Rational short Weierstrass coefficient
$B_{\mathrm{short}}(T) = a_0(T)a_3(T)^2 - a_1(T)a_2(T)a_3(T)/3 + 2a_2(T)^3/27 \in \mathbb{Q}[T]$. -/
noncomputable def shortB (Q : QuadraticCubicFamily) : ℚ[X] :=
  let f₃ := Q.a₃.map (Int.castRingHom ℚ)
  let f₂ := Q.a₂.map (Int.castRingHom ℚ)
  let f₁ := Q.a₁.map (Int.castRingHom ℚ)
  let f₀ := Q.a₀.map (Int.castRingHom ℚ)
  f₀ * f₃ ^ 2 - C (1 / 3 : ℚ) * f₁ * f₂ * f₃ + C (2 / 27 : ℚ) * f₂ ^ 3

/-- Definitional unfolding of `QuadraticCubicFamily.shortB`. -/
theorem shortB_def (Q : QuadraticCubicFamily) :
    Q.shortB = Q.a₀.map (Int.castRingHom ℚ) * (Q.a₃.map (Int.castRingHom ℚ)) ^ 2 -
      C (1 / 3 : ℚ) * Q.a₁.map (Int.castRingHom ℚ) * Q.a₂.map (Int.castRingHom ℚ) *
        Q.a₃.map (Int.castRingHom ℚ) +
      C (2 / 27 : ℚ) * (Q.a₂.map (Int.castRingHom ℚ)) ^ 3 := rfl

/-- Cleared-denominator integral short Weierstrass polynomial
$A_{\mathrm{int}}(T) = 27(3a_1(T)a_3(T) - a_2(T)^2) = 81 A_{\mathrm{short}}(T) \in
\mathbb{Z}[T]$. -/
noncomputable def intShortA (Q : QuadraticCubicFamily) : ℤ[X] :=
  27 * (3 * Q.a₁ * Q.a₃ - Q.a₂ ^ 2)

/-- Definitional unfolding of `QuadraticCubicFamily.intShortA`. -/
theorem intShortA_def (Q : QuadraticCubicFamily) :
    Q.intShortA = 27 * (3 * Q.a₁ * Q.a₃ - Q.a₂ ^ 2) := rfl

/-- Cleared-denominator integral short Weierstrass polynomial
$B_{\mathrm{int}}(T) = 27(27a_0(T)a_3(T)^2 - 9a_1(T)a_2(T)a_3(T) + 2a_2(T)^3) =
729 B_{\mathrm{short}}(T) \in \mathbb{Z}[T]$. -/
noncomputable def intShortB (Q : QuadraticCubicFamily) : ℤ[X] :=
  27 * (27 * Q.a₀ * Q.a₃ ^ 2 - 9 * Q.a₁ * Q.a₂ * Q.a₃ + 2 * Q.a₂ ^ 3)

/-- Definitional unfolding of `QuadraticCubicFamily.intShortB`. -/
theorem intShortB_def (Q : QuadraticCubicFamily) :
    Q.intShortB = 27 * (27 * Q.a₀ * Q.a₃ ^ 2 - 9 * Q.a₁ * Q.a₂ * Q.a₃ + 2 * Q.a₂ ^ 3) := rfl

/-- The discriminant polynomial $\Delta(T) \in \mathbb{Z}[T]$ of the family:
$a_3(T)^2[-a_1(T)^2a_2(T)^2 + 4a_1(T)^3a_3(T) - 18a_0(T)a_1(T)a_2(T)a_3(T) +
a_0(T)(4a_2(T)^3 + 27a_0(T)a_3(T)^2)]$. -/
noncomputable def cubicDiscrPoly (Q : QuadraticCubicFamily) : ℤ[X] :=
  Q.a₃ ^ 2 * (-Q.a₁ ^ 2 * Q.a₂ ^ 2 + 4 * Q.a₁ ^ 3 * Q.a₃ -
    18 * Q.a₀ * Q.a₁ * Q.a₂ * Q.a₃ + Q.a₀ * (4 * Q.a₂ ^ 3 + 27 * Q.a₀ * Q.a₃ ^ 2))

/-- Definitional unfolding of `QuadraticCubicFamily.cubicDiscrPoly`. -/
theorem cubicDiscrPoly_def (Q : QuadraticCubicFamily) :
    Q.cubicDiscrPoly = Q.a₃ ^ 2 * (-Q.a₁ ^ 2 * Q.a₂ ^ 2 + 4 * Q.a₁ ^ 3 * Q.a₃ -
      18 * Q.a₀ * Q.a₁ * Q.a₂ * Q.a₃ + Q.a₀ * (4 * Q.a₂ ^ 3 + 27 * Q.a₀ * Q.a₃ ^ 2)) := rfl

/-- Algebraic identity for the short Weierstrass discriminant:
$4A_{\mathrm{short}}(T)^3 + 27B_{\mathrm{short}}(T)^2 = \Delta(T)$ in $\mathbb{Q}[T]$. -/
theorem four_shortA_cubed_add_twentySeven_shortB_sq (Q : QuadraticCubicFamily) :
    4 * Q.shortA ^ 3 + 27 * Q.shortB ^ 2 = Q.cubicDiscrPoly.map (Int.castRingHom ℚ) := by
  apply Polynomial.funext
  intro t
  simp only [shortA, shortB, cubicDiscrPoly, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_ofNat,
    Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_neg, Polynomial.eval₂_pow, Polynomial.eval₂_ofNat]
  ring

/-- Cleared-denominator discriminant identity:
$4 A_{\mathrm{int}}(T)^3 + 27 B_{\mathrm{int}}(T)^2 = 531441 \cdot \Delta(T)$ in $\mathbb{Z}[T]$. -/
theorem four_mul_intShortA_cubed_add_twentySeven_mul_intShortB_sq (Q : QuadraticCubicFamily) :
    4 * Q.intShortA ^ 3 + 27 * Q.intShortB ^ 2 = 531441 * Q.cubicDiscrPoly := by
  simp only [intShortA, intShortB, cubicDiscrPoly]
  ring

/-- The coefficient $a_i$ of $T^2$ in $a_i(T)$, determining the fiber at infinity
$\mathcal{E}_\infty$. -/
def topCoeff (p : ℤ[X]) : ℤ := p.coeff 2

/-- Definitional simplification of `QuadraticCubicFamily.topCoeff`. -/
@[simp]
theorem topCoeff_eq (p : ℤ[X]) : topCoeff p = p.coeff 2 := rfl

/-- The discriminant $\Delta_\infty \in \mathbb{Z}$ of the fiber at infinity
$\mathcal{E}_\infty$. -/
def discrAtInfinity (Q : QuadraticCubicFamily) : ℤ :=
  let c₃ := Q.a₃.coeff 2
  let c₂ := Q.a₂.coeff 2
  let c₁ := Q.a₁.coeff 2
  let c₀ := Q.a₀.coeff 2
  c₃ ^ 2 * (-c₁ ^ 2 * c₂ ^ 2 + 4 * c₁ ^ 3 * c₃ - 18 * c₀ * c₁ * c₂ * c₃ +
    c₀ * (4 * c₂ ^ 3 + 27 * c₀ * c₃ ^ 2))

/-- Definitional unfolding of `QuadraticCubicFamily.discrAtInfinity`. -/
theorem discrAtInfinity_def (Q : QuadraticCubicFamily) :
    Q.discrAtInfinity =
      (Q.a₃.coeff 2) ^ 2 * (-(Q.a₁.coeff 2) ^ 2 * (Q.a₂.coeff 2) ^ 2 +
        4 * (Q.a₁.coeff 2) ^ 3 * (Q.a₃.coeff 2) -
        18 * (Q.a₀.coeff 2) * (Q.a₁.coeff 2) * (Q.a₂.coeff 2) * (Q.a₃.coeff 2) +
        (Q.a₀.coeff 2) * (4 * (Q.a₂.coeff 2) ^ 3 +
          27 * (Q.a₀.coeff 2) * (Q.a₃.coeff 2) ^ 2)) := rfl

/-- The fiber at infinity $\mathcal{E}_\infty : y^2 = x^3 + (a_1 a_3 - a_2^2/3)x +
(a_0 a_3^2 - a_1 a_2 a_3/3 + 2a_2^3/27)$ over $\mathbb{Q}$. -/
noncomputable def fiberAtInfinity (Q : QuadraticCubicFamily) : WeierstrassCurve ℚ :=
  let c₃ : ℚ := Q.a₃.coeff 2
  let c₂ : ℚ := Q.a₂.coeff 2
  let c₁ : ℚ := Q.a₁.coeff 2
  let c₀ : ℚ := Q.a₀.coeff 2
  WeierstrassCurve.shortCurve
    (c₁ * c₃ - c₂ ^ 2 / 3)
    (c₀ * c₃ ^ 2 - c₁ * c₂ * c₃ / 3 + 2 * c₂ ^ 3 / 27)

/-- The Weierstrass discriminant of $\mathcal{E}_\infty$ equals $-16 \Delta_\infty$. -/
@[simp]
theorem fiberAtInfinity_discr (Q : QuadraticCubicFamily) :
    Q.fiberAtInfinity.Δ = -16 * (Q.discrAtInfinity : ℚ) := by
  simp only [fiberAtInfinity, discrAtInfinity, WeierstrassCurve.Δ_of_isShortNF,
    WeierstrassCurve.shortCurve_a₄, WeierstrassCurve.shortCurve_a₆, Int.cast_mul,
    Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_pow, Int.cast_ofNat]
  ring

/-- $\mathcal{E}_\infty$ is an elliptic curve over $\mathbb{Q}$ if and only if
$\Delta_\infty \ne 0$. -/
@[simp]
theorem isElliptic_fiberAtInfinity_iff (Q : QuadraticCubicFamily) :
    Q.fiberAtInfinity.IsElliptic ↔ Q.discrAtInfinity ≠ 0 := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, fiberAtInfinity_discr]
  norm_num

private lemma coeff_eq_zero_of_natDegree_le_two {p : ℤ[X]} (hp : p.natDegree ≤ 2) {n : ℕ}
    (hn : 2 < n) : p.coeff n = 0 :=
  p.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hn)

private lemma coeff_four_of_natDegree_le_two {p q : ℤ[X]} (hp : p.natDegree ≤ 2)
    (hq : q.natDegree ≤ 2) : (p * q).coeff 4 = p.coeff 2 * q.coeff 2 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hp3 : p.coeff 3 = 0 := coeff_eq_zero_of_natDegree_le_two hp (by omega)
  have hp4 : p.coeff 4 = 0 := coeff_eq_zero_of_natDegree_le_two hp (by omega)
  have hq3 : q.coeff 3 = 0 := coeff_eq_zero_of_natDegree_le_two hq (by omega)
  have hq4 : q.coeff 4 = 0 := coeff_eq_zero_of_natDegree_le_two hq (by omega)
  simp [hp3, hp4, hq3, hq4]

private lemma coeff_gt_four_of_natDegree_le_two {p q : ℤ[X]} (hp : p.natDegree ≤ 2)
    (hq : q.natDegree ≤ 2) {n : ℕ} (hn : 4 < n) : (p * q).coeff n = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  exact lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp hq)) hn

private lemma coeff_eight_of_natDegree_le_four {p q : ℤ[X]} (hp : p.natDegree ≤ 4)
    (hq : q.natDegree ≤ 4) : (p * q).coeff 8 = p.coeff 4 * q.coeff 4 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hp5 : p.coeff 5 = 0 := p.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega))
  have hp6 : p.coeff 6 = 0 := p.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega))
  have hp7 : p.coeff 7 = 0 := p.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega))
  have hp8 : p.coeff 8 = 0 := p.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega))
  have hq5 : q.coeff 5 = 0 := q.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq (by omega))
  have hq6 : q.coeff 6 = 0 := q.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq (by omega))
  have hq7 : q.coeff 7 = 0 := q.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq (by omega))
  have hq8 : q.coeff 8 = 0 := q.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq (by omega))
  simp [hp5, hp6, hp7, hp8, hq5, hq6, hq7, hq8]

private lemma coeff_twelve_of_natDegree_le_four_eight {p q : ℤ[X]} (hp : p.natDegree ≤ 4)
    (hq : q.natDegree ≤ 8) : (p * q).coeff 12 = p.coeff 4 * q.coeff 8 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hp5 : p.coeff 5 = 0 := p.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega))
  have hp6 : p.coeff 6 = 0 := p.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega))
  have hp7 : p.coeff 7 = 0 := p.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega))
  have hp8 : p.coeff 8 = 0 := p.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega))
  have hp9 : p.coeff 9 = 0 := p.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega))
  have hp10 : p.coeff 10 = 0 := p.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega))
  have hp11 : p.coeff 11 = 0 := p.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega))
  have hp12 : p.coeff 12 = 0 := p.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega))
  have hq9 : q.coeff 9 = 0 := q.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq (by omega))
  have hq10 : q.coeff 10 = 0 := q.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq (by omega))
  have hq11 : q.coeff 11 = 0 := q.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq (by omega))
  have hq12 : q.coeff 12 = 0 := q.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq (by omega))
  simp [hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hq9, hq10, hq11, hq12]

private lemma natDegree_pow_three_le_six {p : ℤ[X]} (hp : p.natDegree ≤ 2) :
    (p ^ 3).natDegree ≤ 6 := by
  have hp2 : (p ^ 2).natDegree ≤ 4 := by
    rw [sq]; exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp hp)
  rw [pow_succ']
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp hp2)

/-- The degree-$12$ coefficient of $\Delta(T)$ equals $\Delta_\infty$. -/
theorem cubicDiscrPoly_coeff_twelve (Q : QuadraticCubicFamily) :
    Q.cubicDiscrPoly.coeff 12 = Q.discrAtInfinity := by
  have hd32 : (Q.a₃ ^ 2).natDegree ≤ 4 := by
    rw [sq]; exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add Q.deg_a₃ Q.deg_a₃)
  have hd12 : (Q.a₁ ^ 2).natDegree ≤ 4 := by
    rw [sq]; exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add Q.deg_a₁ Q.deg_a₁)
  have hd22 : (Q.a₂ ^ 2).natDegree ≤ 4 := by
    rw [sq]; exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add Q.deg_a₂ Q.deg_a₂)
  have hd13 : (Q.a₁ ^ 3).natDegree ≤ 6 := natDegree_pow_three_le_six Q.deg_a₁
  have hd23 : (Q.a₂ ^ 3).natDegree ≤ 6 := natDegree_pow_three_le_six Q.deg_a₂
  have hd_inner1 : (-Q.a₁ ^ 2 * Q.a₂ ^ 2).natDegree ≤ 8 := by
    rw [neg_mul, Polynomial.natDegree_neg]
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hd12 hd22)
  have hd_inner2 : (4 * Q.a₁ ^ 3 * Q.a₃).natDegree ≤ 8 := by
    have := Q.deg_a₁
    refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ Q.deg_a₃)
    exact Polynomial.natDegree_mul_le.trans (by simp; omega)
  have hd_inner3 : (18 * Q.a₀ * Q.a₁ * Q.a₂ * Q.a₃).natDegree ≤ 8 := by
    have h1 : (18 * Q.a₀).natDegree ≤ 2 :=
      Polynomial.natDegree_mul_le.trans (by simp [Q.deg_a₀])
    have h2 : (18 * Q.a₀ * Q.a₁).natDegree ≤ 4 :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add h1 Q.deg_a₁)
    have h3 : (18 * Q.a₀ * Q.a₁ * Q.a₂).natDegree ≤ 6 :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add h2 Q.deg_a₂)
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add h3 Q.deg_a₃)
  have hd_inner4 : (Q.a₀ * (4 * Q.a₂ ^ 3 + 27 * Q.a₀ * Q.a₃ ^ 2)).natDegree ≤ 8 := by
    have := Q.deg_a₂
    have h4a : (4 * Q.a₂ ^ 3).natDegree ≤ 6 :=
      Polynomial.natDegree_mul_le.trans (by simp; omega)
    have h4b1 : (27 * Q.a₀).natDegree ≤ 2 :=
      Polynomial.natDegree_mul_le.trans (by simp [Q.deg_a₀])
    have h4b : (27 * Q.a₀ * Q.a₃ ^ 2).natDegree ≤ 6 :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add h4b1 hd32)
    have h4sum : (4 * Q.a₂ ^ 3 + 27 * Q.a₀ * Q.a₃ ^ 2).natDegree ≤ 6 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le h4a h4b)
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add Q.deg_a₀ h4sum)
  have hd_inner : (-Q.a₁ ^ 2 * Q.a₂ ^ 2 + 4 * Q.a₁ ^ 3 * Q.a₃ -
      18 * Q.a₀ * Q.a₁ * Q.a₂ * Q.a₃ +
      Q.a₀ * (4 * Q.a₂ ^ 3 + 27 * Q.a₀ * Q.a₃ ^ 2)).natDegree ≤ 8 := by
    have s1 := (Polynomial.natDegree_add_le _ _).trans (max_le hd_inner1 hd_inner2)
    have s2 := (Polynomial.natDegree_sub_le _ _).trans (max_le s1 hd_inner3)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le s2 hd_inner4)
  rw [cubicDiscrPoly, coeff_twelve_of_natDegree_le_four_eight hd32 hd_inner]
  have hc32 : (Q.a₃ ^ 2).coeff 4 = Q.a₃.coeff 2 ^ 2 := by
    rw [sq, coeff_four_of_natDegree_le_two Q.deg_a₃ Q.deg_a₃, sq]
  have hc12 : (Q.a₁ ^ 2).coeff 4 = Q.a₁.coeff 2 ^ 2 := by
    rw [sq, coeff_four_of_natDegree_le_two Q.deg_a₁ Q.deg_a₁, sq]
  have hc22 : (Q.a₂ ^ 2).coeff 4 = Q.a₂.coeff 2 ^ 2 := by
    rw [sq, coeff_four_of_natDegree_le_two Q.deg_a₂ Q.deg_a₂, sq]
  have hc_t1 : (-Q.a₁ ^ 2 * Q.a₂ ^ 2).coeff 8 = -(Q.a₁.coeff 2 ^ 2 * Q.a₂.coeff 2 ^ 2) := by
    rw [neg_mul, Polynomial.coeff_neg, coeff_eight_of_natDegree_le_four hd12 hd22, hc12, hc22]
  have hc_t2 : (4 * Q.a₁ ^ 3 * Q.a₃).coeff 8 = 4 * Q.a₁.coeff 2 ^ 3 * Q.a₃.coeff 2 := by
    have := Q.deg_a₁
    have h4a13 : (4 * Q.a₁ ^ 3).natDegree ≤ 6 :=
      Polynomial.natDegree_mul_le.trans (by simp; omega)
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have h_gt6 : ∀ k > 6, (4 * Q.a₁ ^ 3).coeff k = 0 := fun k hk ↦
      (4 * Q.a₁ ^ 3).coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h4a13 hk)
    have h_gt2 : ∀ k > 2, Q.a₃.coeff k = 0 := fun k hk ↦
      coeff_eq_zero_of_natDegree_le_two Q.deg_a₃ hk
    simp only [h_gt6 7 (by omega), h_gt6 8 (by omega), h_gt2 3 (by omega), h_gt2 4 (by omega),
      h_gt2 5 (by omega), h_gt2 6 (by omega), h_gt2 7 (by omega), h_gt2 8 (by omega),
      zero_mul, mul_zero, add_zero, zero_add]
    have h6 : (4 * Q.a₁ ^ 3).coeff 6 = 4 * Q.a₁.coeff 2 ^ 3 := by
      rw [show (4 : ℤ[X]) = C 4 from rfl, Polynomial.coeff_C_mul, pow_succ', sq,
        Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have ha1_gt2 : ∀ k > 2, Q.a₁.coeff k = 0 := fun k hk ↦
        coeff_eq_zero_of_natDegree_le_two Q.deg_a₁ hk
      have ha12_gt4 : ∀ k > 4, (Q.a₁ * Q.a₁).coeff k = 0 := fun k hk ↦
        coeff_gt_four_of_natDegree_le_two Q.deg_a₁ Q.deg_a₁ hk
      simp only [ha1_gt2 3 (by omega), ha1_gt2 4 (by omega), ha1_gt2 5 (by omega),
        ha1_gt2 6 (by omega), ha12_gt4 5 (by omega), ha12_gt4 6 (by omega),
        zero_mul, mul_zero, add_zero, zero_add]
      rw [coeff_four_of_natDegree_le_two Q.deg_a₁ Q.deg_a₁]
      ring
    rw [h6]
  have hc_t3 : (18 * Q.a₀ * Q.a₁ * Q.a₂ * Q.a₃).coeff 8 =
      18 * Q.a₀.coeff 2 * Q.a₁.coeff 2 * Q.a₂.coeff 2 * Q.a₃.coeff 2 := by
    have h18a0 : 18 * Q.a₀ = C 18 * Q.a₀ := rfl
    have h12' : (C 18 * Q.a₀ * Q.a₁).natDegree ≤ 4 := by
      refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ Q.deg_a₁)
      exact Polynomial.natDegree_mul_le.trans (by simp [Q.deg_a₀])
    have h23' : (Q.a₂ * Q.a₃).natDegree ≤ 4 :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add Q.deg_a₂ Q.deg_a₃)
    rw [h18a0, mul_assoc (C 18 * Q.a₀ * Q.a₁) Q.a₂ Q.a₃,
      coeff_eight_of_natDegree_le_four h12' h23',
      coeff_four_of_natDegree_le_two
        (Polynomial.natDegree_mul_le.trans (by simp [Q.deg_a₀])) Q.deg_a₁,
      coeff_four_of_natDegree_le_two Q.deg_a₂ Q.deg_a₃, Polynomial.coeff_C_mul]
    ring
  have hc_t4 : (Q.a₀ * (4 * Q.a₂ ^ 3 + 27 * Q.a₀ * Q.a₃ ^ 2)).coeff 8 =
      Q.a₀.coeff 2 * (4 * Q.a₂.coeff 2 ^ 3 + 27 * Q.a₀.coeff 2 * Q.a₃.coeff 2 ^ 2) := by
    have := Q.deg_a₂
    have h4a23 : (4 * Q.a₂ ^ 3).natDegree ≤ 6 :=
      Polynomial.natDegree_mul_le.trans (by simp; omega)
    have h27a0 : (27 * Q.a₀).natDegree ≤ 2 :=
      Polynomial.natDegree_mul_le.trans (by simp [Q.deg_a₀])
    have h27a032 : (27 * Q.a₀ * Q.a₃ ^ 2).natDegree ≤ 6 :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add h27a0 hd32)
    have hsum6 : (4 * Q.a₂ ^ 3 + 27 * Q.a₀ * Q.a₃ ^ 2).natDegree ≤ 6 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le h4a23 h27a032)
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have ha0_gt2 : ∀ k > 2, Q.a₀.coeff k = 0 := fun k hk ↦
      coeff_eq_zero_of_natDegree_le_two Q.deg_a₀ hk
    have hsum_gt6 : ∀ k > 6, (4 * Q.a₂ ^ 3 + 27 * Q.a₀ * Q.a₃ ^ 2).coeff k = 0 := fun k hk ↦
      (4 * Q.a₂ ^ 3 + 27 * Q.a₀ * Q.a₃ ^ 2).coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hsum6 hk)
    simp only [ha0_gt2 3 (by omega), ha0_gt2 4 (by omega), ha0_gt2 5 (by omega),
      ha0_gt2 6 (by omega), ha0_gt2 7 (by omega), ha0_gt2 8 (by omega),
      hsum_gt6 7 (by omega), hsum_gt6 8 (by omega), zero_mul, mul_zero, add_zero, zero_add]
    have h6a : (4 * Q.a₂ ^ 3).coeff 6 = 4 * Q.a₂.coeff 2 ^ 3 := by
      rw [show (4 : ℤ[X]) = C 4 from rfl, Polynomial.coeff_C_mul, pow_succ', sq,
        Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have ha2_gt2 : ∀ k > 2, Q.a₂.coeff k = 0 := fun k hk ↦
        coeff_eq_zero_of_natDegree_le_two Q.deg_a₂ hk
      have ha22_gt4 : ∀ k > 4, (Q.a₂ * Q.a₂).coeff k = 0 := fun k hk ↦
        coeff_gt_four_of_natDegree_le_two Q.deg_a₂ Q.deg_a₂ hk
      simp only [ha2_gt2 3 (by omega), ha2_gt2 4 (by omega), ha2_gt2 5 (by omega),
        ha2_gt2 6 (by omega), ha22_gt4 5 (by omega), ha22_gt4 6 (by omega),
        zero_mul, mul_zero, add_zero, zero_add]
      rw [coeff_four_of_natDegree_le_two Q.deg_a₂ Q.deg_a₂]
      ring
    have h6b : (27 * Q.a₀ * Q.a₃ ^ 2).coeff 6 = 27 * Q.a₀.coeff 2 * Q.a₃.coeff 2 ^ 2 := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have h27a0_gt2 : ∀ k > 2, (27 * Q.a₀).coeff k = 0 := fun k hk ↦
        (27 * Q.a₀).coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h27a0 hk)
      have ha32_gt4 : ∀ k > 4, (Q.a₃ ^ 2).coeff k = 0 := fun k hk ↦
        (Q.a₃ ^ 2).coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd32 hk)
      simp only [h27a0_gt2 3 (by omega), h27a0_gt2 4 (by omega), h27a0_gt2 5 (by omega),
        h27a0_gt2 6 (by omega), ha32_gt4 5 (by omega), ha32_gt4 6 (by omega),
        zero_mul, mul_zero, add_zero, zero_add]
      rw [show (27 : ℤ[X]) = C 27 from rfl, Polynomial.coeff_C_mul, hc32]
    rw [Polynomial.coeff_add, h6a, h6b]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, hc32, hc_t1, hc_t2, hc_t3, hc_t4,
    discrAtInfinity]
  ring

/-- The degree of $\Delta(T)$ is at most $12$. -/
theorem natDegree_cubicDiscrPoly_le_twelve (Q : QuadraticCubicFamily) :
    Q.cubicDiscrPoly.natDegree ≤ 12 := by
  have hd32 : (Q.a₃ ^ 2).natDegree ≤ 4 := by
    rw [sq]; exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add Q.deg_a₃ Q.deg_a₃)
  have hd12 : (Q.a₁ ^ 2).natDegree ≤ 4 := by
    rw [sq]; exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add Q.deg_a₁ Q.deg_a₁)
  have hd22 : (Q.a₂ ^ 2).natDegree ≤ 4 := by
    rw [sq]; exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add Q.deg_a₂ Q.deg_a₂)
  have hd_inner1 : (-Q.a₁ ^ 2 * Q.a₂ ^ 2).natDegree ≤ 8 := by
    rw [neg_mul, Polynomial.natDegree_neg]
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hd12 hd22)
  have hd_inner2 : (4 * Q.a₁ ^ 3 * Q.a₃).natDegree ≤ 8 := by
    have := Q.deg_a₁
    refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ Q.deg_a₃)
    exact Polynomial.natDegree_mul_le.trans (by simp; omega)
  have hd_inner3 : (18 * Q.a₀ * Q.a₁ * Q.a₂ * Q.a₃).natDegree ≤ 8 := by
    have h1 : (18 * Q.a₀).natDegree ≤ 2 :=
      Polynomial.natDegree_mul_le.trans (by simp [Q.deg_a₀])
    have h2 : (18 * Q.a₀ * Q.a₁).natDegree ≤ 4 :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add h1 Q.deg_a₁)
    have h3 : (18 * Q.a₀ * Q.a₁ * Q.a₂).natDegree ≤ 6 :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add h2 Q.deg_a₂)
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add h3 Q.deg_a₃)
  have hd_inner4 : (Q.a₀ * (4 * Q.a₂ ^ 3 + 27 * Q.a₀ * Q.a₃ ^ 2)).natDegree ≤ 8 := by
    have := Q.deg_a₂
    have h4a : (4 * Q.a₂ ^ 3).natDegree ≤ 6 :=
      Polynomial.natDegree_mul_le.trans (by simp; omega)
    have h4b1 : (27 * Q.a₀).natDegree ≤ 2 :=
      Polynomial.natDegree_mul_le.trans (by simp [Q.deg_a₀])
    have h4b : (27 * Q.a₀ * Q.a₃ ^ 2).natDegree ≤ 6 :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add h4b1 hd32)
    have h4sum : (4 * Q.a₂ ^ 3 + 27 * Q.a₀ * Q.a₃ ^ 2).natDegree ≤ 6 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le h4a h4b)
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add Q.deg_a₀ h4sum)
  have hd_inner : (-Q.a₁ ^ 2 * Q.a₂ ^ 2 + 4 * Q.a₁ ^ 3 * Q.a₃ -
      18 * Q.a₀ * Q.a₁ * Q.a₂ * Q.a₃ +
      Q.a₀ * (4 * Q.a₂ ^ 3 + 27 * Q.a₀ * Q.a₃ ^ 2)).natDegree ≤ 8 := by
    have s1 := (Polynomial.natDegree_add_le _ _).trans (max_le hd_inner1 hd_inner2)
    have s2 := (Polynomial.natDegree_sub_le _ _).trans (max_le s1 hd_inner3)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le s2 hd_inner4)
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hd32 hd_inner)

/-- Rationality criterion at infinity: if $\mathcal{E}_\infty$ is an elliptic curve over
$\mathbb{Q}$, then $a_3$ has nonzero $T^2$-coefficient, $\deg \Delta(T) = 12$, and the degree-$12$
coefficient $\Delta_\infty$ of $\Delta(T)$ is nonzero (so
$\mathrm{ord}_{T=0}(T^{12}\Delta(T^{-1})) = 0$). -/
theorem rationality_criterion_at_infinity (Q : QuadraticCubicFamily)
    (hinf : Q.fiberAtInfinity.IsElliptic) :
    Q.a₃.coeff 2 ≠ 0 ∧ Q.cubicDiscrPoly.natDegree = 12 ∧ Q.cubicDiscrPoly.coeff 12 ≠ 0 := by
  have hΔ : Q.discrAtInfinity ≠ 0 := (isElliptic_fiberAtInfinity_iff Q).mp hinf
  have ha3 : Q.a₃.coeff 2 ≠ 0 := by
    intro h0
    apply hΔ
    simp [discrAtInfinity, h0]
  have hc12 : Q.cubicDiscrPoly.coeff 12 ≠ 0 := by
    rw [cubicDiscrPoly_coeff_twelve]
    exact hΔ
  have hdeg12 : Q.cubicDiscrPoly.natDegree = 12 :=
    le_antisymm (natDegree_cubicDiscrPoly_le_twelve Q)
      (Polynomial.le_natDegree_of_ne_zero hc12)
  exact ⟨ha3, hdeg12, hc12⟩

/-- Convert a `QuadraticCubicFamily` with $\Delta(T) \ne 0$ to its cleared-denominator integral
short Weierstrass `EllipticSurfaceFamily` $y^2 = x^3 + A_{\mathrm{int}}(T)x + B_{\mathrm{int}}(T)$.
-/
noncomputable def toEllipticSurfaceFamily (Q : QuadraticCubicFamily)
    (hΔ : Q.cubicDiscrPoly ≠ 0) : EllipticSurfaceFamily where
  A := Q.intShortA
  B := Q.intShortB
  discr_ne_zero := by
    rw [four_mul_intShortA_cubed_add_twentySeven_mul_intShortB_sq]
    exact mul_ne_zero (by norm_num) hΔ

/-- The $A$-coefficient of `toEllipticSurfaceFamily` is `intShortA`. -/
@[simp]
theorem toEllipticSurfaceFamily_A (Q : QuadraticCubicFamily) (hΔ : Q.cubicDiscrPoly ≠ 0) :
    (Q.toEllipticSurfaceFamily hΔ).A = Q.intShortA := rfl

/-- The $B$-coefficient of `toEllipticSurfaceFamily` is `intShortB`. -/
@[simp]
theorem toEllipticSurfaceFamily_B (Q : QuadraticCubicFamily) (hΔ : Q.cubicDiscrPoly ≠ 0) :
    (Q.toEllipticSurfaceFamily hΔ).B = Q.intShortB := rfl

/-- The discriminant polynomial of `toEllipticSurfaceFamily` is $531441 \cdot \Delta(T)$. -/
@[simp]
theorem toEllipticSurfaceFamily_discrPoly (Q : QuadraticCubicFamily) (hΔ : Q.cubicDiscrPoly ≠ 0) :
    (Q.toEllipticSurfaceFamily hΔ).discrPoly = 531441 * Q.cubicDiscrPoly := by
  rw [EllipticSurfaceFamily.discrPoly_def, toEllipticSurfaceFamily_A, toEllipticSurfaceFamily_B,
    four_mul_intShortA_cubed_add_twentySeven_mul_intShortB_sq]

/-- Transposed coefficient polynomial $A(x) = a_{3,2} x^3 + a_{2,2} x^2 + a_{1,2} x + a_{0,2} \in
\mathbb{Z}[x]$ (the coefficient of $T^2$ in $a_3(T)x^3 + a_2(T)x^2 + a_1(T)x + a_0(T)$). -/
noncomputable def dualA (Q : QuadraticCubicFamily) : ℤ[X] :=
  C (Q.a₃.coeff 2) * X ^ 3 + C (Q.a₂.coeff 2) * X ^ 2 + C (Q.a₁.coeff 2) * X + C (Q.a₀.coeff 2)

/-- Definitional unfolding of `QuadraticCubicFamily.dualA`. -/
theorem dualA_def (Q : QuadraticCubicFamily) :
    Q.dualA = C (Q.a₃.coeff 2) * X ^ 3 + C (Q.a₂.coeff 2) * X ^ 2 +
      C (Q.a₁.coeff 2) * X + C (Q.a₀.coeff 2) := rfl

/-- Transposed coefficient polynomial $B(x) = a_{3,1} x^3 + a_{2,1} x^2 + a_{1,1} x + a_{0,1} \in
\mathbb{Z}[x]$ (the coefficient of $T$ in $a_3(T)x^3 + a_2(T)x^2 + a_1(T)x + a_0(T)$). -/
noncomputable def dualB (Q : QuadraticCubicFamily) : ℤ[X] :=
  C (Q.a₃.coeff 1) * X ^ 3 + C (Q.a₂.coeff 1) * X ^ 2 + C (Q.a₁.coeff 1) * X + C (Q.a₀.coeff 1)

/-- Definitional unfolding of `QuadraticCubicFamily.dualB`. -/
theorem dualB_def (Q : QuadraticCubicFamily) :
    Q.dualB = C (Q.a₃.coeff 1) * X ^ 3 + C (Q.a₂.coeff 1) * X ^ 2 +
      C (Q.a₁.coeff 1) * X + C (Q.a₀.coeff 1) := rfl

/-- Transposed coefficient polynomial $C(x) = a_{3,0} x^3 + a_{2,0} x^2 + a_{1,0} x + a_{0,0} \in
\mathbb{Z}[x]$ (the constant term in $T$ of $a_3(T)x^3 + a_2(T)x^2 + a_1(T)x + a_0(T)$). -/
noncomputable def dualC (Q : QuadraticCubicFamily) : ℤ[X] :=
  C (Q.a₃.coeff 0) * X ^ 3 + C (Q.a₂.coeff 0) * X ^ 2 + C (Q.a₁.coeff 0) * X + C (Q.a₀.coeff 0)

/-- Definitional unfolding of `QuadraticCubicFamily.dualC`. -/
theorem dualC_def (Q : QuadraticCubicFamily) :
    Q.dualC = C (Q.a₃.coeff 0) * X ^ 3 + C (Q.a₂.coeff 0) * X ^ 2 +
      C (Q.a₁.coeff 0) * X + C (Q.a₀.coeff 0) := rfl

private lemma eval_of_natDegree_le_two {R : Type*} [CommRing R] (p : ℤ[X])
    (hp : p.natDegree ≤ 2) (t : R) :
    p.eval₂ (Int.castRingHom R) t =
      (p.coeff 2 : R) * t ^ 2 + (p.coeff 1 : R) * t + (p.coeff 0 : R) := by
  rw [Polynomial.eval₂_eq_sum_range' (f := Int.castRingHom R) (x := t) (p := p)
    (lt_of_le_of_lt hp (by omega : 2 < 3))]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Int.coe_castRingHom, pow_zero, mul_one, pow_one]
  ring

/-- Polynomial transposition identity over any commutative ring $R$:
$a_3(t)x^3 + a_2(t)x^2 + a_1(t)x + a_0(t) = A(x)t^2 + B(x)t + C(x)$. -/
theorem eval₂_cubic_eq_quad_in_T {R : Type*} [CommRing R] (Q : QuadraticCubicFamily) (x t : R) :
    Q.a₃.eval₂ (Int.castRingHom R) t * x ^ 3 +
      Q.a₂.eval₂ (Int.castRingHom R) t * x ^ 2 +
      Q.a₁.eval₂ (Int.castRingHom R) t * x +
      Q.a₀.eval₂ (Int.castRingHom R) t =
    Q.dualA.eval₂ (Int.castRingHom R) x * t ^ 2 +
      Q.dualB.eval₂ (Int.castRingHom R) x * t +
      Q.dualC.eval₂ (Int.castRingHom R) x := by
  rw [eval_of_natDegree_le_two Q.a₃ Q.deg_a₃ t, eval_of_natDegree_le_two Q.a₂ Q.deg_a₂ t,
    eval_of_natDegree_le_two Q.a₁ Q.deg_a₁ t, eval_of_natDegree_le_two Q.a₀ Q.deg_a₀ t]
  simp only [dualA, dualB, dualC, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_X_pow, Int.coe_castRingHom]
  ring

/-- Polynomial transposition identity over $\mathbb{Z}$:
$a_3(t)x^3 + a_2(t)x^2 + a_1(t)x + a_0(t) = A(x)t^2 + B(x)t + C(x)$. -/
theorem eval_cubic_eq_quad_in_T (Q : QuadraticCubicFamily) (x t : ℤ) :
    Q.a₃.eval t * x ^ 3 + Q.a₂.eval t * x ^ 2 + Q.a₁.eval t * x + Q.a₀.eval t =
      Q.dualA.eval x * t ^ 2 + Q.dualB.eval x * t + Q.dualC.eval x := by
  simpa using eval₂_cubic_eq_quad_in_T Q x t

/-- Degree of $A(x)$ is $3$ whenever $a_3$ has nonzero $T^2$-coefficient. -/
theorem natDegree_dualA_eq_three (Q : QuadraticCubicFamily) (ha3 : Q.a₃.coeff 2 ≠ 0) :
    Q.dualA.natDegree = 3 := by
  rw [dualA]
  compute_degree!

/-- Degree of $B(x)$ is at most $3$. -/
theorem natDegree_dualB_le_three (Q : QuadraticCubicFamily) : Q.dualB.natDegree ≤ 3 := by
  rw [dualB]
  compute_degree!

/-- Degree of $C(x)$ is at most $3$. -/
theorem natDegree_dualC_le_three (Q : QuadraticCubicFamily) : Q.dualC.natDegree ≤ 3 := by
  rw [dualC]
  compute_degree!

/-- The conic discriminant polynomial $D(x) = B(x)^2 - 4A(x)C(x) \in \mathbb{Z}[x]$. -/
noncomputable def conicDiscr (Q : QuadraticCubicFamily) : ℤ[X] :=
  Q.dualB ^ 2 - 4 * Q.dualA * Q.dualC

/-- Definitional unfolding of `QuadraticCubicFamily.conicDiscr`. -/
theorem conicDiscr_def (Q : QuadraticCubicFamily) :
    Q.conicDiscr = Q.dualB ^ 2 - 4 * Q.dualA * Q.dualC := rfl

/-- The conic discriminant $D(x) = B(x)^2 - 4A(x)C(x)$ has degree at most $6$. -/
theorem natDegree_conicDiscr_le_six (Q : QuadraticCubicFamily) : Q.conicDiscr.natDegree ≤ 6 := by
  have hB2 : (Q.dualB ^ 2).natDegree ≤ 6 := by
    rw [sq]; exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add Q.natDegree_dualB_le_three
      Q.natDegree_dualB_le_three)
  have hA : Q.dualA.natDegree ≤ 3 := by rw [dualA]; compute_degree!
  have h4AC : (4 * Q.dualA * Q.dualC).natDegree ≤ 6 :=
    Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (Polynomial.natDegree_mul_le.trans (by simp [hA])) Q.natDegree_dualC_le_three)
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le hB2 h4AC)

/-- A `QuadraticCubicFamily` defines a **quadratic elliptic surface** over $\mathbb{Q}$ if:
1. It is non-split (its $j$-invariant is non-constant: $A_{\mathrm{short}}(T)^3 \Delta(T_0) \ne
   A_{\mathrm{short}}(T_0)^3 \Delta(T)$ for some $T_0 \in \mathbb{Q}$),
2. $\deg a_3(T) = 2$ and $\deg a_i(T) \le 2$ for $i = 0, 1, 2$,
3. $a_3(T)$ is irreducible in $\mathbb{Q}[T]$, and
4. The fiber at infinity $\mathcal{E}_\infty$ is an elliptic curve over $\mathbb{Q}$. -/
structure IsQuadraticEllipticSurface (Q : QuadraticCubicFamily) : Prop where
  /-- Non-splitness: the $j$-invariant varies with $T$ (witnessed by two fibers whose $c_4^3 /
  \Delta$ ratios differ). -/
  non_split : ∃ t₁ t₂ : ℚ,
    Q.shortA.eval t₁ ^ 3 * (Q.cubicDiscrPoly.map (Int.castRingHom ℚ)).eval t₂ ≠
      Q.shortA.eval t₂ ^ 3 * (Q.cubicDiscrPoly.map (Int.castRingHom ℚ)).eval t₁
  /-- $\deg a_3(T) = 2$. -/
  deg_a₃_eq_two : Q.a₃.natDegree = 2
  /-- $a_3(T)$ is irreducible over $\mathbb{Q}$. -/
  irred_a₃ : Irreducible (Q.a₃.map (Int.castRingHom ℚ))
  /-- The fiber $\mathcal{E}_\infty$ at infinity is an elliptic curve. -/
  elliptic_at_infinity : Q.fiberAtInfinity.IsElliptic

/-! ### Non-vacuity witness -/

/-- Concrete quadratic elliptic surface $y^2 = (T^2 + 1)x^3 + T^2 x + (T^2 + 1)$ over
$\mathbb{Q}$. -/
noncomputable def unitShiftFamily : QuadraticCubicFamily where
  a₃ := X ^ 2 + 1
  a₂ := 0
  a₁ := X ^ 2
  a₀ := X ^ 2 + 1
  deg_a₃ := by compute_degree!
  deg_a₂ := by compute_degree!
  deg_a₁ := by compute_degree!
  deg_a₀ := by compute_degree!

/-- The $a_3$ polynomial of `unitShiftFamily` is $T^2 + 1$. -/
@[simp]
theorem unitShiftFamily_a₃ : unitShiftFamily.a₃ = X ^ 2 + 1 := rfl

/-- The $a_2$ polynomial of `unitShiftFamily` is $0$. -/
@[simp]
theorem unitShiftFamily_a₂ : unitShiftFamily.a₂ = 0 := rfl

/-- The $a_1$ polynomial of `unitShiftFamily` is $T^2$. -/
@[simp]
theorem unitShiftFamily_a₁ : unitShiftFamily.a₁ = X ^ 2 := rfl

/-- The $a_0$ polynomial of `unitShiftFamily` is $T^2 + 1$. -/
@[simp]
theorem unitShiftFamily_a₀ : unitShiftFamily.a₀ = X ^ 2 + 1 := rfl

/-- Verification that `unitShiftFamily` satisfies `IsQuadraticEllipticSurface`:
$a_3(T) = T^2 + 1$ is irreducible over $\mathbb{Q}$, $\Delta_\infty = 31 \ne 0$, and the
$j$-invariants at $t_1 = 0$ and $t_2 = 1$ are distinct. -/
theorem unitShiftFamily_isQuadraticEllipticSurface :
    unitShiftFamily.IsQuadraticEllipticSurface where
  non_split := by
    refine ⟨0, 1, ?_⟩
    simp only [unitShiftFamily, shortA, cubicDiscrPoly, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_zero, Polynomial.map_ofNat, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero, Polynomial.eval_ofNat]
    norm_num
  deg_a₃_eq_two := by
    simp only [unitShiftFamily]
    compute_degree!
  irred_a₃ := by
    have hmap : unitShiftFamily.a₃.map (Int.castRingHom ℚ) = X ^ 2 + 1 := by
      simp [unitShiftFamily]
    rw [hmap]
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (by rw [show (X ^ 2 + 1 : ℚ[X]).natDegree = 2 by compute_degree!]; decide) fun x hx ↦ ?_
    rw [Polynomial.IsRoot.def] at hx
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      at hx
    nlinarith [sq_nonneg x]
  elliptic_at_infinity := by
    rw [isElliptic_fiberAtInfinity_iff]
    simp only [discrAtInfinity, unitShiftFamily, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_zero]
    norm_num

/-- Non-vacuity witness showing that quadratic elliptic surfaces exist over $\mathbb{Q}$. -/
theorem exists_isQuadraticEllipticSurface :
    ∃ Q : QuadraticCubicFamily, Q.IsQuadraticEllipticSurface :=
  ⟨unitShiftFamily, unitShiftFamily_isQuadraticEllipticSurface⟩

end QuadraticCubicFamily

end Polynomial
