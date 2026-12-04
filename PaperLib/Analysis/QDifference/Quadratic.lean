module

public import PaperLib.Analysis.QDifference.GaugeTransform
public import Mathlib.Analysis.Convex.Hull

/-!
# Quadratic Three-Term $q$-Difference Equations, Newton Polygons, and Symmetries

Reusable theory of quadratic three-term linear $q$-difference equations
$$(\alpha_2 x^2 + \alpha_1 x + \alpha_0) f(q x) -
(\beta_2 x^2 + \beta_1 x + \beta_0) f(x) +
(\gamma_2 x^2 + \gamma_1 x + \gamma_0) f(x / q) = 0,$$
non-degenerate vs. degenerate $q$-Heun and hypergeometric-type classification, Newton supports
in $\{-1, 0, 1\} \times \{0, 1, 2\}$, Newton polygons as convex hulls in $\mathbb{R}^2$,
inversion symmetry $x \mapsto x^{-1}$, root-factor transfer via infinite $q$-Pochhammer
gauges, monomial-factor transfer via Jacobi $q$-theta gauges, and explicit rectangle and
hypergeometric strip hulls.

## Main declarations

* `QCalculus.IsQuadQShiftEqOn`, `QCalculus.isQuadQShiftEqOn_def`,
  `QCalculus.isQuadQShiftEqOn_iff`, `QCalculus.IsQuadQShiftEqOn.mono`,
  `QCalculus.IsQuadQShiftEqOn.congr`, `QCalculus.IsQuadQShiftEqOn.congr_coeffs`,
  `QCalculus.IsQuadQShiftEqOn.zero`, `QCalculus.IsQuadQShiftEqOn.add`,
  `QCalculus.IsQuadQShiftEqOn.neg`, `QCalculus.IsQuadQShiftEqOn.sub`,
  `QCalculus.IsQuadQShiftEqOn.smul`, `QCalculus.isQuadQShiftEqOn_const_mul_iff`,
  `QCalculus.IsQuadQShiftEqOn.invSubst`, `QCalculus.isQuadQShiftEqOn_invSubst_iff`.
* `QCalculus.IsNonDegenQHeun`, `QCalculus.isNonDegenQHeun_iff_ne_zero`,
  `QCalculus.IsDegenQHeun`, `QCalculus.isDegenQHeun_iff_not_nonDegen`,
  `QCalculus.IsHypergeomQDiff`.
* `QCalculus.quadCoeffAt`, `QCalculus.quadNewtonSupport`, `QCalculus.mem_quadNewtonSupport_iff`,
  `QCalculus.quadNewtonSupport_invSubst`, `QCalculus.quadNewtonPolygon`,
  `QCalculus.convex_quadNewtonPolygon`, `QCalculus.subset_quadNewtonPolygon`,
  `QCalculus.quadNewtonPolygon_eq_convexHull_of_subset`,
  `QCalculus.quadNewtonPolygon_eq_rectangle_of_isNonDegenQHeun`,
  `QCalculus.quadNewtonPolygon_subset_hypergeom_strip`, `QCalculus.quadNewtonPolygon_invSubst`.
* `QCalculus.isQuadQShiftEqOn_qPochhammerInf_gauge_iff`,
  `QCalculus.isQuadQShiftEqOn_qPochhammerInf_rev_gauge_iff`,
  `QCalculus.isQuadQShiftEqOn_thetaQ_gauge_iff`.
* `QCalculus.exists_isQuadQShiftEqOn_nonDegen_witness`,
  `QCalculus.not_isHypergeomQDiff_witness`.
-/

@[expose] public section

namespace QCalculus

/-! ### Quadratic Three-Term $q$-Difference Equations and Symmetries -/

section QuadraticQDiff

variable {K : Type*}

/-- Solution predicate for the quadratic three-term $q$-difference equation
$(\alpha_2 x^2 + \alpha_1 x + \alpha_0) f(q x) -
(\beta_2 x^2 + \beta_1 x + \beta_0) f(x) +
(\gamma_2 x^2 + \gamma_1 x + \gamma_0) f(x / q) = 0$ on $S \subseteq K$. -/
def IsQuadQShiftEqOn [CommRing K] [Div K]
    (α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q : K) (f : K → K) (S : Set K) : Prop :=
  IsQShiftEqOn (fun x ↦ γ₂ * x ^ 2 + γ₁ * x + γ₀)
    (fun x ↦ -(β₂ * x ^ 2 + β₁ * x + β₀))
    (fun x ↦ α₂ * x ^ 2 + α₁ * x + α₀) q f S

/-- Definitional unfolding of `QCalculus.IsQuadQShiftEqOn`. -/
theorem isQuadQShiftEqOn_def [CommRing K] [Div K]
    (α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q : K) (f : K → K) (S : Set K) :
    IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q f S =
      IsQShiftEqOn (fun x ↦ γ₂ * x ^ 2 + γ₁ * x + γ₀)
        (fun x ↦ -(β₂ * x ^ 2 + β₁ * x + β₀))
        (fun x ↦ α₂ * x ^ 2 + α₁ * x + α₀) q f S :=
  rfl

/-- Pointwise characterization of `QCalculus.IsQuadQShiftEqOn`. -/
@[simp, grind =]
theorem isQuadQShiftEqOn_iff [CommRing K] [Div K]
    (α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q : K) (f : K → K) (S : Set K) :
    IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q f S ↔
      ∀ x ∈ S,
        (α₂ * x ^ 2 + α₁ * x + α₀) * f (q * x) -
          (β₂ * x ^ 2 + β₁ * x + β₀) * f x +
          (γ₂ * x ^ 2 + γ₁ * x + γ₀) * f (x / q) = 0 := by
  rw [isQuadQShiftEqOn_def, isQShiftEqOn_iff]
  refine forall₂_congr fun x _ ↦ ?_
  constructor <;> intro h <;> linear_combination h

section CommRing

variable [CommRing K] [Div K]

/-- Domain monotonicity for `QCalculus.IsQuadQShiftEqOn`. -/
theorem IsQuadQShiftEqOn.mono {α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q : K}
    {f : K → K} {S T : Set K}
    (hf : IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q f T) (hST : S ⊆ T) :
    IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q f S :=
  IsQShiftEqOn.mono hf hST

/-- Congruence under pointwise equality of the solution function on shifted arguments. -/
theorem IsQuadQShiftEqOn.congr {α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q : K}
    {f₁ f₂ : K → K} {S : Set K}
    (hf : IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q f₁ S)
    (hm : ∀ x ∈ S, f₁ (x / q) = f₂ (x / q))
    (h0 : ∀ x ∈ S, f₁ x = f₂ x)
    (hp : ∀ x ∈ S, f₁ (q * x) = f₂ (q * x)) :
    IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q f₂ S :=
  IsQShiftEqOn.congr hf hm h0 hp

/-- Rewriting equal coefficient polynomials in `QCalculus.IsQuadQShiftEqOn`. -/
theorem IsQuadQShiftEqOn.congr_coeffs
    {α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ α₂' α₁' α₀' β₂' β₁' β₀' γ₂' γ₁' γ₀' q : K}
    {f : K → K} {S : Set K}
    (hα₂ : α₂ = α₂') (hα₁ : α₁ = α₁') (hα₀ : α₀ = α₀')
    (hβ₂ : β₂ = β₂') (hβ₁ : β₁ = β₁') (hβ₀ : β₀ = β₀')
    (hγ₂ : γ₂ = γ₂') (hγ₁ : γ₁ = γ₁') (hγ₀ : γ₀ = γ₀')
    (hf : IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q f S) :
    IsQuadQShiftEqOn α₂' α₁' α₀' β₂' β₁' β₀' γ₂' γ₁' γ₀' q f S := by
  subst hα₂ hα₁ hα₀ hβ₂ hβ₁ hβ₀ hγ₂ hγ₁ hγ₀
  exact hf

/-- The zero function solves any quadratic three-term $q$-difference equation. -/
theorem IsQuadQShiftEqOn.zero (α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q : K) (S : Set K) :
    IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q 0 S :=
  IsQShiftEqOn.zero _ _ _ q S

/-- Sum of two solutions to the same quadratic three-term $q$-difference equation. -/
theorem IsQuadQShiftEqOn.add {α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q : K}
    {f₁ f₂ : K → K} {S : Set K}
    (h₁ : IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q f₁ S)
    (h₂ : IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q f₂ S) :
    IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q (f₁ + f₂) S :=
  IsQShiftEqOn.add h₁ h₂

/-- Negation of a solution to a quadratic three-term $q$-difference equation. -/
theorem IsQuadQShiftEqOn.neg {α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q : K}
    {f : K → K} {S : Set K}
    (h : IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q f S) :
    IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q (-f) S :=
  IsQShiftEqOn.neg h

/-- Difference of two solutions to a quadratic three-term $q$-difference equation. -/
theorem IsQuadQShiftEqOn.sub {α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q : K}
    {f₁ f₂ : K → K} {S : Set K}
    (h₁ : IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q f₁ S)
    (h₂ : IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q f₂ S) :
    IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q (f₁ - f₂) S :=
  IsQShiftEqOn.sub h₁ h₂

/-- Scalar multiple of a solution to a quadratic three-term $q$-difference equation. -/
theorem IsQuadQShiftEqOn.smul {α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q : K}
    {f : K → K} {S : Set K}
    (h : IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q f S) (k : K) :
    IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q (k • f) S :=
  IsQShiftEqOn.smul h k

end CommRing

section Field

variable [Field K]

/-- Scaling all nine coefficients of a quadratic three-term $q$-difference equation by a
nonzero scalar $m \in K^\times$ preserves the solution set. -/
theorem isQuadQShiftEqOn_const_mul_iff
    {m α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q : K} (hm : m ≠ 0) {f : K → K} {S : Set K} :
    IsQuadQShiftEqOn (m * α₂) (m * α₁) (m * α₀) (m * β₂) (m * β₁) (m * β₀)
        (m * γ₂) (m * γ₁) (m * γ₀) q f S ↔
      IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q f S := by
  have hiff := isQShiftEqOn_mul_left_iff
    (a := fun x ↦ γ₂ * x ^ 2 + γ₁ * x + γ₀)
    (b := fun x ↦ -(β₂ * x ^ 2 + β₁ * x + β₀))
    (c := fun x ↦ α₂ * x ^ 2 + α₁ * x + α₀)
    (m := fun _ ↦ m) (q := q) (y := f) (S := S) (fun _ _ ↦ hm)
  have ha : (fun x ↦ m * (γ₂ * x ^ 2 + γ₁ * x + γ₀)) =
      fun x ↦ (m * γ₂) * x ^ 2 + (m * γ₁) * x + (m * γ₀) := by funext x; ring
  have hb : (fun x ↦ m * -(β₂ * x ^ 2 + β₁ * x + β₀)) =
      fun x ↦ -((m * β₂) * x ^ 2 + (m * β₁) * x + (m * β₀)) := by funext x; ring
  have hc : (fun x ↦ m * (α₂ * x ^ 2 + α₁ * x + α₀)) =
      fun x ↦ (m * α₂) * x ^ 2 + (m * α₁) * x + (m * α₀) := by funext x; ring
  rw [isQuadQShiftEqOn_def, isQuadQShiftEqOn_def, ← ha, ← hb, ← hc]
  exact hiff

/-- Inversion symmetry $x \mapsto x^{-1}$ for quadratic three-term $q$-difference equations:
swaps $\alpha \leftrightarrow \gamma$ and reverses $(c_2, c_1, c_0) \mapsto (c_0, c_1, c_2)$
in each polynomial. -/
theorem IsQuadQShiftEqOn.invSubst
    {α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q : K} (hq : q ≠ 0) {f : K → K} {S T : Set K}
    (hf : IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q f S)
    (hT : ∀ x ∈ T, x ≠ 0 ∧ x⁻¹ ∈ S) :
    IsQuadQShiftEqOn γ₀ γ₁ γ₂ β₀ β₁ β₂ α₀ α₁ α₂ q (fun x ↦ f x⁻¹) T := by
  have hinv := IsQShiftEqOn.invSubst hq hf hT
  rw [isQuadQShiftEqOn_def]
  intro x hx
  have hx0 : x ≠ 0 := (hT x hx).1
  have h1 : x ^ 2 * (α₂ * x⁻¹ ^ 2 + α₁ * x⁻¹ + α₀) = α₀ * x ^ 2 + α₁ * x + α₂ := by
    field_simp [hx0]; ring
  have h2 : x ^ 2 * -(β₂ * x⁻¹ ^ 2 + β₁ * x⁻¹ + β₀) = -(β₀ * x ^ 2 + β₁ * x + β₂) := by
    field_simp [hx0]; ring
  have h3 : x ^ 2 * (γ₂ * x⁻¹ ^ 2 + γ₁ * x⁻¹ + γ₀) = γ₀ * x ^ 2 + γ₁ * x + γ₂ := by
    field_simp [hx0]; ring
  have hx_eq := hinv x hx
  dsimp only at hx_eq ⊢
  rw [h1, h2, h3] at hx_eq
  exact hx_eq

/-- Bidirectional inversion equivalence $x \mapsto x^{-1}$ on a set $S \subseteq K^\times$
invariant under $x \mapsto x^{-1}$. -/
theorem isQuadQShiftEqOn_invSubst_iff
    {α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q : K} (hq : q ≠ 0) {f : K → K} {S : Set K}
    (hS : ∀ x ∈ S, x ≠ 0 ∧ x⁻¹ ∈ S) :
    IsQuadQShiftEqOn γ₀ γ₁ γ₂ β₀ β₁ β₂ α₀ α₁ α₂ q (fun x ↦ f x⁻¹) S ↔
      IsQuadQShiftEqOn α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ q f S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.invSubst hq hS⟩
  have hback := h.invSubst hq hS
  refine hback.congr ?_ ?_ ?_
  · intro x _
    rw [inv_inv]
  · intro x _
    rw [inv_inv]
  · intro x _
    rw [inv_inv]

end Field

end QuadraticQDiff

/-! ### Classification and Newton Polygons -/

section ClassificationAndNewton

variable {R : Type*}

/-- Non-degeneracy condition $\alpha_2 \alpha_0 \gamma_2 \gamma_0 \neq 0$ for the $q$-Heun
equation. -/
def IsNonDegenQHeun [Mul R] [Zero R] (α₂ α₀ γ₂ γ₀ : R) : Prop :=
  α₂ * α₀ * γ₂ * γ₀ ≠ 0

/-- Definitional unfolding of `QCalculus.IsNonDegenQHeun`. -/
theorem isNonDegenQHeun_def [Mul R] [Zero R] (α₂ α₀ γ₂ γ₀ : R) :
    IsNonDegenQHeun α₂ α₀ γ₂ γ₀ = (α₂ * α₀ * γ₂ * γ₀ ≠ 0) :=
  rfl

/-- Over a domain, `IsNonDegenQHeun α₂ α₀ γ₂ γ₀` is equivalent to all four corner coefficients
being nonzero. -/
theorem isNonDegenQHeun_iff_ne_zero [CommRing R] [IsDomain R] (α₂ α₀ γ₂ γ₀ : R) :
    IsNonDegenQHeun α₂ α₀ γ₂ γ₀ ↔ α₂ ≠ 0 ∧ α₀ ≠ 0 ∧ γ₂ ≠ 0 ∧ γ₀ ≠ 0 := by
  rw [isNonDegenQHeun_def, mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff]
  tauto

/-- Degenerate $q$-Heun condition $\alpha_2 \alpha_0 \gamma_2 \gamma_0 = 0$. -/
def IsDegenQHeun [Mul R] [Zero R] (α₂ α₀ γ₂ γ₀ : R) : Prop :=
  α₂ * α₀ * γ₂ * γ₀ = 0

/-- A quadratic $q$-difference equation is degenerate iff it is not non-degenerate $q$-Heun. -/
theorem isDegenQHeun_iff_not_nonDegen [Mul R] [Zero R] (α₂ α₀ γ₂ γ₀ : R) :
    IsDegenQHeun α₂ α₀ γ₂ γ₀ ↔ ¬ IsNonDegenQHeun α₂ α₀ γ₂ γ₀ :=
  not_not.symm

/-- Hypergeometric-type condition $\alpha_2 = \beta_2 = \gamma_2 = 0$. -/
def IsHypergeomQDiff [Zero R] (α₂ β₂ γ₂ : R) : Prop :=
  α₂ = 0 ∧ β₂ = 0 ∧ γ₂ = 0

/-- Equivalence characterization of `QCalculus.IsHypergeomQDiff`. -/
@[simp, grind =]
theorem isHypergeomQDiff_iff [Zero R] (α₂ β₂ γ₂ : R) :
    IsHypergeomQDiff α₂ β₂ γ₂ ↔ α₂ = 0 ∧ β₂ = 0 ∧ γ₂ = 0 :=
  Iff.rfl

/-- Coefficient lookup at lattice coordinate $(i, j) \in \{-1, 0, 1\} \times \{0, 1, 2\}$, where
$i = 1$ selects $\alpha_j$, $i = 0$ selects $\beta_j$, and $i = -1$ selects $\gamma_j$. -/
def quadCoeffAt [Zero R] (α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R) (i j : ℤ) : R :=
  if i = 1 then (if j = 2 then α₂ else if j = 1 then α₁ else if j = 0 then α₀ else 0)
  else if i = 0 then (if j = 2 then β₂ else if j = 1 then β₁ else if j = 0 then β₀ else 0)
  else if i = -1 then (if j = 2 then γ₂ else if j = 1 then γ₁ else if j = 0 then γ₀ else 0)
  else 0

@[simp, grind =] theorem quadCoeffAt_one_two [Zero R] (α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R) :
    quadCoeffAt α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ 1 2 = α₂ := rfl

@[simp, grind =] theorem quadCoeffAt_one_one [Zero R] (α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R) :
    quadCoeffAt α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ 1 1 = α₁ := rfl

@[simp, grind =] theorem quadCoeffAt_one_zero [Zero R] (α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R) :
    quadCoeffAt α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ 1 0 = α₀ := rfl

@[simp, grind =] theorem quadCoeffAt_zero_two [Zero R] (α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R) :
    quadCoeffAt α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ 0 2 = β₂ := rfl

@[simp, grind =] theorem quadCoeffAt_zero_one [Zero R] (α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R) :
    quadCoeffAt α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ 0 1 = β₁ := rfl

@[simp, grind =] theorem quadCoeffAt_zero_zero [Zero R] (α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R) :
    quadCoeffAt α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ 0 0 = β₀ := rfl

@[simp, grind =] theorem quadCoeffAt_neg_one_two [Zero R] (α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R) :
    quadCoeffAt α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ (-1) 2 = γ₂ := rfl

@[simp, grind =] theorem quadCoeffAt_neg_one_one [Zero R] (α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R) :
    quadCoeffAt α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ (-1) 1 = γ₁ := rfl

@[simp, grind =] theorem quadCoeffAt_neg_one_zero [Zero R] (α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R) :
    quadCoeffAt α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ (-1) 0 = γ₀ := rfl

/-- The Newton support in $\{-1, 0, 1\} \times \{0, 1, 2\} \subset \mathbb{Z}^2$ of a quadratic
three-term $q$-difference equation, consisting of $(i, j)$ with nonzero coefficient. -/
noncomputable def quadNewtonSupport [Zero R]
    (α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R) : Finset (ℤ × ℤ) :=
  by classical
    exact (({-1, 0, 1} : Finset ℤ) ×ˢ ({0, 1, 2} : Finset ℤ)).filter
      (fun p ↦ quadCoeffAt α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ p.1 p.2 ≠ 0)

/-- Membership criterion for `QCalculus.quadNewtonSupport`. -/
@[simp, grind =]
theorem mem_quadNewtonSupport_iff [Zero R] (α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R) (p : ℤ × ℤ) :
    p ∈ quadNewtonSupport α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ ↔
      (p.1 = -1 ∨ p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2) ∧
        quadCoeffAt α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ p.1 p.2 ≠ 0 := by
  classical
  simp [quadNewtonSupport, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- Under $x \mapsto x^{-1}$, the Newton support transforms by $(i, j) \mapsto (-i, 2 - j)$. -/
theorem quadNewtonSupport_invSubst [Zero R] (α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R) :
    quadNewtonSupport γ₀ γ₁ γ₂ β₀ β₁ β₂ α₀ α₁ α₂ =
      (quadNewtonSupport α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀).image (fun p ↦ (-p.1, 2 - p.2)) := by
  classical
  ext ⟨i, j⟩
  simp only [mem_quadNewtonSupport_iff, Finset.mem_image, Prod.ext_iff]
  constructor
  · rintro ⟨hi, hj, hne⟩
    refine ⟨(-i, 2 - j), ⟨?_, ?_, ?_⟩, by omega, by omega⟩
    · rcases hi with rfl | rfl | rfl <;> omega
    · rcases hj with rfl | rfl | rfl <;> omega
    · rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> simpa using hne
  · rintro ⟨⟨a, b⟩, ⟨ha, hb, hne⟩, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rcases ha with rfl | rfl | rfl <;> omega
    · rcases hb with rfl | rfl | rfl <;> omega
    · rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simpa using hne

/-- The Newton polygon in $\mathbb{R}^2$ of a quadratic three-term $q$-difference equation,
defined as the real convex hull of its Newton support. -/
noncomputable def quadNewtonPolygon [Zero R] (α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R) : Set (ℝ × ℝ) :=
  convexHull ℝ ((fun p : ℤ × ℤ ↦ ((p.1 : ℝ), (p.2 : ℝ))) ''
    (quadNewtonSupport α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : Set (ℤ × ℤ)))

/-- Definitional unfolding of `QCalculus.quadNewtonPolygon`. -/
theorem quadNewtonPolygon_def [Zero R] (α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R) :
    quadNewtonPolygon α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ =
      convexHull ℝ ((fun p : ℤ × ℤ ↦ ((p.1 : ℝ), (p.2 : ℝ))) ''
        (quadNewtonSupport α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : Set (ℤ × ℤ))) :=
  rfl

/-- `QCalculus.quadNewtonPolygon` is convex in `ℝ × ℝ`. -/
theorem convex_quadNewtonPolygon [Zero R] (α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R) :
    Convex ℝ (quadNewtonPolygon α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀) :=
  convex_convexHull ℝ _

/-- Every support point $(i, j) \in \mathrm{quadNewtonSupport}$ lies in `quadNewtonPolygon`. -/
theorem subset_quadNewtonPolygon [Zero R] (α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R) :
    (fun p : ℤ × ℤ ↦ ((p.1 : ℝ), (p.2 : ℝ))) ''
        (quadNewtonSupport α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : Set (ℤ × ℤ)) ⊆
      quadNewtonPolygon α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ :=
  subset_convexHull ℝ _

/-- Vertex-reduction principle for `QCalculus.quadNewtonPolygon`: if a vertex set `V` lies in the
Newton support and every support point lies in the real convex hull of `V`, then the Newton polygon
equals `convexHull ℝ` of `V`. -/
theorem quadNewtonPolygon_eq_convexHull_of_subset [Zero R]
    {α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R} {V : Set (ℝ × ℝ)}
    (hV : V ⊆ (fun p : ℤ × ℤ ↦ ((p.1 : ℝ), (p.2 : ℝ))) ''
      (quadNewtonSupport α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : Set (ℤ × ℤ)))
    (hS : ∀ p ∈ quadNewtonSupport α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀,
      ((p.1 : ℝ), (p.2 : ℝ)) ∈ convexHull ℝ V) :
    quadNewtonPolygon α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ = convexHull ℝ V := by
  refine Set.Subset.antisymm ?_ (convexHull_mono hV)
  refine convexHull_min ?_ (convex_convexHull ℝ V)
  rintro _ ⟨p, hp, rfl⟩
  exact hS p hp

private lemma int_prod_mem_convexHull_rect {p : ℤ × ℤ}
    (hp1 : p.1 = -1 ∨ p.1 = 0 ∨ p.1 = 1) (hp2 : p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2) :
    ((p.1 : ℝ), (p.2 : ℝ)) ∈
      convexHull ℝ ({(-1, 0), (-1, 2), (1, 0), (1, 2)} : Set (ℝ × ℝ)) := by
  let S : Set (ℝ × ℝ) := {(-1, 0), (-1, 2), (1, 0), (1, 2)}
  have h10 : ((-1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
  have h12 : ((-1 : ℝ), (2 : ℝ)) ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
  have h30 : ((1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
  have h32 : ((1 : ℝ), (2 : ℝ)) ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
  have hconv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
  have hmid : ∀ {a b : ℝ × ℝ}, a ∈ convexHull ℝ S → b ∈ convexHull ℝ S →
      ((a.1 + b.1) / 2, (a.2 + b.2) / 2) ∈ convexHull ℝ S := fun {a b} ha hb ↦ by
    have hm := hconv ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    convert hm using 1
    ext <;> dsimp <;> ring
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ S := by
    convert hmid h10 h30 using 1; ext <;> norm_num
  have h02 : ((0 : ℝ), (2 : ℝ)) ∈ convexHull ℝ S := by
    convert hmid h12 h32 using 1; ext <;> norm_num
  have h11 : ((-1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ S := by
    convert hmid h10 h12 using 1; ext <;> norm_num
  have h01 : ((0 : ℝ), (1 : ℝ)) ∈ convexHull ℝ S := by
    convert hmid h00 h02 using 1; ext <;> norm_num
  have h31 : ((1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ S := by
    convert hmid h30 h32 using 1; ext <;> norm_num
  rcases p with ⟨i, j⟩
  dsimp at hp1 hp2 ⊢
  rcases hp1 with rfl | rfl | rfl <;> rcases hp2 with rfl | rfl | rfl <;> norm_num
  · exact h10
  · exact h11
  · exact h12
  · exact h00
  · exact h01
  · exact h02
  · exact h30
  · exact h31
  · exact h32

/-- For any non-degenerate $q$-Heun equation ($\alpha_2 \alpha_0 \gamma_2 \gamma_0 \neq 0$ over
a domain `R`), the Newton polygon equals the convex hull of the four rectangle corners
$\{(-1, 0), (-1, 2), (1, 0), (1, 2)\}$, and equals $[-1, 1] \times [0, 2]$. -/
theorem quadNewtonPolygon_eq_rectangle_of_isNonDegenQHeun
    [CommRing R] [IsDomain R] {α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R}
    (hnd : IsNonDegenQHeun α₂ α₀ γ₂ γ₀) :
    quadNewtonPolygon α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ =
        convexHull ℝ ({(-1, 0), (-1, 2), (1, 0), (1, 2)} : Set (ℝ × ℝ)) ∧
      quadNewtonPolygon α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ =
        Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 2 := by
  obtain ⟨hα₂, hα₀, hγ₂, hγ₀⟩ := (isNonDegenQHeun_iff_ne_zero α₂ α₀ γ₂ γ₀).mp hnd
  let V : Set (ℝ × ℝ) := {(-1, 0), (-1, 2), (1, 0), (1, 2)}
  have hV_sub : V ⊆ (fun p : ℤ × ℤ ↦ ((p.1 : ℝ), (p.2 : ℝ))) ''
      (quadNewtonSupport α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : Set (ℤ × ℤ)) := by
    rintro p (rfl | rfl | rfl | rfl)
    · exact ⟨(-1, 0), (mem_quadNewtonSupport_iff ..).mpr ⟨Or.inl rfl, Or.inl rfl, by simpa⟩,
        by simp⟩
    · exact ⟨(-1, 2), (mem_quadNewtonSupport_iff ..).mpr
        ⟨Or.inl rfl, Or.inr (Or.inr rfl), by simpa⟩, by simp⟩
    · exact ⟨(1, 0), (mem_quadNewtonSupport_iff ..).mpr
        ⟨Or.inr (Or.inr rfl), Or.inl rfl, by simpa⟩, by simp⟩
    · exact ⟨(1, 2), (mem_quadNewtonSupport_iff ..).mpr
        ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), by simpa⟩, by simp⟩
  have hHull : quadNewtonPolygon α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ = convexHull ℝ V := by
    refine quadNewtonPolygon_eq_convexHull_of_subset hV_sub fun p hp ↦ ?_
    obtain ⟨hp1, hp2, _⟩ := (mem_quadNewtonSupport_iff ..).mp hp
    exact int_prod_mem_convexHull_rect hp1 hp2
  refine ⟨hHull, ?_⟩
  rw [hHull]
  refine Set.Subset.antisymm ?_ ?_
  · refine convexHull_min ?_ ((convex_Icc (-1 : ℝ) 1).prod (convex_Icc (0 : ℝ) 2))
    rintro p (rfl | rfl | rfl | rfl) <;> simp
  · rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    have h10 : ((-1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have h12 : ((-1 : ℝ), (2 : ℝ)) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have h30 : ((1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have h32 : ((1 : ℝ), (2 : ℝ)) ∈ convexHull ℝ V := subset_convexHull ℝ V (by simp [V])
    have hconv : Convex ℝ (convexHull ℝ V) := convex_convexHull ℝ V
    have hx_bot : (x, (0 : ℝ)) ∈ convexHull ℝ V := by
      have ha : 0 ≤ (1 - x) / 2 := by linarith
      have hb : 0 ≤ (1 + x) / 2 := by linarith
      have hab : (1 - x) / 2 + (1 + x) / 2 = 1 := by ring
      convert hconv h10 h30 ha hb hab using 1
      ext <;> dsimp <;> ring
    have hx_top : (x, (2 : ℝ)) ∈ convexHull ℝ V := by
      have ha : 0 ≤ (1 - x) / 2 := by linarith
      have hb : 0 ≤ (1 + x) / 2 := by linarith
      have hab : (1 - x) / 2 + (1 + x) / 2 = 1 := by ring
      convert hconv h12 h32 ha hb hab using 1
      ext <;> dsimp <;> ring
    have ha : 0 ≤ (2 - y) / 2 := by linarith
    have hb : 0 ≤ y / 2 := by linarith
    have hab : (2 - y) / 2 + y / 2 = 1 := by ring
    convert hconv hx_bot hx_top ha hb hab using 1
    ext <;> dsimp <;> ring

/-- For any hypergeometric-type equation ($\alpha_2 = \beta_2 = \gamma_2 = 0$), the Newton
polygon lies inside the lower strip $[-1, 1] \times [0, 1]$. -/
theorem quadNewtonPolygon_subset_hypergeom_strip [Zero R] {α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R}
    (hhg : IsHypergeomQDiff α₂ β₂ γ₂) :
    quadNewtonPolygon α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ ⊆
      Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨rfl, rfl, rfl⟩ := hhg
  refine convexHull_min ?_ ((convex_Icc (-1 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1))
  rintro _ ⟨⟨i, j⟩, hij, rfl⟩
  obtain ⟨hi, hj, hne⟩ := (mem_quadNewtonSupport_iff ..).mp hij
  have hj2 : j ≠ 2 := by
    rintro rfl
    rcases hi with rfl | rfl | rfl <;> simp at hne
  refine ⟨?_, ?_⟩
  · rcases hi with rfl | rfl | rfl <;> norm_num
  · rcases hj with rfl | rfl | rfl <;> [norm_num; norm_num; exact absurd rfl hj2]

/-- Under $x \mapsto x^{-1}$, the Newton polygon is the image under $(x, y) \mapsto (-x, 2 - y)$. -/
theorem quadNewtonPolygon_invSubst [Zero R] (α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : R) :
    quadNewtonPolygon γ₀ γ₁ γ₂ β₀ β₁ β₂ α₀ α₁ α₂ =
      (fun q : ℝ × ℝ ↦ (-q.1, 2 - q.2)) ''
        quadNewtonPolygon α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ := by
  let L : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
    { toFun := fun q ↦ (-q.1, 2 - q.2)
      linear :=
        { toFun := fun q ↦ (-q.1, -q.2)
          map_add' := fun a b ↦ by ext <;> simp <;> ring
          map_smul' := fun c a ↦ by ext <;> simp }
      map_vadd' := fun p v ↦ by
        ext
        · simp [vadd_eq_add, add_comm]
        · simp [vadd_eq_add]; ring }
  have himg : (fun p : ℤ × ℤ ↦ ((p.1 : ℝ), (p.2 : ℝ))) ''
      (quadNewtonSupport γ₀ γ₁ γ₂ β₀ β₁ β₂ α₀ α₁ α₂ : Set (ℤ × ℤ)) =
      L '' ((fun p : ℤ × ℤ ↦ ((p.1 : ℝ), (p.2 : ℝ))) ''
        (quadNewtonSupport α₂ α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ γ₀ : Set (ℤ × ℤ))) := by
    rw [quadNewtonSupport_invSubst]
    ext q
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, L]
    constructor
    · rintro ⟨a, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨((p.1 : ℝ), (p.2 : ℝ)), ⟨p, hp, rfl⟩, by push_cast; simp⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨(-p.1, 2 - p.2), ⟨p, hp, rfl⟩, by push_cast; simp⟩
  rw [quadNewtonPolygon_def, quadNewtonPolygon_def, himg, ← L.image_convexHull]
  rfl

end ClassificationAndNewton

/-! ### Linear-Factor and Monomial-Factor Transfer on Quadratic Equations -/

section FactorTransfer

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Forward linear root-factor transfer on quadratic equations: setting
$u(x) = (q r x; q)_\infty y(x)$ transfers $(1 - r x)$ from the $y(x / q)$ factor
$(1 - r x)(\gamma_1 x + \gamma_0)$ to $(1 - q r x)(\alpha_1 x + \alpha_0)$ on $u(q x)$. -/
theorem isQuadQShiftEqOn_qPochhammerInf_gauge_iff
    {α₁ α₀ β₂ β₁ β₀ γ₁ γ₀ r q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {y : 𝕜 → 𝕜} {S : Set 𝕜}
    (hne : ∀ x ∈ S, TauCeti.qPochhammerInf (q * r * x) q ≠ 0) :
    IsQuadQShiftEqOn (-q * r * α₁) (α₁ - q * r * α₀) α₀ β₂ β₁ β₀ 0 γ₁ γ₀ q
        (fun x ↦ TauCeti.qPochhammerInf (q * r * x) q * y x) S ↔
      IsQuadQShiftEqOn 0 α₁ α₀ β₂ β₁ β₀ (-r * γ₁) (γ₁ - r * γ₀) γ₀ q y S := by
  have hiff := isQShiftEqOn_qPochhammerInf_gauge_iff
    (a := fun x ↦ γ₁ * x + γ₀)
    (b := fun x ↦ -(β₂ * x ^ 2 + β₁ * x + β₀))
    (c := fun x ↦ α₁ * x + α₀)
    (q := q) hq0 hq1 r (y := y) (S := S) hne
  have hl : (fun x ↦ (1 - q * r * x) * (α₁ * x + α₀)) =
      fun x ↦ (-q * r * α₁) * x ^ 2 + (α₁ - q * r * α₀) * x + α₀ := by
    funext x; ring
  have hr : (fun x ↦ (1 - r * x) * (γ₁ * x + γ₀)) =
      fun x ↦ (-r * γ₁) * x ^ 2 + (γ₁ - r * γ₀) * x + γ₀ := by
    funext x; ring
  have h0_l : (fun x ↦ (0 : 𝕜) * x ^ 2 + γ₁ * x + γ₀) = fun x ↦ γ₁ * x + γ₀ := by
    funext x; ring
  have h0_r : (fun x ↦ (0 : 𝕜) * x ^ 2 + α₁ * x + α₀) = fun x ↦ α₁ * x + α₀ := by
    funext x; ring
  rw [isQuadQShiftEqOn_def, isQuadQShiftEqOn_def, h0_l, h0_r, ← hl, ← hr]
  exact hiff

/-- Reverse linear root-factor transfer on quadratic equations: setting
$f(x) = (r x; q)_\infty g(x)$ transfers $(1 - r x)$ from the $f(q x)$ factor
$(1 - r x)(\alpha_1 x + \alpha_0)$ to $(1 - r x / q)(\gamma_1 x + \gamma_0)$ on $g(x / q)$. -/
theorem isQuadQShiftEqOn_qPochhammerInf_rev_gauge_iff
    {α₁ α₀ β₂ β₁ β₀ γ₁ γ₀ r q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {g : 𝕜 → 𝕜} {S : Set 𝕜}
    (hne : ∀ x ∈ S, TauCeti.qPochhammerInf (r * x) q ≠ 0) :
    IsQuadQShiftEqOn (-r * α₁) (α₁ - r * α₀) α₀ β₂ β₁ β₀ 0 γ₁ γ₀ q
        (fun x ↦ TauCeti.qPochhammerInf (r * x) q * g x) S ↔
      IsQuadQShiftEqOn 0 α₁ α₀ β₂ β₁ β₀ (-(r / q) * γ₁) (γ₁ - (r / q) * γ₀) γ₀ q g S := by
  have hiff := isQShiftEqOn_qPochhammerInf_rev_gauge
    (a := fun x ↦ γ₁ * x + γ₀)
    (b := fun x ↦ -(β₂ * x ^ 2 + β₁ * x + β₀))
    (c := fun x ↦ α₁ * x + α₀)
    (q := q) hq0 hq1 r (g := g) (S := S) hne
  have hl : (fun x ↦ (1 - r * x) * (α₁ * x + α₀)) =
      fun x ↦ (-r * α₁) * x ^ 2 + (α₁ - r * α₀) * x + α₀ := by
    funext x; ring
  have hr : (fun x ↦ (1 - r * x / q) * (γ₁ * x + γ₀)) =
      fun x ↦ (-(r / q) * γ₁) * x ^ 2 + (γ₁ - (r / q) * γ₀) * x + γ₀ := by
    funext x; ring
  have h0_l : (fun x ↦ (0 : 𝕜) * x ^ 2 + γ₁ * x + γ₀) = fun x ↦ γ₁ * x + γ₀ := by
    funext x; ring
  have h0_r : (fun x ↦ (0 : 𝕜) * x ^ 2 + α₁ * x + α₀) = fun x ↦ α₁ * x + α₀ := by
    funext x; ring
  rw [isQuadQShiftEqOn_def, isQuadQShiftEqOn_def, h0_l, h0_r, ← hl, ← hr]
  exact hiff

/-- Monomial-factor transfer on quadratic equations via Jacobi's $q$-theta gauge: setting
$w(x) = \theta_q(q \alpha x) y(x)$ shifts a factor $\alpha x$ from $y(x / q)$ to $q \alpha x$
on $w(q x)$. -/
theorem isQuadQShiftEqOn_thetaQ_gauge_iff
    {α₁ α₀ β₂ β₁ β₀ γ₂ γ₁ α q : 𝕜} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hα : α ≠ 0)
    {y : 𝕜 → 𝕜} {S : Set 𝕜} (hS : ∀ x ∈ S, x ≠ 0)
    (hne : ∀ x ∈ S, thetaQ q (q * α * x) ≠ 0) :
    IsQuadQShiftEqOn (q * α * α₁) (q * α * α₀) 0 β₂ β₁ β₀ 0 γ₂ γ₁ q
        (fun x ↦ thetaQ q (q * α * x) * y x) S ↔
      IsQuadQShiftEqOn 0 α₁ α₀ β₂ β₁ β₀ (α * γ₂) (α * γ₁) 0 q y S := by
  have hiff := isQShiftEqOn_thetaQ_gauge_iff
    (a := fun x ↦ γ₂ * x + γ₁)
    (b := fun x ↦ -(β₂ * x ^ 2 + β₁ * x + β₀))
    (c := fun x ↦ α₁ * x + α₀)
    (q := q) hq0 hq1 hα (y := y) (S := S) hS hne
  have hl : (fun x ↦ q * α * x * (α₁ * x + α₀)) =
      fun x ↦ (q * α * α₁) * x ^ 2 + (q * α * α₀) * x + 0 := by
    funext x; ring
  have hr : (fun x ↦ α * x * (γ₂ * x + γ₁)) =
      fun x ↦ (α * γ₂) * x ^ 2 + (α * γ₁) * x + 0 := by
    funext x; ring
  have h0_l : (fun x ↦ (0 : 𝕜) * x ^ 2 + γ₂ * x + γ₁) = fun x ↦ γ₂ * x + γ₁ := by
    funext x; ring
  have h0_r : (fun x ↦ (0 : 𝕜) * x ^ 2 + α₁ * x + α₀) = fun x ↦ α₁ * x + α₀ := by
    funext x; ring
  rw [isQuadQShiftEqOn_def, isQuadQShiftEqOn_def, h0_l, h0_r, ← hl, ← hr]
  exact hiff

end FactorTransfer

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: constant `1` solves the non-degenerate $q$-Heun equation
$(x^2 + 1) f(q x) - (2 x^2 + 2) f(x) + (x^2 + 1) f(x / q) = 0$ on $\mathbb{C}$ with full
rectangle Newton polygon $[-1, 1] \times [0, 2]$. -/
theorem exists_isQuadQShiftEqOn_nonDegen_witness :
    IsNonDegenQHeun (1 : ℂ) 1 1 1 ∧
      IsQuadQShiftEqOn (1 : ℂ) 0 1 2 0 2 1 0 1 (1 / 2 : ℂ) (fun _ ↦ 1) Set.univ ∧
      quadNewtonPolygon (1 : ℂ) 0 1 2 0 2 1 0 1 =
        Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 2 := by
  refine ⟨by norm_num [isNonDegenQHeun_def], ?_, ?_⟩
  · rw [isQuadQShiftEqOn_iff]
    intro x _
    ring
  · exact (quadNewtonPolygon_eq_rectangle_of_isNonDegenQHeun
      (R := ℂ) (β₂ := 2) (β₁ := 0) (β₀ := 2) (α₁ := 0) (γ₁ := 0)
      (by norm_num [isNonDegenQHeun_def])).2

/-- Sharpness witness: the non-degenerate $q$-Heun parameters `(1, 0, 1; 2, 0, 2; 1, 0, 1)` are
not hypergeometric type (`(1, 2) ∉ [-1, 1] × [0, 1]`). -/
theorem not_isHypergeomQDiff_witness :
    ¬ IsHypergeomQDiff (1 : ℂ) 2 1 := by
  simp

end Witnesses

end QCalculus
