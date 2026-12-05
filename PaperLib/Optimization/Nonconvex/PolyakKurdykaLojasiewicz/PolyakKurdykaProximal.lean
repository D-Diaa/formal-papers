module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
import TauCeti.Analysis.GradientFlow.Slope
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Polyak–Łojasiewicz Hierarchy, Linear Invariance, and Attouch–Bolte–Svaiter KL Convergence

This module develops three foundational pillars of nonconvex first-order optimization under
standard Lean axioms:

1. **Karimi–Nutini–Schmidt (2016) regularity hierarchy and linear-map invariance of the
   Polyak–Łojasiewicz (PL) condition**: the PL predicate
   `Optimization.MirrorCubicKurdyka.SatisfiesPolyakLojasiewicz`, its equivalence with the upstream
   proximal-gradient predicate, the complete hierarchy `SC ⇒ ESC ⇒ WSC ⇒ RSI ⇒ EB ⇔ PL ⇒ QG`,
   global linear convergence of gradient descent
   `Optimization.MirrorCubicKurdyka.polyakLojasiewicz_gradDescent_globalLinearRate`, and PL
   invariance under linear compositions `x ↦ h (A x)` both in general Hilbert spaces (under an
   adjoint lower bound) and for arbitrary linear maps `A : H₁ →L[ℝ] H₂` between finite-dimensional
   Hilbert spaces when `h` is strongly convex.
2. **Attouch–Bolte–Svaiter (2009, 2010, 2013) abstract Kurdyka–Łojasiewicz (KL) convergence**:
   sufficient decrease (`HasSufficientDecrease`), relative error (`HasRelativeError`), and KL
   desingularization (`IsKLDesingularizedAt`) yield the finite-length property, iterate
   convergence in any Banach space, and the three sharp exponent rate regimes (`θ = 0`
   finite-step, `θ ∈ (0, 1/2]` linear, and `θ ∈ (1/2, 1)` sublinear `O(k^{-(1-θ)/(2θ-1)})`)
   in `Optimization.MirrorCubicKurdyka.attouchBolte_kurdykaLojasiewicz_finiteLengthRate`.
3. **Gradient descent and proximal gradient instantiations plus concrete witnesses**:
   verification of sufficient decrease and relative error for smooth gradient descent and
   composite proximal gradient descent, together with nonconvex PL, rank-deficient linear
   composition, three-regime KL, and non-PL quartic witnesses.
-/

open Filter
open scoped RealInnerProductSpace Topology NNReal

public section

namespace Optimization.MirrorCubicKurdyka

/-! ## Section 1: Karimi–Nutini–Schmidt Regularity Hierarchy & Linear-Map Invariance of PL -/

section GlobalMinAndGD

/-- The set of global minimizers of `f : H → ℝ`. -/
def globalMinSet {H : Type*} (f : H → ℝ) : Set H := {x | IsMinOn f Set.univ x}

/-- Defining equality for `globalMinSet`. -/
theorem globalMinSet_def {H : Type*} (f : H → ℝ) :
    globalMinSet f = {x | IsMinOn f Set.univ x} := by rfl

/-- Membership characterization for `globalMinSet`. -/
@[simp, grind =] theorem mem_globalMinSet_iff {H : Type*} {f : H → ℝ} {x : H} :
    x ∈ globalMinSet f ↔ IsMinOn f Set.univ x := by rfl

variable {H : Type*} [Sub H] [SMul ℝ H]

/-- Constant-stepsize gradient descent iterates `x_{k+1} = x_k - η • g x_k`. -/
def gdIter (g : H → H) (η : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => gdIter g η x₀ k - η • g (gdIter g η x₀ k)

/-- Unapplied recursion characterization of `gdIter`. -/
theorem gdIter_def (g : H → H) (η : ℝ) (x₀ : H) (k : ℕ) : gdIter g η x₀ k =
    match k with | 0 => x₀ | m + 1 => gdIter g η x₀ m - η • g (gdIter g η x₀ m) := by
  cases k <;> rfl

/-- Initial iterate of constant-stepsize gradient descent. -/
@[simp, grind =] theorem gdIter_zero (g : H → H) (η : ℝ) (x₀ : H) : gdIter g η x₀ 0 = x₀ := by rfl

/-- One-step recursion of constant-stepsize gradient descent. -/
@[simp, grind =] theorem gdIter_succ (g : H → H) (η : ℝ) (x₀ : H) (k : ℕ) :
    gdIter g η x₀ (k + 1) = gdIter g η x₀ k - η • g (gdIter g η x₀ k) := by rfl

/-- Constant-stepsize gradient descent coincides with function iteration. -/
theorem gdIter_eq_iterate (g : H → H) (η : ℝ) (x₀ : H) (k : ℕ) :
    gdIter g η x₀ k = (fun u ↦ u - η • g u)^[k] x₀ := by
  induction k with
  | zero => exact gdIter_zero g η x₀
  | succ k ih => rw [gdIter_succ, ih, Function.iterate_succ_apply']

end GlobalMinAndGD

section PolyakLojasiewiczDef

variable {H : Type*} [NormedAddCommGroup H]

/-- **Polyak–Łojasiewicz (PL) condition**: `0 < μ`, `fStar ≤ f x`, and
`μ * (f x - fStar) ≤ (1 / 2) * ‖g x‖ ^ 2` for all `x : H`. -/
def SatisfiesPolyakLojasiewicz (μ fStar : ℝ) (f : H → ℝ) (g : H → H) : Prop :=
  0 < μ ∧ ∀ x : H, fStar ≤ f x ∧ μ * (f x - fStar) ≤ (1 / 2 : ℝ) * ‖g x‖ ^ 2

/-- Defining equality for `SatisfiesPolyakLojasiewicz`. -/
theorem satisfiesPolyakLojasiewicz_def (μ fStar : ℝ) (f : H → ℝ) (g : H → H) :
    SatisfiesPolyakLojasiewicz μ fStar f g =
      (0 < μ ∧ ∀ x : H, fStar ≤ f x ∧ μ * (f x - fStar) ≤ (1 / 2 : ℝ) * ‖g x‖ ^ 2) := by rfl

/-- Characterization of `SatisfiesPolyakLojasiewicz`. -/
theorem satisfiesPolyakLojasiewicz_iff {μ fStar : ℝ} {f : H → ℝ} {g : H → H} :
    SatisfiesPolyakLojasiewicz μ fStar f g ↔
      0 < μ ∧ ∀ x : H, fStar ≤ f x ∧ μ * (f x - fStar) ≤ (1 / 2 : ℝ) * ‖g x‖ ^ 2 := by rfl

section PLAPI
variable {μ μ' fStar : ℝ} {f : H → ℝ} {g : H → H}
/-- Positivity of the PL constant. -/
theorem SatisfiesPolyakLojasiewicz.pos (h : SatisfiesPolyakLojasiewicz μ fStar f g) : 0 < μ := h.1

/-- Global lower bound implied by PL. -/
theorem SatisfiesPolyakLojasiewicz.le_apply (h : SatisfiesPolyakLojasiewicz μ fStar f g) (x : H) :
    fStar ≤ f x := (h.2 x).1

/-- Nonnegativity of the suboptimality gap under PL. -/
theorem SatisfiesPolyakLojasiewicz.sub_nonneg (h : SatisfiesPolyakLojasiewicz μ fStar f g) (x : H) :
    0 ≤ f x - fStar := _root_.sub_nonneg.mpr (h.le_apply x)

/-- Gradient domination inequality under PL. -/
theorem SatisfiesPolyakLojasiewicz.mul_sub_le (h : SatisfiesPolyakLojasiewicz μ fStar f g) (x : H) :
    μ * (f x - fStar) ≤ (1 / 2 : ℝ) * ‖g x‖ ^ 2 := (h.2 x).2

/-- Monotonicity of `SatisfiesPolyakLojasiewicz` in the constant `0 < μ' ≤ μ`. -/
theorem SatisfiesPolyakLojasiewicz.mono (h : SatisfiesPolyakLojasiewicz μ fStar f g)
    (hμ' : 0 < μ') (hle : μ' ≤ μ) : SatisfiesPolyakLojasiewicz μ' fStar f g :=
  ⟨hμ', fun x ↦ ⟨h.le_apply x,
    (mul_le_mul_of_nonneg_right hle (h.sub_nonneg x)).trans (h.mul_sub_le x)⟩⟩

/-- Equivalence between `SatisfiesPolyakLojasiewicz` and `TauCeti.IsPolyakLojasiewicz`. -/
theorem satisfiesPolyakLojasiewicz_iff_tauCeti :
    SatisfiesPolyakLojasiewicz μ fStar f g ↔ TauCeti.IsPolyakLojasiewicz μ fStar f g := by
  simp only [satisfiesPolyakLojasiewicz_iff, TauCeti.isPolyakLojasiewicz_iff]
  constructor <;> rintro ⟨hμ, h⟩ <;> exact ⟨hμ, fun x ↦ ⟨(h x).1, by linarith [(h x).2]⟩⟩
end PLAPI

/-- **Error Bound (EB) condition**: `globalMinSet f` is nonempty and
`μ * Metric.infDist x (globalMinSet f) ≤ ‖g x‖` for all `x`. -/
def SatisfiesErrorBound (μ : ℝ) (f : H → ℝ) (g : H → H) : Prop :=
  0 < μ ∧ (globalMinSet f).Nonempty ∧ ∀ x : H, μ * Metric.infDist x (globalMinSet f) ≤ ‖g x‖

/-- Defining equality for `SatisfiesErrorBound`. -/
theorem satisfiesErrorBound_def (μ : ℝ) (f : H → ℝ) (g : H → H) :
    SatisfiesErrorBound μ f g = (0 < μ ∧ (globalMinSet f).Nonempty ∧
      ∀ x : H, μ * Metric.infDist x (globalMinSet f) ≤ ‖g x‖) := by rfl

/-- Characterization of `SatisfiesErrorBound`. -/
theorem satisfiesErrorBound_iff {μ : ℝ} {f : H → ℝ} {g : H → H} :
    SatisfiesErrorBound μ f g ↔ 0 < μ ∧ (globalMinSet f).Nonempty ∧
      ∀ x : H, μ * Metric.infDist x (globalMinSet f) ≤ ‖g x‖ := by rfl

/-- Positivity of the EB constant. -/
theorem SatisfiesErrorBound.pos {μ : ℝ} {f : H → ℝ} {g : H → H}
    (h : SatisfiesErrorBound μ f g) : 0 < μ := h.1

/-- Nonemptiness of `globalMinSet f` implied by EB. -/
theorem SatisfiesErrorBound.nonempty_globalMinSet {μ : ℝ} {f : H → ℝ} {g : H → H}
    (h : SatisfiesErrorBound μ f g) : (globalMinSet f).Nonempty := h.2.1

/-- **Quadratic Growth (QG) condition**: `globalMinSet f` is nonempty, `fStar ≤ f x`, and
`μ / 2 * Metric.infDist x (globalMinSet f) ^ 2 ≤ f x - fStar` for all `x`. -/
def SatisfiesQuadraticGrowth (μ fStar : ℝ) (f : H → ℝ) : Prop :=
  0 < μ ∧ (globalMinSet f).Nonempty ∧
    ∀ x : H, fStar ≤ f x ∧ μ / 2 * Metric.infDist x (globalMinSet f) ^ 2 ≤ f x - fStar

/-- Defining equality for `SatisfiesQuadraticGrowth`. -/
theorem satisfiesQuadraticGrowth_def (μ fStar : ℝ) (f : H → ℝ) :
    SatisfiesQuadraticGrowth μ fStar f = (0 < μ ∧ (globalMinSet f).Nonempty ∧ ∀ x : H,
      fStar ≤ f x ∧ μ / 2 * Metric.infDist x (globalMinSet f) ^ 2 ≤ f x - fStar) := by rfl

/-- Characterization of `SatisfiesQuadraticGrowth`. -/
theorem satisfiesQuadraticGrowth_iff {μ fStar : ℝ} {f : H → ℝ} :
    SatisfiesQuadraticGrowth μ fStar f ↔ 0 < μ ∧ (globalMinSet f).Nonempty ∧ ∀ x : H,
      fStar ≤ f x ∧ μ / 2 * Metric.infDist x (globalMinSet f) ^ 2 ≤ f x - fStar := by rfl

/-- Positivity of the QG constant. -/
theorem SatisfiesQuadraticGrowth.pos {μ fStar : ℝ} {f : H → ℝ}
    (h : SatisfiesQuadraticGrowth μ fStar f) : 0 < μ := h.1

/-- Nonemptiness of `globalMinSet f` implied by QG. -/
theorem SatisfiesQuadraticGrowth.nonempty_globalMinSet {μ fStar : ℝ} {f : H → ℝ}
    (h : SatisfiesQuadraticGrowth μ fStar f) : (globalMinSet f).Nonempty := h.2.1

end PolyakLojasiewiczDef

section PolyakLojasiewiczHierarchy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Essential Strong Convexity (ESC)**: strong convexity inequality for pairs sharing a metric
projection onto `globalMinSet f`. -/
def SatisfiesEssentialStrongConvexity (μ : ℝ) (f : H → ℝ) (g : H → H) : Prop :=
  0 < μ ∧ ∀ x y x_p : H, x_p ∈ globalMinSet f →
    ‖x - x_p‖ = Metric.infDist x (globalMinSet f) →
    ‖y - x_p‖ = Metric.infDist y (globalMinSet f) →
    f x + ⟪g x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y

/-- Defining equality for `SatisfiesEssentialStrongConvexity`. -/
theorem satisfiesEssentialStrongConvexity_def (μ : ℝ) (f : H → ℝ) (g : H → H) :
    SatisfiesEssentialStrongConvexity μ f g = (0 < μ ∧ ∀ x y x_p : H, x_p ∈ globalMinSet f →
      ‖x - x_p‖ = Metric.infDist x (globalMinSet f) →
      ‖y - x_p‖ = Metric.infDist y (globalMinSet f) →
      f x + ⟪g x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y) := by rfl

/-- Characterization of `SatisfiesEssentialStrongConvexity`. -/
theorem satisfiesEssentialStrongConvexity_iff {μ : ℝ} {f : H → ℝ} {g : H → H} :
    SatisfiesEssentialStrongConvexity μ f g ↔ 0 < μ ∧ ∀ x y x_p : H, x_p ∈ globalMinSet f →
      ‖x - x_p‖ = Metric.infDist x (globalMinSet f) →
      ‖y - x_p‖ = Metric.infDist y (globalMinSet f) →
      f x + ⟪g x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by rfl

/-- Positivity of the ESC constant. -/
theorem SatisfiesEssentialStrongConvexity.pos {μ : ℝ} {f : H → ℝ} {g : H → H}
    (h : SatisfiesEssentialStrongConvexity μ f g) : 0 < μ := h.1

/-- **Weak Strong Convexity (WSC)**: strong convexity inequality between `x` and a metric
projection `x_p` of `x` onto `globalMinSet f`. -/
def SatisfiesWeakStrongConvexity (μ : ℝ) (f : H → ℝ) (g : H → H) : Prop :=
  0 < μ ∧ ∀ x x_p : H, x_p ∈ globalMinSet f →
    ‖x - x_p‖ = Metric.infDist x (globalMinSet f) →
    f x + ⟪g x, x_p - x⟫ + μ / 2 * ‖x_p - x‖ ^ 2 ≤ f x_p

/-- Defining equality for `SatisfiesWeakStrongConvexity`. -/
theorem satisfiesWeakStrongConvexity_def (μ : ℝ) (f : H → ℝ) (g : H → H) :
    SatisfiesWeakStrongConvexity μ f g = (0 < μ ∧ ∀ x x_p : H, x_p ∈ globalMinSet f →
      ‖x - x_p‖ = Metric.infDist x (globalMinSet f) →
      f x + ⟪g x, x_p - x⟫ + μ / 2 * ‖x_p - x‖ ^ 2 ≤ f x_p) := by rfl

/-- Characterization of `SatisfiesWeakStrongConvexity`. -/
theorem satisfiesWeakStrongConvexity_iff {μ : ℝ} {f : H → ℝ} {g : H → H} :
    SatisfiesWeakStrongConvexity μ f g ↔ 0 < μ ∧ ∀ x x_p : H, x_p ∈ globalMinSet f →
      ‖x - x_p‖ = Metric.infDist x (globalMinSet f) →
      f x + ⟪g x, x_p - x⟫ + μ / 2 * ‖x_p - x‖ ^ 2 ≤ f x_p := by rfl

/-- Positivity of the WSC constant. -/
theorem SatisfiesWeakStrongConvexity.pos {μ : ℝ} {f : H → ℝ} {g : H → H}
    (h : SatisfiesWeakStrongConvexity μ f g) : 0 < μ := h.1

/-- **Restricted Secant Inequality (RSI)**: `μ * ‖x - x_p‖ ^ 2 ≤ ⟪g x, x - x_p⟫` for any metric
projection `x_p` of `x` onto `globalMinSet f`. -/
def SatisfiesRestrictedSecant (μ : ℝ) (f : H → ℝ) (g : H → H) : Prop :=
  0 < μ ∧ ∀ x x_p : H, x_p ∈ globalMinSet f →
    ‖x - x_p‖ = Metric.infDist x (globalMinSet f) → μ * ‖x - x_p‖ ^ 2 ≤ ⟪g x, x - x_p⟫

/-- Defining equality for `SatisfiesRestrictedSecant`. -/
theorem satisfiesRestrictedSecant_def (μ : ℝ) (f : H → ℝ) (g : H → H) :
    SatisfiesRestrictedSecant μ f g = (0 < μ ∧ ∀ x x_p : H, x_p ∈ globalMinSet f →
      ‖x - x_p‖ = Metric.infDist x (globalMinSet f) → μ * ‖x - x_p‖ ^ 2 ≤ ⟪g x, x - x_p⟫) := by
  rfl

/-- Characterization of `SatisfiesRestrictedSecant`. -/
theorem satisfiesRestrictedSecant_iff {μ : ℝ} {f : H → ℝ} {g : H → H} :
    SatisfiesRestrictedSecant μ f g ↔ 0 < μ ∧ ∀ x x_p : H, x_p ∈ globalMinSet f →
      ‖x - x_p‖ = Metric.infDist x (globalMinSet f) → μ * ‖x - x_p‖ ^ 2 ≤ ⟪g x, x - x_p⟫ := by
  rfl

/-- Positivity of the RSI constant. -/
theorem SatisfiesRestrictedSecant.pos {μ : ℝ} {f : H → ℝ} {g : H → H}
    (h : SatisfiesRestrictedSecant μ f g) : 0 < μ := h.1

/-- Strong convexity implies essential strong convexity with the same constant `μ`. -/
theorem strongConvex_implies_essentialStrongConvex {μ : ℝ} {f : H → ℝ} {g : H → H}
    (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ f)
    (hd : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x) :
    SatisfiesEssentialStrongConvexity μ f g :=
  ⟨hμ, fun x y _ _ _ _ ↦ hconv.add_inner_add_half_le_of_hasFDerivAt (hd x) y⟩

/-- Essential strong convexity implies weak strong convexity with the same constant `μ`. -/
theorem essentialStrongConvex_implies_weakStrongConvex {μ : ℝ} {f : H → ℝ} {g : H → H}
    (hesc : SatisfiesEssentialStrongConvexity μ f g) :
    SatisfiesWeakStrongConvexity μ f g :=
  ⟨hesc.pos, fun x x_p hxp hx ↦ hesc.2 x x_p x_p hxp hx
    (by rw [sub_self, norm_zero, Metric.infDist_zero_of_mem hxp])⟩

/-- Weak strong convexity with constant `μ` implies the restricted secant inequality with
constant `μ / 2`. -/
theorem weakStrongConvex_implies_restrictedSecant {μ : ℝ} {f : H → ℝ} {g : H → H}
    (hwsc : SatisfiesWeakStrongConvexity μ f g) :
    SatisfiesRestrictedSecant (μ / 2) f g := by
  refine ⟨by linarith [hwsc.pos], fun x x_p hxp hx ↦ ?_⟩
  have h1 := hwsc.2 x x_p hxp hx
  have hmin : f x_p ≤ f x := hxp (Set.mem_univ x)
  rw [show ⟪g x, x_p - x⟫ = -⟪g x, x - x_p⟫ by rw [← inner_neg_right, neg_sub], norm_sub_rev] at h1
  linarith

/-- Under existence of metric projections onto `globalMinSet f`, the restricted secant
inequality implies the error bound with the same constant `μ`. -/
theorem restrictedSecant_implies_errorBound {μ : ℝ} {f : H → ℝ} {g : H → H}
    (hproj : ∀ x : H, ∃ x_p ∈ globalMinSet f, ‖x - x_p‖ = Metric.infDist x (globalMinSet f))
    (hrsi : SatisfiesRestrictedSecant μ f g) :
    SatisfiesErrorBound μ f g := by
  obtain ⟨x₀, hx₀, _⟩ := hproj 0
  refine ⟨hrsi.pos, ⟨x₀, hx₀⟩, fun x ↦ ?_⟩
  obtain ⟨x_p, hxp, hdist⟩ := hproj x
  rw [← hdist]
  rcases (norm_nonneg (x - x_p)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · have hcs := real_inner_le_norm (g x) (x - x_p)
    exact le_of_mul_le_mul_right (by nlinarith [hrsi.2 x x_p hxp hdist]) hpos

/-- For an `L`-smooth function attaining value `fStar` on `globalMinSet f`, the `μ`-error bound
implies the `(μ ^ 2 / (2 * L))`-Polyak–Łojasiewicz condition. -/
theorem errorBound_implies_pl {L μ fStar : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hf : TauCeti.HasLipschitzGrad L f g)
    (hminVal : ∀ x_p ∈ globalMinSet f, f x_p = fStar) (heb : SatisfiesErrorBound μ f g) :
    SatisfiesPolyakLojasiewicz (μ ^ 2 / (2 * L)) fStar f g := by
  have hne := heb.nonempty_globalMinSet
  have hlow : ∀ x : H, fStar ≤ f x := fun x ↦ by
    obtain ⟨x₀, hx₀⟩ := hne; rw [← hminVal x₀ hx₀]; exact hx₀ (Set.mem_univ x)
  refine ⟨by have := heb.pos; positivity, fun x ↦ ⟨hlow x, ?_⟩⟩
  have hgap : 0 ≤ f x - fStar := sub_nonneg.mpr (hlow x)
  have hsqrt_le : Real.sqrt (2 * (f x - fStar) / L) ≤ Metric.infDist x (globalMinSet f) := by
    refine (Metric.le_infDist hne).mpr fun x_p hxp ↦ ?_
    have hq := hf.sub_le_half_mul_norm_sub_sq_of_isMin hxp x
    rw [hminVal x_p hxp, ← dist_eq_norm] at hq
    exact (Real.sqrt_le_sqrt ((div_le_iff₀ hL).mpr (by linarith))).trans_eq
      (Real.sqrt_sq dist_nonneg)
  have hquad_inf : f x - fStar ≤ L / 2 * Metric.infDist x (globalMinSet f) ^ 2 := by
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hsqrt_le
    rw [Real.mul_self_sqrt (by positivity), ← sq] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ L / 2)
    have hsimp : L / 2 * (2 * (f x - fStar) / L) = f x - fStar := by field_simp [hL.ne']
    linarith
  have heb_sq : μ ^ 2 * Metric.infDist x (globalMinSet f) ^ 2 ≤ ‖g x‖ ^ 2 := by
    have := mul_self_le_mul_self (mul_nonneg heb.pos.le Metric.infDist_nonneg) (heb.2.2 x)
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left hquad_inf
    (by have := heb.pos; positivity : 0 ≤ μ ^ 2 / (2 * L))
  have h2 : μ ^ 2 / (2 * L) * (L / 2 * Metric.infDist x (globalMinSet f) ^ 2) =
      (1 / 4 : ℝ) * (μ ^ 2 * Metric.infDist x (globalMinSet f) ^ 2) := by field_simp [hL.ne']; ring
  nlinarith [sq_nonneg ‖g x‖]

/-- **Sharp `PL → QG ∧ EB` Theorem in Complete Hilbert Spaces** (Karimi–Nutini–Schmidt 2016):
every smooth objective satisfying `SatisfiesPolyakLojasiewicz μ fStar f g` attains its global
minimum `fStar`, satisfies quadratic growth with the sharp constant `μ`, and satisfies the error
bound with the sharp constant `μ`. -/
theorem pl_implies_quadraticGrowth_and_errorBound [CompleteSpace H]
    {L μ fStar : ℝ} {f : H → ℝ} {g : H → H}
    (hf : TauCeti.HasLipschitzGrad L f g) (hpl : SatisfiesPolyakLojasiewicz μ fStar f g) :
    (globalMinSet f).Nonempty ∧
      (∀ x ∈ globalMinSet f, f x = fStar) ∧
      SatisfiesQuadraticGrowth μ fStar f ∧
      SatisfiesErrorBound μ f g := by
  have hμ := hpl.pos
  have hc : 0 < 1 / Real.sqrt (2 * μ) := one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hloj : ∀ x : H, fStar < f x →
      ENNReal.ofReal ((f x - fStar) ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal (1 / Real.sqrt (2 * μ)) *
          TauCeti.descendingSlope (fun z ↦ (f z : EReal)) x := fun x hgt ↦ by
    rw [(hf.hasFDerivAt x).descendingSlope_eq, ← ofReal_norm, innerSL_apply_norm,
      ← ENNReal.ofReal_mul hc.le]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.sqrt_eq_rpow, one_div_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)),
      ← Real.sqrt_mul (sub_nonneg.mpr hgt.le), ← Real.sqrt_sq (norm_nonneg (g x))]
    exact Real.sqrt_le_sqrt (by linarith [hpl.mul_sub_le x])
  have hpoint : ∀ x₀ : H, {z : H | f z ≤ fStar}.Nonempty ∧
      Metric.infDist x₀ {z : H | f z ≤ fStar} ≤
        2 / Real.sqrt (2 * μ) * Real.sqrt (f x₀ - fStar) := fun x₀ ↦ by
    obtain ⟨hne, hbd⟩ := TauCeti.nonempty_and_infDist_le_of_lojasiewicz
      (η := (f x₀ - fStar) + 1) hf.continuous.lowerSemicontinuous
      (by linarith [hpl.sub_nonneg x₀]) hc
      ⟨by norm_num, by norm_num⟩ (fun x hgt _ ↦ hloj x hgt) ⟨x₀, by linarith⟩
    have h0 := hbd x₀ (by linarith)
    rw [max_eq_left (hpl.sub_nonneg x₀), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, show (1 / Real.sqrt (2 * μ)) / (1 / 2 : ℝ) =
        2 / Real.sqrt (2 * μ) by ring] at h0
    exact ⟨hne, h0⟩
  have hne_sub : {z : H | f z ≤ fStar}.Nonempty := (hpoint 0).1
  have hset_eq : {z : H | f z ≤ fStar} = globalMinSet f := by
    ext z; refine ⟨fun hz y _ ↦ hz.trans (hpl.le_apply y), fun hz ↦ ?_⟩
    obtain ⟨w, hw⟩ := hne_sub; exact (hz (Set.mem_univ w)).trans hw
  have hne : (globalMinSet f).Nonempty := hset_eq ▸ hne_sub
  have hminVal : ∀ x ∈ globalMinSet f, f x = fStar := fun x hx ↦
    le_antisymm (by rwa [← hset_eq] at hx) (hpl.le_apply x)
  have hqg : SatisfiesQuadraticGrowth μ fStar f := by
    refine ⟨hμ, hne, fun x₀ ↦ ⟨hpl.le_apply x₀, ?_⟩⟩
    have hsq := mul_self_le_mul_self Metric.infDist_nonneg
      (show Metric.infDist x₀ (globalMinSet f) ≤ _ from hset_eq ▸ (hpoint x₀).2)
    have hsr := Real.mul_self_sqrt (by linarith : 0 ≤ 2 * μ)
    have hsg := Real.mul_self_sqrt (hpl.sub_nonneg x₀)
    have hrhs : (2 / Real.sqrt (2 * μ) * Real.sqrt (f x₀ - fStar)) *
        (2 / Real.sqrt (2 * μ) * Real.sqrt (f x₀ - fStar)) = 2 / μ * (f x₀ - fStar) := by
      have : Real.sqrt (2 * μ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      calc _ = (4 / (Real.sqrt (2 * μ) * Real.sqrt (2 * μ))) *
            (Real.sqrt (f x₀ - fStar) * Real.sqrt (f x₀ - fStar)) := by ring
        _ = (4 / (2 * μ)) * (f x₀ - fStar) := by rw [hsr, hsg]
        _ = 2 / μ * (f x₀ - fStar) := by field_simp [hμ.ne']; ring
    rw [← sq, hrhs] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ μ / 2)
    have hcan : μ / 2 * (2 / μ * (f x₀ - fStar)) = f x₀ - fStar := by field_simp [hμ.ne']
    linarith
  exact ⟨hne, hminVal, hqg, ⟨hμ, hne, fun x ↦
    le_of_sq_le_sq (by nlinarith [(hqg.2.2 x).2, hpl.mul_sub_le x]) (norm_nonneg _)⟩⟩

/-- **Bidirectional Equivalence `PL ↔ EB` up to constants**: for an `L`-smooth function attaining
a global minimum `xStar` on a complete Hilbert space, the Polyak–Łojasiewicz condition and the
error bound condition are equivalent up to constants depending on `L`. -/
theorem pl_iff_errorBound_up_to_constants [CompleteSpace H]
    {L : ℝ} {f : H → ℝ} {g : H → H} {xStar : H}
    (hL : 0 < L) (hf : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f Set.univ xStar) :
    (∃ μ : ℝ, SatisfiesPolyakLojasiewicz μ (f xStar) f g) ↔
      (∃ μ : ℝ, SatisfiesErrorBound μ f g) :=
  ⟨fun ⟨μ, hpl⟩ ↦ ⟨μ, (pl_implies_quadraticGrowth_and_errorBound hf hpl).2.2.2⟩,
    fun ⟨μ, heb⟩ ↦ ⟨μ ^ 2 / (2 * L), errorBound_implies_pl hL hf
      (fun _ hxp ↦ le_antisymm (hxp (Set.mem_univ xStar)) (hmin (Set.mem_univ _))) heb⟩⟩

/-- **Karimi–Nutini–Schmidt (2016) Regularity Hierarchy**: for an `L`-smooth objective on a
complete real Hilbert space, strong convexity implies essential strong convexity, which implies
weak strong convexity, which implies the restricted secant inequality, which implies the error
bound (under metric projection onto minimizers); the error bound and Polyak–Łojasiewicz condition
are equivalent up to smoothness constants, and PL implies both quadratic growth and the error
bound with sharp constants. -/
theorem karimiNutiniSchmidt_hierarchy [CompleteSpace H]
    {L : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hf : TauCeti.HasLipschitzGrad L f g) :
    (∀ μ : ℝ, 0 < μ → StrongConvexOn Set.univ μ f →
      SatisfiesEssentialStrongConvexity μ f g) ∧
    (∀ μ : ℝ, SatisfiesEssentialStrongConvexity μ f g →
      SatisfiesWeakStrongConvexity μ f g) ∧
    (∀ μ : ℝ, SatisfiesWeakStrongConvexity μ f g →
      SatisfiesRestrictedSecant (μ / 2) f g) ∧
    (∀ μ : ℝ,
      (∀ x : H, ∃ x_p ∈ globalMinSet f,
        ‖x - x_p‖ = Metric.infDist x (globalMinSet f)) →
      SatisfiesRestrictedSecant μ f g →
      SatisfiesErrorBound μ f g) ∧
    (∀ μ fStar : ℝ,
      (∀ x_p ∈ globalMinSet f, f x_p = fStar) →
      SatisfiesErrorBound μ f g →
      SatisfiesPolyakLojasiewicz (μ ^ 2 / (2 * L)) fStar f g) ∧
    (∀ μ fStar : ℝ, SatisfiesPolyakLojasiewicz μ fStar f g →
      (globalMinSet f).Nonempty ∧
        (∀ x ∈ globalMinSet f, f x = fStar) ∧
        SatisfiesQuadraticGrowth μ fStar f ∧
        SatisfiesErrorBound μ f g) ∧
    (∀ xStar : H, IsMinOn f Set.univ xStar →
      ((∃ μ : ℝ, SatisfiesPolyakLojasiewicz μ (f xStar) f g) ↔
        (∃ μ : ℝ, SatisfiesErrorBound μ f g))) :=
  ⟨fun _ hμ hc ↦ strongConvex_implies_essentialStrongConvex hμ hc hf.hasFDerivAt,
    fun _ ↦ essentialStrongConvex_implies_weakStrongConvex,
    fun _ ↦ weakStrongConvex_implies_restrictedSecant,
    fun _ ↦ restrictedSecant_implies_errorBound,
    fun _ _ hv heb ↦ errorBound_implies_pl hL hf hv heb,
    fun _ _ hpl ↦ pl_implies_quadraticGrowth_and_errorBound hf hpl,
    fun _ hm ↦ pl_iff_errorBound_up_to_constants hL hf hm⟩

/-- One-step smooth descent inequality for a gradient step `x - η • g x`. -/
private theorem gd_one_step_descent {L η : ℝ} {f : H → ℝ} {g : H → H}
    (hf : TauCeti.HasLipschitzGrad L f g) (x : H) :
    f (x - η • g x) ≤ f x - η * (1 - L * η / 2) * ‖g x‖ ^ 2 := by
  have hsm := hf.apply_le_add_inner_add_div_norm_sq x (x - η • g x)
  rw [show x - η • g x - x = -(η • g x) by abel, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hsm
  linarith

/-- Global linear convergence of constant-stepsize gradient descent for any stepsize
`0 < η ≤ 1 / L` under `L`-smoothness and the `μ`-PL condition. -/
theorem polyakLojasiewicz_gradDescent_globalLinearRate_of_stepsize
    {L μ fStar η : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hf : TauCeti.HasLipschitzGrad L f g)
    (hpl : SatisfiesPolyakLojasiewicz μ fStar f g)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / L) (x₀ : H) (k : ℕ) :
    f (gdIter g η x₀ k) - fStar ≤ (1 - μ * η) ^ k * (f x₀ - fStar) := by
  have hLη : L * η ≤ 1 :=
    (mul_le_mul_of_nonneg_left hη_le hL.le).trans_eq (mul_one_div_cancel hL.ne')
  have hstep : ∀ x : H, f (x - η • g x) - fStar ≤ (1 - μ * η) * (f x - fStar) := fun x ↦ by
    have := mul_le_mul_of_nonneg_right (by nlinarith : η / 2 ≤ η * (1 - L * η / 2))
      (sq_nonneg ‖g x‖)
    nlinarith [gd_one_step_descent (η := η) hf x, hpl.mul_sub_le x]
  rcases (hpl.le_apply x₀).eq_or_lt with hEq | hLt
  · have hconst : ∀ n : ℕ, f (gdIter g η x₀ n) = fStar := fun n ↦ by
      induction n with
      | zero => simp [hEq]
      | succ n ih =>
        rw [gdIter_succ]; have hs := hstep (gdIter g η x₀ n); rw [ih, sub_self, mul_zero] at hs
        linarith [hpl.le_apply (gdIter g η x₀ n - η • g (gdIter g η x₀ n))]
    rw [hconst k, hEq, sub_self, mul_zero]
  · have hq : 0 ≤ 1 - μ * η := by
      nlinarith [hstep x₀, hpl.sub_nonneg (x₀ - η • g x₀), sub_pos.mpr hLt]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [gdIter_succ, pow_succ']
      calc f (gdIter g η x₀ k - η • g (gdIter g η x₀ k)) - fStar
          ≤ (1 - μ * η) * ((1 - μ * η) ^ k * (f x₀ - fStar)) :=
            (hstep _).trans (mul_le_mul_of_nonneg_left ih hq)
        _ = (1 - μ * η) * (1 - μ * η) ^ k * (f x₀ - fStar) := by ring

/-- **Global linear convergence of gradient descent under the PL condition**: for an `L`-smooth
objective satisfying `SatisfiesPolyakLojasiewicz μ fStar f g`, gradient descent with stepsize
`η = 1 / L` achieves `f (x_k) - fStar ≤ (1 - μ / L) ^ k * (f x₀ - fStar)` for every `k : ℕ`. -/
theorem polyakLojasiewicz_gradDescent_globalLinearRate
    {L μ fStar : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hf : TauCeti.HasLipschitzGrad L f g)
    (hpl : SatisfiesPolyakLojasiewicz μ fStar f g) (x₀ : H) (k : ℕ) :
    f (gdIter g (1 / L) x₀ k) - fStar ≤ (1 - μ / L) ^ k * (f x₀ - fStar) := by
  simpa only [mul_one_div] using polyakLojasiewicz_gradDescent_globalLinearRate_of_stepsize
    hL hf hpl (one_div_pos.mpr hL) le_rfl x₀ k

end PolyakLojasiewiczHierarchy

section LinearCompositionPL

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Chain rule for the gradient of a composition `x ↦ h (A x)` with a continuous linear map `A`
between complete real Hilbert spaces. -/
theorem hasFDerivAt_comp_clm_adjoint [CompleteSpace H₁] [CompleteSpace H₂]
    {h : H₂ → ℝ} {gh : H₂ → H₂} (A : H₁ →L[ℝ] H₂) {x : H₁}
    (hd : HasFDerivAt h (innerSL ℝ (gh (A x))) (A x)) :
    HasFDerivAt (fun u : H₁ ↦ h (A u)) (innerSL ℝ (A.adjoint (gh (A x)))) x := by
  have heq : (innerSL ℝ (gh (A x))).comp A = innerSL ℝ (A.adjoint (gh (A x))) := by
    ext v; exact (ContinuousLinearMap.adjoint_inner_left A v (gh (A x))).symm
  rw [← heq]; exact hd.comp x A.hasFDerivAt

/-- Smoothness preservation under composition with a continuous linear map `A : H₁ →L[ℝ] H₂`. -/
theorem hasLipschitzGrad_comp_clm [CompleteSpace H₁] [CompleteSpace H₂]
    {L : ℝ} {h : H₂ → ℝ} {gh : H₂ → H₂} (A : H₁ →L[ℝ] H₂)
    (hh : TauCeti.HasLipschitzGrad L h gh) :
    TauCeti.HasLipschitzGrad (L * ‖A‖ ^ 2)
      (fun x : H₁ ↦ h (A x)) (fun x : H₁ ↦ A.adjoint (gh (A x))) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨mul_nonneg hh.nonneg (sq_nonneg _),
    fun x ↦ hasFDerivAt_comp_clm_adjoint A (hh.hasFDerivAt (A x)), fun x y ↦ ?_⟩
  have h1 : ‖A.adjoint (gh (A x)) - A.adjoint (gh (A y))‖ ≤ ‖A‖ * ‖gh (A x) - gh (A y)‖ := by
    rw [← map_sub, ← ContinuousLinearMap.adjoint.norm_map A]; exact A.adjoint.le_opNorm _
  have h3 : ‖A x - A y‖ ≤ ‖A‖ * ‖x - y‖ := by rw [← map_sub]; exact A.le_opNorm _
  calc ‖A.adjoint (gh (A x)) - A.adjoint (gh (A y))‖ ≤ ‖A‖ * (L * (‖A‖ * ‖x - y‖)) :=
        h1.trans (mul_le_mul_of_nonneg_left
          ((hh.lipschitz _ _).trans (mul_le_mul_of_nonneg_left h3 hh.nonneg)) (norm_nonneg _))
    _ = L * ‖A‖ ^ 2 * ‖x - y‖ := by ring

/-- **PL invariance under continuous linear maps with an adjoint lower bound**: on complete real
Hilbert spaces, if `h` satisfies `μ`-PL and `σ * ‖gh (A x)‖ ≤ ‖A.adjoint (gh (A x))‖` for all
`x`, then `x ↦ h (A x)` satisfies `(μ * σ ^ 2)`-PL with gradient `x ↦ A.adjoint (gh (A x))`. -/
theorem satisfiesPolyakLojasiewicz_comp_clm_of_adjoint_bound [CompleteSpace H₁] [CompleteSpace H₂]
    {μ fStar σ : ℝ} {h : H₂ → ℝ} {gh : H₂ → H₂} (A : H₁ →L[ℝ] H₂)
    (hσ : 0 < σ) (hpl : SatisfiesPolyakLojasiewicz μ fStar h gh)
    (hadj : ∀ x : H₁, σ * ‖gh (A x)‖ ≤ ‖A.adjoint (gh (A x))‖) :
    SatisfiesPolyakLojasiewicz (μ * σ ^ 2) fStar
      (fun x : H₁ ↦ h (A x)) (fun x : H₁ ↦ A.adjoint (gh (A x))) := by
  refine ⟨mul_pos hpl.pos (sq_pos_of_pos hσ), fun x ↦ ⟨hpl.le_apply (A x), ?_⟩⟩
  have hsq : (σ * ‖gh (A x)‖) ^ 2 ≤ ‖A.adjoint (gh (A x))‖ ^ 2 := by
    nlinarith [hadj x, mul_nonneg hσ.le (norm_nonneg (gh (A x)))]
  have hmul := mul_le_mul_of_nonneg_left (hpl.mul_sub_le (A x)) (sq_nonneg σ)
  nlinarith

/-- **Karimi–Nutini–Schmidt (2016) linear-composition invariance of PL**: on finite-dimensional
real Hilbert spaces, for ANY continuous linear map `A : H₁ →L[ℝ] H₂` (possibly neither injective
nor surjective) and any `μ`-strongly convex differentiable `h : H₂ → ℝ`, if `x ↦ h (A x)` attains
its global minimum `fStar` on `H₁`, then `x ↦ h (A x)` satisfies `SatisfiesPolyakLojasiewicz`
for some `μ' > 0`. -/
theorem satisfiesPolyakLojasiewicz_comp_linearMap_of_strongConvex
    [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂]
    {μ fStar : ℝ} {h : H₂ → ℝ} {gh : H₂ → H₂} (A : H₁ →L[ℝ] H₂)
    (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ h)
    (hd : ∀ y : H₂, HasFDerivAt h (innerSL ℝ (gh y)) y)
    (hmin : ∃ xStar : H₁, h (A xStar) = fStar ∧ ∀ x : H₁, fStar ≤ h (A x)) :
    ∃ μ' : ℝ, 0 < μ' ∧ SatisfiesPolyakLojasiewicz μ' fStar
      (fun x : H₁ ↦ h (A x)) (fun x : H₁ ↦ A.adjoint (gh (A x))) := by
  obtain ⟨xStar, hxStar_eq, hxStar_le⟩ := hmin
  let V : Submodule ℝ H₂ := LinearMap.range A.toLinearMap
  have : FiniteDimensional ℝ V := Submodule.finiteDimensional_of_le (le_top : V ≤ ⊤)
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  let T : V →L[ℝ] H₁ := A.adjoint.comp V.subtypeL
  have hT_ker : T.toLinearMap.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv; obtain ⟨u, hu⟩ := v.2
    have hsq : ‖(v : H₂)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      calc ⟪(v : H₂), (v : H₂)⟫ = ⟪(v : H₂), A u⟫ := by rw [← hu]; rfl
        _ = ⟪A.adjoint (v : H₂), u⟫ := (ContinuousLinearMap.adjoint_inner_left A u (v : H₂)).symm
        _ = 0 := by rw [show A.adjoint (v : H₂) = 0 from hv, inner_zero_left]
    exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  obtain ⟨K, hK_pos, hK_anti⟩ := T.toLinearMap.exists_antilipschitzWith hT_ker
  set σ : ℝ := (K : ℝ)⁻¹
  have hK_real : (0 : ℝ) < (K : ℝ) := NNReal.coe_pos.mpr hK_pos
  have hσ_pos : 0 < σ := inv_pos.mpr hK_real
  have hT_bound : ∀ v : V, σ * ‖(v : H₂)‖ ≤ ‖A.adjoint (v : H₂)‖ := fun v ↦ by
    have hdist := hK_anti.le_mul_dist v 0; simp only [dist_zero_right, map_zero] at hdist
    have hmul := mul_le_mul_of_nonneg_left
      (show ‖(v : H₂)‖ ≤ (K : ℝ) * ‖A.adjoint (v : H₂)‖ from hdist) hσ_pos.le
    have hcan : σ * ((K : ℝ) * ‖A.adjoint (v : H₂)‖) = ‖A.adjoint (v : H₂)‖ := by
      dsimp [σ]; field_simp [hK_real.ne']
    linarith
  have hadj_orth : ∀ w : H₂, w ∈ Vᗮ → A.adjoint w = 0 := fun w hw ↦ by
    apply ext_inner_right ℝ; intro u
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left, real_inner_comm]
    exact hw (A u) ⟨u, rfl⟩
  refine ⟨μ * σ ^ 2, mul_pos hμ (sq_pos_of_pos hσ_pos),
    mul_pos hμ (sq_pos_of_pos hσ_pos), fun x ↦ ⟨hxStar_le x, ?_⟩⟩
  set v : V := V.orthogonalProjectionOnto (gh (A x))
  have horth : gh (A x) - (v : H₂) ∈ Vᗮ := by
    simp [v, Submodule.coe_orthogonalProjectionOnto_apply]
  have hadj_eq : A.adjoint (gh (A x)) = A.adjoint (v : H₂) :=
    sub_eq_zero.mp (by rw [← map_sub]; exact hadj_orth _ horth)
  have hsc := hconv.add_inner_add_half_le_of_hasFDerivAt (hd (A x)) (A xStar)
  have hinner_eq : ⟪gh (A x), A xStar - A x⟫ = ⟪(v : H₂), A xStar - A x⟫ := by
    have h0 : ⟪gh (A x) - (v : H₂), A xStar - A x⟫ = 0 := by
      rw [real_inner_comm]; exact horth (A xStar - A x) ⟨xStar - x, map_sub A xStar x⟩
    rwa [inner_sub_left, sub_eq_zero] at h0
  rw [hinner_eq, hxStar_eq] at hsc
  have hcs : -⟪(v : H₂), A xStar - A x⟫ ≤ ‖(v : H₂)‖ * ‖A xStar - A x‖ := by
    linarith [abs_real_inner_le_norm (v : H₂) (A xStar - A x),
      neg_abs_le ⟪(v : H₂), A xStar - A x⟫]
  have hpl_v : μ * (h (A x) - fStar) ≤ (1 / 2 : ℝ) * ‖(v : H₂)‖ ^ 2 := by
    nlinarith [sq_nonneg (μ * ‖A xStar - A x‖ - ‖(v : H₂)‖)]
  have hσv : (σ * ‖(v : H₂)‖) ^ 2 ≤ ‖A.adjoint (gh (A x))‖ ^ 2 := by
    rw [hadj_eq]; nlinarith [hT_bound v, mul_nonneg hσ_pos.le (norm_nonneg (v : H₂))]
  have hmul := mul_le_mul_of_nonneg_left hpl_v (sq_nonneg σ)
  nlinarith

end LinearCompositionPL

/-! ## Section 2: Attouch–Bolte–Svaiter Abstract Kurdyka–Łojasiewicz Convergence -/

section AbstractKLConvergence

section KLPredicates
variable {H : Type*}

/-- **Kurdyka–Łojasiewicz desingularization condition along a sequence**: `0 < c`, `0 ≤ θ < 1`,
`fStar ≤ f (x k)` for all `k`, and `(f (x k) - fStar) ^ θ ≤ c * w k` whenever `fStar < f (x k)`.
Here `w k ≥ 0` models the gradient norm `‖g (x k)‖` or subdifferential distance
`dist (0, ∂F (x k))`. -/
def IsKLDesingularizedAt (f : H → ℝ) (w : ℕ → ℝ) (x : ℕ → H) (fStar c θ : ℝ) : Prop :=
  0 < c ∧ 0 ≤ θ ∧ θ < 1 ∧
    ∀ k : ℕ, fStar ≤ f (x k) ∧ (fStar < f (x k) → (f (x k) - fStar) ^ θ ≤ c * w k)

/-- Defining equality for `IsKLDesingularizedAt`. -/
theorem isKLDesingularizedAt_def (f : H → ℝ) (w : ℕ → ℝ) (x : ℕ → H) (fStar c θ : ℝ) :
    IsKLDesingularizedAt f w x fStar c θ = (0 < c ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ k : ℕ, fStar ≤ f (x k) ∧ (fStar < f (x k) → (f (x k) - fStar) ^ θ ≤ c * w k)) := by rfl

/-- Characterization of `IsKLDesingularizedAt`. -/
theorem isKLDesingularizedAt_iff {f : H → ℝ} {w : ℕ → ℝ} {x : ℕ → H}
    {fStar c θ : ℝ} : IsKLDesingularizedAt f w x fStar c θ ↔ 0 < c ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ k : ℕ, fStar ≤ f (x k) ∧ (fStar < f (x k) → (f (x k) - fStar) ^ θ ≤ c * w k) := by rfl

section KLAPI
variable {f : H → ℝ} {w : ℕ → ℝ} {x : ℕ → H} {fStar c θ : ℝ}
/-- Positivity of the KL constant. -/
theorem IsKLDesingularizedAt.c_pos (h : IsKLDesingularizedAt f w x fStar c θ) : 0 < c := h.1

/-- Nonnegativity of the KL exponent. -/
theorem IsKLDesingularizedAt.theta_nonneg (h : IsKLDesingularizedAt f w x fStar c θ) : 0 ≤ θ :=
  h.2.1

/-- Upper bound `θ < 1` on the KL exponent. -/
theorem IsKLDesingularizedAt.theta_lt_one (h : IsKLDesingularizedAt f w x fStar c θ) : θ < 1 :=
  h.2.2.1

/-- Lower bound `fStar ≤ f (x k)` along the sequence. -/
theorem IsKLDesingularizedAt.le_apply (h : IsKLDesingularizedAt f w x fStar c θ) (k : ℕ) :
    fStar ≤ f (x k) := (h.2.2.2 k).1

/-- KL inequality at any iterate with strictly positive suboptimality. -/
theorem IsKLDesingularizedAt.rpow_le (h : IsKLDesingularizedAt f w x fStar c θ) {k : ℕ}
    (hk : fStar < f (x k)) : (f (x k) - fStar) ^ θ ≤ c * w k := (h.2.2.2 k).2 hk
end KLAPI

variable [NormedAddCommGroup H]

/-- **Sufficient decrease condition (H1 of Attouch–Bolte–Svaiter)**:
`0 < a` and `f (x (k + 1)) + a * ‖x (k + 1) - x k‖ ^ 2 ≤ f (x k)` for all `k`. -/
def HasSufficientDecrease (f : H → ℝ) (x : ℕ → H) (a : ℝ) : Prop :=
  0 < a ∧ ∀ k : ℕ, f (x (k + 1)) + a * ‖x (k + 1) - x k‖ ^ 2 ≤ f (x k)

/-- Defining equality for `HasSufficientDecrease`. -/
theorem hasSufficientDecrease_def (f : H → ℝ) (x : ℕ → H) (a : ℝ) :
    HasSufficientDecrease f x a =
      (0 < a ∧ ∀ k : ℕ, f (x (k + 1)) + a * ‖x (k + 1) - x k‖ ^ 2 ≤ f (x k)) := by rfl

/-- Characterization of `HasSufficientDecrease`. -/
theorem hasSufficientDecrease_iff {f : H → ℝ} {x : ℕ → H} {a : ℝ} :
    HasSufficientDecrease f x a ↔
      0 < a ∧ ∀ k : ℕ, f (x (k + 1)) + a * ‖x (k + 1) - x k‖ ^ 2 ≤ f (x k) := by rfl

section DecAPI
variable {f : H → ℝ} {x : ℕ → H} {a : ℝ}
/-- Positivity of the sufficient decrease constant. -/
theorem HasSufficientDecrease.a_pos (h : HasSufficientDecrease f x a) : 0 < a := h.1

/-- Sufficient decrease step bound. -/
theorem HasSufficientDecrease.step (h : HasSufficientDecrease f x a) (k : ℕ) :
    f (x (k + 1)) + a * ‖x (k + 1) - x k‖ ^ 2 ≤ f (x k) := h.2 k

/-- Monotone decrease of objective values under `HasSufficientDecrease`. -/
theorem HasSufficientDecrease.antitone (h : HasSufficientDecrease f x a) :
    Antitone (fun k : ℕ ↦ f (x k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    linarith [h.step k, mul_nonneg h.a_pos.le (sq_nonneg ‖x (k + 1) - x k‖)]
end DecAPI

/-- **Relative error condition (H2 of Attouch–Bolte–Svaiter)**:
`0 < b` and `0 ≤ w (k + 1) ≤ b * ‖x (k + 1) - x k‖` for all `k`. -/
def HasRelativeError (w : ℕ → ℝ) (x : ℕ → H) (b : ℝ) : Prop :=
  0 < b ∧ ∀ k : ℕ, 0 ≤ w (k + 1) ∧ w (k + 1) ≤ b * ‖x (k + 1) - x k‖

/-- Defining equality for `HasRelativeError`. -/
theorem hasRelativeError_def (w : ℕ → ℝ) (x : ℕ → H) (b : ℝ) :
    HasRelativeError w x b =
      (0 < b ∧ ∀ k : ℕ, 0 ≤ w (k + 1) ∧ w (k + 1) ≤ b * ‖x (k + 1) - x k‖) := by rfl

/-- Characterization of `HasRelativeError`. -/
theorem hasRelativeError_iff {w : ℕ → ℝ} {x : ℕ → H} {b : ℝ} :
    HasRelativeError w x b ↔
      0 < b ∧ ∀ k : ℕ, 0 ≤ w (k + 1) ∧ w (k + 1) ≤ b * ‖x (k + 1) - x k‖ := by rfl

section ErrAPI
variable {w : ℕ → ℝ} {x : ℕ → H} {b : ℝ}
/-- Positivity of the relative error constant. -/
theorem HasRelativeError.b_pos (h : HasRelativeError w x b) : 0 < b := h.1

/-- Nonnegativity of `w (k + 1)` under `HasRelativeError`. -/
theorem HasRelativeError.nonneg (h : HasRelativeError w x b) (k : ℕ) : 0 ≤ w (k + 1) := (h.2 k).1

/-- Relative error bound `w (k + 1) ≤ b * ‖x (k + 1) - x k‖`. -/
theorem HasRelativeError.bound (h : HasRelativeError w x b) (k : ℕ) :
    w (k + 1) ≤ b * ‖x (k + 1) - x k‖ := (h.2 k).2
end ErrAPI
end KLPredicates

/-- Concavity inequality for the Łojasiewicz desingularizing function
`φ(s) = (c / (1 - θ)) * s ^ (1 - θ)`: for `0 < c`, `0 ≤ θ < 1`, `0 ≤ s₂ ≤ s₁`, and `0 < s₁`,
`c * s₁ ^ (-θ) * (s₁ - s₂) ≤ φ(s₁) - φ(s₂)`. -/
theorem klDesingularizing_mul_sub_le {c θ s₁ s₂ : ℝ}
    (hc : 0 < c) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hs₂ : 0 ≤ s₂) (hs₂₁ : s₂ ≤ s₁) (hs₁ : 0 < s₁) :
    c * s₁ ^ (-θ) * (s₁ - s₂) ≤
      c / (1 - θ) * s₁ ^ (1 - θ) - c / (1 - θ) * s₂ ^ (1 - θ) := by
  have hmul := (TauCeti.isDesingularizingOn_lojasiewiczProfile (η := s₁ + 1) (by linarith) hc
    ⟨hθ0, hθ1⟩).mul_sub_le_sub hs₂ hs₂₁ (by linarith) hs₁
  rwa [TauCeti.deriv_lojasiewiczProfile hθ1 hs₁,
    TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ1 hs₁.le,
    TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ1 hs₂] at hmul

private theorem stationary_of_eq_fStar {H : Type*} [NormedAddCommGroup H]
    {f : H → ℝ} {x : ℕ → H} {a fStar : ℝ}
    (hdec : HasSufficientDecrease f x a) (hlow : ∀ k : ℕ, fStar ≤ f (x k))
    {K : ℕ} (hK : f (x K) = fStar) :
    ∀ k : ℕ, K ≤ k → f (x k) = fStar ∧ x k = x K := by
  intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => exact ⟨hK, rfl⟩
  | succ m ih =>
    have ih' := ih (Nat.le_add_right K m)
    have hstep := hdec.step (K + m); rw [ih'.1] at hstep
    have hnorm0 : ‖x (K + m + 1) - x (K + m)‖ ^ 2 = 0 :=
      le_antisymm (by nlinarith [hdec.a_pos, hlow (K + m + 1)]) (sq_nonneg _)
    have hxeq : x (K + m + 1) = x (K + m) :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
    rw [hnorm0, mul_zero, add_zero] at hstep
    exact ⟨le_antisymm hstep (hlow _), hxeq.trans ih'.2⟩

/-- **Core Attouch–Bolte–Svaiter one-step inequality**: at every index `k : ℕ`,
`2 * ‖x (k + 2) - x (k + 1)‖ ≤ ‖x (k + 1) - x k‖ + (b / a) * (φ (r (k + 1)) - φ (r (k + 2)))`,
where `r j = f (x j) - fStar` and `φ(s) = (c / (1 - θ)) * s ^ (1 - θ)`. -/
theorem abs_kl_step_bound {H : Type*} [NormedAddCommGroup H]
    {f : H → ℝ} {w : ℕ → ℝ} {x : ℕ → H} {a b fStar c θ : ℝ}
    (hdec : HasSufficientDecrease f x a) (herr : HasRelativeError w x b)
    (hkl : IsKLDesingularizedAt f w x fStar c θ) (k : ℕ) :
    2 * ‖x (k + 2) - x (k + 1)‖ ≤
      ‖x (k + 1) - x k‖ +
        (b / a) * (c / (1 - θ) * (f (x (k + 1)) - fStar) ^ (1 - θ) -
          c / (1 - θ) * (f (x (k + 2)) - fStar) ^ (1 - θ)) := by
  rcases (hkl.le_apply (k + 1)).eq_or_lt with hEq | hLt
  · have hstat := stationary_of_eq_fStar hdec hkl.le_apply hEq.symm (k + 2) (Nat.le_succ _)
    rw [sub_eq_zero.mpr hstat.2, norm_zero, mul_zero, hstat.1, ← hEq, sub_self, mul_zero, add_zero]
    exact norm_nonneg _
  · set r₁ : ℝ := f (x (k + 1)) - fStar; set r₂ : ℝ := f (x (k + 2)) - fStar
    have hr₁ : 0 < r₁ := sub_pos.mpr hLt
    have hr₂ : 0 ≤ r₂ := sub_nonneg.mpr (hkl.le_apply (k + 2))
    have hr₂₁ : r₂ ≤ r₁ := by
      have := mul_nonneg hdec.a_pos.le (sq_nonneg ‖x (k + 2) - x (k + 1)‖)
      dsimp [r₁, r₂]; linarith [hdec.step (k + 1)]
    have hconc := klDesingularizing_mul_sub_le hkl.c_pos hkl.theta_nonneg hkl.theta_lt_one
      hr₂ hr₂₁ hr₁
    have hrpow_neg_pos : 0 < r₁ ^ (-θ) := Real.rpow_pos_of_pos hr₁ (-θ)
    have hone_le : 1 ≤ c * r₁ ^ (-θ) * (b * ‖x (k + 1) - x k‖) := by
      have hmul := mul_le_mul_of_nonneg_right
        ((hkl.rpow_le hLt).trans (mul_le_mul_of_nonneg_left (herr.bound k) hkl.c_pos.le))
        hrpow_neg_pos.le
      have hprod : r₁ ^ θ * r₁ ^ (-θ) = 1 := by
        rw [← Real.rpow_add hr₁, add_neg_cancel, Real.rpow_zero]
      linarith
    have hdiff_le : ‖x (k + 2) - x (k + 1)‖ ^ 2 ≤ (1 / a) * (r₁ - r₂) := by
      have h1 : a * ‖x (k + 2) - x (k + 1)‖ ^ 2 ≤ r₁ - r₂ := by
        dsimp [r₁, r₂]; linarith [hdec.step (k + 1)]
      have h2 := mul_le_mul_of_nonneg_left h1 (one_div_pos.mpr hdec.a_pos).le
      rwa [← mul_assoc, one_div_mul_cancel hdec.a_pos.ne', one_mul] at h2
    set u : ℝ := ‖x (k + 1) - x k‖
    set v : ℝ := (b / a) * (c / (1 - θ) * r₁ ^ (1 - θ) - c / (1 - θ) * r₂ ^ (1 - θ))
    have hsq_le : ‖x (k + 2) - x (k + 1)‖ ^ 2 ≤ u * v := by
      calc ‖x (k + 2) - x (k + 1)‖ ^ 2 ≤ (c * r₁ ^ (-θ) * (b * u)) * ((1 / a) * (r₁ - r₂)) :=
            (by linarith : _ ≤ 1 * ((1 / a) * (r₁ - r₂))).trans (mul_le_mul_of_nonneg_right
              hone_le (mul_nonneg (one_div_pos.mpr hdec.a_pos).le (sub_nonneg.mpr hr₂₁)))
        _ = u * ((b / a) * (c * r₁ ^ (-θ) * (r₁ - r₂))) := by ring
        _ ≤ u * v := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hconc (div_pos herr.b_pos hdec.a_pos).le) (norm_nonneg _)
    have hv_nonneg : 0 ≤ v := mul_nonneg (div_pos herr.b_pos hdec.a_pos).le
      ((mul_nonneg (mul_nonneg hkl.c_pos.le hrpow_neg_pos.le) (sub_nonneg.mpr hr₂₁)).trans hconc)
    exact le_of_sq_le_sq (by nlinarith [sq_nonneg (u - v)]) (add_nonneg (norm_nonneg _) hv_nonneg)

private theorem abs_kl_partial_tail_sum {H : Type*} [NormedAddCommGroup H]
    {f : H → ℝ} {w : ℕ → ℝ} {x : ℕ → H} {a b fStar c θ : ℝ}
    (hdec : HasSufficientDecrease f x a) (herr : HasRelativeError w x b)
    (hkl : IsKLDesingularizedAt f w x fStar c θ) (m N : ℕ) :
    ∑ j ∈ Finset.range N, ‖x (m + j + 2) - x (m + j + 1)‖ ≤
      ‖x (m + 1) - x m‖ + (b / a) * (c / (1 - θ) * (f (x (m + 1)) - fStar) ^ (1 - θ)) := by
  let d : ℕ → ℝ := fun k ↦ ‖x (k + 1) - x k‖
  let φ : ℕ → ℝ := fun k ↦ c / (1 - θ) * (f (x k) - fStar) ^ (1 - θ)
  have hsum : ∑ j ∈ Finset.range N, d (m + j + 1) ≤
      (∑ j ∈ Finset.range N, (d (m + j) - d (m + j + 1))) +
        (b / a) * ∑ j ∈ Finset.range N, (φ (m + j + 1) - φ (m + j + 2)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by
      have hs := abs_kl_step_bound hdec herr hkl (m + j); dsimp [d, φ]; linarith
  have htel1 : ∑ j ∈ Finset.range N, (d (m + j) - d (m + j + 1)) = d m - d (m + N) := by
    simpa [Nat.add_assoc] using Finset.sum_range_sub' (fun j ↦ d (m + j)) N
  have htel2 :
      ∑ j ∈ Finset.range N, (φ (m + j + 1) - φ (m + j + 2)) = φ (m + 1) - φ (m + N + 1) := by
    simpa [Nat.add_assoc] using Finset.sum_range_sub' (fun j ↦ φ (m + j + 1)) N
  have hφ_nn : 0 ≤ φ (m + N + 1) := mul_nonneg (div_pos hkl.c_pos (sub_pos.mpr hkl.theta_lt_one)).le
    (Real.rpow_nonneg (sub_nonneg.mpr (hkl.le_apply _)) _)
  rw [htel1, htel2] at hsum
  nlinarith [norm_nonneg (x (m + N + 1) - x (m + N)), div_pos herr.b_pos hdec.a_pos]

/-- **Attouch–Bolte–Svaiter finite-length and convergence theorem**: under sufficient decrease,
relative error, and KL desingularization in a Banach space, the step lengths are summable, the
sequence converges to a limit `xStar`, and the tail sum satisfies the explicit bound
`∑' j, ‖x (k + j + 2) - x (k + j + 1)‖ ≤ ‖x (k + 1) - x k‖ + (b / a) * φ (f (x (k + 1)) - fStar)`
for `φ(s) = (c / (1 - θ)) * s ^ (1 - θ)`. -/
theorem abs_kl_finite_length {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    {f : H → ℝ} {w : ℕ → ℝ} {x : ℕ → H} {a b fStar c θ : ℝ}
    (hdec : HasSufficientDecrease f x a) (herr : HasRelativeError w x b)
    (hkl : IsKLDesingularizedAt f w x fStar c θ) :
    Summable (fun k : ℕ ↦ ‖x (k + 1) - x k‖) ∧
      ∃ xStar : H, Filter.Tendsto x Filter.atTop (nhds xStar) ∧
        (∀ k : ℕ, ‖x k - xStar‖ ≤ ∑' j : ℕ, ‖x (k + j + 1) - x (k + j)‖) ∧
        (∀ k : ℕ, ∑' j : ℕ, ‖x (k + j + 2) - x (k + j + 1)‖ ≤
          ‖x (k + 1) - x k‖ +
            (b / a) * (c / (1 - θ) * (f (x (k + 1)) - fStar) ^ (1 - θ))) := by
  have hsum : Summable (fun k : ℕ ↦ ‖x (k + 1) - x k‖) := by
    rw [← summable_nat_add_iff 1]
    exact summable_of_sum_range_le (fun _ ↦ norm_nonneg _)
      (fun N ↦ by simpa using abs_kl_partial_tail_sum hdec herr hkl 0 N)
  have hcauchy : CauchySeq x :=
    cauchySeq_of_summable_dist (by simpa [dist_eq_norm, norm_sub_rev] using hsum)
  obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨hsum, xStar, hxStar, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hsum_tail : Summable (fun j : ℕ ↦ ‖x (k + j + 1) - x (k + j)‖) := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (summable_nat_add_iff k).mpr hsum
    have hlim : Tendsto (fun N : ℕ ↦ ‖x k - x (k + N)‖) atTop (𝓝 ‖x k - xStar‖) :=
      (tendsto_const_nhds.sub (by
        simpa only [Function.comp_def, Nat.add_comm] using
          hxStar.comp (tendsto_add_atTop_nat k))).norm
    refine le_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
    have htel : x (k + N) - x k = ∑ j ∈ Finset.range N, (x (k + j + 1) - x (k + j)) := by
      simpa [Nat.add_assoc] using (Finset.sum_range_sub (fun j ↦ x (k + j)) N).symm
    exact (by rw [norm_sub_rev, htel] : ‖x k - x (k + N)‖ = _).le.trans
      ((norm_sum_le _ _).trans (hsum_tail.sum_le_tsum (Finset.range N) (fun _ _ ↦ norm_nonneg _)))
  · have hsum_k : Summable (fun j : ℕ ↦ ‖x (k + j + 2) - x (k + j + 1)‖) := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (summable_nat_add_iff (k + 1)).mpr hsum
    exact hsum_k.tsum_le_of_sum_range_le fun N ↦ abs_kl_partial_tail_sum hdec herr hkl k N

/-- **Regime 1 (`θ = 0`)**: finite-step convergence to the optimal value `fStar` and a stationary
point `x K`. -/
theorem abs_kl_finite_step_of_zero {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    {f : H → ℝ} {w : ℕ → ℝ} {x : ℕ → H} {a b fStar c : ℝ}
    (hdec : HasSufficientDecrease f x a) (herr : HasRelativeError w x b)
    (hkl : IsKLDesingularizedAt f w x fStar c 0) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → f (x k) = fStar ∧ x k = x K := by
  have hcb : 0 < c * b := mul_pos hkl.c_pos herr.b_pos
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp
    (abs_kl_finite_length hdec herr hkl).1.tendsto_atTop_zero) (1 / (c * b)) (one_div_pos.mpr hcb)
  have hlt : ‖x (K₀ + 1) - x K₀‖ < 1 / (c * b) := by
    have h := hK₀ K₀ le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
  have hEq : f (x (K₀ + 1)) = fStar := by
    rcases (hkl.le_apply (K₀ + 1)).eq_or_lt with h | hgt
    · exact h.symm
    · exfalso
      have h1 := hkl.rpow_le hgt; rw [Real.rpow_zero] at h1
      have h3 := h1.trans (mul_le_mul_of_nonneg_left (herr.bound K₀) hkl.c_pos.le)
      have h4 := mul_lt_mul_of_pos_left hlt hcb
      rw [mul_one_div_cancel hcb.ne'] at h4; linarith
  exact ⟨K₀ + 1, stationary_of_eq_fStar hdec hkl.le_apply hEq⟩

private theorem tailSum_sub_succ {H : Type*} [NormedAddCommGroup H] {x : ℕ → H}
    (hsum : Summable (fun k : ℕ ↦ ‖x (k + 1) - x k‖)) (k : ℕ) :
    (∑' j : ℕ, ‖x (k + j + 1) - x (k + j)‖) -
      (∑' j : ℕ, ‖x (k + 1 + j + 1) - x (k + 1 + j)‖) = ‖x (k + 1) - x k‖ := by
  have htail : Summable (fun j : ℕ ↦ ‖x (k + j + 1) - x (k + j)‖) := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (summable_nat_add_iff k).mpr hsum
  have hsplit := htail.tsum_eq_zero_add
  have heq : (∑' j : ℕ, ‖x (k + (j + 1) + 1) - x (k + (j + 1))‖) =
      ∑' j : ℕ, ‖x (k + 1 + j + 1) - x (k + 1 + j)‖ := by
    congr 1; ext j; simp [Nat.add_comm, Nat.add_left_comm]
  simp only [Nat.add_zero] at hsplit; rw [heq] at hsplit; linarith

/-- **Regime 2 (`0 ≤ θ ≤ 1 / 2`)**: linear (geometric) convergence of the iterates to `xStar`. -/
theorem abs_kl_linear_rate_of_le_half {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    {f : H → ℝ} {w : ℕ → ℝ} {x : ℕ → H} {a b fStar c θ : ℝ} {xStar : H}
    (hdec : HasSufficientDecrease f x a) (herr : HasRelativeError w x b)
    (hkl : IsKLDesingularizedAt f w x fStar c θ) (hθ_half : θ ≤ 1 / 2)
    (hlim : Filter.Tendsto x Filter.atTop (nhds xStar)) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ k : ℕ, ‖x k - xStar‖ ≤ C * q ^ k := by
  obtain ⟨hsum, xStar', hlim', hdist, htail_bound⟩ := abs_kl_finite_length hdec herr hkl
  have hxEq : xStar = xStar' := tendsto_nhds_unique hlim hlim'; subst hxEq
  let S : ℕ → ℝ := fun k ↦ ∑' j : ℕ, ‖x (k + j + 1) - x (k + j)‖
  let r : ℕ → ℝ := fun k ↦ f (x k) - fStar
  have hS_diff : ∀ k : ℕ, S k - S (k + 1) = ‖x (k + 1) - x k‖ := tailSum_sub_succ hsum
  have h1θ : 0 < 1 - θ := sub_pos.mpr hkl.theta_lt_one
  have hr_nn : ∀ k : ℕ, 0 ≤ r k := fun k ↦ sub_nonneg.mpr (hkl.le_apply k)
  set M : ℝ := 1 + (b / a) * (c / (1 - θ)) * (c * b * (r 1) ^ (1 - 2 * θ))
  have hM_ge_one : 1 ≤ M := by
    have := mul_nonneg (mul_nonneg (div_pos herr.b_pos hdec.a_pos).le (div_pos hkl.c_pos h1θ).le)
      (mul_nonneg (mul_nonneg hkl.c_pos.le herr.b_pos.le) (Real.rpow_nonneg (hr_nn 1) (1 - 2 * θ)))
    dsimp [M]; linarith
  have hstep_S : ∀ k : ℕ, S (k + 1) ≤ M * (S k - S (k + 1)) := fun k ↦ by
    have htb : S (k + 1) ≤ (S k - S (k + 1)) + (b / a) * (c / (1 - θ) * (r (k + 1)) ^ (1 - θ)) := by
      have h := htail_bound k; rw [← hS_diff k] at h
      have hSeq : S (k + 1) = ∑' j : ℕ, ‖x (k + j + 2) - x (k + j + 1)‖ := by
        dsimp [S]; congr 1; ext j; simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      rwa [← hSeq] at h
    have hr_bound : (r (k + 1)) ^ (1 - θ) ≤
        (c * b * (r 1) ^ (1 - 2 * θ)) * (S k - S (k + 1)) := by
      rcases (hr_nn (k + 1)).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow h1θ.ne']
        exact mul_nonneg (mul_nonneg (mul_nonneg hkl.c_pos.le herr.b_pos.le)
          (Real.rpow_nonneg (hr_nn 1) _)) (by rw [hS_diff k]; exact norm_nonneg _)
      · have hsplit : (r (k + 1)) ^ (1 - θ) = (r (k + 1)) ^ θ * (r (k + 1)) ^ (1 - 2 * θ) := by
          rw [← Real.rpow_add hpos]; congr 1; ring
        have hr2 := Real.rpow_le_rpow (hr_nn (k + 1))
          (sub_le_sub_right (hdec.antitone (Nat.succ_le_succ (Nat.zero_le k))) _)
          (by linarith : 0 ≤ 1 - 2 * θ)
        have hr1 : (r (k + 1)) ^ θ ≤ c * b * (S k - S (k + 1)) := by
          rw [hS_diff k]; linarith [(hkl.rpow_le (sub_pos.mp hpos)).trans
            (mul_le_mul_of_nonneg_left (herr.bound k) hkl.c_pos.le)]
        rw [hsplit]
        exact (mul_le_mul hr1 hr2 (Real.rpow_nonneg hpos.le _)
          (mul_nonneg (mul_nonneg hkl.c_pos.le herr.b_pos.le)
            (by rw [hS_diff k]; exact norm_nonneg _))).trans_eq (by ring)
    have hmul := mul_le_mul_of_nonneg_left hr_bound
      (mul_nonneg (div_pos herr.b_pos hdec.a_pos).le (div_pos hkl.c_pos h1θ).le)
    dsimp [M]; linarith
  set q : ℝ := M / (M + 1)
  have hM1 : 0 < M + 1 := by linarith
  have hq_nn : 0 ≤ q := div_nonneg (by linarith) hM1.le
  have hS_decay : ∀ k : ℕ, S k ≤ S 0 * q ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hnext : S (k + 1) ≤ q * S k := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hM1]; linarith [hstep_S k]
      exact (hnext.trans (mul_le_mul_of_nonneg_left ih hq_nn)).trans_eq (by rw [pow_succ']; ring)
  exact ⟨S 0, q, tsum_nonneg fun _ ↦ norm_nonneg _, hq_nn, (div_lt_one hM1).mpr (by linarith),
    fun k ↦ (hdist k).trans (hS_decay k)⟩

private theorem discrete_ode_rpow_step {p c₀ M₀ u v : ℝ}
    (hp : 0 < p) (hc₀ : 0 < c₀) (hv : 0 < v) (hvu : v ≤ u) (huM : u ≤ M₀)
    (hstep : c₀ * v ^ (1 + p) ≤ u - v) :
    min (p * c₀ * (2 : ℝ) ^ (-(1 + p))) ((1 - (2 : ℝ) ^ (-p)) * M₀ ^ (-p)) ≤
      v ^ (-p) - u ^ (-p) := by
  by_cases h2 : u ≤ 2 * v
  · apply le_trans (min_le_left _ _)
    have hvlt : v < u := by linarith [mul_pos hc₀ (Real.rpow_pos_of_pos hv (1 + p))]
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ (-p))
      (fun t ↦ (-p) * t ^ (-p - 1)) hvlt
      (fun t ht ↦ (Real.continuousAt_rpow_const t (-p)
        (Or.inl (hv.trans_le ht.1).ne')).continuousWithinAt)
      (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hv.trans ht.1).ne'))
    have hξ_pos : 0 < ξ := hv.trans hξ.1
    have hEq : v ^ (-p) - u ^ (-p) = p * ξ ^ (-(1 + p)) * (u - v) := by
      have hmul := congrArg (fun z ↦ z * (u - v)) hslope
      rw [div_mul_cancel₀ _ (sub_pos.mpr hvlt).ne', show -p - 1 =
        -(1 + p) by ring] at hmul; linarith
    have hrpow_ge : (2 * v) ^ (-(1 + p)) ≤ ξ ^ (-(1 + p)) :=
      Real.rpow_le_rpow_of_nonpos hξ_pos (hξ.2.le.trans h2) (by linarith)
    rw [Real.mul_rpow (by norm_num) hv.le] at hrpow_ge
    have hcan : v ^ (-(1 + p)) * v ^ (1 + p) = 1 := by
      rw [← Real.rpow_add hv, neg_add_cancel, Real.rpow_zero]
    rw [hEq]
    calc p * c₀ * (2 : ℝ) ^ (-(1 + p))
        = p * c₀ * (2 : ℝ) ^ (-(1 + p)) * (v ^ (-(1 + p)) * v ^ (1 + p)) := by rw [hcan, mul_one]
      _ = p * ((2 : ℝ) ^ (-(1 + p)) * v ^ (-(1 + p))) * (c₀ * v ^ (1 + p)) := by ring
      _ ≤ p * ξ ^ (-(1 + p)) * (u - v) := mul_le_mul (mul_le_mul_of_nonneg_left hrpow_ge hp.le)
          hstep (mul_nonneg hc₀.le (Real.rpow_nonneg hv.le _))
          (mul_nonneg hp.le (Real.rpow_nonneg hξ_pos.le _))
  · apply le_trans (min_le_right _ _); push Not at h2
    have hu_le := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < 2 * v) h2.le (by linarith : -p ≤ 0)
    rw [Real.mul_rpow (by norm_num) hv.le] at hu_le
    have hvM := Real.rpow_le_rpow_of_nonpos hv (hvu.trans huM) (by linarith : -p ≤ 0)
    have h2lt : (2 : ℝ) ^ (-p) < 1 := by
      simpa [Real.rpow_zero] using
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : -p < 0)
    nlinarith [mul_le_mul_of_nonneg_left hvM (by linarith : 0 ≤ 1 - (2 : ℝ) ^ (-p))]

/-- **Regime 3 (`1 / 2 < θ < 1`)**: sublinear `O(k^{-(1 - θ) / (2 * θ - 1)})` convergence of the
iterates to `xStar`. -/
theorem abs_kl_sublinear_rate_of_half_lt {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    {f : H → ℝ} {w : ℕ → ℝ} {x : ℕ → H} {a b fStar c θ : ℝ} {xStar : H}
    (hdec : HasSufficientDecrease f x a) (herr : HasRelativeError w x b)
    (hkl : IsKLDesingularizedAt f w x fStar c θ) (hθ_half : 1 / 2 < θ)
    (hlim : Filter.Tendsto x Filter.atTop (nhds xStar)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℕ, 1 ≤ k → ‖x k - xStar‖ ≤ C * (k : ℝ) ^ (-(1 - θ) / (2 * θ - 1)) := by
  obtain ⟨hsum, xStar', hlim', hdist, htail_bound⟩ := abs_kl_finite_length hdec herr hkl
  have hxEq : xStar = xStar' := tendsto_nhds_unique hlim hlim'; subst hxEq
  let S : ℕ → ℝ := fun k ↦ ∑' j : ℕ, ‖x (k + j + 1) - x (k + j)‖
  let r : ℕ → ℝ := fun k ↦ f (x k) - fStar
  have hS_nn : ∀ k : ℕ, 0 ≤ S k := fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _
  have hS_diff : ∀ k : ℕ, S k - S (k + 1) = ‖x (k + 1) - x k‖ := tailSum_sub_succ hsum
  have hS_anti : Antitone S := antitone_nat_of_succ_le fun k ↦ by
    linarith [hS_diff k, norm_nonneg (x (k + 1) - x k)]
  rcases (hS_nn 0).eq_or_lt with hS0_zero | hS0_pos
  · refine ⟨0, le_rfl, fun k _ ↦ ?_⟩
    have hSk0 : S k = 0 := le_antisymm ((hS_anti (Nat.zero_le k)).trans hS0_zero.symm.le) (hS_nn k)
    linarith [hdist k, zero_mul ((k : ℝ) ^ (-(1 - θ) / (2 * θ - 1)))]
  · have hθ_pos : 0 < θ := by linarith
    have h1θ : 0 < 1 - θ := sub_pos.mpr hkl.theta_lt_one
    have h2θ1 : 0 < 2 * θ - 1 := by linarith
    set α : ℝ := (1 - θ) / θ; set p : ℝ := (2 * θ - 1) / (1 - θ)
    have hα_pos : 0 < α := div_pos h1θ hθ_pos
    have hα_lt_one : α < 1 := (div_lt_one hθ_pos).mpr (by linarith)
    have hp_pos : 0 < p := div_pos h2θ1 h1θ
    have h1p_eq : 1 + p = α⁻¹ := by dsimp [α, p]; field_simp [h1θ.ne', hθ_pos.ne']; ring
    have h_inv_p : -1 / p = -(1 - θ) / (2 * θ - 1) := by dsimp [p]; field_simp [h1θ.ne', h2θ1.ne']
    set K : ℝ := (S 0) ^ (1 - α) + (b / a) * (c / (1 - θ)) * (c * b) ^ α
    have hK_pos : 0 < K := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hS0_pos.le _)
      (mul_pos (mul_pos (div_pos herr.b_pos hdec.a_pos) (div_pos hkl.c_pos h1θ))
        (Real.rpow_pos_of_pos (mul_pos hkl.c_pos herr.b_pos) α))
    have hS_pow_step : ∀ k : ℕ, K ^ (-(1 + p)) * (S (k + 1)) ^ (1 + p) ≤ S k - S (k + 1) := by
      intro k; set Δ : ℝ := S k - S (k + 1)
      have hΔ_nn : 0 ≤ Δ := by dsimp [Δ]; rw [hS_diff k]; exact norm_nonneg _
      have hΔ_le_pow : Δ ≤ (S 0) ^ (1 - α) * Δ ^ α := by
        rcases hΔ_nn.eq_or_lt with h0 | hΔ_pos
        · rw [← h0, Real.zero_rpow hα_pos.ne', mul_zero]
        · have hsplit : Δ = Δ ^ (1 - α) * Δ ^ α := by rw [← Real.rpow_add hΔ_pos]; simp
          nth_rw 1 [hsplit]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hΔ_pos.le
            (by dsimp [Δ]; linarith [hS_anti (Nat.zero_le k), hS_nn (k + 1)]) (by linarith))
            (Real.rpow_nonneg hΔ_pos.le _)
      have hr_pow : (r (k + 1)) ^ (1 - θ) ≤ (c * b) ^ α * Δ ^ α := by
        rcases (sub_nonneg.mpr (hkl.le_apply (k + 1))).eq_or_lt with h0 | hpos
        · dsimp [r]; rw [← h0, Real.zero_rpow h1θ.ne']
          exact mul_nonneg (Real.rpow_nonneg (mul_pos hkl.c_pos herr.b_pos).le _)
            (Real.rpow_nonneg hΔ_nn _)
        · have h1 : (r (k + 1)) ^ θ ≤ c * b * Δ := by
            dsimp [Δ]; rw [hS_diff k]
            linarith [(hkl.rpow_le (sub_pos.mp hpos)).trans
              (mul_le_mul_of_nonneg_left (herr.bound k) hkl.c_pos.le)]
          have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hpos.le _) h1 hα_pos.le
          rwa [← Real.rpow_mul hpos.le, show θ * α = 1 - θ by dsimp [α]; field_simp [hθ_pos.ne'],
            Real.mul_rpow (mul_pos hkl.c_pos herr.b_pos).le hΔ_nn] at h2
      have hSk1_le : S (k + 1) ≤ K * Δ ^ α := by
        have htb : S (k + 1) ≤ Δ + (b / a) * (c / (1 - θ) * (r (k + 1)) ^ (1 - θ)) := by
          have h := htail_bound k; rw [← hS_diff k] at h
          have hSeq : S (k + 1) = ∑' j : ℕ, ‖x (k + j + 2) - x (k + j + 1)‖ := by
            dsimp [S]; congr 1; ext j; simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          rwa [← hSeq] at h
        have := mul_le_mul_of_nonneg_left hr_pow
          (mul_nonneg (div_pos herr.b_pos hdec.a_pos).le (div_pos hkl.c_pos h1θ).le)
        dsimp [K]; linarith
      have hpow1p : (S (k + 1)) ^ (1 + p) ≤ K ^ (1 + p) * Δ := by
        have h1 := Real.rpow_le_rpow (hS_nn (k + 1)) hSk1_le (by linarith : 0 ≤ 1 + p)
        rwa [Real.mul_rpow hK_pos.le (Real.rpow_nonneg hΔ_nn _), ← Real.rpow_mul hΔ_nn, h1p_eq,
          mul_inv_cancel₀ hα_pos.ne', Real.rpow_one, ← h1p_eq] at h1
      have hmul := mul_le_mul_of_nonneg_left hpow1p (Real.rpow_pos_of_pos hK_pos (-(1 + p))).le
      have hcan : K ^ (-(1 + p)) * (K ^ (1 + p) * Δ) = Δ := by
        rw [← mul_assoc, ← Real.rpow_add hK_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      linarith
    set c₀ : ℝ := K ^ (-(1 + p)); have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos hK_pos _
    set c₁ : ℝ := min (p * c₀ * (2 : ℝ) ^ (-(1 + p))) ((1 - (2 : ℝ) ^ (-p)) * (S 0) ^ (-p))
    have hc₁_pos : 0 < c₁ := lt_min
      (mul_pos (mul_pos hp_pos hc₀_pos) (Real.rpow_pos_of_pos (by norm_num) _))
      (mul_pos (by
        have h2lt : (2 : ℝ) ^ (-p) < 1 := by
          simpa [Real.rpow_zero] using
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : -p < 0)
        linarith) (Real.rpow_pos_of_pos hS0_pos _))
    refine ⟨c₁ ^ (-1 / p), (Real.rpow_pos_of_pos hc₁_pos _).le, fun k hk ↦ ?_⟩
    rcases (hS_nn k).eq_or_lt with hSk0 | hSk_pos
    · have hle : ‖x k - xStar‖ ≤ S k := hdist k; rw [← hSk0] at hle
      exact hle.trans (mul_nonneg (Real.rpow_pos_of_pos hc₁_pos _).le
        (Real.rpow_nonneg (Nat.cast_nonneg k) _))
    · have htel : (k : ℝ) * c₁ ≤ (S k) ^ (-p) - (S 0) ^ (-p) := by
        have hsum_le := Finset.sum_le_sum fun j (hj : j ∈ Finset.range k) ↦
          discrete_ode_rpow_step hp_pos hc₀_pos
            (hSk_pos.trans_le (hS_anti (Nat.succ_le_of_lt (Finset.mem_range.mp hj))))
            (hS_anti (Nat.le_succ j)) (hS_anti (Nat.zero_le j)) (hS_pow_step j)
        rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.sum_range_sub (fun j ↦ (S j) ^ (-p)) k] at hsum_le
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
      have hinv := Real.rpow_le_rpow_of_nonpos (mul_pos hk_pos hc₁_pos)
        (by linarith [Real.rpow_nonneg hS0_pos.le (-p)] : (k : ℝ) * c₁ ≤ (S k) ^ (-p))
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp_pos.le : -1 / p ≤ 0)
      rw [← Real.rpow_mul hSk_pos.le, show (-p) * (-1 / p) = 1 by field_simp [hp_pos.ne'],
        Real.rpow_one, Real.mul_rpow hk_pos.le hc₁_pos.le, mul_comm] at hinv
      nth_rw 2 [h_inv_p] at hinv; exact (hdist k).trans hinv

/-- **Attouch–Bolte–Svaiter Kurdyka–Łojasiewicz Finite-Length and Convergence Rate Theorem**:
for any sequence `x : ℕ → H` in a Banach space satisfying sufficient decrease
(`HasSufficientDecrease f x a`), relative error (`HasRelativeError w x b`), and the
Kurdyka–Łojasiewicz property (`IsKLDesingularizedAt f w x fStar c θ`):
1. The iterate path has finite length: `Summable (fun k ↦ ‖x (k + 1) - x k‖)`.
2. The sequence converges to a limit `xStar : H` with the three sharp exponent regimes:
   - `θ = 0`: finite-step convergence `∃ K, ∀ k ≥ K, f (x k) = fStar ∧ x k = x K`;
   - `0 ≤ θ ≤ 1 / 2`: linear convergence `‖x k - xStar‖ ≤ C * q ^ k` with `q ∈ [0, 1)`;
   - `1 / 2 < θ < 1`: sublinear convergence `‖x k - xStar‖ ≤ C * k ^ (-(1 - θ) / (2 * θ - 1))`. -/
theorem attouchBolte_kurdykaLojasiewicz_finiteLengthRate
    {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    {f : H → ℝ} {w : ℕ → ℝ} {x : ℕ → H} {a b fStar c θ : ℝ}
    (hdec : HasSufficientDecrease f x a) (herr : HasRelativeError w x b)
    (hkl : IsKLDesingularizedAt f w x fStar c θ) :
    Summable (fun k : ℕ ↦ ‖x (k + 1) - x k‖) ∧
      ∃ xStar : H, Filter.Tendsto x Filter.atTop (nhds xStar) ∧
        (θ = 0 → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → f (x k) = fStar ∧ x k = x K) ∧
        (θ ≤ 1 / 2 →
          ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ k : ℕ, ‖x k - xStar‖ ≤ C * q ^ k) ∧
        (1 / 2 < θ →
          ∃ C : ℝ, 0 ≤ C ∧
            ∀ k : ℕ, 1 ≤ k → ‖x k - xStar‖ ≤ C * (k : ℝ) ^ (-(1 - θ) / (2 * θ - 1))) := by
  obtain ⟨hsum, xStar, hlim, _, _⟩ := abs_kl_finite_length hdec herr hkl
  exact ⟨hsum, xStar, hlim, fun h ↦ by subst h; exact abs_kl_finite_step_of_zero hdec herr hkl,
    fun h ↦ abs_kl_linear_rate_of_le_half hdec herr hkl h hlim,
    fun h ↦ abs_kl_sublinear_rate_of_half_lt hdec herr hkl h hlim⟩

end AbstractKLConvergence

/-! ## Section 3: Proximal Gradient & Gradient Descent Instantiations and Witnesses -/

section AlgorithmicInstantiations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Smooth gradient descent with constant stepsize `0 < η < 2 / L` satisfies both the
Attouch–Bolte–Svaiter sufficient decrease condition with `a = 1 / η - L / 2` and the relative
error condition for the gradient norm `k ↦ ‖g (x k)‖` with `b = 1 / η + L`. -/
theorem gradDescent_hasSufficientDecrease_and_hasRelativeError
    {L η : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hf : TauCeti.HasLipschitzGrad L f g)
    (hη_pos : 0 < η) (hη_lt : η < 2 / L) (x₀ : H) :
    HasSufficientDecrease f (gdIter g η x₀) (1 / η - L / 2) ∧
      HasRelativeError (fun k : ℕ ↦ ‖g (gdIter g η x₀ k)‖)
        (gdIter g η x₀) (1 / η + L) := by
  set x := gdIter g η x₀
  have hηL : L * η < 2 := by
    have hmul := mul_lt_mul_of_pos_left hη_lt hL; rwa [mul_div_cancel₀ _ hL.ne'] at hmul
  have ha_pos : 0 < 1 / η - L / 2 := by
    rw [sub_pos, div_lt_div_iff₀ (by norm_num) hη_pos]; linarith
  have hstep_norm : ∀ k : ℕ, ‖x (k + 1) - x k‖ = η * ‖g (x k)‖ := fun k ↦ by
    rw [show x (k + 1) = x k - η • g (x k) from gdIter_succ g η x₀ k,
      show x k - η • g (x k) - x k = -(η • g (x k)) by abel,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
  refine ⟨⟨ha_pos, fun k ↦ ?_⟩, ⟨add_pos (one_div_pos.mpr hη_pos) hL, fun k ↦ ⟨norm_nonneg _, ?_⟩⟩⟩
  · have hdesc := gd_one_step_descent (η := η) hf (x k)
    have hcoeff : (1 / η - L / 2) * ‖x (k + 1) - x k‖ ^ 2 =
        η * (1 - L * η / 2) * ‖g (x k)‖ ^ 2 := by
      rw [hstep_norm k, mul_pow]; field_simp [hη_pos.ne']
    rw [← show x (k + 1) = x k - η • g (x k) from gdIter_succ g η x₀ k] at hdesc
    linarith
  · have hgk : ‖g (x k)‖ = (1 / η) * ‖x (k + 1) - x k‖ := by
      rw [hstep_norm k]; field_simp [hη_pos.ne']
    calc ‖g (x (k + 1))‖ = ‖(g (x (k + 1)) - g (x k)) + g (x k)‖ := by congr 1; abel
      _ ≤ ‖g (x (k + 1)) - g (x k)‖ + ‖g (x k)‖ := norm_add_le _ _
      _ ≤ (1 / η + L) * ‖x (k + 1) - x k‖ := by
          rw [hgk]; linarith [hf.lipschitz (x (k + 1)) (x k)]

/-- Composite proximal gradient descent (`TauCeti.proxGradIter`) for an `L`-smooth function `f`
plus a proper lower semicontinuous convex regularizer `ψ` with stepsize `0 < γ` satisfying
`(γ : ℝ) * L < 2` and `ψ x₀ ≠ ⊤` satisfies:
1. Sufficient decrease `HasSufficientDecrease (TauCeti.compositeObj f ψ) x (1 / γ - L / 2)`.
2. Relative error `HasRelativeError w x (L + 1 / γ)` for the subgradient norm sequence
   `w (k + 1) = ‖g (x (k + 1)) - g (x k) + gradMapping g ψ γ (x k)‖`.
3. Subdifferential membership `gradMapping g ψ γ (x k) - g (x k) ∈ ∂ψ (x (k + 1))`. -/
theorem proxGrad_hasSufficientDecrease_and_hasRelativeError [CompleteSpace H]
    {L : ℝ} {f : H → ℝ} {g : H → H} {ψ : H → EReal} {γ : ℝ≥0}
    (hL : 0 < L) (hf : TauCeti.HasLipschitzGrad L f g)
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hγ : 0 < γ) (hγL : (γ : ℝ) * L < 2) {x₀ : H} (hx₀ : ψ x₀ ≠ ⊤) :
    HasSufficientDecrease (TauCeti.compositeObj f ψ) (TauCeti.proxGradIter g ψ γ x₀)
        (1 / (γ : ℝ) - L / 2) ∧
      HasRelativeError
        (fun k : ℕ ↦ match k with
          | 0 => 0
          | m + 1 =>
            ‖g (TauCeti.proxGradIter g ψ γ x₀ (m + 1)) -
              g (TauCeti.proxGradIter g ψ γ x₀ m) +
              TauCeti.gradMapping g ψ γ (TauCeti.proxGradIter g ψ γ x₀ m)‖)
        (TauCeti.proxGradIter g ψ γ x₀) (L + 1 / (γ : ℝ)) ∧
      ∀ m : ℕ,
        TauCeti.gradMapping g ψ γ (TauCeti.proxGradIter g ψ γ x₀ m) -
          g (TauCeti.proxGradIter g ψ γ x₀ m) ∈
          TauCeti.subdifferential (innerₗ H) ψ
            (TauCeti.proxGradIter g ψ γ x₀ (m + 1)) := by
  set x := TauCeti.proxGradIter g ψ γ x₀
  have hγ' : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.mpr hγ
  have ha_pos : 0 < 1 / (γ : ℝ) - L / 2 := by
    rw [sub_pos, div_lt_div_iff₀ (by norm_num) hγ']; linarith
  have hdisp : ∀ k : ℕ, ‖x (k + 1) - x k‖ = (γ : ℝ) * ‖TauCeti.gradMapping g ψ γ (x k)‖ :=
    fun k ↦ by
      dsimp only [x]; rw [TauCeti.proxGradIter_succ]
      exact TauCeti.norm_proxGradStep_sub_eq g ψ hγ _
  have hne_top : ∀ k : ℕ, ψ (x k) ≠ ⊤ := fun k ↦ by
    cases k with
    | zero => simpa [x, TauCeti.proxGradIter_zero] using hx₀
    | succ m => exact TauCeti.apply_proxGradIter_ne_top g hψ hlsc hconv hγ x₀ (Nat.succ_pos m)
  refine ⟨⟨ha_pos, fun k ↦ ?_⟩,
    ⟨add_pos hL (one_div_pos.mpr hγ'), fun k ↦ ⟨norm_nonneg _, ?_⟩⟩, fun m ↦ ?_⟩
  · have hdesc := TauCeti.compositeObj_proxGradStep_le hψ hlsc hconv hγ
      (fun u v ↦ hf.apply_le_add_inner_add_div_norm_sq u v) (hne_top k)
    have hcoeff : (1 / (γ : ℝ) - L / 2) * ‖x (k + 1) - x k‖ ^ 2 =
        (γ : ℝ) * (1 - (γ : ℝ) * L / 2) * ‖TauCeti.gradMapping g ψ γ (x k)‖ ^ 2 := by
      rw [hdisp k, mul_pow]; field_simp [hγ'.ne']
    rw [← show x (k + 1) = TauCeti.proxGradStep g ψ γ (x k) from
      TauCeti.proxGradIter_succ g ψ γ x₀ k] at hdesc; linarith
  · have hgm : ‖TauCeti.gradMapping g ψ γ (x k)‖ = (1 / (γ : ℝ)) * ‖x (k + 1) - x k‖ := by
      rw [hdisp k]; field_simp [hγ'.ne']
    exact (norm_add_le (g (x (k + 1)) - g (x k)) _).trans (by
      rw [hgm]; linarith [hf.lipschitz (x (k + 1)) (x k)])
  · dsimp only [x]; rw [TauCeti.proxGradIter_succ]
    exact TauCeti.gradMapping_sub_mem_subdifferential g hψ hlsc hconv hγ (x m)

end AlgorithmicInstantiations

section ConcreteWitnesses

private theorem hasLipschitzGrad_plNonconvexWitness :
    TauCeti.HasLipschitzGrad 8 TauCeti.plNonconvexWitness
      (fun t : ℝ ↦ 2 * t + 3 * Real.sin (2 * t)) := by
  refine ⟨by norm_num, fun t ↦ ?_, fun x y ↦ ?_⟩
  · have hd := (TauCeti.hasDerivAt_plNonconvexWitness t).hasFDerivAt
    convert hd using 1; ext; simp
  · rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hsin : |Real.sin (2 * x) - Real.sin (2 * y)| ≤ |2 * x - 2 * y| :=
      Real.abs_sin_sub_sin_le (2 * x) (2 * y)
    have h2 : |2 * x - 2 * y| = 2 * |x - y| := by
      rw [show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |(2 * x + 3 * Real.sin (2 * x)) - (2 * y + 3 * Real.sin (2 * y))|
        = |2 * (x - y) + 3 * (Real.sin (2 * x) - Real.sin (2 * y))| := by ring_nf
      _ ≤ |2 * (x - y)| + |3 * (Real.sin (2 * x) - Real.sin (2 * y))| := abs_add_le _ _
      _ = 2 * |x - y| + 3 * |Real.sin (2 * x) - Real.sin (2 * y)| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ 8 * |x - y| := by linarith

/-- **Nonconvex PL witness**: `TauCeti.plNonconvexWitness` (`t ↦ t ^ 2 + 3 * sin t ^ 2`) is
nonconvex, satisfies `SatisfiesPolyakLojasiewicz (1 / 32) 0`, and enjoys global linear
convergence under gradient descent with stepsize `1 / 8`. -/
theorem plNonconvexWitness_pl_and_gd_rate :
    ¬ ConvexOn ℝ Set.univ TauCeti.plNonconvexWitness ∧
      SatisfiesPolyakLojasiewicz (1 / 32) 0 TauCeti.plNonconvexWitness
        (fun t : ℝ ↦ 2 * t + 3 * Real.sin (2 * t)) ∧
      ∀ (x₀ : ℝ) (k : ℕ),
        TauCeti.plNonconvexWitness
          (gdIter (fun t : ℝ ↦ 2 * t + 3 * Real.sin (2 * t)) (1 / 8) x₀ k) ≤
          (1 - (1 / 32 : ℝ) / 8) ^ k * TauCeti.plNonconvexWitness x₀ := by
  have hpl : SatisfiesPolyakLojasiewicz (1 / 32) 0 TauCeti.plNonconvexWitness
      (fun t : ℝ ↦ 2 * t + 3 * Real.sin (2 * t)) :=
    satisfiesPolyakLojasiewicz_iff_tauCeti.mpr TauCeti.isPolyakLojasiewicz_plNonconvexWitness
  refine ⟨TauCeti.not_convexOn_plNonconvexWitness, hpl, fun x₀ k ↦ ?_⟩
  simpa only [sub_zero] using polyakLojasiewicz_gradDescent_globalLinearRate
    (by norm_num : (0 : ℝ) < 8) hasLipschitzGrad_plNonconvexWitness hpl x₀ k

/-- **Rank-deficient linear-composition PL witness**: on `EuclideanSpace ℝ (Fin 2)`, the
rank-one map `A x = x 0 + x 1` has nontrivial kernel, `f x = (A x) ^ 2 / 2` is not strongly
convex for any `μ > 0`, yet `f` satisfies `SatisfiesPolyakLojasiewicz` via
`satisfiesPolyakLojasiewicz_comp_linearMap_of_strongConvex`. -/
theorem rankOneLinearComp_pl_not_strongConvex :
    ∃ A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      (∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ A v = 0) ∧
      (∀ μ : ℝ, 0 < μ → ¬ StrongConvexOn Set.univ μ (fun x ↦ (A x) ^ 2 / 2)) ∧
      ∃ μ' : ℝ, 0 < μ' ∧
        SatisfiesPolyakLojasiewicz μ' 0 (fun x ↦ (A x) ^ 2 / 2) (fun x ↦ A.adjoint (A x)) := by
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ e
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h0' := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) h0; simp [v] at h0'
  have hAv : A v = 0 := by
    simp [A, e, v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hnot_sc : ∀ μ : ℝ, 0 < μ → ¬ StrongConvexOn Set.univ μ (fun x ↦ (A x) ^ 2 / 2) :=
    fun μ hμ hsc ↦ by
      have hmin : IsMinOn (fun x ↦ (A x) ^ 2 / 2) Set.univ 0 := fun x _ ↦ by
        change (A 0) ^ 2 / 2 ≤ (A x) ^ 2 / 2; rw [map_zero, zero_pow two_ne_zero, zero_div]
        positivity
      have hqg := hsc.half_mul_norm_sub_sq_le_of_isMin hmin v
      rw [sub_zero, hAv, map_zero] at hqg
      nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hv_ne)]
  have hsc_h : StrongConvexOn Set.univ 1 (fun t : ℝ ↦ t ^ 2 / 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hid : a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - 1 / 2 * a * b * ‖x - y‖ ^ 2 -
        ((a * x + b * y) ^ 2 / 2) = (1 - (a + b)) * (a * x ^ 2 + b * y ^ 2) / 2 := by
      rw [Real.norm_eq_abs, sq_abs]; ring
    rw [hab, sub_self, zero_mul, zero_div] at hid; simp only [smul_eq_mul]; linarith
  have hd_h : ∀ t : ℝ, HasFDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (innerSL ℝ t) t := fun t ↦ by
    simpa [Real.norm_eq_abs, sq_abs] using
      TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ) |>.hasFDerivAt t
  obtain ⟨μ', hμ'_pos, hpl⟩ := satisfiesPolyakLojasiewicz_comp_linearMap_of_strongConvex
    (fStar := 0) (gh := id) A (by norm_num : (0 : ℝ) < 1) hsc_h hd_h
    ⟨0, by norm_num [map_zero], fun _ ↦ by positivity⟩
  exact ⟨A, ⟨v, hv_ne, hAv⟩, hnot_sc, μ', hμ'_pos, hpl⟩

/-- **Concrete `θ = 0` ABS-KL witness**: finite-step convergence on `f t = |t|` along a
nontrivial sequence reaching `0` in two steps. -/
theorem absKL_witness_zero_exponent :
    ∃ (f : ℝ → ℝ) (w : ℕ → ℝ) (x : ℕ → ℝ),
      x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧
      HasSufficientDecrease f x 1 ∧
      HasRelativeError w x 1 ∧
      IsKLDesingularizedAt f w x 0 1 0 ∧
      ∃ K : ℕ, ∀ k : ℕ, K ≤ k → f (x k) = 0 ∧ x k = x K := by
  let f : ℝ → ℝ := fun t ↦ |t|
  let x : ℕ → ℝ := fun k ↦ match k with | 0 => 2 | 1 => 1 | _ + 2 => 0
  let w : ℕ → ℝ := fun k ↦ match k with | 0 => 1 | 1 => 1 | _ + 2 => 0
  have hdec : HasSufficientDecrease f x 1 := ⟨by norm_num, fun k ↦ by
    rcases k with _ | _ | k <;> norm_num [f, x]⟩
  have herr : HasRelativeError w x 1 := ⟨by norm_num, fun k ↦ by
    rcases k with _ | _ | k <;> norm_num [w, x]⟩
  have hkl : IsKLDesingularizedAt f w x 0 1 0 := ⟨by norm_num, le_rfl, by norm_num, fun k ↦ by
    rcases k with _ | _ | k <;> norm_num [f, w, x]⟩
  obtain ⟨_, _, _, hfin, _, _⟩ := attouchBolte_kurdykaLojasiewicz_finiteLengthRate hdec herr hkl
  exact ⟨f, w, x, by norm_num [x], by norm_num [x], hdec, herr, hkl, hfin rfl⟩

/-- **Concrete `θ = 1 / 2` ABS-KL witness**: gradient descent on `f t = t ^ 2 / 2` with stepsize
`1 / 2` starting at `x₀ = 1` satisfies all ABS-KL hypotheses with `θ = 1 / 2` and converges
linearly to `0`. -/
theorem absKL_witness_half_exponent :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    let x : ℕ → ℝ := gdIter id (1 / 2) 1
    let w : ℕ → ℝ := fun k ↦ ‖x k‖
    HasSufficientDecrease f x (3 / 2) ∧
      HasRelativeError w x 3 ∧
      IsKLDesingularizedAt f w x 0 1 (1 / 2) ∧
      ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ k : ℕ, ‖x k - 0‖ ≤ C * q ^ k := by
  intro f x w
  have hf_lip : TauCeti.HasLipschitzGrad 1 f id := by
    simpa [f, Real.norm_eq_abs, sq_abs] using TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)
  have hgd := gradDescent_hasSufficientDecrease_and_hasRelativeError
    (by norm_num : (0 : ℝ) < 1) hf_lip (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) 1
  have hdec : HasSufficientDecrease f x (3 / 2) := by
    rw [show (3 / 2 : ℝ) = 1 / (1 / 2 : ℝ) - 1 / 2 by norm_num]; exact hgd.1
  have herr : HasRelativeError w x 3 := by
    rw [show (3 : ℝ) = 1 / (1 / 2 : ℝ) + 1 by norm_num]; exact hgd.2
  have hkl : IsKLDesingularizedAt f w x 0 1 (1 / 2) := by
    refine ⟨by norm_num, by norm_num, by norm_num, fun k ↦ ⟨by dsimp [f]; positivity, fun _ ↦ ?_⟩⟩
    dsimp [f, w]; rw [sub_zero, one_mul, ← Real.sqrt_eq_rpow]
    simpa [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x k)] : (x k) ^ 2 / 2 ≤ (x k) ^ 2)
  have hxk : x = fun k ↦ (1 / 2 : ℝ) ^ k := funext fun k ↦ by
    induction k with
    | zero => simp [x]
    | succ k ih =>
      rw [show x (k + 1) = x k - (1 / 2 : ℝ) • x k from gdIter_succ id (1 / 2) 1 k, ih,
        smul_eq_mul, pow_succ']; ring
  have hlim : Filter.Tendsto x Filter.atTop (nhds 0) := by
    rw [hxk]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact ⟨hdec, herr, hkl, abs_kl_linear_rate_of_le_half hdec herr hkl le_rfl hlim⟩

/-- **Concrete `θ = 3 / 4` ABS-KL witness**: gradient descent on the non-PL quartic `f t = t ^ 4`
with stepsize `1 / 16` starting at `x₀ = 1` satisfies all ABS-KL hypotheses with `θ = 3 / 4`,
yielding the Attouch–Bolte sublinear rate `O(k ^ (-1 / 2))`. -/
theorem absKL_witness_threeQuarters_exponent :
    let f : ℝ → ℝ := fun t ↦ t ^ 4
    let g : ℝ → ℝ := fun t ↦ 4 * t ^ 3
    let x : ℕ → ℝ := gdIter g (1 / 16) 1
    let w : ℕ → ℝ := fun k ↦ ‖g (x k)‖
    HasSufficientDecrease f x 8 ∧
      HasRelativeError w x 16 ∧
      IsKLDesingularizedAt f w x 0 (1 / 4) (3 / 4) ∧
      ∃ (xStar C : ℝ), Filter.Tendsto x Filter.atTop (nhds xStar) ∧ 0 ≤ C ∧
        ∀ k : ℕ, 1 ≤ k → ‖x k - xStar‖ ≤ C * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
  intro f g x w
  have hstep_eq : ∀ k : ℕ, x (k + 1) = x k - (x k) ^ 3 / 4 := fun k ↦ by
    have h : x (k + 1) = x k - (1 / 16 : ℝ) • (4 * (x k) ^ 3) := gdIter_succ g (1 / 16) 1 k
    rw [h, smul_eq_mul]; ring
  have hmem : ∀ k : ℕ, 0 < x k ∧ x k ≤ 1 := fun k ↦ by
    induction k with
    | zero => simp [x]
    | succ k ih =>
      rw [hstep_eq k]; obtain ⟨hpos, hle⟩ := ih; have hsq : (x k) ^ 2 ≤ 1 := by nlinarith
      refine ⟨?_, (sub_le_self (x k) (by positivity)).trans hle⟩
      nlinarith [mul_pos hpos (by linarith : 0 < 1 - (x k) ^ 2 / 4)]
  have hdec : HasSufficientDecrease f x 8 := by
    refine ⟨by norm_num, fun k ↦ ?_⟩
    set t : ℝ := x k; have ht := hmem k; have hsq : t ^ 2 ≤ 1 := by nlinarith
    dsimp [f]; rw [hstep_eq k, show t - t ^ 3 / 4 - t = -(t ^ 3 / 4) by ring, abs_neg, sq_abs]
    have hpoly : t ^ 4 - ((t - t ^ 3 / 4) ^ 4 + 8 * (t ^ 3 / 4) ^ 2) =
        t ^ 6 * (1 / 2 - 3 / 8 * t ^ 2 + 1 / 16 * t ^ 4 * (1 - t ^ 2 / 16)) := by ring
    linarith [mul_nonneg (by positivity : 0 ≤ t ^ 6)
      (by nlinarith : 0 ≤ 1 / 2 - 3 / 8 * t ^ 2 + 1 / 16 * t ^ 4 * (1 - t ^ 2 / 16))]
  have herr : HasRelativeError w x 16 := by
    refine ⟨by norm_num, fun k ↦ ⟨norm_nonneg _, ?_⟩⟩
    set t : ℝ := x k; have ht_pos : 0 < t := (hmem k).1; have hs_pos : 0 < x (k + 1) := (hmem _).1
    have hcube := pow_le_pow_left₀ hs_pos.le
      (show x (k + 1) ≤ t by rw [hstep_eq k]; exact sub_le_self t (by positivity)) 3
    dsimp [w, g]; rw [abs_of_pos (by positivity : 0 < 4 * (x (k + 1)) ^ 3)]
    nth_rw 2 [hstep_eq k]
    rw [show t - t ^ 3 / 4 - t = -(t ^ 3 / 4) by ring, abs_neg,
      abs_of_pos (by positivity : 0 < t ^ 3 / 4)]; linarith
  have hkl : IsKLDesingularizedAt f w x 0 (1 / 4) (3 / 4) := by
    refine ⟨by norm_num, by norm_num, by norm_num, fun k ↦ ⟨by dsimp [f]; positivity, fun _ ↦ ?_⟩⟩
    set t : ℝ := x k; have ht_pos : 0 < t := (hmem k).1
    dsimp [f, w, g]; rw [sub_zero, abs_of_pos (by positivity : 0 < 4 * t ^ 3)]
    have hpow : (t ^ 4) ^ (3 / 4 : ℝ) = t ^ 3 := by
      rw [← Real.rpow_natCast t 4, ← Real.rpow_mul ht_pos.le]; norm_num
    rw [hpow]; linarith
  obtain ⟨_, xStar, hlim, _, _, hsub⟩ :=
    attouchBolte_kurdykaLojasiewicz_finiteLengthRate hdec herr hkl
  obtain ⟨C, hC, hrate⟩ := hsub (by norm_num)
  refine ⟨hdec, herr, hkl, xStar, C, hlim, hC, fun k hk ↦ ?_⟩
  simpa only [show -(1 - (3 / 4 : ℝ)) / (2 * (3 / 4 : ℝ) - 1) = -(1 / 2 : ℝ) by norm_num] using
    hrate k hk

/-- **Negative PL witness**: the quartic `x ↦ x ^ 4` fails `SatisfiesPolyakLojasiewicz` for every
`μ : ℝ`. -/
theorem quartic_not_satisfiesPolyakLojasiewicz (μ : ℝ) :
    ¬ SatisfiesPolyakLojasiewicz μ 0 (fun x : ℝ ↦ x ^ 4) (fun x : ℝ ↦ 4 * x ^ 3) := by
  intro hpl; have hμ : 0 < μ := hpl.pos; set x : ℝ := Real.sqrt (μ / 16)
  have hx2 : x ^ 2 = μ / 16 := Real.sq_sqrt (by linarith)
  have hineq := hpl.mul_sub_le x; rw [sub_zero, Real.norm_eq_abs, sq_abs] at hineq
  have hlhs : μ * x ^ 4 = μ ^ 3 / 256 := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2]; ring
  have hrhs : (1 / 2 : ℝ) * (4 * x ^ 3) ^ 2 = μ ^ 3 / 512 := by
    rw [show (1 / 2 : ℝ) * (4 * x ^ 3) ^ 2 = 8 * (x ^ 2) ^ 3 by ring, hx2]; ring
  rw [hlhs, hrhs] at hineq; linarith [pow_pos hμ 3]

end ConcreteWitnesses

end Optimization.MirrorCubicKurdyka
