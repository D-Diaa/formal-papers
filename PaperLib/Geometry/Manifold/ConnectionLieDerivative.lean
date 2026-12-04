module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Coordinates
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tensoriality
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Lie Derivative of Affine Connections and Affine Killing Vector Fields

On a smooth manifold `M` with a smooth linear connection
`cov : CovariantDerivative I E (TangentSpace I : M → Type _)`, the Lie derivative of `cov` along a
smooth vector field `V` is `C^∞(M, ℝ)`-bilinear in `(X, Y)` and defines a pointwise `(1, 2)`-tensor
field `cov.lieDerivConnection V`. All definitions and theorems hold under standard Lean axioms:

1. **Intrinsic Lie derivative operator and Yano–Schouten identity**:
   `CovariantDerivative.lieDerivConnectionOp`, `lieDerivConnectionOp_eq_covariant`, and
   `C^∞(M, ℝ)`-linearity (`lieDerivConnectionOp_smul_left`, `lieDerivConnectionOp_smul_right`).
2. **Bundled pointwise `(1, 2)`-tensor**:
   `CovariantDerivative.lieDerivConnection`, `lieDerivConnection_apply`, and torsion-free
   specialization `∇²V + R(V, ·)·` (`lieDerivConnection_of_isTorsionFree`).
3. **Model-space Christoffel PDE and coordinate constructor on open subsets**:
   `CovariantDerivative.lieDerivConnectionOp_christoffel_model_space` and
   `CovariantDerivative.connectionOfChristoffel` on `U : Opens E` with coordinate formulas for
   torsion, curvature, Ricci tensor, and connection Lie derivative.
4. **Affine Killing vector fields**:
   `CovariantDerivative.IsAffineKillingField`, Lie bracket closure
   (`IsAffineKillingField.mlieBracket`), compatibility with Riemannian Killing fields
   (`isAffineKillingField_of_isKillingField`), and Euclidean examples.

## Main declarations

- `CovariantDerivative.lieDerivConnectionOp`,
  `CovariantDerivative.lieDerivConnectionOp_eq_covariant`,
  `CovariantDerivative.lieDerivConnectionOp_smul_left`,
  `CovariantDerivative.lieDerivConnectionOp_smul_right`.
- `CovariantDerivative.lieDerivConnection`, `CovariantDerivative.lieDerivConnection_apply`,
  `CovariantDerivative.lieDerivConnection_of_isTorsionFree`.
- `CovariantDerivative.lieDerivConnectionOp_christoffel_model_space`,
  `CovariantDerivative.flatConnectionOpen`, `CovariantDerivative.connectionOfChristoffel`,
  `CovariantDerivative.christoffelSymbol_connectionOfChristoffel`,
  `CovariantDerivative.torsion_connectionOfChristoffel`,
  `CovariantDerivative.curvatureTensor_connectionOfChristoffel`,
  `CovariantDerivative.ricciTensor_connectionOfChristoffel`,
  `CovariantDerivative.lieDerivConnectionOp_connectionOfChristoffel`.
- `CovariantDerivative.IsAffineKillingField`,
  `CovariantDerivative.IsAffineKillingField.mlieBracket`,
  `CovariantDerivative.isAffineKillingField_of_isKillingField`,
  `CovariantDerivative.isAffineKillingField_const_leviCivitaConnection`,
  `CovariantDerivative.isAffineKillingField_continuousLinearMap_leviCivitaConnection`,
  `CovariantDerivative.not_isAffineKillingField_quadratic_euclideanSpace`.

## References

- K. Yano, *The Theory of Lie Derivatives and Its Applications*, North-Holland (1957), Chapter I,
  §4 and Chapter III, §2.
- J. A. Schouten, *Ricci-Calculus*, 2nd ed., Springer (1954), Chapter II, §10.
- S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience (1963),
  Chapter VI, §1–§2.
- D. Lovelock and H. Rund, *Tensors, Differential Forms, and Variational Principles*, Dover (1989).
-/

public section

noncomputable section

open Bundle FiberBundle Module TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

namespace CovariantDerivative

/-! ### Intrinsic Lie derivative operator on vector fields -/

section Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- The Lie derivative `(£_V ∇)(X, Y)` of an affine connection `cov` along a vector field `V`,
evaluated on vector fields `X` and `Y` at `x : M` via
`[V, ∇_X Y](x) - ∇_{[V, X](x)} Y - ∇_{X(x)} [V, Y]`. -/
def lieDerivConnectionOp (V X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  mlieBracket I V (fun y ↦ cov Y y (X y)) x -
    cov Y x (mlieBracket I V X x) - cov (mlieBracket I V Y) x (X x)

/-- Unapplied function-level formula for `CovariantDerivative.lieDerivConnectionOp`. -/
theorem lieDerivConnectionOp_def (V X Y : Π x : M, TangentSpace I x) :
    cov.lieDerivConnectionOp V X Y = fun x ↦
      mlieBracket I V (fun y ↦ cov Y y (X y)) x -
        cov Y x (mlieBracket I V X x) - cov (mlieBracket I V Y) x (X x) := by rfl

@[simp]
theorem lieDerivConnectionOp_apply (V X Y : Π x : M, TangentSpace I x) (x : M) :
    cov.lieDerivConnectionOp V X Y x =
      mlieBracket I V (fun y ↦ cov Y y (X y)) x -
        cov Y x (mlieBracket I V X x) - cov (mlieBracket I V Y) x (X x) := by rfl

theorem lieDerivConnectionOp_zero_field (X Y : Π x : M, TangentSpace I x) (x : M) :
    cov.lieDerivConnectionOp 0 X Y x = 0 := by
  simp [lieDerivConnectionOp, mlieBracket_zero_left, CovariantDerivative.zero]

theorem lieDerivConnectionOp_zero_left (V Y : Π x : M, TangentSpace I x) (x : M) :
    cov.lieDerivConnectionOp V 0 Y x = 0 := by
  have h0 : (fun y ↦ cov Y y ((0 : Π z : M, TangentSpace I z) y)) = 0 := funext fun _ ↦ by simp
  rw [lieDerivConnectionOp_apply, h0]; simp [mlieBracket_zero_right]

theorem lieDerivConnectionOp_zero_right (V X : Π x : M, TangentSpace I x) (x : M) :
    cov.lieDerivConnectionOp V X 0 x = 0 := by
  have h0 : (fun y ↦ cov (0 : Π z : M, TangentSpace I z) y (X y)) = 0 :=
    funext fun _ ↦ by simp [CovariantDerivative.zero]
  rw [lieDerivConnectionOp_apply, h0]; simp [mlieBracket_zero_right, CovariantDerivative.zero]

variable [FiniteDimensional ℝ E]

/-- Additivity of `cov.lieDerivConnectionOp` in the generating vector field `V`. -/
theorem lieDerivConnectionOp_add_field {V₁ V₂ X Y : Π x : M, TangentSpace I x}
    (hV₁ : CMDiff ∞ (T% V₁)) (hV₂ : CMDiff ∞ (T% V₂)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    cov.lieDerivConnectionOp (V₁ + V₂) X Y x =
      cov.lieDerivConnectionOp V₁ X Y x + cov.lieDerivConnectionOp V₂ X Y x := by
  have hV₁d := hV₁.mdifferentiable (by simp) x
  have hV₂d := hV₂.mdifferentiable (by simp) x
  have hbrY : mlieBracket I (V₁ + V₂) Y = mlieBracket I V₁ Y + mlieBracket I V₂ Y := funext fun y ↦
    mlieBracket_add_left (hV₁.mdifferentiable (by simp) y) (hV₂.mdifferentiable (by simp) y)
  have hd₁ := (contMDiff_mlieBracket hV₁ hY).mdifferentiable (by simp) x
  have hd₂ := (contMDiff_mlieBracket hV₂ hY).mdifferentiable (by simp) x
  simp only [lieDerivConnectionOp_apply, mlieBracket_add_left hV₁d hV₂d, hbrY,
    cov.isCovariantDerivativeOnUniv.add hd₁ hd₂, add_apply, map_add]; abel

/-- Negation in the generating vector field `V` for `cov.lieDerivConnectionOp`. -/
theorem lieDerivConnectionOp_neg_field {V X Y : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    cov.lieDerivConnectionOp (-V) X Y x = -cov.lieDerivConnectionOp V X Y x := by
  have hbrY : mlieBracket I (-V) Y = -mlieBracket I V Y := funext fun _ ↦ mlieBracket_neg_left
  have hd := (contMDiff_mlieBracket hV hY).mdifferentiable (by simp) x
  simp only [lieDerivConnectionOp_apply, mlieBracket_neg_left, hbrY,
    cov.isCovariantDerivativeOnUniv.neg hd, neg_apply, map_neg]; abel

/-- Subtraction in the generating vector field `V` for `cov.lieDerivConnectionOp`. -/
theorem lieDerivConnectionOp_sub_field {V₁ V₂ X Y : Π x : M, TangentSpace I x}
    (hV₁ : CMDiff ∞ (T% V₁)) (hV₂ : CMDiff ∞ (T% V₂)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    cov.lieDerivConnectionOp (V₁ - V₂) X Y x =
      cov.lieDerivConnectionOp V₁ X Y x - cov.lieDerivConnectionOp V₂ X Y x := by
  rw [sub_eq_add_neg, lieDerivConnectionOp_add_field cov hV₁ hV₂.neg_section hY x,
    lieDerivConnectionOp_neg_field cov hV₂ hY x, sub_eq_add_neg]

/-- Constant real scalar linearity in the generating vector field `V`. -/
theorem lieDerivConnectionOp_const_smul_field {V X Y : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hY : CMDiff ∞ (T% Y)) (c : ℝ) (x : M) :
    cov.lieDerivConnectionOp (c • V) X Y x = c • cov.lieDerivConnectionOp V X Y x := by
  have hVd := hV.mdifferentiable (by simp) x
  have hbrY : mlieBracket I (c • V) Y = c • mlieBracket I V Y :=
    funext fun y ↦ mlieBracket_const_smul_left (hV.mdifferentiable (by simp) y)
  have hd := (contMDiff_mlieBracket hV hY).mdifferentiable (by simp) x
  have hc : MDiffAt (fun _ : M ↦ c) x := (contMDiffAt_const (n := ∞)).mdifferentiableAt (by simp)
  have hsmul : cov (c • mlieBracket I V Y) x (X x) = c • cov (mlieBracket I V Y) x (X x) := by
    change cov ((fun _ : M ↦ c) • mlieBracket I V Y) x (X x) = _
    rw [cov.covariantDerivative_smul_section_apply hc hd, mvfderiv_const]; simp
  simp only [lieDerivConnectionOp_apply, mlieBracket_const_smul_left hVd, hbrY, hsmul, map_smul,
    smul_sub]

variable [ContMDiffCovariantDerivative cov ∞]

/-- For smooth vector fields `V`, `X`, `Y`, `cov.lieDerivConnectionOp V X Y` is smooth. -/
theorem contMDiff_lieDerivConnectionOp {V X Y : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (T% (cov.lieDerivConnectionOp V X Y)) :=
  (((contMDiff_mlieBracket hV (cov.contMDiff_apply hX hY)).sub_section
    (cov.contMDiff_apply (contMDiff_mlieBracket hV hX) hY)).sub_section
    (cov.contMDiff_apply hX (contMDiff_mlieBracket hV hY)))

/-! ### Yano–Schouten covariant curvature–torsion identity and tensoriality -/

private theorem contMDiff_torsion_apply {A B : Π x : M, TangentSpace I x}
    (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
    CMDiff ∞ (T% (fun y ↦ cov.torsion y (A y) (B y))) := by
  have heq : (fun y ↦ cov.torsion y (A y) (B y)) =
      (fun y ↦ cov B y (A y)) - (fun y ↦ cov A y (B y)) - mlieBracket I A B := funext fun y ↦
    cov.torsion_apply (hA.mdifferentiable (by simp) y) (hB.mdifferentiable (by simp) y)
  rw [congrArg (fun S : Π y : M, TangentSpace I y ↦ T% S) heq]
  exact ((cov.contMDiff_apply hA hB).sub_section (cov.contMDiff_apply hB hA)).sub_section
    (contMDiff_mlieBracket hA hB)

/-- **Yano–Schouten covariant curvature–torsion identity**: for any smooth affine connection `cov`
(possibly with torsion) and smooth vector fields `V`, `X`, `Y`,
`(£_V ∇)(X, Y) = ∇_X(∇_Y V) - ∇_{∇_X Y} V + R(V, X)Y + ∇_X(T(V, Y)) - T(V, ∇_X Y)`. -/
theorem lieDerivConnectionOp_eq_covariant {V X Y : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    cov.lieDerivConnectionOp V X Y x =
      cov (fun y ↦ cov V y (Y y)) x (X x) - cov V x (cov Y x (X x)) +
        cov.curvatureOperator V X Y x +
        cov (fun y ↦ cov.torsion y (V y) (Y y)) x (X x) -
        cov.torsion x (V x) (cov Y x (X x)) := by
  set W : Π y : M, TangentSpace I y := fun y ↦ cov Y y (X y)
  have hW : CMDiff ∞ (T% W) := cov.contMDiff_apply hX hY
  have hbr_eq {Z : Π y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) (y : M) :
      mlieBracket I V Z y = cov Z y (V y) - cov V y (Z y) - cov.torsion y (V y) (Z y) := by
    have h := cov.torsion_apply (hV.mdifferentiable (by simp) y) (hZ.mdifferentiable (by simp) y)
    calc mlieBracket I V Z y
        = (cov Z y (V y) - cov V y (Z y)) -
            (cov Z y (V y) - cov V y (Z y) - mlieBracket I V Z y) := by abel
      _ = cov Z y (V y) - cov V y (Z y) - cov.torsion y (V y) (Z y) := by rw [← h]
  have hVY : mlieBracket I V Y =
      ((fun y ↦ cov Y y (V y)) - fun y ↦ cov V y (Y y)) - fun y ↦ cov.torsion y (V y) (Y y) :=
    funext (hbr_eq hY)
  have hdYV := (cov.contMDiff_apply hV hY).mdifferentiable (by simp) x
  have hdVY := (cov.contMDiff_apply hY hV).mdifferentiable (by simp) x
  have hdDiff := ((cov.contMDiff_apply hV hY).sub_section
    (cov.contMDiff_apply hY hV)).mdifferentiable (by simp) x
  have hdT := (contMDiff_torsion_apply cov hV hY).mdifferentiable (by simp) x
  have hcovVY : cov (mlieBracket I V Y) x (X x) =
      cov (fun y ↦ cov Y y (V y)) x (X x) - cov (fun y ↦ cov V y (Y y)) x (X x) -
        cov (fun y ↦ cov.torsion y (V y) (Y y)) x (X x) := by
    rw [hVY, cov.isCovariantDerivativeOnUniv.sub hdDiff hdT,
      cov.isCovariantDerivativeOnUniv.sub hdYV hdVY]; simp only [sub_apply]
  rw [lieDerivConnectionOp_apply, hbr_eq hW x, hcovVY, curvatureOperator_apply]
  simp only [W]; abel

/-- Additivity of `cov.lieDerivConnectionOp` in the first tensor slot `X`. -/
theorem lieDerivConnectionOp_add_left {V X₁ X₂ Y : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hX₁ : CMDiff ∞ (T% X₁)) (hX₂ : CMDiff ∞ (T% X₂))
    (hY : CMDiff ∞ (T% Y)) (x : M) :
    cov.lieDerivConnectionOp V (X₁ + X₂) Y x =
      cov.lieDerivConnectionOp V X₁ Y x + cov.lieDerivConnectionOp V X₂ Y x := by
  rw [lieDerivConnectionOp_eq_covariant cov hV (hX₁.add_section hX₂) hY x,
    lieDerivConnectionOp_eq_covariant cov hV hX₁ hY x,
    lieDerivConnectionOp_eq_covariant cov hV hX₂ hY x,
    cov.curvatureOperator_add_second (Y := X₁) (Y' := X₂) hX₁ hX₂ hY]
  simp only [Pi.add_apply, map_add]; abel

/-- Additivity of `cov.lieDerivConnectionOp` in the second tensor slot `Y`. -/
theorem lieDerivConnectionOp_add_right {V X Y₁ Y₂ : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hX : CMDiff ∞ (T% X))
    (hY₁ : CMDiff ∞ (T% Y₁)) (hY₂ : CMDiff ∞ (T% Y₂)) (x : M) :
    cov.lieDerivConnectionOp V X (Y₁ + Y₂) x =
      cov.lieDerivConnectionOp V X Y₁ x + cov.lieDerivConnectionOp V X Y₂ x := by
  rw [lieDerivConnectionOp_eq_covariant cov hV hX (hY₁.add_section hY₂) x,
    lieDerivConnectionOp_eq_covariant cov hV hX hY₁ x,
    lieDerivConnectionOp_eq_covariant cov hV hX hY₂ x,
    cov.curvatureOperator_add_section hV hX hY₁ hY₂]
  have hVY : (fun y ↦ cov V y ((Y₁ + Y₂) y)) =
      (fun y ↦ cov V y (Y₁ y)) + fun y ↦ cov V y (Y₂ y) :=
    funext fun y ↦ map_add (cov V y) (Y₁ y) (Y₂ y)
  have hT : (fun y ↦ cov.torsion y (V y) ((Y₁ + Y₂) y)) =
      (fun y ↦ cov.torsion y (V y) (Y₁ y)) + fun y ↦ cov.torsion y (V y) (Y₂ y) :=
    funext fun y ↦ map_add (cov.torsion y (V y)) (Y₁ y) (Y₂ y)
  rw [hVY, hT,
    cov.isCovariantDerivativeOnUniv.add ((cov.contMDiff_apply hY₁ hV).mdifferentiable (by simp) x)
      ((cov.contMDiff_apply hY₂ hV).mdifferentiable (by simp) x),
    cov.isCovariantDerivativeOnUniv.add ((contMDiff_torsion_apply cov hV hY₁).mdifferentiable
      (by simp) x) ((contMDiff_torsion_apply cov hV hY₂).mdifferentiable (by simp) x),
    cov.isCovariantDerivativeOnUniv.add (hY₁.mdifferentiable (by simp) x)
      (hY₂.mdifferentiable (by simp) x)]
  simp only [Pi.add_apply, add_apply, map_add]; abel

/-- Function-linearity (`C^∞(M, ℝ)`-tensoriality) of `cov.lieDerivConnectionOp` in `X`. -/
theorem lieDerivConnectionOp_smul_left {f : M → ℝ} {V X Y : Π x : M, TangentSpace I x}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hV : CMDiff ∞ (T% V))
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    cov.lieDerivConnectionOp V (f • X) Y x = f x • cov.lieDerivConnectionOp V X Y x := by
  rw [lieDerivConnectionOp_eq_covariant cov hV (hf.smul_section hX) hY x,
    lieDerivConnectionOp_eq_covariant cov hV hX hY x,
    cov.curvatureOperator_smul_second (X := V) hf hX hY]
  simp only [Pi.smul_apply', map_smul, smul_add, smul_sub]

/-- Function-linearity (`C^∞(M, ℝ)`-tensoriality) of `cov.lieDerivConnectionOp` in `Y`. -/
theorem lieDerivConnectionOp_smul_right {f : M → ℝ} {V X Y : Π x : M, TangentSpace I x}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hV : CMDiff ∞ (T% V))
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    cov.lieDerivConnectionOp V X (f • Y) x = f x • cov.lieDerivConnectionOp V X Y x := by
  rw [lieDerivConnectionOp_eq_covariant cov hV hX (hf.smul_section hY) x,
    lieDerivConnectionOp_eq_covariant cov hV hX hY x,
    cov.curvatureOperator_smul_section hf hV hX hY]
  have hfx := hf.mdifferentiable (by simp) x
  have hVY : (fun y ↦ cov V y ((f • Y) y)) = f • fun y ↦ cov V y (Y y) :=
    funext fun y ↦ map_smul (cov V y) (f y) (Y y)
  have hT : (fun y ↦ cov.torsion y (V y) ((f • Y) y)) =
      f • fun y ↦ cov.torsion y (V y) (Y y) :=
    funext fun y ↦ map_smul (cov.torsion y (V y)) (f y) (Y y)
  rw [hVY, hT,
    cov.covariantDerivative_smul_section_apply hfx
      ((cov.contMDiff_apply hY hV).mdifferentiable (by simp) x) (X x),
    cov.covariantDerivative_smul_section_apply hfx
      ((contMDiff_torsion_apply cov hV hY).mdifferentiable (by simp) x) (X x),
    cov.covariantDerivative_smul_section_apply hfx (hY.mdifferentiable (by simp) x) (X x)]
  simp only [Pi.smul_apply', map_add, map_smul, smul_add, smul_sub]; abel

section Tensor

private def torsionDerivAux (V : Π y : M, TangentSpace I y) (x : M)
    (Y : Π y : M, TangentSpace I y) (u : TangentSpace I x) : TangentSpace I x :=
  cov (fun y ↦ cov.torsion y (V y) (Y y)) x u - cov.torsion x (V x) (cov Y x u)

private theorem torsionDerivAux_add {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V))
    (x : M) {Y₁ Y₂ : Π y : M, TangentSpace I y}
    (hY₁ : CMDiff ∞ (T% Y₁)) (hY₂ : CMDiff ∞ (T% Y₂)) (u : TangentSpace I x) :
    torsionDerivAux cov V x (Y₁ + Y₂) u =
      torsionDerivAux cov V x Y₁ u + torsionDerivAux cov V x Y₂ u := by
  have hT : (fun y ↦ cov.torsion y (V y) ((Y₁ + Y₂) y)) =
      (fun y ↦ cov.torsion y (V y) (Y₁ y)) + fun y ↦ cov.torsion y (V y) (Y₂ y) :=
    funext fun y ↦ map_add (cov.torsion y (V y)) (Y₁ y) (Y₂ y)
  simp only [torsionDerivAux, hT,
    cov.isCovariantDerivativeOnUniv.add
      ((contMDiff_torsion_apply cov hV hY₁).mdifferentiable (by simp) x)
      ((contMDiff_torsion_apply cov hV hY₂).mdifferentiable (by simp) x),
    cov.isCovariantDerivativeOnUniv.add (hY₁.mdifferentiable (by simp) x)
      (hY₂.mdifferentiable (by simp) x), add_apply, map_add]; abel

private theorem torsionDerivAux_smul {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V))
    (x : M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (u : TangentSpace I x) :
    torsionDerivAux cov V x (f • Y) u = f x • torsionDerivAux cov V x Y u := by
  have hfx := hf.mdifferentiable (by simp) x
  have hT : (fun y ↦ cov.torsion y (V y) ((f • Y) y)) =
      f • fun y ↦ cov.torsion y (V y) (Y y) :=
    funext fun y ↦ map_smul (cov.torsion y (V y)) (f y) (Y y)
  simp only [torsionDerivAux, hT,
    cov.covariantDerivative_smul_section_apply hfx
      ((contMDiff_torsion_apply cov hV hY).mdifferentiable (by simp) x) u,
    cov.covariantDerivative_smul_section_apply hfx (hY.mdifferentiable (by simp) x) u,
    map_add, map_smul, smul_sub]; abel

variable [T2Space M]

/-- Decomposition of `cov.lieDerivConnectionOp V X Y x` into `∇²V`, `R(V, X)Y`, and the covariant
derivative of torsion along `V`. -/
theorem lieDerivConnectionOp_eq_secondCovariantDerivative_add
    {V X Y : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    cov.lieDerivConnectionOp V X Y x =
      cov.secondCovariantDerivative cov V x (X x) (Y x) +
        cov.curvatureTensor x (V x) (X x) (Y x) +
        cov (fun y ↦ cov.torsion y (V y) (Y y)) x (X x) -
        cov.torsion x (V x) (cov Y x (X x)) := by
  rw [lieDerivConnectionOp_eq_covariant cov hV hX hY x,
    secondCovariantDerivative_apply cov cov hV x hY (X x), cov.curvatureTensor_apply x hV hX hY]

/-- For a torsion-free smooth connection `cov`, `(£_V ∇)(X, Y) = ∇²V(X, Y) + R(V, X)Y`. -/
theorem lieDerivConnectionOp_of_isTorsionFree (ht : cov.IsTorsionFree)
    {V X Y : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    cov.lieDerivConnectionOp V X Y x =
      cov.secondCovariantDerivative cov V x (X x) (Y x) +
        cov.curvatureTensor x (V x) (X x) (Y x) := by
  have ht0 : cov.torsion = 0 := (cov.isTorsionFree_iff_torsion_eq_zero).mp ht
  have hT0 : (fun y ↦ cov.torsion y (V y) (Y y)) = 0 := funext fun y ↦ by simp [ht0]
  rw [lieDerivConnectionOp_eq_secondCovariantDerivative_add cov hV hX hY x, hT0]
  simp [ht0, CovariantDerivative.zero]

private def torsionDerivValue (V : Π y : M, TangentSpace I y) (x : M)
    (u v : TangentSpace I x) : TangentSpace I x :=
  torsionDerivAux cov V x (Classical.choose (exists_contMDiff_section_eq I E ∞ v)) u

private theorem torsionDerivValue_eq {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V))
    (x : M) {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (u : TangentSpace I x) :
    torsionDerivValue cov V x u (Y x) = torsionDerivAux cov V x Y u :=
  TauCeti.Manifold.eq_of_contMDiff_tensorial (I := I)
    (fun Z ↦ torsionDerivAux cov V x Z u) x
    (fun hZ hZ' ↦ torsionDerivAux_add cov hV x hZ hZ' u)
    (fun hf hZ ↦ torsionDerivAux_smul cov hV x hf hZ u)
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (Y x))).1 hY
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (Y x))).2

private def torsionDerivBilin {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  LinearMap.mk₂ ℝ (torsionDerivValue cov V x)
    (fun u₁ u₂ v ↦ by simp only [torsionDerivValue, torsionDerivAux, map_add]; abel)
    (fun c u v ↦ by simp only [torsionDerivValue, torsionDerivAux, map_smul, smul_sub])
    (fun u v₁ v₂ ↦ by
      obtain ⟨Y₁, hY₁, rfl⟩ := exists_contMDiff_section_eq I E ∞ v₁
      obtain ⟨Y₂, hY₂, rfl⟩ := exists_contMDiff_section_eq I E ∞ v₂
      rw [← Pi.add_apply Y₁ Y₂, torsionDerivValue_eq cov hV x (hY₁.add_section hY₂),
        torsionDerivValue_eq cov hV x hY₁, torsionDerivValue_eq cov hV x hY₂,
        torsionDerivAux_add cov hV x hY₁ hY₂])
    (fun c u v ↦ by
      obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
      have h := torsionDerivValue_eq cov hV x ((contMDiff_const (c := c)).smul_section hY) u
      rw [torsionDerivAux_smul cov hV x contMDiff_const hY,
        ← torsionDerivValue_eq cov hV x hY] at h
      simpa only [Pi.smul_apply'] using h)

/-- The Lie derivative `(£_V ∇)_x` of a smooth connection `cov` along `V`, bundled as a pointwise
`ℝ`-bilinear `(1, 2)`-tensor (`0` when `V` is not smooth). -/
def lieDerivConnection (V : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x := by
  classical
  exact if hV : CMDiff ∞ (T% V) then
    cov.secondCovariantDerivative cov V x + cov.curvatureTensor x (V x) +
      torsionDerivBilin cov hV x
  else 0

@[simp]
theorem lieDerivConnection_of_not_contMDiff {V : Π x : M, TangentSpace I x}
    (hV : ¬CMDiff ∞ (T% V)) (x : M) :
    cov.lieDerivConnection V x = 0 := by
  classical simp [lieDerivConnection, hV]

/-- On smooth vector fields `V`, `X`, `Y`, `cov.lieDerivConnection` agrees with
`cov.lieDerivConnectionOp V X Y x`. -/
theorem lieDerivConnection_apply {V X Y : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    cov.lieDerivConnection V x (X x) (Y x) = cov.lieDerivConnectionOp V X Y x := by
  classical
  simp only [lieDerivConnection, hV, ↓reduceDIte, LinearMap.add_apply]
  change cov.secondCovariantDerivative cov V x (X x) (Y x) +
      cov.curvatureTensor x (V x) (X x) (Y x) + torsionDerivValue cov V x (X x) (Y x) = _
  rw [torsionDerivValue_eq cov hV x hY (X x), torsionDerivAux,
    lieDerivConnectionOp_eq_secondCovariantDerivative_add cov hV hX hY x]; abel

/-- Pointwise characterization of `cov.lieDerivConnection V x` on smooth vector fields. -/
theorem eq_lieDerivConnection_iff {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (x : M) (B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
    B = cov.lieDerivConnection V x ↔
      ∀ (X Y : Π y : M, TangentSpace I y), CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
        B (X x) (Y x) = cov.lieDerivConnectionOp V X Y x := by
  refine ⟨fun h X Y hX hY ↦ h ▸ cov.lieDerivConnection_apply hV hX hY x, fun h ↦ ?_⟩
  ext u v
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  rw [h X Y hX hY, cov.lieDerivConnection_apply hV hX hY x]

/-- For a torsion-free smooth connection `cov` and smooth vector field `V`,
`(£_V ∇)_x = ∇²V_x + R_x(V_x, ·)·`. -/
theorem lieDerivConnection_of_isTorsionFree (ht : cov.IsTorsionFree)
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) (x : M) (u v : TangentSpace I x) :
    cov.lieDerivConnection V x u v =
      cov.secondCovariantDerivative cov V x u v + cov.curvatureTensor x (V x) u v := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  rw [cov.lieDerivConnection_apply hV hX hY x,
    cov.lieDerivConnectionOp_of_isTorsionFree ht hV hX hY x]

@[simp]
theorem lieDerivConnection_zero (x : M) :
    cov.lieDerivConnection (0 : Π y : M, TangentSpace I y) x = 0 :=
  ((cov.eq_lieDerivConnection_iff (contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)) x 0).mpr
    fun X Y _ _ ↦ by
      change (0 : TangentSpace I x) = cov.lieDerivConnectionOp 0 X Y x
      exact (cov.lieDerivConnectionOp_zero_field X Y x).symm).symm

/-- Additivity of `cov.lieDerivConnection` in the generating smooth vector field `V`. -/
theorem lieDerivConnection_add {V₁ V₂ : Π x : M, TangentSpace I x}
    (hV₁ : CMDiff ∞ (T% V₁)) (hV₂ : CMDiff ∞ (T% V₂)) (x : M) :
    cov.lieDerivConnection (V₁ + V₂) x =
      cov.lieDerivConnection V₁ x + cov.lieDerivConnection V₂ x := by
  refine ((cov.eq_lieDerivConnection_iff (hV₁.add_section hV₂) x _).mpr fun X Y hX hY ↦ ?_).symm
  simp only [LinearMap.add_apply, cov.lieDerivConnection_apply hV₁ hX hY x,
    cov.lieDerivConnection_apply hV₂ hX hY x, cov.lieDerivConnectionOp_add_field hV₁ hV₂ hY x]

/-- Constant scalar linearity of `cov.lieDerivConnection` in the generating smooth field `V`. -/
theorem lieDerivConnection_const_smul {V : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (c : ℝ) (x : M) :
    cov.lieDerivConnection (c • V) x = c • cov.lieDerivConnection V x := by
  refine ((cov.eq_lieDerivConnection_iff hV.const_smul_section x _).mpr fun X Y hX hY ↦ ?_).symm
  simp only [LinearMap.smul_apply, cov.lieDerivConnection_apply hV hX hY x,
    cov.lieDerivConnectionOp_const_smul_field hV hY c x]

/-- Negation of `cov.lieDerivConnection` in the generating smooth vector field `V`. -/
theorem lieDerivConnection_neg {V : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (x : M) :
    cov.lieDerivConnection (-V) x = -cov.lieDerivConnection V x := by
  refine ((cov.eq_lieDerivConnection_iff hV.neg_section x _).mpr fun X Y hX hY ↦ ?_).symm
  simp only [LinearMap.neg_apply, cov.lieDerivConnection_apply hV hX hY x,
    cov.lieDerivConnectionOp_neg_field hV hY x]

/-- Subtraction of `cov.lieDerivConnection` in the generating smooth vector field `V`. -/
theorem lieDerivConnection_sub {V₁ V₂ : Π x : M, TangentSpace I x}
    (hV₁ : CMDiff ∞ (T% V₁)) (hV₂ : CMDiff ∞ (T% V₂)) (x : M) :
    cov.lieDerivConnection (V₁ - V₂) x =
      cov.lieDerivConnection V₁ x - cov.lieDerivConnection V₂ x := by
  rw [sub_eq_add_neg, cov.lieDerivConnection_add hV₁ hV₂.neg_section x,
    cov.lieDerivConnection_neg hV₂ x, sub_eq_add_neg]

end Tensor

end Operator

/-! ### Affine Killing vector fields (infinitesimal affine collineations) -/

section AffineKilling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- A vector field `V` on `M` is an **affine Killing vector field** (infinitesimal affine
collineation) for `cov` if `V` is smooth and `(£_V ∇)(X, Y)` vanishes for all smooth `X` and `Y`. -/
def IsAffineKillingField (V : Π x : M, TangentSpace I x) : Prop :=
  CMDiff ∞ (T% V) ∧
    ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, cov.lieDerivConnectionOp V X Y x = 0

/-- Unapplied definition of `CovariantDerivative.IsAffineKillingField`. -/
theorem isAffineKillingField_def :
    cov.IsAffineKillingField = fun (V : Π x : M, TangentSpace I x) ↦
      CMDiff ∞ (T% V) ∧
        ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
          CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
            ∀ x : M, cov.lieDerivConnectionOp V X Y x = 0 := by rfl

@[simp]
theorem isAffineKillingField_iff {V : Π x : M, TangentSpace I x} :
    cov.IsAffineKillingField V ↔
      CMDiff ∞ (T% V) ∧
        ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
          CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
            ∀ x : M, cov.lieDerivConnectionOp V X Y x = 0 := by rfl

/-- Smoothness of an affine Killing vector field. -/
theorem IsAffineKillingField.contMDiff
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {V : Π x : M, TangentSpace I x} (hV : cov.IsAffineKillingField V) :
    CMDiff ∞ (T% V) := hV.1

/-- Vanishing of `cov.lieDerivConnectionOp V X Y` for an affine Killing vector field `V`. -/
theorem IsAffineKillingField.lieDerivConnectionOp_eq_zero
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {V : Π x : M, TangentSpace I x} (hV : cov.IsAffineKillingField V)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    cov.lieDerivConnectionOp V X Y x = 0 := hV.2 hX hY x

/-- The zero vector field is an affine Killing vector field. -/
theorem isAffineKillingField_zero :
    cov.IsAffineKillingField (0 : Π x : M, TangentSpace I x) :=
  ⟨contMDiff_zeroSection ℝ (TangentSpace I : M → Type _),
    fun _ _ _ _ ↦ cov.lieDerivConnectionOp_zero_field _ _⟩

private theorem mlieBracket_covariantDerivative_of_isAffineKillingField
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {V X Y : Π x : M, TangentSpace I x}
    (hV : cov.IsAffineKillingField V) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    mlieBracket I V (fun y ↦ cov Y y (X y)) =
      fun y ↦ cov Y y (mlieBracket I V X y) + cov (mlieBracket I V Y) y (X y) := by
  funext y
  have h := hV.lieDerivConnectionOp_eq_zero hX hY y
  rw [lieDerivConnectionOp_apply, sub_eq_zero, sub_eq_iff_eq_add] at h
  rw [h, add_comm (cov (mlieBracket I V Y) y (X y))]

variable [FiniteDimensional ℝ E]

/-- The sum of two affine Killing vector fields is an affine Killing vector field. -/
theorem IsAffineKillingField.add {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {V₁ V₂ : Π x : M, TangentSpace I x}
    (h₁ : cov.IsAffineKillingField V₁) (h₂ : cov.IsAffineKillingField V₂) :
    cov.IsAffineKillingField (V₁ + V₂) :=
  ⟨h₁.contMDiff.add_section h₂.contMDiff, fun _ _ hX hY x ↦ by
    rw [cov.lieDerivConnectionOp_add_field h₁.contMDiff h₂.contMDiff hY x,
      h₁.lieDerivConnectionOp_eq_zero hX hY x, h₂.lieDerivConnectionOp_eq_zero hX hY x, add_zero]⟩

/-- The negation of an affine Killing vector field is an affine Killing vector field. -/
theorem IsAffineKillingField.neg {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {V : Π x : M, TangentSpace I x} (h : cov.IsAffineKillingField V) :
    cov.IsAffineKillingField (-V) :=
  ⟨h.contMDiff.neg_section, fun _ _ hX hY x ↦ by
    rw [cov.lieDerivConnectionOp_neg_field h.contMDiff hY x,
      h.lieDerivConnectionOp_eq_zero hX hY x, neg_zero]⟩

/-- The difference of two affine Killing vector fields is an affine Killing vector field. -/
theorem IsAffineKillingField.sub {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {V₁ V₂ : Π x : M, TangentSpace I x}
    (h₁ : cov.IsAffineKillingField V₁) (h₂ : cov.IsAffineKillingField V₂) :
    cov.IsAffineKillingField (V₁ - V₂) :=
  sub_eq_add_neg V₁ V₂ ▸ h₁.add h₂.neg

/-- A real scalar multiple of an affine Killing vector field is an affine Killing vector field. -/
theorem IsAffineKillingField.const_smul
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {V : Π x : M, TangentSpace I x} (h : cov.IsAffineKillingField V) (c : ℝ) :
    cov.IsAffineKillingField (c • V) :=
  ⟨h.contMDiff.const_smul_section, fun _ _ hX hY x ↦ by
    rw [cov.lieDerivConnectionOp_const_smul_field h.contMDiff hY c x,
      h.lieDerivConnectionOp_eq_zero hX hY x, smul_zero]⟩

variable [ContMDiffCovariantDerivative cov ∞]

/-- Characterization of `cov.IsAffineKillingField V` by vanishing of `cov.lieDerivConnection V`. -/
theorem isAffineKillingField_iff_lieDerivConnection_eq_zero [T2Space M]
    {V : Π x : M, TangentSpace I x} :
    cov.IsAffineKillingField V ↔
      CMDiff ∞ (T% V) ∧ ∀ x : M, cov.lieDerivConnection V x = 0 :=
  ⟨fun ⟨hV, h0⟩ ↦ ⟨hV, fun x ↦ ((cov.eq_lieDerivConnection_iff hV x 0).mpr
    fun _ _ hX hY ↦ by simpa using (h0 hX hY x).symm).symm⟩, fun ⟨hV, h0⟩ ↦ ⟨hV, fun X Y hX hY x ↦
      by rw [← cov.lieDerivConnection_apply hV hX hY x, h0 x]; simp⟩⟩

private theorem mlieBracket_mlieBracket_left_eq_sub {U V Z : Π y : M, TangentSpace I y}
    (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    VectorField.mlieBracket I (VectorField.mlieBracket I U V) Z x =
      VectorField.mlieBracket I U (VectorField.mlieBracket I V Z) x -
        VectorField.mlieBracket I V (VectorField.mlieBracket I U Z) x := by
  have : IsManifold I (minSmoothness ℝ 3) M := IsManifold.of_le (n := ∞) (by simp)
  have hm2 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by simp
  have hjac :=
    congrFun (leibniz_identity_mlieBracket (hU.of_le hm2) (hV.of_le hm2) (hZ.of_le hm2)) x
  simp only [Pi.add_apply] at hjac
  calc VectorField.mlieBracket I (VectorField.mlieBracket I U V) Z x
      = (VectorField.mlieBracket I (VectorField.mlieBracket I U V) Z x +
          VectorField.mlieBracket I V (VectorField.mlieBracket I U Z) x) -
        VectorField.mlieBracket I V (VectorField.mlieBracket I U Z) x := by abel
    _ = VectorField.mlieBracket I U (VectorField.mlieBracket I V Z) x -
          VectorField.mlieBracket I V (VectorField.mlieBracket I U Z) x := by rw [← hjac]

/-- **Lie bracket closure of affine Killing vector fields**: the Lie bracket `[U, V]` of two
affine Killing vector fields for `cov` is again an affine Killing vector field for `cov`. -/
theorem IsAffineKillingField.mlieBracket {U V : Π x : M, TangentSpace I x}
    (hU : cov.IsAffineKillingField U) (hV : cov.IsAffineKillingField V) :
    cov.IsAffineKillingField (VectorField.mlieBracket I U V) := by
  refine ⟨contMDiff_mlieBracket hU.contMDiff hV.contMDiff, fun X Y hX hY x ↦ ?_⟩
  set W : Π y : M, TangentSpace I y := fun y ↦ cov Y y (X y)
  have hW : CMDiff ∞ (T% W) := cov.contMDiff_apply hX hY
  have hstep {A B : Π y : M, TangentSpace I y}
      (hA : cov.IsAffineKillingField A) (hB : cov.IsAffineKillingField B) :
      VectorField.mlieBracket I A (VectorField.mlieBracket I B W) x =
        cov Y x (VectorField.mlieBracket I A (VectorField.mlieBracket I B X) x) +
          cov (VectorField.mlieBracket I A Y) x (VectorField.mlieBracket I B X x) +
          cov (VectorField.mlieBracket I B Y) x (VectorField.mlieBracket I A X x) +
          cov (VectorField.mlieBracket I A (VectorField.mlieBracket I B Y)) x (X x) := by
    have hBX := contMDiff_mlieBracket hB.contMDiff hX
    have hBY := contMDiff_mlieBracket hB.contMDiff hY
    rw [mlieBracket_covariantDerivative_of_isAffineKillingField hB hX hY]
    change VectorField.mlieBracket I A
      ((fun y ↦ cov Y y (VectorField.mlieBracket I B X y)) +
        fun y ↦ cov (VectorField.mlieBracket I B Y) y (X y)) x = _
    rw [mlieBracket_add_right ((cov.contMDiff_apply hBX hY).mdifferentiable (by simp) x)
      ((cov.contMDiff_apply hX hBY).mdifferentiable (by simp) x),
      congrFun (mlieBracket_covariantDerivative_of_isAffineKillingField hA hBX hY) x,
      congrFun (mlieBracket_covariantDerivative_of_isAffineKillingField hA hX hBY) x]; abel
  have hUV_Y : VectorField.mlieBracket I (VectorField.mlieBracket I U V) Y =
      VectorField.mlieBracket I U (VectorField.mlieBracket I V Y) -
        VectorField.mlieBracket I V (VectorField.mlieBracket I U Y) :=
    funext (mlieBracket_mlieBracket_left_eq_sub hU.contMDiff hV.contMDiff hY)
  have hd₁ := (contMDiff_mlieBracket hU.contMDiff
    (contMDiff_mlieBracket hV.contMDiff hY)).mdifferentiable (by simp) x
  have hd₂ := (contMDiff_mlieBracket hV.contMDiff
    (contMDiff_mlieBracket hU.contMDiff hY)).mdifferentiable (by simp) x
  rw [lieDerivConnectionOp_apply]
  change VectorField.mlieBracket I (VectorField.mlieBracket I U V) W x -
      cov Y x (VectorField.mlieBracket I (VectorField.mlieBracket I U V) X x) -
      cov (VectorField.mlieBracket I (VectorField.mlieBracket I U V) Y) x (X x) = 0
  rw [mlieBracket_mlieBracket_left_eq_sub hU.contMDiff hV.contMDiff hW x, hstep hU hV, hstep hV hU,
    mlieBracket_mlieBracket_left_eq_sub hU.contMDiff hV.contMDiff hX x, map_sub, hUV_Y,
    cov.isCovariantDerivativeOnUniv.sub hd₁ hd₂, sub_apply]; abel

/-- Every Riemannian Killing vector field is an affine Killing vector field for any smooth
metric-compatible torsion-free connection. -/
theorem isAffineKillingField_of_isKillingField [T2Space M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.IsTorsionFree) {V : Π x : M, TangentSpace I x}
    (hV : TauCeti.Manifold.IsKillingField I V) :
    cov.IsAffineKillingField V := by
  rw [cov.isAffineKillingField_iff_lieDerivConnection_eq_zero]
  refine ⟨hV.contMDiff, fun x ↦ ?_⟩
  ext u v
  have ht0 : cov.torsion = 0 := (cov.isTorsionFree_iff_torsion_eq_zero).mp ht
  rw [cov.lieDerivConnection_of_isTorsionFree ht hV.contMDiff x u v,
    hV.secondCovariantDerivative_eq_curvatureTensor hcov ht0 x u v,
    cov.curvatureTensor_antisymm x (V x) u]; simp

end AffineKilling

/-! ### Coordinate Christoffel formula on model spaces and open coordinate patches -/

section GlobalFrameLieDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_sum_tangent {κ : Type*} (s : Finset κ)
    (F : κ → Π y : M, TangentSpace I y) (hF : ∀ i ∈ s, CMDiff ∞ (T% (F i))) :
    CMDiff ∞ (T% (∑ i ∈ s, F i)) :=
  (ContMDiff.sum_section hF).congr fun y ↦ by simp [Finset.sum_apply]

private theorem mlieBracket_sum_left_global {κ : Type*} (s : Finset κ)
    (F : κ → Π y : M, TangentSpace I y) (W : Π y : M, TangentSpace I y)
    (hF : ∀ i ∈ s, CMDiff ∞ (T% (F i))) (x : M) :
    mlieBracket I (∑ i ∈ s, F i) W x = ∑ i ∈ s, mlieBracket I (F i) W x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mlieBracket_zero_left]
  | @insert a s ha ih =>
    have haF := hF a (Finset.mem_insert_self a s)
    have hsF := contMDiff_sum_tangent s F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha,
      mlieBracket_add_left (haF.mdifferentiable (by simp) x) (hsF.mdifferentiable (by simp) x),
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private theorem mlieBracket_sum_right_global {κ : Type*} (s : Finset κ)
    (V : Π y : M, TangentSpace I y) (F : κ → Π y : M, TangentSpace I y)
    (hF : ∀ i ∈ s, CMDiff ∞ (T% (F i))) (x : M) :
    mlieBracket I V (∑ i ∈ s, F i) x = ∑ i ∈ s, mlieBracket I V (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mlieBracket_zero_right]
  | @insert a s ha ih =>
    have haF := hF a (Finset.mem_insert_self a s)
    have hsF := contMDiff_sum_tangent s F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha,
      mlieBracket_add_right (haF.mdifferentiable (by simp) x) (hsF.mdifferentiable (by simp) x),
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private theorem localFrameCoeff_lieDerivConnectionOp_of_source_eq_univ
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x₀ : M)
    (hsrc : (extChartAt I x₀).source = Set.univ)
    {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) (mu lam nu : ι) (x : M) :
    let e := trivializationAt E (TangentSpace I) x₀
    let Γ := fun i k j y ↦ TauCeti.Manifold.christoffelSymbol I b e cov i j k y
    let X := e.localFrame b
    let Vc := fun sig y ↦ e.localFrameCoeff I b sig y (V y)
    e.localFrameCoeff I b lam x (cov.lieDerivConnectionOp V (X mu) (X nu) x) =
      ∑ sig, Vc sig x * mvfderiv I (Γ mu lam nu) x (X sig x) -
        ∑ sig, Γ mu sig nu x * mvfderiv I (Vc lam) x (X sig x) +
        ∑ sig, Γ sig lam nu x * mvfderiv I (Vc sig) x (X mu x) +
        ∑ sig, Γ mu lam sig x * mvfderiv I (Vc sig) x (X nu x) +
        mvfderiv I (fun y ↦ mvfderiv I (Vc lam) y (X nu y)) x (X mu x) := by
  classical
  intro e Γ X Vc
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hmem_src (y : M) : y ∈ (extChartAt I x₀).source := hsrc ▸ Set.mem_univ y
  have hmem (y : M) : y ∈ e.baseSet := by
    rw [show e.baseSet = (chartAt H x₀).source from TangentBundle.trivializationAt_baseSet ..,
      ← extChartAt_source I x₀]; exact hmem_src y
  have hbase : e.baseSet = Set.univ := Set.eq_univ_of_forall hmem
  have hX (i : ι) : CMDiff ∞ (T% (X i)) :=
    contMDiffOn_univ.mp (hbase ▸ e.contMDiffOn_localFrame_baseSet (I := I) ∞ b i)
  have hVc (sig : ι) : ContMDiff I 𝓘(ℝ) ∞ (Vc sig) :=
    contMDiffOn_univ.mp
      (hbase ▸ contMDiffOn_baseSet_localFrameCoeff (I := I) (e := e) b hV.contMDiffOn sig)
  have hΓ (i k j : ι) : ContMDiff I 𝓘(ℝ) ∞ (Γ i k j) :=
    contMDiffOn_univ.mp ((hbase ▸ contMDiffOn_baseSet_localFrameCoeff (I := I) (e := e) b
      (cov.contMDiff_apply (hX i) (hX j)).contMDiffOn k).congr fun y _ ↦
        TauCeti.Manifold.christoffelSymbol_apply (I := I) b (e := e) (cov := cov) (x := y) i j k)
  have hdual (i j : ι) : e.localFrameCoeff I b i x (X j x) = if i = j then 1 else 0 :=
    TauCeti.Manifold.localFrameCoeff_localFrame b (hmem x) i j
  have hΓ_eq (i j k : ι) : e.localFrameCoeff I b k x (cov (X j) x (X i x)) = Γ i k j x :=
    (TauCeti.Manifold.christoffelSymbol_apply (I := I) b (e := e) (cov := cov) (x := x) i j k).symm
  have hV_sum : V = ∑ sig, Vc sig • X sig := funext fun y ↦ by
    simpa [Vc, X, Finset.sum_apply, Pi.smul_apply'] using
      e.eq_sum_localFrameCoeff_smul (I := I) (b := b) (s := V) (hmem y)
  have hVx_sum : V x = ∑ sig, Vc sig x • X sig x := by
    simpa [Finset.sum_apply, Pi.smul_apply'] using congrFun hV_sum x
  have hbrX (i j : ι) (y : M) : mlieBracket I (X i) (X j) y = 0 :=
    TauCeti.Manifold.mlieBracket_localFrame_trivializationAt b x₀ (hmem_src y) i j
  have hbrV (a : ι) : mlieBracket I V (X a) =
      -∑ sig, (fun y ↦ mvfderiv I (Vc sig) y (X a y)) • X sig := funext fun y ↦ by
    conv_lhs => rw [hV_sum]
    rw [mlieBracket_sum_left_global Finset.univ (fun sig ↦ Vc sig • X sig) (X a)
      (fun sig _ ↦ (hVc sig).smul_section (hX sig)) y]
    simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply', ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun sig _ ↦ ?_
    rw [mlieBracket_smul_left ((hVc sig).mdifferentiable (by simp) y)
      ((hX sig).mdifferentiable (by simp) y), hbrX sig a y, smul_zero, add_zero]
    exact neg_smul _ _
  have hW_sum : (fun y ↦ cov (X nu) y (X mu y)) = ∑ rho, Γ mu rho nu • X rho := funext fun y ↦ by
    simpa [Γ, X, Finset.sum_apply, Pi.smul_apply'] using
      TauCeti.Manifold.covariantDerivative_localFrame_eq_sum_christoffelSymbol
        (I := I) b (e := e) (cov := cov) (x := y) mu nu
  have hterm1 : e.localFrameCoeff I b lam x
      (mlieBracket I V (fun y ↦ cov (X nu) y (X mu y)) x) =
      ∑ sig, Vc sig x * mvfderiv I (Γ mu lam nu) x (X sig x) -
        ∑ sig, Γ mu sig nu x * mvfderiv I (Vc lam) x (X sig x) := by
    rw [hW_sum, mlieBracket_sum_right_global Finset.univ V (fun rho ↦ Γ mu rho nu • X rho)
      (fun rho _ ↦ (hΓ mu rho nu).smul_section (hX rho)) x]
    have hstep (rho : ι) : mlieBracket I V (Γ mu rho nu • X rho) x =
        mvfderiv I (Γ mu rho nu) x (V x) • X rho x -
          Γ mu rho nu x • ∑ sig, mvfderiv I (Vc sig) x (X rho x) • X sig x := by
      rw [mlieBracket_smul_right ((hΓ mu rho nu).mdifferentiable (by simp) x)
        ((hX rho).mdifferentiable (by simp) x), congrFun (hbrV rho) x]
      simp [Finset.sum_apply, sub_eq_add_neg]; rfl
    simp only [hstep, map_sum, map_sub, map_smul, smul_eq_mul, hdual, Finset.sum_sub_distrib]
    have hA : (∑ rho, mvfderiv I (Γ mu rho nu) x (V x) * (if lam = rho then 1 else 0)) =
        ∑ sig, Vc sig x * mvfderiv I (Γ mu lam nu) x (X sig x) := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        hVx_sum, map_sum, map_smul, smul_eq_mul]
    have hB : (∑ rho, Γ mu rho nu x *
        ∑ sig, mvfderiv I (Vc sig) x (X rho x) * (if lam = sig then 1 else 0)) =
        ∑ sig, Γ mu sig nu x * mvfderiv I (Vc lam) x (X sig x) :=
      Finset.sum_congr rfl fun rho _ ↦ by
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hA, hB]
  have hterm2 : e.localFrameCoeff I b lam x (-cov (X nu) x (mlieBracket I V (X mu) x)) =
      ∑ sig, Γ sig lam nu x * mvfderiv I (Vc sig) x (X mu x) := by
    rw [congrFun (hbrV mu) x]
    simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply', map_neg, neg_neg, map_sum,
      map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun sig _ ↦ by rw [hΓ_eq sig nu lam, mul_comm]
  have hdVnu (sig : ι) : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ mvfderiv I (Vc sig) y (X nu y)) :=
    contMDiffOn_univ.mp ((hVc sig).contMDiffOn.contMDiffOn_mvfderiv_apply isOpen_univ
      (hX nu).contMDiffOn le_rfl)
  have hterm3 : e.localFrameCoeff I b lam x (-cov (mlieBracket I V (X nu)) x (X mu x)) =
      mvfderiv I (fun y ↦ mvfderiv I (Vc lam) y (X nu y)) x (X mu x) +
        ∑ sig, Γ mu lam sig x * mvfderiv I (Vc sig) x (X nu x) := by
    have hsum_d : MDiffAt (T% (∑ sig, (fun y ↦ mvfderiv I (Vc sig) y (X nu y)) • X sig)) x :=
      (contMDiff_sum_tangent Finset.univ _ fun sig _ ↦
        (hdVnu sig).smul_section (hX sig)).mdifferentiable (by simp) x
    rw [hbrV nu, cov.isCovariantDerivativeOnUniv.neg hsum_d, neg_apply, neg_neg,
      TauCeti.Manifold.covariantDerivative_sum cov.isCovariantDerivativeOnUniv trivial
        (fun sig _ ↦ ((hdVnu sig).smul_section (hX sig)).mdifferentiable (by simp) x)]
    simp only [FunLike.coe_sum, Finset.sum_apply, map_sum]
    have hstep (sig : ι) : e.localFrameCoeff I b lam x
        (cov ((fun y ↦ mvfderiv I (Vc sig) y (X nu y)) • X sig) x (X mu x)) =
        (if lam = sig then mvfderiv I (fun y ↦ mvfderiv I (Vc sig) y (X nu y)) x (X mu x)
          else 0) + Γ mu lam sig x * mvfderiv I (Vc sig) x (X nu x) := by
      rw [cov.covariantDerivative_smul_section_apply ((hdVnu sig).mdifferentiable (by simp) x)
        ((hX sig).mdifferentiable (by simp) x) (X mu x), map_add, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, hdual lam sig, hΓ_eq mu sig lam]
      split_ifs <;> ring
    simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsplit : cov.lieDerivConnectionOp V (X mu) (X nu) x =
      mlieBracket I V (fun y ↦ cov (X nu) y (X mu y)) x +
        (-cov (X nu) x (mlieBracket I V (X mu) x)) +
        (-cov (mlieBracket I V (X nu)) x (X mu x)) := by rw [lieDerivConnectionOp_apply]; abel
  rw [hsplit, map_add, map_add, hterm1, hterm2, hterm3]; ring

end GlobalFrameLieDeriv

section ModelSpaceChristoffel

private theorem localFrame_model_space_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (b : Module.Basis ι ℝ E) (x₀ : E) (i : ι) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).localFrame b i =
      (fun _ ↦ b i : Π y : E, TangentSpace 𝓘(ℝ, E) y) := funext fun y ↦ by
  have hy : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet := by
    simp [TangentBundle.trivializationAt_baseSet]
  rw [← TauCeti.Manifold.symmL_basis_eq_localFrame b hy i, TangentBundle.symmL_model_space]; rfl

private theorem localFrameCoeff_model_space_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} (b : Module.Basis ι ℝ E) (x₀ : E) (k : ι) (y : E)
    (v : TangentSpace 𝓘(ℝ, E) y) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).localFrameCoeff 𝓘(ℝ, E) b k y v =
      b.repr (v : E) k := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  have hy : y ∈ e.baseSet := by simp [e, TangentBundle.trivializationAt_baseSet]
  let s : Π z : E, TangentSpace 𝓘(ℝ, E) z := FiberBundle.extend E v
  exact (congrArg (e.localFrameCoeff 𝓘(ℝ, E) b k y) (FiberBundle.extend_apply_self E v).symm).trans
    ((e.localFrameCoeff_eq_coeff (I := 𝓘(ℝ, E)) (b := b) (s := s) hy).trans
      (by simp [e, s, FiberBundle.extend_apply_self]))

/-- **Coordinate Christoffel formula for the Lie derivative of a connection on a model space**:
for any smooth connection `cov` on a finite-dimensional real normed space `E` with basis `b`,
writing `Γ mu lam nu y` for `christoffelSymbol ... mu nu lam y`, the `lam`-th component of
`(£_V ∇)(b_mu, b_nu)(z)` equals the classical coordinate PDE in `V` and `Γ`. -/
theorem lieDerivConnectionOp_christoffel_model_space
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (cov : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : E → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (x₀ : E)
    {V : Π y : E, TangentSpace 𝓘(ℝ, E) y} (hV : CMDiff ∞ (T% V)) (mu lam nu : ι) (z : E) :
    let Γ := fun i k j y ↦
      TauCeti.Manifold.christoffelSymbol 𝓘(ℝ, E) b
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀) cov i j k y
    b.repr (cov.lieDerivConnectionOp V
      (fun _ ↦ b mu : Π y : E, TangentSpace 𝓘(ℝ, E) y)
      (fun _ ↦ b nu : Π y : E, TangentSpace 𝓘(ℝ, E) y) z) lam =
      ∑ sig, b.repr (V z) sig * fderiv ℝ (fun y ↦ Γ mu lam nu y) z (b sig) -
        ∑ sig, Γ mu sig nu z * fderiv ℝ (fun y ↦ b.repr (V y) lam) z (b sig) +
        ∑ sig, Γ sig lam nu z * fderiv ℝ (fun y ↦ b.repr (V y) sig) z (b mu) +
        ∑ sig, Γ mu lam sig z * fderiv ℝ (fun y ↦ b.repr (V y) sig) z (b nu) +
        fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ b.repr (V w) lam) y (b nu)) z (b mu) := by
  have h := localFrameCoeff_lieDerivConnectionOp_of_source_eq_univ cov b x₀ (by simp) hV mu lam nu z
  simp only [localFrame_model_space_eq b x₀, localFrameCoeff_model_space_eq b x₀,
    mvfderiv_eq_fderiv] at h
  exact h

end ModelSpaceChristoffel

/-! ### Christoffel constructor and coordinate formulas on open submanifolds `Opens E` -/

section OpenChristoffel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

/-- The constant coordinate basis vector field `∂_i` on an open subset `U : Opens E` associated
to a basis `b : Module.Basis ι ℝ E`. -/
def openBasisField (U : Opens E) (b : Module.Basis ι ℝ E) (i : ι) (x : U) :
    TangentSpace 𝓘(ℝ, E) x :=
  (tangentSpaceCastModel 𝓘(ℝ, E) x).symm (b i)

theorem openBasisField_apply (U : Opens E) (b : Module.Basis ι ℝ E) (i : ι) (x : U) :
    openBasisField U b i x = (tangentSpaceCastModel 𝓘(ℝ, E) x).symm (b i) := by rfl

@[simp]
theorem tangentSpaceCastModel_openBasisField (U : Opens E) (b : Module.Basis ι ℝ E)
    (i : ι) (x : U) :
    tangentSpaceCastModel 𝓘(ℝ, E) x (openBasisField U b i x) = b i :=
  (tangentSpaceCastModel 𝓘(ℝ, E) x).apply_symm_apply (b i)

omit [NormedSpace ℝ E] in
private theorem achart_opens_eq {U : Opens E} (x₀ y : U) : achart E x₀ = achart E y := by
  apply Subtype.ext; change chartAt E x₀ = chartAt E y
  rw [TopologicalSpace.Opens.chartAt_eq, TopologicalSpace.Opens.chartAt_eq,
    chartAt_self_eq, chartAt_self_eq]

private theorem trivializationAt_opens_eq {U : Opens E} (x₀ y : U) :
    trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀ =
      trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) y :=
  congrArg (tangentBundleCore 𝓘(ℝ, E) U).localTriv (achart_opens_eq x₀ y)

private theorem extChartAt_opens_source_eq_univ {U : Opens E} (x₀ : U) :
    (extChartAt 𝓘(ℝ, E) x₀).source = Set.univ := by
  simp [extChartAt, TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]

private theorem mem_extChartAt_opens_source {U : Opens E} (x₀ y : U) :
    y ∈ (extChartAt 𝓘(ℝ, E) x₀).source :=
  extChartAt_opens_source_eq_univ x₀ ▸ Set.mem_univ y

private theorem trivializationAt_opens_baseSet_eq_univ {U : Opens E} (x₀ : U) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀).baseSet = Set.univ := by
  ext y; simp [TangentBundle.trivializationAt_baseSet, TopologicalSpace.Opens.chartAt_eq,
    OpenPartialHomeomorph.subtypeRestr_source]

private theorem mem_trivializationAt_opens_baseSet {U : Opens E} (x₀ y : U) :
    y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀).baseSet :=
  trivializationAt_opens_baseSet_eq_univ x₀ ▸ Set.mem_univ y

private theorem symmL_trivializationAt_opens {U : Opens E} (x₀ y : U) (v : E) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀).symmL ℝ y v =
      (tangentSpaceCastModel 𝓘(ℝ, E) y).symm v := by
  have h : ∀ (e₁ e₂ : Trivialization E (TotalSpace.proj : TangentBundle 𝓘(ℝ, E) U → U))
      [MemTrivializationAtlas e₁] [MemTrivializationAtlas e₂],
      e₁ = e₂ → e₁.symmL ℝ y v = e₂.symmL ℝ y v := by rintro e₁ _ _ _ rfl; rfl
  exact (h _ _ (trivializationAt_opens_eq x₀ y)).trans
    (TauCeti.Manifold.symmL_trivializationAt_self y v)

private theorem continuousLinearMapAt_trivializationAt_opens {U : Opens E} (x₀ y : U)
    (v : TangentSpace 𝓘(ℝ, E) y) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀).continuousLinearMapAt ℝ y v =
      tangentSpaceCastModel 𝓘(ℝ, E) y v := by
  have h : ∀ (e₁ e₂ : Trivialization E (TotalSpace.proj : TangentBundle 𝓘(ℝ, E) U → U))
      [MemTrivializationAtlas e₁] [MemTrivializationAtlas e₂],
      e₁ = e₂ → e₁.continuousLinearMapAt ℝ y v = e₂.continuousLinearMapAt ℝ y v := by
    rintro e₁ _ _ _ rfl; rfl
  exact (h _ _ (trivializationAt_opens_eq x₀ y)).trans
    (TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self y v)

private theorem localFrame_opens_eq {U : Opens E} (b : Module.Basis ι ℝ E) (x₀ : U) (i : ι) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀).localFrame b i =
      openBasisField U b i := funext fun y ↦ by
  rw [← TauCeti.Manifold.symmL_basis_eq_localFrame b (mem_trivializationAt_opens_baseSet x₀ y) i,
    symmL_trivializationAt_opens x₀ y]; rfl

private theorem localFrameCoeff_opens_eq {U : Opens E} (b : Module.Basis ι ℝ E)
    (x₀ y : U) (k : ι) (v : TangentSpace 𝓘(ℝ, E) y) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀).localFrameCoeff 𝓘(ℝ, E) b k y v =
      b.repr (tangentSpaceCastModel 𝓘(ℝ, E) y v) k := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀
  have hy : y ∈ e.baseSet := mem_trivializationAt_opens_baseSet x₀ y
  let s : Π z : U, TangentSpace 𝓘(ℝ, E) z := FiberBundle.extend E v
  rw [← FiberBundle.extend_apply_self E v,
    e.localFrameCoeff_eq_coeff (I := 𝓘(ℝ, E)) (b := b) (s := s) hy,
    ← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hy,
    continuousLinearMapAt_trivializationAt_opens x₀ y (s y)]

private theorem contMDiff_openBasisField_of_any {n : ℕ∞ω} (U : Opens E)
    (b : Module.Basis ι ℝ E) (i : ι) : CMDiff n (T% (openBasisField U b i)) := by
  classical
  by_cases hU : Nonempty U
  · obtain ⟨x₀⟩ := hU
    have : ContMDiffVectorBundle ω E (TangentSpace 𝓘(ℝ, E) : U → Type _) 𝓘(ℝ, E) :=
      TangentBundle.contMDiffVectorBundle
    rw [← localFrame_opens_eq b x₀ i]
    exact (contMDiffOn_univ.mp (trivializationAt_opens_baseSet_eq_univ x₀ ▸
      (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀).contMDiffOn_localFrame_baseSet
        (I := 𝓘(ℝ, E)) ω b i)).of_le le_top
  · exact fun x ↦ False.elim (hU ⟨x⟩)

/-- Each constant coordinate basis vector field `openBasisField U b i` on `U : Opens E` is
smooth. -/
theorem contMDiff_openBasisField (U : Opens E) (b : Module.Basis ι ℝ E) (i : ι) :
    CMDiff ∞ (T% (openBasisField U b i)) :=
  contMDiff_openBasisField_of_any U b i

variable [FiniteDimensional ℝ E]

/-- Constant coordinate basis vector fields on `U : Opens E` commute under the Lie bracket. -/
@[simp]
theorem mlieBracket_openBasisField (U : Opens E) (b : Module.Basis ι ℝ E) (i j : ι) (x : U) :
    mlieBracket 𝓘(ℝ, E) (openBasisField U b i) (openBasisField U b j) x = 0 := by
  rw [← localFrame_opens_eq b x i, ← localFrame_opens_eq b x j]
  exact TauCeti.Manifold.mlieBracket_localFrame_trivializationAt b x
    (mem_extChartAt_opens_source x x) i j

private theorem frameCovariantDerivative_opens_eq {U : Opens E} (x x₀ : U) :
    TauCeti.Manifold.frameCovariantDerivative 𝓘(ℝ, E) (Module.finBasis ℝ E)
      (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x) =
      TauCeti.Manifold.frameCovariantDerivative 𝓘(ℝ, E) (Module.finBasis ℝ E)
        (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀) := by
  have h : ∀ (e₁ e₂ : Trivialization E (TotalSpace.proj : TangentBundle 𝓘(ℝ, E) U → U))
      [MemTrivializationAtlas e₁] [MemTrivializationAtlas e₂], e₁ = e₂ →
      TauCeti.Manifold.frameCovariantDerivative 𝓘(ℝ, E) (Module.finBasis ℝ E) e₁ =
        TauCeti.Manifold.frameCovariantDerivative 𝓘(ℝ, E) (Module.finBasis ℝ E) e₂ := by
    rintro e₁ _ _ _ rfl; rfl
  exact h _ _ (trivializationAt_opens_eq x x₀)

/-- The canonical flat affine connection on an open subset `U : Opens E` of a finite-dimensional
real normed space `E`, differentiating vector fields componentwise along `E`. -/
def flatConnectionOpen (U : Opens E) :
    CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : U → Type _) where
  toFun Y x :=
    TauCeti.Manifold.frameCovariantDerivative 𝓘(ℝ, E) (Module.finBasis ℝ E)
      (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x) Y x
  isCovariantDerivativeOnUniv := by
    classical
    by_cases hU : Nonempty U
    · obtain ⟨x₀⟩ := hU
      have hfn : (fun (Y : Π x : U, TangentSpace 𝓘(ℝ, E) x) (x : U) ↦
          TauCeti.Manifold.frameCovariantDerivative 𝓘(ℝ, E) (Module.finBasis ℝ E)
            (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x) Y x) =
          TauCeti.Manifold.frameCovariantDerivative 𝓘(ℝ, E) (Module.finBasis ℝ E)
            (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀) :=
        funext fun Y ↦ funext fun x ↦
          congrFun (congrFun (frameCovariantDerivative_opens_eq x x₀) Y) x
      rw [hfn, ← trivializationAt_opens_baseSet_eq_univ x₀]
      exact TauCeti.Manifold.isCovariantDerivativeOn_frameCovariantDerivative (Module.finBasis ℝ E)
    · exact ⟨fun {σ σ' x} _ _ _ ↦ False.elim (hU ⟨x⟩), fun {σ g x} _ _ _ ↦ False.elim (hU ⟨x⟩)⟩

/-- Smoothness of `CovariantDerivative.flatConnectionOpen` on any open subset `U : Opens E`. -/
instance instContMDiffCovariantDerivativeFlatConnectionOpen (U : Opens E) (n : ℕ∞ω) :
    ContMDiffCovariantDerivative (flatConnectionOpen U) n := by
  classical
  rw [← contMDiffCovariantDerivativeOn_univ_iff]
  by_cases hU : Nonempty U
  · obtain ⟨x₀⟩ := hU
    have : ContMDiffVectorBundle ω E (TangentSpace 𝓘(ℝ, E) : U → Type _) 𝓘(ℝ, E) :=
      TangentBundle.contMDiffVectorBundle
    have hfn : (flatConnectionOpen U).toFun =
        TauCeti.Manifold.frameCovariantDerivative 𝓘(ℝ, E) (Module.finBasis ℝ E)
          (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀) :=
      funext fun Y ↦ funext fun x ↦
        congrFun (congrFun (frameCovariantDerivative_opens_eq x x₀) Y) x
    rw [hfn, ← trivializationAt_opens_baseSet_eq_univ x₀]
    exact TauCeti.Manifold.contMDiffCovariantDerivativeOn_frameCovariantDerivative
      (I := 𝓘(ℝ, E)) (m := ω) (k := ω) (n := n) (Module.finBasis ℝ E) le_top le_top
  · exact ⟨fun {σ} _ x _ ↦ False.elim (hU ⟨x⟩)⟩

private theorem flatConnectionOpen_apply_of_mdifferentiableAt (U : Opens E)
    {Y : Π x : U, TangentSpace 𝓘(ℝ, E) x} {x : U} (hY : MDiffAt (T% Y) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    tangentSpaceCastModel 𝓘(ℝ, E) x (flatConnectionOpen U Y x v) =
      mvfderiv 𝓘(ℝ, E) (fun y : U ↦ tangentSpaceCastModel 𝓘(ℝ, E) y (Y y)) x v := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x
  have hx : x ∈ e.baseSet := mem_trivializationAt_opens_baseSet x x
  let g : U → E := fun y ↦ tangentSpaceCastModel 𝓘(ℝ, E) y (Y y)
  have hg_eq : g = fun y ↦ (e ((T% Y) y)).2 := funext fun y ↦ by
    rw [show (T% Y) y = ⟨y, Y y⟩ from rfl,
      ← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e
        (mem_trivializationAt_opens_baseSet x y),
      continuousLinearMapAt_trivializationAt_opens x y]
  have hg : MDiffAt g x := by
    rw [hg_eq]; simpa using (e.mdifferentiableAt_section_iff 𝓘(ℝ, E) Y hx).1 hY
  have h1 := TauCeti.Manifold.frameCovariantDerivative_eq_symmL_comp (I := 𝓘(ℝ, E))
    (Module.finBasis ℝ E) (e := e) (σ := Y) hg.hasMFDerivAt
    (fun i ↦ Filter.Eventually.of_forall fun z ↦ by
      dsimp only [e]; rw [localFrameCoeff_opens_eq (Module.finBasis ℝ E) x z i (Y z),
        Basis.coord_apply]) hx
  exact (congrArg (tangentSpaceCastModel 𝓘(ℝ, E) x) (congrArg (· v) h1)).trans
    ((congrArg (tangentSpaceCastModel 𝓘(ℝ, E) x)
      (symmL_trivializationAt_opens x x (mvfderiv 𝓘(ℝ, E) g x v))).trans
      ((tangentSpaceCastModel 𝓘(ℝ, E) x).apply_symm_apply _))

variable [Fintype ι]

private def coordOpenCLM {U : Opens E} (b : Module.Basis ι ℝ E) (i : ι) (x : U) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap (b.coord i)).comp
    (tangentSpaceCastModel 𝓘(ℝ, E) x).toContinuousLinearMap

private def christoffelOneFormOpen (U : Opens E) (b : Module.Basis ι ℝ E)
    (Γ : ι → ι → ι → U → ℝ) (x : U) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  ∑ mu, ∑ lam, ∑ nu,
    (coordOpenCLM b nu x).smulRight
      ((coordOpenCLM b mu x).smulRight (Γ mu lam nu x • openBasisField U b lam x))

private theorem christoffelOneFormOpen_apply (U : Opens E) (b : Module.Basis ι ℝ E)
    (Γ : ι → ι → ι → U → ℝ) (x : U) (y₀ x₀ : TangentSpace 𝓘(ℝ, E) x) :
    christoffelOneFormOpen U b Γ x y₀ x₀ =
      ∑ mu, ∑ lam, ∑ nu,
        (b.repr (tangentSpaceCastModel 𝓘(ℝ, E) x x₀) mu *
          b.repr (tangentSpaceCastModel 𝓘(ℝ, E) x y₀) nu * Γ mu lam nu x) •
          openBasisField U b lam x := by
  simp only [christoffelOneFormOpen, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, coordOpenCLM,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearMap.coe_toContinuousLinearMap', Basis.coord_apply, smul_smul]
  exact Finset.sum_congr rfl fun mu _ ↦ Finset.sum_congr rfl fun lam _ ↦
    Finset.sum_congr rfl fun nu _ ↦ by congr 1; ring

/-- **Affine connection on an open subset `U : Opens E` specified by Christoffel functions `Γ`**:
here `Γ mu lam nu x` denotes the `lam`-th basis component of `∇_{∂_mu} ∂_nu` at `x ∈ U` relative to
`openBasisField U b`. -/
def connectionOfChristoffel (U : Opens E) (b : Module.Basis ι ℝ E) (Γ : ι → ι → ι → U → ℝ) :
    CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : U → Type _) :=
  (flatConnectionOpen U).addOneForm (christoffelOneFormOpen U b Γ)

/-- Evaluation formula for `connectionOfChristoffel` on a differentiable vector field `Y`. -/
theorem connectionOfChristoffel_apply (U : Opens E) (b : Module.Basis ι ℝ E)
    (Γ : ι → ι → ι → U → ℝ) {Y : Π x : U, TangentSpace 𝓘(ℝ, E) x} {x : U}
    (hY : MDiffAt (T% Y) x) (v : TangentSpace 𝓘(ℝ, E) x) :
    tangentSpaceCastModel 𝓘(ℝ, E) x (connectionOfChristoffel U b Γ Y x v) =
      mvfderiv 𝓘(ℝ, E) (fun y : U ↦ tangentSpaceCastModel 𝓘(ℝ, E) y (Y y)) x v +
        ∑ mu, ∑ lam, ∑ nu,
          (b.repr (tangentSpaceCastModel 𝓘(ℝ, E) x v) mu *
            b.repr (tangentSpaceCastModel 𝓘(ℝ, E) x (Y x)) nu * Γ mu lam nu x) • b lam := by
  rw [connectionOfChristoffel, addOneForm_apply, add_apply, map_add,
    flatConnectionOpen_apply_of_mdifferentiableAt U hY v, christoffelOneFormOpen_apply]
  simp only [map_sum, map_smul, tangentSpaceCastModel_openBasisField]

/-- Action of `connectionOfChristoffel U b Γ` on the coordinate basis vector fields:
`∇_{∂_mu} ∂_nu(x) = ∑ lam, Γ mu lam nu x • ∂_lam(x)`. -/
@[simp]
theorem connectionOfChristoffel_openBasisField (U : Opens E) (b : Module.Basis ι ℝ E)
    (Γ : ι → ι → ι → U → ℝ) (mu nu : ι) (x : U) :
    connectionOfChristoffel U b Γ (openBasisField U b nu) x (openBasisField U b mu x) =
      ∑ lam, Γ mu lam nu x • openBasisField U b lam x := by
  classical
  apply (tangentSpaceCastModel 𝓘(ℝ, E) x).injective
  have hY := (contMDiff_openBasisField U b nu).mdifferentiable (by simp) x
  have hconst : (fun y : U ↦ tangentSpaceCastModel 𝓘(ℝ, E) y (openBasisField U b nu y)) =
      fun _ ↦ b nu := funext fun y ↦ tangentSpaceCastModel_openBasisField U b nu y
  rw [connectionOfChristoffel_apply U b Γ hY, hconst, mvfderiv_const]
  simp [Basis.repr_self, Finsupp.single_apply, ite_mul, mul_ite]

/-- The frame Christoffel symbol `christoffelSymbol ... mu nu lam x` of
`connectionOfChristoffel U b Γ` recovers `Γ mu lam nu x`. -/
theorem christoffelSymbol_connectionOfChristoffel (U : Opens E) (b : Module.Basis ι ℝ E)
    (Γ : ι → ι → ι → U → ℝ) (x₀ x : U) (mu nu lam : ι) :
    TauCeti.Manifold.christoffelSymbol 𝓘(ℝ, E) b
      (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀)
      (connectionOfChristoffel U b Γ) mu nu lam x = Γ mu lam nu x := by
  classical
  rw [TauCeti.Manifold.christoffelSymbol_apply, localFrame_opens_eq b x₀ nu,
    localFrame_opens_eq b x₀ mu, connectionOfChristoffel_openBasisField,
    localFrameCoeff_opens_eq b x₀ x lam]
  simp [Basis.repr_self, Finsupp.single_apply]

/-- When all component functions `Γ mu lam nu : U → ℝ` are `C^n`, `connectionOfChristoffel U b Γ`
is a `C^n` affine connection (`ContMDiffCovariantDerivative ... n`) for every `n : ℕ∞ω`. -/
theorem contMDiffCovariantDerivative_connectionOfChristoffel {n : ℕ∞ω} (U : Opens E)
    (b : Module.Basis ι ℝ E) (Γ : ι → ι → ι → U → ℝ)
    (hΓ : ∀ mu lam nu, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n (Γ mu lam nu)) :
    ContMDiffCovariantDerivative (connectionOfChristoffel U b Γ) n := by
  classical
  rw [← contMDiffCovariantDerivativeOn_univ_iff]
  by_cases hU : Nonempty U
  · obtain ⟨x₀⟩ := hU
    have : ContMDiffVectorBundle n E (TangentSpace 𝓘(ℝ, E) : U → Type _) 𝓘(ℝ, E) :=
      TangentBundle.contMDiffVectorBundle
    refine ⟨fun {σ} hσ ↦ ContMDiffOn.add_section
      ((inferInstance : ContMDiffCovariantDerivative (flatConnectionOpen U) n
        ).contMDiff.contMDiff hσ) ?_⟩
    let e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x₀
    have hbase : e.baseSet = Set.univ := trivializationAt_opens_baseSet_eq_univ x₀
    have hσ_base : CMDiff[e.baseSet] n (T% σ) := hbase ▸ hσ.of_le le_self_add
    have hcoeff (nu : ι) : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) n
        (fun x ↦ b.repr (tangentSpaceCastModel 𝓘(ℝ, E) x (σ x)) nu) Set.univ :=
      (hbase ▸ contMDiffOn_baseSet_localFrameCoeff (I := 𝓘(ℝ, E)) (e := e) b hσ_base nu).congr
        fun x _ ↦ (localFrameCoeff_opens_eq b x₀ x nu (σ x)).symm
    refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (b := b) (e := e) (e' := e)
      (f := id) (u := Set.univ) contMDiffOn_id (fun _ _ ↦ by simp [hbase]) fun mu ↦ ?_
    let S (lam nu : ι) : Π x : U, TangentSpace 𝓘(ℝ, E) x :=
      (fun x ↦ b.repr (tangentSpaceCastModel 𝓘(ℝ, E) x (σ x)) nu * Γ mu lam nu x) •
        openBasisField U b lam
    have hS (lam : ι) : CMDiff[Set.univ] n (T% (∑ nu, S lam nu)) :=
      (ContMDiffOn.sum_section (s := Finset.univ) (t := S lam) fun nu _ ↦
        ContMDiffOn.smul_section ((hcoeff nu).mul (hΓ mu lam nu).contMDiffOn)
          (contMDiff_openBasisField_of_any U b lam).contMDiffOn).congr
        fun y _ ↦ by simp [Finset.sum_apply]
    refine (ContMDiffOn.sum_section (s := Finset.univ) (t := fun lam ↦ ∑ nu, S lam nu)
      fun lam _ ↦ hS lam).congr fun y _ ↦ ?_
    have hlf : e.localFrame b mu y = openBasisField U b mu y :=
      congrFun (localFrame_opens_eq b x₀ mu) y
    simp only [S, id_eq, hlf, christoffelOneFormOpen_apply, tangentSpaceCastModel_openBasisField,
      Basis.repr_self, Finsupp.single_apply, ite_mul, one_mul, zero_mul, ite_smul, zero_smul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_apply, Pi.smul_apply']
  · exact ⟨fun {σ} _ x _ ↦ False.elim (hU ⟨x⟩)⟩

/-- Coordinate torsion formula for `connectionOfChristoffel U b Γ`: the `lam`-th component of
`T(∂_mu, ∂_nu)(x)` equals `Γ mu lam nu x - Γ nu lam mu x`. -/
theorem torsion_connectionOfChristoffel (U : Opens E) (b : Module.Basis ι ℝ E)
    (Γ : ι → ι → ι → U → ℝ) (mu lam nu : ι) (x : U) :
    b.repr (tangentSpaceCastModel 𝓘(ℝ, E) x
      ((connectionOfChristoffel U b Γ).torsion x
        (openBasisField U b mu x) (openBasisField U b nu x))) lam =
      Γ mu lam nu x - Γ nu lam mu x := by
  classical
  have hmu := (contMDiff_openBasisField U b mu).mdifferentiable (by simp) x
  have hnu := (contMDiff_openBasisField U b nu).mdifferentiable (by simp) x
  rw [(connectionOfChristoffel U b Γ).torsion_apply hmu hnu, mlieBracket_openBasisField,
    sub_zero, connectionOfChristoffel_openBasisField, connectionOfChristoffel_openBasisField]
  simp [Basis.repr_self, Finsupp.single_apply]

/-- `connectionOfChristoffel U b Γ` is torsion-free if and only if `Γ` is symmetric in its first
and third indices: `Γ mu lam nu x = Γ nu lam mu x`. -/
theorem isTorsionFree_connectionOfChristoffel_iff (U : Opens E) (b : Module.Basis ι ℝ E)
    (Γ : ι → ι → ι → U → ℝ) :
    (connectionOfChristoffel U b Γ).IsTorsionFree ↔
      ∀ (mu lam nu : ι) (x : U), Γ mu lam nu x = Γ nu lam mu x := by
  rw [(connectionOfChristoffel U b Γ).isTorsionFree_iff_torsion_eq_zero]
  refine ⟨fun h0 mu lam nu x ↦ ?_, fun hsymm ↦ ?_⟩
  · have h := torsion_connectionOfChristoffel U b Γ mu lam nu x
    rw [h0] at h; simpa [sub_eq_zero] using h.symm
  · funext x; ext u v
    simp only [Pi.zero_apply, zero_apply]
    have hexp (w : TangentSpace 𝓘(ℝ, E) x) :
        w = ∑ i, b.repr (tangentSpaceCastModel 𝓘(ℝ, E) x w) i • openBasisField U b i x :=
      (tangentSpaceCastModel 𝓘(ℝ, E) x).injective (by simp [Basis.sum_repr])
    rw [hexp u, hexp v]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, Finset.smul_sum]
    refine Finset.sum_eq_zero fun nu _ ↦ Finset.sum_eq_zero fun mu _ ↦ ?_
    have h0 : (connectionOfChristoffel U b Γ).torsion x
        (openBasisField U b mu x) (openBasisField U b nu x) = 0 :=
      (tangentSpaceCastModel 𝓘(ℝ, E) x).injective <| b.repr.injective <| Finsupp.ext fun lam ↦ by
        simp [torsion_connectionOfChristoffel U b Γ mu lam nu x, hsymm mu lam nu x]
    simp only [h0, smul_zero]

/-- Coordinate curvature tensor formula for `connectionOfChristoffel U b Γ` on `U : Opens E`. -/
theorem curvatureTensor_connectionOfChristoffel (U : Opens E) (b : Module.Basis ι ℝ E)
    (Γ : ι → ι → ι → U → ℝ)
    (hΓ : ∀ mu lam nu, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (Γ mu lam nu)) (mu nu rho lam : ι) (x : U) :
    let _ : ContMDiffCovariantDerivative (connectionOfChristoffel U b Γ) ∞ :=
      contMDiffCovariantDerivative_connectionOfChristoffel U b Γ hΓ
    b.repr (tangentSpaceCastModel 𝓘(ℝ, E) x
      ((connectionOfChristoffel U b Γ).curvatureTensor x
        (openBasisField U b mu x) (openBasisField U b nu x) (openBasisField U b rho x))) lam =
      mvfderiv 𝓘(ℝ, E) (Γ nu lam rho) x (openBasisField U b mu x) -
        mvfderiv 𝓘(ℝ, E) (Γ mu lam rho) x (openBasisField U b nu x) +
        ∑ sig, (Γ mu lam sig x * Γ nu sig rho x - Γ nu lam sig x * Γ mu sig rho x) := by
  intro _
  have : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 3) U := IsManifold.of_le (n := ∞) (by simp)
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x
  have _ : ContMDiffCovariantDerivativeOn E 1 (connectionOfChristoffel U b Γ).toFun e.baseSet :=
    (trivializationAt_opens_baseSet_eq_univ x).symm ▸
      (contMDiffCovariantDerivative_connectionOfChristoffel U b Γ
        fun mu lam nu ↦ (hΓ mu lam nu).of_le (by simp)).contMDiff
  rw [(connectionOfChristoffel U b Γ).curvatureTensor_apply x
    (contMDiff_openBasisField U b mu) (contMDiff_openBasisField U b nu)
    (contMDiff_openBasisField U b rho)]
  have hΓ_eq (i j k : ι) : TauCeti.Manifold.christoffelSymbol 𝓘(ℝ, E) b
      (trivializationAt E (TangentSpace 𝓘(ℝ, E) : U → Type _) x)
      (connectionOfChristoffel U b Γ) i j k = Γ i k j :=
    funext fun y ↦ christoffelSymbol_connectionOfChristoffel U b Γ x y i j k
  have h := (connectionOfChristoffel U b Γ).localFrameCoeff_curvatureOperator b x
    (mem_extChartAt_opens_source x x) mu nu rho lam
  simp only [localFrame_opens_eq b x, localFrameCoeff_opens_eq b x x, hΓ_eq] at h
  rw [h]; congr 1; exact Finset.sum_congr rfl fun sig _ ↦ by ring

/-- Coordinate Ricci tensor formula for `connectionOfChristoffel U b Γ` on `U : Opens E`. -/
theorem ricciTensor_connectionOfChristoffel (U : Opens E) (b : Module.Basis ι ℝ E)
    (Γ : ι → ι → ι → U → ℝ)
    (hΓ : ∀ mu lam nu, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (Γ mu lam nu)) (mu nu : ι) (x : U) :
    let _ : ContMDiffCovariantDerivative (connectionOfChristoffel U b Γ) ∞ :=
      contMDiffCovariantDerivative_connectionOfChristoffel U b Γ hΓ
    (connectionOfChristoffel U b Γ).ricciTensor x
        (openBasisField U b mu x) (openBasisField U b nu x) =
      ∑ lam, (mvfderiv 𝓘(ℝ, E) (Γ mu lam nu) x (openBasisField U b lam x) -
        mvfderiv 𝓘(ℝ, E) (Γ lam lam nu) x (openBasisField U b mu x) +
        ∑ sig, (Γ lam lam sig x * Γ mu sig nu x - Γ mu lam sig x * Γ lam sig nu x)) := by
  intro _
  let bx : Module.Basis ι ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    b.map (tangentSpaceCastModel 𝓘(ℝ, E) x).symm.toLinearEquiv
  rw [(connectionOfChristoffel U b Γ).ricciTensor_eq_sum x bx]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  have hbx : bx lam = openBasisField U b lam x := by simp [bx, openBasisField_apply]
  have hrepr (w : TangentSpace 𝓘(ℝ, E) x) :
      bx.repr w lam = b.repr (tangentSpaceCastModel 𝓘(ℝ, E) x w) lam := by simp [bx]
  rw [hbx, hrepr]
  exact curvatureTensor_connectionOfChristoffel U b Γ hΓ lam mu nu lam x

/-- Coordinate formula for the Lie derivative `(£_V ∇)(∂_mu, ∂_nu)` of
`connectionOfChristoffel U b Γ` on an open coordinate patch `U : Opens E`. -/
theorem lieDerivConnectionOp_connectionOfChristoffel (U : Opens E) (b : Module.Basis ι ℝ E)
    (Γ : ι → ι → ι → U → ℝ)
    (hΓ : ∀ mu lam nu, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (Γ mu lam nu))
    {V : Π y : U, TangentSpace 𝓘(ℝ, E) y} (hV : CMDiff ∞ (T% V)) (mu lam nu : ι) (x : U) :
    let Vc := fun sig (y : U) ↦ b.repr (tangentSpaceCastModel 𝓘(ℝ, E) y (V y)) sig
    b.repr (tangentSpaceCastModel 𝓘(ℝ, E) x
      ((connectionOfChristoffel U b Γ).lieDerivConnectionOp V
        (openBasisField U b mu) (openBasisField U b nu) x)) lam =
      ∑ sig, Vc sig x * mvfderiv 𝓘(ℝ, E) (Γ mu lam nu) x (openBasisField U b sig x) -
        ∑ sig, Γ mu sig nu x * mvfderiv 𝓘(ℝ, E) (Vc lam) x (openBasisField U b sig x) +
        ∑ sig, Γ sig lam nu x * mvfderiv 𝓘(ℝ, E) (Vc sig) x (openBasisField U b mu x) +
        ∑ sig, Γ mu lam sig x * mvfderiv 𝓘(ℝ, E) (Vc sig) x (openBasisField U b nu x) +
        mvfderiv 𝓘(ℝ, E)
          (fun y ↦ mvfderiv 𝓘(ℝ, E) (Vc lam) y (openBasisField U b nu y)) x
          (openBasisField U b mu x) := by
  let _ : ContMDiffCovariantDerivative (connectionOfChristoffel U b Γ) ∞ :=
    contMDiffCovariantDerivative_connectionOfChristoffel U b Γ hΓ
  have h := localFrameCoeff_lieDerivConnectionOp_of_source_eq_univ
    (connectionOfChristoffel U b Γ) b x (extChartAt_opens_source_eq_univ x) hV mu lam nu x
  simp only [localFrame_opens_eq b x, localFrameCoeff_opens_eq b x,
    christoffelSymbol_connectionOfChristoffel U b Γ x] at h
  exact h

end OpenChristoffel

/-! ### Concrete Euclidean affine Killing and non-Killing examples -/

section EuclideanExamples

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private theorem christoffelSymbol_leviCivita_model_space_eq_zero
    {ι : Type*} (b : Module.Basis ι ℝ F) (x₀ y : F) (i j k : ι) :
    TauCeti.Manifold.christoffelSymbol 𝓘(ℝ, F) b
      (trivializationAt F (TangentSpace 𝓘(ℝ, F)) x₀)
      (leviCivitaConnection 𝓘(ℝ, F) F) i j k y = 0 := by
  rw [TauCeti.Manifold.christoffelSymbol_apply, localFrame_model_space_eq b x₀,
    TauCeti.Manifold.leviCivitaConnection_const_model_space, zero_apply, map_zero]

private theorem isAffineKillingField_leviCivita_model_space_of_basis
    {V : Π y : F, TangentSpace 𝓘(ℝ, F) y} (hV : CMDiff ∞ (T% V))
    (h0 : ∀ (mu lam nu : Fin (Module.finrank ℝ F)) (z : F),
      fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ (Module.finBasis ℝ F).repr (V w) lam) y
        (Module.finBasis ℝ F nu)) z (Module.finBasis ℝ F mu) = 0) :
    (leviCivitaConnection 𝓘(ℝ, F) F).IsAffineKillingField V := by
  rw [(leviCivitaConnection 𝓘(ℝ, F) F).isAffineKillingField_iff_lieDerivConnection_eq_zero]
  refine ⟨hV, fun z ↦ ?_⟩
  let b := Module.finBasis ℝ F
  let bz : Module.Basis (Fin (Module.finrank ℝ F)) ℝ (TangentSpace 𝓘(ℝ, F) z) :=
    b.map (tangentSpaceCastModel 𝓘(ℝ, F) z).symm.toLinearEquiv
  apply bz.ext; intro mu; apply bz.ext; intro nu
  apply (tangentSpaceCastModel 𝓘(ℝ, F) z).injective; apply b.repr.injective; ext lam
  let X (i : Fin (Module.finrank ℝ F)) : Π y : F, TangentSpace 𝓘(ℝ, F) y := fun _ ↦ b i
  have hX (i : Fin (Module.finrank ℝ F)) : CMDiff ∞ (T% (X i)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).mpr contDiff_const
  have hbz (i : Fin (Module.finrank ℝ F)) : bz i = X i z := rfl
  rw [hbz mu, hbz nu, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, map_zero,
    Finsupp.coe_zero, Pi.zero_apply,
    (leviCivitaConnection 𝓘(ℝ, F) F).lieDerivConnection_apply hV (hX mu) (hX nu) z]
  have hf0 : fderiv ℝ (fun _ : F ↦ (0 : ℝ)) z = 0 := (hasFDerivAt_const (0 : ℝ) z).fderiv
  have h := lieDerivConnectionOp_christoffel_model_space
    (leviCivitaConnection 𝓘(ℝ, F) F) b z hV mu lam nu z
  simp only [christoffelSymbol_leviCivita_model_space_eq_zero, hf0, zero_apply,
    mul_zero, zero_mul, Finset.sum_const_zero, sub_zero, zero_add] at h
  exact h.trans (h0 mu lam nu z)

/-- Constant translation vector fields `x ↦ v` on a finite-dimensional real inner-product space
`F` are affine Killing vector fields for the flat Levi-Civita connection. -/
theorem isAffineKillingField_const_leviCivitaConnection (v : F) :
    (leviCivitaConnection 𝓘(ℝ, F) F).IsAffineKillingField
      (fun _ ↦ v : Π y : F, TangentSpace 𝓘(ℝ, F) y) :=
  isAffineKillingField_leviCivita_model_space_of_basis
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).mpr contDiff_const)
    fun _ _ _ _ ↦ by simp

/-- Continuous linear vector fields `x ↦ A x` (including all `GL(F)` fields) on a
finite-dimensional real inner-product space `F` are affine Killing vector fields for the flat
Levi-Civita connection. -/
theorem isAffineKillingField_continuousLinearMap_leviCivitaConnection (A : F →L[ℝ] F) :
    (leviCivitaConnection 𝓘(ℝ, F) F).IsAffineKillingField
      (fun x ↦ A x : Π x : F, TangentSpace 𝓘(ℝ, F) x) :=
  isAffineKillingField_leviCivita_model_space_of_basis
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).mpr A.contDiff)
    fun mu lam nu z ↦ by
      let b := Module.finBasis ℝ F
      let L : F →L[ℝ] ℝ := (LinearMap.toContinuousLinearMap (b.coord lam)).comp A
      have hL : (fun w : F ↦ b.repr (A w) lam) = L := funext fun w ↦ by simp [L, Basis.coord_apply]
      have hdf : (fun y : F ↦ fderiv ℝ (fun w : F ↦ b.repr (A w) lam) y (b nu)) =
          fun _ ↦ L (b nu) := funext fun y ↦ by rw [hL, L.fderiv]
      simp [b, hdf]

/-- Non-degeneracy witness on `EuclideanSpace ℝ (Fin 3)`: the quadratic vector field
`x ↦ (x 0 ^ 2) • e₀` is smooth, yet not an affine Killing vector field for the flat Levi-Civita
connection because its second directional derivative along `e₀` equals `2 • e₀ ≠ 0`. -/
theorem not_isAffineKillingField_quadratic_euclideanSpace :
    ¬(leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).IsAffineKillingField
      (fun x ↦ (x 0 ^ 2) • EuclideanSpace.single 0 (1 : ℝ) :
        Π x : EuclideanSpace ℝ (Fin 3),
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) := by
  intro hkill
  let b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let V : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x :=
    fun x ↦ (x 0 ^ 2) • EuclideanSpace.single 0 (1 : ℝ)
  let X0 : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
    fun _ ↦ b 0
  have hX : CMDiff ∞ (T% X0) := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).mpr contDiff_const
  have hzero := hkill.lieDerivConnectionOp_eq_zero hX hX (0 : EuclideanSpace ℝ (Fin 3))
  have hf0 : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) 0 = 0 :=
    (hasFDerivAt_const (0 : ℝ) 0).fderiv
  have hval := lieDerivConnectionOp_christoffel_model_space
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    b 0 hkill.contMDiff (0 : Fin 3) (0 : Fin 3) (0 : Fin 3) 0
  change b.repr ((leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))).lieDerivConnectionOp V X0 X0 0) 0 = _ at hval
  rw [hzero] at hval
  simp only [christoffelSymbol_leviCivita_model_space_eq_zero, hf0, zero_apply, mul_zero,
    zero_mul, Finset.sum_const_zero, sub_zero, zero_add] at hval
  change (0 : ℝ) =
    fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ b.repr (V w) 0) y (b 0)) 0 (b 0) at hval
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hp0_b0 : p0 (b 0) = 1 := by simp [p0, b, EuclideanSpace.basisFun_apply]
  have hrepr : (fun w : EuclideanSpace ℝ (Fin 3) ↦ b.repr (V w) 0) = fun w ↦ (p0 w) ^ 2 :=
    funext fun w ↦ by simp [V, b, p0]
  have hdf1 : (fun y : EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (fun w ↦ (p0 w) ^ 2) y (b 0)) =
      fun y ↦ (2 : ℝ) * p0 y := funext fun y ↦ by
    have hd : HasFDerivAt (fun w ↦ (p0 w) ^ 2) ((2 * p0 y) • p0) y := by
      simpa [pow_one] using (p0.hasFDerivAt (x := y)).pow 2
    rw [hd.fderiv]; simp [hp0_b0]
  have hdf2 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (2 : ℝ) * p0 y) 0 (b 0) = 2 := by
    have hd : HasFDerivAt (fun y ↦ (2 : ℝ) * p0 y) ((2 : ℝ) • p0) 0 := by
      simpa using (p0.hasFDerivAt (x := 0)).const_mul (2 : ℝ)
    rw [hd.fderiv]; simp [hp0_b0]
  rw [hrepr, hdf1, hdf2] at hval
  norm_num at hval

end EuclideanExamples

end CovariantDerivative
