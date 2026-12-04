module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Fredholm.Adjoint
public import TauCeti.Geometry.Manifold.Boundary.Charts
public import TauCeti.Geometry.Manifold.VectorField.ComplexDerivation

/-!
# Boundary Geometry and Smooth $\mathrm{b}$-Vector Fields

Foundational smooth-manifold geometry for Melrose's $\mathrm{b}$-calculus on manifolds with
boundary (under standard Lean axioms):

1. **Smooth boundary defining functions (`Microlocal.IsSmoothBoundaryDefFun`)**: nonnegative
   smooth functions $\rho \in C^\infty(X; \mathbb{R})$ vanishing precisely on $\partial X$ with
   nonvanishing manifold differential along $\partial X$, closed under positive smooth rescaling
   (`IsSmoothBoundaryDefFun.mul_pos`), and satisfied by `1` on boundaryless manifolds.
2. **Smooth $\mathrm{b}$-vector fields $\mathcal{V}_{\mathrm{b}}(X)$, differential operators
   $\mathrm{Diff}_{\mathrm{b}}^k(X)$, and $\dot{C}^\infty(X; \mathbb{C})$**: derivations of
   $C^\infty(X; \mathbb{C})$ preserving the boundary ideal $\rho \cdot C^\infty(X; \mathbb{C})$
   (`IsBVectorField`, `bVectorFields`), closed under $C^\infty$-scaling, Lie brackets, and positive
   rescaling of $\rho$; the $\mathbb{C}$-submodule $\dot{C}^\infty(X; \mathbb{C})$ of functions
   vanishing to infinite order at $\partial X$ (`vanishingToInfiniteOrder`), with canonical
   multiplication and $\mathrm{b}$-vector-field endomorphisms (`mulOnVanishing`,
   `bVectorFieldOnVanishing`), Leibniz commutator law, and graded algebra
   $\mathrm{Diff}_{\mathrm{b}}^k(X)$ (`bDiffOpSubmodule`).

## Main declarations

- `Microlocal.IsSmoothBoundaryDefFun`, `Microlocal.IsSmoothBoundaryDefFun.pos_iff_isInteriorPoint`,
  `Microlocal.IsSmoothBoundaryDefFun.mul_pos`,
  `Microlocal.isSmoothBoundaryDefFun_const_one_of_boundary_eq_empty`.
- `Microlocal.IsBVectorField`, `Microlocal.isBVectorField_lie`,
  `Microlocal.isBVectorField_mul_pos_iff`, `Microlocal.bVectorFields`,
  `Microlocal.vanishingToInfiniteOrder`, `Microlocal.vanishingToInfiniteOrder_mul_pos_eq`,
  `Microlocal.vanishingToInfiniteOrder_eq_top_of_pos`, `Microlocal.mulOnVanishing`,
  `Microlocal.bVectorFieldOnVanishing`, `Microlocal.bVectorFieldOnVanishing_comm_mulOnVanishing`,
  `Microlocal.bDiffOpSubmodule`, `Microlocal.comp_mem_bDiffOpSubmodule`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Bundle
open scoped Manifold ContDiff

namespace Microlocal

/-! ### Section 1: Smooth Boundary Defining Functions -/

section BoundaryDefFun

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace n) X]

/-- A smooth function $\rho \in C^\infty(X; \mathbb{R})$ on a smooth manifold with boundary is a
*smooth boundary defining function* if $\rho \ge 0$ everywhere, $\rho(x) = 0 \iff x \in \partial X$,
and $d\rho_x \ne 0$ at every boundary point $x \in \partial X$. -/
def IsSmoothBoundaryDefFun (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯) : Prop :=
  (∀ x : X, 0 ≤ ρ x) ∧
    (∀ x : X, ρ x = 0 ↔ (𝓡∂ n).IsBoundaryPoint x) ∧
    (∀ x : X, (𝓡∂ n).IsBoundaryPoint x → mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) ρ x ≠ 0)

/-- Characterization of `IsSmoothBoundaryDefFun ρ` in terms of nonnegativity, exact boundary
vanishing, and nonvanishing boundary differential. -/
@[grind =] lemma isSmoothBoundaryDefFun_iff (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯) :
    IsSmoothBoundaryDefFun ρ ↔
      (∀ x : X, 0 ≤ ρ x) ∧
        (∀ x : X, ρ x = 0 ↔ (𝓡∂ n).IsBoundaryPoint x) ∧
        (∀ x : X, (𝓡∂ n).IsBoundaryPoint x → mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) ρ x ≠ 0) :=
  Iff.rfl

/-- Definitional expansion of `IsSmoothBoundaryDefFun ρ`. -/
lemma isSmoothBoundaryDefFun_def (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯) :
    IsSmoothBoundaryDefFun ρ =
      ((∀ x : X, 0 ≤ ρ x) ∧
        (∀ x : X, ρ x = 0 ↔ (𝓡∂ n).IsBoundaryPoint x) ∧
        (∀ x : X, (𝓡∂ n).IsBoundaryPoint x → mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) ρ x ≠ 0)) :=
  rfl

namespace IsSmoothBoundaryDefFun

/-- A smooth boundary defining function is everywhere nonnegative. -/
lemma nonneg {ρ : C^∞⟮𝓡∂ n, X; ℝ⟯} (hρ : IsSmoothBoundaryDefFun ρ) (x : X) :
    0 ≤ ρ x := hρ.1 x

/-- A smooth boundary defining function vanishes precisely at boundary points of $X$. -/
lemma eq_zero_iff {ρ : C^∞⟮𝓡∂ n, X; ℝ⟯} (hρ : IsSmoothBoundaryDefFun ρ) (x : X) :
    ρ x = 0 ↔ (𝓡∂ n).IsBoundaryPoint x := hρ.2.1 x

/-- The manifold differential of a smooth boundary defining function is nonzero at every boundary
point of $X$. -/
lemma mfderiv_ne_zero {ρ : C^∞⟮𝓡∂ n, X; ℝ⟯} (hρ : IsSmoothBoundaryDefFun ρ) {x : X}
    (hx : (𝓡∂ n).IsBoundaryPoint x) :
    mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) ρ x ≠ 0 := hρ.2.2 x hx

/-- Strict positivity $\rho(x) > 0$ characterizes interior points of $X$. -/
theorem pos_iff_isInteriorPoint {ρ : C^∞⟮𝓡∂ n, X; ℝ⟯} (hρ : IsSmoothBoundaryDefFun ρ)
    (x : X) : 0 < ρ x ↔ (𝓡∂ n).IsInteriorPoint x := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, ← hρ.eq_zero_iff x]
  exact ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (hρ.nonneg x) (Ne.symm hne)⟩

/-- Positive smooth rescaling preserves `IsSmoothBoundaryDefFun`. -/
theorem mul_pos {ρ a : C^∞⟮𝓡∂ n, X; ℝ⟯} (hρ : IsSmoothBoundaryDefFun ρ)
    (ha : ∀ x : X, 0 < a x) : IsSmoothBoundaryDefFun (a * ρ) := by
  refine ⟨fun x ↦ mul_nonneg (ha x).le (hρ.nonneg x), fun x ↦ ?_, fun x hx hzero ↦ ?_⟩
  · change a x * ρ x = 0 ↔ (𝓡∂ n).IsBoundaryPoint x
    rw [mul_eq_zero, or_iff_right (ha x).ne', hρ.eq_zero_iff x]
  · have hda : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, ℝ) a x :=
      (a.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    have hdρ : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, ℝ) ρ x :=
      (ρ.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    have hmul : mvfderiv (𝓡∂ n) (⇑a * ⇑ρ) x =
        a x • mvfderiv (𝓡∂ n) ⇑ρ x + ρ x • mvfderiv (𝓡∂ n) ⇑a x :=
      mvfderiv_mul hda hdρ
    have hρ0 : ρ x = 0 := (hρ.eq_zero_iff x).mpr hx
    rw [hρ0, zero_smul, add_zero] at hmul
    have hzero' : a x • mvfderiv (𝓡∂ n) ⇑ρ x = 0 := hmul.symm.trans hzero
    exact hρ.mfderiv_ne_zero hx ((smul_eq_zero.mp hzero').resolve_left (ha x).ne')

end IsSmoothBoundaryDefFun

/-- On a manifold with empty boundary, the constant function `1` is a smooth boundary defining
function. -/
theorem isSmoothBoundaryDefFun_const_one_of_boundary_eq_empty
    (hb : (𝓡∂ n).boundary X = ∅) :
    IsSmoothBoundaryDefFun (ContMDiffMap.const (1 : ℝ) : C^∞⟮𝓡∂ n, X; ℝ⟯) := by
  have hnb : ∀ x : X, ¬ (𝓡∂ n).IsBoundaryPoint x := fun x hx ↦ by
    have : x ∈ (𝓡∂ n).boundary X := hx
    rw [hb] at this
    exact this
  refine ⟨fun _ ↦ zero_le_one, fun x ↦ ?_, fun x hx ↦ (hnb x hx).elim⟩
  exact iff_of_false one_ne_zero (hnb x)

end BoundaryDefFun

/-! ### Section 2: Smooth $\mathrm{b}$-Vector Fields, $\dot{C}^\infty(X; \mathbb{C})$, and
$\mathrm{Diff}_{\mathrm{b}}^k(X)$ -/

section BVectorFields

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace n) X]

/-- A complex derivation $V$ of $C^\infty(X; \mathbb{C})$ is a *smooth $\mathrm{b}$-vector field*
(tangent to $\partial X$) if $V(\rho) \in \rho \cdot C^\infty(X; \mathbb{C})$. -/
def IsBVectorField (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯)
    (V : Derivation ℂ C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯) : Prop :=
  ∃ g : C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯, V (ContMDiffMap.ofReal ρ) = ContMDiffMap.ofReal ρ * g

/-- Characterization of `IsBVectorField ρ V` via factorization of $V(\rho)$ through $\rho$. -/
@[grind =] lemma isBVectorField_iff (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯)
    (V : Derivation ℂ C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯) :
    IsBVectorField ρ V ↔
      ∃ g : C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯,
        V (ContMDiffMap.ofReal ρ) = ContMDiffMap.ofReal ρ * g := Iff.rfl

/-- Definitional expansion of `IsBVectorField ρ V`. -/
lemma isBVectorField_def (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯)
    (V : Derivation ℂ C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯) :
    IsBVectorField ρ V =
      (∃ g : C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯,
        V (ContMDiffMap.ofReal ρ) = ContMDiffMap.ofReal ρ * g) := rfl

/-- The zero derivation is a smooth $\mathrm{b}$-vector field. -/
theorem isBVectorField_zero (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯) :
    IsBVectorField ρ (0 : Derivation ℂ C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯ _) :=
  ⟨0, by simp⟩

/-- The sum of two smooth $\mathrm{b}$-vector fields is a smooth $\mathrm{b}$-vector field. -/
theorem isBVectorField_add {ρ : C^∞⟮𝓡∂ n, X; ℝ⟯}
    {V W : Derivation ℂ C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯ _}
    (hV : IsBVectorField ρ V) (hW : IsBVectorField ρ W) :
    IsBVectorField ρ (V + W) := by
  rcases hV with ⟨g₁, hg₁⟩
  rcases hW with ⟨g₂, hg₂⟩
  exact ⟨g₁ + g₂, by simp [hg₁, hg₂, mul_add]⟩

/-- The negation of a smooth $\mathrm{b}$-vector field is a smooth $\mathrm{b}$-vector field. -/
theorem isBVectorField_neg {ρ : C^∞⟮𝓡∂ n, X; ℝ⟯}
    {V : Derivation ℂ C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯ _} (hV : IsBVectorField ρ V) :
    IsBVectorField ρ (-V) := by
  rcases hV with ⟨g, hg⟩
  exact ⟨-g, by simp [hg]⟩

/-- Scaling a smooth $\mathrm{b}$-vector field by a function in $C^\infty(X; \mathbb{C})$ yields
a smooth $\mathrm{b}$-vector field. -/
theorem isBVectorField_smul {ρ : C^∞⟮𝓡∂ n, X; ℝ⟯}
    (f : C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯)
    {V : Derivation ℂ C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯ _} (hV : IsBVectorField ρ V) :
    IsBVectorField ρ (f • V) := by
  rcases hV with ⟨g, hg⟩
  refine ⟨f * g, ?_⟩
  change f * V (ContMDiffMap.ofReal ρ) = _
  rw [hg]
  ring

/-- Lie-algebra closure of smooth $\mathrm{b}$-vector fields under the commutator bracket
`⁅V, W⁆`. -/
theorem isBVectorField_lie {ρ : C^∞⟮𝓡∂ n, X; ℝ⟯}
    {V W : Derivation ℂ C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯ _}
    (hV : IsBVectorField ρ V) (hW : IsBVectorField ρ W) :
    IsBVectorField ρ ⁅V, W⁆ := by
  rcases hV with ⟨g₁, hg₁⟩
  rcases hW with ⟨g₂, hg₂⟩
  refine ⟨V g₂ - W g₁, ?_⟩
  rw [Derivation.commutator_apply, hg₁, hg₂, V.leibniz, W.leibniz, hg₁, hg₂]
  simp only [smul_eq_mul]
  ring

private def smoothPosInv (a : C^∞⟮𝓡∂ n, X; ℝ⟯) (ha : ∀ x : X, 0 < a x) :
    C^∞⟮𝓡∂ n, X; ℝ⟯ :=
  ⟨fun x ↦ (a x)⁻¹, a.contMDiff.inv₀ fun x ↦ (ha x).ne'⟩

private lemma smoothPosInv_mul (a : C^∞⟮𝓡∂ n, X; ℝ⟯) (ha : ∀ x : X, 0 < a x) :
    smoothPosInv a ha * a = 1 := by
  ext x; exact inv_mul_cancel₀ (ha x).ne'

private lemma mul_smoothPosInv (a : C^∞⟮𝓡∂ n, X; ℝ⟯) (ha : ∀ x : X, 0 < a x) :
    a * smoothPosInv a ha = 1 := by
  ext x; exact mul_inv_cancel₀ (ha x).ne'

/-- Invariance of $\mathcal{V}_{\mathrm{b}}(X)$ under positive smooth rescaling $\rho \mapsto
a \rho$. -/
theorem isBVectorField_mul_pos_iff {ρ a : C^∞⟮𝓡∂ n, X; ℝ⟯} (ha : ∀ x : X, 0 < a x)
    (V : Derivation ℂ C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯ _) :
    IsBVectorField (a * ρ) V ↔ IsBVectorField ρ V := by
  let aInv := ContMDiffMap.ofReal (smoothPosInv a ha)
  have hmulInv : ContMDiffMap.ofReal a * aInv = 1 := by
    rw [← map_mul, mul_smoothPosInv, map_one]
  have hInvMul : aInv * ContMDiffMap.ofReal a = 1 := by
    rw [← map_mul, smoothPosInv_mul, map_one]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g - aInv * V (ContMDiffMap.ofReal a), ?_⟩
    have hleib := V.leibniz (ContMDiffMap.ofReal a) (ContMDiffMap.ofReal ρ)
    rw [← map_mul, hg, map_mul] at hleib
    simp only [smul_eq_mul] at hleib
    have hstep : aInv * (ContMDiffMap.ofReal a * V (ContMDiffMap.ofReal ρ)) =
        aInv * (ContMDiffMap.ofReal a * ContMDiffMap.ofReal ρ * g -
          ContMDiffMap.ofReal ρ * V (ContMDiffMap.ofReal a)) := by
      congr 1; linear_combination -hleib
    calc V (ContMDiffMap.ofReal ρ)
        = (aInv * ContMDiffMap.ofReal a) * V (ContMDiffMap.ofReal ρ) := by rw [hInvMul, one_mul]
      _ = aInv * (ContMDiffMap.ofReal a * V (ContMDiffMap.ofReal ρ)) := by rw [mul_assoc]
      _ = aInv * (ContMDiffMap.ofReal a * ContMDiffMap.ofReal ρ * g -
            ContMDiffMap.ofReal ρ * V (ContMDiffMap.ofReal a)) := hstep
      _ = (aInv * ContMDiffMap.ofReal a) * ContMDiffMap.ofReal ρ * g -
            ContMDiffMap.ofReal ρ * (aInv * V (ContMDiffMap.ofReal a)) := by ring
      _ = ContMDiffMap.ofReal ρ * (g - aInv * V (ContMDiffMap.ofReal a)) := by
        rw [hInvMul, one_mul]; ring
  · rintro ⟨g, hg⟩
    refine ⟨g + aInv * V (ContMDiffMap.ofReal a), ?_⟩
    rw [map_mul, V.leibniz, hg]
    simp only [smul_eq_mul]
    calc ContMDiffMap.ofReal a * (ContMDiffMap.ofReal ρ * g) +
          ContMDiffMap.ofReal ρ * V (ContMDiffMap.ofReal a)
        = ContMDiffMap.ofReal a * ContMDiffMap.ofReal ρ * g +
          (ContMDiffMap.ofReal a * aInv) * ContMDiffMap.ofReal ρ *
            V (ContMDiffMap.ofReal a) := by
          rw [hmulInv, one_mul]; ring
      _ = ContMDiffMap.ofReal a * ContMDiffMap.ofReal ρ *
          (g + aInv * V (ContMDiffMap.ofReal a)) := by ring

/-- The $C^\infty(X; \mathbb{C})$-submodule $\mathcal{V}_{\mathrm{b}}(X)$ of smooth
$\mathrm{b}$-vector fields tangent to $\partial X$. -/
def bVectorFields (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯) :
    Submodule C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯
      (Derivation ℂ C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯) where
  carrier := {V | IsBVectorField ρ V}
  zero_mem' := isBVectorField_zero ρ
  add_mem' hV hW := isBVectorField_add hV hW
  smul_mem' f _ hV := isBVectorField_smul f hV

/-- Membership characterization for the submodule `bVectorFields ρ`. -/
@[simp, grind =] lemma mem_bVectorFields_iff (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯)
    (V : Derivation ℂ C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯ _) :
    V ∈ bVectorFields ρ ↔ IsBVectorField ρ V := Iff.rfl

/-- Smooth complex functions vanishing to infinite order at $\partial X$:
$\dot{C}^\infty(X; \mathbb{C}) = \bigcap_{k \in \mathbb{N}} \rho^k C^\infty(X; \mathbb{C})$. -/
def vanishingToInfiniteOrder (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯) :
    Submodule ℂ C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯ where
  carrier := {u | ∀ k : ℕ, ∃ v : C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯,
    u = ContMDiffMap.ofReal ρ ^ k * v}
  zero_mem' k := ⟨0, by simp⟩
  add_mem' {u₁ u₂} hu₁ hu₂ k := by
    rcases hu₁ k with ⟨v₁, rfl⟩
    rcases hu₂ k with ⟨v₂, rfl⟩
    exact ⟨v₁ + v₂, (mul_add _ _ _).symm⟩
  smul_mem' c {u} hu k := by
    rcases hu k with ⟨v, rfl⟩
    exact ⟨c • v, (mul_smul_comm c _ v).symm⟩

/-- Membership in `vanishingToInfiniteOrder ρ` holds iff $u$ is divisible by $\rho^k$ in
$C^\infty(X; \mathbb{C})$ for every $k \in \mathbb{N}$. -/
@[grind =] lemma mem_vanishingToInfiniteOrder_iff (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯)
    (u : C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯) :
    u ∈ vanishingToInfiniteOrder ρ ↔
      ∀ k : ℕ, ∃ v : C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯,
        u = ContMDiffMap.ofReal ρ ^ k * v := Iff.rfl

/-- Invariance of $\dot{C}^\infty(X; \mathbb{C})$ under positive smooth rescaling
$\rho \mapsto a \rho$. -/
theorem vanishingToInfiniteOrder_mul_pos_eq {ρ a : C^∞⟮𝓡∂ n, X; ℝ⟯}
    (ha : ∀ x : X, 0 < a x) :
    vanishingToInfiniteOrder (a * ρ) = vanishingToInfiniteOrder ρ := by
  let aInv := ContMDiffMap.ofReal (smoothPosInv a ha)
  have hmulInv : ContMDiffMap.ofReal a * aInv = 1 := by
    rw [← map_mul, mul_smoothPosInv, map_one]
  ext u
  simp only [mem_vanishingToInfiniteOrder_iff, map_mul, mul_pow]
  constructor
  · intro hu k
    rcases hu k with ⟨v, rfl⟩
    exact ⟨ContMDiffMap.ofReal a ^ k * v, by ring⟩
  · intro hu k
    rcases hu k with ⟨v, rfl⟩
    refine ⟨aInv ^ k * v, ?_⟩
    calc ContMDiffMap.ofReal ρ ^ k * v
        = (ContMDiffMap.ofReal a * aInv) ^ k * (ContMDiffMap.ofReal ρ ^ k * v) := by
          rw [hmulInv, one_pow, one_mul]
      _ = ContMDiffMap.ofReal a ^ k * ContMDiffMap.ofReal ρ ^ k * (aInv ^ k * v) := by
          rw [mul_pow]; ring

/-- When $\rho > 0$ everywhere (e.g. on a boundaryless manifold), $\dot{C}^\infty(X; \mathbb{C}) =
C^\infty(X; \mathbb{C})$. -/
theorem vanishingToInfiniteOrder_eq_top_of_pos {ρ : C^∞⟮𝓡∂ n, X; ℝ⟯}
    (hρ : ∀ x : X, 0 < ρ x) :
    vanishingToInfiniteOrder ρ = ⊤ := by
  let ρInv := ContMDiffMap.ofReal (smoothPosInv ρ hρ)
  have hmul : ContMDiffMap.ofReal ρ * ρInv = 1 := by
    rw [← map_mul, mul_smoothPosInv, map_one]
  ext u
  simp only [mem_vanishingToInfiniteOrder_iff, Submodule.mem_top, iff_true]
  intro k
  refine ⟨ρInv ^ k * u, ?_⟩
  rw [← mul_assoc, ← mul_pow, hmul, one_pow, one_mul]

/-- Multiplication by $f \in C^\infty(X; \mathbb{C})$ restricted to
$\dot{C}^\infty(X; \mathbb{C})$. -/
def mulOnVanishing (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯) (f : C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯) :
    vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ where
  toFun u := ⟨f * u.1, fun k ↦ by
    rcases u.2 k with ⟨v, hv⟩
    exact ⟨f * v, by rw [hv]; ring⟩⟩
  map_add' u₁ u₂ := by ext x; simp [mul_add]
  map_smul' c u := by ext x; simp

/-- Underlying smooth function of `mulOnVanishing ρ f u`. -/
@[simp, grind =] lemma mulOnVanishing_apply (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯)
    (f : C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯) (u : vanishingToInfiniteOrder ρ) :
    (mulOnVanishing ρ f u).1 = f * u.1 := rfl

/-- Multiplication by `1` on $\dot{C}^\infty(X; \mathbb{C})$ is the identity operator. -/
@[simp] lemma mulOnVanishing_one (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯) :
    mulOnVanishing ρ 1 = LinearMap.id := by
  ext u x; simp

/-- Multiplication on $\dot{C}^\infty(X; \mathbb{C})$ turns products into operator composition. -/
@[simp] lemma mulOnVanishing_mul (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯)
    (f g : C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯) :
    mulOnVanishing ρ (f * g) = (mulOnVanishing ρ f).comp (mulOnVanishing ρ g) := by
  ext u x; simp [mul_assoc]

/-- Multiplication on $\dot{C}^\infty(X; \mathbb{C})$ is additive in the multiplier. -/
@[simp] lemma mulOnVanishing_add (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯)
    (f g : C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯) :
    mulOnVanishing ρ (f + g) = mulOnVanishing ρ f + mulOnVanishing ρ g := by
  ext u x; simp [add_mul]

/-- Multiplication on $\dot{C}^\infty(X; \mathbb{C})$ is $\mathbb{C}$-homogeneous in the
multiplier. -/
@[simp] lemma mulOnVanishing_smul (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯) (c : ℂ)
    (f : C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯) :
    mulOnVanishing ρ (c • f) = c • mulOnVanishing ρ f := by
  ext u x; simp

private lemma bVectorField_pow_mem {ρ : C^∞⟮𝓡∂ n, X; ℝ⟯}
    {V : Derivation ℂ C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯ _} (hV : IsBVectorField ρ V) :
    ∀ k : ℕ, ∃ w : C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯,
      V (ContMDiffMap.ofReal ρ ^ k) = ContMDiffMap.ofReal ρ ^ k * w := by
  rcases hV with ⟨g, hg⟩
  intro k
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨w, hw⟩
    refine ⟨g + w, ?_⟩
    rw [pow_succ', V.leibniz, hg, hw]
    simp only [smul_eq_mul]
    ring

/-- Action of a smooth $\mathrm{b}$-vector field $V \in \mathcal{V}_{\mathrm{b}}(X)$ as a
$\mathbb{C}$-linear endomorphism of $\dot{C}^\infty(X; \mathbb{C})$. -/
def bVectorFieldOnVanishing (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯)
    (V : Derivation ℂ C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V) :
    vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ where
  toFun u := ⟨V u.1, fun k ↦ by
    rcases u.2 k with ⟨v, hv⟩
    rcases bVectorField_pow_mem hV k with ⟨w, hw⟩
    refine ⟨V v + w * v, ?_⟩
    rw [hv, V.leibniz, hw]
    simp only [smul_eq_mul]
    ring⟩
  map_add' u₁ u₂ := by ext x; simp
  map_smul' c u := by ext x; simp

/-- Underlying smooth function of `bVectorFieldOnVanishing ρ V hV u`. -/
@[simp, grind =] lemma bVectorFieldOnVanishing_apply (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯)
    (V : Derivation ℂ C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V)
    (u : vanishingToInfiniteOrder ρ) :
    (bVectorFieldOnVanishing ρ V hV u).1 = V u.1 := rfl

/-- Leibniz commutator $[V, M_f] = M_{V f}$ on $\dot{C}^\infty(X; \mathbb{C})$. -/
theorem bVectorFieldOnVanishing_comm_mulOnVanishing (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯)
    (V : Derivation ℂ C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V)
    (f : C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯) :
    (bVectorFieldOnVanishing ρ V hV).comp (mulOnVanishing ρ f) -
      (mulOnVanishing ρ f).comp (bVectorFieldOnVanishing ρ V hV) =
      mulOnVanishing ρ (V f) := by
  ext u x
  change (V (f * u.1) - f * V u.1) x = (V f * u.1) x
  rw [V.leibniz]
  simp only [smul_eq_mul, ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
    Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  ring

/-- Graded $\mathbb{C}$-submodules $\mathrm{Diff}_{\mathrm{b}}^k(X)$ of order-$\le k$ smooth
$\mathrm{b}$-differential operators acting on $\dot{C}^\infty(X; \mathbb{C})$. -/
def bDiffOpSubmodule (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯) :
    ℕ → Submodule ℂ (vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)
  | 0 => Submodule.span ℂ (Set.range (mulOnVanishing ρ))
  | k + 1 => bDiffOpSubmodule ρ k ⊔ Submodule.span ℂ
      {P | ∃ (V : Derivation ℂ C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V)
        (Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ),
        Q ∈ bDiffOpSubmodule ρ k ∧ P = (bVectorFieldOnVanishing ρ V hV).comp Q}

/-- Every smooth multiplier $M_f$ belongs to $\mathrm{Diff}_{\mathrm{b}}^0(X)$. -/
theorem mulOnVanishing_mem_bDiffOpSubmodule (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯)
    (f : C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯) :
    mulOnVanishing ρ f ∈ bDiffOpSubmodule ρ 0 :=
  Submodule.subset_span ⟨f, rfl⟩

/-- The identity operator on $\dot{C}^\infty(X; \mathbb{C})$ belongs to
$\mathrm{Diff}_{\mathrm{b}}^0(X)$. -/
theorem id_mem_bDiffOpSubmodule (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯) :
    LinearMap.id ∈ bDiffOpSubmodule ρ 0 := by
  rw [← mulOnVanishing_one ρ]
  exact mulOnVanishing_mem_bDiffOpSubmodule ρ 1

/-- Monotonicity of the order filtration $\mathrm{Diff}_{\mathrm{b}}^k(X)$ in $k$. -/
theorem bDiffOpSubmodule_mono (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    bDiffOpSubmodule ρ k₁ ≤ bDiffOpSubmodule ρ k₂ := by
  induction hk with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans le_sup_left

/-- Every smooth $\mathrm{b}$-vector field $V \in \mathcal{V}_{\mathrm{b}}(X)$ belongs to
$\mathrm{Diff}_{\mathrm{b}}^1(X)$. -/
theorem bVectorFieldOnVanishing_mem_bDiffOpSubmodule (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯)
    (V : Derivation ℂ C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V) :
    bVectorFieldOnVanishing ρ V hV ∈ bDiffOpSubmodule ρ 1 := by
  refine Submodule.mem_sup_right
    (Submodule.subset_span ⟨V, hV, LinearMap.id, id_mem_bDiffOpSubmodule ρ, ?_⟩)
  simp

private theorem mulOnVanishing_comp_mem_bDiffOpSubmodule (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯)
    (f : C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∀ {k : ℕ} {Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ},
      Q ∈ bDiffOpSubmodule ρ k → (mulOnVanishing ρ f).comp Q ∈ bDiffOpSubmodule ρ k := by
  intro k
  induction k with
  | zero =>
    intro Q hQ
    refine Submodule.span_induction
      (p := fun Q _ ↦ (mulOnVanishing ρ f).comp Q ∈ bDiffOpSubmodule ρ 0) ?_ ?_ ?_ ?_ hQ
    · rintro _ ⟨g, rfl⟩
      rw [← mulOnVanishing_mul]
      exact mulOnVanishing_mem_bDiffOpSubmodule ρ (f * g)
    · simp
    · intro _ _ _ _ h₁ h₂; rw [LinearMap.comp_add]; exact Submodule.add_mem _ h₁ h₂
    · intro c _ _ h₁; rw [LinearMap.comp_smul]; exact Submodule.smul_mem _ c h₁
  | succ k ih =>
    intro Q hQ
    have hsplit : bDiffOpSubmodule ρ (k + 1) ≤
        Submodule.span ℂ ((bDiffOpSubmodule ρ k : Set _) ∪
          {P | ∃ (V : Derivation ℂ C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V)
            (R : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ),
            R ∈ bDiffOpSubmodule ρ k ∧ P = (bVectorFieldOnVanishing ρ V hV).comp R}) := by
      rw [bDiffOpSubmodule, Submodule.span_union, Submodule.span_eq]
    refine Submodule.span_induction
      (p := fun Q _ ↦ (mulOnVanishing ρ f).comp Q ∈ bDiffOpSubmodule ρ (k + 1))
      ?_ ?_ ?_ ?_ (hsplit hQ)
    · rintro Q (hQk | ⟨V, hV, R, hR, rfl⟩)
      · exact bDiffOpSubmodule_mono ρ (Nat.le_succ k) (ih hQk)
      · have hcomp : (mulOnVanishing ρ f).comp (bVectorFieldOnVanishing ρ V hV) =
            bVectorFieldOnVanishing ρ (f • V) (isBVectorField_smul f hV) := by
          ext u x; rfl
        rw [← LinearMap.comp_assoc, hcomp]
        exact Submodule.mem_sup_right
          (Submodule.subset_span ⟨f • V, isBVectorField_smul f hV, R, hR, rfl⟩)
    · simp
    · intro _ _ _ _ h₁ h₂; rw [LinearMap.comp_add]; exact Submodule.add_mem _ h₁ h₂
    · intro c _ _ h₁; rw [LinearMap.comp_smul]; exact Submodule.smul_mem _ c h₁

/-- Graded closure of $\mathrm{Diff}_{\mathrm{b}}^\bullet(X)$ under operator composition. -/
theorem comp_mem_bDiffOpSubmodule (ρ : C^∞⟮𝓡∂ n, X; ℝ⟯) :
    ∀ {k₁ k₂ : ℕ} {P Q : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ},
      P ∈ bDiffOpSubmodule ρ k₁ → Q ∈ bDiffOpSubmodule ρ k₂ →
      P.comp Q ∈ bDiffOpSubmodule ρ (k₁ + k₂) := by
  intro k₁
  induction k₁ with
  | zero =>
    intro k₂ P Q hP hQ
    rw [zero_add]
    refine Submodule.span_induction
      (p := fun P _ ↦ P.comp Q ∈ bDiffOpSubmodule ρ k₂) ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨f, rfl⟩
      exact mulOnVanishing_comp_mem_bDiffOpSubmodule ρ f hQ
    · simp
    · intro _ _ _ _ h₁ h₂; rw [LinearMap.add_comp]; exact Submodule.add_mem _ h₁ h₂
    · intro c _ _ h₁; rw [LinearMap.smul_comp]; exact Submodule.smul_mem _ c h₁
  | succ k₁ ih₁ =>
    intro k₂ P Q hP hQ
    have hsplit : bDiffOpSubmodule ρ (k₁ + 1) ≤
        Submodule.span ℂ ((bDiffOpSubmodule ρ k₁ : Set _) ∪
          {P | ∃ (V : Derivation ℂ C^∞⟮𝓡∂ n, X; 𝓘(ℝ, ℂ), ℂ⟯ _) (hV : IsBVectorField ρ V)
            (R : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ),
            R ∈ bDiffOpSubmodule ρ k₁ ∧ P = (bVectorFieldOnVanishing ρ V hV).comp R}) := by
      rw [bDiffOpSubmodule, Submodule.span_union, Submodule.span_eq]
    refine Submodule.span_induction
      (p := fun P _ ↦ P.comp Q ∈ bDiffOpSubmodule ρ (k₁ + 1 + k₂)) ?_ ?_ ?_ ?_ (hsplit hP)
    · rintro P (hPk | ⟨V, hV, R, hR, rfl⟩)
      · exact bDiffOpSubmodule_mono ρ (by omega) (ih₁ hPk hQ)
      · rw [LinearMap.comp_assoc]
        have hRQ : R.comp Q ∈ bDiffOpSubmodule ρ (k₁ + k₂) := ih₁ hR hQ
        have hstep : (bVectorFieldOnVanishing ρ V hV).comp (R.comp Q) ∈
            bDiffOpSubmodule ρ (k₁ + k₂ + 1) :=
          Submodule.mem_sup_right (Submodule.subset_span ⟨V, hV, R.comp Q, hRQ, rfl⟩)
        simpa [Nat.add_right_comm] using hstep
    · simp
    · intro _ _ _ _ h₁ h₂; rw [LinearMap.add_comp]; exact Submodule.add_mem _ h₁ h₂
    · intro c _ _ h₁; rw [LinearMap.smul_comp]; exact Submodule.smul_mem _ c h₁

end BVectorFields

end Microlocal
