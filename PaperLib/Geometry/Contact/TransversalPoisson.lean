/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import PaperLib.Geometry.Riemannian.ConstantRescaling
public import TauCeti.Geometry.Contact.Jacobi
public import TauCeti.Geometry.Contact.Standard
public import TauCeti.Geometry.Lie.FundamentalVectorField

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Transversal Poisson Brackets, Levi Brackets, and Contact Moment Maps

This module develops four connected constructions in contact and CR geometry over `TauCeti`
contact forms (`TauCeti.SmoothForm`) and Lie group actions (`TauCeti.fundamentalVectorField`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Transversal Poisson bracket on a contact manifold (`PaperLib.Contact`)**:
   for a smooth one-form $\alpha \in \Omega^1(M)$ and functions $f, g \colon M \to \mathbb{R}$,
   the *transversal Poisson bracket*
   \[
     \{f, g\}_{\alpha, T}(x) = d\alpha_x(X_f(x), X_g(x))
   \]
   (`PaperLib.Contact.transversalPoissonBracket`) differs from the Lichnerowicz–Jacobi bracket
   (`TauCeti.SmoothForm.jacobiBracket`) by the Reeb correction
   $-f (R_\alpha g) + g (R_\alpha f)$. For any contact form on a finite-dimensional manifold,
   it is antisymmetric, bilinear on differentiable functions, annihilates constants, and satisfies
   the exact Leibniz rule in *both* slots for arbitrary functions and differentiable factors. On
   the algebra of *Reeb-invariant* (basic) differentiable functions
   `PaperLib.Contact.IsReebInvariant` ($f$ differentiable and $R_\alpha f = 0$), it coincides with
   the Jacobi bracket, preserves Reeb invariance (and differentiability) on $C^2$ functions, and
   satisfies the Jacobi identity.
2. **Coordinate-space Levi/Wirtinger and symbol transversal Poisson brackets (`PaperLib.Contact`)**:
   for nondegenerate real eigenvalues $\mu \colon \mathrm{Fin}\, n \to \mathbb{R}^\times$, we
   define the complex Wirtinger bracket `PaperLib.Contact.leviPoissonBracket`
   \[
     (-i) \sum_{j=1}^n \frac{\mu_j^{-1}}{2}
       \bigl(\partial_{\bar{z}_j} u\,\partial_{z_j} v
         - \partial_{z_j} u\,\partial_{\bar{z}_j} v\bigr)
   \]
   and the momentum-shifted cotangent symbol bracket
   `PaperLib.Contact.symbolTransversalPoissonBracket`, proving antisymmetry, bilinearity,
   real-valuedness on conjugate derivative pairs, exact conversion to real partial derivatives
   $(\partial_{x_j}, \partial_{y_j})$, exact expansion into base Levi, canonical cotangent, and
   quadratic momentum terms, and reduction to `PaperLib.Contact.leviPoissonBracket` when fiber
   momentum derivatives vanish.
3. **Contact moment map, transversality bilinear form, and inner-product operator
   (`PaperLib.Contact`, `RiemannianGeometry.bilinFormOp`)**:
   for a left action of a Lie group $G$ on $M$, the *contact moment map*
   $\langle \mu_\alpha(x), \xi \rangle = \alpha_x(\xi_M(x))$
   (`PaperLib.Contact.contactMomentMap`, `PaperLib.Contact.contactMomentMapLinear`) vanishes
   at $x$ precisely when every fundamental vector field $\xi_M(x)$ lies in $\ker(\alpha_x)$.
   Given a linear endomorphism $J$ of $T_x M$, the induced bilinear form
   $b(\xi, \eta) = d\alpha_x(\xi_M(x), J(\eta_M(x)))$
   (`PaperLib.Contact.contactActionBilinForm`) is symmetric on the zero level set whenever
   $d\alpha_x$ is $J$-invariant and $J^2 = -\mathrm{id}$ on $\ker(\alpha_x)$, and nondegenerate
   whenever $d\alpha_x(\cdot, J\cdot)$ is positive on $\ker(\alpha_x) \setminus \{0\}$ and the
   infinitesimal action is injective at $x$. On any finite-dimensional real inner product
   space $V$, every bilinear form $B$ is uniquely represented by a linear endomorphism
   `RiemannianGeometry.bilinFormOp` ($R \colon V \to V$ with $\langle R u, v \rangle = B(u, v)$),
   which is symmetric (self-adjoint) if and only if $B$ is symmetric, and invertible with
   $\det(R) \neq 0$ if and only if $B$ is nondegenerate
   (`PaperLib.Contact.existsUnique_isSymmetric_isUnit_det_ne_zero`).
4. **Concrete witnesses on standard $\mathbb{R}^3$ (`PaperLib.Contact`)**:
   explicit contact Hamiltonian vector fields for the coordinate functions $(x, y, z)$ under
   `TauCeti.standardContactForm` ($\alpha = dz - x\,dy$), witnessing nontriviality
   $\{x, y\}_{\alpha, T} = -1$, Reeb invariance of $x$ and $y$, failure of Reeb invariance for
   $z$, and separation $\{x, z\}_{\alpha, T}(1, 0, 0) = -1 \neq 0 = \{x, z\}_\alpha(1, 0, 0)$.

## Main declarations

- `PaperLib.Contact.transversalPoissonBracket`: transversal Poisson bracket $d\alpha(X_f, X_g)$.
- `PaperLib.Contact.transversalPoissonBracket_eq_jacobiBracket_sub`: bridge to `jacobiBracket`.
- `PaperLib.Contact.transversalPoissonBracket_mul_right`,
  `PaperLib.Contact.transversalPoissonBracket_mul_left`: exact Leibniz rules.
- `PaperLib.Contact.IsReebInvariant`: predicate $f$ differentiable and $R_\alpha f = 0$ for basic
  functions.
- `PaperLib.Contact.mdifferentiable_transversalPoissonBracket`,
  `PaperLib.Contact.isReebInvariant_transversalPoissonBracket`,
  `PaperLib.Contact.transversalPoissonBracket_jacobi`: Poisson algebra structure on $C^2$
  Reeb-invariant functions.
- `PaperLib.Contact.leviPoissonBracket`, `PaperLib.Contact.leviPoissonBracket_wirtinger`:
  coordinate Levi/Wirtinger bracket and real partial derivative conversion.
- `PaperLib.Contact.symbolTransversalPoissonBracket`,
  `PaperLib.Contact.symbolTransversalPoissonBracket_eq_leviPoissonBracket`,
  `PaperLib.Contact.symbolTransversalPoissonBracket_expand`: shifted symbol transversal Poisson
  bracket.
- `PaperLib.Contact.contactMomentMap`, `PaperLib.Contact.contactMomentMapLinear`,
  `PaperLib.Contact.contactMomentMap_eq_zero_iff`: contact moment map and zero-level criterion.
- `PaperLib.Contact.contactActionBilinForm`,
  `PaperLib.Contact.contactActionBilinForm_isSymm`,
  `PaperLib.Contact.contactActionBilinForm_nondegenerate_of_pos`: transversality bilinear form.
- `PaperLib.Contact.bijective_bilinFormOp_iff`, `PaperLib.Contact.bilinFormOpEquiv`,
  `PaperLib.Contact.existsUnique_isSymmetric_isUnit_det_ne_zero`: Riesz-induced self-adjoint
  invertible operator representation of nondegenerate symmetric bilinear forms via
  `RiemannianGeometry.bilinFormOp`.
- `PaperLib.Contact.transversalPoissonBracket_standardContactForm_fst_snd_fst`,
  `PaperLib.Contact.transversalPoissonBracket_ne_jacobiBracket_standardContactForm`: $\mathbb{R}^3$
  witnesses.

## References

- I. Vaisman, *Lectures on the Geometry of Poisson Manifolds*, Progress in Mathematics 118,
  Birkhäuser, 1994.
- L. Boutet de Monvel and V. Guillemin, *The Spectral Theory of Toeplitz Operators*, Annals of
  Mathematics Studies 99, Princeton University Press, 1981.
- S. M. Webster, *Pseudo-Hermitian structures on a real hypersurface*, J. Differential Geom. 13
  (1978), 25–41.
- G. Marmo, G. Vilasi, and A. M. Vinogradov, *The local structure of $n$-Poisson and $n$-Jacobi
  manifolds*, J. Geom. Phys. 25 (1998), 141–182.
- A. A. Kirillov, *Local Lie algebras*, Uspekhi Mat. Nauk 31 (1976), 57–76.
- E. Lerman, *Contact toric manifolds*, J. Symplectic Geom. 1 (2001), no. 4, 785–828.
- C. Willett, *Contact reduction*, Trans. Amer. Math. Soc. 354 (2002), 4245–4260.
-/

noncomputable section

namespace PaperLib.Contact

open TauCeti SmoothForm Bundle VectorField
open scoped ContDiff Manifold InnerProductSpace

/-! ### 1. Transversal Poisson bracket and Reeb-invariant functions -/

section TransversalPoisson

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {α : SmoothForm I M ℝ 1} {f g k : M → ℝ} {x : M}

/-- The **transversal Poisson bracket** `{f, g}_{α, T}(x) = dα_x(X_f(x), X_g(x))` of two real
functions on a manifold equipped with a smooth one-form `α`, where `X_f` and `X_g` are the
contact Hamiltonian vector fields of `f` and `g`. -/
public def transversalPoissonBracket (α : SmoothForm I M ℝ 1) (f g : M → ℝ) (x : M) : ℝ :=
  mextDeriv α.1 x ![α.contactHamiltonianVectorField f x, α.contactHamiltonianVectorField g x]

/-- Unfolding formula for the transversal Poisson bracket. -/
public theorem transversalPoissonBracket_def (α : SmoothForm I M ℝ 1) (f g : M → ℝ) (x : M) :
    transversalPoissonBracket α f g x =
      mextDeriv α.1 x ![α.contactHamiltonianVectorField f x, α.contactHamiltonianVectorField g x] :=
  (rfl)

/-- Bridge to `TauCeti.SmoothForm.jacobiBracket`: the transversal Poisson bracket differs from
the Jacobi bracket by `-f R_α(g) + g R_α(f)`. -/
public theorem transversalPoissonBracket_eq_jacobiBracket_sub (α : SmoothForm I M ℝ 1)
    (f g : M → ℝ) (x : M) :
    transversalPoissonBracket α f g x =
      α.jacobiBracket f g x - f x * mvfderiv I g x (α.reebVectorField x) +
        g x * mvfderiv I f x (α.reebVectorField x) := by
  rw [transversalPoissonBracket_def, jacobiBracket_def]
  ring

/-- The transversal Poisson bracket is antisymmetric. -/
public theorem neg_transversalPoissonBracket (α : SmoothForm I M ℝ 1) (f g : M → ℝ) (x : M) :
    -transversalPoissonBracket α g f x = transversalPoissonBracket α f g x := by
  rw [transversalPoissonBracket_def, transversalPoissonBracket_def, mextDeriv_apply_swap α.1 x,
    neg_neg]

@[simp, grind =]
public theorem transversalPoissonBracket_self (α : SmoothForm I M ℝ 1) (f : M → ℝ) (x : M) :
    transversalPoissonBracket α f f x = 0 := by
  have h := neg_transversalPoissonBracket α f f x
  linarith

@[simp, grind =]
public theorem transversalPoissonBracket_zero_left (α : SmoothForm I M ℝ 1) (g : M → ℝ) (x : M) :
    transversalPoissonBracket α 0 g x = 0 := by
  simp [transversalPoissonBracket_def, mextDeriv_eq_bilinFormAt]

@[simp, grind =]
public theorem transversalPoissonBracket_zero_right (α : SmoothForm I M ℝ 1) (f : M → ℝ) (x : M) :
    transversalPoissonBracket α f 0 x = 0 := by
  rw [← neg_transversalPoissonBracket, transversalPoissonBracket_zero_left, neg_zero]

@[simp, grind =]
public theorem transversalPoissonBracket_neg_left (x : M) :
    transversalPoissonBracket α (-f) g x = -transversalPoissonBracket α f g x := by
  simp only [transversalPoissonBracket_def, mextDeriv_eq_bilinFormAt,
    contactHamiltonianVectorField_neg, map_neg, LinearMap.neg_apply]

@[simp, grind =]
public theorem transversalPoissonBracket_neg_right (x : M) :
    transversalPoissonBracket α f (-g) x = -transversalPoissonBracket α f g x := by
  rw [← neg_transversalPoissonBracket, transversalPoissonBracket_neg_left,
    neg_transversalPoissonBracket]

/-- Multiplying the first argument by a real constant scales the transversal Poisson bracket. -/
public theorem transversalPoissonBracket_const_smul_left (c : ℝ) (x : M) :
    transversalPoissonBracket α (c • f) g x = c • transversalPoissonBracket α f g x := by
  simp only [transversalPoissonBracket_def, mextDeriv_eq_bilinFormAt,
    contactHamiltonianVectorField_const_smul, map_smul, LinearMap.smul_apply]

/-- Multiplying the second argument by a real constant scales the transversal Poisson bracket. -/
public theorem transversalPoissonBracket_const_smul_right (c : ℝ) (x : M) :
    transversalPoissonBracket α f (c • g) x = c • transversalPoissonBracket α f g x := by
  rw [← neg_transversalPoissonBracket, transversalPoissonBracket_const_smul_left,
    ← neg_transversalPoissonBracket α f g, smul_neg]

/-- The transversal Poisson bracket is additive in its first argument on functions differentiable
at `x`. -/
public theorem transversalPoissonBracket_add_left (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    transversalPoissonBracket α (f + g) k x =
      transversalPoissonBracket α f k x + transversalPoissonBracket α g k x := by
  simp only [transversalPoissonBracket_def, mextDeriv_eq_bilinFormAt,
    contactHamiltonianVectorField_add hf hg, map_add, LinearMap.add_apply]

/-- The transversal Poisson bracket is additive in its second argument on functions differentiable
at `x`. -/
public theorem transversalPoissonBracket_add_right (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    transversalPoissonBracket α k (f + g) x =
      transversalPoissonBracket α k f x + transversalPoissonBracket α k g x := by
  rw [← neg_transversalPoissonBracket, transversalPoissonBracket_add_left hf hg,
    ← neg_transversalPoissonBracket α k f, ← neg_transversalPoissonBracket α k g]
  ring

/-- The transversal Poisson bracket is subtractive in its first argument on functions
differentiable at `x`. -/
public theorem transversalPoissonBracket_sub_left (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    transversalPoissonBracket α (f - g) k x =
      transversalPoissonBracket α f k x - transversalPoissonBracket α g k x := by
  rw [sub_eq_add_neg, transversalPoissonBracket_add_left hf hg.neg,
    transversalPoissonBracket_neg_left, ← sub_eq_add_neg]

/-- The transversal Poisson bracket is subtractive in its second argument on functions
differentiable at `x`. -/
public theorem transversalPoissonBracket_sub_right (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    transversalPoissonBracket α k (f - g) x =
      transversalPoissonBracket α k f x - transversalPoissonBracket α k g x := by
  rw [sub_eq_add_neg, transversalPoissonBracket_add_right hf hg.neg,
    transversalPoissonBracket_neg_right, ← sub_eq_add_neg]

/-! #### Reeb-invariant (basic) functions -/

/-- A function `f : M → ℝ` is **Reeb-invariant** (or basic) with respect to `α` if it is
differentiable on `M` and its derivative along the Reeb vector field `α.reebVectorField` vanishes
everywhere. -/
public def IsReebInvariant (α : SmoothForm I M ℝ 1) (f : M → ℝ) : Prop :=
  MDifferentiable I 𝓘(ℝ) f ∧ ∀ x, mvfderiv I f x (α.reebVectorField x) = 0

/-- Characterization of Reeb invariance as differentiability together with vanishing Reeb
derivative. -/
public theorem isReebInvariant_iff (α : SmoothForm I M ℝ 1) (f : M → ℝ) :
    IsReebInvariant α f ↔
      MDifferentiable I 𝓘(ℝ) f ∧ ∀ x, mvfderiv I f x (α.reebVectorField x) = 0 :=
  Iff.rfl

/-- A Reeb-invariant function is manifold-differentiable everywhere. -/
public theorem IsReebInvariant.mdifferentiable (hf : IsReebInvariant α f) :
    MDifferentiable I 𝓘(ℝ) f :=
  hf.1

/-- Applying Reeb invariance at a point `x` gives `R_α(f)(x) = 0`. -/
public theorem IsReebInvariant.apply (hf : IsReebInvariant α f) (x : M) :
    mvfderiv I f x (α.reebVectorField x) = 0 :=
  hf.2 x

/-- Every constant function is Reeb-invariant. -/
public theorem isReebInvariant_const (α : SmoothForm I M ℝ 1) (c : ℝ) :
    IsReebInvariant α (fun _ ↦ c) :=
  ⟨mdifferentiable_const, fun x ↦ by simp [mvfderiv_const]⟩

/-- The zero function is Reeb-invariant. -/
public theorem isReebInvariant_zero (α : SmoothForm I M ℝ 1) :
    IsReebInvariant α (0 : M → ℝ) :=
  ⟨mdifferentiable_const, fun x ↦ by simp [mvfderiv_zero]⟩

/-- Reeb-invariant functions are closed under negation. -/
public theorem IsReebInvariant.neg (hf : IsReebInvariant α f) :
    IsReebInvariant α (-f) :=
  ⟨hf.1.neg, fun x ↦ by simp [mvfderiv_neg, hf.2 x]⟩

/-- Reeb-invariant functions are closed under constant scalar multiplication. -/
public theorem IsReebInvariant.const_smul (hf : IsReebInvariant α f) (c : ℝ) :
    IsReebInvariant α (c • f) :=
  ⟨hf.1.const_smul c, fun x ↦ by simp [mvfderiv_const_smul_field, hf.2 x]⟩

/-- Reeb-invariant functions are closed under addition. -/
public theorem IsReebInvariant.add (hf : IsReebInvariant α f) (hg : IsReebInvariant α g) :
    IsReebInvariant α (f + g) :=
  ⟨hf.1.add hg.1, fun x ↦ by simp [mvfderiv_add (hf.1 x) (hg.1 x), hf.2 x, hg.2 x]⟩

/-- Reeb-invariant functions are closed under subtraction. -/
public theorem IsReebInvariant.sub (hf : IsReebInvariant α f) (hg : IsReebInvariant α g) :
    IsReebInvariant α (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Reeb-invariant functions are closed under pointwise multiplication. -/
public theorem IsReebInvariant.mul (hf : IsReebInvariant α f) (hg : IsReebInvariant α g) :
    IsReebInvariant α (f * g) :=
  ⟨hf.1.mul hg.1, fun x ↦ by simp [mvfderiv_mul (hf.1 x) (hg.1 x), hf.2 x, hg.2 x]⟩

/-- On Reeb-invariant functions, the transversal Poisson bracket equals the Jacobi bracket
pointwise. -/
public theorem transversalPoissonBracket_eq_jacobiBracket (hf : IsReebInvariant α f)
    (hg : IsReebInvariant α g) (x : M) :
    transversalPoissonBracket α f g x = α.jacobiBracket f g x := by
  rw [transversalPoissonBracket_eq_jacobiBracket_sub, hf.2 x, hg.2 x]
  ring

/-- On Reeb-invariant functions, the transversal Poisson bracket equals the Jacobi bracket as a
function on `M`. -/
public theorem transversalPoissonBracket_eq_jacobiBracket_fun (hf : IsReebInvariant α f)
    (hg : IsReebInvariant α g) :
    transversalPoissonBracket α f g = α.jacobiBracket f g :=
  funext (transversalPoissonBracket_eq_jacobiBracket hf hg)

end TransversalPoisson

section ContactForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
  {f g k : M → ℝ} {x : M}
include hα

/-- For a contact form, the transversal Poisson bracket is the derivative of `g` along the
horizontal part `X_f - f R_α` of the contact Hamiltonian vector field:
`{f, g}_{α, T} = X_f(g) - f R_α(g)`. -/
public theorem transversalPoissonBracket_eq_mvfderiv_sub (f g : M → ℝ) (x : M) :
    transversalPoissonBracket α f g x =
      mvfderiv I g x (α.contactHamiltonianVectorField f x) -
        f x * mvfderiv I g x (α.reebVectorField x) := by
  rw [transversalPoissonBracket_eq_jacobiBracket_sub, hα.jacobiBracket_eq_mvfderiv]
  ring

/-- Antisymmetric form of `transversalPoissonBracket_eq_mvfderiv_sub`:
`{f, g}_{α, T} = -X_g(f) + g R_α(f)`. -/
public theorem transversalPoissonBracket_eq_neg_mvfderiv_add (f g : M → ℝ) (x : M) :
    transversalPoissonBracket α f g x =
      -mvfderiv I f x (α.contactHamiltonianVectorField g x) +
        g x * mvfderiv I f x (α.reebVectorField x) := by
  rw [← neg_transversalPoissonBracket, transversalPoissonBracket_eq_mvfderiv_sub hα]
  ring

/-- The transversal Poisson bracket of a contact form annihilates constants on the left, because
`X_c = c • R_α` and `ι_{R_α} dα = 0`. -/
@[simp]
public theorem transversalPoissonBracket_const_left (c : ℝ) (g : M → ℝ) (x : M) :
    transversalPoissonBracket α (fun _ ↦ c) g x = 0 := by
  rw [transversalPoissonBracket_def, hα.contactHamiltonianVectorField_const, Pi.smul_apply,
    mextDeriv_apply_smul_left, hα.mextDeriv_reebVectorField_left, smul_zero]

/-- The transversal Poisson bracket of a contact form annihilates constants on the right. -/
@[simp]
public theorem transversalPoissonBracket_const_right (f : M → ℝ) (c : ℝ) (x : M) :
    transversalPoissonBracket α f (fun _ ↦ c) x = 0 := by
  rw [← neg_transversalPoissonBracket, transversalPoissonBracket_const_left hα, neg_zero]

/-- **Exact Leibniz rule in the second argument.** Unlike the Jacobi bracket, the transversal
Poisson bracket is an exact derivation in its second slot for *every* function `f` (not just
Reeb-invariant ones) and differentiable `g, k`. -/
public theorem transversalPoissonBracket_mul_right (hg : MDifferentiableAt I 𝓘(ℝ) g x)
    (hk : MDifferentiableAt I 𝓘(ℝ) k x) :
    transversalPoissonBracket α f (g * k) x =
      g x * transversalPoissonBracket α f k x + k x * transversalPoissonBracket α f g x := by
  simp only [transversalPoissonBracket_eq_mvfderiv_sub hα, mvfderiv_mul hg hk,
    add_apply, smul_apply, smul_eq_mul]
  ring

/-- **Exact Leibniz rule in the first argument.** For *every* function `f` and differentiable
`g, k`, `{g * k, f}_{α, T} = g {k, f}_{α, T} + k {g, f}_{α, T}`. -/
public theorem transversalPoissonBracket_mul_left (hg : MDifferentiableAt I 𝓘(ℝ) g x)
    (hk : MDifferentiableAt I 𝓘(ℝ) k x) :
    transversalPoissonBracket α (g * k) f x =
      g x * transversalPoissonBracket α k f x + k x * transversalPoissonBracket α g f x := by
  rw [← neg_transversalPoissonBracket, transversalPoissonBracket_mul_right hα hg hk,
    ← neg_transversalPoissonBracket α k f, ← neg_transversalPoissonBracket α g f]
  ring

/-- For `C²` functions `f` and `g` on a contact manifold, `{f, g}_{α, T}` is
manifold-differentiable everywhere. -/
public theorem mdifferentiable_transversalPoissonBracket (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hg : ContMDiff I 𝓘(ℝ) 2 g) :
    MDifferentiable I 𝓘(ℝ) (transversalPoissonBracket α f g) := by
  have heq : transversalPoissonBracket α f g =
      fun y ↦ mvfderiv I g y (α.contactHamiltonianVectorField f y) -
        f y * mvfderiv I g y (α.reebVectorField y) :=
    funext (transversalPoissonBracket_eq_mvfderiv_sub hα f g)
  rw [heq]
  have h1 : MDifferentiable I 𝓘(ℝ)
      (fun y ↦ mvfderiv I g y (α.contactHamiltonianVectorField f y)) := fun y ↦
    TauCeti.mdifferentiableAt_mvfderiv_apply (hg y) le_rfl
      (hα.mdifferentiable_contactHamiltonianVectorField hf y)
  have h2 : MDifferentiable I 𝓘(ℝ) f := hf.mdifferentiable (by norm_num)
  have h3 : MDifferentiable I 𝓘(ℝ) (fun y ↦ mvfderiv I g y (α.reebVectorField y)) :=
    hα.mdifferentiable_mvfderiv_reebVectorField hg
  exact h1.sub (h2.mul h3)

/-- **Closure of `C²` Reeb-invariant functions under the transversal Poisson bracket.** If `f`
and `g` are `C²` and Reeb-invariant, then `{f, g}_{α, T}` is again Reeb-invariant. -/
public theorem isReebInvariant_transversalPoissonBracket (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hg : ContMDiff I 𝓘(ℝ) 2 g) (hfi : IsReebInvariant α f) (hgi : IsReebInvariant α g) :
    IsReebInvariant α (transversalPoissonBracket α f g) := by
  refine ⟨mdifferentiable_transversalPoissonBracket hα hf hg, fun y ↦ ?_⟩
  rw [transversalPoissonBracket_eq_jacobiBracket_fun hfi hgi,
    hα.mvfderiv_jacobiBracket_reebVectorField hf hg y]
  have hfunf : (fun z ↦ mvfderiv I f z (α.reebVectorField z)) = fun _ ↦ 0 := funext hfi.2
  have hfung : (fun z ↦ mvfderiv I g z (α.reebVectorField z)) = fun _ ↦ 0 := funext hgi.2
  rw [hfunf, hfung, mvfderiv_const]
  simp

/-- **Jacobi identity on `C²` Reeb-invariant functions.** On the subalgebra of `C²`
Reeb-invariant functions, the transversal Poisson bracket satisfies the Jacobi identity and
therefore defines a Poisson bracket. -/
public theorem transversalPoissonBracket_jacobi (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hg : ContMDiff I 𝓘(ℝ) 2 g) (hk : ContMDiff I 𝓘(ℝ) 2 k)
    (hfi : IsReebInvariant α f) (hgi : IsReebInvariant α g) (hki : IsReebInvariant α k)
    (x : M) :
    transversalPoissonBracket α f (transversalPoissonBracket α g k) x +
      transversalPoissonBracket α g (transversalPoissonBracket α k f) x +
      transversalPoissonBracket α k (transversalPoissonBracket α f g) x = 0 := by
  have hgk := isReebInvariant_transversalPoissonBracket hα hg hk hgi hki
  have hkf := isReebInvariant_transversalPoissonBracket hα hk hf hki hfi
  have hfg := isReebInvariant_transversalPoissonBracket hα hf hg hfi hgi
  rw [transversalPoissonBracket_eq_jacobiBracket hfi hgk,
    transversalPoissonBracket_eq_jacobiBracket hgi hkf,
    transversalPoissonBracket_eq_jacobiBracket hki hfg,
    transversalPoissonBracket_eq_jacobiBracket_fun hgi hki,
    transversalPoissonBracket_eq_jacobiBracket_fun hki hfi,
    transversalPoissonBracket_eq_jacobiBracket_fun hfi hgi]
  exact hα.jacobiBracket_jacobi hf hg hk x

end ContactForm

/-! ### 2. Coordinate-space Levi/Wirtinger and symbol transversal Poisson brackets -/

section LeviWirtinger

/-- The **Levi-weighted Wirtinger Poisson bracket** associated to nondegenerate Levi eigenvalues
`μ : Fin n → ℝˣ`, evaluated on complex holomorphic/antiholomorphic derivative tuples
`(∂z_u, ∂z̄_u)` and `(∂z_v, ∂z̄_v)`:
`(-i) * ∑ j, (μ_j⁻¹ / 2) * (∂z̄_u j * ∂z_v j - ∂z_u j * ∂z̄_v j)`. -/
public def leviPoissonBracket {n : ℕ} (μ : Fin n → ℝˣ) (dzU dzbU dzV dzbV : Fin n → ℂ) : ℂ :=
  (-Complex.I) * ∑ j : Fin n, ((((μ j)⁻¹ : ℝ) : ℂ) / 2) * (dzbU j * dzV j - dzU j * dzbV j)

/-- Unfolding formula for `leviPoissonBracket`. -/
public theorem leviPoissonBracket_def {n : ℕ} (μ : Fin n → ℝˣ)
    (dzU dzbU dzV dzbV : Fin n → ℂ) :
    leviPoissonBracket μ dzU dzbU dzV dzbV =
      (-Complex.I) * ∑ j : Fin n, ((((μ j)⁻¹ : ℝ) : ℂ) / 2) * (dzbU j * dzV j - dzU j * dzbV j) :=
  (rfl)

/-- Division form of `leviPoissonBracket` in terms of `1 / (2 * μ_j)`. -/
public theorem leviPoissonBracket_eq_div {n : ℕ} (μ : Fin n → ℝˣ)
    (dzU dzbU dzV dzbV : Fin n → ℂ) :
    leviPoissonBracket μ dzU dzbU dzV dzbV =
      (-Complex.I) * ∑ j : Fin n,
        (1 / (2 * ((μ j : ℝ) : ℂ))) * (dzbU j * dzV j - dzU j * dzbV j) := by
  rw [leviPoissonBracket_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hμc : ((μ j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Units.ne_zero (μ j))
  rw [Complex.ofReal_inv]
  field_simp [hμc]

/-- Antisymmetry of the Levi/Wirtinger Poisson bracket. -/
public theorem neg_leviPoissonBracket {n : ℕ} (μ : Fin n → ℝˣ)
    (dzU dzbU dzV dzbV : Fin n → ℂ) :
    -leviPoissonBracket μ dzV dzbV dzU dzbU = leviPoissonBracket μ dzU dzbU dzV dzbV := by
  simp only [leviPoissonBracket_def, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

@[simp, grind =]
public theorem leviPoissonBracket_self {n : ℕ} (μ : Fin n → ℝˣ) (dzU dzbU : Fin n → ℂ) :
    leviPoissonBracket μ dzU dzbU dzU dzbU = 0 := by
  simp [leviPoissonBracket_def, mul_comm]

@[simp, grind =]
public theorem leviPoissonBracket_zero_left {n : ℕ} (μ : Fin n → ℝˣ) (dzV dzbV : Fin n → ℂ) :
    leviPoissonBracket μ 0 0 dzV dzbV = 0 := by
  simp [leviPoissonBracket_def]

@[simp, grind =]
public theorem leviPoissonBracket_zero_right {n : ℕ} (μ : Fin n → ℝˣ) (dzU dzbU : Fin n → ℂ) :
    leviPoissonBracket μ dzU dzbU 0 0 = 0 := by
  simp [leviPoissonBracket_def]

/-- Additivity of the Levi/Wirtinger Poisson bracket in its first derivative pair. -/
public theorem leviPoissonBracket_add_left {n : ℕ} (μ : Fin n → ℝˣ)
    (dzU₁ dzbU₁ dzU₂ dzbU₂ dzV dzbV : Fin n → ℂ) :
    leviPoissonBracket μ (dzU₁ + dzU₂) (dzbU₁ + dzbU₂) dzV dzbV =
      leviPoissonBracket μ dzU₁ dzbU₁ dzV dzbV + leviPoissonBracket μ dzU₂ dzbU₂ dzV dzbV := by
  simp only [leviPoissonBracket_def, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.add_apply]
  ring

/-- Additivity of the Levi/Wirtinger Poisson bracket in its second derivative pair. -/
public theorem leviPoissonBracket_add_right {n : ℕ} (μ : Fin n → ℝˣ)
    (dzU dzbU dzV₁ dzbV₁ dzV₂ dzbV₂ : Fin n → ℂ) :
    leviPoissonBracket μ dzU dzbU (dzV₁ + dzV₂) (dzbV₁ + dzbV₂) =
      leviPoissonBracket μ dzU dzbU dzV₁ dzbV₁ + leviPoissonBracket μ dzU dzbU dzV₂ dzbV₂ := by
  simp only [leviPoissonBracket_def, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.add_apply]
  ring

/-- Complex linearity of the Levi/Wirtinger Poisson bracket in its first derivative pair. -/
public theorem leviPoissonBracket_smul_left {n : ℕ} (μ : Fin n → ℝˣ) (c : ℂ)
    (dzU dzbU dzV dzbV : Fin n → ℂ) :
    leviPoissonBracket μ (c • dzU) (c • dzbU) dzV dzbV =
      c * leviPoissonBracket μ dzU dzbU dzV dzbV := by
  rw [leviPoissonBracket_def, leviPoissonBracket_def, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Complex linearity of the Levi/Wirtinger Poisson bracket in its second derivative pair. -/
public theorem leviPoissonBracket_smul_right {n : ℕ} (μ : Fin n → ℝˣ) (c : ℂ)
    (dzU dzbU dzV dzbV : Fin n → ℂ) :
    leviPoissonBracket μ dzU dzbU (c • dzV) (c • dzbV) =
      c * leviPoissonBracket μ dzU dzbU dzV dzbV := by
  rw [leviPoissonBracket_def, leviPoissonBracket_def, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Complex conjugation preserves `leviPoissonBracket` whenever the antiholomorphic derivatives
are conjugates of the holomorphic derivatives (`∂z̄ = conj(∂z)`). -/
public theorem conj_leviPoissonBracket {n : ℕ} (μ : Fin n → ℝˣ)
    (dzU dzbU dzV dzbV : Fin n → ℂ)
    (hU : ∀ j, dzbU j = starRingEnd ℂ (dzU j)) (hV : ∀ j, dzbV j = starRingEnd ℂ (dzV j)) :
    starRingEnd ℂ (leviPoissonBracket μ dzU dzbU dzV dzbV) =
      leviPoissonBracket μ dzU dzbU dzV dzbV := by
  simp only [leviPoissonBracket_def, map_mul, map_neg, Complex.conj_I, neg_neg, map_sum,
    map_div₀, map_ofNat, Complex.conj_ofReal, map_sub, hU, hV,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hneg : ∀ (a : ℂ), Complex.I * a = (-Complex.I) * (-a) := fun a ↦ by ring
  rw [hneg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For real-valued functions (whose Wirtinger derivatives satisfy `∂z̄ = conj(∂z)`), the
Levi/Wirtinger Poisson bracket is real-valued (its imaginary part vanishes). -/
public theorem leviPoissonBracket_im_eq_zero {n : ℕ} (μ : Fin n → ℝˣ)
    (dzU dzbU dzV dzbV : Fin n → ℂ)
    (hU : ∀ j, dzbU j = starRingEnd ℂ (dzU j)) (hV : ∀ j, dzbV j = starRingEnd ℂ (dzV j)) :
    (leviPoissonBracket μ dzU dzbU dzV dzbV).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_leviPoissonBracket μ dzU dzbU dzV dzbV hU hV)

/-- **Wirtinger-to-real conversion for the Levi Poisson bracket.** For nondegenerate Levi
eigenvalues `μ : Fin n → ℝˣ`, substituting `∂z = (1/2)(∂x - i ∂y)` and
`∂z̄ = (1/2)(∂x + i ∂y)` converts `leviPoissonBracket` identically to the real partial derivative
bracket `∑ j, (1 / (4 μ_j)) * (∂y_u j * ∂x_v j - ∂x_u j * ∂y_v j)`. -/
public theorem leviPoissonBracket_wirtinger {n : ℕ} (μ : Fin n → ℝˣ)
    (dxU dyU dxV dyV : Fin n → ℂ) :
    leviPoissonBracket μ
        (fun j ↦ (1 / 2 : ℂ) * (dxU j - Complex.I * dyU j))
        (fun j ↦ (1 / 2 : ℂ) * (dxU j + Complex.I * dyU j))
        (fun j ↦ (1 / 2 : ℂ) * (dxV j - Complex.I * dyV j))
        (fun j ↦ (1 / 2 : ℂ) * (dxV j + Complex.I * dyV j)) =
      ∑ j : Fin n, (1 / (4 * ((μ j : ℝ) : ℂ))) * (dyU j * dxV j - dxU j * dyV j) := by
  rw [leviPoissonBracket_eq_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hμc : ((μ j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Units.ne_zero (μ j))
  field_simp [hμc]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The **cotangent/symbol transversal Poisson bracket** with Levi-shifted Wirtinger derivatives
`∂z̄ a - 2 i μ_j ∂θ̄ a` and `∂z b + 2 i μ_j ∂θ b`. -/
public def symbolTransversalPoissonBracket {n : ℕ} (μ : Fin n → ℝˣ)
    (dzA dzbA dthA dthbA dzB dzbB dthB dthbB : Fin n → ℂ) : ℂ :=
  leviPoissonBracket μ
    (fun j ↦ dzA j + 2 * Complex.I * ((μ j : ℝ) : ℂ) * dthA j)
    (fun j ↦ dzbA j - 2 * Complex.I * ((μ j : ℝ) : ℂ) * dthbA j)
    (fun j ↦ dzB j + 2 * Complex.I * ((μ j : ℝ) : ℂ) * dthB j)
    (fun j ↦ dzbB j - 2 * Complex.I * ((μ j : ℝ) : ℂ) * dthbB j)

/-- Unfolding formula for `symbolTransversalPoissonBracket`. -/
public theorem symbolTransversalPoissonBracket_def {n : ℕ} (μ : Fin n → ℝˣ)
    (dzA dzbA dthA dthbA dzB dzbB dthB dthbB : Fin n → ℂ) :
    symbolTransversalPoissonBracket μ dzA dzbA dthA dthbA dzB dzbB dthB dthbB =
      (-Complex.I) * ∑ j : Fin n, ((((μ j)⁻¹ : ℝ) : ℂ) / 2) *
        ((dzbA j - 2 * Complex.I * ((μ j : ℝ) : ℂ) * dthbA j) *
            (dzB j + 2 * Complex.I * ((μ j : ℝ) : ℂ) * dthB j) -
          (dzA j + 2 * Complex.I * ((μ j : ℝ) : ℂ) * dthA j) *
            (dzbB j - 2 * Complex.I * ((μ j : ℝ) : ℂ) * dthbB j)) :=
  (rfl)

/-- Division form of `symbolTransversalPoissonBracket` in terms of `1 / (2 * μ_j)`. -/
public theorem symbolTransversalPoissonBracket_eq_div {n : ℕ} (μ : Fin n → ℝˣ)
    (dzA dzbA dthA dthbA dzB dzbB dthB dthbB : Fin n → ℂ) :
    symbolTransversalPoissonBracket μ dzA dzbA dthA dthbA dzB dzbB dthB dthbB =
      (-Complex.I) * ∑ j : Fin n, (1 / (2 * ((μ j : ℝ) : ℂ))) *
        ((dzbA j - 2 * Complex.I * ((μ j : ℝ) : ℂ) * dthbA j) *
            (dzB j + 2 * Complex.I * ((μ j : ℝ) : ℂ) * dthB j) -
          (dzA j + 2 * Complex.I * ((μ j : ℝ) : ℂ) * dthA j) *
            (dzbB j - 2 * Complex.I * ((μ j : ℝ) : ℂ) * dthbB j)) :=
  leviPoissonBracket_eq_div μ _ _ _ _

/-- Exact identification of `symbolTransversalPoissonBracket` with `leviPoissonBracket` evaluated
on the momentum-shifted Wirtinger derivatives. -/
public theorem symbolTransversalPoissonBracket_eq_leviPoissonBracket {n : ℕ} (μ : Fin n → ℝˣ)
    (dzA dzbA dthA dthbA dzB dzbB dthB dthbB : Fin n → ℂ) :
    symbolTransversalPoissonBracket μ dzA dzbA dthA dthbA dzB dzbB dthB dthbB =
      leviPoissonBracket μ
        (fun j ↦ dzA j + 2 * Complex.I * ((μ j : ℝ) : ℂ) * dthA j)
        (fun j ↦ dzbA j - 2 * Complex.I * ((μ j : ℝ) : ℂ) * dthbA j)
        (fun j ↦ dzB j + 2 * Complex.I * ((μ j : ℝ) : ℂ) * dthB j)
        (fun j ↦ dzbB j - 2 * Complex.I * ((μ j : ℝ) : ℂ) * dthbB j) :=
  (rfl)

/-- Antisymmetry of the symbol transversal Poisson bracket. -/
public theorem neg_symbolTransversalPoissonBracket {n : ℕ} (μ : Fin n → ℝˣ)
    (dzA dzbA dthA dthbA dzB dzbB dthB dthbB : Fin n → ℂ) :
    -symbolTransversalPoissonBracket μ dzB dzbB dthB dthbB dzA dzbA dthA dthbA =
      symbolTransversalPoissonBracket μ dzA dzbA dthA dthbA dzB dzbB dthB dthbB :=
  neg_leviPoissonBracket μ _ _ _ _

@[simp, grind =]
public theorem symbolTransversalPoissonBracket_self {n : ℕ} (μ : Fin n → ℝˣ)
    (dzA dzbA dthA dthbA : Fin n → ℂ) :
    symbolTransversalPoissonBracket μ dzA dzbA dthA dthbA dzA dzbA dthA dthbA = 0 :=
  leviPoissonBracket_self μ _ _

/-- When both symbols are independent of the fiber momentum variables (`∂θ = ∂θ̄ = 0`),
`symbolTransversalPoissonBracket` reduces identically to `leviPoissonBracket`. -/
public theorem symbolTransversalPoissonBracket_eq_leviPoissonBracket_of_zero_momentum {n : ℕ}
    (μ : Fin n → ℝˣ) (dzA dzbA dzB dzbB : Fin n → ℂ) :
    symbolTransversalPoissonBracket μ dzA dzbA 0 0 dzB dzbB 0 0 =
      leviPoissonBracket μ dzA dzbA dzB dzbB := by
  simp [symbolTransversalPoissonBracket_eq_leviPoissonBracket]

/-- Canonical expansion of `symbolTransversalPoissonBracket` for nondegenerate Levi eigenvalues
`μ : Fin n → ℝˣ`: it splits into the base `leviPoissonBracket`, the `μ`-independent canonical
cotangent cross-term, and the quadratic momentum bracket. -/
public theorem symbolTransversalPoissonBracket_expand {n : ℕ} (μ : Fin n → ℝˣ)
    (dzA dzbA dthA dthbA dzB dzbB dthB dthbB : Fin n → ℂ) :
    symbolTransversalPoissonBracket μ dzA dzbA dthA dthbA dzB dzbB dthB dthbB =
      leviPoissonBracket μ dzA dzbA dzB dzbB +
        ∑ j : Fin n,
          (dzbA j * dthB j + dzA j * dthbB j - dthbA j * dzB j - dthA j * dzbB j) -
        2 * Complex.I *
          ∑ j : Fin n, ((μ j : ℝ) : ℂ) * (dthbA j * dthB j - dthA j * dthbB j) := by
  rw [symbolTransversalPoissonBracket_eq_div, leviPoissonBracket_eq_div, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hμc : ((μ j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Units.ne_zero (μ j))
  field_simp [hμc]
  ring_nf
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc
      Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  rw [Complex.I_sq, hI3]
  ring

/-- For real symbols (whose base and momentum Wirtinger derivatives satisfy conjugation symmetry),
`symbolTransversalPoissonBracket` is real-valued. -/
public theorem symbolTransversalPoissonBracket_im_eq_zero {n : ℕ} (μ : Fin n → ℝˣ)
    (dzA dzbA dthA dthbA dzB dzbB dthB dthbB : Fin n → ℂ)
    (hAz : ∀ j, dzbA j = starRingEnd ℂ (dzA j)) (hAth : ∀ j, dthbA j = starRingEnd ℂ (dthA j))
    (hBz : ∀ j, dzbB j = starRingEnd ℂ (dzB j)) (hBth : ∀ j, dthbB j = starRingEnd ℂ (dthB j)) :
    (symbolTransversalPoissonBracket μ dzA dzbA dthA dthbA dzB dzbB dthB dthbB).im = 0 := by
  rw [symbolTransversalPoissonBracket_eq_leviPoissonBracket]
  refine leviPoissonBracket_im_eq_zero μ _ _ _ _ (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [map_add, map_mul, map_mul, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal,
      ← hAz j, ← hAth j]
    ring
  · rw [map_add, map_mul, map_mul, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal,
      ← hBz j, ← hBth j]
    ring

end LeviWirtinger

/-! ### 3. Contact moment map and transversality bilinear form -/

section ContactMomentMap

variable {E H G E' H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' 2 M]
  [MulAction G M]

variable (I) in
/-- The **contact moment map** of a left action of a Lie group `G` on `(M, α)`: at a point
`x ∈ M` and Lie algebra element `ξ ∈ Lie(G)`, it evaluates `α_x` on the fundamental vector field
`ξ_M(x)`, i.e. `⟨μ_α(x), ξ⟩ = α_x(ξ_M(x))`. -/
public def contactMomentMap (α : SmoothForm I' M ℝ 1) (x : M) (ξ : GroupLieAlgebra I G) : ℝ :=
  α.1 x ![fundamentalVectorField I' ξ x]

/-- Unfolding formula for the contact moment map. -/
public theorem contactMomentMap_def (I : ModelWithCorners ℝ E H)
    (α : SmoothForm I' M ℝ 1) (x : M) (ξ : GroupLieAlgebra I G) :
    contactMomentMap I α x ξ = α.1 x ![fundamentalVectorField I' ξ x] :=
  (rfl)

@[simp, grind =]
public theorem contactMomentMap_zero (I : ModelWithCorners ℝ E H)
    (α : SmoothForm I' M ℝ 1) (x : M) :
    contactMomentMap I α x (0 : GroupLieAlgebra I G) = 0 := by
  rw [contactMomentMap_def, fundamentalVectorField_zero, Pi.zero_apply,
    ← degreeOneEquiv_apply_apply_vec, map_zero]

/-- The contact moment map is additive in the Lie algebra argument. -/
public theorem contactMomentMap_add (I : ModelWithCorners ℝ E H)
    (α : SmoothForm I' M ℝ 1) (x : M) (ξ η : GroupLieAlgebra I G) :
    contactMomentMap I α x (ξ + η) =
      contactMomentMap I α x ξ + contactMomentMap I α x η := by
  simp only [contactMomentMap_def, fundamentalVectorField_add, Pi.add_apply,
    ← degreeOneEquiv_apply_apply_vec, map_add]

/-- The contact moment map commutes with negation in the Lie algebra argument. -/
public theorem contactMomentMap_neg (I : ModelWithCorners ℝ E H)
    (α : SmoothForm I' M ℝ 1) (x : M) (ξ : GroupLieAlgebra I G) :
    contactMomentMap I α x (-ξ) = -contactMomentMap I α x ξ := by
  simp only [contactMomentMap_def, fundamentalVectorField_neg, Pi.neg_apply,
    ← degreeOneEquiv_apply_apply_vec, map_neg]

/-- The contact moment map is ℝ-homogeneous in the Lie algebra argument. -/
public theorem contactMomentMap_smul (I : ModelWithCorners ℝ E H)
    (α : SmoothForm I' M ℝ 1) (x : M) (c : ℝ) (ξ : GroupLieAlgebra I G) :
    contactMomentMap I α x (c • ξ) = c * contactMomentMap I α x ξ := by
  simp only [contactMomentMap_def, fundamentalVectorField_smul, Pi.smul_apply,
    ← degreeOneEquiv_apply_apply_vec, map_smul, smul_eq_mul]

/-- The contact moment map vanishes identically at any fixed point of the group action. -/
public theorem contactMomentMap_eq_zero_of_forall_smul_eq (I : ModelWithCorners ℝ E H)
    (α : SmoothForm I' M ℝ 1) {x : M} (hx : ∀ g : G, g • x = x) :
    contactMomentMap I (G := G) α x = 0 := by
  funext ξ
  rw [contactMomentMap_def, fundamentalVectorField_eq_zero_of_forall_smul_eq hx ξ,
    ← degreeOneEquiv_apply_apply_vec, map_zero, Pi.zero_apply]

variable (I) in
/-- The contact moment map at `x` bundled as an `ℝ`-linear functional
`GroupLieAlgebra I G →ₗ[ℝ] ℝ`. -/
public def contactMomentMapLinear (α : SmoothForm I' M ℝ 1) (x : M) :
    GroupLieAlgebra I G →ₗ[ℝ] ℝ where
  toFun := contactMomentMap I α x
  map_add' := contactMomentMap_add I α x
  map_smul' c ξ := by
    rw [contactMomentMap_smul, RingHom.id_apply, smul_eq_mul]

@[simp, grind =]
public theorem contactMomentMapLinear_apply (I : ModelWithCorners ℝ E H)
    (α : SmoothForm I' M ℝ 1) (x : M) (ξ : GroupLieAlgebra I G) :
    contactMomentMapLinear I α x ξ = contactMomentMap I α x ξ :=
  (rfl)

/-- **Zero-level characterization of the contact moment map.** A point `x` lies in the zero level
set `μ_α(x) = 0` if and only if every fundamental vector field `ξ_M(x)` lies in the contact
hyperplane `ker α_x`. -/
public theorem contactMomentMap_eq_zero_iff (I : ModelWithCorners ℝ E H)
    (α : SmoothForm I' M ℝ 1) (x : M) :
    contactMomentMap I (G := G) α x = 0 ↔
      ∀ ξ : GroupLieAlgebra I G, fundamentalVectorField I' ξ x ∈ α.kerDistribution x := by
  constructor
  · intro h ξ
    rw [mem_kerDistribution, ← contactMomentMap_def I α x ξ, h, Pi.zero_apply]
  · intro h
    funext ξ
    rw [contactMomentMap_def, Pi.zero_apply, ← mem_kerDistribution]
    exact h ξ

/-- Bundled linear-functional version of `contactMomentMap_eq_zero_iff`. -/
public theorem contactMomentMapLinear_eq_zero_iff (I : ModelWithCorners ℝ E H)
    (α : SmoothForm I' M ℝ 1) (x : M) :
    contactMomentMapLinear I (G := G) α x = 0 ↔
      ∀ ξ : GroupLieAlgebra I G, fundamentalVectorField I' ξ x ∈ α.kerDistribution x := by
  rw [← contactMomentMap_eq_zero_iff]
  constructor
  · intro h
    funext ξ
    exact DFunLike.congr_fun h ξ
  · intro h
    ext ξ
    exact congrFun h ξ

variable (I) in
/-- The **contact action transversality bilinear form** on `GroupLieAlgebra I G` induced at `x` by
a linear map `J : TangentSpace I' x →ₗ[ℝ] TangentSpace I' x`:
`b(ξ, η) = dα_x(ξ_M(x), J(η_M(x)))`. -/
public def contactActionBilinForm (α : SmoothForm I' M ℝ 1) (x : M)
    (J : TangentSpace I' x →ₗ[ℝ] TangentSpace I' x) :
    LinearMap.BilinForm ℝ (GroupLieAlgebra I G) where
  toFun ξ :=
    { toFun η :=
        mextDeriv α.1 x ![fundamentalVectorField I' ξ x, J (fundamentalVectorField I' η x)]
      map_add' η₁ η₂ := by
        simp only [fundamentalVectorField_add, Pi.add_apply, map_add, mextDeriv_eq_bilinFormAt]
      map_smul' c η := by
        simp only [fundamentalVectorField_smul, Pi.smul_apply, map_smul, mextDeriv_eq_bilinFormAt,
          RingHom.id_apply] }
  map_add' ξ₁ ξ₂ := by
    ext η
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, fundamentalVectorField_add,
      Pi.add_apply, mextDeriv_eq_bilinFormAt, map_add]
  map_smul' c ξ := by
    ext η
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, fundamentalVectorField_smul,
      Pi.smul_apply, mextDeriv_eq_bilinFormAt, map_smul, RingHom.id_apply]

@[simp, grind =]
public theorem contactActionBilinForm_apply (I : ModelWithCorners ℝ E H)
    (α : SmoothForm I' M ℝ 1) (x : M) (J : TangentSpace I' x →ₗ[ℝ] TangentSpace I' x)
    (ξ η : GroupLieAlgebra I G) :
    contactActionBilinForm I α x J ξ η =
      mextDeriv α.1 x ![fundamentalVectorField I' ξ x, J (fundamentalVectorField I' η x)] :=
  (rfl)

/-- Pointwise symmetry criterion for `dα_x(u, J v)`: if `dα_x(J u, J (J v)) = dα_x(u, J v)` and
`J (J v) = -v`, then `dα_x(u, J v) = dα_x(v, J u)`. -/
private theorem mextDeriv_apply_symm_of_map_sq_neg (α : SmoothForm I' M ℝ 1) (x : M)
    (J : TangentSpace I' x →ₗ[ℝ] TangentSpace I' x) {u v : TangentSpace I' x}
    (hinv : mextDeriv α.1 x ![J u, J (J v)] = mextDeriv α.1 x ![u, J v])
    (hsq : J (J v) = -v) :
    mextDeriv α.1 x ![u, J v] = mextDeriv α.1 x ![v, J u] := by
  calc
    mextDeriv α.1 x ![u, J v] = mextDeriv α.1 x ![J u, J (J v)] := hinv.symm
    _ = mextDeriv α.1 x ![J u, -v] := by rw [hsq]
    _ = -mextDeriv α.1 x ![J u, v] := by
      rw [mextDeriv_eq_bilinFormAt, map_neg, ← mextDeriv_eq_bilinFormAt]
    _ = mextDeriv α.1 x ![v, J u] := by
      rw [mextDeriv_apply_swap α.1 x (J u) v, neg_neg]

/-- **Symmetry of `contactActionBilinForm` on the zero level set (kernel-restricted `J`).** If
`x` lies on the zero level set `μ_α(x) = 0`, `J` preserves `ker α_x`, `dα_x` is `J`-invariant on
`ker α_x`, and `J² = -id` on `ker α_x`, then `contactActionBilinForm I α x J` is symmetric. -/
public theorem contactActionBilinForm_isSymm_of_kerDistribution (I : ModelWithCorners ℝ E H)
    (α : SmoothForm I' M ℝ 1) (x : M)
    (J : TangentSpace I' x →ₗ[ℝ] TangentSpace I' x)
    (hμ : contactMomentMap I (G := G) α x = 0)
    (hJker : ∀ v ∈ α.kerDistribution x, J v ∈ α.kerDistribution x)
    (hJinv : ∀ u ∈ α.kerDistribution x, ∀ v ∈ α.kerDistribution x,
      mextDeriv α.1 x ![J u, J v] = mextDeriv α.1 x ![u, v])
    (hJsq : ∀ v ∈ α.kerDistribution x, J (J v) = -v) :
    (contactActionBilinForm I (G := G) α x J).IsSymm := by
  refine LinearMap.BilinForm.isSymm_def.2 fun ξ η ↦ ?_
  have hker := (contactMomentMap_eq_zero_iff I α x).1 hμ
  have hξ := hker ξ
  have hη := hker η
  exact (mextDeriv_apply_symm_of_map_sq_neg α x J
    (hJinv _ hη _ (hJker _ hξ)) (hJsq _ hξ)).symm

/-- **Symmetry of `contactActionBilinForm` on the zero level set.** If `x` lies on the zero level
set `μ_α(x) = 0`, `dα_x` is `J`-invariant on `T_x M`, and `J² = -id` on `ker α_x`, then
`contactActionBilinForm I α x J` is symmetric. -/
public theorem contactActionBilinForm_isSymm (I : ModelWithCorners ℝ E H)
    (α : SmoothForm I' M ℝ 1) (x : M) (J : TangentSpace I' x →ₗ[ℝ] TangentSpace I' x)
    (hμ : contactMomentMap I (G := G) α x = 0)
    (hJinv : ∀ u v : TangentSpace I' x, mextDeriv α.1 x ![J u, J v] = mextDeriv α.1 x ![u, v])
    (hJsq : ∀ v ∈ α.kerDistribution x, J (J v) = -v) :
    (contactActionBilinForm I (G := G) α x J).IsSymm := by
  refine LinearMap.BilinForm.isSymm_def.2 fun ξ η ↦ ?_
  have hξ := (contactMomentMap_eq_zero_iff I α x).1 hμ ξ
  exact (mextDeriv_apply_symm_of_map_sq_neg α x J (hJinv _ _) (hJsq _ hξ)).symm

/-- **Nondegeneracy of `contactActionBilinForm` under positivity and local freeness.** If
`x` lies on the zero level set `μ_α(x) = 0`, `dα_x(u, J u) > 0` for all nonzero
`u ∈ ker α_x`, and `ξ ↦ ξ_M(x)` is injective, then `contactActionBilinForm I α x J` is
nondegenerate. -/
public theorem contactActionBilinForm_nondegenerate_of_pos (I : ModelWithCorners ℝ E H)
    (α : SmoothForm I' M ℝ 1) (x : M) (J : TangentSpace I' x →ₗ[ℝ] TangentSpace I' x)
    (hμ : contactMomentMap I (G := G) α x = 0)
    (hpos : ∀ u ∈ α.kerDistribution x, u ≠ 0 → 0 < mextDeriv α.1 x ![u, J u])
    (hinj : ∀ ξ : GroupLieAlgebra I G, fundamentalVectorField I' ξ x = 0 → ξ = 0) :
    (contactActionBilinForm I (G := G) α x J).Nondegenerate := by
  have hsepLeft : (contactActionBilinForm I (G := G) α x J).SeparatingLeft := by
    intro ξ hξ
    by_contra hne
    have hvne : fundamentalVectorField I' ξ x ≠ 0 := fun h0 ↦ hne (hinj ξ h0)
    have hvker : fundamentalVectorField I' ξ x ∈ α.kerDistribution x :=
      (contactMomentMap_eq_zero_iff I α x).1 hμ ξ
    have hlt := hpos _ hvker hvne
    have hzero : contactActionBilinForm I α x J ξ ξ = 0 := hξ ξ
    rw [contactActionBilinForm_apply] at hzero
    linarith
  have hsepRight : (contactActionBilinForm I (G := G) α x J).SeparatingRight := by
    intro η hη
    by_contra hne
    have hvne : fundamentalVectorField I' η x ≠ 0 := fun h0 ↦ hne (hinj η h0)
    have hvker : fundamentalVectorField I' η x ∈ α.kerDistribution x :=
      (contactMomentMap_eq_zero_iff I α x).1 hμ η
    have hlt := hpos _ hvker hvne
    have hzero : contactActionBilinForm I α x J η η = 0 := hη η
    rw [contactActionBilinForm_apply] at hzero
    linarith
  exact ⟨hsepLeft, hsepRight⟩

end ContactMomentMap

/-! ### 4. Self-adjoint invertible operator of a nondegenerate symmetric bilinear form -/

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `RiemannianGeometry.bilinFormOp B` is symmetric (`⟪R u, v⟫ = ⟪u, R v⟫`) if and only if `B` is
symmetric. -/
public theorem isSymmetric_bilinFormOp_iff (B : LinearMap.BilinForm ℝ V) :
    (RiemannianGeometry.bilinFormOp B).IsSymmetric ↔ B.IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]
  constructor
  · intro h u v
    calc
      B u v = ⟪RiemannianGeometry.bilinFormOp B u, v⟫_ℝ :=
        (RiemannianGeometry.inner_bilinFormOp B u v).symm
      _ = ⟪u, RiemannianGeometry.bilinFormOp B v⟫_ℝ := h u v
      _ = ⟪RiemannianGeometry.bilinFormOp B v, u⟫_ℝ := real_inner_comm _ _
      _ = B v u := RiemannianGeometry.inner_bilinFormOp B v u
  · intro h u v
    calc
      ⟪RiemannianGeometry.bilinFormOp B u, v⟫_ℝ = B u v :=
        RiemannianGeometry.inner_bilinFormOp B u v
      _ = B v u := h u v
      _ = ⟪RiemannianGeometry.bilinFormOp B v, u⟫_ℝ :=
        (RiemannianGeometry.inner_bilinFormOp B v u).symm
      _ = ⟪u, RiemannianGeometry.bilinFormOp B v⟫_ℝ := real_inner_comm _ _

/-- `RiemannianGeometry.bilinFormOp B` is self-adjoint (`R.adjoint = R`) if and only if `B` is
symmetric. -/
public theorem adjoint_bilinFormOp_eq_self_iff (B : LinearMap.BilinForm ℝ V) :
    (RiemannianGeometry.bilinFormOp B).adjoint = RiemannianGeometry.bilinFormOp B ↔ B.IsSymm := by
  rw [← isSymmetric_bilinFormOp_iff B, eq_comm, LinearMap.eq_adjoint_iff]
  rfl

/-- `RiemannianGeometry.bilinFormOp B` is injective if and only if `B` is left-separating. -/
public theorem injective_bilinFormOp_iff (B : LinearMap.BilinForm ℝ V) :
    Function.Injective (RiemannianGeometry.bilinFormOp B) ↔ B.SeparatingLeft := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  constructor
  · intro h u hu
    refine h u ?_
    rw [LinearMap.mem_ker]
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [RiemannianGeometry.inner_bilinFormOp, inner_zero_left]
    exact hu v
  · intro h u hu
    rw [LinearMap.mem_ker] at hu
    refine h u fun v ↦ ?_
    rw [← RiemannianGeometry.inner_bilinFormOp, hu, inner_zero_left]

/-- On a finite-dimensional real inner product space, `RiemannianGeometry.bilinFormOp B` is
bijective if and only if `B` is nondegenerate. -/
public theorem bijective_bilinFormOp_iff (B : LinearMap.BilinForm ℝ V) :
    Function.Bijective (RiemannianGeometry.bilinFormOp B) ↔ B.Nondegenerate := by
  constructor
  · intro h
    refine ⟨(injective_bilinFormOp_iff B).1 h.1, fun v hv ↦ ?_⟩
    obtain ⟨u, hu⟩ := h.2 v
    have h0 : ⟪v, v⟫_ℝ = 0 := by
      calc
        ⟪v, v⟫_ℝ = ⟪RiemannianGeometry.bilinFormOp B u, v⟫_ℝ := by rw [hu]
        _ = B u v := RiemannianGeometry.inner_bilinFormOp B u v
        _ = 0 := hv u
    exact inner_self_eq_zero.1 h0
  · intro h
    have hinj : Function.Injective (RiemannianGeometry.bilinFormOp B) :=
      (injective_bilinFormOp_iff B).2 h.1
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- `RiemannianGeometry.bilinFormOp B` is an invertible endomorphism (`IsUnit`) if and only if `B`
is nondegenerate. -/
public theorem isUnit_bilinFormOp_iff (B : LinearMap.BilinForm ℝ V) :
    IsUnit (RiemannianGeometry.bilinFormOp B) ↔ B.Nondegenerate := by
  rw [Module.End.isUnit_iff, bijective_bilinFormOp_iff]

/-- The determinant of `RiemannianGeometry.bilinFormOp B` is nonzero if and only if `B` is
nondegenerate. -/
public theorem det_bilinFormOp_ne_zero_iff (B : LinearMap.BilinForm ℝ V) :
    LinearMap.det (RiemannianGeometry.bilinFormOp B) ≠ 0 ↔ B.Nondegenerate := by
  rw [← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det, isUnit_bilinFormOp_iff]

/-- The invertible linear equivalence `V ≃ₗ[ℝ] V` induced by a nondegenerate bilinear form on a
finite-dimensional real inner product space. -/
public def bilinFormOpEquiv (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate) : V ≃ₗ[ℝ] V :=
  LinearEquiv.ofBijective (RiemannianGeometry.bilinFormOp B) ((bijective_bilinFormOp_iff B).2 hB)

@[simp, grind =]
public theorem bilinFormOpEquiv_apply (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (u : V) :
    bilinFormOpEquiv B hB u = RiemannianGeometry.bilinFormOp B u :=
  (rfl)

/-- **Existence and uniqueness of the invertible self-adjoint representing operator.** Every
nondegenerate symmetric bilinear form `B` on a finite-dimensional real inner product space `V`
induces a unique invertible self-adjoint linear endomorphism `R : V →ₗ[ℝ] V` satisfying
`⟪R u, v⟫_ℝ = B u v` and `LinearMap.det R ≠ 0`. -/
public theorem existsUnique_isSymmetric_isUnit_det_ne_zero (B : LinearMap.BilinForm ℝ V)
    (hSymm : B.IsSymm) (hNondeg : B.Nondegenerate) :
    ∃! R : V →ₗ[ℝ] V,
      (∀ u v, ⟪R u, v⟫_ℝ = B u v) ∧ R.IsSymmetric ∧ IsUnit R ∧ LinearMap.det R ≠ 0 := by
  refine ⟨RiemannianGeometry.bilinFormOp B, ⟨RiemannianGeometry.inner_bilinFormOp B,
    (isSymmetric_bilinFormOp_iff B).2 hSymm, (isUnit_bilinFormOp_iff B).2 hNondeg,
    (det_bilinFormOp_ne_zero_iff B).2 hNondeg⟩,
    fun T hT ↦ RiemannianGeometry.eq_bilinFormOp_iff.2 hT.1⟩

end InnerProductSpace

/-! ### 5. Concrete witnesses on standard `ℝ³` -/

section StandardWitnesses

private theorem mvfderiv_standard_fst (p : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (fun q : ℝ × ℝ × ℝ ↦ q.1) p v = v.1 := by
  have h : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_fst
  simp [mvfderiv_eq_fderiv, h.fderiv, NormedSpace.fromTangentSpace_apply]

private theorem mvfderiv_standard_snd_fst (p : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (fun q : ℝ × ℝ × ℝ ↦ q.2.1) p v = v.2.1 := by
  have h : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  rw [mvfderiv_eq_fderiv, h.fderiv]
  rfl

private theorem mvfderiv_standard_snd_snd (p : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (fun q : ℝ × ℝ × ℝ ↦ q.2.2) p v = v.2.2 := by
  have h : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_snd.comp p hasFDerivAt_snd
  rw [mvfderiv_eq_fderiv, h.fderiv]
  rfl

/-- For the standard contact form `dz - x dy` on `ℝ³`, the contact Hamiltonian vector field of
the coordinate function `x` is `(0, -1, 0)`. -/
public theorem contactHamiltonianVectorField_standardContactForm_fst (p : ℝ × ℝ × ℝ) :
    standardContactForm.contactHamiltonianVectorField (fun q : ℝ × ℝ × ℝ ↦ q.1) p =
      ((0, -1, 0) : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) := by
  let X : (q : ℝ × ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q := fun _ ↦ ((0, -1, 0) : ℝ × ℝ × ℝ)
  have hX : standardContactForm.IsContactHamiltonianVectorField (fun q : ℝ × ℝ × ℝ ↦ q.1) X := by
    refine isContactHamiltonianVectorField_iff.2 fun q ↦ ⟨?_, fun v ↦ ?_⟩
    · rw [standardContactForm_apply]
      change (0 : ℝ) - q.1 * (-1) = q.1
      ring
    · rw [mextDeriv_standardContactForm_apply, reebVectorField_standardContactForm,
        mvfderiv_standard_fst, mvfderiv_standard_fst, standardReebField_fst]
      change v.1 * (-1 : ℝ) - 0 * v.2.1 = 0 * standardContactForm.1 q ![v] - v.1
      ring
  exact (congrFun
    (isContactForm_standardContactForm.isContactHamiltonianVectorField_iff_eq.1 hX) p).symm

/-- For the standard contact form `dz - x dy` on `ℝ³`, the contact Hamiltonian vector field of
the coordinate function `y` is `(1, 0, y)`. -/
public theorem contactHamiltonianVectorField_standardContactForm_snd_fst (p : ℝ × ℝ × ℝ) :
    standardContactForm.contactHamiltonianVectorField (fun q : ℝ × ℝ × ℝ ↦ q.2.1) p =
      ((1, 0, p.2.1) : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) := by
  let X : (q : ℝ × ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q :=
    fun q ↦ ((1, 0, q.2.1) : ℝ × ℝ × ℝ)
  have hX : standardContactForm.IsContactHamiltonianVectorField (fun q : ℝ × ℝ × ℝ ↦ q.2.1) X := by
    refine isContactHamiltonianVectorField_iff.2 fun q ↦ ⟨?_, fun v ↦ ?_⟩
    · rw [standardContactForm_apply]
      change q.2.1 - q.1 * 0 = q.2.1
      ring
    · rw [mextDeriv_standardContactForm_apply, reebVectorField_standardContactForm,
        mvfderiv_standard_snd_fst, mvfderiv_standard_snd_fst, standardReebField_snd_fst]
      change v.1 * 0 - 1 * v.2.1 = 0 * standardContactForm.1 q ![v] - v.2.1
      ring
  exact (congrFun
    (isContactForm_standardContactForm.isContactHamiltonianVectorField_iff_eq.1 hX) p).symm

/-- For the standard contact form `dz - x dy` on `ℝ³`, the contact Hamiltonian vector field of
the coordinate function `z` is `(x, 0, z)`. -/
public theorem contactHamiltonianVectorField_standardContactForm_snd_snd (p : ℝ × ℝ × ℝ) :
    standardContactForm.contactHamiltonianVectorField (fun q : ℝ × ℝ × ℝ ↦ q.2.2) p =
      ((p.1, 0, p.2.2) : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) := by
  let X : (q : ℝ × ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q :=
    fun q ↦ ((q.1, 0, q.2.2) : ℝ × ℝ × ℝ)
  have hX : standardContactForm.IsContactHamiltonianVectorField (fun q : ℝ × ℝ × ℝ ↦ q.2.2) X := by
    refine isContactHamiltonianVectorField_iff.2 fun q ↦ ⟨?_, fun v ↦ ?_⟩
    · rw [standardContactForm_apply]
      change q.2.2 - q.1 * 0 = q.2.2
      ring
    · rw [mextDeriv_standardContactForm_apply, reebVectorField_standardContactForm,
        mvfderiv_standard_snd_snd, mvfderiv_standard_snd_snd, standardReebField_snd_snd,
        standardContactForm_apply]
      change v.1 * 0 - q.1 * v.2.1 = 1 * (v.2.2 - q.1 * v.2.1) - v.2.2
      ring
  exact (congrFun
    (isContactForm_standardContactForm.isContactHamiltonianVectorField_iff_eq.1 hX) p).symm

/-- Positive witness for `IsReebInvariant`: the coordinate function `x` on standard `ℝ³` is
Reeb-invariant. -/
public theorem isReebInvariant_standardContactForm_fst :
    IsReebInvariant standardContactForm (fun q : ℝ × ℝ × ℝ ↦ q.1) := by
  refine ⟨fun p ↦ (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).differentiableAt.mdifferentiableAt,
    fun p ↦ ?_⟩
  rw [reebVectorField_standardContactForm, mvfderiv_standard_fst, standardReebField_fst]

/-- Positive witness for `IsReebInvariant`: the coordinate function `y` on standard `ℝ³` is
Reeb-invariant. -/
public theorem isReebInvariant_standardContactForm_snd_fst :
    IsReebInvariant standardContactForm (fun q : ℝ × ℝ × ℝ ↦ q.2.1) := by
  refine ⟨fun p ↦ (hasFDerivAt_fst.comp p hasFDerivAt_snd).differentiableAt.mdifferentiableAt,
    fun p ↦ ?_⟩
  rw [reebVectorField_standardContactForm, mvfderiv_standard_snd_fst, standardReebField_snd_fst]

/-- Negative witness for `IsReebInvariant`: the Reeb coordinate `z` on standard `ℝ³` has
`R_α(z) = 1 ≠ 0` and is not Reeb-invariant. -/
public theorem not_isReebInvariant_standardContactForm_snd_snd :
    ¬ IsReebInvariant standardContactForm (fun q : ℝ × ℝ × ℝ ↦ q.2.2) := by
  intro h
  have h0 := h.2 (0, 0, 0)
  rw [reebVectorField_standardContactForm, mvfderiv_standard_snd_snd,
    standardReebField_snd_snd] at h0
  exact one_ne_zero h0

/-- Sharpness witness for the differentiability requirement in `IsReebInvariant`: a discontinuous
indicator function depending only on `x` is not Reeb-invariant, even though it is independent of
the Reeb coordinate `z`. -/
private theorem not_isReebInvariant_standardContactForm_indicator :
    ¬ IsReebInvariant standardContactForm
      (fun q : ℝ × ℝ × ℝ ↦ if q.1 = 0 then (1 : ℝ) else 0) := by
  intro h
  have hcont : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ if q.1 = 0 then (1 : ℝ) else 0) (0, 0, 0) :=
    (h.1 (0, 0, 0)).continuousAt
  have hseq : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹, (0 : ℝ), (0 : ℝ)))
      Filter.atTop (nhds (0, 0, 0)) := by
    refine Filter.Tendsto.prodMk_nhds ?_ (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds)
    exact tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ (fun q : ℝ × ℝ × ℝ ↦ if q.1 = 0 then (1 : ℝ) else 0)
        ((n + 1 : ℝ)⁻¹, 0, 0))
      Filter.atTop (nhds 1) := by
    have hcont' : Filter.Tendsto (fun q : ℝ × ℝ × ℝ ↦ if q.1 = 0 then (1 : ℝ) else 0)
        (nhds (0, 0, 0)) (nhds 1) := by
      simpa using hcont.tendsto
    exact hcont'.comp hseq
  have hzero : Filter.Tendsto
      (fun n : ℕ ↦ (fun q : ℝ × ℝ × ℝ ↦ if q.1 = 0 then (1 : ℝ) else 0)
        ((n + 1 : ℝ)⁻¹, 0, 0))
      Filter.atTop (nhds (0 : ℝ)) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hne : ((n + 1 : ℝ)⁻¹ : ℝ) ≠ 0 := by positivity
    simp [hne]
  exact one_ne_zero (tendsto_nhds_unique hlim hzero)

/-- Nontrivial evaluation witness: on standard `ℝ³`, the transversal Poisson bracket of the
Reeb-invariant coordinates `x` and `y` is `-1`. -/
public theorem transversalPoissonBracket_standardContactForm_fst_snd_fst (p : ℝ × ℝ × ℝ) :
    transversalPoissonBracket standardContactForm
        (fun q : ℝ × ℝ × ℝ ↦ q.1) (fun q : ℝ × ℝ × ℝ ↦ q.2.1) p = -1 := by
  rw [transversalPoissonBracket_def, mextDeriv_standardContactForm_apply,
    contactHamiltonianVectorField_standardContactForm_fst,
    contactHamiltonianVectorField_standardContactForm_snd_fst]
  change (1 : ℝ) * (-1) - 0 * 0 = -1
  norm_num

/-- Equality witness on Reeb-invariant functions: on standard `ℝ³`, the transversal Poisson
bracket and Jacobi bracket coincide on the Reeb-invariant coordinate functions `x` and `y`. -/
public theorem transversalPoissonBracket_eq_jacobiBracket_standardContactForm (p : ℝ × ℝ × ℝ) :
    transversalPoissonBracket standardContactForm
        (fun q : ℝ × ℝ × ℝ ↦ q.1) (fun q : ℝ × ℝ × ℝ ↦ q.2.1) p =
      standardContactForm.jacobiBracket
        (fun q : ℝ × ℝ × ℝ ↦ q.1) (fun q : ℝ × ℝ × ℝ ↦ q.2.1) p :=
  transversalPoissonBracket_eq_jacobiBracket
    isReebInvariant_standardContactForm_fst isReebInvariant_standardContactForm_snd_fst p

/-- On standard `ℝ³`, the transversal Poisson bracket of `x` and `z` evaluates to `-x`. -/
public theorem transversalPoissonBracket_standardContactForm_fst_snd_snd (p : ℝ × ℝ × ℝ) :
    transversalPoissonBracket standardContactForm
        (fun q : ℝ × ℝ × ℝ ↦ q.1) (fun q : ℝ × ℝ × ℝ ↦ q.2.2) p = -p.1 := by
  rw [transversalPoissonBracket_def, mextDeriv_standardContactForm_apply,
    contactHamiltonianVectorField_standardContactForm_fst,
    contactHamiltonianVectorField_standardContactForm_snd_snd]
  change p.1 * (-1) - 0 * 0 = -p.1
  ring

/-- On standard `ℝ³`, the Jacobi bracket of `x` and `z` vanishes identically. -/
public theorem jacobiBracket_standardContactForm_fst_snd_snd (p : ℝ × ℝ × ℝ) :
    standardContactForm.jacobiBracket
        (fun q : ℝ × ℝ × ℝ ↦ q.1) (fun q : ℝ × ℝ × ℝ ↦ q.2.2) p = 0 := by
  rw [jacobiBracket_def, mextDeriv_standardContactForm_apply,
    contactHamiltonianVectorField_standardContactForm_fst,
    contactHamiltonianVectorField_standardContactForm_snd_snd,
    reebVectorField_standardContactForm, mvfderiv_standard_fst, mvfderiv_standard_snd_snd,
    standardReebField_fst, standardReebField_snd_snd]
  change p.1 * (-1) - 0 * 0 + p.1 * 1 - p.2.2 * 0 = 0
  ring

/-- **Separating witness between transversal Poisson and Jacobi brackets.** For the non-Reeb-
invariant coordinate `z`, `{x, z}_{α, T}(1, 0, 0) = -1 ≠ 0 = {x, z}_α(1, 0, 0)`. -/
public theorem transversalPoissonBracket_ne_jacobiBracket_standardContactForm :
    transversalPoissonBracket standardContactForm
        (fun q : ℝ × ℝ × ℝ ↦ q.1) (fun q : ℝ × ℝ × ℝ ↦ q.2.2) (1, 0, 0) ≠
      standardContactForm.jacobiBracket
        (fun q : ℝ × ℝ × ℝ ↦ q.1) (fun q : ℝ × ℝ × ℝ ↦ q.2.2) (1, 0, 0) := by
  rw [transversalPoissonBracket_standardContactForm_fst_snd_snd,
    jacobiBracket_standardContactForm_fst_snd_snd]
  norm_num

end StandardWitnesses

end PaperLib.Contact
