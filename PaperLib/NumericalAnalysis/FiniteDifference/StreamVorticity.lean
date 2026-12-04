module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Streamfunction-Vorticity Calculus and Rectangular Dirichlet Sine Eigenmodes

This module develops two-dimensional curried differential operators, the streamfunction-temperature
Jacobian advection bracket $J(\psi, \theta)$, Darcy-Boussinesq curl pressure elimination from the
first-order momentum balance to the vorticity-streamfunction Poisson equation
$-\Delta \psi = r_p\,\partial_x \theta$, impermeable rectangular boundary constancy, and
homogeneous Dirichlet Fourier sine eigenmodes and modal Poisson inversion on rectangular cavities.

## Main declarations

- `curriedPartialX`, `curriedPartialY`, `curriedDiv2D`, `curriedLaplacian2D`,
  `curriedConvectiveDeriv2D`, `curriedScalarCurl2D`: curried 2D partial differential operators
  and isotropic scaling rules.
- `streamVelU`, `streamVelV`, `streamJacobian`, `convectiveDeriv2D_streamVel_eq_streamJacobian`,
  `div2D_streamVel_eq_zero_of_comm`, `scalarCurl2D_streamVel_eq_neg_laplacian2D`,
  `darcy_curl_pressure_elimination`, `darcy_streamfunction_vorticity_poisson`,
  `streamFunction_zero_on_boundary`: streamfunction velocity representation, Jacobian bracket,
  differentiated first-order Darcy-Boussinesq pressure elimination, and impermeable rectangular
  boundary gauge.
- `sineMode2D`, `sineEigenvalue2D`, `curriedPartialXX_sineMode2D`, `curriedPartialYY_sineMode2D`,
  `neg_laplacian2D_sineMode2D`, `neg_laplacian2D_const_mul_sineMode2D_div_eigenvalue`: 2D Dirichlet
  Fourier sine eigenmodes and modal Poisson inversion.
-/

@[expose] public section

section DarcyStreamVorticity

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The
horizontal first-order partial derivative $\partial_x f(x, y)$ differentiates $x' \mapsto f(x', y)$
at $x$. -/
noncomputable def curriedPartialX (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun x' ↦ f x' y) x

/-- Function-level unfolding of `curriedPartialX`. -/
lemma curriedPartialX_def (f : ℝ → ℝ → ℝ) :
    curriedPartialX f = fun x y ↦ deriv (fun x' ↦ f x' y) x := rfl

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The
horizontal partial derivative $\partial_x f(x, y)$ evaluates via one-variable differentiation in
$x$. -/
@[grind =]
lemma curriedPartialX_apply (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedPartialX f x y = deriv (fun x' ↦ f x' y) x := rfl

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The
vertical first-order partial derivative $\partial_y f(x, y)$ differentiates $y' \mapsto f(x, y')$
at $y$. -/
noncomputable def curriedPartialY (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun y' ↦ f x y') y

/-- Function-level unfolding of `curriedPartialY`. -/
lemma curriedPartialY_def (f : ℝ → ℝ → ℝ) :
    curriedPartialY f = fun x y ↦ deriv (fun y' ↦ f x y') y := rfl

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The
vertical partial derivative $\partial_y f(x, y)$ evaluates via one-variable differentiation in
$y$. -/
@[grind =]
lemma curriedPartialY_apply (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedPartialY f x y = deriv (fun y' ↦ f x y') y := rfl

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The second
horizontal partial derivative $\partial_{xx} f(x, y) = \partial_x(\partial_x f)(x, y)$
differentiates twice in $x$. -/
noncomputable def curriedPartialXX (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun x' ↦ curriedPartialX f x' y) x

/-- Function-level unfolding of `curriedPartialXX`. -/
lemma curriedPartialXX_def (f : ℝ → ℝ → ℝ) :
    curriedPartialXX f = fun x y ↦ deriv (fun x' ↦ curriedPartialX f x' y) x := rfl

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The second
horizontal partial derivative $\partial_{xx} f(x, y)$ evaluates via one-variable differentiation
of $\partial_x f$ in $x$. -/
@[grind =]
lemma curriedPartialXX_apply (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedPartialXX f x y = deriv (fun x' ↦ curriedPartialX f x' y) x := rfl

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The second
vertical partial derivative $\partial_{yy} f(x, y) = \partial_y(\partial_y f)(x, y)$ differentiates
twice in $y$. -/
noncomputable def curriedPartialYY (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun y' ↦ curriedPartialY f x y') y

/-- Function-level unfolding of `curriedPartialYY`. -/
lemma curriedPartialYY_def (f : ℝ → ℝ → ℝ) :
    curriedPartialYY f = fun x y ↦ deriv (fun y' ↦ curriedPartialY f x y') y := rfl

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The second
vertical partial derivative $\partial_{yy} f(x, y)$ evaluates via one-variable differentiation of
$\partial_y f$ in $y$. -/
@[grind =]
lemma curriedPartialYY_apply (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedPartialYY f x y = deriv (fun y' ↦ curriedPartialY f x y') y := rfl

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The mixed
second partial derivative $\partial_{xy} f(x, y) = \partial_x(\partial_y f)(x, y)$ differentiates
first in $y$ and then in $x$. -/
noncomputable def curriedPartialXY (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun x' ↦ curriedPartialY f x' y) x

/-- Function-level unfolding of `curriedPartialXY`. -/
lemma curriedPartialXY_def (f : ℝ → ℝ → ℝ) :
    curriedPartialXY f = fun x y ↦ deriv (fun x' ↦ curriedPartialY f x' y) x := rfl

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The mixed
partial derivative $\partial_{xy} f(x, y)$ evaluates via one-variable differentiation in $x$. -/
@[grind =]
lemma curriedPartialXY_apply (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedPartialXY f x y = deriv (fun x' ↦ curriedPartialY f x' y) x := rfl

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The mixed
second partial derivative $\partial_{yx} f(x, y) = \partial_y(\partial_x f)(x, y)$ differentiates
first in $x$ and then in $y$. -/
noncomputable def curriedPartialYX (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun y' ↦ curriedPartialX f x y') y

/-- Function-level unfolding of `curriedPartialYX`. -/
lemma curriedPartialYX_def (f : ℝ → ℝ → ℝ) :
    curriedPartialYX f = fun x y ↦ deriv (fun y' ↦ curriedPartialX f x y') y := rfl

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The mixed
partial derivative $\partial_{yx} f(x, y)$ evaluates via one-variable differentiation in $y$. -/
@[grind =]
lemma curriedPartialYX_apply (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedPartialYX f x y = deriv (fun y' ↦ curriedPartialX f x y') y := rfl

/-- Let $u, v : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The
planar divergence of $(u, v)$ at $(x, y)$ is $\partial_x u(x, y) + \partial_y v(x, y)$. -/
noncomputable def curriedDiv2D (u v : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  curriedPartialX u x y + curriedPartialY v x y

/-- Function-level unfolding of `curriedDiv2D`. -/
lemma curriedDiv2D_def (u v : ℝ → ℝ → ℝ) :
    curriedDiv2D u v = fun x y ↦ curriedPartialX u x y + curriedPartialY v x y := rfl

/-- Let $u, v : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The
planar divergence evaluates to $\partial_x u(x, y) + \partial_y v(x, y)$. -/
@[grind =]
lemma curriedDiv2D_apply (u v : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedDiv2D u v x y = curriedPartialX u x y + curriedPartialY v x y := rfl

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The planar
Laplacian at $(x, y)$ is $\Delta f(x, y) = \partial_{xx} f(x, y) + \partial_{yy} f(x, y)$. -/
noncomputable def curriedLaplacian2D (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  curriedPartialXX f x y + curriedPartialYY f x y

/-- Function-level unfolding of `curriedLaplacian2D`. -/
lemma curriedLaplacian2D_def (f : ℝ → ℝ → ℝ) :
    curriedLaplacian2D f = fun x y ↦ curriedPartialXX f x y + curriedPartialYY f x y := rfl

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The planar
Laplacian evaluates to $\partial_{xx} f(x, y) + \partial_{yy} f(x, y)$. -/
@[grind =]
lemma curriedLaplacian2D_apply (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedLaplacian2D f x y = curriedPartialXX f x y + curriedPartialYY f x y := rfl

/-- Let $u, v, f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The
planar convective derivative along $(u, v)$ at $(x, y)$ is
$u(x, y)\,\partial_x f(x, y) + v(x, y)\,\partial_y f(x, y)$. -/
noncomputable def curriedConvectiveDeriv2D (u v f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  u x y * curriedPartialX f x y + v x y * curriedPartialY f x y

/-- Function-level unfolding of `curriedConvectiveDeriv2D`. -/
lemma curriedConvectiveDeriv2D_def (u v f : ℝ → ℝ → ℝ) :
    curriedConvectiveDeriv2D u v f =
      fun x y ↦ u x y * curriedPartialX f x y + v x y * curriedPartialY f x y := rfl

/-- Let $u, v, f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The
planar convective derivative evaluates to
$u(x, y)\,\partial_x f(x, y) + v(x, y)\,\partial_y f(x, y)$. -/
@[grind =]
lemma curriedConvectiveDeriv2D_apply (u v f : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedConvectiveDeriv2D u v f x y =
      u x y * curriedPartialX f x y + v x y * curriedPartialY f x y := rfl

/-- Let $u, v : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The
planar scalar curl of $(u, v)$ at $(x, y)$ is
$\mathrm{curl}_{2\mathrm{D}}(u, v)(x, y) = \partial_x v(x, y) - \partial_y u(x, y)$. -/
noncomputable def curriedScalarCurl2D (u v : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  curriedPartialX v x y - curriedPartialY u x y

/-- Function-level unfolding of `curriedScalarCurl2D`. -/
lemma curriedScalarCurl2D_def (u v : ℝ → ℝ → ℝ) :
    curriedScalarCurl2D u v = fun x y ↦ curriedPartialX v x y - curriedPartialY u x y := rfl

/-- Let $u, v : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The
planar scalar curl evaluates to $\partial_x v(x, y) - \partial_y u(x, y)$. -/
@[grind =]
lemma curriedScalarCurl2D_apply (u v : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedScalarCurl2D u v x y = curriedPartialX v x y - curriedPartialY u x y := rfl

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. Iterating the
horizontal partial derivative $\partial_x$ twice yields $\partial_{xx} f(x, y)$. -/
@[simp, grind =]
theorem curriedPartialX_curriedPartialX (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedPartialX (curriedPartialX f) x y = curriedPartialXX f x y := rfl

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. Iterating the
vertical partial derivative $\partial_y$ twice yields $\partial_{yy} f(x, y)$. -/
@[simp, grind =]
theorem curriedPartialY_curriedPartialY (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedPartialY (curriedPartialY f) x y = curriedPartialYY f x y := rfl

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. Applying
$\partial_x$ to $\partial_y f$ yields $\partial_{xy} f(x, y)$. -/
@[simp, grind =]
theorem curriedPartialX_curriedPartialY (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedPartialX (curriedPartialY f) x y = curriedPartialXY f x y := rfl

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. Applying
$\partial_y$ to $\partial_x f$ yields $\partial_{yx} f(x, y)$. -/
@[simp, grind =]
theorem curriedPartialY_curriedPartialX (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedPartialY (curriedPartialX f) x y = curriedPartialYX f x y := rfl

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $d, x, y \in \mathbb{R}$. If
$x' \mapsto f(x', y)$ has derivative $d$ at $x$, then $\partial_x f(x, y) = d$. -/
theorem curriedPartialX_eq_of_hasDerivAt {f : ℝ → ℝ → ℝ} {d x y : ℝ}
    (h : HasDerivAt (fun x' ↦ f x' y) d x) : curriedPartialX f x y = d := h.deriv

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $d, x, y \in \mathbb{R}$. If
$y' \mapsto f(x, y')$ has derivative $d$ at $y$, then $\partial_y f(x, y) = d$. -/
theorem curriedPartialY_eq_of_hasDerivAt {f : ℝ → ℝ → ℝ} {d x y : ℝ}
    (h : HasDerivAt (fun y' ↦ f x y') d y) : curriedPartialY f x y = d := h.deriv

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, $f_x, f_y : \mathbb{R} \to \mathbb{R}$, and
$f_{xx}, f_{yy}, x, y \in \mathbb{R}$. If $s \mapsto f(s, y)$ has derivative $f_x(x')$ at every
$x'$, $t \mapsto f(x, t)$ has derivative $f_y(y')$ at every $y'$, $f_x$ has derivative $f_{xx}$ at
$x$, and $f_y$ has derivative $f_{yy}$ at $y$, then $\Delta f(x, y) = f_{xx} + f_{yy}$. -/
theorem curriedLaplacian2D_eq_of_hasDerivAt {f : ℝ → ℝ → ℝ} {fx fy : ℝ → ℝ} {fxx fyy x y : ℝ}
    (hx : ∀ x', HasDerivAt (fun s ↦ f s y) (fx x') x')
    (hy : ∀ y', HasDerivAt (fun t ↦ f x t) (fy y') y')
    (hxx : HasDerivAt fx fxx x) (hyy : HasDerivAt fy fyy y) :
    curriedLaplacian2D f x y = fxx + fyy := by
  rw [curriedLaplacian2D_apply, curriedPartialXX_apply, curriedPartialYY_apply,
    funext fun x' ↦ curriedPartialX_eq_of_hasDerivAt (hx x'),
    funext fun y' ↦ curriedPartialY_eq_of_hasDerivAt (hy y'), hxx.deriv, hyy.deriv]

/-- Let $c, x, y \in \mathbb{R}$. Then the horizontal partial derivative $\partial_x$ of the
constant field $(x', y') \mapsto c$ vanishes at $(x, y)$. -/
@[simp]
theorem curriedPartialX_const (c x y : ℝ) : curriedPartialX (fun _ _ ↦ c) x y = 0 :=
  deriv_const x c

/-- Let $c, x, y \in \mathbb{R}$. Then the vertical partial derivative $\partial_y$ of the
constant field $(x', y') \mapsto c$ vanishes at $(x, y)$. -/
@[simp]
theorem curriedPartialY_const (c x y : ℝ) : curriedPartialY (fun _ _ ↦ c) x y = 0 :=
  deriv_const y c

/-- Let $c, x, y \in \mathbb{R}$. Then the second horizontal partial derivative $\partial_{xx}$
of the constant field $(x', y') \mapsto c$ vanishes at $(x, y)$. -/
@[simp]
theorem curriedPartialXX_const (c x y : ℝ) : curriedPartialXX (fun _ _ ↦ c) x y = 0 := by
  simp [curriedPartialXX_apply]

/-- Let $c, x, y \in \mathbb{R}$. Then the second vertical partial derivative $\partial_{yy}$
of the constant field $(x', y') \mapsto c$ vanishes at $(x, y)$. -/
@[simp]
theorem curriedPartialYY_const (c x y : ℝ) : curriedPartialYY (fun _ _ ↦ c) x y = 0 := by
  simp [curriedPartialYY_apply]

/-- Let $c, x, y \in \mathbb{R}$. Then the mixed partial derivative $\partial_{xy}$ of the constant
field $(x', y') \mapsto c$ vanishes at $(x, y)$. -/
@[simp]
theorem curriedPartialXY_const (c x y : ℝ) : curriedPartialXY (fun _ _ ↦ c) x y = 0 := by
  simp [curriedPartialXY_apply]

/-- Let $c, x, y \in \mathbb{R}$. Then the mixed partial derivative $\partial_{yx}$ of the constant
field $(x', y') \mapsto c$ vanishes at $(x, y)$. -/
@[simp]
theorem curriedPartialYX_const (c x y : ℝ) : curriedPartialYX (fun _ _ ↦ c) x y = 0 := by
  simp [curriedPartialYX_apply]

/-- Let $c_1, c_2, x, y \in \mathbb{R}$. Then the planar divergence of the constant pair
$((x', y') \mapsto c_1, (x', y') \mapsto c_2)$ vanishes at $(x, y)$. -/
@[simp]
theorem curriedDiv2D_const (c₁ c₂ x y : ℝ) :
    curriedDiv2D (fun _ _ ↦ c₁) (fun _ _ ↦ c₂) x y = 0 := by
  simp [curriedDiv2D_apply]

/-- Let $c, x, y \in \mathbb{R}$. Then the planar Laplacian $\Delta$ of the constant field
$(x', y') \mapsto c$ vanishes at $(x, y)$. -/
@[simp]
theorem curriedLaplacian2D_const (c x y : ℝ) : curriedLaplacian2D (fun _ _ ↦ c) x y = 0 := by
  simp [curriedLaplacian2D_apply]

/-- Let $u, v : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $c, x, y \in \mathbb{R}$. Then the
planar convective derivative along $(u, v)$ of the constant field $(x', y') \mapsto c$ vanishes at
$(x, y)$. -/
@[simp]
theorem curriedConvectiveDeriv2D_const_right (u v : ℝ → ℝ → ℝ) (c x y : ℝ) :
    curriedConvectiveDeriv2D u v (fun _ _ ↦ c) x y = 0 := by
  simp [curriedConvectiveDeriv2D_apply]

/-- Let $c_1, c_2, x, y \in \mathbb{R}$. Then the planar scalar curl of the constant pair
$((x', y') \mapsto c_1, (x', y') \mapsto c_2)$ vanishes at $(x, y)$. -/
@[simp]
theorem curriedScalarCurl2D_const (c₁ c₂ x y : ℝ) :
    curriedScalarCurl2D (fun _ _ ↦ c₁) (fun _ _ ↦ c₂) x y = 0 := by
  simp [curriedScalarCurl2D_apply]

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. Then the
horizontal partial derivative $\partial_x$ commutes with pointwise negation. -/
@[simp]
theorem curriedPartialX_neg (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedPartialX (fun x' y' ↦ -f x' y') x y = -curriedPartialX f x y := deriv.neg

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. Then the
vertical partial derivative $\partial_y$ commutes with pointwise negation. -/
@[simp]
theorem curriedPartialY_neg (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedPartialY (fun x' y' ↦ -f x' y') x y = -curriedPartialY f x y := deriv.neg

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. Then the
second horizontal partial derivative $\partial_{xx}$ commutes with pointwise negation. -/
@[simp]
theorem curriedPartialXX_neg (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedPartialXX (fun x' y' ↦ -f x' y') x y = -curriedPartialXX f x y := by
  simp [curriedPartialXX_apply]

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. Then the
second vertical partial derivative $\partial_{yy}$ commutes with pointwise negation. -/
@[simp]
theorem curriedPartialYY_neg (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedPartialYY (fun x' y' ↦ -f x' y') x y = -curriedPartialYY f x y := by
  simp [curriedPartialYY_apply]

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. Then the
mixed partial derivative $\partial_{xy}$ commutes with pointwise negation. -/
@[simp]
theorem curriedPartialXY_neg (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedPartialXY (fun x' y' ↦ -f x' y') x y = -curriedPartialXY f x y := by
  simp [curriedPartialXY_apply]

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. Then the
mixed partial derivative $\partial_{yx}$ commutes with pointwise negation. -/
@[simp]
theorem curriedPartialYX_neg (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedPartialYX (fun x' y' ↦ -f x' y') x y = -curriedPartialYX f x y := by
  simp [curriedPartialYX_apply]

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. Then the
planar Laplacian $\Delta$ commutes with pointwise negation. -/
@[simp]
theorem curriedLaplacian2D_neg (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedLaplacian2D (fun x' y' ↦ -f x' y') x y = -curriedLaplacian2D f x y := by
  simp only [curriedLaplacian2D_apply, curriedPartialXX_neg, curriedPartialYY_neg]
  ring

/-- Let $c \in \mathbb{R}$, $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, and
$(x, y) \in \mathbb{R}^2$. Then the horizontal partial derivative $\partial_x$ commutes with
constant scalar multiplication. -/
@[simp]
theorem curriedPartialX_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedPartialX (fun x' y' ↦ c * f x' y') x y = c * curriedPartialX f x y :=
  deriv_const_mul_field c

/-- Let $c \in \mathbb{R}$, $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, and
$(x, y) \in \mathbb{R}^2$. Then the vertical partial derivative $\partial_y$ commutes with
constant scalar multiplication. -/
@[simp]
theorem curriedPartialY_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedPartialY (fun x' y' ↦ c * f x' y') x y = c * curriedPartialY f x y :=
  deriv_const_mul_field c

/-- Let $c \in \mathbb{R}$, $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, and
$(x, y) \in \mathbb{R}^2$. Then the second horizontal partial derivative $\partial_{xx}$ commutes
with constant scalar multiplication. -/
@[simp]
theorem curriedPartialXX_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedPartialXX (fun x' y' ↦ c * f x' y') x y = c * curriedPartialXX f x y := by
  simp [curriedPartialXX_apply, deriv_const_mul_field]

/-- Let $c \in \mathbb{R}$, $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, and
$(x, y) \in \mathbb{R}^2$. Then the second vertical partial derivative $\partial_{yy}$ commutes
with constant scalar multiplication. -/
@[simp]
theorem curriedPartialYY_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedPartialYY (fun x' y' ↦ c * f x' y') x y = c * curriedPartialYY f x y := by
  simp [curriedPartialYY_apply, deriv_const_mul_field]

/-- Let $c \in \mathbb{R}$, $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, and
$(x, y) \in \mathbb{R}^2$. Then the mixed partial derivative $\partial_{xy}$ commutes with constant
scalar multiplication. -/
@[simp]
theorem curriedPartialXY_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedPartialXY (fun x' y' ↦ c * f x' y') x y = c * curriedPartialXY f x y := by
  simp [curriedPartialXY_apply, deriv_const_mul_field]

/-- Let $c \in \mathbb{R}$, $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, and
$(x, y) \in \mathbb{R}^2$. Then the mixed partial derivative $\partial_{yx}$ commutes with constant
scalar multiplication. -/
@[simp]
theorem curriedPartialYX_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedPartialYX (fun x' y' ↦ c * f x' y') x y = c * curriedPartialYX f x y := by
  simp [curriedPartialYX_apply, deriv_const_mul_field]

/-- Let $c \in \mathbb{R}$, $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, and
$(x, y) \in \mathbb{R}^2$. Then the planar Laplacian $\Delta f = \partial_{xx} f + \partial_{yy} f$
commutes with constant scalar multiplication. -/
@[simp]
theorem curriedLaplacian2D_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedLaplacian2D (fun x' y' ↦ c * f x' y') x y = c * curriedLaplacian2D f x y := by
  simp only [curriedLaplacian2D_apply, curriedPartialXX_const_mul, curriedPartialYY_const_mul]
  ring

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $\ell, x, y \in \mathbb{R}$. Under
isotropic coordinate scaling $(x', y') \mapsto (x' / \ell, y' / \ell)$, the horizontal partial
derivative $\partial_x$ scales by $\ell^{-1}$. -/
theorem curriedPartialX_comp_div (f : ℝ → ℝ → ℝ) (ℓ x y : ℝ) :
    curriedPartialX (fun x' y' ↦ f (x' / ℓ) (y' / ℓ)) x y =
      ℓ⁻¹ * curriedPartialX f (x / ℓ) (y / ℓ) := by
  rw [curriedPartialX_apply, curriedPartialX_apply]
  have h : (fun x' ↦ f (x' / ℓ) (y / ℓ)) = fun x' ↦ (fun z ↦ f z (y / ℓ)) (ℓ⁻¹ * x') := by
    ext x'; simp [div_eq_inv_mul]
  rw [h, deriv_comp_mul_left ℓ⁻¹ (fun z ↦ f z (y / ℓ)) x, smul_eq_mul, div_eq_inv_mul x ℓ]

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $\ell, x, y \in \mathbb{R}$. Under
isotropic coordinate scaling $(x', y') \mapsto (x' / \ell, y' / \ell)$, the vertical partial
derivative $\partial_y$ scales by $\ell^{-1}$. -/
theorem curriedPartialY_comp_div (f : ℝ → ℝ → ℝ) (ℓ x y : ℝ) :
    curriedPartialY (fun x' y' ↦ f (x' / ℓ) (y' / ℓ)) x y =
      ℓ⁻¹ * curriedPartialY f (x / ℓ) (y / ℓ) := by
  rw [curriedPartialY_apply, curriedPartialY_apply]
  have h : (fun y' ↦ f (x / ℓ) (y' / ℓ)) = fun y' ↦ (fun z ↦ f (x / ℓ) z) (ℓ⁻¹ * y') := by
    ext y'; simp [div_eq_inv_mul]
  rw [h, deriv_comp_mul_left ℓ⁻¹ (fun z ↦ f (x / ℓ) z) y, smul_eq_mul, div_eq_inv_mul y ℓ]

/-- Let $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $\ell, x, y \in \mathbb{R}$. Under
isotropic coordinate scaling $(x', y') \mapsto (x' / \ell, y' / \ell)$, the planar Laplacian
$\Delta = \partial_{xx} + \partial_{yy}$ scales by $(\ell^2)^{-1}$. -/
theorem curriedLaplacian2D_comp_div (f : ℝ → ℝ → ℝ) (ℓ x y : ℝ) :
    curriedLaplacian2D (fun x' y' ↦ f (x' / ℓ) (y' / ℓ)) x y =
      (ℓ ^ 2)⁻¹ * curriedLaplacian2D f (x / ℓ) (y / ℓ) := by
  have hxx : curriedPartialXX (fun x' y' ↦ f (x' / ℓ) (y' / ℓ)) x y =
      (ℓ ^ 2)⁻¹ * curriedPartialXX f (x / ℓ) (y / ℓ) := by
    have h1 : curriedPartialX (fun u v ↦ f (u / ℓ) (v / ℓ)) =
        fun u v ↦ ℓ⁻¹ * curriedPartialX f (u / ℓ) (v / ℓ) := by
      ext u v; exact curriedPartialX_comp_div f ℓ u v
    rw [← curriedPartialX_curriedPartialX, h1, curriedPartialX_const_mul,
      curriedPartialX_comp_div, curriedPartialX_curriedPartialX, sq, mul_inv_rev, mul_assoc]
  have hyy : curriedPartialYY (fun x' y' ↦ f (x' / ℓ) (y' / ℓ)) x y =
      (ℓ ^ 2)⁻¹ * curriedPartialYY f (x / ℓ) (y / ℓ) := by
    have h1 : curriedPartialY (fun u v ↦ f (u / ℓ) (v / ℓ)) =
        fun u v ↦ ℓ⁻¹ * curriedPartialY f (u / ℓ) (v / ℓ) := by
      ext u v; exact curriedPartialY_comp_div f ℓ u v
    rw [← curriedPartialY_curriedPartialY, h1, curriedPartialY_const_mul,
      curriedPartialY_comp_div, curriedPartialY_curriedPartialY, sq, mul_inv_rev, mul_assoc]
  rw [curriedLaplacian2D_apply, curriedLaplacian2D_apply, hxx, hyy, mul_add]

/-- Let $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ be a planar streamfunction and
$(x, y) \in \mathbb{R}^2$. The horizontal streamfunction velocity component is
$u_\psi(x, y) = \partial_y \psi(x, y)$. -/
noncomputable def streamVelU (ψ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := curriedPartialY ψ x y

/-- Function-level unfolding of `streamVelU`. -/
lemma streamVelU_def (ψ : ℝ → ℝ → ℝ) : streamVelU ψ = curriedPartialY ψ := rfl

/-- Let $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The
horizontal streamfunction velocity component evaluates to $\partial_y \psi(x, y)$. -/
@[grind =]
lemma streamVelU_apply (ψ : ℝ → ℝ → ℝ) (x y : ℝ) : streamVelU ψ x y = curriedPartialY ψ x y := rfl

/-- Let $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ be a planar streamfunction and
$(x, y) \in \mathbb{R}^2$. The vertical streamfunction velocity component is
$v_\psi(x, y) = -\partial_x \psi(x, y)$. -/
noncomputable def streamVelV (ψ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := -curriedPartialX ψ x y

/-- Function-level unfolding of `streamVelV`. -/
lemma streamVelV_def (ψ : ℝ → ℝ → ℝ) : streamVelV ψ = fun x y ↦ -curriedPartialX ψ x y := rfl

/-- Let $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The
vertical streamfunction velocity component evaluates to $-\partial_x \psi(x, y)$. -/
@[grind =]
lemma streamVelV_apply (ψ : ℝ → ℝ → ℝ) (x y : ℝ) : streamVelV ψ x y = -curriedPartialX ψ x y := rfl

/-- Let $\psi, \theta : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$.
The Jacobian advection bracket is
$J(\psi, \theta)(x, y) = \partial_y \psi(x, y)\,\partial_x \theta(x, y) -
\partial_x \psi(x, y)\,\partial_y \theta(x, y)$. -/
noncomputable def streamJacobian (ψ θ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  curriedPartialY ψ x y * curriedPartialX θ x y - curriedPartialX ψ x y * curriedPartialY θ x y

/-- Function-level unfolding of `streamJacobian`. -/
lemma streamJacobian_def (ψ θ : ℝ → ℝ → ℝ) :
    streamJacobian ψ θ = fun x y ↦
      curriedPartialY ψ x y * curriedPartialX θ x y -
        curriedPartialX ψ x y * curriedPartialY θ x y := rfl

/-- Let $\psi, \theta : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$.
The Jacobian advection bracket evaluates to $\partial_y \psi(x, y)\,\partial_x \theta(x, y) -
\partial_x \psi(x, y)\,\partial_y \theta(x, y)$. -/
@[grind =]
lemma streamJacobian_apply (ψ θ : ℝ → ℝ → ℝ) (x y : ℝ) :
    streamJacobian ψ θ x y =
      curriedPartialY ψ x y * curriedPartialX θ x y -
        curriedPartialX ψ x y * curriedPartialY θ x y := rfl

/-- Let $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $d, x, y \in \mathbb{R}$. If
$y' \mapsto \psi(x, y')$ has derivative $d$ at $y$, then $u_\psi(x, y) = d$. -/
theorem streamVelU_eq_of_hasDerivAt {ψ : ℝ → ℝ → ℝ} {d x y : ℝ}
    (h : HasDerivAt (fun y' ↦ ψ x y') d y) : streamVelU ψ x y = d := h.deriv

/-- Let $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $d, x, y \in \mathbb{R}$. If
$x' \mapsto \psi(x', y)$ has derivative $d$ at $x$, then $v_\psi(x, y) = -d$. -/
theorem streamVelV_eq_of_hasDerivAt {ψ : ℝ → ℝ → ℝ} {d x y : ℝ}
    (h : HasDerivAt (fun x' ↦ ψ x' y) d x) : streamVelV ψ x y = -d :=
  congrArg Neg.neg h.deriv

/-- Let $c, x, y \in \mathbb{R}$. Then the horizontal streamfunction velocity of the constant
streamfunction $(x', y') \mapsto c$ vanishes at $(x, y)$. -/
@[simp]
theorem streamVelU_const (c x y : ℝ) : streamVelU (fun _ _ ↦ c) x y = 0 := by
  simp [streamVelU_apply]

/-- Let $c, x, y \in \mathbb{R}$. Then the vertical streamfunction velocity of the constant
streamfunction $(x', y') \mapsto c$ vanishes at $(x, y)$. -/
@[simp]
theorem streamVelV_const (c x y : ℝ) : streamVelV (fun _ _ ↦ c) x y = 0 := by
  simp [streamVelV_apply]

/-- Let $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. Then the
horizontal streamfunction velocity commutes with pointwise negation. -/
@[simp]
theorem streamVelU_neg (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    streamVelU (fun x' y' ↦ -ψ x' y') x y = -streamVelU ψ x y := by
  simp [streamVelU_apply]

/-- Let $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. Then the
vertical streamfunction velocity commutes with pointwise negation. -/
@[simp]
theorem streamVelV_neg (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    streamVelV (fun x' y' ↦ -ψ x' y') x y = -streamVelV ψ x y := by
  simp [streamVelV_apply]

/-- Let $c \in \mathbb{R}$, $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, and
$(x, y) \in \mathbb{R}^2$. Then the horizontal streamfunction velocity commutes with constant scalar
multiplication. -/
@[simp]
theorem streamVelU_const_mul (c : ℝ) (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    streamVelU (fun x' y' ↦ c * ψ x' y') x y = c * streamVelU ψ x y := by
  simp [streamVelU_apply]

/-- Let $c \in \mathbb{R}$, $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, and
$(x, y) \in \mathbb{R}^2$. Then the vertical streamfunction velocity commutes with constant scalar
multiplication. -/
@[simp]
theorem streamVelV_const_mul (c : ℝ) (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    streamVelV (fun x' y' ↦ c * ψ x' y') x y = c * streamVelV ψ x y := by
  simp [streamVelV_apply, mul_neg]

/-- Let $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The
self-advection Jacobian bracket $J(\psi, \psi)(x, y)$ vanishes. -/
@[simp, grind =]
theorem streamJacobian_self (ψ : ℝ → ℝ → ℝ) (x y : ℝ) : streamJacobian ψ ψ x y = 0 := by
  rw [streamJacobian_apply]; ring

/-- Let $c \in \mathbb{R}$, $\theta : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, and
$(x, y) \in \mathbb{R}^2$. The Jacobian bracket $J((x', y') \mapsto c, \theta)(x, y)$ vanishes. -/
@[simp]
theorem streamJacobian_const_left (c : ℝ) (θ : ℝ → ℝ → ℝ) (x y : ℝ) :
    streamJacobian (fun _ _ ↦ c) θ x y = 0 := by
  simp [streamJacobian_apply]

/-- Let $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $c, x, y \in \mathbb{R}$. The Jacobian
bracket $J(\psi, (x', y') \mapsto c)(x, y)$ vanishes. -/
@[simp]
theorem streamJacobian_const_right (ψ : ℝ → ℝ → ℝ) (c x y : ℝ) :
    streamJacobian ψ (fun _ _ ↦ c) x y = 0 := by
  simp [streamJacobian_apply]

/-- Let $c \in \mathbb{R}$, $\psi, \theta : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, and
$(x, y) \in \mathbb{R}^2$. Constant scalar multiplication in the first argument factors out of the
Jacobian bracket $J(c\psi, \theta)(x, y) = c\,J(\psi, \theta)(x, y)$. -/
@[simp]
theorem streamJacobian_const_mul_left (c : ℝ) (ψ θ : ℝ → ℝ → ℝ) (x y : ℝ) :
    streamJacobian (fun x' y' ↦ c * ψ x' y') θ x y = c * streamJacobian ψ θ x y := by
  simp only [streamJacobian_apply, curriedPartialX_const_mul, curriedPartialY_const_mul]
  ring

/-- Let $c \in \mathbb{R}$, $\psi, \theta : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, and
$(x, y) \in \mathbb{R}^2$. Constant scalar multiplication in the second argument factors out of the
Jacobian bracket $J(\psi, c\theta)(x, y) = c\,J(\psi, \theta)(x, y)$. -/
@[simp]
theorem streamJacobian_const_mul_right (c : ℝ) (ψ θ : ℝ → ℝ → ℝ) (x y : ℝ) :
    streamJacobian ψ (fun x' y' ↦ c * θ x' y') x y = c * streamJacobian ψ θ x y := by
  simp only [streamJacobian_apply, curriedPartialX_const_mul, curriedPartialY_const_mul]
  ring

/-- Let $\psi, \theta : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$.
The convective derivative $u_\psi(x, y)\,\partial_x \theta(x, y) +
v_\psi(x, y)\,\partial_y \theta(x, y)$ along the streamfunction velocity
$(u_\psi, v_\psi) = (\partial_y \psi, -\partial_x \psi)$ equals the Jacobian advection bracket
$J(\psi, \theta)(x, y)$. -/
@[simp, grind =]
theorem convectiveDeriv2D_streamVel_eq_streamJacobian (ψ θ : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedConvectiveDeriv2D (streamVelU ψ) (streamVelV ψ) θ x y = streamJacobian ψ θ x y := by
  simp only [curriedConvectiveDeriv2D_apply, streamVelU_apply, streamVelV_apply,
    streamJacobian_apply]
  ring

/-- Let $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$ satisfy
mixed-partial symmetry $\partial_{xy} \psi(x, y) = \partial_{yx} \psi(x, y)$. Then the
streamfunction velocity $(u_\psi, v_\psi) = (\partial_y \psi, -\partial_x \psi)$ has zero planar
divergence at $(x, y)$. -/
theorem div2D_streamVel_eq_zero_of_comm (ψ : ℝ → ℝ → ℝ) (x y : ℝ)
    (hcomm : curriedPartialXY ψ x y = curriedPartialYX ψ x y) :
    curriedDiv2D (streamVelU ψ) (streamVelV ψ) x y = 0 := by
  rw [curriedDiv2D_apply, streamVelU_def, streamVelV_def, curriedPartialX_curriedPartialY,
    curriedPartialY_neg, curriedPartialY_curriedPartialX]
  exact add_neg_eq_zero.mpr hcomm

/-- Let $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The
planar scalar curl $\partial_x v_\psi(x, y) - \partial_y u_\psi(x, y)$ of the streamfunction
velocity $(u_\psi, v_\psi) = (\partial_y \psi, -\partial_x \psi)$ equals $-\Delta \psi(x, y)$. -/
@[simp, grind =]
theorem scalarCurl2D_streamVel_eq_neg_laplacian2D (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedScalarCurl2D (streamVelU ψ) (streamVelV ψ) x y = -curriedLaplacian2D ψ x y := by
  rw [curriedScalarCurl2D_apply, curriedLaplacian2D_apply, streamVelU_def, streamVelV_def,
    curriedPartialX_neg, curriedPartialX_curriedPartialX, curriedPartialY_curriedPartialY]
  ring

/-- Let $u, v, p, \theta : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $r_p, x, y \in \mathbb{R}$
satisfy the first-order planar Darcy-Boussinesq momentum balance
$u(x', y') + \partial_x p(x', y') = 0$ and $v(x', y') + \partial_y p(x', y') = r_p\,\theta(x', y')$
for all $(x', y') \in \mathbb{R}^2$. If $x' \mapsto \theta(x', y)$ and
$x' \mapsto \partial_y p(x', y)$ are differentiable at $x$ and
$\partial_{xy} p(x, y) = \partial_{yx} p(x, y)$, then differentiating the momentum equations
eliminates pressure and yields $\mathrm{curl}_{2\mathrm{D}}(u, v)(x, y) = r_p\,\partial_x \theta(x,
y)$. -/
theorem darcy_curl_pressure_elimination (u v p θ : ℝ → ℝ → ℝ) (rp x y : ℝ)
    (hu : ∀ x' y', u x' y' + curriedPartialX p x' y' = 0)
    (hv : ∀ x' y', v x' y' + curriedPartialY p x' y' = rp * θ x' y')
    (hθ : DifferentiableAt ℝ (fun x' ↦ θ x' y) x)
    (hp : DifferentiableAt ℝ (fun x' ↦ curriedPartialY p x' y) x)
    (hcomm : curriedPartialXY p x y = curriedPartialYX p x y) :
    curriedScalarCurl2D u v x y = rp * curriedPartialX θ x y := by
  have huy : curriedPartialY u x y = -curriedPartialYX p x y := by
    rw [curriedPartialY_apply, curriedPartialYX_apply]
    have huEq : (fun y' ↦ u x y') = fun y' ↦ -curriedPartialX p x y' := by
      ext y'; linarith [hu x y']
    rw [huEq]
    exact deriv.neg
  have hvx : curriedPartialX v x y = rp * curriedPartialX θ x y - curriedPartialXY p x y := by
    rw [curriedPartialX_apply, curriedPartialX_apply, curriedPartialXY_apply]
    have hvEq : (fun x' ↦ v x' y) = fun x' ↦ rp * θ x' y - curriedPartialY p x' y := by
      ext x'; linarith [hv x' y]
    rw [hvEq]
    exact ((hθ.hasDerivAt.const_mul rp).sub hp.hasDerivAt).deriv
  rw [curriedScalarCurl2D_apply]
  linarith

/-- Let $\psi, p, \theta : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $r_p, x, y \in \mathbb{R}$
satisfy the first-order streamfunction Darcy-Boussinesq momentum balance
$u_\psi(x', y') + \partial_x p(x', y') = 0$ and
$v_\psi(x', y') + \partial_y p(x', y') = r_p\,\theta(x', y')$ for all $(x', y') \in \mathbb{R}^2$,
where $u_\psi = \partial_y \psi$ and $v_\psi = -\partial_x \psi$. If $x' \mapsto \theta(x', y)$ and
$x' \mapsto \partial_y p(x', y)$ are differentiable at $x$ and
$\partial_{xy} p(x, y) = \partial_{yx} p(x, y)$, then $\psi$ satisfies the vorticity-streamfunction
Poisson equation $-\Delta \psi(x, y) = r_p\,\partial_x \theta(x, y)$. -/
theorem darcy_streamfunction_vorticity_poisson (ψ p θ : ℝ → ℝ → ℝ) (rp x y : ℝ)
    (hu : ∀ x' y', streamVelU ψ x' y' + curriedPartialX p x' y' = 0)
    (hv : ∀ x' y', streamVelV ψ x' y' + curriedPartialY p x' y' = rp * θ x' y')
    (hθ : DifferentiableAt ℝ (fun x' ↦ θ x' y) x)
    (hp : DifferentiableAt ℝ (fun x' ↦ curriedPartialY p x' y) x)
    (hcomm : curriedPartialXY p x y = curriedPartialYX p x y) :
    -curriedLaplacian2D ψ x y = rp * curriedPartialX θ x y := by
  rw [← scalarCurl2D_streamVel_eq_neg_laplacian2D]
  exact darcy_curl_pressure_elimination (streamVelU ψ) (streamVelV ψ) p θ rp x y hu hv hθ hp hcomm

/-- Let $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $x_0, y \in \mathbb{R}$. If
$y' \mapsto \psi(x_0, y')$ is differentiable on $\mathbb{R}$ and the horizontal streamfunction
velocity $u_\psi(x_0, y') = \partial_y \psi(x_0, y')$ vanishes for all $y' \in \mathbb{R}$, then
$\psi(x_0, y) = \psi(x_0, 0)$. -/
theorem eq_on_vertical_wall_of_streamVelU_eq_zero (ψ : ℝ → ℝ → ℝ) (x₀ y : ℝ)
    (hdiff : Differentiable ℝ (fun y' ↦ ψ x₀ y')) (hu : ∀ y', streamVelU ψ x₀ y' = 0) :
    ψ x₀ y = ψ x₀ 0 :=
  is_const_of_deriv_eq_zero hdiff hu y 0

/-- Let $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $x, y_0 \in \mathbb{R}$. If
$x' \mapsto \psi(x', y_0)$ is differentiable on $\mathbb{R}$ and the vertical streamfunction
velocity $v_\psi(x', y_0) = -\partial_x \psi(x', y_0)$ vanishes for all $x' \in \mathbb{R}$, then
$\psi(x, y_0) = \psi(0, y_0)$. -/
theorem eq_on_horizontal_wall_of_streamVelV_eq_zero (ψ : ℝ → ℝ → ℝ) (x y₀ : ℝ)
    (hdiff : Differentiable ℝ (fun x' ↦ ψ x' y₀)) (hv : ∀ x', streamVelV ψ x' y₀ = 0) :
    ψ x y₀ = ψ 0 y₀ :=
  is_const_of_deriv_eq_zero hdiff (fun x' ↦ neg_eq_zero.mp (hv x')) x 0

/-- Let $\psi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $L_x, L_y \ge 0$. If $\psi(0, 0) = 0$
and $\psi$ is constant along each of the four walls of $[0, L_x] \times [0, L_y]$, then
$\psi(x, y) = 0$ at every boundary point $(x, y)$ of $[0, L_x] \times [0, L_y]$. -/
theorem streamFunction_zero_on_boundary (ψ : ℝ → ℝ → ℝ) (Lx Ly : ℝ) (h00 : ψ 0 0 = 0)
    (hleft : ∀ y ∈ Set.Icc 0 Ly, ψ 0 y = ψ 0 0) (hbot : ∀ x ∈ Set.Icc 0 Lx, ψ x 0 = ψ 0 0)
    (hright : ∀ y ∈ Set.Icc 0 Ly, ψ Lx y = ψ Lx 0) (htop : ∀ x ∈ Set.Icc 0 Lx, ψ x Ly = ψ 0 Ly)
    (hLx : (0 : ℝ) ≤ Lx) (hLy : (0 : ℝ) ≤ Ly)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 Lx) (hy : y ∈ Set.Icc 0 Ly)
    (hbdry : x = 0 ∨ y = 0 ∨ x = Lx ∨ y = Ly) : ψ x y = 0 := by
  have hLxMem : Lx ∈ Set.Icc 0 Lx := ⟨hLx, le_rfl⟩
  have hLyMem : Ly ∈ Set.Icc 0 Ly := ⟨hLy, le_rfl⟩
  rcases hbdry with rfl | rfl | hEqX | hEqY
  · exact (hleft y hy).trans h00
  · exact (hbot x hx).trans h00
  · rw [hEqX, hright y hy, hbot Lx hLxMem, h00]
  · rw [hEqY, htop x hx, hleft Ly hLyMem, h00]

end DarcyStreamVorticity

section SineEigenmodes

/-- Let $L_x, L_y, x, y \in \mathbb{R}$ and $m, n \in \mathbb{N}$. The planar Fourier sine mode is
$\Phi_{m,n}(x, y) = \sin(m \pi x / L_x)\,\sin(n \pi y / L_y)$. -/
noncomputable def sineMode2D (Lx Ly : ℝ) (m n : ℕ) (x y : ℝ) : ℝ :=
  Real.sin (m * Real.pi * x / Lx) * Real.sin (n * Real.pi * y / Ly)

/-- Function-level unfolding of `sineMode2D`. -/
lemma sineMode2D_def (Lx Ly : ℝ) (m n : ℕ) :
    sineMode2D Lx Ly m n =
      fun x y ↦ Real.sin (m * Real.pi * x / Lx) * Real.sin (n * Real.pi * y / Ly) := rfl

/-- Let $L_x, L_y, x, y \in \mathbb{R}$ and $m, n \in \mathbb{N}$. The planar Fourier sine mode
evaluates to $\sin(m \pi x / L_x)\,\sin(n \pi y / L_y)$. -/
@[grind =]
lemma sineMode2D_apply (Lx Ly : ℝ) (m n : ℕ) (x y : ℝ) :
    sineMode2D Lx Ly m n x y = Real.sin (m * Real.pi * x / Lx) * Real.sin (n * Real.pi * y / Ly) :=
  rfl

/-- Let $L_x, L_y \in \mathbb{R}$ and $m, n \in \mathbb{N}$. The Dirichlet Laplacian eigenvalue of
the $(m, n)$-th sine mode on $[0, L_x] \times [0, L_y]$ is
$\lambda_{m,n}(L_x, L_y) = (m \pi / L_x)^2 + (n \pi / L_y)^2$. -/
noncomputable def sineEigenvalue2D (Lx Ly : ℝ) (m n : ℕ) : ℝ :=
  (m * Real.pi / Lx) ^ 2 + (n * Real.pi / Ly) ^ 2

/-- Let $L_x, L_y \in \mathbb{R}$ and $m, n \in \mathbb{N}$. The Dirichlet Laplacian eigenvalue
evaluates to $(m \pi / L_x)^2 + (n \pi / L_y)^2$. -/
@[grind =]
lemma sineEigenvalue2D_apply (Lx Ly : ℝ) (m n : ℕ) :
    sineEigenvalue2D Lx Ly m n = (m * Real.pi / Lx) ^ 2 + (n * Real.pi / Ly) ^ 2 := rfl

/-- Let $L_x, L_y, y \in \mathbb{R}$ and $m, n \in \mathbb{N}$. The planar Fourier sine mode
$\Phi_{m,n}(x, y) = \sin(m \pi x / L_x)\,\sin(n \pi y / L_y)$ vanishes along the left wall
$x = 0$. -/
@[simp, grind =]
theorem sineMode2D_zero_left (Lx Ly : ℝ) (m n : ℕ) (y : ℝ) :
    sineMode2D Lx Ly m n 0 y = 0 := by simp [sineMode2D_apply]

/-- Let $L_x, L_y, y \in \mathbb{R}$ with $L_x \neq 0$ and let $m, n \in \mathbb{N}$. The planar
Fourier sine mode $\Phi_{m,n}(x, y) = \sin(m \pi x / L_x)\,\sin(n \pi y / L_y)$ vanishes along the
right wall $x = L_x$. -/
@[simp, grind =]
theorem sineMode2D_Lx_left {Lx : ℝ} (hLx : Lx ≠ 0) (Ly : ℝ) (m n : ℕ) (y : ℝ) :
    sineMode2D Lx Ly m n Lx y = 0 := by
  rw [sineMode2D_apply, mul_div_assoc, div_self hLx, mul_one, Real.sin_nat_mul_pi, zero_mul]

/-- Let $L_x, L_y, x \in \mathbb{R}$ and $m, n \in \mathbb{N}$. The planar Fourier sine mode
$\Phi_{m,n}(x, y) = \sin(m \pi x / L_x)\,\sin(n \pi y / L_y)$ vanishes along the bottom wall
$y = 0$. -/
@[simp, grind =]
theorem sineMode2D_zero_right (Lx Ly : ℝ) (m n : ℕ) (x : ℝ) :
    sineMode2D Lx Ly m n x 0 = 0 := by simp [sineMode2D_apply]

/-- Let $L_x, L_y, x \in \mathbb{R}$ with $L_y \neq 0$ and let $m, n \in \mathbb{N}$. The planar
Fourier sine mode $\Phi_{m,n}(x, y) = \sin(m \pi x / L_x)\,\sin(n \pi y / L_y)$ vanishes along the
top wall $y = L_y$. -/
@[simp, grind =]
theorem sineMode2D_Ly_right (Lx : ℝ) {Ly : ℝ} (hLy : Ly ≠ 0) (m n : ℕ) (x : ℝ) :
    sineMode2D Lx Ly m n x Ly = 0 := by
  rw [sineMode2D_apply, mul_div_assoc (↑n * Real.pi), div_self hLy, mul_one,
    Real.sin_nat_mul_pi, mul_zero]

/-- Let $L_x, L_y \in \mathbb{R}$ and $n \in \mathbb{N}$. At horizontal wavenumber $m = 0$, the
Dirichlet Laplacian eigenvalue reduces to $(n \pi / L_y)^2$. -/
@[simp, grind =]
theorem sineEigenvalue2D_zero_left (Lx Ly : ℝ) (n : ℕ) :
    sineEigenvalue2D Lx Ly 0 n = (n * Real.pi / Ly) ^ 2 := by
  simp [sineEigenvalue2D_apply]

/-- Let $L_x, L_y \in \mathbb{R}$ and $m \in \mathbb{N}$. At vertical wavenumber $n = 0$, the
Dirichlet Laplacian eigenvalue reduces to $(m \pi / L_x)^2$. -/
@[simp, grind =]
theorem sineEigenvalue2D_zero_right (Lx Ly : ℝ) (m : ℕ) :
    sineEigenvalue2D Lx Ly m 0 = (m * Real.pi / Lx) ^ 2 := by
  simp [sineEigenvalue2D_apply]

/-- Let $L_x > 0$ and $L_y > 0$, and let $m, n \in \mathbb{N}$ satisfy $1 \le m$ or $1 \le n$.
Then the Dirichlet Laplacian eigenvalue
$\lambda_{m,n}(L_x, L_y) = (m \pi / L_x)^2 + (n \pi / L_y)^2$ is strictly positive. -/
theorem sineEigenvalue2D_pos {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) {m n : ℕ}
    (hmn : 1 ≤ m ∨ 1 ≤ n) : 0 < sineEigenvalue2D Lx Ly m n := by
  rw [sineEigenvalue2D_apply]
  rcases hmn with hm | hn
  · have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (div_pos (mul_pos hmPos Real.pi_pos) hLx))
      (sq_nonneg _)
  · have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_pos (div_pos (mul_pos hnPos Real.pi_pos) hLy))

private lemma deriv_deriv_sin_mul_const (m : ℕ) (L c z : ℝ) :
    deriv (fun t ↦ deriv (fun s ↦ Real.sin (m * Real.pi * s / L) * c) t) z =
      -((m * Real.pi / L) ^ 2 * (Real.sin (m * Real.pi * z / L) * c)) := by
  have h1 : ∀ t, deriv (fun s ↦ Real.sin (m * Real.pi * s / L) * c) t =
      ((m * Real.pi / L) * Real.cos (m * Real.pi * t / L)) * c := fun t ↦
    ((((hasDerivAt_const_mul (m * Real.pi)).div_const L).sin.mul_const c).deriv).trans (by ring)
  rw [funext h1]
  exact (((((hasDerivAt_const_mul (m * Real.pi)).div_const L).cos.const_mul
    (m * Real.pi / L)).mul_const c).deriv).trans (by ring)

/-- Let $L_x, L_y, x, y \in \mathbb{R}$ and $m, n \in \mathbb{N}$. The second horizontal partial
derivative $\partial_{xx}$ of the Fourier sine mode
$\Phi_{m,n}(x', y') = \sin(m \pi x' / L_x)\,\sin(n \pi y' / L_y)$ at $(x, y)$ equals
$-(m \pi / L_x)^2\,\Phi_{m,n}(x, y)$. -/
@[simp, grind =]
theorem curriedPartialXX_sineMode2D (Lx Ly : ℝ) (m n : ℕ) (x y : ℝ) :
    curriedPartialXX (sineMode2D Lx Ly m n) x y =
      -((m * Real.pi / Lx) ^ 2 * sineMode2D Lx Ly m n x y) := by
  rw [curriedPartialXX_apply, funext fun x' ↦ curriedPartialX_apply _ x' y, sineMode2D_apply]
  exact deriv_deriv_sin_mul_const m Lx (Real.sin (n * Real.pi * y / Ly)) x

/-- Let $L_x, L_y, x, y \in \mathbb{R}$ and $m, n \in \mathbb{N}$. The second vertical partial
derivative $\partial_{yy}$ of the Fourier sine mode
$\Phi_{m,n}(x', y') = \sin(m \pi x' / L_x)\,\sin(n \pi y' / L_y)$ at $(x, y)$ equals
$-(n \pi / L_y)^2\,\Phi_{m,n}(x, y)$. -/
@[simp, grind =]
theorem curriedPartialYY_sineMode2D (Lx Ly : ℝ) (m n : ℕ) (x y : ℝ) :
    curriedPartialYY (sineMode2D Lx Ly m n) x y =
      -((n * Real.pi / Ly) ^ 2 * sineMode2D Lx Ly m n x y) := by
  have hswap : ∀ y', sineMode2D Lx Ly m n x y' =
      Real.sin (n * Real.pi * y' / Ly) * Real.sin (m * Real.pi * x / Lx) := fun _ ↦ mul_comm _ _
  rw [curriedPartialYY_apply, funext fun y' ↦ (curriedPartialY_apply _ x y').trans
    (congrArg (fun g ↦ deriv g y') (funext hswap)), hswap y]
  exact deriv_deriv_sin_mul_const n Ly (Real.sin (m * Real.pi * x / Lx)) y

/-- Let $L_x, L_y, x, y \in \mathbb{R}$ and $m, n \in \mathbb{N}$. The planar Laplacian
$\Delta \Phi_{m,n}(x, y)$ of the Fourier sine mode
$\Phi_{m,n}(x', y') = \sin(m \pi x' / L_x)\,\sin(n \pi y' / L_y)$ equals
$-(\lambda_{m,n}(L_x, L_y)\,\Phi_{m,n}(x, y))$, where
$\lambda_{m,n}(L_x, L_y) = (m \pi / L_x)^2 + (n \pi / L_y)^2$. -/
@[simp, grind =]
theorem curriedLaplacian2D_sineMode2D (Lx Ly : ℝ) (m n : ℕ) (x y : ℝ) :
    curriedLaplacian2D (sineMode2D Lx Ly m n) x y =
      -(sineEigenvalue2D Lx Ly m n * sineMode2D Lx Ly m n x y) := by
  rw [curriedLaplacian2D_apply, sineEigenvalue2D_apply, curriedPartialXX_sineMode2D,
    curriedPartialYY_sineMode2D]
  ring

/-- Let $L_x, L_y, x, y \in \mathbb{R}$ and $m, n \in \mathbb{N}$. The negative planar Laplacian
$-\Delta \Phi_{m,n}(x, y)$ of the Fourier sine mode
$\Phi_{m,n}(x', y') = \sin(m \pi x' / L_x)\,\sin(n \pi y' / L_y)$ equals
$\lambda_{m,n}(L_x, L_y)\,\Phi_{m,n}(x, y)$, where
$\lambda_{m,n}(L_x, L_y) = (m \pi / L_x)^2 + (n \pi / L_y)^2$. -/
theorem neg_laplacian2D_sineMode2D (Lx Ly : ℝ) (m n : ℕ) (x y : ℝ) :
    -curriedLaplacian2D (sineMode2D Lx Ly m n) x y =
      sineEigenvalue2D Lx Ly m n * sineMode2D Lx Ly m n x y := by
  simp

/-- Let $L_x, L_y, c, x, y \in \mathbb{R}$ and $m, n \in \mathbb{N}$ satisfy
$\lambda_{m,n}(L_x, L_y) = (m \pi / L_x)^2 + (n \pi / L_y)^2 \neq 0$. The negative planar
Laplacian of the rescaled Fourier sine mode $(c / \lambda_{m,n}(L_x, L_y))\,\Phi_{m,n}$ evaluated
at $(x, y)$ equals $c\,\Phi_{m,n}(x, y)$. -/
theorem neg_laplacian2D_const_mul_sineMode2D_div_eigenvalue (Lx Ly c : ℝ) (m n : ℕ)
    (heig : sineEigenvalue2D Lx Ly m n ≠ 0) (x y : ℝ) :
    -curriedLaplacian2D
        (fun x' y' ↦ (c / sineEigenvalue2D Lx Ly m n) * sineMode2D Lx Ly m n x' y') x y =
      c * sineMode2D Lx Ly m n x y := by
  rw [curriedLaplacian2D_const_mul, ← mul_neg, neg_laplacian2D_sineMode2D, ← mul_assoc,
    div_mul_cancel₀ c heig]

end SineEigenmodes
