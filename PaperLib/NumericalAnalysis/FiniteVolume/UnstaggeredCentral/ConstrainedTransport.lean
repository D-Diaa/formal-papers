module

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs

/-!
# Constrained Transport Divergence Cleaning for Unstaggered Central Schemes

Reusable finite-volume theory for the two-dimensional unstaggered central constrained
transport method (CTM) on uniform Cartesian grids indexed by `ℤ × ℤ`:

1. **Centered 2D discrete divergence and four-cell averages** (`\label{def:uc-ctm-operators}`):
   `centralDiv2D` linked to 1D `centralDiff` (`centralDiv2D_eq_centralDiff`), linearity and
   constant-vanishing laws (`centralDiv2D_zero`, `centralDiv2D_const`, `centralDiv2D_add`,
   `centralDiv2D_smul`), bilinear four-cell main-to-staggered and staggered-to-main averaging
   operators `cellAvgToStag` and `stagAvgToMain` over arbitrary real modules
   `[AddCommGroup E] [Module ℝ E]`, and exact commutation with `centralDiv2D`
   (`centralDiv2D_cellAvgToStag`, `centralDiv2D_stagAvgToMain`).
2. **Induction potential and two-stage CTM updates** (`\label{def:uc-ctm-operators}`):
   out-of-plane electric potential `inductionOmega`, midpoint staggered potential
   `ctmStagMidpointOmega`, staggered updates `ctmStagUpdateX` / `ctmStagUpdateY`, main-grid updates
   `ctmMainUpdateX` / `ctmMainUpdateY`, single step `ctmMainStep`, multi-step iteration
   `ctmIterate`, and constant-state preservation (`ctmMainUpdateX_const`, `ctmMainUpdateY_const`).
3. **Exact discrete divergence preservation** (`\label{thm:uc-ctm-divergence-free}`):
   `centralDiv2D_ctmStagUpdate` (four-cell average identity for arbitrary `Ωhalf`),
   `centralDiv2D_ctmStagUpdate_eq_zero`, `centralDiv2D_ctmMainUpdate` (nine-point average
   identity), `centralDiv2D_ctmMainUpdate_eq_zero`, and inductive `k`-step persistence under any
   sequence of midpoint potentials (`centralDiv2D_ctmStep_iterate`).
4. **Positive and negative witnesses** (`\label{prop:uc-ctm-witnesses}`): concrete nonzero
   electric potential preserving `centralDiv2D = 0` versus a sign-flipped induction update
   violating `centralDiv2D = 0`.

## Main declarations

- `PaperLib.NumericalAnalysis.FiniteVolume`: `centralDiv2D`, `centralDiv2D_def`,
  `centralDiv2D_eq_centralDiff`, `centralDiv2D_zero`, `centralDiv2D_const`, `centralDiv2D_add`,
  `centralDiv2D_sub`, `centralDiv2D_smul`, `cellAvgToStag`, `cellAvgToStag_def`,
  `cellAvgToStag_zero`, `cellAvgToStag_const`, `cellAvgToStag_add`, `cellAvgToStag_sub`,
  `cellAvgToStag_smul`, `stagAvgToMain`, `stagAvgToMain_def`, `stagAvgToMain_zero`,
  `stagAvgToMain_const`, `stagAvgToMain_add`, `stagAvgToMain_sub`, `stagAvgToMain_smul`,
  `centralDiv2D_cellAvgToStag`, `centralDiv2D_stagAvgToMain`, `inductionOmega`,
  `inductionOmega_def`, `inductionOmega_zero_vel`, `inductionOmega_zero_mag`,
  `inductionOmega_self`, `ctmStagMidpointOmega`, `ctmStagMidpointOmega_def`,
  `ctmStagMidpointOmega_zero`, `ctmStagMidpointOmega_const`, `ctmStagUpdateX`,
  `ctmStagUpdateX_def`, `ctmStagUpdateX_zero_dt`, `ctmStagUpdateX_const`, `ctmStagUpdateY`,
  `ctmStagUpdateY_def`, `ctmStagUpdateY_zero_dt`, `ctmStagUpdateY_const`, `ctmMainUpdateX`,
  `ctmMainUpdateX_def`, `ctmMainUpdateX_zero_dt`, `ctmMainUpdateX_const`, `ctmMainUpdateY`,
  `ctmMainUpdateY_def`, `ctmMainUpdateY_zero_dt`, `ctmMainUpdateY_const`, `ctmMainStep`,
  `ctmMainStep_def`, `ctmMainStep_fst`, `ctmMainStep_snd`, `ctmIterate`, `ctmIterate_zero`,
  `ctmIterate_succ`, `centralDiv2D_ctmStagUpdate`, `centralDiv2D_ctmStagUpdate_eq_zero`,
  `centralDiv2D_ctmMainUpdate`, `centralDiv2D_ctmMainUpdate_eq_zero`,
  `centralDiv2D_ctmStep_iterate`, `centralDiv2D_seq_eq_zero_of_ctmMainUpdate`.

## References

- R. Touma, *Unstaggered central schemes with constrained transport treatment for ideal and
  shallow water magnetohydrodynamics*, Appl. Numer. Math. (2010),
  DOI: `10.1016/j.apnum.2010.02.006`.
- G. Tóth, *The $\nabla \cdot \mathbf{B} = 0$ Constraint in Shock-Capturing Magnetohydrodynamics
  Codes*, J. Comput. Phys. (2000), DOI: `10.1006/jcph.2000.6519`.
- G.-S. Jiang and E. Tadmor, *Nonoscillatory Central Schemes for Multidimensional Hyperbolic
  Conservation Laws*, SIAM J. Sci. Comput. (1998), DOI: `10.1137/s106482759631041x`.
- R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge Univ. Press (2002),
  DOI: `10.1017/cbo9780511791253`.
- R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations:
  Steady-State and Time-Dependent Problems*, SIAM (2007), DOI: `10.1137/1.9780898717839`.
-/

public section

noncomputable section

namespace PaperLib.NumericalAnalysis.FiniteVolume

open _root_.NumericalAnalysis.FiniteVolume

/-! ### 1. Centered 2D Discrete Divergence -/

section DiscreteDivergence2D

/-- Centered 2D finite-volume discrete divergence
$\frac{B_x(i + 1, j) - B_x(i - 1, j)}{2\,\Delta x} +
\frac{B_y(i, j + 1) - B_y(i, j - 1)}{2\,\Delta y}$ at cell index `(i, j)` for uniform mesh
widths `(dx, dy)`. -/
def centralDiv2D (dx dy : ℝ) (Bx By : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  (Bx (i + 1) j - Bx (i - 1) j) / (2 * dx) + (By i (j + 1) - By i (j - 1)) / (2 * dy)

/-- Definitional unfolding of `centralDiv2D`. -/
theorem centralDiv2D_def (dx dy : ℝ) (Bx By : ℤ → ℤ → ℝ) (i j : ℤ) :
    centralDiv2D dx dy Bx By i j =
      (Bx (i + 1) j - Bx (i - 1) j) / (2 * dx) + (By i (j + 1) - By i (j - 1)) / (2 * dy) := by
  rfl

/-- Decomposition of `centralDiv2D` into 1D `centralDiff` operators along the `x`- and
`y`-axes. -/
theorem centralDiv2D_eq_centralDiff (dx dy : ℝ) (Bx By : ℤ → ℤ → ℝ) (i j : ℤ) :
    centralDiv2D dx dy Bx By i j =
      centralDiff dx (fun p ↦ Bx p j) i + centralDiff dy (By i) j := by
  rw [centralDiv2D_def, centralDiff_def, centralDiff_def, smul_eq_mul, smul_eq_mul,
    div_eq_inv_mul, div_eq_inv_mul]

/-- Centered 2D discrete divergence of the zero magnetic field vanishes. -/
@[simp, grind =] theorem centralDiv2D_zero (dx dy : ℝ) (i j : ℤ) :
    centralDiv2D dx dy 0 0 i j = 0 := by rw [centralDiv2D_def]; simp

/-- Centered 2D discrete divergence of spatially constant magnetic components vanishes. -/
@[simp] theorem centralDiv2D_const (dx dy c₁ c₂ : ℝ) (i j : ℤ) :
    centralDiv2D dx dy (fun _ _ ↦ c₁) (fun _ _ ↦ c₂) i j = 0 := by rw [centralDiv2D_def]; simp

/-- Additivity of `centralDiv2D` in the magnetic field components. -/
theorem centralDiv2D_add (dx dy : ℝ) (Bx₁ Bx₂ By₁ By₂ : ℤ → ℤ → ℝ) (i j : ℤ) :
    centralDiv2D dx dy (fun p q ↦ Bx₁ p q + Bx₂ p q) (fun p q ↦ By₁ p q + By₂ p q) i j =
      centralDiv2D dx dy Bx₁ By₁ i j + centralDiv2D dx dy Bx₂ By₂ i j := by
  rw [centralDiv2D_def, centralDiv2D_def, centralDiv2D_def]; ring

/-- Subtraction linearity of `centralDiv2D` in the magnetic field components. -/
theorem centralDiv2D_sub (dx dy : ℝ) (Bx₁ Bx₂ By₁ By₂ : ℤ → ℤ → ℝ) (i j : ℤ) :
    centralDiv2D dx dy (fun p q ↦ Bx₁ p q - Bx₂ p q) (fun p q ↦ By₁ p q - By₂ p q) i j =
      centralDiv2D dx dy Bx₁ By₁ i j - centralDiv2D dx dy Bx₂ By₂ i j := by
  rw [centralDiv2D_def, centralDiv2D_def, centralDiv2D_def]; ring

/-- Scalar homogeneity of `centralDiv2D` in the magnetic field components. -/
theorem centralDiv2D_smul (dx dy c : ℝ) (Bx By : ℤ → ℤ → ℝ) (i j : ℤ) :
    centralDiv2D dx dy (fun p q ↦ c * Bx p q) (fun p q ↦ c * By p q) i j =
      c * centralDiv2D dx dy Bx By i j := by
  rw [centralDiv2D_def, centralDiv2D_def]; ring

end DiscreteDivergence2D

/-! ### 2. Four-Cell Main/Staggered Averaging and Divergence Commutation -/

section GridAveraging

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Four-cell average from main cell centers `(i, j)`, `(i + 1, j)`, `(i, j + 1)`, `(i + 1, j + 1)`
to the dual staggered cell center `(i + 1/2, j + 1/2)`. -/
def cellAvgToStag (f : ℤ → ℤ → E) (i j : ℤ) : E :=
  (1 / 4 : ℝ) • (f i j + f (i + 1) j + f i (j + 1) + f (i + 1) (j + 1))

/-- Definitional unfolding of `cellAvgToStag`. -/
theorem cellAvgToStag_def (f : ℤ → ℤ → E) (i j : ℤ) :
    cellAvgToStag f i j =
      (1 / 4 : ℝ) • (f i j + f (i + 1) j + f i (j + 1) + f (i + 1) (j + 1)) := by rfl

/-- Four-cell main-to-staggered average of the zero field vanishes. -/
@[simp, grind =] theorem cellAvgToStag_zero (i j : ℤ) :
    cellAvgToStag (0 : ℤ → ℤ → E) i j = 0 := by simp [cellAvgToStag_def]

/-- Four-cell main-to-staggered average preserves spatially constant fields. -/
@[simp] theorem cellAvgToStag_const (c : E) (i j : ℤ) :
    cellAvgToStag (fun _ _ ↦ c) i j = c := by
  simp only [cellAvgToStag_def, smul_add]; rw [← add_smul, ← add_smul, ← add_smul]; norm_num

/-- Additivity of `cellAvgToStag`. -/
theorem cellAvgToStag_add (f₁ f₂ : ℤ → ℤ → E) (i j : ℤ) :
    cellAvgToStag (fun p q ↦ f₁ p q + f₂ p q) i j =
      cellAvgToStag f₁ i j + cellAvgToStag f₂ i j := by
  simp only [cellAvgToStag_def, smul_add]; abel

/-- Subtraction linearity of `cellAvgToStag`. -/
theorem cellAvgToStag_sub (f₁ f₂ : ℤ → ℤ → E) (i j : ℤ) :
    cellAvgToStag (fun p q ↦ f₁ p q - f₂ p q) i j =
      cellAvgToStag f₁ i j - cellAvgToStag f₂ i j := by
  simp only [cellAvgToStag_def, smul_sub, smul_add]; abel

/-- Scalar homogeneity of `cellAvgToStag`. -/
theorem cellAvgToStag_smul (c : ℝ) (f : ℤ → ℤ → E) (i j : ℤ) :
    cellAvgToStag (fun p q ↦ c • f p q) i j = c • cellAvgToStag f i j := by
  simp only [cellAvgToStag_def, ← smul_add, smul_comm _ c]

/-- Four-cell average from dual staggered cell centers `(i + 1/2, j + 1/2)`, `(i - 1/2, j + 1/2)`,
`(i + 1/2, j - 1/2)`, `(i - 1/2, j - 1/2)` back to the main cell center `(i, j)`. -/
def stagAvgToMain (g : ℤ → ℤ → E) (i j : ℤ) : E :=
  (1 / 4 : ℝ) • (g i j + g (i - 1) j + g i (j - 1) + g (i - 1) (j - 1))

/-- Definitional unfolding of `stagAvgToMain`. -/
theorem stagAvgToMain_def (g : ℤ → ℤ → E) (i j : ℤ) :
    stagAvgToMain g i j =
      (1 / 4 : ℝ) • (g i j + g (i - 1) j + g i (j - 1) + g (i - 1) (j - 1)) := by rfl

/-- Four-cell staggered-to-main average of the zero field vanishes. -/
@[simp, grind =] theorem stagAvgToMain_zero (i j : ℤ) :
    stagAvgToMain (0 : ℤ → ℤ → E) i j = 0 := by simp [stagAvgToMain_def]

/-- Four-cell staggered-to-main average preserves spatially constant fields. -/
@[simp] theorem stagAvgToMain_const (c : E) (i j : ℤ) :
    stagAvgToMain (fun _ _ ↦ c) i j = c := by
  simp only [stagAvgToMain_def, smul_add]; rw [← add_smul, ← add_smul, ← add_smul]; norm_num

/-- Additivity of `stagAvgToMain`. -/
theorem stagAvgToMain_add (g₁ g₂ : ℤ → ℤ → E) (i j : ℤ) :
    stagAvgToMain (fun p q ↦ g₁ p q + g₂ p q) i j =
      stagAvgToMain g₁ i j + stagAvgToMain g₂ i j := by
  simp only [stagAvgToMain_def, smul_add]; abel

/-- Subtraction linearity of `stagAvgToMain`. -/
theorem stagAvgToMain_sub (g₁ g₂ : ℤ → ℤ → E) (i j : ℤ) :
    stagAvgToMain (fun p q ↦ g₁ p q - g₂ p q) i j =
      stagAvgToMain g₁ i j - stagAvgToMain g₂ i j := by
  simp only [stagAvgToMain_def, smul_sub, smul_add]; abel

/-- Scalar homogeneity of `stagAvgToMain`. -/
theorem stagAvgToMain_smul (c : ℝ) (g : ℤ → ℤ → E) (i j : ℤ) :
    stagAvgToMain (fun p q ↦ c • g p q) i j = c • stagAvgToMain g i j := by
  simp only [stagAvgToMain_def, ← smul_add, smul_comm _ c]

end GridAveraging

/-- Commutation of `centralDiv2D` with `cellAvgToStag`: the discrete divergence on the dual
staggered grid equals the four-cell average of the main-grid discrete divergence. -/
theorem centralDiv2D_cellAvgToStag (dx dy : ℝ) (Bx By : ℤ → ℤ → ℝ) (i j : ℤ) :
    centralDiv2D dx dy (cellAvgToStag Bx) (cellAvgToStag By) i j =
      cellAvgToStag (centralDiv2D dx dy Bx By) i j := by
  simp only [centralDiv2D_def, cellAvgToStag_def, smul_eq_mul, add_sub_cancel_right,
    sub_add_cancel]
  ring

/-- Commutation of `centralDiv2D` with `stagAvgToMain`: the discrete divergence on the main grid
equals the four-cell average of the staggered-grid discrete divergence. -/
theorem centralDiv2D_stagAvgToMain (dx dy : ℝ) (Bx By : ℤ → ℤ → ℝ) (i j : ℤ) :
    centralDiv2D dx dy (stagAvgToMain Bx) (stagAvgToMain By) i j =
      stagAvgToMain (centralDiv2D dx dy Bx By) i j := by
  simp only [centralDiv2D_def, stagAvgToMain_def, smul_eq_mul, add_sub_cancel_right,
    sub_add_cancel]
  ring

/-! ### 3. Induction Potential and Constrained Transport Updates -/

section CTMOperators

/-- Out-of-plane ideal MHD electric potential $\Omega = (-\mathbf{u} \times \mathbf{B})_z =
-u_x B_y + u_y B_x$. -/
def inductionOmega (ux uy Bx By : ℝ) : ℝ := -ux * By + uy * Bx

/-- Definitional unfolding of `inductionOmega`. -/
theorem inductionOmega_def (ux uy Bx By : ℝ) :
    inductionOmega ux uy Bx By = -ux * By + uy * Bx := by rfl

/-- Vanishing of `inductionOmega` at zero velocity. -/
@[simp, grind =] theorem inductionOmega_zero_vel (Bx By : ℝ) :
    inductionOmega 0 0 Bx By = 0 := by rw [inductionOmega_def]; ring

/-- Vanishing of `inductionOmega` at zero magnetic field. -/
@[simp, grind =] theorem inductionOmega_zero_mag (ux uy : ℝ) :
    inductionOmega ux uy 0 0 = 0 := by rw [inductionOmega_def]; ring

/-- Vanishing of `inductionOmega` when velocity and magnetic field are parallel. -/
theorem inductionOmega_self (ux uy : ℝ) :
    inductionOmega ux uy ux uy = 0 := by rw [inductionOmega_def]; ring

/-- Second-order time-midpoint electric potential on the dual staggered grid:
$\Omega_{i + 1/2, j + 1/2}^{n + 1/2} = \frac{1}{2}\bigl(\Omega_{i + 1/2, j + 1/2}^{n + 1} +
\mathrm{cellAvgToStag}\,\Omega^n_{i, j}\bigr)$. -/
def ctmStagMidpointOmega (Ωn Ωn1 : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  (1 / 2 : ℝ) * (Ωn1 i j + cellAvgToStag Ωn i j)

/-- Definitional unfolding of `ctmStagMidpointOmega`. -/
theorem ctmStagMidpointOmega_def (Ωn Ωn1 : ℤ → ℤ → ℝ) (i j : ℤ) :
    ctmStagMidpointOmega Ωn Ωn1 i j = (1 / 2 : ℝ) * (Ωn1 i j + cellAvgToStag Ωn i j) := by rfl

/-- Midpoint electric potential vanishes when both time levels vanish. -/
@[simp, grind =] theorem ctmStagMidpointOmega_zero (i j : ℤ) :
    ctmStagMidpointOmega 0 0 i j = 0 := by simp [ctmStagMidpointOmega_def]

/-- Midpoint electric potential preserves a spatially and temporally constant potential. -/
@[simp] theorem ctmStagMidpointOmega_const (c : ℝ) (i j : ℤ) :
    ctmStagMidpointOmega (fun _ _ ↦ c) (fun _ _ ↦ c) i j = c := by
  rw [ctmStagMidpointOmega_def, cellAvgToStag_const]; ring

/-- Staggered CTM update for the $x$-component of the magnetic field:
$(B_x)_{i + 1/2, j + 1/2}^{n + 1} = \mathrm{cellAvgToStag}\,B_x^n(i, j) -
\frac{\Delta t}{2\,\Delta y}(\Omega_{i + 1/2, j + 3/2}^{n + 1/2} -
\Omega_{i + 1/2, j - 1/2}^{n + 1/2})$. -/
def ctmStagUpdateX (dt dy : ℝ) (BxN Ωhalf : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  cellAvgToStag BxN i j - (dt / (2 * dy)) * (Ωhalf i (j + 1) - Ωhalf i (j - 1))

/-- Definitional unfolding of `ctmStagUpdateX`. -/
theorem ctmStagUpdateX_def (dt dy : ℝ) (BxN Ωhalf : ℤ → ℤ → ℝ) (i j : ℤ) :
    ctmStagUpdateX dt dy BxN Ωhalf i j =
      cellAvgToStag BxN i j - (dt / (2 * dy)) * (Ωhalf i (j + 1) - Ωhalf i (j - 1)) := by rfl

/-- Zero time step leaves `ctmStagUpdateX` equal to the staggered four-cell average. -/
@[simp, grind =] theorem ctmStagUpdateX_zero_dt (dy : ℝ) (BxN Ωhalf : ℤ → ℤ → ℝ) (i j : ℤ) :
    ctmStagUpdateX 0 dy BxN Ωhalf i j = cellAvgToStag BxN i j := by rw [ctmStagUpdateX_def]; simp

/-- Constant-state preservation for `ctmStagUpdateX` under spatially constant electric
potential. -/
theorem ctmStagUpdateX_const (dt dy bx0 ω0 : ℝ) (i j : ℤ) :
    ctmStagUpdateX dt dy (fun _ _ ↦ bx0) (fun _ _ ↦ ω0) i j = bx0 := by
  rw [ctmStagUpdateX_def, cellAvgToStag_const]; ring

/-- Staggered CTM update for the $y$-component of the magnetic field:
$(B_y)_{i + 1/2, j + 1/2}^{n + 1} = \mathrm{cellAvgToStag}\,B_y^n(i, j) +
\frac{\Delta t}{2\,\Delta x}(\Omega_{i + 3/2, j + 1/2}^{n + 1/2} -
\Omega_{i - 1/2, j + 1/2}^{n + 1/2})$. -/
def ctmStagUpdateY (dt dx : ℝ) (ByN Ωhalf : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  cellAvgToStag ByN i j + (dt / (2 * dx)) * (Ωhalf (i + 1) j - Ωhalf (i - 1) j)

/-- Definitional unfolding of `ctmStagUpdateY`. -/
theorem ctmStagUpdateY_def (dt dx : ℝ) (ByN Ωhalf : ℤ → ℤ → ℝ) (i j : ℤ) :
    ctmStagUpdateY dt dx ByN Ωhalf i j =
      cellAvgToStag ByN i j + (dt / (2 * dx)) * (Ωhalf (i + 1) j - Ωhalf (i - 1) j) := by rfl

/-- Zero time step leaves `ctmStagUpdateY` equal to the staggered four-cell average. -/
@[simp, grind =] theorem ctmStagUpdateY_zero_dt (dx : ℝ) (ByN Ωhalf : ℤ → ℤ → ℝ) (i j : ℤ) :
    ctmStagUpdateY 0 dx ByN Ωhalf i j = cellAvgToStag ByN i j := by rw [ctmStagUpdateY_def]; simp

/-- Constant-state preservation for `ctmStagUpdateY` under spatially constant electric
potential. -/
theorem ctmStagUpdateY_const (dt dx by0 ω0 : ℝ) (i j : ℤ) :
    ctmStagUpdateY dt dx (fun _ _ ↦ by0) (fun _ _ ↦ ω0) i j = by0 := by
  rw [ctmStagUpdateY_def, cellAvgToStag_const]; ring

/-- Main-grid CTM update for the $x$-component obtained by averaging `ctmStagUpdateX` back to main
cell centers. -/
def ctmMainUpdateX (dt dy : ℝ) (BxN Ωhalf : ℤ → ℤ → ℝ) : ℤ → ℤ → ℝ :=
  stagAvgToMain (ctmStagUpdateX dt dy BxN Ωhalf)

/-- Definitional unfolding of `ctmMainUpdateX`. -/
theorem ctmMainUpdateX_def (dt dy : ℝ) (BxN Ωhalf : ℤ → ℤ → ℝ) :
    ctmMainUpdateX dt dy BxN Ωhalf = stagAvgToMain (ctmStagUpdateX dt dy BxN Ωhalf) := by rfl

/-- Zero time step reduces `ctmMainUpdateX` to the staggered-then-main average of `BxN`. -/
@[simp, grind =] theorem ctmMainUpdateX_zero_dt (dy : ℝ) (BxN Ωhalf : ℤ → ℤ → ℝ) (i j : ℤ) :
    ctmMainUpdateX 0 dy BxN Ωhalf i j = stagAvgToMain (cellAvgToStag BxN) i j := by
  rw [ctmMainUpdateX_def]; congr 1; funext p q; exact ctmStagUpdateX_zero_dt dy BxN Ωhalf p q

/-- Exact preservation of a spatially constant $x$-magnetic field under `ctmMainUpdateX` whenever
`Ωhalf` is spatially constant (in particular `Ωhalf ≡ 0`). -/
theorem ctmMainUpdateX_const (dt dy bx0 ω0 : ℝ) (i j : ℤ) :
    ctmMainUpdateX dt dy (fun _ _ ↦ bx0) (fun _ _ ↦ ω0) i j = bx0 := by
  rw [ctmMainUpdateX_def, stagAvgToMain_def]; simp only [ctmStagUpdateX_const, smul_eq_mul]; ring

/-- Main-grid CTM update for the $y$-component obtained by averaging `ctmStagUpdateY` back to main
cell centers. -/
def ctmMainUpdateY (dt dx : ℝ) (ByN Ωhalf : ℤ → ℤ → ℝ) : ℤ → ℤ → ℝ :=
  stagAvgToMain (ctmStagUpdateY dt dx ByN Ωhalf)

/-- Definitional unfolding of `ctmMainUpdateY`. -/
theorem ctmMainUpdateY_def (dt dx : ℝ) (ByN Ωhalf : ℤ → ℤ → ℝ) :
    ctmMainUpdateY dt dx ByN Ωhalf = stagAvgToMain (ctmStagUpdateY dt dx ByN Ωhalf) := by rfl

/-- Zero time step reduces `ctmMainUpdateY` to the staggered-then-main average of `ByN`. -/
@[simp, grind =] theorem ctmMainUpdateY_zero_dt (dx : ℝ) (ByN Ωhalf : ℤ → ℤ → ℝ) (i j : ℤ) :
    ctmMainUpdateY 0 dx ByN Ωhalf i j = stagAvgToMain (cellAvgToStag ByN) i j := by
  rw [ctmMainUpdateY_def]; congr 1; funext p q; exact ctmStagUpdateY_zero_dt dx ByN Ωhalf p q

/-- Exact preservation of a spatially constant $y$-magnetic field under `ctmMainUpdateY` whenever
`Ωhalf` is spatially constant (in particular `Ωhalf ≡ 0`). -/
theorem ctmMainUpdateY_const (dt dx by0 ω0 : ℝ) (i j : ℤ) :
    ctmMainUpdateY dt dx (fun _ _ ↦ by0) (fun _ _ ↦ ω0) i j = by0 := by
  rw [ctmMainUpdateY_def, stagAvgToMain_def]; simp only [ctmStagUpdateY_const, smul_eq_mul]; ring

/-- One full main-grid CTM step advancing `(Bx, By)` under time step `dt`, mesh widths `(dx, dy)`,
and midpoint staggered electric potential `Ωhalf`. -/
def ctmMainStep (dt dx dy : ℝ) (Ωhalf : ℤ → ℤ → ℝ)
    (B : (ℤ → ℤ → ℝ) × (ℤ → ℤ → ℝ)) : (ℤ → ℤ → ℝ) × (ℤ → ℤ → ℝ) :=
  (ctmMainUpdateX dt dy B.1 Ωhalf, ctmMainUpdateY dt dx B.2 Ωhalf)

/-- Definitional unfolding of `ctmMainStep`. -/
theorem ctmMainStep_def (dt dx dy : ℝ) (Ωhalf : ℤ → ℤ → ℝ)
    (B : (ℤ → ℤ → ℝ) × (ℤ → ℤ → ℝ)) :
    ctmMainStep dt dx dy Ωhalf B =
      (ctmMainUpdateX dt dy B.1 Ωhalf, ctmMainUpdateY dt dx B.2 Ωhalf) := by rfl

/-- First component of `ctmMainStep`. -/
@[simp, grind =] theorem ctmMainStep_fst (dt dx dy : ℝ) (Ωhalf : ℤ → ℤ → ℝ)
    (B : (ℤ → ℤ → ℝ) × (ℤ → ℤ → ℝ)) :
    (ctmMainStep dt dx dy Ωhalf B).1 = ctmMainUpdateX dt dy B.1 Ωhalf := by rfl

/-- Second component of `ctmMainStep`. -/
@[simp, grind =] theorem ctmMainStep_snd (dt dx dy : ℝ) (Ωhalf : ℤ → ℤ → ℝ)
    (B : (ℤ → ℤ → ℝ) × (ℤ → ℤ → ℝ)) :
    (ctmMainStep dt dx dy Ωhalf B).2 = ctmMainUpdateY dt dx B.2 Ωhalf := by rfl

/-- `k`-step CTM iteration starting from initial main-grid magnetic components `(Bx₀, By₀)` under
a sequence `Ωseq` of midpoint staggered potentials. -/
def ctmIterate (dt dx dy : ℝ) (Ωseq : ℕ → ℤ → ℤ → ℝ)
    (Bx₀ By₀ : ℤ → ℤ → ℝ) : ℕ → (ℤ → ℤ → ℝ) × (ℤ → ℤ → ℝ)
  | 0 => (Bx₀, By₀)
  | k + 1 => ctmMainStep dt dx dy (Ωseq k) (ctmIterate dt dx dy Ωseq Bx₀ By₀ k)

/-- Zero-step evaluation of `ctmIterate`. -/
@[simp, grind =] theorem ctmIterate_zero (dt dx dy : ℝ) (Ωseq : ℕ → ℤ → ℤ → ℝ)
    (Bx₀ By₀ : ℤ → ℤ → ℝ) : ctmIterate dt dx dy Ωseq Bx₀ By₀ 0 = (Bx₀, By₀) := by rfl

/-- Successor-step evaluation of `ctmIterate`. -/
@[simp, grind =] theorem ctmIterate_succ (dt dx dy : ℝ) (Ωseq : ℕ → ℤ → ℤ → ℝ)
    (Bx₀ By₀ : ℤ → ℤ → ℝ) (k : ℕ) :
    ctmIterate dt dx dy Ωseq Bx₀ By₀ (k + 1) =
      ctmMainStep dt dx dy (Ωseq k) (ctmIterate dt dx dy Ωseq Bx₀ By₀ k) := by rfl

end CTMOperators

/-! ### 4. Exact Discrete Divergence Preservation -/

section DivergencePreservation

/-- Exact staggered CTM divergence identity for nonzero mesh widths `dx ≠ 0` and `dy ≠ 0` and
arbitrary midpoint electric potential `Ωhalf`: the centered discrete divergence of the staggered
CTM update equals the four-cell average of the input discrete divergence. -/
theorem centralDiv2D_ctmStagUpdate {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (dt : ℝ) (BxN ByN Ωhalf : ℤ → ℤ → ℝ) (i j : ℤ) :
    centralDiv2D dx dy (ctmStagUpdateX dt dy BxN Ωhalf)
      (ctmStagUpdateY dt dx ByN Ωhalf) i j =
      cellAvgToStag (centralDiv2D dx dy BxN ByN) i j := by
  rw [← centralDiv2D_cellAvgToStag, centralDiv2D_def, centralDiv2D_def]
  simp only [ctmStagUpdateX_def, ctmStagUpdateY_def]
  field_simp [hdx, hdy]
  ring

/-- Vanishing of the staggered CTM discrete divergence whenever the input magnetic field is
everywhere discretely divergence-free, for `dx ≠ 0` and `dy ≠ 0`. -/
theorem centralDiv2D_ctmStagUpdate_eq_zero {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (dt : ℝ) {BxN ByN : ℤ → ℤ → ℝ} (Ωhalf : ℤ → ℤ → ℝ)
    (hdiv : ∀ p q : ℤ, centralDiv2D dx dy BxN ByN p q = 0) (i j : ℤ) :
    centralDiv2D dx dy (ctmStagUpdateX dt dy BxN Ωhalf)
      (ctmStagUpdateY dt dx ByN Ωhalf) i j = 0 := by
  rw [centralDiv2D_ctmStagUpdate hdx hdy, cellAvgToStag_def]
  simp [hdiv]

/-- Exact main-grid CTM divergence identity for nonzero mesh widths `dx ≠ 0` and `dy ≠ 0`: the
centered discrete divergence of `(ctmMainUpdateX, ctmMainUpdateY)` equals the nine-point
staggered-then-main average of the input discrete divergence. -/
theorem centralDiv2D_ctmMainUpdate {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (dt : ℝ) (BxN ByN Ωhalf : ℤ → ℤ → ℝ) (i j : ℤ) :
    centralDiv2D dx dy (ctmMainUpdateX dt dy BxN Ωhalf)
      (ctmMainUpdateY dt dx ByN Ωhalf) i j =
      stagAvgToMain (cellAvgToStag (centralDiv2D dx dy BxN ByN)) i j := by
  rw [ctmMainUpdateX_def, ctmMainUpdateY_def, centralDiv2D_stagAvgToMain]
  congr 1; funext p q
  exact centralDiv2D_ctmStagUpdate hdx hdy dt BxN ByN Ωhalf p q

/-- Exact preservation of the discrete divergence-free constraint on the main grid under a CTM
step for `dx ≠ 0` and `dy ≠ 0`, independent of `dt` and `Ωhalf`. -/
theorem centralDiv2D_ctmMainUpdate_eq_zero {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (dt : ℝ) {BxN ByN : ℤ → ℤ → ℝ} (Ωhalf : ℤ → ℤ → ℝ)
    (hdiv : ∀ p q : ℤ, centralDiv2D dx dy BxN ByN p q = 0) (i j : ℤ) :
    centralDiv2D dx dy (ctmMainUpdateX dt dy BxN Ωhalf)
      (ctmMainUpdateY dt dx ByN Ωhalf) i j = 0 := by
  rw [centralDiv2D_ctmMainUpdate hdx hdy]
  simp [stagAvgToMain_def, cellAvgToStag_def, hdiv]

/-- Inductive `k`-step persistence of `centralDiv2D = 0` under `ctmIterate` for any sequence of
midpoint electric potentials `Ωseq`, provided `dx ≠ 0` and `dy ≠ 0`. -/
theorem centralDiv2D_ctmStep_iterate {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (dt : ℝ) (Ωseq : ℕ → ℤ → ℤ → ℝ) {Bx₀ By₀ : ℤ → ℤ → ℝ}
    (hdiv : ∀ p q : ℤ, centralDiv2D dx dy Bx₀ By₀ p q = 0) (k : ℕ) (i j : ℤ) :
    centralDiv2D dx dy (ctmIterate dt dx dy Ωseq Bx₀ By₀ k).1
      (ctmIterate dt dx dy Ωseq Bx₀ By₀ k).2 i j = 0 := by
  induction k generalizing i j with
  | zero => rw [ctmIterate_zero]; exact hdiv i j
  | succ k ih =>
    rw [ctmIterate_succ, ctmMainStep_fst, ctmMainStep_snd]
    exact centralDiv2D_ctmMainUpdate_eq_zero hdx hdy dt (Ωseq k) ih i j

/-- Inductive `k`-step persistence of `centralDiv2D = 0` for any discrete trajectory
`(BxSeq, BySeq)` evolving via `ctmMainUpdateX` and `ctmMainUpdateY` under midpoint potentials
`Ωseq`. -/
theorem centralDiv2D_seq_eq_zero_of_ctmMainUpdate {dx dy dt : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (Ωseq : ℕ → ℤ → ℤ → ℝ) {BxSeq BySeq : ℕ → ℤ → ℤ → ℝ}
    (hdiv0 : ∀ p q : ℤ, centralDiv2D dx dy (BxSeq 0) (BySeq 0) p q = 0)
    (hstep : ∀ m : ℕ,
      BxSeq (m + 1) = ctmMainUpdateX dt dy (BxSeq m) (Ωseq m) ∧
      BySeq (m + 1) = ctmMainUpdateY dt dx (BySeq m) (Ωseq m))
    (k : ℕ) (i j : ℤ) :
    centralDiv2D dx dy (BxSeq k) (BySeq k) i j = 0 := by
  induction k generalizing i j with
  | zero => exact hdiv0 i j
  | succ k ih =>
    rcases hstep k with ⟨hx, hy⟩
    rw [hx, hy]
    exact centralDiv2D_ctmMainUpdate_eq_zero hdx hdy dt (Ωseq k) ih i j

end DivergencePreservation

/-! ### 5. Positive and Negative Witnesses -/

section Witnesses

/- Positive non-vacuity witness: on a non-constant divergence-free hyperbolic magnetic field
`(Bx₀, By₀) = (i, -j)` and a nonzero bilinear electric potential `Ωhalf(i, j) = i * j` arising
from `inductionOmega i 0 i (-j)`, the CTM update produces a nontrivial magnetic-field increment on
the main grid while preserving `centralDiv2D = 0` on both the staggered and main grids as well as
under multi-step iteration. -/
private theorem ctm_positive_witness :
    (∀ p q : ℤ, inductionOmega (p : ℝ) 0 (p : ℝ) (-(q : ℝ)) = (p : ℝ) * (q : ℝ)) ∧
    (∀ p q : ℤ, centralDiv2D 1 1 (fun i _ ↦ (i : ℝ)) (fun _ j ↦ -(j : ℝ)) p q = 0) ∧
    ctmMainUpdateX 1 1 (fun i _ ↦ (i : ℝ)) (fun p q ↦ (p : ℝ) * (q : ℝ)) 1 1 ≠
      stagAvgToMain (cellAvgToStag (fun i _ ↦ (i : ℝ))) 1 1 ∧
    (∀ i j : ℤ, centralDiv2D 1 1
      (ctmStagUpdateX 1 1 (fun i _ ↦ (i : ℝ)) (fun p q ↦ (p : ℝ) * (q : ℝ)))
      (ctmStagUpdateY 1 1 (fun _ j ↦ -(j : ℝ)) (fun p q ↦ (p : ℝ) * (q : ℝ))) i j = 0) ∧
    (∀ i j : ℤ, centralDiv2D 1 1
      (ctmMainUpdateX 1 1 (fun i _ ↦ (i : ℝ)) (fun p q ↦ (p : ℝ) * (q : ℝ)))
      (ctmMainUpdateY 1 1 (fun _ j ↦ -(j : ℝ)) (fun p q ↦ (p : ℝ) * (q : ℝ))) i j = 0) ∧
    (∀ k : ℕ, ∀ i j : ℤ, centralDiv2D 1 1
      (ctmIterate 1 1 1 (fun _ p q ↦ (p : ℝ) * (q : ℝ))
        (fun i _ ↦ (i : ℝ)) (fun _ j ↦ -(j : ℝ)) k).1
      (ctmIterate 1 1 1 (fun _ p q ↦ (p : ℝ) * (q : ℝ))
        (fun i _ ↦ (i : ℝ)) (fun _ j ↦ -(j : ℝ)) k).2 i j = 0) := by
  have hdiv : ∀ p q : ℤ, centralDiv2D 1 1 (fun i _ ↦ (i : ℝ)) (fun _ j ↦ -(j : ℝ)) p q = 0 := by
    intro p q; rw [centralDiv2D_def]; simp only [Int.cast_add, Int.cast_sub, Int.cast_one]; ring
  refine ⟨fun p q ↦ ?_, hdiv, ?_, ?_, ?_, ?_⟩
  · rw [inductionOmega_def]; ring
  · rw [ctmMainUpdateX_def, stagAvgToMain_def, stagAvgToMain_def]
    simp only [ctmStagUpdateX_def, cellAvgToStag_def, Int.cast_add, Int.cast_sub, Int.cast_one,
      smul_eq_mul]
    norm_num
  · intro i j; exact centralDiv2D_ctmStagUpdate_eq_zero one_ne_zero one_ne_zero 1 _ hdiv i j
  · intro i j; exact centralDiv2D_ctmMainUpdate_eq_zero one_ne_zero one_ne_zero 1 _ hdiv i j
  · intro k i j; exact centralDiv2D_ctmStep_iterate one_ne_zero one_ne_zero 1 _ hdiv k i j

/- Negative sign-flip witness: flipping the sign of the electric-potential curl term in
`ctmStagUpdateX` (adding instead of subtracting `(dt / (2 * dy)) * (Ωhalf i (j + 1) -
Ωhalf i (j - 1))`) on the exact same divergence-free initial field `(i, -j)` and potential
`Ωhalf(i, j) = i * j` produces nonzero discrete divergence on both the staggered and main
grids. -/
private theorem ctm_sign_flip_negative_witness :
    (∀ p q : ℤ, centralDiv2D 1 1 (fun i _ ↦ (i : ℝ)) (fun _ j ↦ -(j : ℝ)) p q = 0) ∧
    centralDiv2D 1 1
      (fun i j ↦ cellAvgToStag (fun p _ ↦ (p : ℝ)) i j +
        (1 / (2 * 1 : ℝ)) * ((i : ℝ) * ((j + 1 : ℤ) : ℝ) - (i : ℝ) * ((j - 1 : ℤ) : ℝ)))
      (ctmStagUpdateY 1 1 (fun _ j ↦ -(j : ℝ)) (fun p q ↦ (p : ℝ) * (q : ℝ))) 0 0 ≠ 0 ∧
    centralDiv2D 1 1
      (stagAvgToMain fun i j ↦ cellAvgToStag (fun p _ ↦ (p : ℝ)) i j +
        (1 / (2 * 1 : ℝ)) * ((i : ℝ) * ((j + 1 : ℤ) : ℝ) - (i : ℝ) * ((j - 1 : ℤ) : ℝ)))
      (ctmMainUpdateY 1 1 (fun _ j ↦ -(j : ℝ)) (fun p q ↦ (p : ℝ) * (q : ℝ))) 0 0 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q; rw [centralDiv2D_def]; simp only [Int.cast_add, Int.cast_sub, Int.cast_one]; ring
  · rw [centralDiv2D_def]
    simp only [ctmStagUpdateY_def, cellAvgToStag_def, Int.cast_add, Int.cast_sub, Int.cast_one,
      Int.cast_zero, smul_eq_mul]
    norm_num
  · rw [ctmMainUpdateY_def, centralDiv2D_stagAvgToMain, stagAvgToMain_def]
    simp only [centralDiv2D_def, ctmStagUpdateY_def, cellAvgToStag_def, Int.cast_add,
      Int.cast_sub, Int.cast_one, Int.cast_zero, smul_eq_mul]
    norm_num

end Witnesses

end PaperLib.NumericalAnalysis.FiniteVolume

end
