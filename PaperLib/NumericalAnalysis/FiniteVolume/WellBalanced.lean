module

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.FiniteVolume.UnstaggeredCentral.Limiter
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

/-!
# Well-Balanced Reconstruction and Subtracted Quadrature Schemes for Balance Laws

Domain-agnostic finite-volume infrastructure for one-dimensional hyperbolic balance laws
$\partial_t u + \partial_x f(u, x) = s(u, x)$ directly on real modules, normed vector spaces, and
Banach spaces:

1. **Affine three-slope exactness of `minmodThree`** (`\label{prop:fvwb-minmod3-affine}`):
   exactness of `minmodThree` (imported from
   `PaperLib.NumericalAnalysis.FiniteVolume.UnstaggeredCentral.Limiter`) on affine three-point
   stencils (`minmodThree_slopes_affine`, `minmodThree_slopes_cellCenter_affine`).
2. **Stationary balance solutions and consistent spatial numerical fluxes**
   (`\label{def:fvwb-stationary-balance}`, `\label{thm:fvwb-stationary-cell-integral}`):
   `IsStationaryBalanceSolution` with domain monotonicity, the Banach-space cell-integral balance
   identity `integral_source_eq_flux_sub_of_isStationaryBalanceSolution` (and continuous-source
   corollary `integral_source_eq_flux_sub_of_continuousOn`), and `IsConsistentSpatialFlux` bridged
   to `laxFriedrichsFlux` (`isConsistentSpatialFlux_laxFriedrichsFlux`).
3. **Exact-integral, subtracted, and quadrature semi-discrete operators**
   (`\label{def:fvwb-semidiscrete-methods}`, `\label{thm:fvwb-semidiscrete-well-balanced}`,
   `\label{def:fvwb-quadrature-semidiscrete}`, `\label{thm:fvwb-quadrature-well-balanced}`):
   `balanceLawRhs` with zero-source reduction
   `forwardEuler_balanceLawRhs_zero_source_eq_conservativeUpdate` and semi-discrete equilibrium
   preservation `balanceLawRhs_eq_zero_of_stationary` (`balanceLawRhs_avgOp_eq_zero_of_stationary`);
   `subtractedBalanceLawRhs` (`subtractedBalanceLawRhs_eq_balanceLawRhs`); unit-interval quadrature
   nodes `cellQuadNode`, averages `cellQuadAvg`, subtracted quadrature operator `quadBalanceLawRhs`
   (`quadBalanceLawRhs_eq_zero_of_stationary`), and first-order flux-difference operator
   `firstOrderWbRhs` (`quadBalanceLawRhs_eq_firstOrderWbRhs`,
   `firstOrderWbRhs_eq_zero_of_stationary`).
4. **Castro–Gallardo–López–Parés (CGLP) fluctuation reconstruction**
   (`\label{def:fvwb-cglp-recon}`, `\label{thm:fvwb-cglp-properties}`): `cglpRecon`, stationary
   recovery `cglpRecon_eq_of_zero_fluctuation`, first-order reduction
   `cglpRecon_const_stdRecon_eq_uLoc`, cell-functional conservation (`avgOp_cglpRecon_eq`,
   `avgOp_cglpRecon_eq_of_avgOp_uLoc`), and fluctuation error identity and $O(\Delta x^p)$ accuracy
   transfer (`cglpRecon_sub_eq`, `norm_cglpRecon_sub_le`).
5. **SSP Runge–Kutta equilibrium preservation** (`\label{thm:fvwb-ssp-rk-equilibrium}`):
   `forwardEulerStep_eq_of_zero`, `shuOsherStages_eq_of_zero`, optimal 2-stage 2nd-order Heun SSP
   coefficients `shuOsherRk2Alpha` and `shuOsherRk2Beta` (`shuOsherRk2_strong_stability`), and
   stagewise and multi-step rollout equilibrium preservation for TVDRK2 and TVDRK3.
6. **Exponential balance-law equilibrium and sharpness witnesses**
   (`\label{prop:fvwb-linear-balance-witness}`): on $\partial_t u + \partial_x u = u$ with
   $u^\star(x) = \mathrm{e}^x$, exact equilibrium of CGLP and `firstOrderWbRhs` versus strict
   failure of naive piecewise-constant reconstruction on exact cell averages.

## Main declarations

- `NumericalAnalysis.FiniteVolume`: `minmodThree_slopes_affine`,
  `minmodThree_slopes_cellCenter_affine`, `IsStationaryBalanceSolution`,
  `IsStationaryBalanceSolution.mono`, `IsStationaryBalanceSolution.hasDerivAt`,
  `integral_source_eq_flux_sub_of_isStationaryBalanceSolution`,
  `integral_source_eq_flux_sub_of_continuousOn`, `IsConsistentSpatialFlux`,
  `isConsistentSpatialFlux_laxFriedrichsFlux`, `balanceLawRhs`,
  `forwardEuler_balanceLawRhs_zero_source_eq_conservativeUpdate`,
  `balanceLawRhs_eq_zero_of_stationary`, `balanceLawRhs_avgOp_eq_zero_of_stationary`,
  `subtractedBalanceLawRhs`, `subtractedBalanceLawRhs_eq_balanceLawRhs`, `cellQuadNode`,
  `cellQuadNode_zero`, `cellQuadNode_one`, `cellQuadNode_half_eq_cellCenter`,
  `cellQuadNode_mem_Icc`, `cellQuadAvg`, `cellQuadAvg_add`, `cellQuadAvg_sub`, `cellQuadAvg_smul`,
  `cellQuadAvg_const`, `quadBalanceLawRhs`, `quadBalanceLawRhs_eq_zero_of_stationary`,
  `firstOrderWbRhs`, `quadBalanceLawRhs_eq_firstOrderWbRhs`,
  `firstOrderWbRhs_eq_zero_of_stationary`, `cglpRecon`, `cglpRecon_eq_of_zero_fluctuation`,
  `cglpRecon_const_stdRecon_eq_uLoc`, `avgOp_cglpRecon_eq`, `avgOp_cglpRecon_eq_of_avgOp_uLoc`,
  `cglpRecon_sub_eq`, `norm_cglpRecon_sub_le`, `forwardEulerStep_eq_of_zero`,
  `shuOsherStages_eq_of_zero`, `shuOsherRk2Alpha`, `shuOsherRk2Beta`,
  `shuOsherRk2Alpha_sum_eq_one`, `shuOsherRk2_strong_stability`,
  `shuOsherStages_rk2_eq_of_zero`, `shuOsherStages_rk2_iterate_eq_of_zero`,
  `shuOsherStages_rk3_eq_of_zero`, `shuOsherStages_rk3_iterate_eq_of_zero`,
  `isStationaryBalanceSolution_exp`, `balanceLawRhs_exp_cglpRecon_eq_zero`,
  `firstOrderWbRhs_exp_eq_zero`, `balanceLawRhs_exp_piecewiseConst_eq_cellAverageInt`,
  `cellAverageInt_exp_neg_one_pos`, `balanceLawRhs_exp_piecewiseConst_ne_zero`.
-/

public section

namespace NumericalAnalysis.FiniteVolume

open PaperLib.NumericalAnalysis.FiniteVolume (minmodThree minmodThree_self)

/-! ### Affine Three-Slope Exactness of `minmodThree` -/

section MinmodThree

/-- Exactness of the three-slope cell limiter on affine stencil values
$(a - s\Delta x, a, a + s\Delta x)$ for $\Delta x > 0$. -/
theorem minmodThree_slopes_affine {dx : ℝ} (hdx : 0 < dx) (a s : ℝ) :
    minmodThree ((a - (a - s * dx)) / dx)
      ((a + s * dx - (a - s * dx)) / (2 * dx)) ((a + s * dx - a) / dx) = s := by
  have h1 : (a - (a - s * dx)) / dx = s := by field_simp [hdx.ne']; ring
  have h2 : (a + s * dx - (a - s * dx)) / (2 * dx) = s := by field_simp [hdx.ne']; ring
  have h3 : (a + s * dx - a) / dx = s := by field_simp [hdx.ne']; ring
  rw [h1, h2, h3, minmodThree_self]

/-- Exactness of the three-slope cell limiter on an affine grid profile $j \mapsto s \cdot x_j + b$
for $\Delta x > 0$. -/
theorem minmodThree_slopes_cellCenter_affine {dx : ℝ} (hdx : 0 < dx) (s b : ℝ) (i : ℤ) :
    minmodThree ((s * cellCenter dx i + b - (s * cellCenter dx (i - 1) + b)) / dx)
      ((s * cellCenter dx (i + 1) + b - (s * cellCenter dx (i - 1) + b)) / (2 * dx))
      ((s * cellCenter dx (i + 1) + b - (s * cellCenter dx i + b)) / dx) = s := by
  have hL : s * cellCenter dx (i - 1) + b = (s * cellCenter dx i + b) - s * dx := by
    rw [cellCenter_def, cellCenter_def, Int.cast_sub, Int.cast_one]; ring
  have hR : s * cellCenter dx (i + 1) + b = (s * cellCenter dx i + b) + s * dx := by
    rw [cellCenter_def, cellCenter_def, Int.cast_add, Int.cast_one]; ring
  rw [hL, hR]
  exact minmodThree_slopes_affine hdx (s * cellCenter dx i + b) s

end MinmodThree

/-! ### 1D Hyperbolic Balance Laws, Stationary Solutions, and Consistent Spatial Fluxes -/

section StationaryBalance
section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predicate asserting that $u^\star : \mathbb{R} \to E$ is a stationary solution of the
one-dimensional balance law $\partial_t u + \partial_x f(u, x) = s(u, x)$ on spatial domain
$\Omega \subseteq \mathbb{R}$: for every $x \in \Omega$, $y \mapsto f(u^\star(y), y)$ is
differentiable over $\mathbb{R}$ at $x$ with derivative equal to $s(u^\star(x), x)$. -/
def IsStationaryBalanceSolution (flux source : E → ℝ → E) (Ω : Set ℝ) (uStar : ℝ → E) : Prop :=
  ∀ x ∈ Ω, DifferentiableAt ℝ (fun y ↦ flux (uStar y) y) x ∧
    deriv (fun y ↦ flux (uStar y) y) x = source (uStar x) x

theorem isStationaryBalanceSolution_def (flux source : E → ℝ → E) (Ω : Set ℝ) (uStar : ℝ → E) :
    IsStationaryBalanceSolution flux source Ω uStar =
      (∀ x ∈ Ω, DifferentiableAt ℝ (fun y ↦ flux (uStar y) y) x ∧
        deriv (fun y ↦ flux (uStar y) y) x = source (uStar x) x) := by rfl

@[simp, grind =]
theorem isStationaryBalanceSolution_iff {flux source : E → ℝ → E} {Ω : Set ℝ} {uStar : ℝ → E} :
    IsStationaryBalanceSolution flux source Ω uStar ↔
      ∀ x ∈ Ω, DifferentiableAt ℝ (fun y ↦ flux (uStar y) y) x ∧
        deriv (fun y ↦ flux (uStar y) y) x = source (uStar x) x := by rfl

/-- Domain monotonicity of `IsStationaryBalanceSolution` under $\Omega_1 \subseteq \Omega_2$. -/
theorem IsStationaryBalanceSolution.mono {flux source : E → ℝ → E} {Ω₁ Ω₂ : Set ℝ}
    {uStar : ℝ → E} (h : IsStationaryBalanceSolution flux source Ω₂ uStar) (hsub : Ω₁ ⊆ Ω₂) :
    IsStationaryBalanceSolution flux source Ω₁ uStar :=
  fun x hx ↦ h x (hsub hx)

/-- Pointwise `HasDerivAt` form of `IsStationaryBalanceSolution` at any $x \in \Omega$. -/
theorem IsStationaryBalanceSolution.hasDerivAt {flux source : E → ℝ → E} {Ω : Set ℝ}
    {uStar : ℝ → E} (h : IsStationaryBalanceSolution flux source Ω uStar) {x : ℝ} (hx : x ∈ Ω) :
    HasDerivAt (fun y ↦ flux (uStar y) y) (source (uStar x) x) x :=
  (h x hx).2 ▸ (h x hx).1.hasDerivAt

section Banach
variable [CompleteSpace E]

/-- Fundamental stationary cell-integral balance identity on a real Banach space $E$: for
$\Delta x > 0$ and cell $i \in \mathbb{Z}$, if $[x_{i-1/2}, x_{i+1/2}] \subseteq \Omega$, $u^\star$
satisfies `IsStationaryBalanceSolution flux source Ω uStar`, and $x \mapsto s(u^\star(x), x)$ is
Bochner interval-integrable on $[x_{i-1/2}, x_{i+1/2}]$, then
$\int_{x_{i-1/2}}^{x_{i+1/2}} s(u^\star(x), x)\,\mathrm{d}x =
f(u^\star(x_{i+1/2}), x_{i+1/2}) - f(u^\star(x_{i-1/2}), x_{i-1/2})$. -/
theorem integral_source_eq_flux_sub_of_isStationaryBalanceSolution {dx : ℝ} (hdx : 0 < dx)
    {flux source : E → ℝ → E} {Ω : Set ℝ} {uStar : ℝ → E} {i : ℤ}
    (hΩ : Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ⊆ Ω)
    (hstat : IsStationaryBalanceSolution flux source Ω uStar)
    (hint : IntervalIntegrable (fun x ↦ source (uStar x) x) MeasureTheory.volume
      (cellLeftEdge dx i) (cellRightEdge dx i)) :
    (∫ x in cellLeftEdge dx i..cellRightEdge dx i, source (uStar x) x) =
      flux (uStar (cellRightEdge dx i)) (cellRightEdge dx i) -
        flux (uStar (cellLeftEdge dx i)) (cellLeftEdge dx i) := by
  have hle : cellLeftEdge dx i ≤ cellRightEdge dx i := (cellLeftEdge_lt_cellRightEdge hdx i).le
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ flux (uStar y) y)
    (fun x hx ↦ ?_) hint
  rw [Set.uIcc_of_le hle] at hx
  exact hstat.hasDerivAt (hΩ hx)

/-- Continuous-source specialization of
`integral_source_eq_flux_sub_of_isStationaryBalanceSolution` when $x \mapsto s(u^\star(x), x)$ is
continuous on $[x_{i-1/2}, x_{i+1/2}]$. -/
theorem integral_source_eq_flux_sub_of_continuousOn {dx : ℝ} (hdx : 0 < dx)
    {flux source : E → ℝ → E} {Ω : Set ℝ} {uStar : ℝ → E} {i : ℤ}
    (hΩ : Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ⊆ Ω)
    (hstat : IsStationaryBalanceSolution flux source Ω uStar)
    (hcont : ContinuousOn (fun x ↦ source (uStar x) x)
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i))) :
    (∫ x in cellLeftEdge dx i..cellRightEdge dx i, source (uStar x) x) =
      flux (uStar (cellRightEdge dx i)) (cellRightEdge dx i) -
        flux (uStar (cellLeftEdge dx i)) (cellLeftEdge dx i) :=
  integral_source_eq_flux_sub_of_isStationaryBalanceSolution hdx hΩ hstat
    (hcont.intervalIntegrable_of_Icc (cellLeftEdge_lt_cellRightEdge hdx i).le)

end Banach
end Normed

/-- Consistency of a spatially dependent two-point numerical flux $F(u_L, u_R, x)$ with physical
flux $f(u, x)$: $F(u, u, x) = f(u, x)$ for all $u \in E$ and $x \in \mathbb{R}$. -/
def IsConsistentSpatialFlux {E : Type*} (flux : E → ℝ → E) (numFlux : E → E → ℝ → E) : Prop :=
  ∀ u x, numFlux u u x = flux u x

theorem isConsistentSpatialFlux_def {E : Type*} (flux : E → ℝ → E) (numFlux : E → E → ℝ → E) :
    IsConsistentSpatialFlux flux numFlux = ∀ u x, numFlux u u x = flux u x := by rfl

@[simp, grind =]
theorem isConsistentSpatialFlux_iff {E : Type*} {flux : E → ℝ → E} {numFlux : E → E → ℝ → E} :
    IsConsistentSpatialFlux flux numFlux ↔ ∀ u x, numFlux u u x = flux u x := by rfl

/-- Global Lax–Friedrichs flux `laxFriedrichsFlux f α` viewed as a spatially homogeneous numerical
flux satisfies `IsConsistentSpatialFlux` with physical flux `(u, _) ↦ f u`. -/
theorem isConsistentSpatialFlux_laxFriedrichsFlux {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (α : ℝ) :
    IsConsistentSpatialFlux (fun u _ ↦ f u) (fun uL uR _ ↦ laxFriedrichsFlux f α uL uR) :=
  fun u _ ↦ laxFriedrichsFlux_self f α u

end StationaryBalance

/-! ### Exact-Integral and Subtracted Semi-Discrete Finite-Volume Operators -/

section ExactAndSubtractedSemidiscrete
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact-integral semi-discrete finite-volume balance-law operator on cell $i \in \mathbb{Z}$:
$-\Delta x^{-1}\bigl(F(P_i(x_{i+1/2}), P_{i+1}(x_{(i+1)-1/2}), x_{i+1/2}) -
F(P_{i-1}(x_{(i-1)+1/2}), P_i(x_{i-1/2}), x_{i-1/2}) -
\int_{x_{i-1/2}}^{x_{i+1/2}} s(P_i(x), x)\,\mathrm{d}x\bigr)$. -/
noncomputable def balanceLawRhs (dx : ℝ) (numFlux : E → E → ℝ → E) (source : E → ℝ → E)
    (recon : (ℤ → E) → ℤ → ℝ → E) (u : ℤ → E) (i : ℤ) : E :=
  -dx⁻¹ • (numFlux (recon u i (cellRightEdge dx i))
      (recon u (i + 1) (cellLeftEdge dx (i + 1))) (cellRightEdge dx i) -
    numFlux (recon u (i - 1) (cellRightEdge dx (i - 1)))
      (recon u i (cellLeftEdge dx i)) (cellLeftEdge dx i) -
    ∫ x in cellLeftEdge dx i..cellRightEdge dx i, source (recon u i x) x)

/-- Definitional unfolding of `balanceLawRhs`. -/
theorem balanceLawRhs_def (dx : ℝ) (numFlux : E → E → ℝ → E) (source : E → ℝ → E)
    (recon : (ℤ → E) → ℤ → ℝ → E) (u : ℤ → E) (i : ℤ) :
    balanceLawRhs dx numFlux source recon u i =
      -dx⁻¹ • (numFlux (recon u i (cellRightEdge dx i))
          (recon u (i + 1) (cellLeftEdge dx (i + 1))) (cellRightEdge dx i) -
        numFlux (recon u (i - 1) (cellRightEdge dx (i - 1)))
          (recon u i (cellLeftEdge dx i)) (cellLeftEdge dx i) -
        ∫ x in cellLeftEdge dx i..cellRightEdge dx i, source (recon u i x) x) := by rfl

/-- When the source term vanishes identically, a Forward Euler step of `balanceLawRhs` coincides
with `conservativeUpdate` using the reconstructed interface numerical fluxes. -/
theorem forwardEuler_balanceLawRhs_zero_source_eq_conservativeUpdate (dt dx : ℝ)
    (numFlux : E → E → ℝ → E) (recon : (ℤ → E) → ℤ → ℝ → E) (u : ℤ → E) (i : ℤ) :
    u i + dt • balanceLawRhs dx numFlux (fun _ _ ↦ 0) recon u i =
      conservativeUpdate dt dx u (fun j ↦ numFlux (recon u j (cellRightEdge dx j))
        (recon u (j + 1) (cellLeftEdge dx (j + 1))) (cellRightEdge dx j)) i := by
  have hshift : i - 1 + 1 = i := sub_add_cancel i 1
  have hedge : cellRightEdge dx (i - 1) = cellLeftEdge dx i := by
    simpa [hshift] using cellRightEdge_eq_succ_cellLeftEdge dx (i - 1)
  rw [balanceLawRhs_def, conservativeUpdate_def, intervalIntegral.integral_zero, sub_zero]
  simp only [hshift, hedge]
  rw [smul_smul, show dt * -dx⁻¹ = -(dt / dx) by ring, neg_smul]
  abel

/-- Subtracted flux-difference semi-discrete balance-law operator relative to a family of local
reference profiles `uLoc : ℤ → ℝ → E`. -/
noncomputable def subtractedBalanceLawRhs (dx : ℝ) (flux : E → ℝ → E)
    (numFlux : E → E → ℝ → E) (source : E → ℝ → E) (recon : (ℤ → E) → ℤ → ℝ → E)
    (uLoc : ℤ → ℝ → E) (u : ℤ → E) (i : ℤ) : E :=
  -dx⁻¹ • (numFlux (recon u i (cellRightEdge dx i))
      (recon u (i + 1) (cellLeftEdge dx (i + 1))) (cellRightEdge dx i) -
    flux (uLoc i (cellRightEdge dx i)) (cellRightEdge dx i) -
    (numFlux (recon u (i - 1) (cellRightEdge dx (i - 1)))
        (recon u i (cellLeftEdge dx i)) (cellLeftEdge dx i) -
      flux (uLoc i (cellLeftEdge dx i)) (cellLeftEdge dx i)) -
    ∫ x in cellLeftEdge dx i..cellRightEdge dx i, (source (recon u i x) x - source (uLoc i x) x))

/-- Definitional unfolding of `subtractedBalanceLawRhs`. -/
theorem subtractedBalanceLawRhs_def (dx : ℝ) (flux : E → ℝ → E)
    (numFlux : E → E → ℝ → E) (source : E → ℝ → E) (recon : (ℤ → E) → ℤ → ℝ → E)
    (uLoc : ℤ → ℝ → E) (u : ℤ → E) (i : ℤ) :
    subtractedBalanceLawRhs dx flux numFlux source recon uLoc u i =
      -dx⁻¹ • (numFlux (recon u i (cellRightEdge dx i))
          (recon u (i + 1) (cellLeftEdge dx (i + 1))) (cellRightEdge dx i) -
        flux (uLoc i (cellRightEdge dx i)) (cellRightEdge dx i) -
        (numFlux (recon u (i - 1) (cellRightEdge dx (i - 1)))
            (recon u i (cellLeftEdge dx i)) (cellLeftEdge dx i) -
          flux (uLoc i (cellLeftEdge dx i)) (cellLeftEdge dx i)) -
        ∫ x in cellLeftEdge dx i..cellRightEdge dx i,
          (source (recon u i x) x - source (uLoc i x) x)) := by rfl

section Banach
variable [CompleteSpace E]

/-- Well-balanced semi-discrete equilibrium theorem on a real Banach space $E$: if $\Delta x > 0$,
`numFlux` is consistent with `flux`, `uStar` is a stationary balance solution on $\Omega \supseteq
[x_{i-1/2}, x_{i+1/2}]$ with interval-integrable source, and `recon u` recovers the outer traces of
`uStar` at $x_{i\mp 1/2}$ and `uStar` throughout $[x_{i-1/2}, x_{i+1/2}]$, then
`balanceLawRhs dx numFlux source recon u i = 0`. -/
theorem balanceLawRhs_eq_zero_of_stationary {dx : ℝ} (hdx : 0 < dx)
    {flux : E → ℝ → E} {numFlux : E → E → ℝ → E} {source : E → ℝ → E}
    {Ω : Set ℝ} {uStar : ℝ → E} {recon : (ℤ → E) → ℤ → ℝ → E} {u : ℤ → E} {i : ℤ}
    (hcons : IsConsistentSpatialFlux flux numFlux)
    (hstat : IsStationaryBalanceSolution flux source Ω uStar)
    (hΩ : Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ⊆ Ω)
    (hint : IntervalIntegrable (fun x ↦ source (uStar x) x) MeasureTheory.volume
      (cellLeftEdge dx i) (cellRightEdge dx i))
    (hL : recon u (i - 1) (cellRightEdge dx (i - 1)) = uStar (cellLeftEdge dx i))
    (hR : recon u (i + 1) (cellLeftEdge dx (i + 1)) = uStar (cellRightEdge dx i))
    (hI : ∀ x ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i), recon u i x = uStar x) :
    balanceLawRhs dx numFlux source recon u i = 0 := by
  have hle : cellLeftEdge dx i ≤ cellRightEdge dx i := (cellLeftEdge_lt_cellRightEdge hdx i).le
  have hLi : recon u i (cellLeftEdge dx i) = uStar (cellLeftEdge dx i) :=
    hI (cellLeftEdge dx i) ⟨le_rfl, hle⟩
  have hRi : recon u i (cellRightEdge dx i) = uStar (cellRightEdge dx i) :=
    hI (cellRightEdge dx i) ⟨hle, le_rfl⟩
  have hint_eq : (∫ x in cellLeftEdge dx i..cellRightEdge dx i, source (recon u i x) x) =
      ∫ x in cellLeftEdge dx i..cellRightEdge dx i, source (uStar x) x :=
    intervalIntegral.integral_congr fun x hx ↦ by rw [hI x (Set.uIcc_of_le hle ▸ hx)]
  rw [balanceLawRhs_def, hL, hR, hLi, hRi, hcons, hcons, hint_eq,
    integral_source_eq_flux_sub_of_isStationaryBalanceSolution hdx hΩ hstat hint, sub_self,
    smul_zero]

/-- Three-cell stencil corollary of `balanceLawRhs_eq_zero_of_stationary`: if `recon (avgOp uStar)`
recovers `uStar` on $[x_{j-1/2}, x_{j+1/2}]$ for $j \in \{i - 1, i, i + 1\}$, then
`balanceLawRhs dx numFlux source recon (avgOp uStar) i = 0`. -/
theorem balanceLawRhs_avgOp_eq_zero_of_stationary {dx : ℝ} (hdx : 0 < dx)
    {flux : E → ℝ → E} {numFlux : E → E → ℝ → E} {source : E → ℝ → E}
    {Ω : Set ℝ} {uStar : ℝ → E} {avgOp : (ℝ → E) → ℤ → E}
    {recon : (ℤ → E) → ℤ → ℝ → E} {i : ℤ}
    (hcons : IsConsistentSpatialFlux flux numFlux)
    (hstat : IsStationaryBalanceSolution flux source Ω uStar)
    (hΩ : Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ⊆ Ω)
    (hint : IntervalIntegrable (fun x ↦ source (uStar x) x) MeasureTheory.volume
      (cellLeftEdge dx i) (cellRightEdge dx i))
    (hrecon : ∀ j ∈ ({i - 1, i, i + 1} : Set ℤ),
      ∀ x ∈ Set.Icc (cellLeftEdge dx j) (cellRightEdge dx j),
        recon (avgOp uStar) j x = uStar x) :
    balanceLawRhs dx numFlux source recon (avgOp uStar) i = 0 := by
  have hedgeL : cellRightEdge dx (i - 1) = cellLeftEdge dx i := by
    simpa [sub_add_cancel] using cellRightEdge_eq_succ_cellLeftEdge dx (i - 1)
  have hedgeR : cellLeftEdge dx (i + 1) = cellRightEdge dx i :=
    (cellRightEdge_eq_succ_cellLeftEdge dx i).symm
  refine balanceLawRhs_eq_zero_of_stationary hdx hcons hstat hΩ hint ?_ ?_ (hrecon i (by simp))
  · exact hedgeL ▸ hrecon (i - 1) (by simp) _ ⟨(cellLeftEdge_lt_cellRightEdge hdx _).le, le_rfl⟩
  · exact hedgeR ▸ hrecon (i + 1) (by simp) _ ⟨le_rfl, (cellLeftEdge_lt_cellRightEdge hdx _).le⟩

/-- Exact algebraic equivalence between `subtractedBalanceLawRhs` and `balanceLawRhs` on a real
Banach space whenever $\Delta x > 0$, `uLoc i` is a stationary balance solution on
$[x_{i-1/2}, x_{i+1/2}]$, and both reconstructed and local sources are interval-integrable. -/
theorem subtractedBalanceLawRhs_eq_balanceLawRhs {dx : ℝ} (hdx : 0 < dx)
    {flux : E → ℝ → E} {numFlux : E → E → ℝ → E} {source : E → ℝ → E}
    {recon : (ℤ → E) → ℤ → ℝ → E} {uLoc : ℤ → ℝ → E} {u : ℤ → E} {i : ℤ}
    (hstat : IsStationaryBalanceSolution flux source
      (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i)) (uLoc i))
    (hint_recon : IntervalIntegrable (fun x ↦ source (recon u i x) x) MeasureTheory.volume
      (cellLeftEdge dx i) (cellRightEdge dx i))
    (hint_loc : IntervalIntegrable (fun x ↦ source (uLoc i x) x) MeasureTheory.volume
      (cellLeftEdge dx i) (cellRightEdge dx i)) :
    subtractedBalanceLawRhs dx flux numFlux source recon uLoc u i =
      balanceLawRhs dx numFlux source recon u i := by
  rw [subtractedBalanceLawRhs_def, balanceLawRhs_def,
    intervalIntegral.integral_sub hint_recon hint_loc,
    integral_source_eq_flux_sub_of_isStationaryBalanceSolution hdx Set.Subset.rfl hstat hint_loc]
  congr 1; abel

end Banach
end ExactAndSubtractedSemidiscrete

/-! ### Unit-Interval Quadrature Cell Averages and Subtracted Quadrature Schemes -/

section QuadratureSemidiscrete

/-- Affine map $x_{i, \xi} = x_{i-1/2} + \Delta x\,\xi$ transporting a unit-interval quadrature
node $\xi \in [0, 1]$ to cell $i \in \mathbb{Z}$. -/
noncomputable def cellQuadNode (dx : ℝ) (i : ℤ) (ξ : ℝ) : ℝ := cellLeftEdge dx i + dx * ξ

/-- Definitional unfolding of `cellQuadNode`. -/
theorem cellQuadNode_def (dx : ℝ) (i : ℤ) (ξ : ℝ) :
    cellQuadNode dx i ξ = cellLeftEdge dx i + dx * ξ := by rfl

@[simp, grind =] theorem cellQuadNode_zero (dx : ℝ) (i : ℤ) :
    cellQuadNode dx i 0 = cellLeftEdge dx i := by rw [cellQuadNode_def, mul_zero, add_zero]

@[simp, grind =] theorem cellQuadNode_one (dx : ℝ) (i : ℤ) :
    cellQuadNode dx i 1 = cellRightEdge dx i := by
  have hsub := cellRightEdge_sub_cellLeftEdge dx i
  rw [cellQuadNode_def]; linarith

/-- At reference midpoint $\xi = 1 / 2$, `cellQuadNode` equals `cellCenter`. -/
theorem cellQuadNode_half_eq_cellCenter (dx : ℝ) (i : ℤ) :
    cellQuadNode dx i (1 / 2) = cellCenter dx i := by
  rw [cellQuadNode_def, cellLeftEdge_def, cellCenter_def]; ring

/-- For $\Delta x \ge 0$, every node $\xi \in [0, 1]$ maps into $[x_{i-1/2}, x_{i+1/2}]$. -/
theorem cellQuadNode_mem_Icc {dx ξ : ℝ} (hdx : 0 ≤ dx) (hξ : ξ ∈ Set.Icc 0 1) (i : ℤ) :
    cellQuadNode dx i ξ ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) := by
  rw [cellQuadNode_def, Set.mem_Icc]
  have hsub := cellRightEdge_sub_cellLeftEdge dx i
  exact ⟨by linarith [mul_nonneg hdx hξ.1], by nlinarith [hξ.2]⟩

section Module
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Unit-interval quadrature approximation $\sum_{l=0}^{m-1} \omega_l\,f(x_{i, \xi_l})$ to the cell
average of $f : \mathbb{R} \to E$ on cell $i$. -/
noncomputable def cellQuadAvg {m : ℕ} (dx : ℝ) (weights nodes : Fin m → ℝ) (f : ℝ → E)
    (i : ℤ) : E :=
  ∑ l : Fin m, weights l • f (cellQuadNode dx i (nodes l))

/-- Definitional unfolding of `cellQuadAvg`. -/
theorem cellQuadAvg_def {m : ℕ} (dx : ℝ) (weights nodes : Fin m → ℝ) (f : ℝ → E) (i : ℤ) :
    cellQuadAvg dx weights nodes f i =
      ∑ l : Fin m, weights l • f (cellQuadNode dx i (nodes l)) := by rfl

@[simp, grind =] theorem cellQuadAvg_zero {m : ℕ} (dx : ℝ) (weights nodes : Fin m → ℝ) (i : ℤ) :
    cellQuadAvg dx weights nodes (fun _ ↦ (0 : E)) i = 0 := by simp [cellQuadAvg_def]

/-- Additivity of `cellQuadAvg` in the integrand. -/
theorem cellQuadAvg_add {m : ℕ} (dx : ℝ) (weights nodes : Fin m → ℝ) (f g : ℝ → E) (i : ℤ) :
    cellQuadAvg dx weights nodes (fun x ↦ f x + g x) i =
      cellQuadAvg dx weights nodes f i + cellQuadAvg dx weights nodes g i := by
  rw [cellQuadAvg_def, cellQuadAvg_def, cellQuadAvg_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_add _ _ _

/-- Subtraction preservation of `cellQuadAvg` in the integrand. -/
theorem cellQuadAvg_sub {m : ℕ} (dx : ℝ) (weights nodes : Fin m → ℝ) (f g : ℝ → E) (i : ℤ) :
    cellQuadAvg dx weights nodes (fun x ↦ f x - g x) i =
      cellQuadAvg dx weights nodes f i - cellQuadAvg dx weights nodes g i := by
  rw [cellQuadAvg_def, cellQuadAvg_def, cellQuadAvg_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_sub _ _ _

/-- Real scalar homogeneity of `cellQuadAvg`. -/
theorem cellQuadAvg_smul {m : ℕ} (dx : ℝ) (weights nodes : Fin m → ℝ) (c : ℝ) (f : ℝ → E)
    (i : ℤ) :
    cellQuadAvg dx weights nodes (fun x ↦ c • f x) i =
      c • cellQuadAvg dx weights nodes f i := by
  rw [cellQuadAvg_def, cellQuadAvg_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- Constant-function exactness of `cellQuadAvg` whenever the quadrature weights sum to $1$. -/
theorem cellQuadAvg_const {m : ℕ} (dx : ℝ) {weights : Fin m → ℝ} (nodes : Fin m → ℝ)
    (hw : (∑ l : Fin m, weights l) = 1) (c : E) (i : ℤ) :
    cellQuadAvg dx weights nodes (fun _ ↦ c) i = c := by
  rw [cellQuadAvg_def, ← Finset.sum_smul, hw, one_smul]

/-- Quadrature-discretized subtracted semi-discrete balance-law operator on cell $i \in \mathbb{Z}$
using unit-interval quadrature weights and nodes `(weights, nodes)`. -/
noncomputable def quadBalanceLawRhs {m : ℕ} (dx : ℝ) (flux : E → ℝ → E)
    (numFlux : E → E → ℝ → E) (source : E → ℝ → E) (weights nodes : Fin m → ℝ)
    (recon : (ℤ → E) → ℤ → ℝ → E) (uLoc : ℤ → ℝ → E) (u : ℤ → E) (i : ℤ) : E :=
  -dx⁻¹ • (numFlux (recon u i (cellRightEdge dx i))
      (recon u (i + 1) (cellLeftEdge dx (i + 1))) (cellRightEdge dx i) -
    flux (uLoc i (cellRightEdge dx i)) (cellRightEdge dx i) -
    (numFlux (recon u (i - 1) (cellRightEdge dx (i - 1)))
        (recon u i (cellLeftEdge dx i)) (cellLeftEdge dx i) -
      flux (uLoc i (cellLeftEdge dx i)) (cellLeftEdge dx i)) -
    dx • ∑ l : Fin m, weights l •
      (source (recon u i (cellQuadNode dx i (nodes l))) (cellQuadNode dx i (nodes l)) -
        source (uLoc i (cellQuadNode dx i (nodes l))) (cellQuadNode dx i (nodes l))))

/-- Definitional unfolding of `quadBalanceLawRhs`. -/
theorem quadBalanceLawRhs_def {m : ℕ} (dx : ℝ) (flux : E → ℝ → E)
    (numFlux : E → E → ℝ → E) (source : E → ℝ → E) (weights nodes : Fin m → ℝ)
    (recon : (ℤ → E) → ℤ → ℝ → E) (uLoc : ℤ → ℝ → E) (u : ℤ → E) (i : ℤ) :
    quadBalanceLawRhs dx flux numFlux source weights nodes recon uLoc u i =
      -dx⁻¹ • (numFlux (recon u i (cellRightEdge dx i))
          (recon u (i + 1) (cellLeftEdge dx (i + 1))) (cellRightEdge dx i) -
        flux (uLoc i (cellRightEdge dx i)) (cellRightEdge dx i) -
        (numFlux (recon u (i - 1) (cellRightEdge dx (i - 1)))
            (recon u i (cellLeftEdge dx i)) (cellLeftEdge dx i) -
          flux (uLoc i (cellLeftEdge dx i)) (cellLeftEdge dx i)) -
        dx • ∑ l : Fin m, weights l •
          (source (recon u i (cellQuadNode dx i (nodes l))) (cellQuadNode dx i (nodes l)) -
            source (uLoc i (cellQuadNode dx i (nodes l))) (cellQuadNode dx i (nodes l)))) := by rfl

/-- Quadrature-independent well-balancedness of `quadBalanceLawRhs`: for arbitrary $m \in
\mathbb{N}$ and arbitrary weights and nodes (with no quadrature exactness hypothesis), if `numFlux`
is consistent with `flux`, the interface traces of `uLoc i` and `recon u` match `uStar`, and
`recon u i` agrees with `uLoc i` at each quadrature node, then `quadBalanceLawRhs ... = 0`. -/
theorem quadBalanceLawRhs_eq_zero_of_stationary {m : ℕ} {dx : ℝ}
    {flux : E → ℝ → E} {numFlux : E → E → ℝ → E} {source : E → ℝ → E}
    (weights nodes : Fin m → ℝ) {recon : (ℤ → E) → ℤ → ℝ → E}
    {uLoc : ℤ → ℝ → E} {uStar : ℝ → E} {u : ℤ → E} {i : ℤ}
    (hcons : IsConsistentSpatialFlux flux numFlux)
    (hLocL : uLoc i (cellLeftEdge dx i) = uStar (cellLeftEdge dx i))
    (hLocR : uLoc i (cellRightEdge dx i) = uStar (cellRightEdge dx i))
    (hRecLm : recon u (i - 1) (cellRightEdge dx (i - 1)) = uStar (cellLeftEdge dx i))
    (hRecLp : recon u i (cellLeftEdge dx i) = uStar (cellLeftEdge dx i))
    (hRecRm : recon u i (cellRightEdge dx i) = uStar (cellRightEdge dx i))
    (hRecRp : recon u (i + 1) (cellLeftEdge dx (i + 1)) = uStar (cellRightEdge dx i))
    (hNodes : ∀ l : Fin m,
      recon u i (cellQuadNode dx i (nodes l)) = uLoc i (cellQuadNode dx i (nodes l))) :
    quadBalanceLawRhs dx flux numFlux source weights nodes recon uLoc u i = 0 := by
  have hsum : (∑ l : Fin m, weights l •
      (source (recon u i (cellQuadNode dx i (nodes l))) (cellQuadNode dx i (nodes l)) -
        source (uLoc i (cellQuadNode dx i (nodes l))) (cellQuadNode dx i (nodes l)))) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by rw [hNodes l, sub_self, smul_zero]
  rw [quadBalanceLawRhs_def, hLocL, hLocR, hRecLm, hRecLp, hRecRm, hRecRp, hcons, hcons, hsum]
  simp only [sub_self, smul_zero]

/-- First-order well-balanced flux-difference semi-discrete operator driven purely by interface
flux differences against local stationary states `uLoc`. -/
noncomputable def firstOrderWbRhs (dx : ℝ) (flux : E → ℝ → E) (numFlux : E → E → ℝ → E)
    (uLoc : ℤ → ℝ → E) (i : ℤ) : E :=
  -dx⁻¹ • (numFlux (uLoc i (cellRightEdge dx i))
      (uLoc (i + 1) (cellLeftEdge dx (i + 1))) (cellRightEdge dx i) -
    flux (uLoc i (cellRightEdge dx i)) (cellRightEdge dx i) -
    (numFlux (uLoc (i - 1) (cellRightEdge dx (i - 1)))
        (uLoc i (cellLeftEdge dx i)) (cellLeftEdge dx i) -
      flux (uLoc i (cellLeftEdge dx i)) (cellLeftEdge dx i)))

/-- Definitional unfolding of `firstOrderWbRhs`. -/
theorem firstOrderWbRhs_def (dx : ℝ) (flux : E → ℝ → E) (numFlux : E → E → ℝ → E)
    (uLoc : ℤ → ℝ → E) (i : ℤ) :
    firstOrderWbRhs dx flux numFlux uLoc i =
      -dx⁻¹ • (numFlux (uLoc i (cellRightEdge dx i))
          (uLoc (i + 1) (cellLeftEdge dx (i + 1))) (cellRightEdge dx i) -
        flux (uLoc i (cellRightEdge dx i)) (cellRightEdge dx i) -
        (numFlux (uLoc (i - 1) (cellRightEdge dx (i - 1)))
            (uLoc i (cellLeftEdge dx i)) (cellLeftEdge dx i) -
          flux (uLoc i (cellLeftEdge dx i)) (cellLeftEdge dx i))) := by rfl

/-- Whenever `recon u j = uLoc j` for every cell $j \in \mathbb{Z}$, `quadBalanceLawRhs` reduces
identically to `firstOrderWbRhs` without any quadrature source contribution. -/
theorem quadBalanceLawRhs_eq_firstOrderWbRhs {m : ℕ} (dx : ℝ) (flux : E → ℝ → E)
    (numFlux : E → E → ℝ → E) (source : E → ℝ → E) (weights nodes : Fin m → ℝ)
    {recon : (ℤ → E) → ℤ → ℝ → E} {uLoc : ℤ → ℝ → E} {u : ℤ → E}
    (hrecon : ∀ j, recon u j = uLoc j) (i : ℤ) :
    quadBalanceLawRhs dx flux numFlux source weights nodes recon uLoc u i =
      firstOrderWbRhs dx flux numFlux uLoc i := by
  simp only [quadBalanceLawRhs_def, firstOrderWbRhs_def, hrecon, sub_self, smul_zero,
    Finset.sum_const_zero, sub_zero]

/-- Equilibrium vanishing of `firstOrderWbRhs`: if `numFlux` is consistent with `flux` and the
local stationary states `uLoc` match across both interfaces of cell $i$, then
`firstOrderWbRhs dx flux numFlux uLoc i = 0`. -/
theorem firstOrderWbRhs_eq_zero_of_stationary {dx : ℝ}
    {flux : E → ℝ → E} {numFlux : E → E → ℝ → E} {uLoc : ℤ → ℝ → E} {i : ℤ}
    (hcons : IsConsistentSpatialFlux flux numFlux)
    (hL : uLoc (i - 1) (cellRightEdge dx (i - 1)) = uLoc i (cellLeftEdge dx i))
    (hR : uLoc i (cellRightEdge dx i) = uLoc (i + 1) (cellLeftEdge dx (i + 1))) :
    firstOrderWbRhs dx flux numFlux uLoc i = 0 := by
  rw [firstOrderWbRhs_def, hL, ← hR, hcons, hcons]
  simp only [sub_self, smul_zero]

end Module
end QuadratureSemidiscrete

/-! ### Castro–Gallardo–López–Parés (CGLP) Fluctuation Reconstruction -/

section CglpReconstruction
section Group
variable {E : Type*} [AddCommGroup E]

/-- Castro–Gallardo–López–Parés (CGLP) fluctuation reconstruction on cell $i$ at $x \in \mathbb{R}$:
combines a local stationary approximation `uLoc u i` with a standard reconstruction `stdRecon`
applied to the discrete fluctuations `j ↦ u j - avgOp (uLoc u i) j`. -/
def cglpRecon (avgOp : (ℝ → E) → ℤ → E) (uLoc : (ℤ → E) → ℤ → ℝ → E)
    (stdRecon : (ℤ → E) → ℤ → ℝ → E) (u : ℤ → E) (i : ℤ) (x : ℝ) : E :=
  uLoc u i x + stdRecon (fun j ↦ u j - avgOp (uLoc u i) j) i x

/-- Definitional unfolding of `cglpRecon`. -/
theorem cglpRecon_def (avgOp : (ℝ → E) → ℤ → E) (uLoc : (ℤ → E) → ℤ → ℝ → E)
    (stdRecon : (ℤ → E) → ℤ → ℝ → E) (u : ℤ → E) (i : ℤ) (x : ℝ) :
    cglpRecon avgOp uLoc stdRecon u i x =
      uLoc u i x + stdRecon (fun j ↦ u j - avgOp (uLoc u i) j) i x := by rfl

/-- Exact stationary recovery of `cglpRecon`: if `uLoc (avgOp uStar) i = uStar` and `stdRecon` maps
the identically zero grid profile to $0$ at $(i, x)$, then `cglpRecon` recovers `uStar x`. -/
theorem cglpRecon_eq_of_zero_fluctuation {avgOp : (ℝ → E) → ℤ → E}
    {uLoc : (ℤ → E) → ℤ → ℝ → E} {stdRecon : (ℤ → E) → ℤ → ℝ → E}
    {uStar : ℝ → E} {i : ℤ} {x : ℝ}
    (hLoc : uLoc (avgOp uStar) i = uStar) (hStd : stdRecon 0 i x = 0) :
    cglpRecon avgOp uLoc stdRecon (avgOp uStar) i x = uStar x := by
  have hfluct : (fun j ↦ avgOp uStar j - avgOp uStar j) = (0 : ℤ → E) := funext fun _ ↦ sub_self _
  rw [cglpRecon_def, hLoc, hfluct, hStd, add_zero]

/-- First-order reduction of `cglpRecon`: for piecewise-constant standard reconstruction
`(w, j, _) ↦ w j`, whenever `avgOp (uLoc u i) i = u i`, `cglpRecon` reduces identically to
`uLoc u i x`. -/
theorem cglpRecon_const_stdRecon_eq_uLoc {avgOp : (ℝ → E) → ℤ → E}
    {uLoc : (ℤ → E) → ℤ → ℝ → E} {u : ℤ → E} {i : ℤ}
    (hLoc : avgOp (uLoc u i) i = u i) (x : ℝ) :
    cglpRecon avgOp uLoc (fun w j _ ↦ w j) u i x = uLoc u i x := by
  simp only [cglpRecon_def, hLoc, sub_self, add_zero]

/-- Cell-functional conservation of `cglpRecon`: if `avgOp (·) i` is additive and `stdRecon` is
conservative on cell $i$ (`∀ w, avgOp (stdRecon w i) i = w i`), then
`avgOp (cglpRecon avgOp uLoc stdRecon u i) i = u i`. -/
theorem avgOp_cglpRecon_eq {avgOp : (ℝ → E) → ℤ → E}
    {uLoc : (ℤ → E) → ℤ → ℝ → E} {stdRecon : (ℤ → E) → ℤ → ℝ → E} {u : ℤ → E} {i : ℤ}
    (hAdd : ∀ f g, avgOp (fun x ↦ f x + g x) i = avgOp f i + avgOp g i)
    (hCons : ∀ w, avgOp (stdRecon w i) i = w i) :
    avgOp (cglpRecon avgOp uLoc stdRecon u i) i = u i := by
  change avgOp (fun x ↦ uLoc u i x + stdRecon (fun j ↦ u j - avgOp (uLoc u i) j) i x) i = u i
  rw [hAdd, hCons, add_sub_cancel]

/-- Cell-functional conservation of `cglpRecon` when `avgOp (uLoc u i) i = u i` and `stdRecon` has
zero cell functional on fluctuations vanishing at cell $i$. -/
theorem avgOp_cglpRecon_eq_of_avgOp_uLoc {avgOp : (ℝ → E) → ℤ → E}
    {uLoc : (ℤ → E) → ℤ → ℝ → E} {stdRecon : (ℤ → E) → ℤ → ℝ → E} {u : ℤ → E} {i : ℤ}
    (hAdd : ∀ f g, avgOp (fun x ↦ f x + g x) i = avgOp f i + avgOp g i)
    (hLoc : avgOp (uLoc u i) i = u i)
    (hZero : ∀ w : ℤ → E, w i = 0 → avgOp (stdRecon w i) i = 0) :
    avgOp (cglpRecon avgOp uLoc stdRecon u i) i = u i := by
  change avgOp (fun x ↦ uLoc u i x + stdRecon (fun j ↦ u j - avgOp (uLoc u i) j) i x) i = u i
  rw [hAdd, hZero _ (by rw [hLoc, sub_self]), hLoc, add_zero]

/-- Exact CGLP fluctuation error identity: if `avgOp` preserves subtraction, then the reconstruction
error of `cglpRecon` on any profile `v : ℝ → E` equals the standard reconstruction error on the
local fluctuation `y ↦ v y - uLoc (avgOp v) i y`. -/
theorem cglpRecon_sub_eq {avgOp : (ℝ → E) → ℤ → E}
    {uLoc : (ℤ → E) → ℤ → ℝ → E} {stdRecon : (ℤ → E) → ℤ → ℝ → E}
    (hSub : ∀ f g j, avgOp (fun y ↦ f y - g y) j = avgOp f j - avgOp g j)
    (v : ℝ → E) (i : ℤ) (x : ℝ) :
    cglpRecon avgOp uLoc stdRecon (avgOp v) i x - v x =
      stdRecon (avgOp (fun y ↦ v y - uLoc (avgOp v) i y)) i x -
        (v x - uLoc (avgOp v) i x) := by
  have harg : (fun j ↦ avgOp v j - avgOp (uLoc (avgOp v) i) j) =
      avgOp (fun y ↦ v y - uLoc (avgOp v) i y) :=
    funext fun j ↦ (hSub v (uLoc (avgOp v) i) j).symm
  rw [cglpRecon_def, harg]; abel

end Group

/-- High-order accuracy transfer for `cglpRecon`: on any normed additive group $E$, if `avgOp`
preserves subtraction, then any $C\,\Delta x^p$ error bound for `stdRecon` on the local fluctuation
transfers directly to `cglpRecon`. -/
theorem norm_cglpRecon_sub_le {E : Type*} [NormedAddCommGroup E]
    {avgOp : (ℝ → E) → ℤ → E} {uLoc : (ℤ → E) → ℤ → ℝ → E}
    {stdRecon : (ℤ → E) → ℤ → ℝ → E} {v : ℝ → E} {i : ℤ} {x C dx : ℝ} {p : ℕ}
    (hSub : ∀ f g j, avgOp (fun y ↦ f y - g y) j = avgOp f j - avgOp g j)
    (hAcc : ‖stdRecon (avgOp (fun y ↦ v y - uLoc (avgOp v) i y)) i x -
      (v x - uLoc (avgOp v) i x)‖ ≤ C * dx ^ p) :
    ‖cglpRecon avgOp uLoc stdRecon (avgOp v) i x - v x‖ ≤ C * dx ^ p := by
  rw [cglpRecon_sub_eq hSub]; exact hAcc

end CglpReconstruction

/-! ### Strong-Stability-Preserving Runge–Kutta Equilibrium Preservation -/

section SspEquilibrium
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Forward Euler preserves any discrete equilibrium $u^\star \in V$ satisfying $L(u^\star) = 0$. -/
theorem forwardEulerStep_eq_of_zero {L : V → V} {uStar : V} (hEq : L uStar = 0) (dt : ℝ) :
    forwardEulerStep L dt uStar = uStar := by
  rw [forwardEulerStep_apply, hEq, smul_zero, add_zero]

/-- Any $s$-stage Shu–Osher Runge–Kutta recursion whose stage rows satisfy
$\sum_{k=0}^{i-1} \alpha_{i, k} = 1$ ($1 \le i \le s$) preserves any equilibrium $L(u^\star) = 0$
across all stages $0 \le i \le s$. -/
theorem shuOsherStages_eq_of_zero {α β : ℕ → ℕ → ℝ} {L : V → V} {uStar : V} {s : ℕ}
    (hα : ∀ i, 1 ≤ i → i ≤ s → (∑ k : Fin i, α i k) = 1)
    (hEq : L uStar = 0) (dt : ℝ) :
    ∀ i ≤ s, shuOsherStages α β L dt uStar i = uStar := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => exact shuOsherStages_zero α β L dt uStar
    | succ m =>
      rw [shuOsherStages_succ]
      have hsum : (∑ k : Fin (m + 1),
          (α (m + 1) k • shuOsherStages α β L dt uStar k +
            (dt * β (m + 1) k) • L (shuOsherStages α β L dt uStar k))) =
          ∑ k : Fin (m + 1), α (m + 1) k • uStar :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [ih k k.2 (k.2.le.trans hi), hEq, smul_zero, add_zero]
      rw [hsum, ← Finset.sum_smul, hα (m + 1) (Nat.succ_pos m) hi, one_smul]

/-- Convex-combination coefficients $\alpha_{i, k}$ of the optimal 2-stage, 2nd-order Heun Strong
Stability Preserving Runge–Kutta scheme. -/
noncomputable def shuOsherRk2Alpha : ℕ → ℕ → ℝ
  | 1, 0 => 1 | 2, 0 => 1 / 2 | 2, 1 => 1 / 2 | _, _ => 0

/-- Forward-Euler coefficients $\beta_{i, k}$ of the optimal 2-stage, 2nd-order Heun Strong
Stability Preserving Runge–Kutta scheme. -/
noncomputable def shuOsherRk2Beta : ℕ → ℕ → ℝ
  | 1, 0 => 1 | 2, 1 => 1 / 2 | _, _ => 0

@[simp, grind =] theorem shuOsherRk2Alpha_one_zero : shuOsherRk2Alpha 1 0 = 1 := by rfl

@[simp, grind =] theorem shuOsherRk2Alpha_two_zero : shuOsherRk2Alpha 2 0 = 1 / 2 := by rfl

@[simp, grind =] theorem shuOsherRk2Alpha_two_one : shuOsherRk2Alpha 2 1 = 1 / 2 := by rfl

@[simp, grind =] theorem shuOsherRk2Beta_one_zero : shuOsherRk2Beta 1 0 = 1 := by rfl

@[simp, grind =] theorem shuOsherRk2Beta_two_zero : shuOsherRk2Beta 2 0 = 0 := by rfl

@[simp, grind =] theorem shuOsherRk2Beta_two_one : shuOsherRk2Beta 2 1 = 1 / 2 := by rfl

private lemma shuOsherRk2_coeff_props (i k : ℕ) :
    0 ≤ shuOsherRk2Alpha i k ∧ 0 ≤ shuOsherRk2Beta i k ∧
      shuOsherRk2Beta i k ≤ shuOsherRk2Alpha i k := by
  match i, k with
  | 1, 0 | 2, 0 | 2, 1 => norm_num [shuOsherRk2Alpha, shuOsherRk2Beta]
  | 0, _ | 1, _ + 1 | 2, _ + 2 | _ + 3, _ => simp [shuOsherRk2Alpha, shuOsherRk2Beta]

/-- Unit stage row-sum property of `shuOsherRk2Alpha` for stages $1 \le i \le 2$. -/
theorem shuOsherRk2Alpha_sum_eq_one {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2) :
    (∑ k : Fin i, shuOsherRk2Alpha i k) = 1 := by
  interval_cases i
  · simp
  · simp [Fin.sum_univ_two]; norm_num

/-- Optimal 2-stage, 2nd-order Heun SSP Runge–Kutta strong stability: under $0 \le \Delta t \le
\tau_{\mathrm{FE}}$, all stages $0 \le i \le 2$ (and in particular $i = 2$) preserve any convex
functional $J : V \to \mathbb{R}$ stabilized by Forward Euler on $[0, \tau_{\mathrm{FE}}]$. -/
theorem shuOsherRk2_strong_stability {J : V → ℝ} {L : V → V} {τ_FE Δt : ℝ} (u₀ : V)
    (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : V, J (forwardEulerStep L τ u) ≤ J u)
    (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ τ_FE) :
    (∀ i ≤ 2, J (shuOsherStages shuOsherRk2Alpha shuOsherRk2Beta L Δt u₀ i) ≤ J u₀) ∧
      J (shuOsherStages shuOsherRk2Alpha shuOsherRk2Beta L Δt u₀ 2) ≤ J u₀ := by
  have hall : ∀ i ≤ 2, J (shuOsherStages shuOsherRk2Alpha shuOsherRk2Beta L Δt u₀ i) ≤ J u₀ :=
    gottlieb_shu_osher_ssp u₀ hJ hFE
      (fun i _ _ k ↦ (shuOsherRk2_coeff_props i k).1)
      (fun _ hi1 hi2 ↦ shuOsherRk2Alpha_sum_eq_one hi1 hi2)
      (fun i _ _ k ↦ (shuOsherRk2_coeff_props i k).2.1) hΔt_nonneg
      (fun i _ _ k ↦ (mul_le_mul_of_nonneg_right hΔt_le (shuOsherRk2_coeff_props i k).2.1).trans
        (mul_le_mul_of_nonneg_left (shuOsherRk2_coeff_props i k).2.2 (hΔt_nonneg.trans hΔt_le)))
  exact ⟨hall, hall 2 le_rfl⟩

/-- Stagewise equilibrium preservation for the optimal 2-stage, 2nd-order SSP Runge–Kutta scheme:
if $L(u^\star) = 0$, then every stage $0 \le i \le 2$ equals $u^\star$. -/
theorem shuOsherStages_rk2_eq_of_zero {L : V → V} {uStar : V} (hEq : L uStar = 0) (dt : ℝ)
    {i : ℕ} (hi : i ≤ 2) :
    shuOsherStages shuOsherRk2Alpha shuOsherRk2Beta L dt uStar i = uStar :=
  shuOsherStages_eq_of_zero (fun _ hi1 hi2 ↦ shuOsherRk2Alpha_sum_eq_one hi1 hi2) hEq dt i hi

/-- Multi-step rollout equilibrium preservation for the optimal 2-stage, 2nd-order SSP Runge–Kutta
scheme over any number of time steps $n \in \mathbb{N}$. -/
theorem shuOsherStages_rk2_iterate_eq_of_zero {L : V → V} {uStar : V} (hEq : L uStar = 0)
    (dt : ℝ) (n : ℕ) :
    (fun u ↦ shuOsherStages shuOsherRk2Alpha shuOsherRk2Beta L dt u 2)^[n] uStar = uStar := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [Function.iterate_succ_apply', ih, shuOsherStages_rk2_eq_of_zero hEq dt le_rfl]

/-- Stagewise equilibrium preservation for the optimal 3-stage, 3rd-order Shu–Osher SSP
Runge–Kutta scheme: if $L(u^\star) = 0$, then every stage $0 \le i \le 3$ equals $u^\star$. -/
theorem shuOsherStages_rk3_eq_of_zero {L : V → V} {uStar : V} (hEq : L uStar = 0) (dt : ℝ)
    {i : ℕ} (hi : i ≤ 3) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt uStar i = uStar := by
  have hsol := ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution L dt uStar)
  have h0 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt uStar 0 = uStar :=
    shuOsherStages_zero _ _ _ _ _
  have h1 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt uStar 1 = uStar := by
    have hs1 := (hsol 1).symm
    rw [Fin.sum_univ_three] at hs1
    simpa only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      shuOsherRK3Tableau_matrix_of_le (le_refl (1 : Fin 3)),
      shuOsherRK3Tableau_matrix_of_le (show (1 : Fin 3) ≤ 2 by decide),
      h0, hEq, smul_zero, zero_smul, add_zero] using hs1
  have h2 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt uStar 2 = uStar := by
    have hs2 := (hsol 2).symm
    rw [Fin.sum_univ_three] at hs2
    simpa only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      shuOsherRK3Tableau_matrix_of_le (le_refl (2 : Fin 3)),
      h0, h1, hEq, smul_zero, zero_smul, add_zero] using hs2
  interval_cases i
  · exact h0
  · exact h1
  · exact h2
  · rw [shuOsherStages_three_eq_stageOut, ButcherTableau.stageOut_apply, Fin.sum_univ_three]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      h0, h1, h2, hEq, smul_zero, add_zero]

/-- Multi-step rollout equilibrium preservation for the optimal 3-stage, 3rd-order Shu–Osher SSP
Runge–Kutta scheme over any number of time steps $n \in \mathbb{N}$. -/
theorem shuOsherStages_rk3_iterate_eq_of_zero {L : V → V} {uStar : V} (hEq : L uStar = 0)
    (dt : ℝ) (n : ℕ) :
    (fun u ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u 3)^[n] uStar = uStar := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [Function.iterate_succ_apply', ih, shuOsherStages_rk3_eq_of_zero hEq dt le_rfl]

end SspEquilibrium

/-! ### Exponential Balance-Law Equilibrium and Sharpness Witnesses -/

section ExponentialBalanceWitness

/-- The exponential profile $x \mapsto \mathrm{e}^x$ is a global stationary balance solution of the
inhomogeneous linear scalar balance law $\partial_t u + \partial_x u = u$ on $\mathbb{R}$. -/
theorem isStationaryBalanceSolution_exp :
    IsStationaryBalanceSolution (fun (u : ℝ) _ ↦ u) (fun u _ ↦ u) Set.univ Real.exp :=
  fun x _ ↦ ⟨Real.differentiableAt_exp, congrFun Real.deriv_exp x⟩

/-- Non-vacuity witness for `balanceLawRhs_eq_zero_of_stationary` and `cglpRecon`: on
$\partial_t u + \partial_x u = u$ at $\Delta x = 1$, $i = 0$, CGLP reconstruction built from local
exponential profiles $u_j\,\mathrm{e}^{x - x_j}$ and upwind flux $(u_L, u_R, x) \mapsto u_L$ yields
an identically zero semi-discrete residual on midpoint values $u_j = \mathrm{e}^{x_j}$. -/
theorem balanceLawRhs_exp_cglpRecon_eq_zero :
    let avgOp : (ℝ → ℝ) → ℤ → ℝ := fun f j ↦ f (cellCenter 1 j)
    let uLoc : (ℤ → ℝ) → ℤ → ℝ → ℝ := fun w j x ↦ w j * Real.exp (x - cellCenter 1 j)
    let recon : (ℤ → ℝ) → ℤ → ℝ → ℝ := cglpRecon avgOp uLoc (fun w j _ ↦ w j)
    balanceLawRhs 1 (fun uL _ _ ↦ uL) (fun u _ ↦ u) recon (avgOp Real.exp) 0 = 0 := by
  intro avgOp uLoc recon
  have hLoc_exp : ∀ j : ℤ, uLoc (avgOp Real.exp) j = Real.exp := fun j ↦
    funext fun x ↦ by dsimp only [uLoc, avgOp]; rw [← Real.exp_add, add_sub_cancel]
  refine balanceLawRhs_avgOp_eq_zero_of_stationary one_pos (fun _ _ ↦ rfl)
    isStationaryBalanceSolution_exp (Set.subset_univ _)
    (Real.continuous_exp.intervalIntegrable _ _)
    (fun j _ _ _ ↦ cglpRecon_eq_of_zero_fluctuation (hLoc_exp j) rfl)

/-- Non-vacuity witness for `firstOrderWbRhs_eq_zero_of_stationary`: the first-order
flux-difference scheme with local stationary profiles $u_j\,\mathrm{e}^{x - x_j}$ and upwind flux
vanishes identically on $u_j = \mathrm{e}^{x_j}$ at $\Delta x = 1$, $i = 0$. -/
theorem firstOrderWbRhs_exp_eq_zero :
    firstOrderWbRhs 1 (fun (u : ℝ) _ ↦ u) (fun uL _ _ ↦ uL)
      (fun j x ↦ Real.exp (cellCenter 1 j) * Real.exp (x - cellCenter 1 j)) 0 = 0 := by
  have hexp : ∀ j : ℤ, ∀ x : ℝ,
      Real.exp (cellCenter 1 j) * Real.exp (x - cellCenter 1 j) = Real.exp x :=
    fun _ _ ↦ by rw [← Real.exp_add, add_sub_cancel]
  refine firstOrderWbRhs_eq_zero_of_stationary (fun _ _ ↦ rfl) ?_ ?_
  · rw [hexp, hexp]; congr 1; simpa using cellRightEdge_eq_succ_cellLeftEdge 1 (-1)
  · rw [hexp, hexp]; congr 1; exact cellRightEdge_eq_succ_cellLeftEdge 1 0

/-- Exact evaluation of naive piecewise-constant `balanceLawRhs` (with upwind flux and
exact/midpoint cell source) on $\partial_t u + \partial_x u = u$ at $\Delta x = 1$, $i = 0$: the
residual equals $-(u_0 - u_{-1} - u_0) = u_{-1}$. -/
theorem balanceLawRhs_exp_piecewiseConst_eq_cellAverageInt (u : ℤ → ℝ) :
    balanceLawRhs 1 (fun uL _ _ ↦ uL) (fun v _ ↦ v) (fun w j _ ↦ w j) u 0 =
      -(u 0 - u (-1) - u 0) ∧ -(u 0 - u (-1) - u 0) = u (-1) := by
  refine ⟨?_, by ring⟩
  rw [balanceLawRhs_def, intervalIntegral.integral_const, cellRightEdge_sub_cellLeftEdge]
  simp only [inv_one, neg_smul, one_smul, zero_sub]

/-- The exact cell average $\bar{u}_{-1} = \int_{-3/2}^{-1/2} \mathrm{e}^x\,\mathrm{d}x$ of
$\mathrm{e}^x$ on cell $j = -1$ at unit mesh width $\Delta x = 1$ is strictly positive. -/
theorem cellAverageInt_exp_neg_one_pos : 0 < cellAverageInt 1 Real.exp (-1) := by
  rw [cellAverageInt_def, inv_one, one_smul,
    integral_source_eq_flux_sub_of_continuousOn one_pos (Set.subset_univ _)
      isStationaryBalanceSolution_exp Real.continuous_exp.continuousOn]
  exact sub_pos.mpr (Real.exp_lt_exp.mpr (cellLeftEdge_lt_cellRightEdge one_pos (-1)))

/-- Sharpness counterexample: naive first-order piecewise-constant reconstruction with consistent
upwind flux and exact/midpoint source integration fails to preserve the exact cell averages
`cellAverageInt 1 Real.exp` of the stationary solution $\mathrm{e}^x$ at $\Delta x = 1$, $i = 0$. -/
theorem balanceLawRhs_exp_piecewiseConst_ne_zero :
    balanceLawRhs 1 (fun uL _ _ ↦ uL) (fun v _ ↦ v) (fun w j _ ↦ w j)
      (cellAverageInt 1 Real.exp) 0 ≠ 0 := by
  obtain ⟨h1, h2⟩ := balanceLawRhs_exp_piecewiseConst_eq_cellAverageInt (cellAverageInt 1 Real.exp)
  rw [h1, h2]; exact cellAverageInt_exp_neg_one_pos.ne'

end ExponentialBalanceWitness

end NumericalAnalysis.FiniteVolume

