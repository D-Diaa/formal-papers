module

public import PaperLib.Analysis.PDE.HyperbolicGTV.Basic

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Bressan–Marson Generalized Tangent Vector Evolution System

This module develops the Bressan–Marson linearized evolution system for generalized tangent vectors
(GTVs) of one-dimensional hyperbolic conservation laws: the shifted tangent state
$w = v + \xi u_x$, the non-conservative and conservative linearized GTV PDEs and their equivalence
for $C^2$ fluxes via Schwarz Hessian symmetry, the shock-shift ODE, the transverse interface
conditions, the complete Bressan–Marson evolution system, and the rigorous one-sided perturbation
derivation of all four components from one-parameter families of perturbed shock solutions.

## Main declarations

- **Shifted tangent state and linearized GTV PDEs**:
  `shiftedGTV`, `SatisfiesLinearizedGTVEquation`, `SatisfiesConservativeLinearizedGTVEquation`,
  `satisfiesLinearizedGTVEquation_iff_conservative`.
- **Shock-shift ODE, interface conditions, and full evolution system**:
  `SatisfiesGTVShiftODE`, `SatisfiesGTVInterfaceCondition`, `SatisfiesBressanMarsonGTVSystem`.
- **One-sided and two-sided perturbation derivations**:
  `hasDerivWithinAt_trace_of_perturbed_shock`, `satisfiesGTVShiftODE_of_perturbed_speed_right`,
  `hasDerivAt_shiftODE_of_perturbed_speed`,
  `satisfiesGTVInterfaceCondition_of_perturbed_orthogonality_right`,
  `satisfiesGTVInterfaceCondition_of_perturbed_orthogonality`,
  `satisfiesLinearizedGTVEquation_of_perturbed_conservation`.
-/

public section

open Set Filter Topology
open PaperLib.Analysis.PDE.HyperbolicGTV

namespace PaperLib.PDE.HyperbolicGTV

/-! ### Section 1: Shifted Tangent State and Linearized GTV PDEs -/

section GTVEvolutionSystem

variable {n N : ℕ}

/-- Shifted generalized tangent vector $w = v + \xi u_x$ combining the Eulerian perturbation $v$
with the jump-shift advection term $\xi u_x$. -/
@[expose]
def shiftedGTV (v u_x : Fin n → ℝ) (ξ : ℝ) : Fin n → ℝ :=
  v + ξ • u_x

lemma shiftedGTV_def (v u_x : Fin n → ℝ) (ξ : ℝ) :
    shiftedGTV v u_x ξ = v + ξ • u_x := rfl

@[simp, grind =]
lemma shiftedGTV_apply (v u_x : Fin n → ℝ) (ξ : ℝ) (i : Fin n) :
    shiftedGTV v u_x ξ i = v i + ξ * u_x i := rfl

@[simp, grind =]
lemma shiftedGTV_zero_shift (v u_x : Fin n → ℝ) :
    shiftedGTV v u_x 0 = v := by
  simp [shiftedGTV]

@[simp, grind =]
lemma shiftedGTV_zero_field (u_x : Fin n → ℝ) (ξ : ℝ) :
    shiftedGTV 0 u_x ξ = ξ • u_x := by
  simp [shiftedGTV]

/-- Pointwise linearized GTV evolution PDE
$v_t + A(u) v_x + [DA(u)\, v] u_x = 0$ at $(t, x)$, pairing explicit differentiability hypotheses
for $v$, $u$, and every entry of $A$ at $u(t, x)$ with the componentwise differential identity. -/
@[expose]
def SatisfiesLinearizedGTVEquation (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (u v : ℝ → ℝ → Fin n → ℝ) (t x : ℝ) : Prop :=
  DifferentiableAt ℝ (fun s ↦ v s x) t ∧
  DifferentiableAt ℝ (fun y ↦ v t y) x ∧
  DifferentiableAt ℝ (fun y ↦ u t y) x ∧
  (∀ h j : Fin n, DifferentiableAt ℝ (fun z ↦ A z h j) (u t x)) ∧
  deriv (fun s ↦ v s x) t +
    (A (u t x)).mulVec (deriv (fun y ↦ v t y) x) +
    (fun h ↦ ∑ j : Fin n,
      fderiv ℝ (fun z ↦ A z h j) (u t x) (v t x) * deriv (fun y ↦ u t y) x j) = 0

@[grind =]
lemma satisfiesLinearizedGTVEquation_iff {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {u v : ℝ → ℝ → Fin n → ℝ} {t x : ℝ} :
    SatisfiesLinearizedGTVEquation A u v t x ↔
      DifferentiableAt ℝ (fun s ↦ v s x) t ∧
      DifferentiableAt ℝ (fun y ↦ v t y) x ∧
      DifferentiableAt ℝ (fun y ↦ u t y) x ∧
      (∀ h j : Fin n, DifferentiableAt ℝ (fun z ↦ A z h j) (u t x)) ∧
      deriv (fun s ↦ v s x) t +
        (A (u t x)).mulVec (deriv (fun y ↦ v t y) x) +
        (fun h ↦ ∑ j : Fin n,
          fderiv ℝ (fun z ↦ A z h j) (u t x) (v t x) * deriv (fun y ↦ u t y) x j) = 0 := Iff.rfl

/-- Pointwise conservative form of the linearized GTV evolution PDE:
$v_t + (A(u) v)_x = 0$ at $(t, x)$. -/
@[expose]
def SatisfiesConservativeLinearizedGTVEquation (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (u v : ℝ → ℝ → Fin n → ℝ) (t x : ℝ) : Prop :=
  DifferentiableAt ℝ (fun s ↦ v s x) t ∧
  DifferentiableAt ℝ (fun y ↦ (A (u t y)).mulVec (v t y)) x ∧
  deriv (fun s ↦ v s x) t + deriv (fun y ↦ (A (u t y)).mulVec (v t y)) x = 0

@[grind =]
lemma satisfiesConservativeLinearizedGTVEquation_iff
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {u v : ℝ → ℝ → Fin n → ℝ} {t x : ℝ} :
    SatisfiesConservativeLinearizedGTVEquation A u v t x ↔
      DifferentiableAt ℝ (fun s ↦ v s x) t ∧
      DifferentiableAt ℝ (fun y ↦ (A (u t y)).mulVec (v t y)) x ∧
      deriv (fun s ↦ v s x) t + deriv (fun y ↦ (A (u t y)).mulVec (v t y)) x = 0 := Iff.rfl

private lemma clm_apply_eq_sum_single' (L : (Fin n → ℝ) →L[ℝ] ℝ) (w : Fin n → ℝ) :
    L w = ∑ m : Fin n, L (Pi.single m 1) * w m := by
  have hw : w = ∑ m : Fin n, w m • Pi.single m (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  simp [map_sum, map_smul, mul_comm]

private lemma differentiableAt_jacobianMatrix_entry {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {G : Set (Fin n → ℝ)} {z₀ : Fin n → ℝ} (hG : IsOpen G) (hf : ContDiffOn ℝ 2 f G)
    (hz₀ : z₀ ∈ G) (h j : Fin n) :
    DifferentiableAt ℝ (fun z ↦ jacobianMatrix f z h j) z₀ := by
  have hfh : ContDiffOn ℝ 2 (fun z ↦ f z h) G := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℝ) h).contDiff.comp_contDiffOn hf
  have hentry : ContDiffOn ℝ 1 (fun z ↦ jacobianMatrix f z h j) G := by
    simpa [Function.comp_def, jacobianMatrix_apply] using
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single (M := fun _ : Fin n ↦ ℝ) j (1 : ℝ))).contDiff
        |>.comp_contDiffOn (hfh.fderiv_of_isOpen hG (m := 1) le_rfl)
  exact (hentry.contDiffAt (hG.mem_nhds hz₀)).differentiableAt one_ne_zero

/-- Equivalence between the expanded linearized GTV equation $v_t + A(u) v_x + [DA(u)\, v] u_x = 0$
and its conservative form $v_t + (A(u) v)_x = 0$ when $A = Df$ for a $C^2$ flux $f$ on an open set
$G$ containing $u(t, x)$ and $u, v$ are spatially differentiable at $(t, x)$, proved via Schwarz
Hessian symmetry `jacobianMatrix_hessian_symm`. -/
theorem satisfiesLinearizedGTVEquation_iff_conservative {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {G : Set (Fin n → ℝ)} {u v : ℝ → ℝ → Fin n → ℝ} {t x : ℝ}
    (hG : IsOpen G) (hf : ContDiffOn ℝ 2 f G) (huG : u t x ∈ G)
    (hdu : DifferentiableAt ℝ (fun y ↦ u t y) x)
    (hdv : DifferentiableAt ℝ (fun y ↦ v t y) x) :
    SatisfiesLinearizedGTVEquation (jacobianMatrix f) u v t x ↔
      SatisfiesConservativeLinearizedGTVEquation (jacobianMatrix f) u v t x := by
  have hA_diff : ∀ h j : Fin n,
      DifferentiableAt ℝ (fun z ↦ jacobianMatrix f z h j) (u t x) :=
    differentiableAt_jacobianMatrix_entry hG hf huG
  have hflux_deriv :
      HasDerivAt (fun y ↦ (jacobianMatrix f (u t y)).mulVec (v t y))
        ((jacobianMatrix f (u t x)).mulVec (deriv (fun y ↦ v t y) x) +
          fun h ↦ ∑ j : Fin n,
            fderiv ℝ (fun z ↦ jacobianMatrix f z h j) (u t x) (v t x) *
              deriv (fun y ↦ u t y) x j) x := by
    rw [hasDerivAt_pi]
    intro h
    have hsum : HasDerivAt (fun y ↦ ∑ j : Fin n, jacobianMatrix f (u t y) h j * v t y j)
        (∑ j : Fin n,
          (fderiv ℝ (fun z ↦ jacobianMatrix f z h j) (u t x) (deriv (fun y ↦ u t y) x) * v t x j +
            jacobianMatrix f (u t x) h j * deriv (fun y ↦ v t y) x j)) x :=
      HasDerivAt.fun_sum fun j _ ↦
        ((hA_diff h j).hasFDerivAt.comp_hasDerivAt x hdu.hasDerivAt).mul
          (hasDerivAt_pi.mp hdv.hasDerivAt j)
    have hsym_sum :
        ∑ j : Fin n,
            fderiv ℝ (fun z ↦ jacobianMatrix f z h j) (u t x) (deriv (fun y ↦ u t y) x) * v t x j =
          ∑ m : Fin n,
            fderiv ℝ (fun z ↦ jacobianMatrix f z h m) (u t x) (v t x) *
              deriv (fun y ↦ u t y) x m := by
      calc
        ∑ j : Fin n,
            fderiv ℝ (fun z ↦ jacobianMatrix f z h j) (u t x) (deriv (fun y ↦ u t y) x) * v t x j
            = ∑ j : Fin n, ∑ m : Fin n,
                fderiv ℝ (fun z ↦ jacobianMatrix f z h j) (u t x) (Pi.single m 1) *
                  deriv (fun y ↦ u t y) x m * v t x j :=
              Finset.sum_congr rfl fun j _ ↦ by rw [clm_apply_eq_sum_single', Finset.sum_mul]
        _ = ∑ m : Fin n, ∑ j : Fin n,
              fderiv ℝ (fun z ↦ jacobianMatrix f z h m) (u t x) (Pi.single j 1) *
                v t x j * deriv (fun y ↦ u t y) x m := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by
                rw [jacobianMatrix_hessian_symm hG hf huG h j m]; ring
        _ = ∑ m : Fin n,
              fderiv ℝ (fun z ↦ jacobianMatrix f z h m) (u t x) (v t x) *
                deriv (fun y ↦ u t y) x m :=
              Finset.sum_congr rfl fun m _ ↦ by rw [clm_apply_eq_sum_single', Finset.sum_mul]
    have hval :
        (∑ j : Fin n,
          (fderiv ℝ (fun z ↦ jacobianMatrix f z h j) (u t x) (deriv (fun y ↦ u t y) x) * v t x j +
            jacobianMatrix f (u t x) h j * deriv (fun y ↦ v t y) x j)) =
          ((jacobianMatrix f (u t x)).mulVec (deriv (fun y ↦ v t y) x) +
            fun h' ↦ ∑ j : Fin n,
              fderiv ℝ (fun z ↦ jacobianMatrix f z h' j) (u t x) (v t x) *
                deriv (fun y ↦ u t y) x j) h := by
      rw [Finset.sum_add_distrib, hsym_sum, add_comm]; rfl
    rwa [hval] at hsum
  exact ⟨fun ⟨hvt, _, _, _, heq⟩ ↦ ⟨hvt, hflux_deriv.differentiableAt, by
      rwa [hflux_deriv.deriv, ← add_assoc]⟩,
    fun ⟨hvt, _, heq⟩ ↦ ⟨hvt, hdv, hdu, hA_diff, by rwa [hflux_deriv.deriv, ← add_assoc] at heq⟩⟩

/-! ### Section 2: Shock-Shift ODE, Interface Conditions, and Bressan–Marson System -/

/-- Bressan–Marson shock-shift ODE: $\lambda$ is Fréchet differentiable at $(u^+, u^-)$ and
$\xi' = D\lambda(u^+, u^-)\cdot(v^+ + \xi u_x^+, v^- + \xi u_x^-)$. -/
@[expose]
def SatisfiesGTVShiftODE (lam : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (uPlus uMinus u_xPlus u_xMinus vPlus vMinus : Fin n → ℝ) (ξ ξ' : ℝ) : Prop :=
  DifferentiableAt ℝ lam (uPlus, uMinus) ∧
  ξ' = fderiv ℝ lam (uPlus, uMinus) (shiftedGTV vPlus u_xPlus ξ, shiftedGTV vMinus u_xMinus ξ)

@[grind =]
lemma satisfiesGTVShiftODE_iff {lam : (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
    {uPlus uMinus u_xPlus u_xMinus vPlus vMinus : Fin n → ℝ} {ξ ξ' : ℝ} :
    SatisfiesGTVShiftODE lam uPlus uMinus u_xPlus u_xMinus vPlus vMinus ξ ξ' ↔
      DifferentiableAt ℝ lam (uPlus, uMinus) ∧
      ξ' = fderiv ℝ lam (uPlus, uMinus)
        (shiftedGTV vPlus u_xPlus ξ, shiftedGTV vMinus u_xMinus ξ) := Iff.rfl

/-- Bressan–Marson GTV interface (Rankine–Hugoniot linearization) condition along a
$k_\alpha$-shock: for every transverse characteristic index $i \neq k_\alpha$, $l_i$ is Fréchet
differentiable at $(u^+, u^-)$ and
$\langle Dl_i(u^+, u^-)\cdot(w^+, w^-), u^+ - u^- \rangle +
\langle l_i(u^+, u^-), w^+ - w^- \rangle = 0$ where $w^\pm = v^\pm + \xi u_x^\pm$. -/
@[expose]
def SatisfiesGTVInterfaceCondition (l : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ)
    (kα : Fin n) (uPlus uMinus u_xPlus u_xMinus vPlus vMinus : Fin n → ℝ) (ξ : ℝ) : Prop :=
  ∀ i : Fin n, i ≠ kα →
    DifferentiableAt ℝ (l i) (uPlus, uMinus) ∧
    fderiv ℝ (l i) (uPlus, uMinus) (shiftedGTV vPlus u_xPlus ξ, shiftedGTV vMinus u_xMinus ξ) ⬝ᵥ
        (uPlus - uMinus) +
      l i (uPlus, uMinus) ⬝ᵥ (shiftedGTV vPlus u_xPlus ξ - shiftedGTV vMinus u_xMinus ξ) = 0

@[grind =]
lemma satisfiesGTVInterfaceCondition_iff {l : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ}
    {kα : Fin n} {uPlus uMinus u_xPlus u_xMinus vPlus vMinus : Fin n → ℝ} {ξ : ℝ} :
    SatisfiesGTVInterfaceCondition l kα uPlus uMinus u_xPlus u_xMinus vPlus vMinus ξ ↔
      ∀ i : Fin n, i ≠ kα →
        DifferentiableAt ℝ (l i) (uPlus, uMinus) ∧
        fderiv ℝ (l i) (uPlus, uMinus) (shiftedGTV vPlus u_xPlus ξ, shiftedGTV vMinus u_xMinus ξ) ⬝ᵥ
            (uPlus - uMinus) +
          l i (uPlus, uMinus) ⬝ᵥ (shiftedGTV vPlus u_xPlus ξ - shiftedGTV vMinus u_xMinus ξ) = 0 :=
  Iff.rfl

/-- Complete Bressan–Marson GTV evolution system on a time horizon $T > 0$ for $N$ shock curves
$x_\alpha(t)$ of characteristic families $k_\alpha$:
1. the linearized PDE $v_t + A(u) v_x + [DA(u) v] u_x = 0$ holds away from all shock curves;
2. each shift $\xi_\alpha$ is differentiable on $(0, T)$ and satisfies the shift ODE along
   $x_\alpha(t)$;
3. the transverse interface conditions hold along each shock curve $x_\alpha(t)$;
4. the initial conditions $v(0) = v_0$ and $\xi(0) = \xi_0$ hold. -/
@[expose]
def SatisfiesBressanMarsonGTVSystem
    (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (l : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ)
    (kJ : Fin N → Fin n) (T : ℝ)
    (u v : ℝ → ℝ → Fin n → ℝ) (xJ ξ : ℝ → Fin N → ℝ)
    (uPlus uMinus u_xPlus u_xMinus vPlus vMinus : ℝ → Fin N → Fin n → ℝ)
    (v₀ : ℝ → Fin n → ℝ) (ξ₀ : Fin N → ℝ) : Prop :=
  0 < T ∧
  (∀ t ∈ Ioo 0 T, ∀ x : ℝ, (∀ α : Fin N, x ≠ xJ t α) →
    SatisfiesLinearizedGTVEquation A u v t x) ∧
  (∀ t ∈ Ioo 0 T, ∀ α : Fin N,
    DifferentiableAt ℝ (fun s ↦ ξ s α) t ∧
    SatisfiesGTVShiftODE (lam (kJ α))
      (uPlus t α) (uMinus t α) (u_xPlus t α) (u_xMinus t α)
      (vPlus t α) (vMinus t α) (ξ t α) (deriv (fun s ↦ ξ s α) t)) ∧
  (∀ t ∈ Ioo 0 T, ∀ α : Fin N,
    SatisfiesGTVInterfaceCondition l (kJ α)
      (uPlus t α) (uMinus t α) (u_xPlus t α) (u_xMinus t α)
      (vPlus t α) (vMinus t α) (ξ t α)) ∧
  v 0 = v₀ ∧ ξ 0 = ξ₀

@[grind =]
lemma satisfiesBressanMarsonGTVSystem_iff
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
    {l : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ}
    {kJ : Fin N → Fin n} {T : ℝ}
    {u v : ℝ → ℝ → Fin n → ℝ} {xJ ξ : ℝ → Fin N → ℝ}
    {uPlus uMinus u_xPlus u_xMinus vPlus vMinus : ℝ → Fin N → Fin n → ℝ}
    {v₀ : ℝ → Fin n → ℝ} {ξ₀ : Fin N → ℝ} :
    SatisfiesBressanMarsonGTVSystem A lam l kJ T u v xJ ξ
        uPlus uMinus u_xPlus u_xMinus vPlus vMinus v₀ ξ₀ ↔
      0 < T ∧
      (∀ t ∈ Ioo 0 T, ∀ x : ℝ, (∀ α : Fin N, x ≠ xJ t α) →
        SatisfiesLinearizedGTVEquation A u v t x) ∧
      (∀ t ∈ Ioo 0 T, ∀ α : Fin N,
        DifferentiableAt ℝ (fun s ↦ ξ s α) t ∧
        SatisfiesGTVShiftODE (lam (kJ α))
          (uPlus t α) (uMinus t α) (u_xPlus t α) (u_xMinus t α)
          (vPlus t α) (vMinus t α) (ξ t α) (deriv (fun s ↦ ξ s α) t)) ∧
      (∀ t ∈ Ioo 0 T, ∀ α : Fin N,
        SatisfiesGTVInterfaceCondition l (kJ α)
          (uPlus t α) (uMinus t α) (u_xPlus t α) (u_xMinus t α)
          (vPlus t α) (vMinus t α) (ξ t α)) ∧
      v 0 = v₀ ∧ ξ 0 = ξ₀ := Iff.rfl

/-! ### Section 3: One-Sided Perturbation Derivation of the GTV Evolution System -/

/-- Total one-sided right variation of a shock trace: if
$(\varepsilon, x) \mapsto \tilde{u}(\varepsilon, x)$ is Fréchet differentiable within
$[0, \infty) \times \mathbb{R}$ at $(0, x_\alpha)$ with partial derivatives `vTrace` and
`uxTrace`, `xEps` is right-differentiable at $0$ with derivative $\xi$ and
$x^\varepsilon(0) = x_\alpha$, and $u^\varepsilon = \tilde{u}(\varepsilon, x^\varepsilon)$ for
small $\varepsilon \ge 0$, then $u^\varepsilon$ has right derivative `shiftedGTV vTrace uxTrace ξ`
at $0$. -/
theorem hasDerivWithinAt_trace_of_perturbed_shock
    {uTilde : ℝ × ℝ → Fin n → ℝ} {L : (ℝ × ℝ) →L[ℝ] (Fin n → ℝ)}
    {uEps : ℝ → Fin n → ℝ} {xEps : ℝ → ℝ}
    {xα ξ : ℝ} {vTrace uxTrace : Fin n → ℝ}
    (huTilde : HasFDerivWithinAt uTilde L (Ici (0 : ℝ) ×ˢ univ) (0, xα))
    (hvTrace : L (1, 0) = vTrace) (huxTrace : L (0, 1) = uxTrace)
    (hx0 : xEps 0 = xα) (hxDeriv : HasDerivWithinAt xEps ξ (Ici 0) 0)
    (huEq : uEps =ᶠ[𝓝[≥] 0] fun ε ↦ uTilde (ε, xEps ε)) :
    HasDerivWithinAt uEps (shiftedGTV vTrace uxTrace ξ) (Ici 0) 0 := by
  have hPhi : HasDerivWithinAt (fun ε : ℝ ↦ (ε, xEps ε)) (1, ξ) (Ici 0) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).prodMk hxDeriv
  have hcomp : HasDerivWithinAt (fun ε : ℝ ↦ uTilde (ε, xEps ε)) (L (1, ξ)) (Ici 0) 0 := by
    rw [← hx0] at huTilde
    simpa [Function.comp_def] using
      huTilde.comp_hasDerivWithinAt (0 : ℝ) hPhi
        (show MapsTo (fun ε : ℝ ↦ (ε, xEps ε)) (Ici 0) (Ici (0 : ℝ) ×ˢ univ) from
          fun _ hε ↦ ⟨hε, trivial⟩)
  have hval : L (1, ξ) = shiftedGTV vTrace uxTrace ξ := by
    have hsplit : ((1 : ℝ), ξ) = (1, 0) + ξ • (0, 1) := by ext <;> simp
    rw [hsplit, map_add, map_smul, hvTrace, huxTrace, shiftedGTV_def]
  rw [hval] at hcomp
  exact hcomp.congr_of_eventuallyEq huEq (huEq.self_of_nhdsWithin Set.self_mem_Ici)

/-- One-sided perturbation derivation of the Bressan–Marson shock-shift ODE: if a family of
perturbed shock speeds $s^\varepsilon = \lambda(u_\varepsilon^+, u_\varepsilon^-)$ holds on a
right neighborhood of $\varepsilon = 0$, with right derivatives
$\partial_\varepsilon^+|_{0} s^\varepsilon = \xi'$ and
$\partial_\varepsilon^+|_{0} u_\varepsilon^\pm = v^\pm + \xi u_x^\pm$, then `SatisfiesGTVShiftODE`
holds at $\varepsilon = 0$. -/
theorem satisfiesGTVShiftODE_of_perturbed_speed_right {lam : (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
    {sEps : ℝ → ℝ} {uPlusEps uMinusEps : ℝ → Fin n → ℝ}
    {uPlus uMinus u_xPlus u_xMinus vPlus vMinus : Fin n → ℝ} {ξ ξ' : ℝ}
    (hlam : DifferentiableAt ℝ lam (uPlus, uMinus))
    (huPlus0 : uPlusEps 0 = uPlus) (huMinus0 : uMinusEps 0 = uMinus)
    (hspeed : ∀ᶠ ε in 𝓝[≥] 0, sEps ε = lam (uPlusEps ε, uMinusEps ε))
    (hsDeriv : HasDerivWithinAt sEps ξ' (Ici 0) 0)
    (huPlusDeriv : HasDerivWithinAt uPlusEps (shiftedGTV vPlus u_xPlus ξ) (Ici 0) 0)
    (huMinusDeriv : HasDerivWithinAt uMinusEps (shiftedGTV vMinus u_xMinus ξ) (Ici 0) 0) :
    SatisfiesGTVShiftODE lam uPlus uMinus u_xPlus u_xMinus vPlus vMinus ξ ξ' := by
  refine ⟨hlam, ?_⟩
  have h0 : (uPlusEps 0, uMinusEps 0) = (uPlus, uMinus) := Prod.ext huPlus0 huMinus0
  have hcomp :
      HasDerivWithinAt (fun ε ↦ lam (uPlusEps ε, uMinusEps ε))
        (fderiv ℝ lam (uPlus, uMinus) (shiftedGTV vPlus u_xPlus ξ, shiftedGTV vMinus u_xMinus ξ))
        (Ici 0) 0 := by
    have h := (h0 ▸ hlam.hasFDerivAt).comp_hasDerivWithinAt 0 (huPlusDeriv.prodMk huMinusDeriv)
    simpa [h0, Function.comp_def] using h
  have hcomp' := hcomp.congr_of_eventuallyEq hspeed (hspeed.self_of_nhdsWithin Set.self_mem_Ici)
  rw [← hsDeriv.derivWithin (uniqueDiffWithinAt_Ici 0),
    hcomp'.derivWithin (uniqueDiffWithinAt_Ici 0)]

/-- Two-sided perturbation derivation of the Bressan–Marson shock-shift ODE, obtained as a corollary
of `satisfiesGTVShiftODE_of_perturbed_speed_right`. -/
theorem hasDerivAt_shiftODE_of_perturbed_speed {lam : (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
    {sEps : ℝ → ℝ} {uPlusEps uMinusEps : ℝ → Fin n → ℝ}
    {uPlus uMinus u_xPlus u_xMinus vPlus vMinus : Fin n → ℝ} {ξ ξ' : ℝ}
    (hlam : DifferentiableAt ℝ lam (uPlus, uMinus))
    (huPlus0 : uPlusEps 0 = uPlus) (huMinus0 : uMinusEps 0 = uMinus)
    (hspeed : ∀ᶠ ε in 𝓝 0, sEps ε = lam (uPlusEps ε, uMinusEps ε))
    (hsDeriv : HasDerivAt sEps ξ' 0)
    (huPlusDeriv : HasDerivAt uPlusEps (shiftedGTV vPlus u_xPlus ξ) 0)
    (huMinusDeriv : HasDerivAt uMinusEps (shiftedGTV vMinus u_xMinus ξ) 0) :
    SatisfiesGTVShiftODE lam uPlus uMinus u_xPlus u_xMinus vPlus vMinus ξ ξ' :=
  satisfiesGTVShiftODE_of_perturbed_speed_right hlam huPlus0 huMinus0
    (hspeed.filter_mono nhdsWithin_le_nhds) hsDeriv.hasDerivWithinAt
    huPlusDeriv.hasDerivWithinAt huMinusDeriv.hasDerivWithinAt

/-- One-sided perturbation derivation of the Bressan–Marson interface condition: if the transverse
spectral Rankine–Hugoniot orthogonality $\langle l_i(u_\varepsilon^+, u_\varepsilon^-),
u_\varepsilon^+ - u_\varepsilon^- \rangle = 0$ holds for all $i \neq k_\alpha$ on a right
neighborhood of $\varepsilon = 0$, with right derivatives
$\partial_\varepsilon^+|_{0} u_\varepsilon^\pm = v^\pm + \xi u_x^\pm$, then differentiating at
$\varepsilon = 0^+$ yields `SatisfiesGTVInterfaceCondition`. -/
theorem satisfiesGTVInterfaceCondition_of_perturbed_orthogonality_right
    {l : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ} {kα : Fin n}
    {uPlusEps uMinusEps : ℝ → Fin n → ℝ}
    {uPlus uMinus u_xPlus u_xMinus vPlus vMinus : Fin n → ℝ} {ξ : ℝ}
    (hl : ∀ i : Fin n, i ≠ kα → DifferentiableAt ℝ (l i) (uPlus, uMinus))
    (huPlus0 : uPlusEps 0 = uPlus) (huMinus0 : uMinusEps 0 = uMinus)
    (horth : ∀ i : Fin n, i ≠ kα → ∀ᶠ ε in 𝓝[≥] 0,
      l i (uPlusEps ε, uMinusEps ε) ⬝ᵥ (uPlusEps ε - uMinusEps ε) = 0)
    (huPlusDeriv : HasDerivWithinAt uPlusEps (shiftedGTV vPlus u_xPlus ξ) (Ici 0) 0)
    (huMinusDeriv : HasDerivWithinAt uMinusEps (shiftedGTV vMinus u_xMinus ξ) (Ici 0) 0) :
    SatisfiesGTVInterfaceCondition l kα uPlus uMinus u_xPlus u_xMinus vPlus vMinus ξ := by
  intro i hik
  refine ⟨hl i hik, ?_⟩
  have h0 : (uPlusEps 0, uMinusEps 0) = (uPlus, uMinus) := Prod.ext huPlus0 huMinus0
  have hlDeriv :
      HasDerivWithinAt (fun ε ↦ l i (uPlusEps ε, uMinusEps ε))
        (fderiv ℝ (l i) (uPlus, uMinus) (shiftedGTV vPlus u_xPlus ξ, shiftedGTV vMinus u_xMinus ξ))
        (Ici 0) 0 := by
    have h := (h0 ▸ (hl i hik).hasFDerivAt).comp_hasDerivWithinAt 0
      (huPlusDeriv.prodMk huMinusDeriv)
    simpa [h0, Function.comp_def] using h
  have hsubDeriv := huPlusDeriv.sub huMinusDeriv
  have hdot :
      HasDerivWithinAt (fun ε ↦ l i (uPlusEps ε, uMinusEps ε) ⬝ᵥ (uPlusEps ε - uMinusEps ε))
        (fderiv ℝ (l i) (uPlus, uMinus)
            (shiftedGTV vPlus u_xPlus ξ, shiftedGTV vMinus u_xMinus ξ) ⬝ᵥ (uPlus - uMinus) +
          l i (uPlus, uMinus) ⬝ᵥ (shiftedGTV vPlus u_xPlus ξ - shiftedGTV vMinus u_xMinus ξ))
        (Ici 0) 0 := by
    have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ ↦
      (hasDerivWithinAt_pi.mp hlDeriv j).mul (hasDerivWithinAt_pi.mp hsubDeriv j)
    simpa [dotProduct, Finset.sum_add_distrib, huPlus0, huMinus0] using hsum
  have hzero : HasDerivWithinAt
      (fun ε ↦ l i (uPlusEps ε, uMinusEps ε) ⬝ᵥ (uPlusEps ε - uMinusEps ε)) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr_of_eventuallyEq (horth i hik)
      ((horth i hik).self_of_nhdsWithin Set.self_mem_Ici)
  rw [← hdot.derivWithin (uniqueDiffWithinAt_Ici 0), hzero.derivWithin (uniqueDiffWithinAt_Ici 0)]

/-- Two-sided perturbation derivation of the Bressan–Marson interface condition, obtained as a
corollary of `satisfiesGTVInterfaceCondition_of_perturbed_orthogonality_right`. -/
theorem satisfiesGTVInterfaceCondition_of_perturbed_orthogonality
    {l : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ} {kα : Fin n}
    {uPlusEps uMinusEps : ℝ → Fin n → ℝ}
    {uPlus uMinus u_xPlus u_xMinus vPlus vMinus : Fin n → ℝ} {ξ : ℝ}
    (hl : ∀ i : Fin n, i ≠ kα → DifferentiableAt ℝ (l i) (uPlus, uMinus))
    (huPlus0 : uPlusEps 0 = uPlus) (huMinus0 : uMinusEps 0 = uMinus)
    (horth : ∀ i : Fin n, i ≠ kα → ∀ᶠ ε in 𝓝 0,
      l i (uPlusEps ε, uMinusEps ε) ⬝ᵥ (uPlusEps ε - uMinusEps ε) = 0)
    (huPlusDeriv : HasDerivAt uPlusEps (shiftedGTV vPlus u_xPlus ξ) 0)
    (huMinusDeriv : HasDerivAt uMinusEps (shiftedGTV vMinus u_xMinus ξ) 0) :
    SatisfiesGTVInterfaceCondition l kα uPlus uMinus u_xPlus u_xMinus vPlus vMinus ξ :=
  satisfiesGTVInterfaceCondition_of_perturbed_orthogonality_right hl huPlus0 huMinus0
    (fun i hik ↦ (horth i hik).filter_mono nhdsWithin_le_nhds)
    huPlusDeriv.hasDerivWithinAt huMinusDeriv.hasDerivWithinAt

private lemma hasDerivAt_time_slice_of_diffWithin {ε₀ : ℝ} {Ω : Set (ℝ × ℝ)}
    {g : ℝ × ℝ × ℝ → Fin n → ℝ} {ε t x : ℝ}
    (hΩ : IsOpen Ω) (hε : ε ∈ Icc 0 ε₀) (hp : (t, x) ∈ Ω)
    (hg : DifferentiableWithinAt ℝ g (Icc 0 ε₀ ×ˢ Ω) (ε, t, x)) :
    HasDerivAt (fun s ↦ g (ε, s, x))
      (fderivWithin ℝ g (Icc 0 ε₀ ×ˢ Ω) (ε, t, x) (0, 1, 0)) t := by
  have hU_nhds : {s : ℝ | (s, x) ∈ Ω} ∈ 𝓝 t :=
    (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds (hΩ.mem_nhds hp)
  have hphi : HasDerivWithinAt (fun s : ℝ ↦ (ε, s, x)) (0, 1, 0) {s : ℝ | (s, x) ∈ Ω} t :=
    ((hasDerivAt_const t ε).prodMk
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).hasDerivWithinAt
  have hmaps : MapsTo (fun s : ℝ ↦ (ε, s, x)) {s : ℝ | (s, x) ∈ Ω} (Icc 0 ε₀ ×ˢ Ω) :=
    fun _ hs ↦ ⟨hε, hs⟩
  have hcomp : HasDerivWithinAt (fun s : ℝ ↦ g (ε, s, x))
      (fderivWithin ℝ g (Icc 0 ε₀ ×ˢ Ω) (ε, t, x) (0, 1, 0)) {s : ℝ | (s, x) ∈ Ω} t := by
    simpa [Function.comp_def] using hg.hasFDerivWithinAt.comp_hasDerivWithinAt t hphi hmaps
  exact hcomp.hasDerivAt hU_nhds

private lemma hasDerivAt_space_slice_of_diffWithin {ε₀ : ℝ} {Ω : Set (ℝ × ℝ)}
    {g : ℝ × ℝ × ℝ → Fin n → ℝ} {ε t x : ℝ}
    (hΩ : IsOpen Ω) (hε : ε ∈ Icc 0 ε₀) (hp : (t, x) ∈ Ω)
    (hg : DifferentiableWithinAt ℝ g (Icc 0 ε₀ ×ˢ Ω) (ε, t, x)) :
    HasDerivAt (fun y ↦ g (ε, t, y))
      (fderivWithin ℝ g (Icc 0 ε₀ ×ˢ Ω) (ε, t, x) (0, 0, 1)) x := by
  have hU_nhds : {y : ℝ | (t, y) ∈ Ω} ∈ 𝓝 x :=
    (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds (hΩ.mem_nhds hp)
  have hphi : HasDerivWithinAt (fun y : ℝ ↦ (ε, t, y)) (0, 0, 1) {y : ℝ | (t, y) ∈ Ω} x :=
    ((hasDerivAt_const x ε).prodMk
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))).hasDerivWithinAt
  have hmaps : MapsTo (fun y : ℝ ↦ (ε, t, y)) {y : ℝ | (t, y) ∈ Ω} (Icc 0 ε₀ ×ˢ Ω) :=
    fun _ hy ↦ ⟨hε, hy⟩
  have hcomp : HasDerivWithinAt (fun y : ℝ ↦ g (ε, t, y))
      (fderivWithin ℝ g (Icc 0 ε₀ ×ˢ Ω) (ε, t, x) (0, 0, 1)) {y : ℝ | (t, y) ∈ Ω} x := by
    simpa [Function.comp_def] using hg.hasFDerivWithinAt.comp_hasDerivWithinAt x hphi hmaps
  exact hcomp.hasDerivAt hU_nhds

private lemma hasDerivWithinAt_eps_slice_of_diffWithin {ε₀ : ℝ} {Ω : Set (ℝ × ℝ)}
    {g : ℝ × ℝ × ℝ → Fin n → ℝ} {t x : ℝ} (hε₀ : 0 < ε₀) (hp : (t, x) ∈ Ω)
    (hg : DifferentiableWithinAt ℝ g (Icc 0 ε₀ ×ˢ Ω) (0, t, x)) :
    HasDerivWithinAt (fun ε ↦ g (ε, t, x))
      (fderivWithin ℝ g (Icc 0 ε₀ ×ˢ Ω) (0, t, x) (1, 0, 0)) (Ici 0) 0 := by
  have hphi : HasDerivWithinAt (fun ε : ℝ ↦ (ε, t, x)) (1, 0, 0) (Icc 0 ε₀) 0 :=
    ((hasDerivAt_id (0 : ℝ)).prodMk
      ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_const (0 : ℝ) x))).hasDerivWithinAt
  have hmaps : MapsTo (fun ε : ℝ ↦ (ε, t, x)) (Icc 0 ε₀) (Icc 0 ε₀ ×ˢ Ω) :=
    fun _ hε ↦ ⟨hε, hp⟩
  have hIcc : HasDerivWithinAt (fun ε : ℝ ↦ g (ε, t, x))
      (fderivWithin ℝ g (Icc 0 ε₀ ×ˢ Ω) (0, t, x) (1, 0, 0)) (Icc 0 ε₀) 0 := by
    simpa [Function.comp_def] using hg.hasFDerivWithinAt.comp_hasDerivWithinAt (0 : ℝ) hphi hmaps
  exact hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hε₀)

private lemma fderiv_apply_eq_jacobianMatrix_mulVec {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {z v : Fin n → ℝ} (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ f z v = (jacobianMatrix f z).mulVec v := by
  ext h
  have hproj : HasFDerivAt (fun w : Fin n → ℝ ↦ f w h)
      ((ContinuousLinearMap.proj (R := ℝ) h).comp (fderiv ℝ f z)) z := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℝ) h).hasFDerivAt.comp z hf.hasFDerivAt
  rw [jacobianMatrix_mulVec_eq_fderiv, hproj.fderiv]
  rfl

/-- Smooth-region perturbation derivation of both the conservative and non-conservative linearized
GTV PDEs: if $(\varepsilon, t, x) \mapsto u^\varepsilon(t, x) \in G$ is $C^2$ on
$[0, \varepsilon_0] \times \Omega$ ($\varepsilon_0 > 0$, $\Omega$ open) and solves the conservation
system $\partial_t u^\varepsilon + \partial_x f(u^\varepsilon) = 0$ on $\Omega$ for every
$\varepsilon \in [0, \varepsilon_0]$, then $v(t, x) = \partial_\varepsilon^+ u^0(t, x)$ satisfies
both `SatisfiesConservativeLinearizedGTVEquation` and `SatisfiesLinearizedGTVEquation` at every
$(t, x) \in \Omega$. -/
theorem satisfiesLinearizedGTVEquation_of_perturbed_conservation
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {G : Set (Fin n → ℝ)}
    {Ω : Set (ℝ × ℝ)} {uEps : ℝ → ℝ → ℝ → Fin n → ℝ} {ε₀ : ℝ}
    (hG : IsOpen G) (hf : ContDiffOn ℝ 2 f G) (hΩ : IsOpen Ω) (hε₀ : 0 < ε₀)
    (huG : ∀ ε ∈ Icc 0 ε₀, ∀ p ∈ Ω, uEps ε p.1 p.2 ∈ G)
    (huC2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ uEps q.1 q.2.1 q.2.2) (Icc 0 ε₀ ×ˢ Ω))
    (hcons : ∀ ε ∈ Icc 0 ε₀, SatisfiesFluxConservationSystem f (uEps ε) Ω) :
    let u : ℝ → ℝ → Fin n → ℝ := uEps 0
    let v : ℝ → ℝ → Fin n → ℝ := fun t x ↦ derivWithin (fun ε ↦ uEps ε t x) (Ici 0) 0
    ∀ p ∈ Ω,
      SatisfiesConservativeLinearizedGTVEquation (jacobianMatrix f) u v p.1 p.2 ∧
      SatisfiesLinearizedGTVEquation (jacobianMatrix f) u v p.1 p.2 := by
  intro u v p hp
  set S : Set (ℝ × ℝ × ℝ) := Icc 0 ε₀ ×ˢ Ω
  have hS : UniqueDiffOn ℝ S := UniqueDiffOn.prod (uniqueDiffOn_Icc hε₀) hΩ.uniqueDiffOn
  let g₁ : ℝ × ℝ × ℝ → Fin n → ℝ := fun q ↦ uEps q.1 q.2.1 q.2.2
  let g₂ : ℝ × ℝ × ℝ → Fin n → ℝ := fun q ↦ f (g₁ q)
  have hg₁ : ContDiffOn ℝ 2 g₁ S := huC2
  have hg₂ : ContDiffOn ℝ 2 g₂ S := hf.comp hg₁ fun q hq ↦ huG q.1 hq.1 q.2 hq.2
  have h0_mem : (0 : ℝ) ∈ Icc 0 ε₀ := ⟨le_rfl, hε₀.le⟩
  have h0p : (0, p.1, p.2) ∈ S := ⟨h0_mem, hp⟩
  have h0p_cl : (0, p.1, p.2) ∈ closure (interior S) := by
    rw [interior_prod_eq, interior_Icc, hΩ.interior_eq, closure_prod_eq, closure_Ioo hε₀.ne]
    exact ⟨h0_mem, subset_closure hp⟩
  have hdiff₁ : ∀ q ∈ S, DifferentiableWithinAt ℝ g₁ S q := fun q hq ↦
    (hg₁ q hq).differentiableWithinAt (by decide)
  have hdiff₂ : ∀ q ∈ S, DifferentiableWithinAt ℝ g₂ S q := fun q hq ↦
    (hg₂ q hq).differentiableWithinAt (by decide)
  have hfd_diff : ∀ {g : ℝ × ℝ × ℝ → Fin n → ℝ}, ContDiffOn ℝ 2 g S →
      ∀ (d : ℝ × ℝ × ℝ),
      DifferentiableWithinAt ℝ (fun q ↦ fderivWithin ℝ g S q d) S (0, p.1, p.2) :=
    fun {g} hg d ↦ by
      have hfd1 : ContDiffOn ℝ 1 (fderivWithin ℝ g S) S := hg.fderivWithin hS (m := 1) le_rfl
      have hdir : ContDiffOn ℝ 1 (fun q ↦ fderivWithin ℝ g S q d) S := by
        simpa [Function.comp_def] using
          (ContinuousLinearMap.apply ℝ (Fin n → ℝ) d).contDiff.comp_contDiffOn hfd1
      exact (hdir (0, p.1, p.2) h0p).differentiableWithinAt one_ne_zero
  have hfd_dir_eq : ∀ {g : ℝ × ℝ × ℝ → Fin n → ℝ}, ContDiffOn ℝ 2 g S →
      ∀ (d₁ d₂ : ℝ × ℝ × ℝ),
      fderivWithin ℝ (fun q ↦ fderivWithin ℝ g S q d₁) S (0, p.1, p.2) d₂ =
        fderivWithin ℝ (fderivWithin ℝ g S) S (0, p.1, p.2) d₂ d₁ := fun {g} hg d₁ d₂ ↦ by
    have hfd_d : DifferentiableWithinAt ℝ (fderivWithin ℝ g S) S (0, p.1, p.2) :=
      ((hg.fderivWithin hS (m := 1) le_rfl) (0, p.1, p.2) h0p).differentiableWithinAt one_ne_zero
    have hcomp : HasFDerivWithinAt (fun q ↦ fderivWithin ℝ g S q d₁)
        ((ContinuousLinearMap.apply ℝ (Fin n → ℝ) d₁).comp
          (fderivWithin ℝ (fderivWithin ℝ g S) S (0, p.1, p.2))) S (0, p.1, p.2) :=
      (ContinuousLinearMap.apply ℝ (Fin n → ℝ) d₁).hasFDerivWithinAt.comp (0, p.1, p.2)
        hfd_d.hasFDerivWithinAt (mapsTo_univ _ _)
    rw [hcomp.fderivWithin (hS (0, p.1, p.2) h0p)]
    rfl
  have hv_eq : ∀ q ∈ Ω, v q.1 q.2 = fderivWithin ℝ g₁ S (0, q.1, q.2) (1, 0, 0) := fun q hq ↦
    (hasDerivWithinAt_eps_slice_of_diffWithin hε₀ hq
      (hdiff₁ (0, q.1, q.2) ⟨h0_mem, hq⟩)).derivWithin (uniqueDiffWithinAt_Ici 0)
  have hAv_eq : ∀ q ∈ Ω,
      (jacobianMatrix f (u q.1 q.2)).mulVec (v q.1 q.2) =
        fderivWithin ℝ g₂ S (0, q.1, q.2) (1, 0, 0) := fun q hq ↦ by
    have hf_at : DifferentiableAt ℝ f (g₁ (0, q.1, q.2)) :=
      (hf.contDiffAt (hG.mem_nhds (huG 0 h0_mem q hq))).differentiableAt (by decide)
    have hcomp : HasFDerivWithinAt g₂
        ((fderiv ℝ f (g₁ (0, q.1, q.2))).comp (fderivWithin ℝ g₁ S (0, q.1, q.2)))
        S (0, q.1, q.2) :=
      hf_at.hasFDerivAt.comp_hasFDerivWithinAt (0, q.1, q.2)
        (hdiff₁ (0, q.1, q.2) ⟨h0_mem, hq⟩).hasFDerivWithinAt
    rw [hcomp.fderivWithin (hS (0, q.1, q.2) ⟨h0_mem, hq⟩), ContinuousLinearMap.comp_apply,
      ← hv_eq q hq, fderiv_apply_eq_jacobianMatrix_mulVec hf_at]
  have hvt : HasDerivAt (fun s ↦ v s p.2)
      (fderivWithin ℝ (fderivWithin ℝ g₁ S) S (0, p.1, p.2) (0, 1, 0) (1, 0, 0)) p.1 := by
    have hslice := hasDerivAt_time_slice_of_diffWithin hΩ h0_mem hp (hfd_diff hg₁ (1, 0, 0))
    rw [hfd_dir_eq hg₁ (1, 0, 0) (0, 1, 0)] at hslice
    have hev : (fun s ↦ v s p.2) =ᶠ[𝓝 p.1] fun s ↦ fderivWithin ℝ g₁ S (0, s, p.2) (1, 0, 0) := by
      have hU : {s : ℝ | (s, p.2) ∈ Ω} ∈ 𝓝 p.1 :=
        (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds (hΩ.mem_nhds hp)
      filter_upwards [hU] with s hs; exact hv_eq (s, p.2) hs
    exact hslice.congr_of_eventuallyEq hev
  have hAvx : HasDerivAt (fun y ↦ (jacobianMatrix f (u p.1 y)).mulVec (v p.1 y))
      (fderivWithin ℝ (fderivWithin ℝ g₂ S) S (0, p.1, p.2) (0, 0, 1) (1, 0, 0)) p.2 := by
    have hslice := hasDerivAt_space_slice_of_diffWithin hΩ h0_mem hp (hfd_diff hg₂ (1, 0, 0))
    rw [hfd_dir_eq hg₂ (1, 0, 0) (0, 0, 1)] at hslice
    have hev : (fun y ↦ (jacobianMatrix f (u p.1 y)).mulVec (v p.1 y)) =ᶠ[𝓝 p.2]
        fun y ↦ fderivWithin ℝ g₂ S (0, p.1, y) (1, 0, 0) := by
      have hU : {y : ℝ | (p.1, y) ∈ Ω} ∈ 𝓝 p.2 :=
        (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds (hΩ.mem_nhds hp)
      filter_upwards [hU] with y hy; exact hAv_eq (p.1, y) hy
    exact hslice.congr_of_eventuallyEq hev
  have hcons_slice : ∀ ε ∈ Icc 0 ε₀,
      fderivWithin ℝ g₁ S (ε, p.1, p.2) (0, 1, 0) +
        fderivWithin ℝ g₂ S (ε, p.1, p.2) (0, 0, 1) = 0 := fun ε hε ↦ by
    have ht := hasDerivAt_time_slice_of_diffWithin hΩ hε hp (hdiff₁ (ε, p.1, p.2) ⟨hε, hp⟩)
    have hx := hasDerivAt_space_slice_of_diffWithin hΩ hε hp (hdiff₂ (ε, p.1, p.2) ⟨hε, hp⟩)
    ext i
    have hci := (satisfiesFluxConservationSystem_iff.mp (hcons ε hε) p hp i).2.2
    rw [(hasDerivAt_pi.mp ht i).deriv, (hasDerivAt_pi.mp hx i).deriv] at hci
    exact hci
  have hsum_deriv : HasDerivWithinAt
      (fun ε ↦ fderivWithin ℝ g₁ S (ε, p.1, p.2) (0, 1, 0) +
        fderivWithin ℝ g₂ S (ε, p.1, p.2) (0, 0, 1))
      (fderivWithin ℝ (fderivWithin ℝ g₁ S) S (0, p.1, p.2) (1, 0, 0) (0, 1, 0) +
        fderivWithin ℝ (fderivWithin ℝ g₂ S) S (0, p.1, p.2) (1, 0, 0) (0, 0, 1)) (Ici 0) 0 := by
    have h1 := hasDerivWithinAt_eps_slice_of_diffWithin hε₀ hp (hfd_diff hg₁ (0, 1, 0))
    have h2 := hasDerivWithinAt_eps_slice_of_diffWithin hε₀ hp (hfd_diff hg₂ (0, 0, 1))
    rw [hfd_dir_eq hg₁ (0, 1, 0) (1, 0, 0)] at h1
    rw [hfd_dir_eq hg₂ (0, 0, 1) (1, 0, 0)] at h2
    exact h1.add h2
  have hzero_ev :
      (fun ε ↦ fderivWithin ℝ g₁ S (ε, p.1, p.2) (0, 1, 0) +
        fderivWithin ℝ g₂ S (ε, p.1, p.2) (0, 0, 1)) =ᶠ[𝓝[≥] 0] fun _ ↦ (0 : Fin n → ℝ) := by
    filter_upwards [Icc_mem_nhdsGE hε₀] with ε hε; exact hcons_slice ε hε
  have hzero_deriv : HasDerivWithinAt
      (fun ε ↦ fderivWithin ℝ g₁ S (ε, p.1, p.2) (0, 1, 0) +
        fderivWithin ℝ g₂ S (ε, p.1, p.2) (0, 0, 1)) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : Fin n → ℝ)).congr_of_eventuallyEq hzero_ev
      (hcons_slice 0 h0_mem)
  have hsum_zero :
      fderivWithin ℝ (fderivWithin ℝ g₁ S) S (0, p.1, p.2) (1, 0, 0) (0, 1, 0) +
        fderivWithin ℝ (fderivWithin ℝ g₂ S) S (0, p.1, p.2) (1, 0, 0) (0, 0, 1) = 0 := by
    rw [← hsum_deriv.derivWithin (uniqueDiffWithinAt_Ici 0),
      hzero_deriv.derivWithin (uniqueDiffWithinAt_Ici 0)]
  have hsymm₁ := (hg₁ (0, p.1, p.2) h0p).isSymmSndFDerivWithinAt (by simp) hS h0p_cl h0p
    (1, 0, 0) (0, 1, 0)
  have hsymm₂ := (hg₂ (0, p.1, p.2) h0p).isSymmSndFDerivWithinAt (by simp) hS h0p_cl h0p
    (1, 0, 0) (0, 0, 1)
  have hcons_lin : SatisfiesConservativeLinearizedGTVEquation (jacobianMatrix f) u v p.1 p.2 :=
    ⟨hvt.differentiableAt, hAvx.differentiableAt, by
      rw [hvt.deriv, hAvx.deriv, ← hsymm₁, ← hsymm₂, hsum_zero]⟩
  have hdu_x : DifferentiableAt ℝ (fun y ↦ u p.1 y) p.2 :=
    (hasDerivAt_space_slice_of_diffWithin hΩ h0_mem hp (hdiff₁ (0, p.1, p.2) h0p)).differentiableAt
  have hdv_x : DifferentiableAt ℝ (fun y ↦ v p.1 y) p.2 := by
    have hslice := hasDerivAt_space_slice_of_diffWithin hΩ h0_mem hp (hfd_diff hg₁ (1, 0, 0))
    have hev : (fun y ↦ v p.1 y) =ᶠ[𝓝 p.2] fun y ↦ fderivWithin ℝ g₁ S (0, p.1, y) (1, 0, 0) := by
      have hU : {y : ℝ | (p.1, y) ∈ Ω} ∈ 𝓝 p.2 :=
        (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds (hΩ.mem_nhds hp)
      filter_upwards [hU] with y hy; exact hv_eq (p.1, y) hy
    exact (hslice.congr_of_eventuallyEq hev).differentiableAt
  exact ⟨hcons_lin,
    (satisfiesLinearizedGTVEquation_iff_conservative hG hf (huG 0 h0_mem p hp) hdu_x hdv_x).mpr
      hcons_lin⟩

/-! ### Section 4: Positive and Negative Witnesses on `Fin 2 → ℝ` -/

private def constDiagMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]

private def linTravelingWave (t x : ℝ) : Fin 2 → ℝ := fun i ↦ x - (![1, 2] : Fin 2 → ℝ) i * t

private lemma hasDerivAt_linTravelingWave_t (t x : ℝ) :
    HasDerivAt (fun s ↦ linTravelingWave s x) (fun i ↦ -((![1, 2] : Fin 2 → ℝ) i)) t :=
  hasDerivAt_pi.mpr fun i ↦ by
    simpa [linTravelingWave] using
      (hasDerivAt_const t x).fun_sub ((hasDerivAt_id t).const_mul ((![1, 2] : Fin 2 → ℝ) i))

private lemma hasDerivAt_linTravelingWave_x (t x : ℝ) :
    HasDerivAt (fun y ↦ linTravelingWave t y) (fun _ ↦ 1) x :=
  hasDerivAt_pi.mpr fun i ↦ by
    simpa [linTravelingWave] using
      (hasDerivAt_id x).fun_sub (hasDerivAt_const x ((![1, 2] : Fin 2 → ℝ) i * t))

/-- Positive witness for `SatisfiesLinearizedGTVEquation` on `Fin 2 → ℝ`. -/
theorem exists_satisfiesLinearizedGTVEquation :
    ∃ (A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ → ℝ → Fin 2 → ℝ),
      SatisfiesLinearizedGTVEquation A u v 0 0 := by
  refine ⟨fun _ ↦ constDiagMatrix, linTravelingWave, linTravelingWave,
    (hasDerivAt_linTravelingWave_t 0 0).differentiableAt,
    (hasDerivAt_linTravelingWave_x 0 0).differentiableAt,
    (hasDerivAt_linTravelingWave_x 0 0).differentiableAt,
    fun _ _ ↦ differentiableAt_const _, ?_⟩
  rw [(hasDerivAt_linTravelingWave_t 0 0).deriv, (hasDerivAt_linTravelingWave_x 0 0).deriv]
  ext i; fin_cases i <;> simp [constDiagMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Negative witness for `SatisfiesLinearizedGTVEquation` on `Fin 2 → ℝ`. -/
theorem exists_not_satisfiesLinearizedGTVEquation :
    ∃ (A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ → ℝ → Fin 2 → ℝ),
      ¬ SatisfiesLinearizedGTVEquation A u v 0 0 := by
  refine ⟨fun _ ↦ constDiagMatrix, fun _ _ ↦ 0, fun t _ _ ↦ t, fun h ↦ ?_⟩
  have ht : HasDerivAt (fun s : ℝ ↦ (fun _ : Fin 2 ↦ s)) (fun _ ↦ (1 : ℝ)) 0 :=
    hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_id (0 : ℝ)
  have hx : HasDerivAt (fun _ : ℝ ↦ (fun _ : Fin 2 ↦ (0 : ℝ))) (fun _ ↦ (0 : ℝ)) 0 :=
    hasDerivAt_const (0 : ℝ) (fun _ : Fin 2 ↦ (0 : ℝ))
  have heq := congrFun h.2.2.2.2 0
  change (deriv (fun s : ℝ ↦ (fun _ : Fin 2 ↦ s)) 0 +
      constDiagMatrix.mulVec (deriv (fun _ : ℝ ↦ (fun _ : Fin 2 ↦ (0 : ℝ))) 0) +
      fun h' : Fin 2 ↦ ∑ j : Fin 2,
        fderiv ℝ (fun _ : Fin 2 → ℝ ↦ constDiagMatrix h' j) 0 (fun _ ↦ (0 : ℝ)) *
          deriv (fun _ : ℝ ↦ (fun _ : Fin 2 ↦ (0 : ℝ))) 0 j) 0 = 0 at heq
  rw [ht.deriv, hx.deriv] at heq
  simp [Matrix.mulVec, dotProduct] at heq

/-- Positive witness for `SatisfiesConservativeLinearizedGTVEquation` on `Fin 2 → ℝ`. -/
theorem exists_satisfiesConservativeLinearizedGTVEquation :
    ∃ (A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ → ℝ → Fin 2 → ℝ),
      SatisfiesConservativeLinearizedGTVEquation A u v 0 0 := by
  have hd : HasDerivAt (fun y ↦ constDiagMatrix.mulVec (linTravelingWave 0 y))
      (fun i ↦ (![1, 2] : Fin 2 → ℝ) i) 0 := by
    have heq : (fun y ↦ constDiagMatrix.mulVec (linTravelingWave 0 y)) =
        fun y i ↦ (![1, 2] : Fin 2 → ℝ) i * y := by
      ext y i; fin_cases i <;>
        simp [constDiagMatrix, linTravelingWave, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]
    exact hasDerivAt_pi.mpr fun i ↦ by simpa using (hasDerivAt_id (0 : ℝ)).const_mul _
  refine ⟨fun _ ↦ constDiagMatrix, linTravelingWave, linTravelingWave,
    (hasDerivAt_linTravelingWave_t 0 0).differentiableAt, hd.differentiableAt, ?_⟩
  rw [(hasDerivAt_linTravelingWave_t 0 0).deriv, hd.deriv]
  ext i; fin_cases i <;> simp

/-- Negative witness for `SatisfiesConservativeLinearizedGTVEquation` on `Fin 2 → ℝ`. -/
theorem exists_not_satisfiesConservativeLinearizedGTVEquation :
    ∃ (A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ → ℝ → Fin 2 → ℝ),
      ¬ SatisfiesConservativeLinearizedGTVEquation A u v 0 0 := by
  refine ⟨fun _ ↦ constDiagMatrix, fun _ _ ↦ 0, fun t _ _ ↦ t, fun h ↦ ?_⟩
  have ht : HasDerivAt (fun s : ℝ ↦ (fun _ : Fin 2 ↦ s)) (fun _ ↦ (1 : ℝ)) 0 :=
    hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_id (0 : ℝ)
  have hx : HasDerivAt (fun _ : ℝ ↦ constDiagMatrix.mulVec (fun _ : Fin 2 ↦ (0 : ℝ))) 0 0 :=
    hasDerivAt_const (0 : ℝ) _
  have heq := congrFun h.2.2 0
  change (deriv (fun s : ℝ ↦ (fun _ : Fin 2 ↦ s)) 0 +
      deriv (fun _ : ℝ ↦ constDiagMatrix.mulVec (fun _ : Fin 2 ↦ (0 : ℝ))) 0) 0 = 0 at heq
  rw [ht.deriv, hx.deriv] at heq
  simp at heq

/-- Positive witness for `SatisfiesGTVShiftODE` on `Fin 2 → ℝ`. -/
theorem exists_satisfiesGTVShiftODE :
    ∃ (lam : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ)
      (uPlus uMinus u_xPlus u_xMinus vPlus vMinus : Fin 2 → ℝ) (ξ ξ' : ℝ),
      ξ' ≠ 0 ∧ SatisfiesGTVShiftODE lam uPlus uMinus u_xPlus u_xMinus vPlus vMinus ξ ξ' := by
  refine ⟨fun p ↦ p.1 0, 0, 0, 0, 0, ![1, 0], 0, 0, 1, one_ne_zero, ?_⟩
  have hclm : HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 0)
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))) (0, 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))).hasFDerivAt
  rw [satisfiesGTVShiftODE_iff, hclm.fderiv]
  exact ⟨hclm.differentiableAt, by simp⟩

/-- Negative witness for `SatisfiesGTVShiftODE` on `Fin 2 → ℝ`. -/
theorem exists_not_satisfiesGTVShiftODE :
    ∃ (lam : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ)
      (uPlus uMinus u_xPlus u_xMinus vPlus vMinus : Fin 2 → ℝ) (ξ ξ' : ℝ),
      ¬ SatisfiesGTVShiftODE lam uPlus uMinus u_xPlus u_xMinus vPlus vMinus ξ ξ' :=
  ⟨fun _ ↦ 0, 0, 0, 0, 0, 0, 0, 0, 1, fun h ↦ by simp [satisfiesGTVShiftODE_iff] at h⟩

/-- Positive witness for `SatisfiesGTVInterfaceCondition` on `Fin 2 → ℝ`. -/
theorem exists_satisfiesGTVInterfaceCondition :
    ∃ (l : Fin 2 → (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ) (kα : Fin 2)
      (uPlus uMinus u_xPlus u_xMinus vPlus vMinus : Fin 2 → ℝ) (ξ : ℝ),
      uPlus ≠ uMinus ∧
        SatisfiesGTVInterfaceCondition l kα uPlus uMinus u_xPlus u_xMinus vPlus vMinus ξ := by
  refine ⟨fun i _ ↦ Pi.single i 1, 0, ![1, 0], 0, 0, 0, ![1, 0], 0, 0,
    fun h ↦ by have h0 := congrFun h 0; norm_num at h0, fun i hik ↦ ?_⟩
  fin_cases i
  · exact absurd rfl hik
  · exact ⟨differentiableAt_const _, by simp [dotProduct, Fin.sum_univ_two]⟩

/-- Negative witness for `SatisfiesGTVInterfaceCondition` on `Fin 2 → ℝ`. -/
theorem exists_not_satisfiesGTVInterfaceCondition :
    ∃ (l : Fin 2 → (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ) (kα : Fin 2)
      (uPlus uMinus u_xPlus u_xMinus vPlus vMinus : Fin 2 → ℝ) (ξ : ℝ),
      ¬ SatisfiesGTVInterfaceCondition l kα uPlus uMinus u_xPlus u_xMinus vPlus vMinus ξ := by
  refine ⟨fun i _ ↦ Pi.single i 1, 0, ![1, 0], 0, 0, 0, ![0, 1], 0, 0, fun h ↦ ?_⟩
  have h1 := (h 1 (by decide)).2
  simp [dotProduct, Fin.sum_univ_two] at h1

/-- Positive witness for `SatisfiesBressanMarsonGTVSystem` on `Fin 2 → ℝ`. -/
theorem exists_satisfiesBressanMarsonGTVSystem :
    ∃ (A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (lam : Fin 2 → (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ)
      (l : Fin 2 → (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ)
      (kJ : Fin 1 → Fin 2) (T : ℝ)
      (u v : ℝ → ℝ → Fin 2 → ℝ) (xJ ξ : ℝ → Fin 1 → ℝ)
      (uPlus uMinus u_xPlus u_xMinus vPlus vMinus : ℝ → Fin 1 → Fin 2 → ℝ)
      (v₀ : ℝ → Fin 2 → ℝ) (ξ₀ : Fin 1 → ℝ),
      SatisfiesBressanMarsonGTVSystem A lam l kJ T u v xJ ξ
        uPlus uMinus u_xPlus u_xMinus vPlus vMinus v₀ ξ₀ := by
  refine ⟨fun _ ↦ constDiagMatrix, fun i _ ↦ (![1, 2] : Fin 2 → ℝ) i,
    fun i _ ↦ Pi.single i 1, fun _ ↦ 0, 1,
    linTravelingWave, linTravelingWave, fun t _ ↦ t, fun _ _ ↦ 0,
    fun _ _ ↦ ![1, 0], fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0,
    fun _ _ ↦ ![1, 0], fun _ _ ↦ 0, linTravelingWave 0, fun _ ↦ 0,
    zero_lt_one, ?_, ?_, ?_, rfl, rfl⟩
  · intro t _ x _
    refine ⟨(hasDerivAt_linTravelingWave_t t x).differentiableAt,
      (hasDerivAt_linTravelingWave_x t x).differentiableAt,
      (hasDerivAt_linTravelingWave_x t x).differentiableAt,
      fun _ _ ↦ differentiableAt_const _, ?_⟩
    rw [(hasDerivAt_linTravelingWave_t t x).deriv, (hasDerivAt_linTravelingWave_x t x).deriv]
    ext i; fin_cases i <;> simp [constDiagMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro t _ _
    exact ⟨differentiableAt_const (0 : ℝ), differentiableAt_const _, by simp⟩
  · intro t _ _ i hik
    fin_cases i
    · exact absurd rfl hik
    · exact ⟨differentiableAt_const _, by simp [dotProduct, Fin.sum_univ_two]⟩

/-- Negative witness for `SatisfiesBressanMarsonGTVSystem` on `Fin 2 → ℝ`. -/
theorem exists_not_satisfiesBressanMarsonGTVSystem :
    ∃ (A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (lam : Fin 2 → (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ)
      (l : Fin 2 → (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ)
      (kJ : Fin 1 → Fin 2) (T : ℝ)
      (u v : ℝ → ℝ → Fin 2 → ℝ) (xJ ξ : ℝ → Fin 1 → ℝ)
      (uPlus uMinus u_xPlus u_xMinus vPlus vMinus : ℝ → Fin 1 → Fin 2 → ℝ)
      (v₀ : ℝ → Fin 2 → ℝ) (ξ₀ : Fin 1 → ℝ),
      ¬ SatisfiesBressanMarsonGTVSystem A lam l kJ T u v xJ ξ
        uPlus uMinus u_xPlus u_xMinus vPlus vMinus v₀ ξ₀ :=
  ⟨fun _ ↦ constDiagMatrix, fun _ _ ↦ 0, fun i _ ↦ Pi.single i 1, fun _ ↦ 0, 0,
    linTravelingWave, linTravelingWave, fun _ _ ↦ 0, fun _ _ ↦ 0,
    fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0,
    fun _ _ ↦ 0, fun _ _ ↦ 0, linTravelingWave 0, fun _ ↦ 0,
    fun h ↦ lt_irrefl 0 h.1⟩

end GTVEvolutionSystem

end PaperLib.PDE.HyperbolicGTV
