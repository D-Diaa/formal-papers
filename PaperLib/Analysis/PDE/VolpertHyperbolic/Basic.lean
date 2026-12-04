module

public import PaperLib.Analysis.PDE.HyperbolicGTV.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonconservative Quasilinear Hyperbolic Systems, Riemann Invariants, and Volpert–Lax Waves

This module develops general one-dimensional theory for quasilinear hyperbolic systems
$\partial_t u + A(u)\,\partial_x u = 0$ on $\mathbb{R}^n$ without assuming a conservative flux
$f$ with $A = Df$, building directly on `PaperLib.Analysis.PDE.HyperbolicGTV.Basic`:

1. **Schwarz nonconservativity and affine Volpert midpoint evaluation**: conservativity on state
   sets (`IsConservativeMatrixOn`), the mixed-partial refutation criterion
   (`not_isConservativeMatrixOn_of_mixed_partial_ne`), and midpoint evaluation of
   `averagedJacobian` on affine entries (`averagedJacobian_entry_of_affine`,
   `averagedJacobian_entry_eq_midpoint_of_affine`).
2. **Riemann invariants, diagonalized transport, and characteristics**: state gradients
   (`stateGradVec`), Riemann invariants (`IsRiemannInvariantOn`), variable-speed scalar transport
   (`IsScalarTransportOn`), left-eigenpair projection (`isScalarTransportOn_comp_of_leftEigenpair`),
   two-way linear-isomorphism diagonalization
   (`satisfiesQuasilinearSystem_iff_riemannInvariants_of_linearEquiv`), and characteristic
   constancy (`const_along_characteristic_of_isScalarTransportOn`).
3. **Spacetime ray cones and centered rarefaction waves**: similarity-slope cones (`rayCone`),
   centered rarefaction profiles (`IsCenteredRarefactionOn`), the two-way self-similar PDE
   equivalence (`satisfiesQuasilinearSystem_selfSimilar_iff_isCenteredRarefactionOn`), and
   Riemann-invariant constancy (`riemannInvariant_const_along_rarefaction`).
4. **Volpert–Lax shocks, piecewise ray-cone solutions, and self-similar traces**: admissible and
   strict Volpert–Lax shocks (`IsVolpertLaxShock`, `IsStrictVolpertLaxShock`), open ray half-planes
   (`leftRayHalf`, `rightRayHalf`), piecewise Volpert–Lax solutions (`IsPiecewiseVolpertLaxSolOn`),
   self-similar ray/initial/boundary trace helpers, and single-shock step equivalence
   (`isPiecewiseVolpertLaxSolOn_shockStep`, `isPiecewiseVolpertLaxSolOn_shockStep_iff`).
5. **Non-vacuity and sharpness witnesses (`Fin 2 → ℝ`)**: the genuinely nonconservative affine
   system `nonconsWitnessMatrix`, its strict Volpert–Lax shock, centered rarefaction fan, and
   non-Lax Volpert Rankine–Hugoniot expansion jump.

## Main declarations

- `IsConservativeMatrixOn`, `IsConservativeMatrixOn.mono`, `isConservativeMatrixOn_const`,
  `not_isConservativeMatrixOn_of_mixed_partial_ne`, `averagedJacobian_entry_of_affine`,
  `averagedJacobian_entry_eq_midpoint_of_affine`, `stateGradVec`,
  `stateGradVec_dotProduct_eq_fderiv`, `stateGradVec_linearMap`, `IsRiemannInvariantOn`,
  `isRiemannInvariantOn_of_leftEigenpair_of_ne`, `IsScalarTransportOn`,
  `isScalarTransportOn_comp_of_leftEigenpair`,
  `satisfiesQuasilinearSystem_iff_riemannInvariants_of_linearEquiv`,
  `hasDerivWithinAt_zero_along_characteristic`, `hasDerivAt_zero_along_characteristic`,
  `const_along_characteristic_of_isScalarTransportOn`, `const_along_characteristic_of_hasDerivAt`,
  `rayCone`, `mk_mul_mem_rayCone`, `rayCone_Ioi_zero`, `rayCone_Ioo`, `rayCone_mono`,
  `isOpen_rayCone`, `IsCenteredRarefactionOn`,
  `satisfiesQuasilinearSystem_selfSimilar_iff_isCenteredRarefactionOn`,
  `riemannInvariant_const_along_rarefaction`, `IsVolpertLaxShock`, `not_isVolpertLaxShock_self`,
  `IsStrictVolpertLaxShock`, `IsStrictVolpertLaxShock.isVolpertLaxShock`, `leftRayHalf`,
  `isOpen_leftRayHalf`, `nhdsWithin_leftRayHalf_neBot`, `rightRayHalf`, `isOpen_rightRayHalf`,
  `nhdsWithin_rightRayHalf_neBot`, `satisfiesQuasilinearSystem_const`,
  `satisfiesQuasilinearSystem_congr_of_isOpen`, `IsPiecewiseVolpertLaxSolOn`,
  `isPiecewiseVolpertLaxSolOn_const`, `IsPiecewiseVolpertLaxSolOn.mono`,
  `IsPiecewiseVolpertLaxSolOn.congr_on_rayCone`, `tendsto_selfSimilar_leftRayHalf`,
  `tendsto_selfSimilar_rightRayHalf`, `tendsto_selfSimilar_init_of_eventually_const`,
  `tendsto_selfSimilar_boundary`, `isPiecewiseVolpertLaxSolOn_shockStep`,
  `isPiecewiseVolpertLaxSolOn_shockStep_iff`, `nonconsWitnessMatrix`, `nonconsWitnessSpeeds`,
  `not_isConservativeMatrixOn_nonconsWitnessMatrix`, `averagedJacobian_nonconsWitnessMatrix`,
  `isStrictVolpertLaxShock_nonconsWitnessMatrix`, `isPiecewiseVolpertLaxSolOn_nonconsWitnessMatrix`,
  `not_isVolpertLaxShock_nonconsWitnessMatrix_expansion`,
  `not_isPiecewiseVolpertLaxSolOn_nonconsWitnessMatrix_expansion`,
  `isCenteredRarefactionOn_nonconsWitnessMatrix`.
-/

public section

open Set Filter Topology MeasureTheory
open scoped Interval

namespace PaperLib.PDE.VolpertHyperbolic

open PaperLib.Analysis.PDE.HyperbolicGTV

/-! ### Section 1: Schwarz Nonconservativity and Affine Volpert Midpoint Evaluation -/

section NonconservativeAndAffineVolpert

variable {n : ℕ}

private lemma pi_eq_sum_smul_single (v : Fin n → ℝ) :
    v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
  ext k; simp [Finset.sum_apply, Pi.single_apply]

/-- Conservativity predicate for a matrix field $A : \mathbb{R}^n \to \mathbb{R}^{n \times n}$ on a
state set $G \subseteq \mathbb{R}^n$: there exists a $C^2$ flux $f : \mathbb{R}^n \to \mathbb{R}^n$
on $G$ whose Jacobian matrix agrees with $A$ at every state in $G$. -/
def IsConservativeMatrixOn (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (G : Set (Fin n → ℝ)) : Prop :=
  ∃ f : (Fin n → ℝ) → (Fin n → ℝ), ContDiffOn ℝ 2 f G ∧ ∀ u ∈ G, A u = jacobianMatrix f u

@[grind =]
lemma isConservativeMatrixOn_iff {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {G : Set (Fin n → ℝ)} :
    IsConservativeMatrixOn A G ↔ ∃ f, ContDiffOn ℝ 2 f G ∧ ∀ u ∈ G, A u = jacobianMatrix f u :=
  Iff.rfl

/-- Monotonicity of `IsConservativeMatrixOn` under shrinking the state set. -/
lemma IsConservativeMatrixOn.mono {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {G G' : Set (Fin n → ℝ)} (h : IsConservativeMatrixOn A G) (hsub : G' ⊆ G) :
    IsConservativeMatrixOn A G' :=
  let ⟨f, hf, hA⟩ := h; ⟨f, hf.mono hsub, fun u hu ↦ hA u (hsub hu)⟩

/-- Every constant $n \times n$ matrix field is conservative on any state set $G$, realized by the
linear flux $f(u) = M u$. -/
theorem isConservativeMatrixOn_const (M : Matrix (Fin n) (Fin n) ℝ) (G : Set (Fin n → ℝ)) :
    IsConservativeMatrixOn (fun _ ↦ M) G := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi fun h ↦
    ∑ j : Fin n, M h j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
  refine ⟨L, L.contDiff.contDiffOn, fun u _ ↦ ?_⟩
  ext h j
  have hLh : (fun v : Fin n → ℝ ↦ L v h) =
      ((ContinuousLinearMap.proj (R := ℝ) h).comp L : (Fin n → ℝ) →L[ℝ] ℝ) := rfl
  rw [jacobianMatrix_apply, hLh, ContinuousLinearMap.fderiv]; simp [L, Pi.single_apply]

/-- Schwarz nonconservativity criterion: if $G \subseteq \mathbb{R}^n$ is open, $u \in G$, and
there exist indices $h, j, m$ at which the directional derivatives
$\partial_{u_m} A_{hj}(u) \neq \partial_{u_j} A_{hm}(u)$ disagree, then $A$ is not conservative on
$G$. -/
theorem not_isConservativeMatrixOn_of_mixed_partial_ne
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {G : Set (Fin n → ℝ)} {u : Fin n → ℝ}
    (hG : IsOpen G) (hu : u ∈ G) {h j m : Fin n}
    (hne : fderiv ℝ (fun v ↦ A v h j) u (Pi.single m 1) ≠
      fderiv ℝ (fun v ↦ A v h m) u (Pi.single j 1)) : ¬ IsConservativeMatrixOn A G := by
  rintro ⟨f, hf, hA⟩
  have heq_entry : ∀ k : Fin n,
      (fun v ↦ A v h k) =ᶠ[nhds u] fun v ↦ jacobianMatrix f v h k := fun k ↦
    Filter.eventually_of_mem (hG.mem_nhds hu) fun v hv ↦ congrArg (fun M ↦ M h k) (hA v hv)
  have h1 := DFunLike.congr_fun ((heq_entry j).fderiv_eq (𝕜 := ℝ)) (Pi.single m 1)
  have h2 := DFunLike.congr_fun ((heq_entry m).fderiv_eq (𝕜 := ℝ)) (Pi.single j 1)
  exact hne (h1.trans ((jacobianMatrix_hessian_symm hG hf hu h j m).trans h2.symm))

/-- Midpoint evaluation of an affine entry of Volpert's path-averaged matrix: if the $(h, j)$ entry
of $A$ has the affine form $A(v)_{hj} = c_0 + d \cdot v$, then $\bar{A}(u^+, u^-)_{hj}$ equals the
arithmetic mean $(A(u^+)_{hj} + A(u^-)_{hj}) / 2$. -/
theorem averagedJacobian_entry_of_affine {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {h j : Fin n} {c₀ : ℝ} {d : Fin n → ℝ}
    (hA : ∀ v : Fin n → ℝ, A v h j = c₀ + d ⬝ᵥ v) (uPlus uMinus : Fin n → ℝ) :
    averagedJacobian A uPlus uMinus h j = (A uPlus h j + A uMinus h j) / 2 := by
  let a : ℝ := c₀ + d ⬝ᵥ uMinus; let b : ℝ := d ⬝ᵥ uPlus - d ⬝ᵥ uMinus
  have hseg : ∀ θ : ℝ, A (segmentPoint uPlus uMinus θ) h j = a + θ * b := fun θ ↦ by
    rw [hA, segmentPoint_def, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]; ring
  have hprim : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ ↦ a * τ + b / 2 * (τ * τ)) (a + θ * b) θ := fun θ _ ↦ by
    have hd1 : HasDerivAt (fun τ : ℝ ↦ a * τ) (a * 1) θ := (hasDerivAt_id' θ).const_mul a
    have hd2 : HasDerivAt (fun τ : ℝ ↦ b / 2 * (τ * τ)) (b / 2 * (1 * θ + θ * 1)) θ :=
      ((hasDerivAt_id' θ).mul (hasDerivAt_id' θ)).const_mul (b / 2)
    convert hd1.fun_add hd2 using 1; ring
  have hint : IntervalIntegrable (fun θ : ℝ ↦ a + θ * b) volume 0 1 :=
    (continuous_const.add (continuous_id.mul continuous_const)).intervalIntegrable 0 1
  rw [averagedJacobian_apply]; simp_rw [hseg]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint, hA uPlus, hA uMinus]
  dsimp only [a, b]; ring

/-- Midpoint-state evaluation of an affine entry of Volpert's path-averaged matrix: if
$A(v)_{hj} = c_0 + d \cdot v$, then
$\bar{A}(u^+, u^-)_{hj} = A\bigl(\frac{1}{2}(u^+ + u^-)\bigr)_{hj}$. -/
theorem averagedJacobian_entry_eq_midpoint_of_affine
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {h j : Fin n} {c₀ : ℝ} {d : Fin n → ℝ}
    (hA : ∀ v : Fin n → ℝ, A v h j = c₀ + d ⬝ᵥ v) (uPlus uMinus : Fin n → ℝ) :
    averagedJacobian A uPlus uMinus h j = A ((2⁻¹ : ℝ) • (uPlus + uMinus)) h j := by
  rw [averagedJacobian_entry_of_affine hA, hA uPlus, hA uMinus, hA, dotProduct_smul,
    dotProduct_add, smul_eq_mul]; ring

end NonconservativeAndAffineVolpert

/-! ### Section 2: Riemann Invariants, Diagonalized Scalar Transport, and Characteristics -/

section RiemannInvariantsAndTransport

variable {n : ℕ}

/-- State-space coordinate gradient vector $\nabla_u w(u) \in \mathbb{R}^n$ of a scalar state
functional $w : \mathbb{R}^n \to \mathbb{R}$ at $u$, whose $j$-th component is $Dw(u)(e_j)$. -/
@[expose]
noncomputable def stateGradVec (w : (Fin n → ℝ) → ℝ) (u : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ fderiv ℝ w u (Pi.single j 1)

lemma stateGradVec_def (w : (Fin n → ℝ) → ℝ) (u : Fin n → ℝ) :
    stateGradVec w u = fun j ↦ fderiv ℝ w u (Pi.single j 1) := rfl

@[simp, grind =]
lemma stateGradVec_apply (w : (Fin n → ℝ) → ℝ) (u : Fin n → ℝ) (j : Fin n) :
    stateGradVec w u j = fderiv ℝ w u (Pi.single j 1) := rfl

/-- Pairing `stateGradVec w u` with any vector $v \in \mathbb{R}^n$ computes the directional
Fréchet derivative $Dw(u)\, v$. -/
theorem stateGradVec_dotProduct_eq_fderiv (w : (Fin n → ℝ) → ℝ) (u v : Fin n → ℝ) :
    stateGradVec w u ⬝ᵥ v = fderiv ℝ w u v := by
  conv_rhs => rw [pi_eq_sum_smul_single v]
  simp [dotProduct, map_sum, map_smul, mul_comm]

private lemma linearMap_eq_clm (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    (L : (Fin n → ℝ) → ℝ) = (∑ j : Fin n, L (Pi.single j 1) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j : (Fin n → ℝ) →L[ℝ] ℝ) := by
  ext v; conv_lhs => rw [pi_eq_sum_smul_single v]
  simp [map_sum, map_smul, mul_comm]

/-- For a linear functional $L : \mathbb{R}^n \to \mathbb{R}$, `stateGradVec L u` has constant
entries $L(e_j)$ independent of $u$. -/
@[simp, grind =]
theorem stateGradVec_linearMap (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (u : Fin n → ℝ) :
    stateGradVec L u = fun j ↦ L (Pi.single j 1) := by
  ext j; rw [stateGradVec_apply, linearMap_eq_clm L, ContinuousLinearMap.fderiv]

@[grind =]
lemma stateGradVec_linearMap_apply (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (u : Fin n → ℝ) (j : Fin n) :
    stateGradVec L u j = L (Pi.single j 1) := congrFun (stateGradVec_linearMap L u) j

/-- Riemann invariant predicate on a state set $G \subseteq \mathbb{R}^n$: at every $u \in G$, the
scalar functional $w : \mathbb{R}^n \to \mathbb{R}$ is Fréchet differentiable and its directional
derivative along the right eigenvector field $r(u)$ vanishes ($Dw(u)\, r(u) = 0$). -/
def IsRiemannInvariantOn (w : (Fin n → ℝ) → ℝ) (r : (Fin n → ℝ) → (Fin n → ℝ))
    (G : Set (Fin n → ℝ)) : Prop :=
  ∀ u ∈ G, DifferentiableAt ℝ w u ∧ fderiv ℝ w u (r u) = 0

@[grind =]
lemma isRiemannInvariantOn_iff {w : (Fin n → ℝ) → ℝ} {r : (Fin n → ℝ) → (Fin n → ℝ)}
    {G : Set (Fin n → ℝ)} :
    IsRiemannInvariantOn w r G ↔ ∀ u ∈ G, DifferentiableAt ℝ w u ∧ fderiv ℝ w u (r u) = 0 :=
  Iff.rfl

/-- Any differentiable scalar state functional whose gradient $\nabla_u w(u)$ is a left eigenvector
of $A(u)$ for an eigenvalue $\mu(u) \neq \lambda(u)$ is automatically a Riemann invariant along a
right eigenvector field $r(u)$ for $\lambda(u)$. -/
theorem isRiemannInvariantOn_of_leftEigenpair_of_ne
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {w μ lam : (Fin n → ℝ) → ℝ} {r : (Fin n → ℝ) → (Fin n → ℝ)} {G : Set (Fin n → ℝ)}
    (hw : ∀ u ∈ G, DifferentiableAt ℝ w u)
    (hl : ∀ u ∈ G, IsLeftEigenpair (A u) (μ u) (stateGradVec w u))
    (hr : ∀ u ∈ G, IsRightEigenpair (A u) (lam u) (r u))
    (hne : ∀ u ∈ G, μ u ≠ lam u) :
    IsRiemannInvariantOn w r G := fun u hu ↦
  ⟨hw u hu, by
    rw [← stateGradVec_dotProduct_eq_fderiv]
    exact dotProduct_eq_zero_of_eigenpair_of_ne (hl u hu) (hr u hu) (hne u hu)⟩

/-- Classical scalar transport equation $\partial_t v(t, x) + c(t, x)\,\partial_x v(t, x) = 0$ on a
spacetime set $\Omega \subseteq \mathbb{R} \times \mathbb{R}$, pairing partial differentiability in
$t$ and $x$ with the transport identity at every $p = (t, x) \in \Omega$. -/
def IsScalarTransportOn (c : ℝ → ℝ → ℝ) (v : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ v t p.2) p.1 ∧
    DifferentiableAt ℝ (fun x ↦ v p.1 x) p.2 ∧
    deriv (fun t ↦ v t p.2) p.1 + c p.1 p.2 * deriv (fun x ↦ v p.1 x) p.2 = 0

@[grind =]
lemma isScalarTransportOn_iff {c : ℝ → ℝ → ℝ} {v : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} :
    IsScalarTransportOn c v Ω ↔
      ∀ p ∈ Ω, DifferentiableAt ℝ (fun t ↦ v t p.2) p.1 ∧
        DifferentiableAt ℝ (fun x ↦ v p.1 x) p.2 ∧
        deriv (fun t ↦ v t p.2) p.1 + c p.1 p.2 * deriv (fun x ↦ v p.1 x) p.2 = 0 := Iff.rfl

/-- Diagonalized scalar transport of $w(u(t, x))$ along a classical solution $u$ of
$\partial_t u + A(u)\,\partial_x u = 0$ on $\Omega$ whenever $\nabla_u w(u(t, x))$ is a left
eigenvector of $A(u(t, x))$ with speed $\mu(u(t, x))$. -/
theorem isScalarTransportOn_comp_of_leftEigenpair
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {u : ℝ → ℝ → Fin n → ℝ} {Ω : Set (ℝ × ℝ)}
    {w μ : (Fin n → ℝ) → ℝ}
    (hSys : SatisfiesQuasilinearSystem A u Ω)
    (hw : ∀ p ∈ Ω, DifferentiableAt ℝ w (u p.1 p.2))
    (heig : ∀ p ∈ Ω, IsLeftEigenpair (A (u p.1 p.2)) (μ (u p.1 p.2))
      (stateGradVec w (u p.1 p.2))) :
    IsScalarTransportOn (fun t x ↦ μ (u t x)) (fun t x ↦ w (u t x)) Ω := by
  intro p hp
  have hp_sys := satisfiesQuasilinearSystem_iff.mp hSys p hp
  let ut : Fin n → ℝ := fun j ↦ deriv (fun t ↦ u t p.2 j) p.1
  let ux : Fin n → ℝ := fun j ↦ deriv (fun x ↦ u p.1 x j) p.2
  have hdu_t : HasDerivAt (fun t ↦ u t p.2) ut p.1 :=
    hasDerivAt_pi.mpr fun j ↦ (hp_sys j).1.hasDerivAt
  have hdu_x : HasDerivAt (fun x ↦ u p.1 x) ux p.2 :=
    hasDerivAt_pi.mpr fun j ↦ (hp_sys j).2.1.hasDerivAt
  have hwt : HasDerivAt (fun t ↦ w (u t p.2)) (fderiv ℝ w (u p.1 p.2) ut) p.1 :=
    (hw p hp).hasFDerivAt.comp_hasDerivAt p.1 hdu_t
  have hwx : HasDerivAt (fun x ↦ w (u p.1 x)) (fderiv ℝ w (u p.1 p.2) ux) p.2 :=
    (hw p hp).hasFDerivAt.comp_hasDerivAt p.2 hdu_x
  have hut_eq : ut = -(A (u p.1 p.2)).mulVec ux := by
    ext j; exact eq_neg_of_add_eq_zero_left (hp_sys j).2.2
  refine ⟨hwt.differentiableAt, hwx.differentiableAt, ?_⟩
  rw [hwt.deriv, hwx.deriv, ← stateGradVec_dotProduct_eq_fderiv,
    ← stateGradVec_dotProduct_eq_fderiv, hut_eq, dotProduct_neg,
    (heig p hp).dotProduct_mulVec]
  ring

private lemma hasDerivAt_linearMap_comp {g : ℝ → Fin n → ℝ} {g' : Fin n → ℝ} {s : ℝ}
    (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hg : ∀ j : Fin n, HasDerivAt (fun τ ↦ g τ j) (g' j) s) :
    HasDerivAt (fun τ ↦ L (g τ)) (L g') s := by
  have heq : (fun τ ↦ L (g τ)) = fun τ ↦ ∑ j : Fin n, L (Pi.single j 1) * g τ j := by
    ext τ; conv_lhs => rw [pi_eq_sum_smul_single (g τ)]
    simp [map_sum, map_smul, mul_comm]
  have hval : L g' = ∑ j : Fin n, L (Pi.single j 1) * g' j := by
    conv_lhs => rw [pi_eq_sum_smul_single g']
    simp [map_sum, map_smul, mul_comm]
  rw [heq, hval]; exact HasDerivAt.fun_sum fun j _ ↦ (hg j).const_mul (L (Pi.single j 1))

/-- Full two-way diagonalization equivalence for a linear Riemann-invariant isomorphism
$W : \mathbb{R}^n \simeq_{\mathbb{R}} \mathbb{R}^n$ whose rows are left eigenvectors of $A(u)$ with
speeds $\mu_i(u)$ on $\Omega$: $u$ satisfies $\partial_t u + A(u)\,\partial_x u = 0$ on $\Omega$ if
and only if each scalar component $w_i(t, x) = (W(u(t, x)))_i$ satisfies the scalar transport
equation $\partial_t w_i + \mu_i(u)\,\partial_x w_i = 0$ on $\Omega$. -/
theorem satisfiesQuasilinearSystem_iff_riemannInvariants_of_linearEquiv
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {u : ℝ → ℝ → Fin n → ℝ} {Ω : Set (ℝ × ℝ)}
    (W : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) {μ : (Fin n → ℝ) → Fin n → ℝ}
    (heig : ∀ p ∈ Ω, ∀ i : Fin n,
      IsLeftEigenpair (A (u p.1 p.2)) (μ (u p.1 p.2) i) (fun j ↦ W (Pi.single j 1) i)) :
    SatisfiesQuasilinearSystem A u Ω ↔
      ∀ i : Fin n, IsScalarTransportOn (fun t x ↦ μ (u t x) i) (fun t x ↦ W (u t x) i) Ω := by
  let rowL : Fin n → (Fin n → ℝ) →ₗ[ℝ] ℝ := fun i ↦ (LinearMap.proj i).comp W.toLinearMap
  let invL : Fin n → (Fin n → ℝ) →ₗ[ℝ] ℝ := fun k ↦ (LinearMap.proj k).comp W.symm.toLinearMap
  constructor
  · intro hSys i
    have hrow_eq : (fun v : Fin n → ℝ ↦ W v i) = rowL i := rfl
    have hrow_diff : ∀ p ∈ Ω, DifferentiableAt ℝ (fun v ↦ W v i) (u p.1 p.2) := fun p _ ↦ by
      rw [hrow_eq, linearMap_eq_clm (rowL i)]; exact ContinuousLinearMap.differentiableAt _
    refine isScalarTransportOn_comp_of_leftEigenpair
      (μ := fun v ↦ μ v i) (w := fun v ↦ W v i) hSys hrow_diff fun p hp ↦ ?_
    rw [hrow_eq, stateGradVec_linearMap (rowL i)]; exact heig p hp i
  · intro hTrans
    rw [satisfiesQuasilinearSystem_iff]; intro p hp k
    have hWt : ∀ i : Fin n, HasDerivAt (fun t ↦ W (u t p.2) i)
        (deriv (fun t ↦ W (u t p.2) i) p.1) p.1 := fun i ↦ (hTrans i p hp).1.hasDerivAt
    have hWx : ∀ i : Fin n, HasDerivAt (fun x ↦ W (u p.1 x) i)
        (deriv (fun x ↦ W (u p.1 x) i) p.2) p.2 := fun i ↦ (hTrans i p hp).2.1.hasDerivAt
    have hut : ∀ j : Fin n, HasDerivAt (fun t ↦ u t p.2 j)
        (invL j fun i ↦ deriv (fun t ↦ W (u t p.2) i) p.1) p.1 := fun j ↦ by
      have heq : (fun t ↦ u t p.2 j) = fun t ↦ invL j (W (u t p.2)) := by ext t; simp [invL]
      rw [heq]; exact hasDerivAt_linearMap_comp (invL j) hWt
    have hux : ∀ j : Fin n, HasDerivAt (fun x ↦ u p.1 x j)
        (invL j fun i ↦ deriv (fun x ↦ W (u p.1 x) i) p.2) p.2 := fun j ↦ by
      have heq : (fun x ↦ u p.1 x j) = fun x ↦ invL j (W (u p.1 x)) := by ext x; simp [invL]
      rw [heq]; exact hasDerivAt_linearMap_comp (invL j) hWx
    refine ⟨(hut k).differentiableAt, (hux k).differentiableAt, ?_⟩
    let ut : Fin n → ℝ := fun j ↦ deriv (fun t ↦ u t p.2 j) p.1
    let ux : Fin n → ℝ := fun j ↦ deriv (fun x ↦ u p.1 x j) p.2
    have hW_ut : ∀ i : Fin n, W ut i = deriv (fun t ↦ W (u t p.2) i) p.1 := fun i ↦
      (hasDerivAt_linearMap_comp (rowL i) fun j ↦ (hut j).differentiableAt.hasDerivAt).deriv.symm
    have hW_ux : ∀ i : Fin n, W ux i = deriv (fun x ↦ W (u p.1 x) i) p.2 := fun i ↦
      (hasDerivAt_linearMap_comp (rowL i) fun j ↦ (hux j).differentiableAt.hasDerivAt).deriv.symm
    have hrow_dot : ∀ (i : Fin n) (z : Fin n → ℝ),
        (fun j ↦ W (Pi.single j 1) i) ⬝ᵥ z = W z i := fun i z ↦ by
      conv_rhs => rw [pi_eq_sum_smul_single z]
      simp [dotProduct, map_sum, map_smul, mul_comm]
    have hW_zero : W (ut + (A (u p.1 p.2)).mulVec ux) = 0 := by
      ext i
      rw [map_add, Pi.add_apply, Pi.zero_apply, hW_ut i,
        ← hrow_dot i ((A (u p.1 p.2)).mulVec ux), (heig p hp i).dotProduct_mulVec ux,
        hrow_dot i ux, hW_ux i]
      exact (hTrans i p hp).2.2
    exact congrFun (W.map_eq_zero_iff.mp hW_zero) k

private lemma eq_of_convex_of_hasDerivWithinAt_zero {I : Set ℝ} {g : ℝ → ℝ}
    (hI : Convex ℝ I) (hg : ∀ t ∈ I, HasDerivWithinAt g 0 I t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    g t₁ = g t₂ := by
  obtain ⟨z, _, hz⟩ :=
    domain_mvt (f' := fun _ ↦ 0) (fun t ht ↦ by simpa using (hg t ht).hasFDerivWithinAt) hI ht₂ ht₁
  exact sub_eq_zero.mp (by simpa using hz)

/-- Zero within-set derivative of a scalar transport solution $v$ along a characteristic curve
$\gamma$ on $I \subseteq \mathbb{R}$ satisfying $\gamma'(t) = c(t, \gamma(t))$ within $I$. -/
theorem hasDerivWithinAt_zero_along_characteristic
    {c v : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {γ : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (hTrans : IsScalarTransportOn c v Ω) (hmem : (t, γ t) ∈ Ω)
    (hv : DifferentiableAt ℝ v.uncurry (t, γ t)) (hγ : HasDerivWithinAt γ (c t (γ t)) I t) :
    HasDerivWithinAt (fun s ↦ v s (γ s)) 0 I t := by
  have hcomp : HasDerivWithinAt (fun s ↦ v s (γ s))
      (fderiv ℝ v.uncurry (t, γ t) (1, c t (γ t))) I t := by
    simpa [Function.comp_def] using
      hv.hasFDerivAt.comp_hasDerivWithinAt t ((hasDerivWithinAt_id t I).prodMk hγ)
  have h1 : HasDerivAt (fun s ↦ v s (γ t)) (fderiv ℝ v.uncurry (t, γ t) (1, 0)) t := by
    simpa [Function.comp_def] using
      hv.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (γ t)))
  have h2 : HasDerivAt (fun x ↦ v t x) (fderiv ℝ v.uncurry (t, γ t) (0, 1)) (γ t) := by
    simpa [Function.comp_def] using hv.hasFDerivAt.comp_hasDerivAt (γ t)
      ((hasDerivAt_const (γ t) t).prodMk (hasDerivAt_id (γ t)))
  have hdecomp : (1, c t (γ t)) = (1, (0 : ℝ)) + c t (γ t) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hzero : fderiv ℝ v.uncurry (t, γ t) (1, c t (γ t)) = 0 := by
    rw [hdecomp, map_add, map_smul, smul_eq_mul, ← h1.deriv, ← h2.deriv]
    exact (hTrans (t, γ t) hmem).2.2
  rwa [hzero] at hcomp

/-- Zero derivative of a scalar transport solution $v$ along a characteristic curve $\gamma$ with
$\gamma'(t) = c(t, \gamma(t))$. -/
theorem hasDerivAt_zero_along_characteristic
    {c v : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {γ : ℝ → ℝ} {t : ℝ}
    (hTrans : IsScalarTransportOn c v Ω) (hmem : (t, γ t) ∈ Ω)
    (hv : DifferentiableAt ℝ v.uncurry (t, γ t)) (hγ : HasDerivAt γ (c t (γ t)) t) :
    HasDerivAt (fun s ↦ v s (γ s)) 0 t :=
  hasDerivWithinAt_univ.mp
    (hasDerivWithinAt_zero_along_characteristic hTrans hmem hv hγ.hasDerivWithinAt)

/-- Constancy of a Fréchet-differentiable scalar transport solution $v$ along any characteristic
curve $\gamma$ on a convex time set $I \subseteq \mathbb{R}$ satisfying
$\gamma'(t) = c(t, \gamma(t))$ within $I$. -/
theorem const_along_characteristic_of_isScalarTransportOn
    {c v : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {γ : ℝ → ℝ} {I : Set ℝ}
    (hTrans : IsScalarTransportOn c v Ω) (hI : Convex ℝ I) (hmem : ∀ t ∈ I, (t, γ t) ∈ Ω)
    (hv : ∀ t ∈ I, DifferentiableAt ℝ v.uncurry (t, γ t))
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (c t (γ t)) I t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : v t₁ (γ t₁) = v t₂ (γ t₂) :=
  eq_of_convex_of_hasDerivWithinAt_zero (g := fun s ↦ v s (γ s)) hI
    (fun t ht ↦ hasDerivWithinAt_zero_along_characteristic hTrans (hmem t ht) (hv t ht) (hγ t ht))
    ht₁ ht₂

/-- Constancy of a Fréchet-differentiable scalar transport solution $v$ along any characteristic
curve $\gamma$ on a convex time set $I \subseteq \mathbb{R}$ with unrestricted derivative
$\gamma'(t) = c(t, \gamma(t))$. -/
theorem const_along_characteristic_of_hasDerivAt
    {c v : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {γ : ℝ → ℝ} {I : Set ℝ}
    (hTrans : IsScalarTransportOn c v Ω) (hI : Convex ℝ I) (hmem : ∀ t ∈ I, (t, γ t) ∈ Ω)
    (hv : ∀ t ∈ I, DifferentiableAt ℝ v.uncurry (t, γ t))
    (hγ : ∀ t ∈ I, HasDerivAt γ (c t (γ t)) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : v t₁ (γ t₁) = v t₂ (γ t₂) :=
  const_along_characteristic_of_isScalarTransportOn hTrans hI hmem hv
    (fun t ht ↦ (hγ t ht).hasDerivWithinAt) ht₁ ht₂

end RiemannInvariantsAndTransport

/-! ### Section 3: Spacetime Ray Cones and Centered Rarefaction Waves -/

section RayConesAndRarefactions

variable {n : ℕ}

/-- Forward spacetime ray cone $\mathcal{C}(\Xi) = \{(t, x) \in \mathbb{R}^2 : t > 0 \text{ and }
x / t \in \Xi\}$ associated with a set $\Xi \subseteq \mathbb{R}$ of similarity slopes
$\xi = x / t$. -/
@[expose]
def rayCone (Ξ : Set ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ p.2 / p.1 ∈ Ξ}

lemma rayCone_def (Ξ : Set ℝ) :
    rayCone Ξ = {p : ℝ × ℝ | 0 < p.1 ∧ p.2 / p.1 ∈ Ξ} := rfl

@[simp, grind =]
lemma mem_rayCone_iff {Ξ : Set ℝ} {p : ℝ × ℝ} : p ∈ rayCone Ξ ↔ 0 < p.1 ∧ p.2 / p.1 ∈ Ξ := Iff.rfl

/-- Any positive time $t > 0$ and slope $s \in \Xi$ place $(t, s t)$ inside `rayCone Ξ`. -/
lemma mk_mul_mem_rayCone {Ξ : Set ℝ} {t s : ℝ} (ht : 0 < t) (hs : s ∈ Ξ) :
    (t, s * t) ∈ rayCone Ξ := ⟨ht, by rwa [mul_div_cancel_right₀ s ht.ne']⟩

@[simp] lemma rayCone_empty : rayCone ∅ = ∅ := by ext p; simp

@[simp] lemma rayCone_univ : rayCone univ = {p : ℝ × ℝ | 0 < p.1} := by ext p; simp

/-- The ray cone over $(0, \infty)$ is the open first spacetime quadrant $\{t > 0, x > 0\}$. -/
theorem rayCone_Ioi_zero : rayCone (Ioi 0) = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
  ext ⟨t, x⟩; simp only [mem_rayCone_iff, mem_Ioi, mem_ofPred_eq]
  exact and_congr_right fun ht ↦ div_pos_iff_of_pos_right ht

/-- The ray cone over an open slope interval $(a, b)$ is the open sector
$\{t > 0,\; a t < x < b t\}$. -/
theorem rayCone_Ioo (a b : ℝ) :
    rayCone (Ioo a b) = {p : ℝ × ℝ | 0 < p.1 ∧ a * p.1 < p.2 ∧ p.2 < b * p.1} := by
  ext ⟨t, x⟩; simp only [mem_rayCone_iff, mem_Ioo, mem_ofPred_eq]
  exact and_congr_right fun ht ↦ by rw [lt_div_iff₀ ht, div_lt_iff₀ ht]

/-- Monotonicity of `rayCone` with respect to the slope set $\Xi$. -/
lemma rayCone_mono {Ξ₁ Ξ₂ : Set ℝ} (h : Ξ₁ ⊆ Ξ₂) : rayCone Ξ₁ ⊆ rayCone Ξ₂ :=
  fun _ hp ↦ ⟨hp.1, h hp.2⟩

/-- Whenever $\Xi \subseteq \mathbb{R}$ is open, its forward spacetime ray cone `rayCone Ξ` is open
in $\mathbb{R} \times \mathbb{R}$. -/
theorem isOpen_rayCone {Ξ : Set ℝ} (hΞ : IsOpen Ξ) : IsOpen (rayCone Ξ) := by
  rw [isOpen_iff_mem_nhds]; intro p ⟨ht, hξ⟩
  have h1 : {q : ℝ × ℝ | 0 < q.1} ∈ nhds p := (isOpen_Ioi.preimage continuous_fst).mem_nhds ht
  have hcont : ContinuousAt (fun q : ℝ × ℝ ↦ q.2 / q.1) p :=
    continuousAt_snd.div continuousAt_fst ht.ne'
  exact Filter.inter_mem h1 (hcont.preimage_mem_nhds (hΞ.mem_nhds hξ))

/-- Centered rarefaction ODE predicate on a similarity-slope set $\Xi \subseteq \mathbb{R}$: at
every $\xi \in \Xi$, each coordinate of $\varphi : \mathbb{R} \to \mathbb{R}^n$ is differentiable
and satisfies the rarefaction ODE $A(\varphi(\xi))\,\varphi'(\xi) = \xi\,\varphi'(\xi)$. -/
def IsCenteredRarefactionOn (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (φ : ℝ → Fin n → ℝ) (Ξ : Set ℝ) : Prop :=
  ∀ ξ ∈ Ξ, (∀ i : Fin n, DifferentiableAt ℝ (fun ζ ↦ φ ζ i) ξ) ∧
    (A (φ ξ)).mulVec (fun i ↦ deriv (fun ζ ↦ φ ζ i) ξ) =
      ξ • (fun i ↦ deriv (fun ζ ↦ φ ζ i) ξ)

@[grind =]
lemma isCenteredRarefactionOn_iff {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {φ : ℝ → Fin n → ℝ} {Ξ : Set ℝ} :
    IsCenteredRarefactionOn A φ Ξ ↔
      ∀ ξ ∈ Ξ, (∀ i : Fin n, DifferentiableAt ℝ (fun ζ ↦ φ ζ i) ξ) ∧
        (A (φ ξ)).mulVec (fun i ↦ deriv (fun ζ ↦ φ ζ i) ξ) =
          ξ • (fun i ↦ deriv (fun ζ ↦ φ ζ i) ξ) := Iff.rfl

/-- Exact two-way equivalence between the centered rarefaction ODE on $\Xi \subseteq \mathbb{R}$ and
the quasilinear system $\partial_t u + A(u)\,\partial_x u = 0$ for the self-similar fan
$u(t, x) = \varphi(x / t)$ on the forward ray cone $\mathcal{C}(\Xi)$. -/
theorem satisfiesQuasilinearSystem_selfSimilar_iff_isCenteredRarefactionOn
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {φ : ℝ → Fin n → ℝ} {Ξ : Set ℝ} :
    SatisfiesQuasilinearSystem A (fun t x ↦ φ (x / t)) (rayCone Ξ) ↔
      IsCenteredRarefactionOn A φ Ξ := by
  constructor
  · intro hSys ξ hξ
    have hp_mem : ((1 : ℝ), ξ) ∈ rayCone Ξ := ⟨zero_lt_one, by simp [hξ]⟩
    have hp := satisfiesQuasilinearSystem_iff.mp hSys (1, ξ) hp_mem
    have hdiff : ∀ i : Fin n, DifferentiableAt ℝ (fun ζ ↦ φ ζ i) ξ := fun i ↦ by
      simpa [div_one] using (hp i).2.1
    refine ⟨hdiff, ?_⟩
    ext i
    have hdt : HasDerivAt (fun t : ℝ ↦ φ (ξ / t) i)
        (deriv (fun ζ ↦ φ ζ i) ξ * (-ξ)) 1 := by
      have hquot : HasDerivAt (fun t : ℝ ↦ ξ / t) (-ξ) 1 := by
        simpa using (hasDerivAt_const (1 : ℝ) ξ).fun_div (hasDerivAt_id' (1 : ℝ)) one_ne_zero
      have hφi : HasDerivAt (fun ζ ↦ φ ζ i) (deriv (fun ζ ↦ φ ζ i) ξ) (ξ / 1) := by
        simpa [div_one] using (hdiff i).hasDerivAt
      simpa [Function.comp_def] using hφi.comp 1 hquot
    have hdx_eq : (fun j : Fin n ↦ deriv (fun x : ℝ ↦ φ (x / 1) j) ξ) =
        fun j : Fin n ↦ deriv (fun ζ ↦ φ ζ j) ξ := by ext j; simp [div_one]
    have heq := (hp i).2.2; dsimp only at heq
    rw [hdt.deriv, hdx_eq, div_one] at heq
    rw [Pi.smul_apply, smul_eq_mul]; linarith
  · intro hRar
    rw [satisfiesQuasilinearSystem_iff]; intro p ⟨ht, hξ⟩ i
    obtain ⟨hdiff, heig⟩ := hRar (p.2 / p.1) hξ
    let φ' : Fin n → ℝ := fun j ↦ deriv (fun ζ ↦ φ ζ j) (p.2 / p.1)
    have hdt : HasDerivAt (fun t : ℝ ↦ φ (p.2 / t) i) (φ' i * -(p.2 / p.1 ^ 2)) p.1 := by
      have hquot : HasDerivAt (fun t : ℝ ↦ p.2 / t) (-(p.2 / p.1 ^ 2)) p.1 := by
        simpa [neg_div] using (hasDerivAt_const p.1 p.2).fun_div (hasDerivAt_id' p.1) ht.ne'
      simpa [Function.comp_def] using (hdiff i).hasDerivAt.comp p.1 hquot
    have hdx : ∀ j : Fin n, HasDerivAt (fun x : ℝ ↦ φ (x / p.1) j) (φ' j * (1 / p.1)) p.2 :=
      fun j ↦ by simpa [Function.comp_def] using
        (hdiff j).hasDerivAt.comp p.2 ((hasDerivAt_id' p.2).div_const p.1)
    refine ⟨hdt.differentiableAt, (hdx i).differentiableAt, ?_⟩
    have hdx_vec : (fun j : Fin n ↦ deriv (fun x : ℝ ↦ φ (x / p.1) j) p.2) = (1 / p.1) • φ' := by
      ext j; rw [(hdx j).deriv, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hdt.deriv, hdx_vec, Matrix.mulVec_smul, heig, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hne : p.1 ≠ 0 := ht.ne'; field_simp [hne]; ring

/-- Constancy of a $j$-Riemann invariant $w$ along a rarefaction curve $\varphi$ on a convex slope
set $\Xi \subseteq \mathbb{R}$ whenever $\varphi(\xi) \in G$ and $\varphi'(\xi)$ is collinear with
$r(\varphi(\xi))$ for all $\xi \in \Xi$. -/
theorem riemannInvariant_const_along_rarefaction
    {w : (Fin n → ℝ) → ℝ} {r : (Fin n → ℝ) → (Fin n → ℝ)} {G : Set (Fin n → ℝ)}
    {φ : ℝ → Fin n → ℝ} {Ξ : Set ℝ}
    (hΞ : Convex ℝ Ξ) (hφG : ∀ ξ ∈ Ξ, φ ξ ∈ G) (hInv : IsRiemannInvariantOn w r G)
    (hφ : ∀ ξ ∈ Ξ, (∀ i : Fin n, DifferentiableAt ℝ (fun ζ ↦ φ ζ i) ξ) ∧
      ∃ α : ℝ, (fun i : Fin n ↦ deriv (fun ζ ↦ φ ζ i) ξ) = α • r (φ ξ))
    {ξ₁ ξ₂ : ℝ} (hξ₁ : ξ₁ ∈ Ξ) (hξ₂ : ξ₂ ∈ Ξ) : w (φ ξ₁) = w (φ ξ₂) := by
  refine eq_of_convex_of_hasDerivWithinAt_zero (g := fun ζ ↦ w (φ ζ)) hΞ (fun ξ hξ ↦ ?_) hξ₁ hξ₂
  obtain ⟨hdiff, α, hα⟩ := hφ ξ hξ
  obtain ⟨hw_diff, hw_zero⟩ := hInv (φ ξ) (hφG ξ hξ)
  have hdφ : HasDerivAt φ (α • r (φ ξ)) ξ :=
    hα ▸ hasDerivAt_pi.mpr fun i ↦ (hdiff i).hasDerivAt
  have hdw : HasDerivAt (fun ζ ↦ w (φ ζ)) (fderiv ℝ w (φ ξ) (α • r (φ ξ))) ξ :=
    hw_diff.hasFDerivAt.comp_hasDerivAt ξ hdφ
  rw [map_smul, smul_eq_mul, hw_zero, mul_zero] at hdw
  exact hdw.hasDerivWithinAt

end RayConesAndRarefactions

/-! ### Section 4: Volpert–Lax Shocks, Piecewise Solutions on Ray Cones, and Self-Similar Traces -/

section VolpertLaxAndTraces

variable {n : ℕ}

/-- Volpert–Lax admissible $j$-shock of speed $s \in \mathbb{R}$ connecting left state $u^-$
($x < s t$) to right state $u^+$ ($x > s t$): non-zero jump $u^+ \neq u^-$, Volpert's path-averaged
Rankine–Hugoniot relation $\bar{A}(u^+, u^-)(u^+ - u^-) = s(u^+ - u^-)$, and Lax's compressibility
inequalities $\lambda_j(u^+) \le s \le \lambda_j(u^-)$. -/
def IsVolpertLaxShock (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (lam : (Fin n → ℝ) → Fin n → ℝ) (j : Fin n) (s : ℝ) (uMinus uPlus : Fin n → ℝ) : Prop :=
  uPlus ≠ uMinus ∧ SatisfiesAveragedRankineHugoniot A s uPlus uMinus ∧
    lam uPlus j ≤ s ∧ s ≤ lam uMinus j

@[grind =]
lemma isVolpertLaxShock_iff {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {lam : (Fin n → ℝ) → Fin n → ℝ} {j : Fin n} {s : ℝ} {uMinus uPlus : Fin n → ℝ} :
    IsVolpertLaxShock A lam j s uMinus uPlus ↔
      uPlus ≠ uMinus ∧ SatisfiesAveragedRankineHugoniot A s uPlus uMinus ∧
        lam uPlus j ≤ s ∧ s ≤ lam uMinus j := Iff.rfl

/-- Equal left and right states never form a `IsVolpertLaxShock`. -/
lemma not_isVolpertLaxShock_self (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (lam : (Fin n → ℝ) → Fin n → ℝ) (j : Fin n) (s : ℝ) (u : Fin n → ℝ) :
    ¬ IsVolpertLaxShock A lam j s u u := fun h ↦ h.1 rfl

/-- Strict Volpert–Lax admissible $j$-shock of speed $s \in \mathbb{R}$ connecting left state $u^-$
to right state $u^+$ with strict Lax inequalities $\lambda_j(u^+) < s < \lambda_j(u^-)$. -/
def IsStrictVolpertLaxShock (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (lam : (Fin n → ℝ) → Fin n → ℝ) (j : Fin n) (s : ℝ) (uMinus uPlus : Fin n → ℝ) : Prop :=
  uPlus ≠ uMinus ∧ SatisfiesAveragedRankineHugoniot A s uPlus uMinus ∧
    lam uPlus j < s ∧ s < lam uMinus j

@[grind =]
lemma isStrictVolpertLaxShock_iff {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {lam : (Fin n → ℝ) → Fin n → ℝ} {j : Fin n} {s : ℝ} {uMinus uPlus : Fin n → ℝ} :
    IsStrictVolpertLaxShock A lam j s uMinus uPlus ↔
      uPlus ≠ uMinus ∧ SatisfiesAveragedRankineHugoniot A s uPlus uMinus ∧
        lam uPlus j < s ∧ s < lam uMinus j := Iff.rfl

/-- Every strict Volpert–Lax $j$-shock is a Volpert–Lax $j$-shock. -/
lemma IsStrictVolpertLaxShock.isVolpertLaxShock {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {lam : (Fin n → ℝ) → Fin n → ℝ} {j : Fin n} {s : ℝ} {uMinus uPlus : Fin n → ℝ}
    (h : IsStrictVolpertLaxShock A lam j s uMinus uPlus) :
    IsVolpertLaxShock A lam j s uMinus uPlus := ⟨h.1, h.2.1, h.2.2.1.le, h.2.2.2.le⟩

/-- Open left half-plane $\{p \in \mathbb{R}^2 : x < s t\}$ to the left of the ray $x = s t$. -/
@[expose]
def leftRayHalf (s : ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < s * p.1}

lemma leftRayHalf_def (s : ℝ) : leftRayHalf s = {p : ℝ × ℝ | p.2 < s * p.1} := rfl

@[simp, grind =]
lemma mem_leftRayHalf_iff {s : ℝ} {p : ℝ × ℝ} : p ∈ leftRayHalf s ↔ p.2 < s * p.1 := Iff.rfl

/-- The half-plane `leftRayHalf s` is open in $\mathbb{R} \times \mathbb{R}$. -/
lemma isOpen_leftRayHalf (s : ℝ) : IsOpen (leftRayHalf s) :=
  isOpen_lt continuous_snd (continuous_const.mul continuous_fst)

/-- The one-sided neighborhood filter `nhdsWithin (t, s * t) (leftRayHalf s)` is non-trivial. -/
lemma nhdsWithin_leftRayHalf_neBot (s t : ℝ) : (nhdsWithin (t, s * t) (leftRayHalf s)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_nhds]; intro U hU
  have hpre : {x : ℝ | (t, x) ∈ U} ∈ nhds (s * t) :=
    (Continuous.prodMk_right t).continuousAt.preimage_mem_nhds hU
  rcases Filter.nonempty_of_mem (Filter.inter_mem (nhdsWithin_le_nhds hpre)
    (self_mem_nhdsWithin (s := Iio (s * t)))) with ⟨x, hxU, hxlt⟩
  exact ⟨(t, x), hxU, hxlt⟩

/-- Open right half-plane $\{p \in \mathbb{R}^2 : s t < x\}$ to the right of the ray $x = s t$. -/
@[expose]
def rightRayHalf (s : ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | s * p.1 < p.2}

lemma rightRayHalf_def (s : ℝ) : rightRayHalf s = {p : ℝ × ℝ | s * p.1 < p.2} := rfl

@[simp, grind =]
lemma mem_rightRayHalf_iff {s : ℝ} {p : ℝ × ℝ} : p ∈ rightRayHalf s ↔ s * p.1 < p.2 := Iff.rfl

/-- The half-plane `rightRayHalf s` is open in $\mathbb{R} \times \mathbb{R}$. -/
lemma isOpen_rightRayHalf (s : ℝ) : IsOpen (rightRayHalf s) :=
  isOpen_lt (continuous_const.mul continuous_fst) continuous_snd

/-- The one-sided neighborhood filter `nhdsWithin (t, s * t) (rightRayHalf s)` is non-trivial. -/
lemma nhdsWithin_rightRayHalf_neBot (s t : ℝ) : (nhdsWithin (t, s * t) (rightRayHalf s)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_nhds]; intro U hU
  have hpre : {x : ℝ | (t, x) ∈ U} ∈ nhds (s * t) :=
    (Continuous.prodMk_right t).continuousAt.preimage_mem_nhds hU
  rcases Filter.nonempty_of_mem (Filter.inter_mem (nhdsWithin_le_nhds hpre)
    (self_mem_nhdsWithin (s := Ioi (s * t)))) with ⟨x, hxU, hxgt⟩
  exact ⟨(t, x), hxU, hxgt⟩

/-- Every constant spacetime state field satisfies $\partial_t u + A(u)\,\partial_x u = 0$ on any
spacetime domain $\Omega$. -/
theorem satisfiesQuasilinearSystem_const (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (u₀ : Fin n → ℝ) (Ω : Set (ℝ × ℝ)) : SatisfiesQuasilinearSystem A (fun _ _ ↦ u₀) Ω := by
  rw [satisfiesQuasilinearSystem_iff]; intro p _ i
  refine ⟨differentiableAt_const _, differentiableAt_const _, ?_⟩
  have hdx : (fun j : Fin n ↦ deriv (fun _ : ℝ ↦ u₀ j) p.2) = 0 := by
    ext j; exact deriv_const p.2 (u₀ j)
  rw [deriv_const, hdx, Matrix.mulVec_zero, Pi.zero_apply, add_zero]

/-- Local congruence for `SatisfiesQuasilinearSystem`: if $u_1$ and $u_2$ agree on an open set $U$
containing $\Omega$, and $u_1$ satisfies the quasilinear system on $\Omega$, then so does $u_2$. -/
theorem satisfiesQuasilinearSystem_congr_of_isOpen
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {u₁ u₂ : ℝ → ℝ → Fin n → ℝ}
    {Ω U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsub : Ω ⊆ U) (heq : ∀ p ∈ U, u₁ p.1 p.2 = u₂ p.1 p.2)
    (h₁ : SatisfiesQuasilinearSystem A u₁ Ω) : SatisfiesQuasilinearSystem A u₂ Ω := by
  rw [satisfiesQuasilinearSystem_iff] at h₁ ⊢; intro p hp i
  have hpU : p ∈ U := hsub hp
  have ht_ev : ∀ j : Fin n, (fun t ↦ u₁ t p.2 j) =ᶠ[nhds p.1] fun t ↦ u₂ t p.2 j := fun j ↦
    Filter.eventually_of_mem
      ((Continuous.prodMk_left p.2).continuousAt.preimage_mem_nhds (hU.mem_nhds hpU))
      fun t ht ↦ congrFun (heq (t, p.2) ht) j
  have hx_ev : ∀ j : Fin n, (fun x ↦ u₁ p.1 x j) =ᶠ[nhds p.2] fun x ↦ u₂ p.1 x j := fun j ↦
    Filter.eventually_of_mem
      ((Continuous.prodMk_right p.1).continuousAt.preimage_mem_nhds (hU.mem_nhds hpU))
      fun x hx ↦ congrFun (heq (p.1, x) hx) j
  obtain ⟨hdt₁, hdx₁, hpde₁⟩ := h₁ p hp i
  refine ⟨(ht_ev i).differentiableAt_iff.mp hdt₁, (hx_ev i).differentiableAt_iff.mp hdx₁, ?_⟩
  have hdx_vec : (fun j : Fin n ↦ deriv (fun x ↦ u₂ p.1 x j) p.2) =
      fun j : Fin n ↦ deriv (fun x ↦ u₁ p.1 x j) p.2 := by ext j; exact (hx_ev j).deriv_eq.symm
  rw [← (ht_ev i).deriv_eq, hdx_vec, ← heq p hpU]; exact hpde₁

/-- Piecewise classical Volpert–Lax solution on the forward ray cone $\mathcal{C}(\Xi)$ outside a
finite set $S \subset \mathbb{R}$ of singular ray slopes: $u$ satisfies
$\partial_t u + A(u)\,\partial_x u = 0$ classically on $\mathcal{C}(\Xi \setminus S)$, and along
every singular ray $x = s t$ ($s \in S \cap \Xi$, $t > 0$) $u$ admits one-sided limits $u^-$ (from
$x < s t$) and $u^+$ (from $x > s t$) that either match continuously ($u^+ = u^- = u(t, s t)$) or
form an admissible `IsVolpertLaxShock` for some characteristic family $j$. -/
def IsPiecewiseVolpertLaxSolOn (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (lam : (Fin n → ℝ) → Fin n → ℝ) (Ξ : Set ℝ) (S : Finset ℝ)
    (u : ℝ → ℝ → Fin n → ℝ) : Prop :=
  SatisfiesQuasilinearSystem A u (rayCone (Ξ \ ↑S)) ∧
    ∀ s ∈ S, s ∈ Ξ → ∀ t : ℝ, 0 < t →
      ∃ uMinus uPlus : Fin n → ℝ,
        Tendsto u.uncurry (nhdsWithin (t, s * t) (leftRayHalf s)) (nhds uMinus) ∧
        Tendsto u.uncurry (nhdsWithin (t, s * t) (rightRayHalf s)) (nhds uPlus) ∧
        ((uPlus = uMinus ∧ u t (s * t) = uMinus) ∨
          ∃ j : Fin n, IsVolpertLaxShock A lam j s uMinus uPlus)

@[grind =]
lemma isPiecewiseVolpertLaxSolOn_iff {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {lam : (Fin n → ℝ) → Fin n → ℝ} {Ξ : Set ℝ} {S : Finset ℝ}
    {u : ℝ → ℝ → Fin n → ℝ} :
    IsPiecewiseVolpertLaxSolOn A lam Ξ S u ↔
      SatisfiesQuasilinearSystem A u (rayCone (Ξ \ ↑S)) ∧
        ∀ s ∈ S, s ∈ Ξ → ∀ t : ℝ, 0 < t →
          ∃ uMinus uPlus : Fin n → ℝ,
            Tendsto u.uncurry (nhdsWithin (t, s * t) (leftRayHalf s)) (nhds uMinus) ∧
            Tendsto u.uncurry (nhdsWithin (t, s * t) (rightRayHalf s)) (nhds uPlus) ∧
            ((uPlus = uMinus ∧ u t (s * t) = uMinus) ∨
              ∃ j : Fin n, IsVolpertLaxShock A lam j s uMinus uPlus) := Iff.rfl

/-- Every constant state field $u \equiv u_0$ is a piecewise Volpert–Lax solution with empty
singular-ray set on any slope domain $\Xi$. -/
theorem isPiecewiseVolpertLaxSolOn_const (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (lam : (Fin n → ℝ) → Fin n → ℝ) (Ξ : Set ℝ) (u₀ : Fin n → ℝ) :
    IsPiecewiseVolpertLaxSolOn A lam Ξ ∅ (fun _ _ ↦ u₀) :=
  ⟨satisfiesQuasilinearSystem_const A u₀ _, fun s hs ↦ False.elim (Finset.notMem_empty s hs)⟩

/-- Monotonicity of `IsPiecewiseVolpertLaxSolOn` under restricting the similarity-slope set
$\Xi' \subseteq \Xi$. -/
theorem IsPiecewiseVolpertLaxSolOn.mono
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {lam : (Fin n → ℝ) → Fin n → ℝ}
    {Ξ Ξ' : Set ℝ} {S : Finset ℝ} {u : ℝ → ℝ → Fin n → ℝ}
    (h : IsPiecewiseVolpertLaxSolOn A lam Ξ S u) (hsub : Ξ' ⊆ Ξ) :
    IsPiecewiseVolpertLaxSolOn A lam Ξ' S u := by
  refine ⟨?_, fun s hsS hsΞ' t ht ↦ h.2 s hsS (hsub hsΞ') t ht⟩
  rw [satisfiesQuasilinearSystem_iff]
  exact fun p hp ↦ satisfiesQuasilinearSystem_iff.mp h.1 p
    (rayCone_mono (sdiff_subset_sdiff_left hsub) hp)

/-- Congruence of `IsPiecewiseVolpertLaxSolOn` across an open slope set $\Xi$: if $u_1$ and $u_2$
agree at every point of `rayCone Ξ`, then `IsPiecewiseVolpertLaxSolOn` transfers from $u_1$ to
$u_2$. -/
theorem IsPiecewiseVolpertLaxSolOn.congr_on_rayCone
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {lam : (Fin n → ℝ) → Fin n → ℝ}
    {Ξ : Set ℝ} {S : Finset ℝ} {u₁ u₂ : ℝ → ℝ → Fin n → ℝ}
    (hΞ : IsOpen Ξ) (heq : ∀ p ∈ rayCone Ξ, u₁ p.1 p.2 = u₂ p.1 p.2)
    (h₁ : IsPiecewiseVolpertLaxSolOn A lam Ξ S u₁) :
    IsPiecewiseVolpertLaxSolOn A lam Ξ S u₂ := by
  have hOpenCone : IsOpen (rayCone Ξ) := isOpen_rayCone hΞ
  refine ⟨satisfiesQuasilinearSystem_congr_of_isOpen hOpenCone (rayCone_mono sdiff_subset) heq
    h₁.1, fun s hsS hsΞ t ht ↦ ?_⟩
  obtain ⟨uMinus, uPlus, hL, hR, hAdm⟩ := h₁.2 s hsS hsΞ t ht
  have hp_mem : (t, s * t) ∈ rayCone Ξ := mk_mul_mem_rayCone ht hsΞ
  have hcone_nhds : rayCone Ξ ∈ nhds (t, s * t) := hOpenCone.mem_nhds hp_mem
  have hevL : u₁.uncurry =ᶠ[nhdsWithin (t, s * t) (leftRayHalf s)] u₂.uncurry :=
    Filter.eventually_of_mem (nhdsWithin_le_nhds hcone_nhds) fun q hq ↦ heq q hq
  have hevR : u₁.uncurry =ᶠ[nhdsWithin (t, s * t) (rightRayHalf s)] u₂.uncurry :=
    Filter.eventually_of_mem (nhdsWithin_le_nhds hcone_nhds) fun q hq ↦ heq q hq
  refine ⟨uMinus, uPlus, hL.congr' hevL, hR.congr' hevR, ?_⟩
  rcases hAdm with ⟨hpm, hval⟩ | hsh
  · exact Or.inl ⟨hpm, (heq (t, s * t) hp_mem).symm.trans hval⟩
  · exact Or.inr hsh

private lemma tendsto_quot_nhds_of_pos {s t : ℝ} {H : Set (ℝ × ℝ)} (ht : 0 < t) :
    Tendsto (fun p : ℝ × ℝ ↦ p.2 / p.1) (nhdsWithin (t, s * t) H) (nhds s) := by
  have hquot_cont : ContinuousAt (fun p : ℝ × ℝ ↦ p.2 / p.1) (t, s * t) :=
    continuousAt_snd.div continuousAt_fst ht.ne'
  simpa [mul_div_cancel_right₀ s ht.ne'] using hquot_cont.continuousWithinAt.tendsto

/-- Left ray-trace helper for self-similar profiles: if $W(\xi) \to u^-$ as $\xi \to s^-$, then
$(t, x) \mapsto W(x / t)$ tends to $u^-$ at $(t, s t)$ ($t > 0$) from `leftRayHalf s`. -/
theorem tendsto_selfSimilar_leftRayHalf {W : ℝ → Fin n → ℝ} {s t : ℝ} {uMinus : Fin n → ℝ}
    (hW : Tendsto W (nhdsWithin s (Iio s)) (nhds uMinus)) (ht : 0 < t) :
    Tendsto (fun p : ℝ × ℝ ↦ W (p.2 / p.1))
      (nhdsWithin (t, s * t) (leftRayHalf s)) (nhds uMinus) := by
  have hpos : {p : ℝ × ℝ | 0 < p.1} ∈ nhdsWithin (t, s * t) (leftRayHalf s) :=
    nhdsWithin_le_nhds ((isOpen_Ioi.preimage continuous_fst).mem_nhds ht)
  have hlt : ∀ᶠ p : ℝ × ℝ in nhdsWithin (t, s * t) (leftRayHalf s), p.2 / p.1 ∈ Iio s := by
    filter_upwards [hpos, self_mem_nhdsWithin] with p hp1 hp2; exact (div_lt_iff₀ hp1).mpr hp2
  exact hW.comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_quot_nhds_of_pos ht, hlt⟩)

/-- Right ray-trace helper for self-similar profiles: if $W(\xi) \to u^+$ as $\xi \to s^+$, then
$(t, x) \mapsto W(x / t)$ tends to $u^+$ at $(t, s t)$ ($t > 0$) from `rightRayHalf s`. -/
theorem tendsto_selfSimilar_rightRayHalf {W : ℝ → Fin n → ℝ} {s t : ℝ} {uPlus : Fin n → ℝ}
    (hW : Tendsto W (nhdsWithin s (Ioi s)) (nhds uPlus)) (ht : 0 < t) :
    Tendsto (fun p : ℝ × ℝ ↦ W (p.2 / p.1))
      (nhdsWithin (t, s * t) (rightRayHalf s)) (nhds uPlus) := by
  have hpos : {p : ℝ × ℝ | 0 < p.1} ∈ nhdsWithin (t, s * t) (rightRayHalf s) :=
    nhdsWithin_le_nhds ((isOpen_Ioi.preimage continuous_fst).mem_nhds ht)
  have hgt : ∀ᶠ p : ℝ × ℝ in nhdsWithin (t, s * t) (rightRayHalf s), p.2 / p.1 ∈ Ioi s := by
    filter_upwards [hpos, self_mem_nhdsWithin] with p hp1 hp2; exact (lt_div_iff₀ hp1).mpr hp2
  exact hW.comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_quot_nhds_of_pos ht, hgt⟩)

/-- Initial-trace helper for self-similar profiles on $x > 0$: if $W(\xi) = u_0$ for all
sufficiently large $\xi > M$, then $t \mapsto W(x / t)$ tends to $u_0$ as $t \to 0^+$. -/
theorem tendsto_selfSimilar_init_of_eventually_const {W : ℝ → Fin n → ℝ} {u₀ : Fin n → ℝ}
    (hW : ∃ M : ℝ, ∀ ξ : ℝ, M < ξ → W ξ = u₀) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ ↦ W (x / t)) (nhdsWithin 0 (Ioi 0)) (nhds u₀) := by
  rcases hW with ⟨M, hM⟩
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hIoo : Ioo 0 (x / M') ∈ nhdsWithin (0 : ℝ) (Ioi 0) := Ioo_mem_nhdsGT (div_pos hx hM'_pos)
  refine tendsto_const_nhds.congr' (Filter.eventually_of_mem hIoo fun t ⟨ht0, htd⟩ ↦ ?_)
  have hlt : M' * t < x := by
    have hmul := mul_lt_mul_of_pos_left htd hM'_pos; rwa [mul_div_cancel₀ x hM'_pos.ne'] at hmul
  exact (hM (x / t) ((le_max_left M 1).trans_lt ((lt_div_iff₀ ht0).mpr hlt))).symm

/-- Quarter-plane boundary-trace helper for self-similar profiles: if $W(\xi) \to u_B$ as
$\xi \to 0^+$, then $x \mapsto W(x / t)$ tends to $u_B$ as $x \to 0^+$ at every time $t > 0$. -/
theorem tendsto_selfSimilar_boundary {W : ℝ → Fin n → ℝ} {uB : Fin n → ℝ}
    (hW : Tendsto W (nhdsWithin 0 (Ioi 0)) (nhds uB)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x : ℝ ↦ W (x / t)) (nhdsWithin 0 (Ioi 0)) (nhds uB) := by
  have hnhds : Tendsto (fun x : ℝ ↦ x / t) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa [zero_div] using ((continuous_id.div_const t).tendsto 0).mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ x : ℝ in nhdsWithin 0 (Ioi 0), x / t ∈ Ioi 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx; exact div_pos hx ht
  exact hW.comp (tendsto_nhdsWithin_iff.mpr ⟨hnhds, hpos⟩)

private lemma tendsto_shockStep_left (s t : ℝ) (uMinus uPlus : Fin n → ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ if p.2 < s * p.1 then uMinus else uPlus)
      (nhdsWithin (t, s * t) (leftRayHalf s)) (nhds uMinus) :=
  tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hq ↦ by
    simp [mem_leftRayHalf_iff.mp hq])

private lemma tendsto_shockStep_right (s t : ℝ) (uMinus uPlus : Fin n → ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ if p.2 < s * p.1 then uMinus else uPlus)
      (nhdsWithin (t, s * t) (rightRayHalf s)) (nhds uPlus) :=
  tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hq ↦ by
    simp [not_lt_of_gt (mem_rightRayHalf_iff.mp hq)])

private lemma satisfiesQuasilinearSystem_shockStep
    (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (uMinus uPlus : Fin n → ℝ) :
    SatisfiesQuasilinearSystem A (fun t x ↦ if x < s * t then uMinus else uPlus)
      (rayCone (univ \ ↑({s} : Finset ℝ))) := by
  rw [satisfiesQuasilinearSystem_iff]; intro p hp
  have hp_ne : p.2 ≠ s * p.1 := fun heq ↦ hp.2.2 (Finset.mem_coe.mpr
    (Finset.mem_singleton.mpr (by rw [heq, mul_div_cancel_right₀ s hp.1.ne'])))
  rcases lt_or_gt_of_ne hp_ne with hlt | hgt
  · exact satisfiesQuasilinearSystem_iff.mp (satisfiesQuasilinearSystem_congr_of_isOpen
      (u₂ := fun t x ↦ if x < s * t then uMinus else uPlus)
      (isOpen_leftRayHalf s) (Subset.refl _) (fun _ hq ↦ by simp [mem_leftRayHalf_iff.mp hq])
      (satisfiesQuasilinearSystem_const A uMinus (leftRayHalf s))) p hlt
  · exact satisfiesQuasilinearSystem_iff.mp (satisfiesQuasilinearSystem_congr_of_isOpen
      (u₂ := fun t x ↦ if x < s * t then uMinus else uPlus) (isOpen_rightRayHalf s) (Subset.refl _)
      (fun _ hq ↦ by simp [not_lt_of_gt (mem_rightRayHalf_iff.mp hq)])
      (satisfiesQuasilinearSystem_const A uPlus (rightRayHalf s))) p hgt

/-- A single Volpert–Lax $j$-shock step $u(t, x) = u^-$ ($x < s t$), $u^+$ ($x \ge s t$) forms a
piecewise Volpert–Lax solution on `rayCone univ` with singular-ray set `{s}`. -/
theorem isPiecewiseVolpertLaxSolOn_shockStep
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {lam : (Fin n → ℝ) → Fin n → ℝ}
    {j : Fin n} {s : ℝ} {uMinus uPlus : Fin n → ℝ}
    (hShock : IsVolpertLaxShock A lam j s uMinus uPlus) :
    IsPiecewiseVolpertLaxSolOn A lam univ {s}
      (fun t x ↦ if x < s * t then uMinus else uPlus) := by
  refine ⟨satisfiesQuasilinearSystem_shockStep A s uMinus uPlus, fun s' hs' _ t _ ↦ ?_⟩
  rw [Finset.mem_singleton.mp hs']
  exact ⟨uMinus, uPlus, tendsto_shockStep_left s t uMinus uPlus,
    tendsto_shockStep_right s t uMinus uPlus, Or.inr ⟨j, hShock⟩⟩

/-- Sharp two-way characterization for a non-degenerate single-ray step ($u^+ \neq u^-$): the step
field $u(t, x) = u^-$ ($x < s t$), $u^+$ ($x \ge s t$) satisfies `IsPiecewiseVolpertLaxSolOn` on
`rayCone univ` with singular set `{s}` if and only if $(s, u^-, u^+)$ is a Volpert–Lax $j$-shock
for some characteristic family $j$. -/
theorem isPiecewiseVolpertLaxSolOn_shockStep_iff
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {lam : (Fin n → ℝ) → Fin n → ℝ}
    {s : ℝ} {uMinus uPlus : Fin n → ℝ} (hne : uPlus ≠ uMinus) :
    IsPiecewiseVolpertLaxSolOn A lam univ {s}
      (fun t x ↦ if x < s * t then uMinus else uPlus) ↔
      ∃ j : Fin n, IsVolpertLaxShock A lam j s uMinus uPlus := by
  refine ⟨fun hSol ↦ ?_, fun ⟨j, hj⟩ ↦ isPiecewiseVolpertLaxSolOn_shockStep hj⟩
  obtain ⟨uM, uP, hLM, hRP, hAdm⟩ :=
    hSol.2 s (Finset.mem_singleton_self s) (mem_univ s) 1 zero_lt_one
  have hneL : (nhdsWithin ((1 : ℝ), s * 1) (leftRayHalf s)).NeBot :=
    nhdsWithin_leftRayHalf_neBot s 1
  have hneR : (nhdsWithin ((1 : ℝ), s * 1) (rightRayHalf s)).NeBot :=
    nhdsWithin_rightRayHalf_neBot s 1
  have huM : uM = uMinus := tendsto_nhds_unique hLM (tendsto_shockStep_left s 1 uMinus uPlus)
  have huP : uP = uPlus := tendsto_nhds_unique hRP (tendsto_shockStep_right s 1 uMinus uPlus)
  subst huM huP
  exact hAdm.resolve_left fun ⟨heq, _⟩ ↦ hne heq

end VolpertLaxAndTraces

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses on `Fin 2 → ℝ` -/

section Witnesses

/-- Explicit genuinely nonconservative affine $2 \times 2$ hyperbolic matrix field
$A(u) = \begin{pmatrix} u_0 & -1 \\ -1 & u_0 \end{pmatrix}$ on `Fin 2 → ℝ`. -/
@[expose]
def nonconsWitnessMatrix (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => u 0 | 0, 1 => -1 | 1, 0 => -1 | 1, 1 => u 0

lemma nonconsWitnessMatrix_def (u : Fin 2 → ℝ) :
    nonconsWitnessMatrix u = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => u 0 | 0, 1 => -1 | 1, 0 => -1 | 1, 1 => u 0 := rfl

/-- Ordered eigenvalues $\lambda_0(u) = u_0 - 1 < u_0 + 1 = \lambda_1(u)$ of
`nonconsWitnessMatrix u`. -/
@[expose]
def nonconsWitnessSpeeds (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ match i with | 0 => u 0 - 1 | 1 => u 0 + 1

lemma nonconsWitnessSpeeds_def (u : Fin 2 → ℝ) :
    nonconsWitnessSpeeds u = fun i ↦ match i with | 0 => u 0 - 1 | 1 => u 0 + 1 := rfl

/-- The affine $2 \times 2$ matrix field `nonconsWitnessMatrix` is genuinely nonconservative on
$\mathbb{R}^2$, since $\partial_{u_0} A_{11}(0) = 1 \neq 0 = \partial_{u_1} A_{10}(0)$. -/
theorem not_isConservativeMatrixOn_nonconsWitnessMatrix :
    ¬ IsConservativeMatrixOn nonconsWitnessMatrix univ := by
  refine not_isConservativeMatrixOn_of_mixed_partial_ne isOpen_univ (mem_univ (0 : Fin 2 → ℝ))
    (h := 1) (j := 1) (m := 0) ?_
  have h11 : (fun v : Fin 2 → ℝ ↦ nonconsWitnessMatrix v 1 1) =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 := rfl
  have h10 : (fun v : Fin 2 → ℝ ↦ nonconsWitnessMatrix v 1 0) =
      Function.const (Fin 2 → ℝ) (-1 : ℝ) := rfl
  rw [h11, h10, ContinuousLinearMap.fderiv, fderiv_const]; simp

/-- Exact Volpert path-averaged matrix of `nonconsWitnessMatrix` between any right state $u^+$ and
left state $u^-$, computed entrywise from `averagedJacobian_entry_of_affine`. -/
theorem averagedJacobian_nonconsWitnessMatrix (uPlus uMinus : Fin 2 → ℝ) :
    averagedJacobian nonconsWitnessMatrix uPlus uMinus =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => (uPlus 0 + uMinus 0) / 2 | 0, 1 => -1
        | 1, 0 => -1 | 1, 1 => (uPlus 0 + uMinus 0) / 2 := by
  have h00 : ∀ v : Fin 2 → ℝ, nonconsWitnessMatrix v 0 0 = 0 + Pi.single 0 1 ⬝ᵥ v := fun v ↦ by
    simp [nonconsWitnessMatrix, dotProduct, Fin.sum_univ_two]
  have h01 : ∀ v : Fin 2 → ℝ, nonconsWitnessMatrix v 0 1 = -1 + 0 ⬝ᵥ v := fun v ↦ by
    simp [nonconsWitnessMatrix]
  have h10 : ∀ v : Fin 2 → ℝ, nonconsWitnessMatrix v 1 0 = -1 + 0 ⬝ᵥ v := fun v ↦ by
    simp [nonconsWitnessMatrix]
  have h11 : ∀ v : Fin 2 → ℝ, nonconsWitnessMatrix v 1 1 = 0 + Pi.single 0 1 ⬝ᵥ v := fun v ↦ by
    simp [nonconsWitnessMatrix, dotProduct, Fin.sum_univ_two]
  ext i j; fin_cases i <;> fin_cases j <;> dsimp
  · exact (averagedJacobian_entry_of_affine h00 uPlus uMinus).trans (by simp [nonconsWitnessMatrix])
  · exact (averagedJacobian_entry_of_affine h01 uPlus uMinus).trans (by simp [nonconsWitnessMatrix])
  · exact (averagedJacobian_entry_of_affine h10 uPlus uMinus).trans (by simp [nonconsWitnessMatrix])
  · exact (averagedJacobian_entry_of_affine h11 uPlus uMinus).trans (by simp [nonconsWitnessMatrix])

/-- Concrete positive witness of a strict Volpert–Lax $0$-shock for `nonconsWitnessMatrix`: left
state $u^- = (2, 2)$ and right state $u^+ = (0, 0)$ propagate at stationary Volpert shock speed
$s = 0$ with strict Lax inequalities $\lambda_0(u^+) = -1 < 0 < 1 = \lambda_0(u^-)$. -/
theorem isStrictVolpertLaxShock_nonconsWitnessMatrix :
    IsStrictVolpertLaxShock nonconsWitnessMatrix nonconsWitnessSpeeds 0 0 (fun _ ↦ 2) 0 := by
  rw [isStrictVolpertLaxShock_iff]
  refine ⟨fun h ↦ by have h0 := congrFun h 0; norm_num at h0, ?_, ?_, ?_⟩
  · rw [satisfiesAveragedRankineHugoniot_iff, averagedJacobian_nonconsWitnessMatrix]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [nonconsWitnessSpeeds]
  · norm_num [nonconsWitnessSpeeds]

/-- Concrete positive witness of a discontinuous piecewise Volpert–Lax solution on `rayCone univ`
for the genuinely nonconservative system `nonconsWitnessMatrix`. -/
theorem isPiecewiseVolpertLaxSolOn_nonconsWitnessMatrix :
    IsPiecewiseVolpertLaxSolOn nonconsWitnessMatrix nonconsWitnessSpeeds univ {0}
      (fun t x ↦ if x < 0 * t then (fun _ ↦ 2) else 0) :=
  isPiecewiseVolpertLaxSolOn_shockStep
    isStrictVolpertLaxShock_nonconsWitnessMatrix.isVolpertLaxShock

/-- Concrete negative witness (expansion jump): reversing the states to $u^- = (0, 0)$ and
$u^+ = (2, 2)$ at speed $s = 0$ still satisfies Volpert's averaged Rankine–Hugoniot relation, yet
fails `IsVolpertLaxShock` for every characteristic family $j \in \{0, 1\}$. -/
theorem not_isVolpertLaxShock_nonconsWitnessMatrix_expansion :
    SatisfiesAveragedRankineHugoniot nonconsWitnessMatrix 0 (fun _ ↦ 2) 0 ∧
      ∀ j : Fin 2, ¬ IsVolpertLaxShock nonconsWitnessMatrix nonconsWitnessSpeeds j 0
        0 (fun _ ↦ 2) := by
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [satisfiesAveragedRankineHugoniot_iff, averagedJacobian_nonconsWitnessMatrix]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have hle := hj.2.2.1; fin_cases j <;> norm_num [nonconsWitnessSpeeds] at hle

/-- Sharpness witness for `IsPiecewiseVolpertLaxSolOn`: the Volpert Rankine–Hugoniot expansion step
from $u^- = (0, 0)$ to $u^+ = (2, 2)$ across $x = 0$ fails `IsPiecewiseVolpertLaxSolOn` on
`rayCone univ`. -/
theorem not_isPiecewiseVolpertLaxSolOn_nonconsWitnessMatrix_expansion :
    ¬ IsPiecewiseVolpertLaxSolOn nonconsWitnessMatrix nonconsWitnessSpeeds univ {0}
      (fun t x ↦ if x < 0 * t then 0 else (fun _ ↦ 2)) := by
  have hne : (fun _ : Fin 2 ↦ (2 : ℝ)) ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num at h0
  rw [isPiecewiseVolpertLaxSolOn_shockStep_iff hne]
  rintro ⟨j, hj⟩; exact not_isVolpertLaxShock_nonconsWitnessMatrix_expansion.2 j hj

/-- Concrete centered rarefaction witness for `nonconsWitnessMatrix`: the affine fan profile
$\varphi(\xi) = (\xi + 1, \xi + 1)$ satisfies `IsCenteredRarefactionOn` on $\mathbb{R}$, resolving
the expansion jump from $(0, 0)$ ($\xi = -1$) to $(2, 2)$ ($\xi = 1$). -/
theorem isCenteredRarefactionOn_nonconsWitnessMatrix :
    IsCenteredRarefactionOn nonconsWitnessMatrix (fun ξ _ ↦ ξ + 1) univ := by
  rw [isCenteredRarefactionOn_iff]
  intro ξ _
  have hd : HasDerivAt (fun ζ : ℝ ↦ ζ + 1) 1 ξ := by simpa using (hasDerivAt_id ξ).add_const (1 : ℝ)
  refine ⟨fun _ ↦ hd.differentiableAt, ?_⟩
  have hderiv_vec : (fun _ : Fin 2 ↦ deriv (fun ζ : ℝ ↦ ζ + 1) ξ) = fun _ ↦ 1 := by
    ext _; exact hd.deriv
  rw [hderiv_vec]; ext i
  fin_cases i <;> simp [nonconsWitnessMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Witnesses

end PaperLib.PDE.VolpertHyperbolic
