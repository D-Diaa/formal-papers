/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Symplectic.CapacityInterop.HoferZehnderBridge
public import TauCeti.Geometry.Symplectic.Hamiltonian.Action.FirstVariation
public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Liouville
public import TauCeti.Geometry.Symplectic.Liouville.Radial
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.Geometry.Manifold.DifferentialForm.AddCircle
public import PaperLib.Dynamics.Hamiltonian.EuclideanLegendre
public import PaperLib.Dynamics.Hamiltonian.ActionAngle
public import PaperLib.Geometry.Symplectic.ExactSymplectomorphism
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Exact Symplectomorphisms, Action Functionals, Legendre Duality, and Action-Angle Bridges

This module connects `TauCeti`'s symplectic Hamiltonian action functionals
(`TauCeti.SmoothTwoForm.contractibleAction`, `TauCeti.contractibleLoopAction`,
`TauCeti.SmoothTwoForm.referenceAction`), `TauCeti`'s Lagrangian action and Fenchel–Legendre
duality (`TauCeti.lagrangianAction`, `TauCeti.linearLegendreMap`, `TauCeti.legendreHamiltonian`,
`TauCeti.cotangentLiouvilleForm`), `PaperLib`'s exact symplectomorphisms
(`PaperLib.Symplectic.IsExactSymplecticMapWith`, `PaperLib.Symplectic.IsExactSymplectomorphism`),
Euclidean Legendre coordinates (`PaperLib.Dynamics.Hamiltonian.EuclideanLegendre`), integrable
action-angle systems (`PaperLib.Dynamics.Hamiltonian.ActionAngle`), and symplectic capacities
(`PaperLib.Geometry.Symplectic.CapacityInterop.HoferZehnderBridge`).

## Main definitions

* `Dynamics.Hamiltonian.SymplecticInterop.smoothCotangentLiouvilleForm`: the canonical Liouville
  one-form $\theta_{(q, p)}(u, v) = p(u)$ as a `TauCeti.SmoothForm` on $E \times E^*$, satisfying
  $-d\theta = \omega_{T^*E}$.
* `Dynamics.Hamiltonian.SymplecticInterop.radialCap`: the smooth radial capping homotopy
  $(s, t) \mapsto (1 - s)\,\gamma(t)$ on any real normed space.
* `Dynamics.Hamiltonian.SymplecticInterop.harmonicOscillatorHamiltonian`: the isotropic harmonic
  oscillator $H_\alpha(q, p) = \frac{\alpha}{2}(\|q\|^2 + \|p\|^2)$ on $V \times V$.
* `Dynamics.Hamiltonian.SymplecticInterop.harmonicOscillatorOrbit`: the closed characteristic
  $t \mapsto (R\cos(\alpha t)\,e, -R\sin(\alpha t)\,e)$ of $H_\alpha$ on the sphere of radius $R$.

## Main results

* `Dynamics.Hamiltonian.SymplecticInterop.exactSymplectomorphism_actionShift_closed`: along any
  exact symplectomorphism $\psi \colon (M_1, \theta_1) \to (M_2, \theta_2)$ with primitive $g$, the
  Liouville integral shifts by $g(\gamma(b)) - g(\gamma(a))$, cancelling on every closed loop, and
  both `contractibleAction` and `contractibleLoopAction` for $-d\theta$ are strictly invariant.
* `Dynamics.Hamiltonian.SymplecticInterop.cylinderMomentumShift_pathIntegral_shift`: sharpness on
  the symplectic cylinder $(\mathbb{R}/T\mathbb{Z}) \times \mathbb{R}$, where the non-exact
  momentum shift by $c$ changes the closed-loop Liouville integral by $c T$.
* `Dynamics.Hamiltonian.SymplecticInterop.legendreDual_actionFunctional_eq`: on $E \times E^*$
  with its canonical symplectic form $\omega = -d\theta$, the contractible Hamiltonian loop action
  of `legendreHamiltonian L w` along the Legendre lift of a smooth $1$-periodic curve $q$ equals
  `TauCeti.lagrangianAction (fun _ ↦ L) q 0 1`, together with open-interval Poincaré–Cartan,
  Euclidean coordinate, and kinetic-minus-potential specializations.
* `Dynamics.Hamiltonian.SymplecticInterop.actionAngle_period_capacity_formula`: resonant torus
  action identities for `Dynamics.integrableHamiltonian` and exact equality between the minimal
  symplectic action $\pi R^2$ of the harmonic oscillator closed characteristic on
  $\partial B^{2n}(R)$ and the capacity $c(B^{2n}(R)) = c(Z^{2n}(R))$ for every normalized
  `TauCeti.SymplecticCapacity n`.

All results in this module are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## References

* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford Univ. Press, 2017.
* H. Hofer, E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994.
* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Springer, 1989.
-/

public section

noncomputable section

open Set Filter MeasureTheory
open scoped Manifold Topology InnerProductSpace ContDiff

namespace Dynamics.Hamiltonian.SymplecticInterop

/-! ### 1. Exact Symplectomorphism Invariance of Liouville and Hamiltonian Action Functionals -/

section ExactActionInvariance

variable {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

private lemma neg_mextDerivₗ_toRoughForm (θ : TauCeti.SmoothForm I₁ M₁ ℝ 1) :
    (-TauCeti.mextDerivₗ I₁ 1 θ).1 = TauCeti.mextDeriv (-θ).1 := by
  rw [TauCeti.SmoothForm.neg_toRoughForm, TauCeti.mextDerivₗ_apply,
    TauCeti.SmoothForm.neg_toRoughForm, TauCeti.mextDeriv_neg]

private lemma vanishesOnSpheres_neg_mextDerivₗ (θ : TauCeti.SmoothForm I₁ M₁ ℝ 1) :
    TauCeti.VanishesOnSpheres (-TauCeti.mextDerivₗ I₁ 1 θ).1 := by
  rw [neg_mextDerivₗ_toRoughForm]
  exact TauCeti.vanishesOnSpheres_mextDeriv ((-θ).isSmoothForm.of_le (by simp))

private lemma vanishesOnTori_neg_mextDerivₗ (θ : TauCeti.SmoothForm I₁ M₁ ℝ 1) :
    TauCeti.VanishesOnTori (-TauCeti.mextDerivₗ I₁ 1 θ).1 := by
  rw [neg_mextDerivₗ_toRoughForm]
  exact TauCeti.vanishesOnTori_mextDeriv ((-θ).isSmoothForm.of_le (by simp))

private lemma isWeaklyExact_neg_mextDerivₗ (θ : TauCeti.SmoothForm I₁ M₁ ℝ 1) :
    TauCeti.IsWeaklyExact (-TauCeti.mextDerivₗ I₁ 1 θ).1 := by
  rw [neg_mextDerivₗ_toRoughForm]
  exact TauCeti.isWeaklyExact_mextDeriv ((-θ).isSmoothForm.of_le (by simp))

private lemma rectangleIntegral_neg_mextDerivₗ_of_isSmoothCylinder
    (θ : TauCeti.SmoothForm I₁ M₁ ℝ 1) {γ γ₀ : ℝ → M₁} {u : ℝ × ℝ → M₁}
    (hu : TauCeti.IsSmoothCylinder I₁ γ γ₀ u) :
    TauCeti.rectangleIntegral (-TauCeti.mextDerivₗ I₁ 1 θ).1 u (0, 0) (1, 1) =
      TauCeti.pathIntegral θ.1 γ 0 1 - TauCeti.pathIntegral θ.1 γ₀ 0 1 := by
  rw [neg_mextDerivₗ_toRoughForm]
  have hrect := TauCeti.rectangleIntegral_mextDeriv
    ((-θ).isSmoothForm.of_le (by simp)) (hu.contMDiff.of_le (by simp)) (0, 0) (1, 1)
  have hside :
      TauCeti.pathIntegral (-θ).1 (fun s ↦ u (s, 1)) 0 1 =
        TauCeti.pathIntegral (-θ).1 (fun s ↦ u (s, 0)) 0 1 := by
    refine TauCeti.pathIntegral_congr_of_eqOn_uIoo ?_
    intro s hs
    have hmem : s ∈ Icc (0 : ℝ) 1 := by
      rw [uIoo_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs
      exact Ioo_subset_Icc_self hs
    exact hu.periodic s hmem
  have htop :
      TauCeti.pathIntegral (-θ).1 (fun t ↦ u (1, t)) 0 1 =
        TauCeti.pathIntegral (-θ).1 γ₀ 0 1 := by
    refine TauCeti.pathIntegral_congr_of_eqOn_uIoo ?_
    intro t ht
    have hmem : t ∈ Icc (0 : ℝ) 1 := by
      rw [uIoo_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      exact Ioo_subset_Icc_self ht
    exact hu.apply_one t hmem
  have hbot :
      TauCeti.pathIntegral (-θ).1 (fun t ↦ u (0, t)) 0 1 =
        TauCeti.pathIntegral (-θ).1 γ 0 1 := by
    refine TauCeti.pathIntegral_congr_of_eqOn_uIoo ?_
    intro t _
    exact hu.apply_zero t
  rw [hrect, hside, htop, hbot, sub_self, sub_zero,
    TauCeti.SmoothForm.neg_toRoughForm, TauCeti.pathIntegral_neg, TauCeti.pathIntegral_neg]
  ring

/-- **Exact-form evaluation of `contractibleAction`:** for any smooth one-form $\theta$ and smooth
capping cylinder $u$ for $\gamma$, the contractible Hamiltonian action for $\sigma = -d\theta$ is
$\mathcal{A}_H(\gamma) = \int_\gamma \theta - \int_0^1 H_t(\gamma(t))\,dt$. -/
theorem contractibleAction_neg_mextDerivₗ_eq
    (θ : TauCeti.SmoothForm I₁ M₁ ℝ 1) (H : ℝ → M₁ → ℝ)
    {γ : ℝ → M₁} {x : M₁} {u : ℝ × ℝ → M₁}
    (hu : TauCeti.IsSmoothCylinder I₁ γ (fun _ ↦ x) u) :
    TauCeti.SmoothTwoForm.contractibleAction (-TauCeti.mextDerivₗ I₁ 1 θ) H γ =
      TauCeti.pathIntegral θ.1 γ 0 1 - ∫ t in (0 : ℝ)..1, H t (γ t) := by
  rw [TauCeti.SmoothTwoForm.contractibleAction_eq (vanishesOnSpheres_neg_mextDerivₗ θ) hu,
    TauCeti.SmoothTwoForm.cylinderAction_eq_of_isSmoothCylinder hu,
    rectangleIntegral_neg_mextDerivₗ_of_isSmoothCylinder θ hu,
    TauCeti.pathIntegral_const_curve, sub_zero]

/-- **Exact-form evaluation of `contractibleLoopAction`:** for any smooth one-form $\theta$ and
$C^2$ loop cap $u$ for $\gamma$,
$\mathcal{A}_H^{\mathrm{cap}}(\gamma) = \int_\gamma \theta - \int_0^1 H_t(\gamma(t))\,dt$. -/
theorem contractibleLoopAction_neg_mextDerivₗ_eq
    (θ : TauCeti.SmoothForm I₁ M₁ ℝ 1) (H : ℝ → M₁ → ℝ)
    {γ : ℝ → M₁} {u : ℝ × ℝ → M₁} (hu : TauCeti.IsCap I₁ u γ) :
    TauCeti.contractibleLoopAction (-TauCeti.mextDerivₗ I₁ 1 θ).1 H γ =
      TauCeti.pathIntegral θ.1 γ 0 1 - ∫ t in (0 : ℝ)..1, H t (γ t) := by
  rw [neg_mextDerivₗ_toRoughForm,
    TauCeti.contractibleLoopAction_mextDeriv ((-θ).isSmoothForm.of_le (by simp)) H hu,
    TauCeti.SmoothForm.neg_toRoughForm, TauCeti.pathIntegral_neg, neg_neg]

/-- **Exact-form evaluation of `referenceAction`:** for any smooth cylinder $u$ connecting $\gamma$
to a reference loop $\gamma_0$, the relative action for $\sigma = -d\theta$ equals
$\int_\gamma \theta - \int_{\gamma_0} \theta - \int_0^1 H_t(\gamma(t))\,dt$. -/
theorem referenceAction_neg_mextDerivₗ_eq
    (θ : TauCeti.SmoothForm I₁ M₁ ℝ 1) (H : ℝ → M₁ → ℝ)
    {γ γ₀ : ℝ → M₁} {u : ℝ × ℝ → M₁} (hu : TauCeti.IsSmoothCylinder I₁ γ γ₀ u) :
    TauCeti.SmoothTwoForm.referenceAction (-TauCeti.mextDerivₗ I₁ 1 θ) H γ₀ γ =
      (TauCeti.pathIntegral θ.1 γ 0 1 - TauCeti.pathIntegral θ.1 γ₀ 0 1) -
        ∫ t in (0 : ℝ)..1, H t (γ t) := by
  rw [TauCeti.SmoothTwoForm.referenceAction_eq (vanishesOnTori_neg_mextDerivₗ θ) hu,
    TauCeti.SmoothTwoForm.cylinderAction_eq_of_isSmoothCylinder hu,
    rectangleIntegral_neg_mextDerivₗ_of_isSmoothCylinder θ hu]

/-- **Liouville path-integral shift under an exact symplectic map:** if
$\psi^*\theta_2 - \theta_1 = dg$, then for any $C^1$ path $\gamma \colon \mathbb{R} \to M_1$,
$\int_{\psi \circ \gamma} \theta_2 - \int_\gamma \theta_1 = g(\gamma(b)) - g(\gamma(a))$. -/
theorem pathIntegral_exactSymplecticMapWith
    {θ₁ : TauCeti.SmoothForm I₁ M₁ ℝ 1} {θ₂ : TauCeti.SmoothForm I₂ M₂ ℝ 1}
    {ψ : M₁ → M₂} {g : M₁ → ℝ}
    (hψ : PaperLib.Symplectic.IsExactSymplecticMapWith I₁ I₂ θ₁ θ₂ ψ g)
    {γ : ℝ → M₁} (hγ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 γ) (a b : ℝ) :
    TauCeti.pathIntegral θ₂.1 (ψ ∘ γ) a b - TauCeti.pathIntegral θ₁.1 γ a b =
      g (γ b) - g (γ a) := by
  have hpull : TauCeti.pathIntegral (TauCeti.mpullback I₁ I₂ ψ θ₂.1) γ a b =
      TauCeti.pathIntegral θ₂.1 (ψ ∘ γ) a b :=
    TauCeti.pathIntegral_mpullback θ₂.1
      (fun t _ ↦ (hψ.contMDiff_map (γ t)).mdifferentiableAt (by simp))
      (fun t _ ↦ (hγ t).mdifferentiableAt (by simp))
  have hsm_pull : TauCeti.IsSmoothForm I₁ 0 (TauCeti.mpullback I₁ I₂ ψ θ₂.1) := by
    have hsm : TauCeti.IsSmoothForm I₁ 0 (TauCeti.SmoothForm.mpullback ψ hψ.contMDiff_map θ₂).1 :=
      (TauCeti.SmoothForm.mpullback ψ hψ.contMDiff_map θ₂).isSmoothForm.of_le (by simp)
    rwa [TauCeti.SmoothForm.coe_mpullback] at hsm
  have hint₂ := hsm_pull.intervalIntegrable_apply_curveVelocity hγ a b
  have hint₁ := (θ₁.isSmoothForm.of_le (by simp)).intervalIntegrable_apply_curveVelocity hγ a b
  rw [← hpull, ← TauCeti.pathIntegral_sub hint₂ hint₁, hψ.mpullback_sub_eq,
    TauCeti.pathIntegral_mextDeriv_ofFunction (hψ.contMDiff_primitive.of_le (by simp)) hγ a b]

/-- **Closed-loop cancellation of the Liouville primitive:** if $\gamma(b) = \gamma(a)$ and
$\psi$ is an exact symplectic map from $(M_1, \theta_1)$ to $(M_2, \theta_2)$, then
$\int_{\psi \circ \gamma} \theta_2 = \int_\gamma \theta_1$. -/
theorem pathIntegral_exactSymplecticMap_closed
    {θ₁ : TauCeti.SmoothForm I₁ M₁ ℝ 1} {θ₂ : TauCeti.SmoothForm I₂ M₂ ℝ 1}
    {ψ : M₁ → M₂} (hψ : PaperLib.Symplectic.IsExactSymplecticMap I₁ I₂ θ₁ θ₂ ψ)
    {γ : ℝ → M₁} (hγ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 γ) {a b : ℝ} (hclosed : γ b = γ a) :
    TauCeti.pathIntegral θ₂.1 (ψ ∘ γ) a b = TauCeti.pathIntegral θ₁.1 γ a b := by
  obtain ⟨g, hg⟩ := hψ
  have hshift := pathIntegral_exactSymplecticMapWith hg hγ a b
  rw [hclosed, sub_self] at hshift
  linarith

omit [IsManifold I₁ ∞ M₁] [IsManifold I₂ ∞ M₂] in
/-- Pushing forward a smooth capping cylinder along a smooth map yields a smooth capping cylinder
for the pushed-forward loop. -/
theorem isSmoothCylinder_comp {ψ : M₁ → M₂} (hψ : ContMDiff I₁ I₂ ∞ ψ)
    {γ γ₀ : ℝ → M₁} {u : ℝ × ℝ → M₁} (hu : TauCeti.IsSmoothCylinder I₁ γ γ₀ u) :
    TauCeti.IsSmoothCylinder I₂ (ψ ∘ γ) (ψ ∘ γ₀) (ψ ∘ u) where
  contMDiff := hψ.comp hu.contMDiff
  apply_zero t := congrArg ψ (hu.apply_zero t)
  apply_one t ht := congrArg ψ (hu.apply_one t ht)
  periodic s hs := congrArg ψ (hu.periodic s hs)

/-- **Exact symplectomorphism invariance of `contractibleAction` and `contractibleLoopAction`:**
for any exact symplectomorphism $\psi \colon (M_1, \theta_1) \to (M_2, \theta_2)$ with primitive
$g$, every smooth $1$-periodic contractible loop $\gamma$ (witnessed by a smooth capping cylinder
$u$ and a $C^2$ cap $v$), and every Hamiltonian $H_2 \colon \mathbb{R} \times M_2 \to \mathbb{R}$:
1. the endpoint shift vanishes: $\int_{\psi \circ \gamma} \theta_2 - \int_\gamma \theta_1 = 0$,
2. `contractibleAction` is invariant:
   $\mathcal{A}_{H_2}^{-d\theta_2}(\psi \circ \gamma) =
    \mathcal{A}_{H_2 \circ \psi}^{-d\theta_1}(\gamma)$, and
3. `contractibleLoopAction` is invariant:
   $\mathcal{A}_{H_2}^{\mathrm{cap}, -d\theta_2}(\psi \circ \gamma) =
    \mathcal{A}_{H_2 \circ \psi}^{\mathrm{cap}, -d\theta_1}(\gamma)$. -/
theorem exactSymplectomorphism_actionShift_closed
    {θ₁ : TauCeti.SmoothForm I₁ M₁ ℝ 1} {θ₂ : TauCeti.SmoothForm I₂ M₂ ℝ 1}
    {ψ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂} {g : M₁ → ℝ}
    (hψ : PaperLib.Symplectic.IsExactSymplectomorphismWith ψ θ₁ θ₂ g)
    (H₂ : ℝ → M₂ → ℝ) {γ : ℝ → M₁} {x : M₁} {u v : ℝ × ℝ → M₁}
    (hu : TauCeti.IsSmoothCylinder I₁ γ (fun _ ↦ x) u)
    (hv : TauCeti.IsCap I₁ v γ) :
    (TauCeti.pathIntegral θ₂.1 (ψ ∘ γ) 0 1 - TauCeti.pathIntegral θ₁.1 γ 0 1 = 0) ∧
      (TauCeti.SmoothTwoForm.contractibleAction (-TauCeti.mextDerivₗ I₂ 1 θ₂) H₂ (ψ ∘ γ) =
        TauCeti.SmoothTwoForm.contractibleAction (-TauCeti.mextDerivₗ I₁ 1 θ₁)
          (fun t y ↦ H₂ t (ψ y)) γ) ∧
      (TauCeti.contractibleLoopAction (-TauCeti.mextDerivₗ I₂ 1 θ₂).1 H₂ (ψ ∘ γ) =
        TauCeti.contractibleLoopAction (-TauCeti.mextDerivₗ I₁ 1 θ₁).1
          (fun t y ↦ H₂ t (ψ y)) γ) := by
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 γ := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 1 (fun t : ℝ ↦ ((0 : ℝ), t)) :=
      contMDiff_iff_contDiff.mpr (contDiff_const.prodMk contDiff_id)
    have hcomp := (hu.contMDiff.of_le (by simp)).comp h1
    exact hcomp.congr (fun t ↦ (hu.apply_zero t).symm)
  have hclosed : γ 1 = γ 0 := by
    rw [← hu.apply_zero 1, ← hu.apply_zero 0]
    exact hu.periodic 0 ⟨le_rfl, zero_le_one⟩
  have hpath_eq : TauCeti.pathIntegral θ₂.1 (ψ ∘ γ) 0 1 = TauCeti.pathIntegral θ₁.1 γ 0 1 :=
    pathIntegral_exactSymplecticMap_closed ⟨g, hψ⟩ hγ_smooth hclosed
  have hu' : TauCeti.IsSmoothCylinder I₂ (ψ ∘ γ) (fun _ ↦ ψ x) (ψ ∘ u) :=
    isSmoothCylinder_comp ψ.contMDiff hu
  obtain ⟨y, hy⟩ := TauCeti.isCap_iff.mp hv
  have hv' : TauCeti.IsCap I₂ (ψ ∘ v) (ψ ∘ γ) :=
    (hy.comp (ψ.contMDiff.of_le (by simp))).isCap
  refine ⟨sub_eq_zero.mpr hpath_eq, ?_, ?_⟩
  · rw [contractibleAction_neg_mextDerivₗ_eq θ₂ H₂ hu',
      contractibleAction_neg_mextDerivₗ_eq θ₁ (fun t y ↦ H₂ t (ψ y)) hu, hpath_eq]
    rfl
  · rw [contractibleLoopAction_neg_mextDerivₗ_eq θ₂ H₂ hv',
      contractibleLoopAction_neg_mextDerivₗ_eq θ₁ (fun t y ↦ H₂ t (ψ y)) hv, hpath_eq]
    rfl

/-- **Exact symplectomorphism invariance of `referenceAction`:** pushing both the loop $\gamma$
and the reference loop $\gamma_0$ forward along an exact symplectomorphism preserves
`TauCeti.SmoothTwoForm.referenceAction` on $(M_1, -d\theta_1)$ and $(M_2, -d\theta_2)$. -/
theorem exactSymplectomorphism_referenceAction_eq
    {θ₁ : TauCeti.SmoothForm I₁ M₁ ℝ 1} {θ₂ : TauCeti.SmoothForm I₂ M₂ ℝ 1}
    {ψ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂} (hψ : PaperLib.Symplectic.IsExactSymplectomorphism ψ θ₁ θ₂)
    (H₂ : ℝ → M₂ → ℝ) {γ γ₀ : ℝ → M₁} {u : ℝ × ℝ → M₁}
    (hu : TauCeti.IsSmoothCylinder I₁ γ γ₀ u)
    (hγ₀ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 γ₀) (hγ₀_closed : γ₀ 1 = γ₀ 0) :
    TauCeti.SmoothTwoForm.referenceAction (-TauCeti.mextDerivₗ I₂ 1 θ₂) H₂ (ψ ∘ γ₀) (ψ ∘ γ) =
      TauCeti.SmoothTwoForm.referenceAction (-TauCeti.mextDerivₗ I₁ 1 θ₁)
        (fun t y ↦ H₂ t (ψ y)) γ₀ γ := by
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 γ := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 1 (fun t : ℝ ↦ ((0 : ℝ), t)) :=
      contMDiff_iff_contDiff.mpr (contDiff_const.prodMk contDiff_id)
    exact ((hu.contMDiff.of_le (by simp)).comp h1).congr (fun t ↦ (hu.apply_zero t).symm)
  have hγ_closed : γ 1 = γ 0 := by
    rw [← hu.apply_zero 1, ← hu.apply_zero 0]
    exact hu.periodic 0 ⟨le_rfl, zero_le_one⟩
  have hmap : PaperLib.Symplectic.IsExactSymplecticMap I₁ I₂ θ₁ θ₂ ψ :=
    (PaperLib.Symplectic.isExactSymplectomorphism_iff_isExactSymplecticMap ψ θ₁ θ₂).mp hψ
  have hpath := pathIntegral_exactSymplecticMap_closed hmap hγ_smooth hγ_closed
  have hpath₀ := pathIntegral_exactSymplecticMap_closed hmap hγ₀ hγ₀_closed
  have hu' : TauCeti.IsSmoothCylinder I₂ (ψ ∘ γ) (ψ ∘ γ₀) (ψ ∘ u) :=
    isSmoothCylinder_comp ψ.contMDiff hu
  rw [referenceAction_neg_mextDerivₗ_eq θ₂ H₂ hu',
    referenceAction_neg_mextDerivₗ_eq θ₁ (fun t y ↦ H₂ t (ψ y)) hu, hpath, hpath₀]
  rfl

/-- **Sharpness witness on the symplectic cylinder $(\mathbb{R}/T\mathbb{Z}) \times \mathbb{R}$:**
along the closed horizontal loop $\gamma_{p_0}(t) = ([t], p_0)$ over $[0, T]$, the symplectic
momentum shift $\psi_c([t], p) = ([t], p + c)$ changes the Liouville integral by exactly $c T$,
so the closed-loop action shift vanishes if and only if $c = 0$ (exactness). -/
theorem cylinderMomentumShift_pathIntegral_shift {T : ℝ} [Fact (0 < T)] (c p₀ : ℝ) :
    let γ : ℝ → AddCircle T × ℝ := fun t ↦ ((t : AddCircle T), p₀)
    (TauCeti.pathIntegral (PaperLib.Symplectic.cylinderLiouvilleForm T).1
        (PaperLib.Symplectic.cylinderMomentumShift T c ∘ γ) 0 T -
      TauCeti.pathIntegral (PaperLib.Symplectic.cylinderLiouvilleForm T).1 γ 0 T = c * T) ∧
      (TauCeti.pathIntegral (PaperLib.Symplectic.cylinderLiouvilleForm T).1
          (PaperLib.Symplectic.cylinderMomentumShift T c ∘ γ) 0 T =
        TauCeti.pathIntegral (PaperLib.Symplectic.cylinderLiouvilleForm T).1 γ 0 T ↔ c = 0) := by
  intro γ
  have hcoe : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ ((↑) : ℝ → AddCircle T) :=
    AddCircle.contMDiff_coe (p := T) ∞
  have hγ : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) 1 γ :=
    (hcoe.of_le (by simp)).prodMk contMDiff_const
  have hpull : TauCeti.pathIntegral
      (TauCeti.mpullback (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ))
        (PaperLib.Symplectic.cylinderMomentumShift T c)
        (PaperLib.Symplectic.cylinderLiouvilleForm T).1) γ 0 T =
      TauCeti.pathIntegral (PaperLib.Symplectic.cylinderLiouvilleForm T).1
        (PaperLib.Symplectic.cylinderMomentumShift T c ∘ γ) 0 T :=
    TauCeti.pathIntegral_mpullback (PaperLib.Symplectic.cylinderLiouvilleForm T).1
      (fun t _ ↦
        ((PaperLib.Symplectic.cylinderMomentumShift T c).contMDiff (γ t)).mdifferentiableAt
          (by simp))
      (fun t _ ↦ (hγ t).mdifferentiableAt (by simp))
  have hsm_pull : TauCeti.IsSmoothForm (𝓘(ℝ).prod 𝓘(ℝ)) 0
      (TauCeti.mpullback (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ))
        (PaperLib.Symplectic.cylinderMomentumShift T c)
        (PaperLib.Symplectic.cylinderLiouvilleForm T).1) := by
    have h : TauCeti.IsSmoothForm (𝓘(ℝ).prod 𝓘(ℝ)) 0
        (TauCeti.SmoothForm.mpullback (PaperLib.Symplectic.cylinderMomentumShift T c)
          (PaperLib.Symplectic.cylinderMomentumShift T c).contMDiff
          (PaperLib.Symplectic.cylinderLiouvilleForm T)).1 :=
      (TauCeti.SmoothForm.mpullback (PaperLib.Symplectic.cylinderMomentumShift T c)
        (PaperLib.Symplectic.cylinderMomentumShift T c).contMDiff
        (PaperLib.Symplectic.cylinderLiouvilleForm T)).isSmoothForm.of_le (by simp)
    rwa [TauCeti.SmoothForm.coe_mpullback] at h
  have hint₂ := hsm_pull.intervalIntegrable_apply_curveVelocity hγ 0 T
  have hint₁ := ((PaperLib.Symplectic.cylinderLiouvilleForm T).isSmoothForm.of_le (by simp)
    ).intervalIntegrable_apply_curveVelocity hγ 0 T
  have hdefect :
      TauCeti.mpullback (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ))
        (PaperLib.Symplectic.cylinderMomentumShift T c)
        (PaperLib.Symplectic.cylinderLiouvilleForm T).1 -
        (PaperLib.Symplectic.cylinderLiouvilleForm T).1 =
      c • TauCeti.mpullback (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) Prod.fst (AddCircle.timeForm T).1 := by
    have h1 := congrArg Subtype.val
      (PaperLib.Symplectic.liouvilleDefectForm_cylinderMomentumShift (T := T) c)
    simpa [PaperLib.Symplectic.liouvilleDefectForm_def, TauCeti.SmoothForm.coe_mpullback] using h1
  have hfst : TauCeti.pathIntegral
      (TauCeti.mpullback (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) Prod.fst (AddCircle.timeForm T).1) γ 0 T = T := by
    rw [TauCeti.pathIntegral_mpullback (AddCircle.timeForm T).1
      (fun t _ ↦ (contMDiff_fst (n := (1 : ℕ∞ω)) (γ t)).mdifferentiableAt (by simp))
      (fun t _ ↦ (hγ t).mdifferentiableAt (by simp))]
    change TauCeti.pathIntegral (AddCircle.timeForm T).1 ((↑) : ℝ → AddCircle T) 0 T = T
    rw [AddCircle.pathIntegral_timeForm_coe, sub_zero]
  have hshift :
      TauCeti.pathIntegral (PaperLib.Symplectic.cylinderLiouvilleForm T).1
          (PaperLib.Symplectic.cylinderMomentumShift T c ∘ γ) 0 T -
        TauCeti.pathIntegral (PaperLib.Symplectic.cylinderLiouvilleForm T).1 γ 0 T = c * T := by
    rw [← hpull, ← TauCeti.pathIntegral_sub hint₂ hint₁, hdefect,
      TauCeti.pathIntegral_smul, hfst, smul_eq_mul]
  refine ⟨hshift, ?_⟩
  have hTne : T ≠ 0 := (Fact.out : 0 < T).ne'
  rw [← sub_eq_zero, hshift, mul_eq_zero]
  simp [hTne]

end ExactActionInvariance

/-! ### 2. Canonical Cotangent Liouville Form and Fenchel–Legendre Action Duality -/

section CotangentLegendreBridge

/-- The canonical Liouville one-form $\theta_{(q, p)}(u, v) = p(u)$ on the strong dual cotangent
bundle $E \times E^*$, packaged as a `TauCeti.SmoothForm`. -/
def smoothCotangentLiouvilleForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    TauCeti.SmoothForm 𝓘(ℝ, E × StrongDual ℝ E) (E × StrongDual ℝ E) ℝ 1 :=
  ⟨TauCeti.cotangentLiouvilleForm (V := E),
    (TauCeti.isSmoothForm_modelSpace_iff.mpr
      (TauCeti.contDiff_cotangentLiouvilleForm (V := E))).mem_smoothBundleForms⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Definitional unfolding of `smoothCotangentLiouvilleForm` as a rough one-form. -/
theorem smoothCotangentLiouvilleForm_def :
    (smoothCotangentLiouvilleForm E).1 = TauCeti.cotangentLiouvilleForm (V := E) := by
  rfl

/-- Evaluation of `smoothCotangentLiouvilleForm`: $\theta_{(q, p)}(u, v) = p(u)$. -/
@[simp]
theorem smoothCotangentLiouvilleForm_apply (x : E × StrongDual ℝ E)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, E × StrongDual ℝ E) x) :
    (smoothCotangentLiouvilleForm E).1 x v = x.2 (v 0).1 :=
  TauCeti.cotangentLiouvilleForm_apply x v

/-- **Exact symplectic identity on $E \times E^*$:** the negative exterior derivative of
`smoothCotangentLiouvilleForm` equals the constant canonical symplectic form
`TauCeti.strongDualCotangentSymplecticForm.constSmooth`. -/
@[simp]
theorem neg_mextDerivₗ_smoothCotangentLiouvilleForm [FiniteDimensional ℝ E] :
    -TauCeti.mextDerivₗ 𝓘(ℝ, E × StrongDual ℝ E) 1 (smoothCotangentLiouvilleForm E) =
      (TauCeti.strongDualCotangentSymplecticForm (V := E)).constSmooth := by
  refine TauCeti.SmoothBundleForm.ext_eval₂ fun x u w ↦ ?_
  rw [TauCeti.SmoothBundleForm.eval₂_neg, TauCeti.SmoothBundleForm.eval₂_apply,
    TauCeti.mextDerivₗ_apply, TauCeti.mextDeriv_eq_extDeriv]
  exact (TauCeti.neg_extDeriv_cotangentLiouvilleForm_apply x ![u, w]).trans
    (TauCeti.SymplecticForm.constSmooth_apply _ x u w).symm

/-- Path integral of `smoothCotangentLiouvilleForm` along any curve $\gamma(t) = (q(t), p(t))$:
$\int_\gamma \theta = \int_a^b p(t)(q'(t))\,dt$. -/
theorem pathIntegral_smoothCotangentLiouvilleForm (γ : ℝ → E × StrongDual ℝ E) (a b : ℝ)
    (hγ : ∀ t ∈ uIcc a b, DifferentiableAt ℝ γ t) :
    TauCeti.pathIntegral (smoothCotangentLiouvilleForm E).1 γ a b =
      ∫ t in a..b, (γ t).2 (deriv (Prod.fst ∘ γ) t) := by
  rw [TauCeti.pathIntegral_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [smoothCotangentLiouvilleForm_apply, TauCeti.Manifold.curveVelocity_eq_deriv]
  have h1 : HasDerivAt (Prod.fst ∘ γ) (deriv γ t).1 t :=
    (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)).hasFDerivAt.comp_hasDerivAt t
      (hγ t ht).hasDerivAt
  rw [h1.deriv]

/-- The linear radial homotopy $(s, t) \mapsto (1 - s)\,\gamma(t)$ contracting any loop $\gamma$
in a real normed space $V$ to $0$. -/
def radialCap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (γ : ℝ → V) :
    ℝ × ℝ → V :=
  fun z ↦ (1 - z.1) • γ z.2

/-- Definitional formula for `radialCap`. -/
theorem radialCap_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (γ : ℝ → V) (z : ℝ × ℝ) :
    radialCap γ z = (1 - z.1) • γ z.2 := by
  rfl

/-- `radialCap` evaluates to $\gamma(t)$ at $s = 0$. -/
@[simp]
theorem radialCap_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (γ : ℝ → V) (t : ℝ) : radialCap γ (0, t) = γ t := by
  simp [radialCap_def]

/-- `radialCap` evaluates to $0$ at $s = 1$. -/
@[simp]
theorem radialCap_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (γ : ℝ → V) (t : ℝ) : radialCap γ (1, t) = 0 := by
  simp [radialCap_def]

/-- Every smooth $1$-periodic loop $\gamma$ in a real normed space $V$ is capped smoothly by
`radialCap γ` as a `TauCeti.IsSmoothCylinder`. -/
theorem isSmoothCylinder_radialCap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {γ : ℝ → V} (hγ : ContDiff ℝ ∞ γ) (hper : γ 1 = γ 0) :
    TauCeti.IsSmoothCylinder 𝓘(ℝ, V) γ (fun _ ↦ 0) (radialCap γ) where
  contMDiff := by
    rw [contMDiff_iff_contDiff]
    exact (contDiff_const.sub contDiff_fst).smul (hγ.comp contDiff_snd)
  apply_zero t := radialCap_zero γ t
  apply_one t _ := radialCap_one γ t
  periodic s _ := by simp [radialCap_def, hper]

/-- Every $C^2$ $1$-periodic loop $\gamma$ in a real normed space $V$ is capped by `radialCap γ`
as a `TauCeti.IsCap`. -/
theorem isCap_radialCap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {γ : ℝ → V} (hγ : ContDiff ℝ 2 γ) (hper : Function.Periodic γ 1) :
    TauCeti.IsCap 𝓘(ℝ, V) (radialCap γ) γ := by
  refine TauCeti.isCap_iff.mpr ⟨0, ?_⟩
  exact {
    contMDiff := by
      rw [contMDiff_iff_contDiff]
      exact (contDiff_const.sub contDiff_fst).smul (hγ.comp contDiff_snd)
    apply_add_one := fun z ↦ by simp [radialCap_def, hper z.2]
    apply_zero := fun t ↦ radialCap_zero γ t
    apply_one := fun t ↦ radialCap_one γ t
  }

/-- **Cotangent contractible action formula:** for any smooth $1$-periodic loop
$\gamma \colon \mathbb{R} \to E \times E^*$ and Hamiltonian $H$, the canonical symplectic
contractible action equals
$\int_0^1 p(t)(q'(t))\,dt - \int_0^1 H_t(\gamma(t))\,dt$. -/
theorem contractibleAction_strongDualCotangent_eq [FiniteDimensional ℝ E]
    (H : ℝ → E × StrongDual ℝ E → ℝ) {γ : ℝ → E × StrongDual ℝ E}
    (hγ : ContDiff ℝ ∞ γ) (hper : γ 1 = γ 0) :
    (TauCeti.strongDualCotangentSymplecticForm (V := E)).constSmooth.contractibleAction H γ =
      (∫ t in (0 : ℝ)..1, (γ t).2 (deriv (Prod.fst ∘ γ) t)) - ∫ t in (0 : ℝ)..1, H t (γ t) := by
  rw [← neg_mextDerivₗ_smoothCotangentLiouvilleForm,
    contractibleAction_neg_mextDerivₗ_eq (smoothCotangentLiouvilleForm E) H
      (isSmoothCylinder_radialCap hγ hper),
    pathIntegral_smoothCotangentLiouvilleForm γ 0 1
      (fun t _ ↦ (hγ.differentiable (by simp)).differentiableAt)]

/-- **Open-interval Poincaré–Cartan Legendre identity:** along any differentiable curve $q$ on
$[a, b]$ whose Legendre lift $\gamma(t) = \mathrm{Leg}_L(q(t), q'(t))$ is differentiable and
satisfies the inverse velocity relation $w(\gamma(t)) = q'(t)$ on $[a, b]$,
$\int_\gamma \theta - \int_a^b H(\gamma(t))\,dt = \int_a^b L(q(t), q'(t))\,dt$,
whenever the Hamiltonian and Lagrangian integrands are interval integrable. -/
theorem poincareCartan_legendre_eq_lagrangianAction
    {L : E × E → ℝ} {w : E × StrongDual ℝ E → E} {q : ℝ → E} {a b : ℝ}
    (hγ_diff : ∀ t ∈ uIcc a b,
      DifferentiableAt ℝ (fun s ↦ TauCeti.linearLegendreMap L (q s, deriv q s)) t)
    (hw : ∀ t ∈ uIcc a b, w (TauCeti.linearLegendreMap L (q t, deriv q t)) = deriv q t)
    (hH_int : IntervalIntegrable
      (fun t ↦ TauCeti.legendreHamiltonian L w (TauCeti.linearLegendreMap L (q t, deriv q t)))
      volume a b)
    (hL_int : IntervalIntegrable (fun t ↦ L (q t, deriv q t)) volume a b) :
    TauCeti.pathIntegral (smoothCotangentLiouvilleForm E).1
        (fun t ↦ TauCeti.linearLegendreMap L (q t, deriv q t)) a b -
      ∫ t in a..b, TauCeti.legendreHamiltonian L w
        (TauCeti.linearLegendreMap L (q t, deriv q t)) =
      TauCeti.lagrangianAction (fun _ ↦ L) q a b := by
  let γ : ℝ → E × StrongDual ℝ E := fun t ↦ TauCeti.linearLegendreMap L (q t, deriv q t)
  have hfst : Prod.fst ∘ γ = q := funext fun t ↦ TauCeti.linearLegendreMap_fst L (q t, deriv q t)
  have hpt : ∀ t ∈ uIcc a b,
      (γ t).2 (deriv q t) - TauCeti.legendreHamiltonian L w (γ t) = L (q t, deriv q t) := by
    intro t ht
    rw [TauCeti.legendreHamiltonian_linearLegendreMap (hw t ht), TauCeti.linearLegendreMap_snd]
    ring
  have hp_int : IntervalIntegrable (fun t ↦ (γ t).2 (deriv q t)) volume a b := by
    have hsum := hL_int.add hH_int
    refine hsum.congr fun t ht ↦ ?_
    have ht' : t ∈ uIcc a b := Ioc_subset_Icc_self ht
    linarith [hpt t ht']
  rw [pathIntegral_smoothCotangentLiouvilleForm γ a b hγ_diff, hfst,
    ← intervalIntegral.integral_sub hp_int hH_int, TauCeti.lagrangianAction_def]
  exact intervalIntegral.integral_congr hpt

/-- **Fenchel–Legendre duality for the contractible Hamiltonian loop action:** on any
finite-dimensional cotangent phase space $E \times E^*$ equipped with
$\omega = \mathrm{strongDualCotangentSymplecticForm.constSmooth}$, for any smooth $1$-periodic
configuration loop $q \colon \mathbb{R} \to E$ whose Legendre lift
$\gamma(t) = (q(t), D_v L(q(t), q'(t)))$ is smooth and satisfies $w(\gamma(t)) = q'(t)$ on
$[0, 1]$, the contractible Hamiltonian action of $H = \mathrm{legendreHamiltonian}\;L\;w$ along
$\gamma$ equals the Lagrangian action $\int_0^1 L(q(t), q'(t))\,dt$. -/
theorem legendreDual_actionFunctional_eq [FiniteDimensional ℝ E]
    {L : E × E → ℝ} {w : E × StrongDual ℝ E → E} {q : ℝ → E}
    (hγ : ContDiff ℝ ∞ (fun t ↦ TauCeti.linearLegendreMap L (q t, deriv q t)))
    (hper : TauCeti.linearLegendreMap L (q 1, deriv q 1) =
      TauCeti.linearLegendreMap L (q 0, deriv q 0))
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, w (TauCeti.linearLegendreMap L (q t, deriv q t)) = deriv q t)
    (hH_int : IntervalIntegrable
      (fun t ↦ TauCeti.legendreHamiltonian L w (TauCeti.linearLegendreMap L (q t, deriv q t)))
      volume 0 1)
    (hL_int : IntervalIntegrable (fun t ↦ L (q t, deriv q t)) volume 0 1) :
    (TauCeti.strongDualCotangentSymplecticForm (V := E)).constSmooth.contractibleAction
        (fun _ ↦ TauCeti.legendreHamiltonian L w)
        (fun t ↦ TauCeti.linearLegendreMap L (q t, deriv q t)) =
      TauCeti.lagrangianAction (fun _ ↦ L) q 0 1 := by
  let γ : ℝ → E × StrongDual ℝ E := fun t ↦ TauCeti.linearLegendreMap L (q t, deriv q t)
  have hdiff : ∀ t ∈ uIcc (0 : ℝ) 1, DifferentiableAt ℝ γ t := fun t _ ↦
    (hγ.differentiable (by simp)).differentiableAt
  rw [← neg_mextDerivₗ_smoothCotangentLiouvilleForm,
    contractibleAction_neg_mextDerivₗ_eq (smoothCotangentLiouvilleForm E)
      (fun _ ↦ TauCeti.legendreHamiltonian L w) (isSmoothCylinder_radialCap hγ hper)]
  exact poincareCartan_legendre_eq_lagrangianAction hdiff
    (fun t ht ↦ hw t (by rwa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht))
    hH_int hL_int

/-- **Euclidean coordinate specialization (`EuclideanLegendre` bridge):** on
$\mathbb{R}^\iota \times (\mathbb{R}^\iota)^*$ (`EuclideanSpace ℝ ι`), the contractible
Hamiltonian action of `legendreHamiltonian L w` along the Legendre lift of a smooth $1$-periodic
curve $q$ equals both `TauCeti.lagrangianAction (fun _ ↦ L) q 0 1` and the explicit coordinate
Legendre integral $\int_0^1 \bigl(\sum_i p_i(t)\,q'_i(t) - H(q(t), p(t))\bigr)\,dt$. -/
theorem euclideanLegendre_actionFunctional_eq {ι : Type*} [Fintype ι]
    {L : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    {w : EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι}
    {q : ℝ → EuclideanSpace ℝ ι}
    (hγ : ContDiff ℝ ∞ (fun t ↦ TauCeti.linearLegendreMap L (q t, deriv q t)))
    (hper : TauCeti.linearLegendreMap L (q 1, deriv q 1) =
      TauCeti.linearLegendreMap L (q 0, deriv q 0))
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, w (TauCeti.linearLegendreMap L (q t, deriv q t)) = deriv q t)
    (hH_int : IntervalIntegrable
      (fun t ↦ TauCeti.legendreHamiltonian L w (TauCeti.linearLegendreMap L (q t, deriv q t)))
      volume 0 1)
    (hL_int : IntervalIntegrable (fun t ↦ L (q t, deriv q t)) volume 0 1) :
    let γ : ℝ → EuclideanSpace ℝ ι × StrongDual ℝ (EuclideanSpace ℝ ι) :=
      fun t ↦ TauCeti.linearLegendreMap L (q t, deriv q t)
    (TauCeti.strongDualCotangentSymplecticForm (V := EuclideanSpace ℝ ι)
      ).constSmooth.contractibleAction (fun _ ↦ TauCeti.legendreHamiltonian L w) γ =
      TauCeti.lagrangianAction (fun _ ↦ L) q 0 1 ∧
      TauCeti.lagrangianAction (fun _ ↦ L) q 0 1 =
        (∫ t in (0 : ℝ)..1,
            ∑ i : ι, (γ t).2 (EuclideanSpace.basisFun ι ℝ i) * (deriv q t).ofLp i) -
          ∫ t in (0 : ℝ)..1,
            ((∑ i : ι, (γ t).2 (EuclideanSpace.basisFun ι ℝ i) * (w (γ t)).ofLp i) -
              L ((γ t).1, w (γ t))) := by
  intro γ
  have hmain := legendreDual_actionFunctional_eq hγ hper hw hH_int hL_int
  refine ⟨hmain, ?_⟩
  rw [← hmain, contractibleAction_strongDualCotangent_eq _ hγ hper]
  have hfst : Prod.fst ∘ γ = q := funext fun t ↦ TauCeti.linearLegendreMap_fst L (q t, deriv q t)
  rw [hfst]
  congr 1
  · refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hbasis : deriv q t =
        ∑ i : ι, (deriv q t).ofLp i • EuclideanSpace.basisFun ι ℝ i := by
      simpa [EuclideanSpace.basisFun_repr] using
        ((EuclideanSpace.basisFun ι ℝ).sum_repr (deriv q t)).symm
    conv_lhs => arg 2; rw [hbasis]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  · refine intervalIntegral.integral_congr fun t _ ↦ ?_
    exact EuclideanSpace.coordinate_legendreHamiltonian_apply L w (γ t).1 (γ t).2

/-- **Kinetic-minus-potential action duality:** on any finite-dimensional real inner product space
$V$, for $L(q, v) = \frac{m}{2}\|v\|^2 - U(q)$ ($m \neq 0$) and dual Hamiltonian
$H(q, p) = \frac{1}{2m}\|p\|^2 + U(q)$, the contractible Hamiltonian loop action along
$\gamma(t) = (q(t), m\langle q'(t), \cdot\rangle)$ equals the Lagrangian action
$\int_0^1 \bigl(\frac{m}{2}\|q'(t)\|^2 - U(q(t))\bigr)\,dt$. -/
theorem kineticMinusPotential_actionFunctional_eq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {m : ℝ} (hm : m ≠ 0) {U : V → ℝ} (hU : Continuous U)
    {q : ℝ → V} (hq : ContDiff ℝ ∞ q) (hq0 : q 1 = q 0) (hdq0 : deriv q 1 = deriv q 0) :
    let L : V × V → ℝ := fun y ↦ m / 2 * ‖y.2‖ ^ 2 - U y.1
    let H : V × StrongDual ℝ V → ℝ := fun z ↦ ‖z.2‖ ^ 2 / (2 * m) + U z.1
    let γ : ℝ → V × StrongDual ℝ V := fun t ↦ (q t, m • innerSL ℝ (deriv q t))
    (TauCeti.strongDualCotangentSymplecticForm (V := V)).constSmooth.contractibleAction
        (fun _ ↦ H) γ =
      TauCeti.lagrangianAction (fun _ ↦ L) q 0 1 := by
  intro L H γ
  let w : V × StrongDual ℝ V → V := fun z ↦ m⁻¹ • (InnerProductSpace.toDual ℝ V).symm z.2
  have hγ_eq : γ = fun t ↦ TauCeti.linearLegendreMap L (q t, deriv q t) := by
    funext t
    exact (TauCeti.linearLegendreMap_kinetic_sub_potential m U (q t, deriv q t)).symm
  have hH_eq : H = TauCeti.legendreHamiltonian L w := by
    funext z
    exact (TauCeti.legendreHamiltonian_kinetic_sub_potential hm U z).symm
  have hγ_smooth : ContDiff ℝ ∞ γ := by
    refine hq.prodMk ?_
    have hdq : ContDiff ℝ ∞ (deriv q) := by simpa using hq.iterate_deriv 1
    have hinner : ContDiff ℝ ∞ (fun v : V ↦ innerSL ℝ v) :=
      (InnerProductSpace.toDual ℝ V).contDiff
    exact (hinner.comp hdq).const_smul m
  have hper : γ 1 = γ 0 := by simp [γ, hq0, hdq0]
  have hw_eq : ∀ t ∈ Icc (0 : ℝ) 1, w (γ t) = deriv q t := fun t _ ↦ by
    simp only [w, γ, map_smul]
    have hsymm : (InnerProductSpace.toDual ℝ V).symm (innerSL ℝ (deriv q t)) = deriv q t :=
      (InnerProductSpace.toDual ℝ V).symm_apply_apply (deriv q t)
    rw [hsymm, smul_smul, inv_mul_cancel₀ hm, one_smul]
  have hcont_q : Continuous q := hq.continuous
  have hcont_dq : Continuous (deriv q) := hq.continuous_deriv (by simp)
  have hcont_H : Continuous (fun t ↦ H (γ t)) :=
    ((hγ_smooth.continuous.snd.norm.pow 2).div_const (2 * m)).add (hU.comp hcont_q)
  have hcont_L : Continuous (fun t ↦ L (q t, deriv q t)) :=
    (continuous_const.mul (hcont_dq.norm.pow 2)).sub (hU.comp hcont_q)
  rw [hH_eq, hγ_eq]
  refine legendreDual_actionFunctional_eq ?_ ?_ ?_ ?_ (hcont_L.intervalIntegrable 0 1)
  · rwa [← hγ_eq]
  · exact (congrFun hγ_eq 1).symm.trans (hper.trans (congrFun hγ_eq 0))
  · intro t ht
    rw [← congrFun hγ_eq t]
    exact hw_eq t ht
  · have hintH := hcont_H.intervalIntegrable (μ := volume) 0 1
    rwa [hH_eq, hγ_eq] at hintH

end CotangentLegendreBridge

/-! ### 3. Action-Angle Orbits, Harmonic Oscillator Characteristics, and Capacity Formulas -/

section ActionAngleCapacityBridge

/-- **Resonant action-angle orbit identity:** along an unperturbed integrable Hamiltonian orbit
$\gamma(t) = (\theta_0 + t\,\nabla h(I_0), I_0)$ (`Dynamics.integrableHamiltonian`), if
$T\,\nabla h(I_0) = 2\pi k$ for an integer vector $k \in \mathbb{Z}^\iota$, then the orbit closes
modulo the $2\pi$-lattice at time $T$, and its canonical Liouville action equals
$2\pi \sum_i k_i (I_0)_i$. -/
theorem actionAngle_resonant_action_eq {ι : Type*} [Fintype ι]
    (h : EuclideanSpace ℝ ι → ℝ) (θ₀ I₀ : EuclideanSpace ℝ ι) (T : ℝ) (k : ι → ℤ)
    (hres : T • gradient h I₀ = Dynamics.twoPiLatticeVec k) :
    let γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
      fun t ↦ (θ₀ + t • gradient h I₀, I₀)
    (∀ t, HasDerivAt γ
        ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
          (Dynamics.integrableHamiltonian h) (γ t)) t) ∧
      γ T = (θ₀ + Dynamics.twoPiLatticeVec k, I₀) ∧
      (∫ _ in (0 : ℝ)..T, ⟪I₀, gradient h I₀⟫_ℝ) =
        2 * Real.pi * ∑ i : ι, (k i : ℝ) * I₀.ofLp i := by
  intro γ
  refine ⟨fun t ↦ Dynamics.hasDerivAt_unperturbedOrbit h θ₀ I₀ t, by simp [γ, hres], ?_⟩
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← inner_smul_right, hres,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Dynamics.twoPiLatticeVec_ofLp, mul_assoc, Finset.mul_sum]

/-- Specialization of `actionAngle_resonant_action_eq` to `Dynamics.kineticHamiltonian`
$h(I) = \frac{1}{2}\|I\|^2$: when $T\,I_0 = 2\pi k$, both the Liouville action and the full
Hamiltonian action $\int_0^T (\langle I_0, \nabla h(I_0)\rangle - h(I_0))\,dt$ evaluate in
closed form. -/
theorem actionAngle_kinetic_resonant_action_eq {ι : Type*} [Fintype ι]
    (I₀ : EuclideanSpace ℝ ι) (T : ℝ) (k : ι → ℤ)
    (hres : T • I₀ = Dynamics.twoPiLatticeVec k) :
    (∫ _ in (0 : ℝ)..T,
        ⟪I₀, gradient (Dynamics.kineticHamiltonian (V := EuclideanSpace ℝ ι)) I₀⟫_ℝ) =
        T * ‖I₀‖ ^ 2 ∧
      (∫ _ in (0 : ℝ)..T,
          (⟪I₀, gradient (Dynamics.kineticHamiltonian (V := EuclideanSpace ℝ ι)) I₀⟫_ℝ -
            Dynamics.kineticHamiltonian I₀)) =
        (T / 2) * ‖I₀‖ ^ 2 ∧
      T * ‖I₀‖ ^ 2 = 2 * Real.pi * ∑ i : ι, (k i : ℝ) * I₀.ofLp i := by
  have hgrad : gradient (Dynamics.kineticHamiltonian (V := EuclideanSpace ℝ ι)) I₀ = I₀ :=
    Dynamics.gradient_kineticHamiltonian I₀
  have hres' : T • gradient (Dynamics.kineticHamiltonian (V := EuclideanSpace ℝ ι)) I₀ =
      Dynamics.twoPiLatticeVec k := by rwa [hgrad]
  have hact :=
    (actionAngle_resonant_action_eq Dynamics.kineticHamiltonian 0 I₀ T k hres').2.2
  have h1 : (∫ _ in (0 : ℝ)..T,
      ⟪I₀, gradient (Dynamics.kineticHamiltonian (V := EuclideanSpace ℝ ι)) I₀⟫_ℝ) =
      T * ‖I₀‖ ^ 2 := by
    rw [hgrad, real_inner_self_eq_norm_sq, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  refine ⟨h1, ?_, h1.symm.trans hact⟩
  rw [hgrad, real_inner_self_eq_norm_sq, Dynamics.kineticHamiltonian_def,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- The isotropic harmonic oscillator Hamiltonian
$H_\alpha(q, p) = \frac{\alpha}{2}(\|q\|^2 + \|p\|^2)$ on $V \times V$. -/
def harmonicOscillatorHamiltonian {V : Type*} [NormedAddCommGroup V]
    (α : ℝ) (z : V × V) : ℝ :=
  (α / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)

/-- Definitional formula for `harmonicOscillatorHamiltonian`. -/
theorem harmonicOscillatorHamiltonian_def {V : Type*} [NormedAddCommGroup V]
    (α : ℝ) (z : V × V) :
    harmonicOscillatorHamiltonian α z = (α / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
  rfl

/-- Evaluation of `harmonicOscillatorHamiltonian` on pairs $(q, p)$. -/
@[simp]
theorem harmonicOscillatorHamiltonian_apply {V : Type*} [NormedAddCommGroup V]
    (α : ℝ) (q p : V) :
    harmonicOscillatorHamiltonian α (q, p) = (α / 2) * (‖q‖ ^ 2 + ‖p‖ ^ 2) := by
  rfl

/-- Fréchet derivative of `harmonicOscillatorHamiltonian`:
$DH_\alpha(q, p)(u, v) = \langle \alpha q, u\rangle + \langle \alpha p, v\rangle$. -/
theorem hasFDerivAt_harmonicOscillatorHamiltonian
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (α : ℝ) (z : V × V) :
    HasFDerivAt (harmonicOscillatorHamiltonian α)
      ((innerSL ℝ (α • z.1)).coprod (innerSL ℝ (α • z.2))) z := by
  have h1 : HasFDerivAt (fun x : V × V ↦ (1 / 2 : ℝ) * ‖x.1‖ ^ 2)
      ((innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ V V)) z :=
    (Dynamics.hasFDerivAt_kineticHamiltonian z.1).comp z
      (ContinuousLinearMap.fst ℝ V V).hasFDerivAt
  have h2 : HasFDerivAt (fun x : V × V ↦ (1 / 2 : ℝ) * ‖x.2‖ ^ 2)
      ((innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ V V)) z :=
    (Dynamics.hasFDerivAt_kineticHamiltonian z.2).comp z
      (ContinuousLinearMap.snd ℝ V V).hasFDerivAt
  have hsum := (h1.add h2).const_mul α
  have hsum' : HasFDerivAt (harmonicOscillatorHamiltonian α)
      (α • ((innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ V V) +
        (innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ V V))) z :=
    hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      simp only [Pi.add_apply, harmonicOscillatorHamiltonian_def]
      ring)
  convert hsum' using 1
  ext <;> simp

/-- Hamiltonian vector field of `harmonicOscillatorHamiltonian` with respect to
`TauCeti.stdSymplecticForm`: $X_{H_\alpha}(q, p) = (\alpha p, -\alpha q)$. -/
@[simp]
theorem stdSymplecticForm_hamiltonianVectorField_harmonicOscillator
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (α : ℝ) (z : V × V) :
    (TauCeti.stdSymplecticForm (V := V)).hamiltonianVectorField
        (harmonicOscillatorHamiltonian α) z = (α • z.2, -(α • z.1)) :=
  TauCeti.stdSymplecticForm_hamiltonianVectorField
    (hasFDerivAt_harmonicOscillatorHamiltonian α z)

/-- The canonical circular closed characteristic
$\gamma(t) = (R\cos(\alpha t)\,e, -R\sin(\alpha t)\,e)$ of the isotropic harmonic oscillator
$H_\alpha$ in the plane spanned by a unit vector $e \in V$. -/
def harmonicOscillatorOrbit {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (α R : ℝ) (e : V) (t : ℝ) : V × V :=
  ((R * Real.cos (α * t)) • e, (-(R * Real.sin (α * t))) • e)

/-- Definitional formula for `harmonicOscillatorOrbit`. -/
theorem harmonicOscillatorOrbit_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (α R : ℝ) (e : V) (t : ℝ) :
    harmonicOscillatorOrbit α R e t =
      ((R * Real.cos (α * t)) • e, (-(R * Real.sin (α * t))) • e) := by
  rfl

/-- `harmonicOscillatorOrbit` solves Hamilton's equations for `harmonicOscillatorHamiltonian`. -/
theorem hasDerivAt_harmonicOscillatorOrbit
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (α R : ℝ) (e : V) (t : ℝ) :
    HasDerivAt (harmonicOscillatorOrbit α R e)
      ((TauCeti.stdSymplecticForm (V := V)).hamiltonianVectorField
        (harmonicOscillatorHamiltonian α) (harmonicOscillatorOrbit α R e t)) t := by
  rw [stdSymplecticForm_hamiltonianVectorField_harmonicOscillator]
  have hcos : HasDerivAt (fun s ↦ R * Real.cos (α * s)) (-(α * (R * Real.sin (α * t)))) t := by
    have h1 : HasDerivAt (fun s ↦ α * s) α t := by
      simpa using (hasDerivAt_id t).const_mul α
    have h2 : HasDerivAt (fun s ↦ Real.cos (α * s)) (-Real.sin (α * t) * α) t :=
      (Real.hasDerivAt_cos (α * t)).comp t h1
    exact (h2.const_mul R).congr_deriv (by ring)
  have hsin : HasDerivAt (fun s ↦ -(R * Real.sin (α * s))) (-(α * (R * Real.cos (α * t)))) t := by
    have h1 : HasDerivAt (fun s ↦ α * s) α t := by
      simpa using (hasDerivAt_id t).const_mul α
    have h2 : HasDerivAt (fun s ↦ Real.sin (α * s)) (Real.cos (α * t) * α) t :=
      (Real.hasDerivAt_sin (α * t)).comp t h1
    exact ((h2.const_mul R).neg).congr_deriv (by ring)
  have hfst := hcos.smul_const e
  have hsnd := hsin.smul_const e
  exact (HasDerivAt.prodMk hfst hsnd).congr_deriv (by
    ext <;> simp [harmonicOscillatorOrbit_def, smul_smul, neg_smul])

/-- `harmonicOscillatorOrbit` is periodic of period $T = 2\pi / \alpha$ for every
$\alpha \neq 0$. -/
theorem harmonicOscillatorOrbit_periodic
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {α : ℝ} (hα : α ≠ 0) (R : ℝ) (e : V) :
    Function.Periodic (harmonicOscillatorOrbit α R e) (2 * Real.pi / α) := by
  intro t
  have harg : α * (t + 2 * Real.pi / α) = α * t + 2 * Real.pi := by
    field_simp [hα]
  simp only [harmonicOscillatorOrbit_def, harg, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- For a unit vector $\|e\| = 1$, `harmonicOscillatorOrbit` lies on the sphere
$\|q(t)\|^2 + \|p(t)\|^2 = R^2$ of constant energy $\frac{\alpha}{2} R^2$. -/
theorem harmonicOscillatorOrbit_norm_sq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (α R : ℝ) {e : V} (he : ‖e‖ = 1) (t : ℝ) :
    ‖(harmonicOscillatorOrbit α R e t).1‖ ^ 2 + ‖(harmonicOscillatorOrbit α R e t).2‖ ^ 2 =
      R ^ 2 := by
  simp only [harmonicOscillatorOrbit_def, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  have htrig : Real.cos (α * t) ^ 2 + Real.sin (α * t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (α * t)
  nlinarith

/-- **Symplectic cap area of the harmonic oscillator closed characteristic:** reparametrizing
`harmonicOscillatorOrbit α R e` ($\alpha > 0$, $\|e\| = 1$) to unit period
$\gamma_1(s) = \gamma((2\pi/\alpha)\,s)$ produces a smooth $1$-periodic loop whose symplectic
cap area under `TauCeti.stdSymplecticForm.constSmooth` is exactly $\pi R^2$. -/
theorem capArea_harmonicOscillatorOrbit
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {α : ℝ} (hα : 0 < α) (R : ℝ) {e : V} (he : ‖e‖ = 1) :
    let γ₁ : ℝ → V × V := fun s ↦ harmonicOscillatorOrbit α R e ((2 * Real.pi / α) * s)
    TauCeti.capArea (TauCeti.stdSymplecticForm (V := V)).constSmooth.1 γ₁ = Real.pi * R ^ 2 := by
  intro γ₁
  have hγ₁_eq : γ₁ = fun s ↦
      ((R * Real.cos (2 * Real.pi * s)) • e, (-(R * Real.sin (2 * Real.pi * s))) • e) := by
    funext s
    have harg : α * (2 * Real.pi / α * s) = 2 * Real.pi * s := by field_simp [hα.ne']
    simp only [γ₁, harmonicOscillatorOrbit_def, harg]
  have hsmooth : ContDiff ℝ 2 γ₁ := by
    rw [hγ₁_eq]
    refine ContDiff.prodMk ?_ ?_
    · exact (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).smul
        contDiff_const
    · exact ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).neg
        ).smul contDiff_const
  have hper : Function.Periodic γ₁ 1 := by
    intro s
    have h1 : 2 * Real.pi / α * (s + 1) = 2 * Real.pi / α * s + 2 * Real.pi / α := by ring
    simpa [γ₁, h1] using harmonicOscillatorOrbit_periodic hα.ne' R e (2 * Real.pi / α * s)
  have hcap : TauCeti.IsCap 𝓘(ℝ, V × V) (radialCap γ₁) γ₁ := isCap_radialCap hsmooth hper
  rw [← TauCeti.SymplecticForm.mextDeriv_radialPrimitive,
    TauCeti.capArea_mextDeriv
      ((TauCeti.stdSymplecticForm (V := V)).radialPrimitive.isSmoothForm.of_le (by simp)) hcap,
    TauCeti.pathIntegral_def]
  have hderiv : ∀ s : ℝ, HasDerivAt γ₁
      ((-(2 * Real.pi * R * Real.sin (2 * Real.pi * s))) • e,
       (-(2 * Real.pi * R * Real.cos (2 * Real.pi * s))) • e) s := by
    intro s
    rw [hγ₁_eq]
    have h1 : HasDerivAt (fun u ↦ 2 * Real.pi * u) (2 * Real.pi) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
    have h2c : HasDerivAt (fun u ↦ Real.cos (2 * Real.pi * u))
        (-Real.sin (2 * Real.pi * s) * (2 * Real.pi)) s :=
      (Real.hasDerivAt_cos (2 * Real.pi * s)).comp s h1
    have hc : HasDerivAt (fun u ↦ R * Real.cos (2 * Real.pi * u))
        (-(2 * Real.pi * R * Real.sin (2 * Real.pi * s))) s :=
      (h2c.const_mul R).congr_deriv (by ring)
    have h2s : HasDerivAt (fun u ↦ Real.sin (2 * Real.pi * u))
        (Real.cos (2 * Real.pi * s) * (2 * Real.pi)) s :=
      (Real.hasDerivAt_sin (2 * Real.pi * s)).comp s h1
    have hs : HasDerivAt (fun u ↦ -(R * Real.sin (2 * Real.pi * u)))
        (-(2 * Real.pi * R * Real.cos (2 * Real.pi * s))) s :=
      ((h2s.const_mul R).neg).congr_deriv (by ring)
    exact HasDerivAt.prodMk (hc.smul_const e) (hs.smul_const e)
  have heval : ∀ s ∈ uIcc (0 : ℝ) 1,
      (TauCeti.stdSymplecticForm (V := V)).radialPrimitive.1 (γ₁ s)
          (fun _ ↦ TauCeti.Manifold.curveVelocity 𝓘(ℝ, V × V) γ₁ s) =
        -(Real.pi * R ^ 2) := by
    intro s _
    have hfun : (fun _ : Fin 1 ↦ TauCeti.Manifold.curveVelocity 𝓘(ℝ, V × V) γ₁ s) =
        ![TauCeti.Manifold.curveVelocity 𝓘(ℝ, V × V) γ₁ s] := by
      funext i; fin_cases i; rfl
    rw [hfun, TauCeti.SymplecticForm.radialPrimitive_apply,
      TauCeti.Manifold.curveVelocity_eq_deriv, (hderiv s).deriv, hγ₁_eq,
      TauCeti.stdSymplecticForm_apply]
    simp only [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow,
      mul_one, conj_trivial]
    have htrig : Real.cos (2 * Real.pi * s) ^ 2 + Real.sin (2 * Real.pi * s) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (2 * Real.pi * s)
    linear_combination -(Real.pi * R ^ 2) * htrig
  rw [intervalIntegral.integral_congr heval]
  simp [intervalIntegral.integral_const]

/-- **Action-angle period and symplectic capacity formula:** on $\mathbb{R}^{2n}$ ($n \ge 1$) with
`TauCeti.stdSymplecticForm`, for every radius $R > 0$, every frequency $\alpha > 0$, and every
normalized symplectic capacity $c \colon \mathrm{SymplecticCapacity}\;n$:
1. the unit-speed harmonic oscillator closed characteristic $\gamma_1$ of period $T = 2\pi/\alpha$
   lies on the boundary sphere $\|q\|^2 + \|p\|^2 = R^2$ of $B^{2n}(R)$,
2. its symplectic cap area equals $\pi R^2$,
3. the capacity of both the ball $B^{2n}(R)$ and the cylinder $Z^{2n}(R)$ equals this exact
   symplectic action:
   $c(B^{2n}(R)) = c(Z^{2n}(R)) = \mathrm{ENNReal.ofReal}(\mathrm{capArea}(\gamma_1)) =
    \mathrm{ENNReal.ofReal}(\pi R^2)$, and
4. for any $r > 0$, a symplectic embedding $B^{2n}(r) \hookrightarrow Z^{2n}(R)$ implies the
   action-capacity bound $\pi r^2 \le \pi R^2$ ($r \le R$). -/
theorem actionAngle_period_capacity_formula {n : ℕ} [NeZero n]
    (c : TauCeti.SymplecticCapacity n) (hc : c.IsNormalized)
    {α R : ℝ} (hα : 0 < α) (hR : 0 < R) :
    let e₀ : EuclideanSpace ℝ (Fin n) :=
      EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ 1
    let γ : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
      harmonicOscillatorOrbit α R e₀
    let γ₁ : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
      fun s ↦ γ ((2 * Real.pi / α) * s)
    (∀ t, HasDerivAt γ
        ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).hamiltonianVectorField
          (harmonicOscillatorHamiltonian α) (γ t)) t) ∧
      (∀ t, ‖(γ t).1‖ ^ 2 + ‖(γ t).2‖ ^ 2 = R ^ 2) ∧
      (Function.Periodic γ (2 * Real.pi / α)) ∧
      (TauCeti.capArea (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth.1
        γ₁ = Real.pi * R ^ 2) ∧
      (c (TauCeti.symplecticBall n R) =
        ENNReal.ofReal
          (TauCeti.capArea
            (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth.1 γ₁)) ∧
      (c (TauCeti.symplecticCylinder n R) = c (TauCeti.symplecticBall n R)) ∧
      (∀ {r : ℝ}, 0 < r →
        (∃ f, (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn
          (TauCeti.symplecticBall n r) (TauCeti.symplecticCylinder n R) f) →
        Real.pi * r ^ 2 ≤ Real.pi * R ^ 2) := by
  intro e₀ γ γ₁
  have he₀ : ‖e₀‖ = 1 := by
    simp [e₀]
  have harea : TauCeti.capArea
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth.1 γ₁ =
      Real.pi * R ^ 2 :=
    capArea_harmonicOscillatorOrbit hα R he₀
  refine ⟨fun t ↦ hasDerivAt_harmonicOscillatorOrbit α R e₀ t,
    fun t ↦ harmonicOscillatorOrbit_norm_sq α R he₀ t,
    harmonicOscillatorOrbit_periodic hα.ne' R e₀,
    harea, ?_, ?_, ?_⟩
  · rw [harea, hc.apply_symplecticBall hR]
  · rw [hc.apply_symplecticCylinder hR, hc.apply_symplecticBall hR]
  · intro r hr ⟨f, hf⟩
    have hle := Symplectic.CapacityInterop.symplecticNonSqueezing_from_normalizedCapacity
      c hc hr hR hf
    have hsq : r ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith) hle
    exact mul_le_mul_of_nonneg_left hsq Real.pi_pos.le

end ActionAngleCapacityBridge

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete witness for `legendreDual_actionFunctional_eq` on $E = \mathbb{R}$: for the unit-mass
free particle $L(q, v) = \frac{1}{2}v^2$ ($U = 0$) along the smooth $1$-periodic oscillation
$q(t) = \cos(2\pi t)$, both the contractible Hamiltonian action on $\mathbb{R} \times \mathbb{R}^*$
and the Lagrangian action evaluate to $\pi^2$. -/
theorem freeOscillation_legendreAction_witness :
    let L : ℝ × ℝ → ℝ := fun y ↦ (1 : ℝ) / 2 * ‖y.2‖ ^ 2 - (0 : ℝ)
    let H : ℝ × StrongDual ℝ ℝ → ℝ := fun z ↦ ‖z.2‖ ^ 2 / (2 * (1 : ℝ)) + (0 : ℝ)
    let q : ℝ → ℝ := fun t ↦ Real.cos (2 * Real.pi * t)
    let γ : ℝ → ℝ × StrongDual ℝ ℝ := fun t ↦ (q t, (1 : ℝ) • innerSL ℝ (deriv q t))
    (TauCeti.strongDualCotangentSymplecticForm (V := ℝ)).constSmooth.contractibleAction
        (fun _ ↦ H) γ = TauCeti.lagrangianAction (fun _ ↦ L) q 0 1 ∧
      TauCeti.lagrangianAction (fun _ ↦ L) q 0 1 = Real.pi ^ 2 := by
  intro L H q γ
  have hq : ContDiff ℝ ∞ q := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hderiv : ∀ t : ℝ, HasDerivAt q (-(2 * Real.pi * Real.sin (2 * Real.pi * t))) t := by
    intro t
    have h1 : HasDerivAt (fun s ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have h2 : HasDerivAt q (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t :=
      (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t h1
    exact h2.congr_deriv (by ring)
  have hq0 : q 1 = q 0 := by simp [q]
  have hdq0 : deriv q 1 = deriv q 0 := by
    rw [(hderiv 1).deriv, (hderiv 0).deriv]
    simp
  have hdual : (TauCeti.strongDualCotangentSymplecticForm (V := ℝ)).constSmooth.contractibleAction
      (fun _ ↦ H) γ = TauCeti.lagrangianAction (fun _ ↦ L) q 0 1 :=
    kineticMinusPotential_actionFunctional_eq one_ne_zero continuous_const hq hq0 hdq0
  refine ⟨hdual, ?_⟩
  rw [TauCeti.lagrangianAction_def]
  have heq : ∀ t ∈ uIcc (0 : ℝ) 1,
      L (q t, deriv q t) = Real.pi ^ 2 * (1 - Real.cos (4 * Real.pi * t)) := by
    intro t _
    simp only [L, (hderiv t).deriv, Real.norm_eq_abs, sq_abs, sub_zero]
    have hcos : Real.cos (4 * Real.pi * t) = 1 - 2 * Real.sin (2 * Real.pi * t) ^ 2 := by
      have harg : 4 * Real.pi * t = 2 * (2 * Real.pi * t) := by ring
      rw [harg, Real.cos_two_mul']
      nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * t)]
    nlinarith
  rw [intervalIntegral.integral_congr heq]
  have hprim : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ Real.pi ^ 2 * s - (Real.pi / 4) * Real.sin (4 * Real.pi * s))
        (Real.pi ^ 2 * (1 - Real.cos (4 * Real.pi * t))) t := by
    intro t _
    have h1 : HasDerivAt (fun s ↦ Real.pi ^ 2 * s) (Real.pi ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.pi ^ 2)
    have h2 : HasDerivAt (fun s ↦ 4 * Real.pi * s) (4 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (4 * Real.pi)
    have h3 : HasDerivAt (fun s ↦ (Real.pi / 4) * Real.sin (4 * Real.pi * s))
        ((Real.pi / 4) * (Real.cos (4 * Real.pi * t) * (4 * Real.pi))) t :=
      ((Real.hasDerivAt_sin (4 * Real.pi * t)).comp t h2).const_mul (Real.pi / 4)
    exact (h1.sub h3).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun t ↦ Real.pi ^ 2 * (1 - Real.cos (4 * Real.pi * t)))
      volume 0 1 :=
    (continuous_const.mul (continuous_const.sub
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint]
  have h4 : Real.sin (4 * Real.pi) = 0 := by
    have harg : (4 : ℝ) * Real.pi = (4 : ℤ) * Real.pi := by norm_num
    rw [harg, Real.sin_int_mul_pi]
  simp [h4]

/-- Concrete witness for `actionAngle_period_capacity_formula` in dimension $2n = 4$ ($n = 2$):
for the unit-frequency harmonic oscillator ($\alpha = 1$) on $\partial B^4(3)$, the minimal closed
characteristic has period $2\pi$ and symplectic cap area $9\pi$, matching
`hoferZehnderSymplecticCapacity 2 (symplecticBall 2 3) = ENNReal.ofReal (9 * π)`. -/
theorem harmonicOscillator_capacity_dim4_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let γ₁ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      fun s ↦ harmonicOscillatorOrbit 1 3 e₀ ((2 * Real.pi / 1) * s)
    TauCeti.capArea (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).constSmooth.1 γ₁ =
        9 * Real.pi ∧
      TauCeti.hoferZehnderSymplecticCapacity 2 (TauCeti.symplecticBall 2 3) =
        ENNReal.ofReal (9 * Real.pi) := by
  intro e₀ γ₁
  have h := actionAngle_period_capacity_formula
    (TauCeti.hoferZehnderSymplecticCapacity 2)
    (TauCeti.isNormalized_hoferZehnderSymplecticCapacity 2)
    (α := 1) (R := 3) zero_lt_one (by norm_num)
  have harea : TauCeti.capArea
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).constSmooth.1 γ₁ =
      9 * Real.pi := by
    have h1 : TauCeti.capArea
        (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).constSmooth.1 γ₁ =
        Real.pi * (3 : ℝ) ^ 2 := h.2.2.2.1
    linarith
  refine ⟨harea, ?_⟩
  rw [h.2.2.2.2.1]
  exact congrArg ENNReal.ofReal harea

end Witnesses

end Dynamics.Hamiltonian.SymplecticInterop
