/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.Submodule
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ostrogradsky Mechanics, Pons Reduction, Dirac Constraints, and Euler–Poincaré Variations

Develops four general foundations of higher-derivative and constrained analytical mechanics under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Nondegenerate second-order Ostrogradsky formalism on real normed spaces**: Ostrogradsky
   highest-order momentum `ostrogradskyP2`, Legendre-transformed Ostrogradsky Hamiltonian
   `secondOrderOstrogradskyHamiltonian` on `E × E × StrongDual ℝ E × StrongDual ℝ E`, exact
   cancellation of the acceleration-inversion derivative in
   `hasDerivAt_secondOrderOstrogradskyHamiltonian`, implication from Ostrogradsky's canonical
   momentum equations to the fourth-order Euler–Lagrange relation, and linear-momentum
   unboundedness below (Ostrogradsky instability).
2. **Pons Lagrange-multiplier reduction of singular second-order Lagrangians**: first-order
   extended Lagrangian `ponsExtendedLagrangian`, primary momentum constraint evaluations, frozen
   canonical Hamiltonian decomposition `ponsCanonicalHamiltonian`, and a fourth-order
   Euler–Lagrange characterization for first-order constrained dual curves.
3. **Dirac first-class constraint Lie subalgebra**: for any Lie algebra `P` over a commutative ring
   `R` and any constraint submodule `C ≤ P`, observables preserving `C` under the bracket
   (`IsDiracFirstClass C`) form a `LieSubalgebra R P` (`diracFirstClassSubalgebra C`) by the
   Jacobi identity.
4. **Euler–Poincaré variational integration-by-parts identities**: on any real Lie algebra `𝔤`
   with dual `Module.Dual ℝ 𝔤` (and on any real normed space `E` with `StrongDual ℝ E`), for
   endpoint-vanishing variations `δ_η ξ = η' + ⁅η, ξ⁆` on `[a, b]` (`η a = η b = 0`),
   `∫_a^b μ(t)(η'(t) + ⁅η(t), ξ(t)⁆) dt = ∫_a^b ((⁅ξ(t), μ(t)⁆ - μ'(t))(η(t))) dt`.

## Main definitions

* `Dynamics.lagrangianFDerivQ`, `Dynamics.lagrangianFDerivV`, `Dynamics.ostrogradskyP2`: partial
  Fréchet derivatives of a second-order Lagrangian `L : E × E × E → ℝ`.
* `Dynamics.secondOrderOstrogradskyHamiltonian`: Legendre-transformed Ostrogradsky Hamiltonian.
* `Dynamics.ponsExtendedLagrangian`, `Dynamics.ponsCanonicalHamiltonian`: Pons extended
  first-order Lagrangian and frozen canonical Hamiltonian.
* `Dynamics.IsDiracFirstClass`, `Dynamics.diracFirstClassSubalgebra`: Dirac first-class predicate
  and its Lie subalgebra structure.

## Main results

* `Dynamics.hasDerivAt_secondOrderOstrogradskyHamiltonian`,
  `Dynamics.secondOrderOstrogradsky_hamilton_implies_eulerLagrange`,
  `Dynamics.secondOrderOstrogradskyHamiltonian_unbounded_below`: acceleration-derivative
  cancellation, canonical-to-fourth-order Euler–Lagrange implication, and Ostrogradsky
  unboundedness below.
* `Dynamics.fderiv_ponsExtendedLagrangian_v1`, `Dynamics.fderiv_ponsExtendedLagrangian_v2`,
  `Dynamics.pons_eulerLagrange_iff_fourthOrder`: primary constraint identities and fourth-order
  Euler–Lagrange characterization for Pons first-order dual curves.
* `Dynamics.mem_diracFirstClassSubalgebra_iff`: membership characterization for the first-class
  constraint Lie subalgebra.
* `Dynamics.eulerPoincare_variation_integral`,
  `Dynamics.eulerPoincare_variation_integral_strongDual`: Euler–Poincaré variational
  integration-by-parts identities.

## Implementation notes

The Euler–Poincaré integration-by-parts identity is provided both abstractly on `Module.Dual ℝ 𝔤`
given the scalar Leibniz pairing hypothesis and on `StrongDual ℝ E` where `HasDerivAt.clm_apply`
discharges the pairing derivative directly. All declarations are proven under standard Lean axioms.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, Graduate Texts in Mathematics,
  Springer, 1989. DOI: `10.1007/978-1-4757-2063-1`.
* P. A. M. Dirac, *Generalized Hamiltonian Dynamics*, Canad. J. Math. **2** (1950), 129–148.
  DOI: `10.4153/cjm-1950-012-1`.
* D. D. Holm, J. E. Marsden, and T. S. Ratiu, *The Euler–Poincaré Equations and Semidirect
  Products with Applications to Continuum Theories*, Adv. Math. **137** (1998), 1–81.
  DOI: `10.1006/aima.1998.1721`.
* J. M. Lee, *Introduction to Smooth Manifolds*, Graduate Texts in Mathematics, Springer, 2012.
  DOI: `10.1007/978-1-4419-9982-5`.
* J. M. Pons, *Ostrogradski's theorem for higher-order singular Lagrangians*, Lett. Math. Phys.
  **17** (1989), 181–189. DOI: `10.1007/bf00401583`.
* R. Woodard, *Ostrogradsky's theorem on Hamiltonian instability*, Scholarpedia **10** (2015),
  32243. DOI: `10.4249/scholarpedia.32243`.

## Tags

Ostrogradsky instability, Pons reduction, Dirac first-class constraints, Euler–Poincaré equation,
higher-derivative mechanics
-/

public section

open ContinuousLinearMap Filter MeasureTheory
open scoped Topology

namespace Dynamics

/-! ### 1. Nondegenerate Second-Order Ostrogradsky Formalism -/

section Ostrogradsky

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Partial Fréchet derivative $\partial_q L(q, v, a) \in E^*$ of a second-order Lagrangian
`L : E × E × E → ℝ` with respect to position `q`. -/
noncomputable def lagrangianFDerivQ (L : E × E × E → ℝ) (q v a : E) : StrongDual ℝ E :=
  fderiv ℝ (fun x ↦ L (x, v, a)) q

/-- Partial Fréchet derivative $\partial_v L(q, v, a) \in E^*$ of a second-order Lagrangian
`L : E × E × E → ℝ` with respect to velocity `v`. -/
noncomputable def lagrangianFDerivV (L : E × E × E → ℝ) (q v a : E) : StrongDual ℝ E :=
  fderiv ℝ (fun u ↦ L (q, u, a)) v

/-- Highest-order Ostrogradsky conjugate momentum $P_2(q, v, a) = \partial_a L(q, v, a) \in E^*$. -/
noncomputable def ostrogradskyP2 (L : E × E × E → ℝ) (q v a : E) : StrongDual ℝ E :=
  fderiv ℝ (fun w ↦ L (q, v, w)) a

/-- Unfolding identity for `lagrangianFDerivQ`. -/
theorem lagrangianFDerivQ_def (L : E × E × E → ℝ) (q v a : E) :
    lagrangianFDerivQ L q v a = fderiv ℝ (fun x ↦ L (x, v, a)) q := by rfl

/-- Unfolding identity for `lagrangianFDerivV`. -/
theorem lagrangianFDerivV_def (L : E × E × E → ℝ) (q v a : E) :
    lagrangianFDerivV L q v a = fderiv ℝ (fun u ↦ L (q, u, a)) v := by rfl

/-- Unfolding identity for `ostrogradskyP2`. -/
theorem ostrogradskyP2_def (L : E × E × E → ℝ) (q v a : E) :
    ostrogradskyP2 L q v a = fderiv ℝ (fun w ↦ L (q, v, w)) a := by rfl

/-- The **Ostrogradsky Hamiltonian** on `E × E × StrongDual ℝ E × StrongDual ℝ E` associated to a
second-order Lagrangian `L` and an acceleration-inversion map
`acc : E × E × StrongDual ℝ E → E`:
`H(Q₁, Q₂, P₁, P₂) = P₁(Q₂) + P₂(acc(Q₁, Q₂, P₂)) - L(Q₁, Q₂, acc(Q₁, Q₂, P₂))`. -/
def secondOrderOstrogradskyHamiltonian (L : E × E × E → ℝ)
    (acc : E × E × StrongDual ℝ E → E)
    (z : E × E × StrongDual ℝ E × StrongDual ℝ E) : ℝ :=
  z.2.2.1 z.2.1 + z.2.2.2 (acc (z.1, z.2.1, z.2.2.2)) -
    L (z.1, z.2.1, acc (z.1, z.2.1, z.2.2.2))

/-- Unfolding identity for `secondOrderOstrogradskyHamiltonian` on unpacked phase coordinates. -/
theorem secondOrderOstrogradskyHamiltonian_def (L : E × E × E → ℝ)
    (acc : E × E × StrongDual ℝ E → E)
    (q₁ q₂ : E) (p₁ p₂ : StrongDual ℝ E) :
    secondOrderOstrogradskyHamiltonian L acc (q₁, q₂, p₁, p₂) =
      p₁ q₂ + p₂ (acc (q₁, q₂, p₂)) - L (q₁, q₂, acc (q₁, q₂, p₂)) := by rfl

/-- Simp evaluation rule for `secondOrderOstrogradskyHamiltonian` on unpacked phase coordinates. -/
@[simp, grind =]
theorem secondOrderOstrogradskyHamiltonian_apply (L : E × E × E → ℝ)
    (acc : E × E × StrongDual ℝ E → E)
    (q₁ q₂ : E) (p₁ p₂ : StrongDual ℝ E) :
    secondOrderOstrogradskyHamiltonian L acc (q₁, q₂, p₁, p₂) =
      p₁ q₂ + p₂ (acc (q₁, q₂, p₂)) - L (q₁, q₂, acc (q₁, q₂, p₂)) := by rfl

/-- **Cancellation of the acceleration-inversion derivative along Ostrogradsky phase curves**.
Along any differentiable phase-space curve `(q₁, q₂, p₁, p₂)` where `a(s) = acc(q₁ s, q₂ s, p₂ s)`
has derivative `a'` at `t` and `L` has total derivative `dq(q₁') + dv(q₂') + p₂(t)(a')` at `t`
(incorporating the Legendre condition $\partial_a L = p_2$), the derivative `a'` cancels out of
`d/dt H(q₁, q₂, p₁, p₂)`, leaving `p₁'(q₂) + (p₁ - dv)(q₂') + p₂'(a) - dq(q₁')`. -/
theorem hasDerivAt_secondOrderOstrogradskyHamiltonian
    {L : E × E × E → ℝ} {acc : E × E × StrongDual ℝ E → E}
    {q₁ q₂ : ℝ → E} {p₁ p₂ : ℝ → StrongDual ℝ E}
    {q₁' q₂' a' : E} {p₁' p₂' dq dv : StrongDual ℝ E} {t : ℝ}
    (_hq₁ : HasDerivAt q₁ q₁' t) (hq₂ : HasDerivAt q₂ q₂' t)
    (hp₁ : HasDerivAt p₁ p₁' t) (hp₂ : HasDerivAt p₂ p₂' t)
    (hacc : HasDerivAt (fun s ↦ acc (q₁ s, q₂ s, p₂ s)) a' t)
    (hL : HasDerivAt (fun s ↦ L (q₁ s, q₂ s, acc (q₁ s, q₂ s, p₂ s)))
      (dq q₁' + dv q₂' + p₂ t a') t) :
    HasDerivAt (fun s ↦ secondOrderOstrogradskyHamiltonian L acc (q₁ s, q₂ s, p₁ s, p₂ s))
      (p₁' (q₂ t) + (p₁ t - dv) q₂' + p₂' (acc (q₁ t, q₂ t, p₂ t)) - dq q₁') t := by
  have h1 := hp₁.clm_apply hq₂
  have h2 := hp₂.clm_apply hacc
  refine ((h1.add h2).sub hL).congr_deriv ?_
  change p₁' (q₂ t) + p₁ t q₂' + (p₂' (acc (q₁ t, q₂ t, p₂ t)) + p₂ t a') -
      (dq q₁' + dv q₂' + p₂ t a') =
    p₁' (q₂ t) + (p₁ t - dv) q₂' + p₂' (acc (q₁ t, q₂ t, p₂ t)) - dq q₁'
  simp only [sub_apply]
  ring

/-- **From Ostrogradsky's canonical momentum equations to the fourth-order Euler–Lagrange
relation**. For abstract dual curves `P₁, P₂, dLq, dLv : ℝ → StrongDual ℝ E` (modeling the
Ostrogradsky momenta and partial derivatives `∂_q L`, `∂_v L` along a trajectory), if
`deriv P₂ s = -P₁ s + dLv s` for all `s`, `P₁` has derivative `P₁' = dLq t` at `t`, `dLv` has
derivative `dLv'` at `t`, and `deriv P₂` has derivative `P₂''` at `t`, then
`P₁ t = dLv t - deriv P₂ t` and `dLq t - dLv' + P₂'' = 0`. -/
theorem secondOrderOstrogradsky_hamilton_implies_eulerLagrange
    {P₁ P₂ dLq dLv : ℝ → StrongDual ℝ E} {P₁' P₂'' dLv' : StrongDual ℝ E} {t : ℝ}
    (hp₁ : HasDerivAt P₁ P₁' t)
    (hdLv : HasDerivAt dLv dLv' t)
    (hP₂_deriv_fun : ∀ s, deriv P₂ s = -P₁ s + dLv s)
    (hP₂''_deriv : HasDerivAt (deriv P₂) P₂'' t)
    (hP₁'_eq : P₁' = dLq t) :
    P₁ t = dLv t - deriv P₂ t ∧ dLq t - dLv' + P₂'' = 0 := by
  have hP₁_fun : P₁ = fun s ↦ dLv s - deriv P₂ s := funext fun s ↦
    eq_sub_iff_add_eq.mpr (by rw [hP₂_deriv_fun s]; abel)
  have huniq : P₁' = dLv' - P₂'' := hp₁.unique (hP₁_fun ▸ hdLv.sub hP₂''_deriv)
  refine ⟨congrFun hP₁_fun t, ?_⟩
  rw [← hP₁'_eq, huniq]
  abel

/-- **Ostrogradsky linear-momentum instability (unboundedness below)**: on any normed space `E`,
at any state `(q₁, q₂, p₂)` admitting a separating functional `α : StrongDual ℝ E` with
`α q₂ ≠ 0` (which exists whenever `q₂ ≠ 0` by Hahn–Banach),
`secondOrderOstrogradskyHamiltonian L acc (q₁, q₂, p₁, p₂)` is unbounded below as `p₁` varies,
regardless of `L` and `acc`. -/
theorem secondOrderOstrogradskyHamiltonian_unbounded_below
    (L : E × E × E → ℝ) (acc : E × E × StrongDual ℝ E → E)
    (q₁ q₂ : E) (p₂ : StrongDual ℝ E) {α : StrongDual ℝ E} (hα : α q₂ ≠ 0) (M : ℝ) :
    ∃ p₁ : StrongDual ℝ E, secondOrderOstrogradskyHamiltonian L acc (q₁, q₂, p₁, p₂) < M := by
  let base : ℝ := p₂ (acc (q₁, q₂, p₂)) - L (q₁, q₂, acc (q₁, q₂, p₂))
  let c : ℝ := (M - 1 - base) / α q₂
  refine ⟨c • α, ?_⟩
  rw [secondOrderOstrogradskyHamiltonian_apply, smul_apply, smul_eq_mul]
  have hmul : c * α q₂ = M - 1 - base := div_mul_cancel₀ (M - 1 - base) hα
  linarith

end Ostrogradsky

/-! ### 2. Pons First-Order Reduction for Singular Second-Order Lagrangians -/

section PonsReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pons first-order extended Lagrangian
`L_T(q₁, q₂, v₁, v₂, λ) = L(q₁, q₂, v₂) + λ(v₁ - q₂)` enforcing the velocity kinematic constraint
`v₁ = q₂` via a dual Lagrange multiplier `λ : StrongDual ℝ E`. -/
def ponsExtendedLagrangian (L : E × E × E → ℝ) (q₁ q₂ v₁ v₂ : E) (lam : StrongDual ℝ E) : ℝ :=
  L (q₁, q₂, v₂) + lam (v₁ - q₂)

/-- Unfolding identity for `ponsExtendedLagrangian`. -/
theorem ponsExtendedLagrangian_def (L : E × E × E → ℝ) (q₁ q₂ v₁ v₂ : E)
    (lam : StrongDual ℝ E) :
    ponsExtendedLagrangian L q₁ q₂ v₁ v₂ lam = L (q₁, q₂, v₂) + lam (v₁ - q₂) := by rfl

/-- Primary momentum identity $\partial_{v_1} L_T = \lambda$ for `ponsExtendedLagrangian`. -/
theorem fderiv_ponsExtendedLagrangian_v1 (L : E × E × E → ℝ) (q₁ q₂ v₁ v₂ : E)
    (lam : StrongDual ℝ E) :
    fderiv ℝ (fun u₁ ↦ ponsExtendedLagrangian L q₁ q₂ u₁ v₂ lam) v₁ = lam := by
  have hlam : HasFDerivAt (fun u₁ : E ↦ lam (u₁ - q₂)) lam v₁ := by
    have hfun : (fun u₁ : E ↦ lam (u₁ - q₂)) = fun u₁ : E ↦ lam u₁ - lam q₂ :=
      funext fun u₁ ↦ map_sub lam u₁ q₂
    rw [hfun]
    exact lam.hasFDerivAt.sub_const (lam q₂)
  exact (hlam.const_add (L (q₁, q₂, v₂))).fderiv

/-- Primary momentum identity $\partial_{v_2} L_T = P_2(q_1, q_2, v_2)$ when `u₂ ↦ L(q₁, q₂, u₂)`
is differentiable at `v₂`. -/
theorem fderiv_ponsExtendedLagrangian_v2 {L : E × E × E → ℝ} {q₁ q₂ v₁ v₂ : E}
    (lam : StrongDual ℝ E) (hL : DifferentiableAt ℝ (fun u₂ ↦ L (q₁, q₂, u₂)) v₂) :
    fderiv ℝ (fun u₂ ↦ ponsExtendedLagrangian L q₁ q₂ v₁ u₂ lam) v₂ =
      ostrogradskyP2 L q₁ q₂ v₂ :=
  (hL.hasFDerivAt.add_const (lam (v₁ - q₂))).fderiv

/-- Canonical Hamiltonian `H_c = P₁(q₂) + H₂` of the Pons first-order singular reduction, where
`H₂ = P₂(v₂) - L(q₁, q₂, v₂)` is the frozen-`q₁` sub-energy. -/
def ponsCanonicalHamiltonian (L : E × E × E → ℝ) (q₁ q₂ v₂ : E)
    (p₁ p₂ : StrongDual ℝ E) : ℝ :=
  p₁ q₂ + (p₂ v₂ - L (q₁, q₂, v₂))

/-- Legendre-form expansion of `ponsCanonicalHamiltonian`. -/
theorem ponsCanonicalHamiltonian_eq_legendre (L : E × E × E → ℝ) (q₁ q₂ v₂ : E)
    (p₁ p₂ : StrongDual ℝ E) :
    ponsCanonicalHamiltonian L q₁ q₂ v₂ p₁ p₂ =
      p₁ q₂ + p₂ v₂ - L (q₁, q₂, v₂) := by
  unfold ponsCanonicalHamiltonian
  ring

/-- **Fourth-order Euler–Lagrange characterization for Pons first-order dual curves**.
For abstract dual curves `dLq, dLv, lam, P₂' : ℝ → StrongDual ℝ E` (modeling the partial
derivatives of `L`, the multiplier `λ = P₁`, and the momentum derivative `P₂'`) satisfying
`P₂' s = dLv s - lam s` for all `s`, if `dLv` has derivative `dLv'` and `P₂'` has derivative
`P₂''` at `t`, then `HasDerivAt lam (dLq t) t` holds if and only if
`dLq t - dLv' + P₂'' = 0`. -/
theorem pons_eulerLagrange_iff_fourthOrder
    {dLq dLv lam P₂' : ℝ → StrongDual ℝ E} {dLv' P₂'' : StrongDual ℝ E} {t : ℝ}
    (hdLv : HasDerivAt dLv dLv' t) (hP₂' : HasDerivAt P₂' P₂'' t)
    (hlam_eq : ∀ s, P₂' s = dLv s - lam s) :
    HasDerivAt lam (dLq t) t ↔ dLq t - dLv' + P₂'' = 0 := by
  have hlam_fun : lam = fun s ↦ dLv s - P₂' s := funext fun s ↦
    eq_sub_iff_add_eq.mpr (by rw [hlam_eq s]; abel)
  have hlam_deriv : HasDerivAt lam (dLv' - P₂'') t := hlam_fun ▸ hdLv.sub hP₂'
  refine ⟨fun h ↦ ?_, fun hzero ↦ ?_⟩
  · rw [h.unique hlam_deriv]
    abel
  · have heq : dLq t = dLv' - P₂'' := eq_of_sub_eq_zero (by rw [← hzero]; abel)
    rwa [heq]

end PonsReduction

/-! ### 3. Dirac First-Class Constraint Lie Subalgebra -/

section DiracFirstClass

variable {R P : Type*} [CommRing R] [LieRing P] [LieAlgebra R P]

/-- An observable `x : P` in a Lie/Poisson algebra `P` is **Dirac first-class** relative to a
constraint submodule `C : Submodule R P` if its bracket with every constraint weakly vanishes
(`∀ φ ∈ C, ⁅x, φ⁆ ∈ C`, i.e. `C` is `ad x`-invariant). -/
def IsDiracFirstClass (C : Submodule R P) (x : P) : Prop :=
  ∀ φ ∈ C, ⁅x, φ⁆ ∈ C

/-- Unfolding identity for `IsDiracFirstClass`. -/
theorem isDiracFirstClass_def (C : Submodule R P) (x : P) :
    IsDiracFirstClass C x = (∀ φ ∈ C, ⁅x, φ⁆ ∈ C) := by rfl

/-- Characterization of `IsDiracFirstClass C x`. -/
theorem isDiracFirstClass_iff {C : Submodule R P} {x : P} :
    IsDiracFirstClass C x ↔ ∀ φ ∈ C, ⁅x, φ⁆ ∈ C := Iff.rfl

/-- **Dirac's theorem on closure of first-class observables**: for any constraint submodule
`C : Submodule R P`, the set of first-class elements `{x : P | IsDiracFirstClass C x}` forms a
`LieSubalgebra R P` (closed under `0`, `+`, scalar multiplication, and Lie/Poisson brackets). -/
def diracFirstClassSubalgebra (C : Submodule R P) : LieSubalgebra R P where
  carrier := {x | IsDiracFirstClass C x}
  zero_mem' φ _ := by simp
  add_mem' {x y} hx hy φ hφ := by
    rw [add_lie]
    exact C.add_mem (hx φ hφ) (hy φ hφ)
  smul_mem' r {x} hx φ hφ := by
    rw [smul_lie]
    exact C.smul_mem r (hx φ hφ)
  lie_mem' {x y} hx hy φ hφ := by
    have hleib : ⁅x, ⁅y, φ⁆⁆ = ⁅⁅x, y⁆, φ⁆ + ⁅y, ⁅x, φ⁆⁆ := leibniz_lie x y φ
    have hsub : ⁅⁅x, y⁆, φ⁆ = ⁅x, ⁅y, φ⁆⁆ - ⁅y, ⁅x, φ⁆⁆ := eq_sub_of_add_eq hleib.symm
    rw [hsub]
    exact C.sub_mem (hx ⁅y, φ⁆ (hy φ hφ)) (hy ⁅x, φ⁆ (hx φ hφ))

/-- Simp membership characterization for `diracFirstClassSubalgebra C`. -/
@[simp, grind =]
theorem mem_diracFirstClassSubalgebra_iff {C : Submodule R P} {x : P} :
    x ∈ diracFirstClassSubalgebra C ↔ IsDiracFirstClass C x := Iff.rfl

end DiracFirstClass

/-! ### 4. Euler–Poincaré Variational Integration-by-Parts Identities -/

section EulerPoincare

private lemma intervalIntegral_eq_neg_of_hasDerivAt_add_endpoints_zero
    {φ f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ : ∀ t ∈ Set.Icc a b, HasDerivAt φ (f t + g t) t)
    (hφa : φ a = 0) (hφb : φ b = 0)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    (∫ t in a..b, g t) = -(∫ t in a..b, f t) := by
  have hprod : ∀ t ∈ Set.uIcc a b, HasDerivAt φ (f t + g t) t := by rwa [Set.uIcc_of_le hab]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hf.add hg)
  rw [hφa, hφb, sub_self, intervalIntegral.integral_add hf hg] at hftc
  exact eq_neg_of_add_eq_zero_right hftc

/-- **Euler–Poincaré variational integration-by-parts identity** on any real Lie algebra `𝔤`
with dual `Module.Dual ℝ 𝔤` (equipped with Mathlib's coadjoint action `⁅ξ, μ⁆ η = -μ ⁅ξ, η⁆`).
For any covector curves `μ, μ' : ℝ → Module.Dual ℝ 𝔤`, Lie algebra trajectory `ξ : ℝ → 𝔤`, and
endpoint-vanishing variation `η : ℝ → 𝔤` (`η a = 0`, `η b = 0`) satisfying the scalar Leibniz
pairing rule `(μ s (η s))' = μ' t (η t) + μ t (η' t)` on `[a, b]`,
`∫_a^b μ(t)(η'(t) + ⁅η(t), ξ(t)⁆) dt = ∫_a^b ((⁅ξ(t), μ(t)⁆ - μ'(t))(η(t))) dt`. -/
theorem eulerPoincare_variation_integral
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {μ μ' : ℝ → Module.Dual ℝ 𝔤} {ξ η η' : ℝ → 𝔤} {a b : ℝ}
    (hab : a ≤ b)
    (hpair : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s ↦ μ s (η s)) (μ' t (η t) + μ t (η' t)) t)
    (hηa : η a = 0) (hηb : η b = 0)
    (hi_pair1 : IntervalIntegrable (fun t ↦ μ' t (η t)) volume a b)
    (hi_pair2 : IntervalIntegrable (fun t ↦ μ t (η' t)) volume a b)
    (hi_lie : IntervalIntegrable (fun t ↦ μ t ⁅η t, ξ t⁆) volume a b) :
    (∫ t in a..b, μ t (η' t + ⁅η t, ξ t⁆)) =
      ∫ t in a..b, (⁅ξ t, μ t⁆ - μ' t) (η t) := by
  have hibp : (∫ t in a..b, μ t (η' t)) = -(∫ t in a..b, μ' t (η t)) :=
    intervalIntegral_eq_neg_of_hasDerivAt_add_endpoints_zero hab hpair
      (by rw [hηa, map_zero]) (by rw [hηb, map_zero]) hi_pair1 hi_pair2
  have hmap_add : (∫ t in a..b, μ t (η' t + ⁅η t, ξ t⁆)) =
      (∫ t in a..b, μ t (η' t)) + ∫ t in a..b, μ t ⁅η t, ξ t⁆ := by
    rw [← intervalIntegral.integral_add hi_pair2 hi_lie]
    exact intervalIntegral.integral_congr fun t _ ↦ map_add (μ t) _ _
  have hcoad_pt (t : ℝ) : μ t ⁅η t, ξ t⁆ = (⁅ξ t, μ t⁆ : Module.Dual ℝ 𝔤) (η t) := by
    rw [Module.Dual.lie_apply, ← lie_skew (ξ t) (η t), map_neg, neg_neg]
  have hcoad : (∫ t in a..b, μ t ⁅η t, ξ t⁆) =
      ∫ t in a..b, (⁅ξ t, μ t⁆ : Module.Dual ℝ 𝔤) (η t) :=
    intervalIntegral.integral_congr fun t _ ↦ hcoad_pt t
  have hi_coad : IntervalIntegrable
      (fun t ↦ (⁅ξ t, μ t⁆ : Module.Dual ℝ 𝔤) (η t)) volume a b :=
    hi_lie.congr fun t _ ↦ hcoad_pt t
  have hsub_pt : (∫ t in a..b, (⁅ξ t, μ t⁆ - μ' t) (η t)) =
      (∫ t in a..b, (⁅ξ t, μ t⁆ : Module.Dual ℝ 𝔤) (η t)) - ∫ t in a..b, μ' t (η t) := by
    rw [← intervalIntegral.integral_sub hi_coad hi_pair1]
    exact intervalIntegral.integral_congr fun _ _ ↦ LinearMap.sub_apply _ _ _
  rw [hmap_add, hibp, hcoad, hsub_pt]
  ring

/-- Normed-space specialization of the **Euler–Poincaré variational integration-by-parts
identity** for differentiable `StrongDual ℝ E` covector trajectories `μ` and skew-symmetric
bilinear brackets `B : E → E → E`, discharging the scalar Leibniz rule automatically via
`HasDerivAt.clm_apply`. -/
theorem eulerPoincare_variation_integral_strongDual
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E → E → E) (hB_skew : ∀ x y, B x y = -B y x)
    {μ μ' : ℝ → StrongDual ℝ E} {ξ η η' : ℝ → E} {a b : ℝ}
    (hab : a ≤ b)
    (hμ : ∀ t ∈ Set.Icc a b, HasDerivAt μ (μ' t) t)
    (hη : ∀ t ∈ Set.Icc a b, HasDerivAt η (η' t) t)
    (hηa : η a = 0) (hηb : η b = 0)
    (hi_pair1 : IntervalIntegrable (fun t ↦ μ' t (η t)) volume a b)
    (hi_pair2 : IntervalIntegrable (fun t ↦ μ t (η' t)) volume a b)
    (hi_lie : IntervalIntegrable (fun t ↦ μ t (B (η t) (ξ t))) volume a b) :
    (∫ t in a..b, μ t (η' t + B (η t) (ξ t))) =
      ∫ t in a..b, (-μ t (B (ξ t) (η t)) - μ' t (η t)) := by
  have hibp : (∫ t in a..b, μ t (η' t)) = -(∫ t in a..b, μ' t (η t)) :=
    intervalIntegral_eq_neg_of_hasDerivAt_add_endpoints_zero hab
      (fun t ht ↦ (hμ t ht).clm_apply (hη t ht))
      (by rw [hηa, map_zero]) (by rw [hηb, map_zero]) hi_pair1 hi_pair2
  have hmap_add : (∫ t in a..b, μ t (η' t + B (η t) (ξ t))) =
      (∫ t in a..b, μ t (η' t)) + ∫ t in a..b, μ t (B (η t) (ξ t)) := by
    rw [← intervalIntegral.integral_add hi_pair2 hi_lie]
    exact intervalIntegral.integral_congr fun t _ ↦ map_add (μ t) _ _
  have hcoad_pt (t : ℝ) : μ t (B (η t) (ξ t)) = -μ t (B (ξ t) (η t)) := by
    rw [hB_skew (η t) (ξ t), map_neg]
  have hcoad : (∫ t in a..b, μ t (B (η t) (ξ t))) =
      ∫ t in a..b, -μ t (B (ξ t) (η t)) :=
    intervalIntegral.integral_congr fun t _ ↦ hcoad_pt t
  have hi_coad : IntervalIntegrable (fun t ↦ -μ t (B (ξ t) (η t))) volume a b :=
    hi_lie.congr fun t _ ↦ hcoad_pt t
  rw [hmap_add, hibp, hcoad, intervalIntegral.integral_sub hi_coad hi_pair1]
  ring

end EulerPoincare

end Dynamics
