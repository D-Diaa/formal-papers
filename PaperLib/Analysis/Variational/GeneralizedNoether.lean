/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Noether
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Generalized Noether Theorem for Dynamical and Time-Reparametrizing Symmetries

Let `E` be a real normed space and `L : ℝ → E × E → ℝ` a possibly time-dependent Lagrangian,
written `L t (q, v)` as a function of time `t`, position `q`, and velocity `v`. Extending the
spatial point-symmetry framework of `TauCeti.Geometry.Symplectic.Hamiltonian.Noether`, this
module formalizes the generalized Noether theorem for infinitesimal transformations that
simultaneously reparametrize time and depend on velocity (dynamical or generalized symmetries):

- a time generator `τ : ℝ × E × E → ℝ`,
- a configuration generator `η : ℝ × E × E → E`, and
- a divergence (gauge) function `Lam : ℝ × E × E → ℝ`.

Along a curve `(q, v)` with `q' = v` and acceleration `v' = a`, the first prolongation of
`(τ, η)` acts on the extended Lagrangian `(t, q, v) ↦ L t (q, v)` by
`δ_(τ, η) L = τ ∂_t L + ∂_q L (η) + ∂_v L (η' - τ' • v)`
(`VariationalCalculus.prolongationVariation`), where `τ'` and `η'` are the total time
derivatives of `τ` and `η` along `s ↦ (s, q s, v s)`. Under the Euler–Lagrange equation
`d/dt (∂_v L(t, q, v)) = ∂_q L(t, q, v)`, the **generalized Noether invariant**

`I(t, q, v) = τ(t, q, v) E_L(t, q, v) - ∂_v L(t, q, v)(η(t, q, v)) + Lam(t, q, v)`,

with Lagrangian energy `E_L(t, q, v) = ∂_v L(t, q, v)(v) - L(t, q, v)`
(`VariationalCalculus.lagrangianEnergy`), satisfies the exact variational identity
`dI/dt = Lam' - (δ_(τ, η) L + τ' L)`. Whenever the generalized divergence symmetry condition
`δ_(τ, η) L + τ' L = Lam'` holds along an Euler–Lagrange trajectory on an open preconnected
interval, `I` is conserved (`VariationalCalculus.generalizedNoetherInvariant_eq_of_eulerLagrange`).

We also establish:
- a curve-derivative formulation (`hasDerivAt_generalizedNoetherInvariant_of_hasDerivAt` and
  `generalizedNoetherInvariant_eq_of_eulerLagrange_of_hasDerivAt`) that requires differentiability
  of `τ`, `η`, `Lam` only along the trajectory,
- bridges to `TauCeti.noetherCharge` and `TauCeti.lagrangianVariation` when `τ = 0` and `(η, Lam)`
  depend only on `(t, q)`,
- point-symmetry simplifications showing independence from acceleration `a`,
- the time-translation specialization (`τ = 1`, `η = 0`, `Lam = 0`) yielding energy conservation
  on open preconnected sets and bridging to `TauCeti.energy_eq_of_eulerLagrange`, and
- non-vacuity and sharpness witnesses for the one-dimensional inverse-cube potential
  `L(q, v) = v² / 2 - 1 / (2 q²)` along `q(t) = √(t² + 1)`, under standard Lean axioms.

## References

- E. Noether, *Invariante Variationsprobleme*, Nachr. Ges. Wiss. Göttingen Math.-Phys. Kl.
  (1918), 235–257.
- W. Sarlet and F. Cantrijn, *Generalizations of Noether's theorem in classical mechanics*,
  SIAM Rev. 23 (1981), 467–494.
- P. J. Olver, *Applications of Lie Groups to Differential Equations*, 2nd ed., Graduate Texts
  in Mathematics 107, Springer, 1993, Chapter 4.
-/

public section

namespace VariationalCalculus

open ContinuousLinearMap Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Core definitions -/

/-- The **Lagrangian energy** of a time-dependent Lagrangian `L : ℝ → E × E → ℝ` at time `t` and
velocity-phase-space point `x = (q, v)`: `E_L(t, q, v) = ∂_v L(t, q, v)(v) - L(t, q, v)`. -/
noncomputable def lagrangianEnergy (L : ℝ → E × E → ℝ) (t : ℝ) (x : E × E) : ℝ :=
  fderiv ℝ (fun u ↦ L t (x.1, u)) x.2 x.2 - L t x

/-- Unapplied definitional equation for `lagrangianEnergy`. -/
theorem lagrangianEnergy_def (L : ℝ → E × E → ℝ) :
    lagrangianEnergy L = fun t x ↦ fderiv ℝ (fun u ↦ L t (x.1, u)) x.2 x.2 - L t x :=
  (rfl)

/-- Pointwise evaluation of `lagrangianEnergy`. -/
@[simp, grind =]
theorem lagrangianEnergy_apply (L : ℝ → E × E → ℝ) (t : ℝ) (x : E × E) :
    lagrangianEnergy L t x = fderiv ℝ (fun u ↦ L t (x.1, u)) x.2 x.2 - L t x :=
  (rfl)

/-- The **generalized Noether invariant** associated with a Lagrangian `L`, time generator `τ`,
configuration generator `η`, and gauge function `Lam`:
`I(t, q, v) = τ(t, q, v) E_L(t, q, v) - ∂_v L(t, q, v)(η(t, q, v)) + Lam(t, q, v)`. -/
noncomputable def generalizedNoetherInvariant (L : ℝ → E × E → ℝ) (τ : ℝ × E × E → ℝ)
    (η : ℝ × E × E → E) (Lam : ℝ × E × E → ℝ) (t : ℝ) (x : E × E) : ℝ :=
  τ (t, x) * lagrangianEnergy L t x - fderiv ℝ (fun u ↦ L t (x.1, u)) x.2 (η (t, x)) + Lam (t, x)

/-- Unapplied definitional equation for `generalizedNoetherInvariant`. -/
theorem generalizedNoetherInvariant_def (L : ℝ → E × E → ℝ) (τ : ℝ × E × E → ℝ)
    (η : ℝ × E × E → E) (Lam : ℝ × E × E → ℝ) :
    generalizedNoetherInvariant L τ η Lam = fun t x ↦
      τ (t, x) * lagrangianEnergy L t x - fderiv ℝ (fun u ↦ L t (x.1, u)) x.2 (η (t, x)) +
        Lam (t, x) :=
  (rfl)

/-- Pointwise evaluation of `generalizedNoetherInvariant`. -/
@[simp, grind =]
theorem generalizedNoetherInvariant_apply (L : ℝ → E × E → ℝ) (τ : ℝ × E × E → ℝ)
    (η : ℝ × E × E → E) (Lam : ℝ × E × E → ℝ) (t : ℝ) (x : E × E) :
    generalizedNoetherInvariant L τ η Lam t x =
      τ (t, x) * lagrangianEnergy L t x - fderiv ℝ (fun u ↦ L t (x.1, u)) x.2 (η (t, x)) +
        Lam (t, x) :=
  (rfl)

/-- For a purely spatial point symmetry (`τ = 0`, `η(t, q, v) = ξ(t, q)`, `Lam(t, q, v) = B(t, q)`),
the generalized Noether invariant equals `- TauCeti.noetherCharge L ξ B t x`. -/
theorem generalizedNoetherInvariant_zero_time (L : ℝ → E × E → ℝ) (ξ : ℝ × E → E)
    (B : ℝ × E → ℝ) (t : ℝ) (x : E × E) :
    generalizedNoetherInvariant L 0 (fun z ↦ ξ (z.1, z.2.1)) (fun z ↦ B (z.1, z.2.1)) t x =
      -TauCeti.noetherCharge L ξ B t x := by
  simp [TauCeti.noetherCharge_apply]
  ring

/-- For pure time translation (`τ = 1`, `η = 0`, `Lam = 0`), the generalized Noether invariant
reduces to the Lagrangian energy `lagrangianEnergy L t x`. -/
theorem generalizedNoetherInvariant_timeTranslation (L : ℝ → E × E → ℝ) (t : ℝ) (x : E × E) :
    generalizedNoetherInvariant L (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) t x =
      lagrangianEnergy L t x := by
  simp

/-- The **prolongation variation** of a time-dependent Lagrangian `L` under a generalized
infinitesimal symmetry `(τ, η)` at time `t`, position `q`, velocity `v`, and acceleration `a`:
the directional derivative of `(s, y, u) ↦ L s (y, u)` at `(t, q, v)` along the first prolongation
`(τ(t, q, v), η(t, q, v), Dη(1, v, a) - (Dτ(1, v, a)) • v)`. -/
noncomputable def prolongationVariation (L : ℝ → E × E → ℝ) (τ : ℝ × E × E → ℝ)
    (η : ℝ × E × E → E) (t : ℝ) (q v a : E) : ℝ :=
  fderiv ℝ (fun z : ℝ × E × E ↦ L z.1 (z.2.1, z.2.2)) (t, q, v)
    (τ (t, q, v), η (t, q, v), fderiv ℝ η (t, q, v) (1, v, a) - fderiv ℝ τ (t, q, v) (1, v, a) • v)

/-- Unapplied definitional equation for `prolongationVariation`. -/
theorem prolongationVariation_def (L : ℝ → E × E → ℝ) (τ : ℝ × E × E → ℝ) (η : ℝ × E × E → E) :
    prolongationVariation L τ η = fun t q v a ↦
      fderiv ℝ (fun z : ℝ × E × E ↦ L z.1 (z.2.1, z.2.2)) (t, q, v)
        (τ (t, q, v), η (t, q, v),
          fderiv ℝ η (t, q, v) (1, v, a) - fderiv ℝ τ (t, q, v) (1, v, a) • v) :=
  (rfl)

/-- Pointwise evaluation of `prolongationVariation`. -/
@[simp, grind =]
theorem prolongationVariation_apply (L : ℝ → E × E → ℝ) (τ : ℝ × E × E → ℝ)
    (η : ℝ × E × E → E) (t : ℝ) (q v a : E) :
    prolongationVariation L τ η t q v a =
      fderiv ℝ (fun z : ℝ × E × E ↦ L z.1 (z.2.1, z.2.2)) (t, q, v)
        (τ (t, q, v), η (t, q, v),
          fderiv ℝ η (t, q, v) (1, v, a) - fderiv ℝ τ (t, q, v) (1, v, a) • v) :=
  (rfl)

/-! ### Private calculus helpers on `ℝ × E × E` -/

private theorem fderiv_uncurry_split {L : ℝ → E × E → ℝ} {t : ℝ} {q v : E}
    (hL : DifferentiableAt ℝ (fun z : ℝ × E × E ↦ L z.1 (z.2.1, z.2.2)) (t, q, v))
    (δt : ℝ) (δq δv : E) :
    fderiv ℝ (fun z : ℝ × E × E ↦ L z.1 (z.2.1, z.2.2)) (t, q, v) (δt, δq, δv) =
      δt * deriv (fun s ↦ L s (q, v)) t + fderiv ℝ (fun y ↦ L t (y, v)) q δq +
        fderiv ℝ (fun u ↦ L t (q, u)) v δv := by
  have h1 := TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hL (δt, δq, δv)
  have hLt : DifferentiableAt ℝ (L t) (q, v) :=
    hL.comp (q, v) (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (q, v)).differentiableAt
  have h2 := TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hLt (δq, δv)
  have hdt_diff : DifferentiableAt ℝ (fun s ↦ L s (q, v)) t := by
    simpa [Function.comp_def] using
      hL.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t (q, v)).differentiableAt
  have hdt : HasDerivAt (fun s ↦ L s (q, v)) (deriv (fun s ↦ L s (q, v)) t) t :=
    hdt_diff.hasDerivAt
  have htime : fderiv ℝ (fun s ↦ L s (q, v)) t δt = δt * deriv (fun s ↦ L s (q, v)) t := by
    rw [hdt.hasFDerivAt.fderiv]
    simp
  rw [h1, htime, h2, add_assoc]

private theorem fderiv_comp_projTQ {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : ℝ × E → G) (t : ℝ) (q v : E) (δt : ℝ) (δq δv : E) :
    fderiv ℝ (fun z : ℝ × E × E ↦ f (z.1, z.2.1)) (t, q, v) (δt, δq, δv) =
      fderiv ℝ f (t, q) (δt, δq) := by
  by_cases hf : DifferentiableAt ℝ f (t, q)
  · let P : ℝ × E × E →L[ℝ] ℝ × E :=
      (fst ℝ ℝ (E × E)).prod ((fst ℝ E E).comp (snd ℝ ℝ (E × E)))
    have hP : HasFDerivAt (fun z : ℝ × E × E ↦ (z.1, z.2.1)) P (t, q, v) := P.hasFDerivAt
    have hcomp : HasFDerivAt (fun z : ℝ × E × E ↦ f (z.1, z.2.1))
        ((fderiv ℝ f (t, q)).comp P) (t, q, v) :=
      hf.hasFDerivAt.comp (t, q, v) hP
    rw [hcomp.fderiv]
    simp [P]
  · have hnot : ¬DifferentiableAt ℝ (fun z : ℝ × E × E ↦ f (z.1, z.2.1)) (t, q, v) := by
      intro h
      have hsec : DifferentiableAt ℝ (fun y : ℝ × E ↦ (y.1, y.2, v)) (t, q) :=
        (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const v _))).differentiableAt
      exact hf (by simpa [Function.comp_def] using h.comp (t, q) hsec)
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hnot]
    simp

/-- Where the extended Lagrangian `(s, y, u) ↦ L s (y, u)` is differentiable at `(t, q, v)`, the
prolongation variation splits into its time, position, and velocity partial-derivative terms. -/
theorem prolongationVariation_eq_add {L : ℝ → E × E → ℝ} {t : ℝ} {q v : E}
    (hL : DifferentiableAt ℝ (fun z : ℝ × E × E ↦ L z.1 (z.2.1, z.2.2)) (t, q, v))
    (τ : ℝ × E × E → ℝ) (η : ℝ × E × E → E) (a : E) :
    prolongationVariation L τ η t q v a =
      τ (t, q, v) * deriv (fun s ↦ L s (q, v)) t +
        fderiv ℝ (fun y ↦ L t (y, v)) q (η (t, q, v)) +
        fderiv ℝ (fun u ↦ L t (q, u)) v
          (fderiv ℝ η (t, q, v) (1, v, a) - fderiv ℝ τ (t, q, v) (1, v, a) • v) := by
  rw [prolongationVariation_apply]
  exact fderiv_uncurry_split hL _ _ _

/-! ### Generalized Noether's theorem -/

/-- Along an Euler–Lagrange trajectory `(q, v)` with `q' = v` and differentiable velocity `v`, the
time derivative of the Lagrangian energy is `- ∂_t L(t, q(t), v(t))`. -/
theorem hasDerivAt_lagrangianEnergy {L : ℝ → E × E → ℝ} {q v : ℝ → E} {t : ℝ}
    (hq : HasDerivAt q (v t) t) (hv : DifferentiableAt ℝ v t)
    (hEL : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ L t (y, v t)) (q t)) t)
    (hL : DifferentiableAt ℝ (fun z : ℝ × E × E ↦ L z.1 (z.2.1, z.2.2)) (t, q t, v t)) :
    HasDerivAt (fun s ↦ lagrangianEnergy L s (q s, v s))
      (-deriv (fun s ↦ L s (q t, v t)) t) t := by
  have hp := hEL.clm_apply hv.hasDerivAt
  have hγ : HasDerivAt (fun s ↦ (s, q s, v s)) (1, v t, deriv v t) t :=
    (hasDerivAt_id t).prodMk (hq.prodMk hv.hasDerivAt)
  have hLc : HasDerivAt (fun s ↦ L s (q s, v s))
      (fderiv ℝ (fun z : ℝ × E × E ↦ L z.1 (z.2.1, z.2.2)) (t, q t, v t) (1, v t, deriv v t)) t :=
    by simpa [Function.comp_def] using hL.hasFDerivAt.comp_hasDerivAt t hγ
  refine (hp.sub hLc).congr_deriv ?_
  rw [fderiv_uncurry_split hL 1 (v t) (deriv v t), one_mul]
  ring

/-- Exact variational derivative identity for the generalized Noether invariant along an
Euler–Lagrange trajectory, accepting arbitrary curve derivatives `τ'`, `η'`, `Lam'` along
`s ↦ (s, q s, v s)`. -/
theorem hasDerivAt_generalizedNoetherInvariant_eq_of_hasDerivAt {L : ℝ → E × E → ℝ}
    {τ : ℝ × E × E → ℝ} {η : ℝ × E × E → E} {Lam : ℝ × E × E → ℝ} {q v : ℝ → E} {t τ' Lam' : ℝ}
    {η' : E} (hq : HasDerivAt q (v t) t) (hv : DifferentiableAt ℝ v t)
    (hEL : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ L t (y, v t)) (q t)) t)
    (hL : DifferentiableAt ℝ (fun z : ℝ × E × E ↦ L z.1 (z.2.1, z.2.2)) (t, q t, v t))
    (hτ : HasDerivAt (fun s ↦ τ (s, q s, v s)) τ' t)
    (hη : HasDerivAt (fun s ↦ η (s, q s, v s)) η' t)
    (hLam : HasDerivAt (fun s ↦ Lam (s, q s, v s)) Lam' t) :
    HasDerivAt (fun s ↦ generalizedNoetherInvariant L τ η Lam s (q s, v s))
      (Lam' - (fderiv ℝ (fun z : ℝ × E × E ↦ L z.1 (z.2.1, z.2.2)) (t, q t, v t)
        (τ (t, q t, v t), η (t, q t, v t), η' - τ' • v t) + τ' * L t (q t, v t))) t := by
  have hE := hasDerivAt_lagrangianEnergy hq hv hEL hL
  have h1 := hτ.mul hE
  have h2 := hEL.clm_apply hη
  refine ((h1.sub h2).add hLam).congr_deriv ?_
  rw [fderiv_uncurry_split hL, map_sub, map_smul, smul_eq_mul, lagrangianEnergy_apply]
  ring

/-- **Generalized Noether's theorem** (pointwise curve-derivative form). Along an Euler–Lagrange
trajectory `(q, v)` with `q' = v` and differentiable `v`, if `τ`, `η`, `Lam` are differentiable
along the trajectory with derivatives `τ'`, `η'`, `Lam'` satisfying the generalized divergence
symmetry condition at `t`, then the generalized Noether invariant has derivative `0` at `t`. -/
theorem hasDerivAt_generalizedNoetherInvariant_of_hasDerivAt {L : ℝ → E × E → ℝ}
    {τ : ℝ × E × E → ℝ} {η : ℝ × E × E → E} {Lam : ℝ × E × E → ℝ} {q v : ℝ → E} {t τ' Lam' : ℝ}
    {η' : E} (hq : HasDerivAt q (v t) t) (hv : DifferentiableAt ℝ v t)
    (hEL : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ L t (y, v t)) (q t)) t)
    (hL : DifferentiableAt ℝ (fun z : ℝ × E × E ↦ L z.1 (z.2.1, z.2.2)) (t, q t, v t))
    (hτ : HasDerivAt (fun s ↦ τ (s, q s, v s)) τ' t)
    (hη : HasDerivAt (fun s ↦ η (s, q s, v s)) η' t)
    (hLam : HasDerivAt (fun s ↦ Lam (s, q s, v s)) Lam' t)
    (hsym : fderiv ℝ (fun z : ℝ × E × E ↦ L z.1 (z.2.1, z.2.2)) (t, q t, v t)
      (τ (t, q t, v t), η (t, q t, v t), η' - τ' • v t) + τ' * L t (q t, v t) = Lam') :
    HasDerivAt (fun s ↦ generalizedNoetherInvariant L τ η Lam s (q s, v s)) 0 t := by
  refine (hasDerivAt_generalizedNoetherInvariant_eq_of_hasDerivAt
    hq hv hEL hL hτ hη hLam).congr_deriv ?_
  rw [hsym, sub_self]

/-- **Generalized Noether's theorem** (pointwise Fréchet-derivative form). When `τ`, `η`, `Lam`
are Fréchet differentiable at `(t, q t, v t)` and `v` has derivative `a` at `t`, the generalized
divergence symmetry condition `prolongationVariation L τ η t (q t) (v t) a + τ' * L = Lam'`
implies that the generalized Noether invariant has derivative `0` at `t`. -/
theorem hasDerivAt_generalizedNoetherInvariant {L : ℝ → E × E → ℝ} {τ : ℝ × E × E → ℝ}
    {η : ℝ × E × E → E} {Lam : ℝ × E × E → ℝ} {q v : ℝ → E} {t : ℝ} {a : E}
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a t)
    (hEL : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ L t (y, v t)) (q t)) t)
    (hL : DifferentiableAt ℝ (fun z : ℝ × E × E ↦ L z.1 (z.2.1, z.2.2)) (t, q t, v t))
    (hτ : DifferentiableAt ℝ τ (t, q t, v t)) (hη : DifferentiableAt ℝ η (t, q t, v t))
    (hLam : DifferentiableAt ℝ Lam (t, q t, v t))
    (hsym : prolongationVariation L τ η t (q t) (v t) a +
      fderiv ℝ τ (t, q t, v t) (1, v t, a) * L t (q t, v t) =
      fderiv ℝ Lam (t, q t, v t) (1, v t, a)) :
    HasDerivAt (fun s ↦ generalizedNoetherInvariant L τ η Lam s (q s, v s)) 0 t := by
  have hγ : HasDerivAt (fun s ↦ (s, q s, v s)) (1, v t, a) t :=
    (hasDerivAt_id t).prodMk (hq.prodMk hv)
  have hτc := hτ.hasFDerivAt.comp_hasDerivAt t hγ
  have hηc := hη.hasFDerivAt.comp_hasDerivAt t hγ
  have hLamc := hLam.hasFDerivAt.comp_hasDerivAt t hγ
  exact hasDerivAt_generalizedNoetherInvariant_of_hasDerivAt hq hv.differentiableAt hEL hL
    hτc hηc hLamc (by simpa [prolongationVariation_apply] using hsym)

/-- **Generalized Noether's theorem on an open preconnected set** (curve-derivative form). -/
theorem generalizedNoetherInvariant_eq_of_eulerLagrange_of_hasDerivAt {L : ℝ → E × E → ℝ}
    {τ : ℝ × E × E → ℝ} {η : ℝ × E × E → E} {Lam : ℝ × E × E → ℝ} {q v : ℝ → E}
    {τ' Lam' : ℝ → ℝ} {η' : ℝ → E} {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (hq : ∀ t ∈ s, HasDerivAt q (v t) t) (hv : ∀ t ∈ s, DifferentiableAt ℝ v t)
    (hEL : ∀ t ∈ s, HasDerivAt (fun r ↦ fderiv ℝ (fun u ↦ L r (q r, u)) (v r))
      (fderiv ℝ (fun y ↦ L t (y, v t)) (q t)) t)
    (hL : ∀ t ∈ s, DifferentiableAt ℝ (fun z : ℝ × E × E ↦ L z.1 (z.2.1, z.2.2)) (t, q t, v t))
    (hτ : ∀ t ∈ s, HasDerivAt (fun r ↦ τ (r, q r, v r)) (τ' t) t)
    (hη : ∀ t ∈ s, HasDerivAt (fun r ↦ η (r, q r, v r)) (η' t) t)
    (hLam : ∀ t ∈ s, HasDerivAt (fun r ↦ Lam (r, q r, v r)) (Lam' t) t)
    (hsym : ∀ t ∈ s, fderiv ℝ (fun z : ℝ × E × E ↦ L z.1 (z.2.1, z.2.2)) (t, q t, v t)
      (τ (t, q t, v t), η (t, q t, v t), η' t - τ' t • v t) + τ' t * L t (q t, v t) = Lam' t)
    {t₀ t₁ : ℝ} (h₀ : t₀ ∈ s) (h₁ : t₁ ∈ s) :
    generalizedNoetherInvariant L τ η Lam t₀ (q t₀, v t₀) =
      generalizedNoetherInvariant L τ η Lam t₁ (q t₁, v t₁) := by
  have hderiv (t : ℝ) (ht : t ∈ s) :
      HasDerivAt (fun r ↦ generalizedNoetherInvariant L τ η Lam r (q r, v r)) 0 t :=
    hasDerivAt_generalizedNoetherInvariant_of_hasDerivAt (hq t ht) (hv t ht) (hEL t ht) (hL t ht)
      (hτ t ht) (hη t ht) (hLam t ht) (hsym t ht)
  exact hs.is_const_of_deriv_eq_zero hs'
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hderiv t ht).deriv) h₀ h₁

/-- **Generalized Noether's theorem on an open preconnected set.** Let `(q, v)` solve the
Euler–Lagrange equations with acceleration `a` on an open preconnected set `s ⊆ ℝ`. If `τ`, `η`,
`Lam` are differentiable along `(t, q t, v t)` and satisfy the generalized divergence symmetry
condition at every `t ∈ s`, then `generalizedNoetherInvariant L τ η Lam` is constant on `s`. -/
theorem generalizedNoetherInvariant_eq_of_eulerLagrange {L : ℝ → E × E → ℝ} {τ : ℝ × E × E → ℝ}
    {η : ℝ × E × E → E} {Lam : ℝ × E × E → ℝ} {q v a : ℝ → E} {s : Set ℝ} (hs : IsOpen s)
    (hs' : IsPreconnected s) (hq : ∀ t ∈ s, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ s, HasDerivAt v (a t) t)
    (hEL : ∀ t ∈ s, HasDerivAt (fun r ↦ fderiv ℝ (fun u ↦ L r (q r, u)) (v r))
      (fderiv ℝ (fun y ↦ L t (y, v t)) (q t)) t)
    (hL : ∀ t ∈ s, DifferentiableAt ℝ (fun z : ℝ × E × E ↦ L z.1 (z.2.1, z.2.2)) (t, q t, v t))
    (hτ : ∀ t ∈ s, DifferentiableAt ℝ τ (t, q t, v t))
    (hη : ∀ t ∈ s, DifferentiableAt ℝ η (t, q t, v t))
    (hLam : ∀ t ∈ s, DifferentiableAt ℝ Lam (t, q t, v t))
    (hsym : ∀ t ∈ s, prolongationVariation L τ η t (q t) (v t) (a t) +
      fderiv ℝ τ (t, q t, v t) (1, v t, a t) * L t (q t, v t) =
      fderiv ℝ Lam (t, q t, v t) (1, v t, a t))
    {t₀ t₁ : ℝ} (h₀ : t₀ ∈ s) (h₁ : t₁ ∈ s) :
    generalizedNoetherInvariant L τ η Lam t₀ (q t₀, v t₀) =
      generalizedNoetherInvariant L τ η Lam t₁ (q t₁, v t₁) := by
  have hderiv (t : ℝ) (ht : t ∈ s) :
      HasDerivAt (fun r ↦ generalizedNoetherInvariant L τ η Lam r (q r, v r)) 0 t :=
    hasDerivAt_generalizedNoetherInvariant (hq t ht) (hv t ht) (hEL t ht) (hL t ht)
      (hτ t ht) (hη t ht) (hLam t ht) (hsym t ht)
  exact hs.is_const_of_deriv_eq_zero hs'
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hderiv t ht).deriv) h₀ h₁

/-! ### Point-symmetry simplifications and time-translation energy conservation -/

/-- When `τ` and `η` depend only on `(t, q)` (point symmetries), the prolongation variation is
independent of the acceleration `a`. -/
theorem prolongationVariation_pointSymmetry (L : ℝ → E × E → ℝ) (τ₀ : ℝ × E → ℝ) (η₀ : ℝ × E → E)
    (t : ℝ) (q v a : E) :
    prolongationVariation L (fun z ↦ τ₀ (z.1, z.2.1)) (fun z ↦ η₀ (z.1, z.2.1)) t q v a =
      fderiv ℝ (fun z : ℝ × E × E ↦ L z.1 (z.2.1, z.2.2)) (t, q, v)
        (τ₀ (t, q), η₀ (t, q), fderiv ℝ η₀ (t, q) (1, v) - fderiv ℝ τ₀ (t, q) (1, v) • v) := by
  rw [prolongationVariation_apply, fderiv_comp_projTQ η₀, fderiv_comp_projTQ τ₀]

/-- For a spatial point symmetry (`τ = 0`, `η(t, q, v) = η₀(t, q)`), the prolongation variation
coincides with `TauCeti.lagrangianVariation L η₀ t (q, v)`. -/
theorem prolongationVariation_zero_time_pointSymmetry {L : ℝ → E × E → ℝ} {t : ℝ} {q v : E}
    (hL : DifferentiableAt ℝ (fun z : ℝ × E × E ↦ L z.1 (z.2.1, z.2.2)) (t, q, v))
    (η₀ : ℝ × E → E) (a : E) :
    prolongationVariation L 0 (fun z ↦ η₀ (z.1, z.2.1)) t q v a =
      TauCeti.lagrangianVariation L η₀ t (q, v) := by
  have hLt : DifferentiableAt ℝ (L t) (q, v) :=
    hL.comp (q, v) (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (q, v)).differentiableAt
  rw [prolongationVariation_eq_add hL, TauCeti.lagrangianVariation_eq_add hLt]
  have h0 : fderiv ℝ (0 : ℝ × E × E → ℝ) (t, q, v) (1, v, a) = 0 := by simp
  rw [fderiv_comp_projTQ η₀, h0]
  simp

/-- Conservation of the generalized Noether invariant for point symmetries `(τ₀, η₀, Lam₀)`
depending only on `(t, q)`: no acceleration `a` is needed, only `DifferentiableAt ℝ v t`. -/
theorem generalizedNoetherInvariant_eq_of_pointSymmetry {L : ℝ → E × E → ℝ} {τ₀ : ℝ × E → ℝ}
    {η₀ : ℝ × E → E} {Lam₀ : ℝ × E → ℝ} {q v : ℝ → E} {s : Set ℝ} (hs : IsOpen s)
    (hs' : IsPreconnected s) (hq : ∀ t ∈ s, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ s, DifferentiableAt ℝ v t)
    (hEL : ∀ t ∈ s, HasDerivAt (fun r ↦ fderiv ℝ (fun u ↦ L r (q r, u)) (v r))
      (fderiv ℝ (fun y ↦ L t (y, v t)) (q t)) t)
    (hL : ∀ t ∈ s, DifferentiableAt ℝ (fun z : ℝ × E × E ↦ L z.1 (z.2.1, z.2.2)) (t, q t, v t))
    (hτ₀ : ∀ t ∈ s, DifferentiableAt ℝ τ₀ (t, q t))
    (hη₀ : ∀ t ∈ s, DifferentiableAt ℝ η₀ (t, q t))
    (hLam₀ : ∀ t ∈ s, DifferentiableAt ℝ Lam₀ (t, q t))
    (hsym : ∀ t ∈ s, fderiv ℝ (fun z : ℝ × E × E ↦ L z.1 (z.2.1, z.2.2)) (t, q t, v t)
      (τ₀ (t, q t), η₀ (t, q t),
        fderiv ℝ η₀ (t, q t) (1, v t) - fderiv ℝ τ₀ (t, q t) (1, v t) • v t) +
      fderiv ℝ τ₀ (t, q t) (1, v t) * L t (q t, v t) = fderiv ℝ Lam₀ (t, q t) (1, v t))
    {t₀ t₁ : ℝ} (h₀ : t₀ ∈ s) (h₁ : t₁ ∈ s) :
    generalizedNoetherInvariant L (fun z ↦ τ₀ (z.1, z.2.1)) (fun z ↦ η₀ (z.1, z.2.1))
        (fun z ↦ Lam₀ (z.1, z.2.1)) t₀ (q t₀, v t₀) =
      generalizedNoetherInvariant L (fun z ↦ τ₀ (z.1, z.2.1)) (fun z ↦ η₀ (z.1, z.2.1))
        (fun z ↦ Lam₀ (z.1, z.2.1)) t₁ (q t₁, v t₁) := by
  have hτ : ∀ t ∈ s, HasDerivAt (fun r ↦ τ₀ (r, q r)) (fderiv ℝ τ₀ (t, q t) (1, v t)) t :=
    fun t ht ↦ by
      simpa [Function.comp_def] using
        (hτ₀ t ht).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hq t ht))
  have hη : ∀ t ∈ s, HasDerivAt (fun r ↦ η₀ (r, q r)) (fderiv ℝ η₀ (t, q t) (1, v t)) t :=
    fun t ht ↦ by
      simpa [Function.comp_def] using
        (hη₀ t ht).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hq t ht))
  have hLam : ∀ t ∈ s, HasDerivAt (fun r ↦ Lam₀ (r, q r)) (fderiv ℝ Lam₀ (t, q t) (1, v t)) t :=
    fun t ht ↦ by
      simpa [Function.comp_def] using
        (hLam₀ t ht).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hq t ht))
  exact generalizedNoetherInvariant_eq_of_eulerLagrange_of_hasDerivAt hs hs' hq hv hEL hL
    hτ hη hLam hsym h₀ h₁

/-- For an autonomous Lagrangian `L₀ : E × E → ℝ`, the prolongation variation under pure time
translation (`τ = 1`, `η = 0`) vanishes identically. -/
theorem prolongationVariation_timeTranslation_autonomous (L₀ : E × E → ℝ) (t : ℝ) (q v a : E) :
    prolongationVariation (fun _ ↦ L₀) (fun _ ↦ 1) (fun _ ↦ 0) t q v a = 0 := by
  rw [prolongationVariation_apply]
  have h1 : fderiv ℝ (fun _ : ℝ × E × E ↦ (0 : E)) (t, q, v) (1, v, a) = 0 := by simp
  have h2 : fderiv ℝ (fun _ : ℝ × E × E ↦ (1 : ℝ)) (t, q, v) (1, v, a) = 0 := by simp
  rw [h1, h2, zero_smul, sub_self]
  exact TauCeti.fderiv_comp_snd_apply_mk_zero L₀ (t, q, v) 1

/-- **Energy conservation via time-translation symmetry** on any open preconnected set `s ⊆ ℝ`,
specialized from `generalizedNoetherInvariant_eq_of_eulerLagrange_of_hasDerivAt` with
`τ = 1`, `η = 0`, `Lam = 0`. -/
theorem lagrangianEnergy_eq_of_eulerLagrange {L₀ : E × E → ℝ} {q v : ℝ → E} {s : Set ℝ}
    (hs : IsOpen s) (hs' : IsPreconnected s) (hq : ∀ t ∈ s, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ s, DifferentiableAt ℝ v t)
    (hEL : ∀ t ∈ s, HasDerivAt (fun r ↦ fderiv ℝ (fun u ↦ L₀ (q r, u)) (v r))
      (fderiv ℝ (fun y ↦ L₀ (y, v t)) (q t)) t)
    (hL : ∀ t ∈ s, DifferentiableAt ℝ L₀ (q t, v t))
    {t₀ t₁ : ℝ} (h₀ : t₀ ∈ s) (h₁ : t₁ ∈ s) :
    lagrangianEnergy (fun _ ↦ L₀) t₀ (q t₀, v t₀) =
      lagrangianEnergy (fun _ ↦ L₀) t₁ (q t₁, v t₁) := by
  have hLext : ∀ t ∈ s,
      DifferentiableAt ℝ (fun z : ℝ × E × E ↦ L₀ (z.2.1, z.2.2)) (t, q t, v t) :=
    fun t ht ↦ (hL t ht).comp (t, q t, v t) differentiableAt_snd
  have key := generalizedNoetherInvariant_eq_of_eulerLagrange_of_hasDerivAt
    (L := fun _ ↦ L₀) (τ := fun _ ↦ 1) (η := fun _ ↦ 0) (Lam := fun _ ↦ 0)
    (τ' := fun _ ↦ 0) (η' := fun _ ↦ 0) (Lam' := fun _ ↦ 0)
    hs hs' hq hv hEL hLext
    (fun t _ ↦ hasDerivAt_const t (1 : ℝ))
    (fun t _ ↦ hasDerivAt_const t (0 : E))
    (fun t _ ↦ hasDerivAt_const t (0 : ℝ))
    (fun t _ ↦ by
      have hz := TauCeti.fderiv_comp_snd_apply_mk_zero (𝕜 := ℝ) L₀ (t, q t, v t) 1
      simpa only [zero_smul, sub_self, zero_mul, add_zero, Prod.mk_zero_zero] using hz) h₀ h₁
  simpa [generalizedNoetherInvariant_timeTranslation] using key

/-- Bridge to `TauCeti.energy_eq_of_eulerLagrange`: on all of `ℝ`, `lagrangianEnergy` conservation
for an autonomous Lagrangian coincides with `TauCeti.energy_eq_of_eulerLagrange`. -/
theorem lagrangianEnergy_eq_of_eulerLagrange_univ {L₀ : E × E → ℝ} {q v : ℝ → E}
    (hq : ∀ t, HasDerivAt q (v t) t)
    (hEL : ∀ t, HasDerivAt (fun r ↦ fderiv ℝ (fun u ↦ L₀ (q r, u)) (v r))
      (fderiv ℝ (fun y ↦ L₀ (y, v t)) (q t)) t)
    (hL : ∀ t, DifferentiableAt ℝ L₀ (q t, v t)) (hv : ∀ t, DifferentiableAt ℝ v t) (t₀ t₁ : ℝ) :
    lagrangianEnergy (fun _ ↦ L₀) t₀ (q t₀, v t₀) =
      lagrangianEnergy (fun _ ↦ L₀) t₁ (q t₁, v t₁) := by
  simpa [lagrangianEnergy_apply] using TauCeti.energy_eq_of_eulerLagrange hq hEL hL hv t₀ t₁

/-! ### Non-vacuity and sharpness witnesses: the 1D inverse-cube system -/

private theorem invCube_sqrt_pos (t : ℝ) : 0 < Real.sqrt (t ^ 2 + 1) :=
  Real.sqrt_pos.mpr (by positivity)

private theorem invCube_sqrt_ne_zero (t : ℝ) : Real.sqrt (t ^ 2 + 1) ≠ 0 :=
  (invCube_sqrt_pos t).ne'

private theorem invCube_sqrt_sq (t : ℝ) : Real.sqrt (t ^ 2 + 1) ^ 2 = t ^ 2 + 1 :=
  Real.sq_sqrt (by positivity)

private theorem hasDerivAt_invCubeQ (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sqrt (s ^ 2 + 1)) (t / Real.sqrt (t ^ 2 + 1)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (1 : ℝ)
  have hne : t ^ 2 + 1 ≠ 0 := by positivity
  refine (h1.sqrt hne).congr_deriv ?_
  have hq : Real.sqrt (t ^ 2 + 1) ≠ 0 := invCube_sqrt_ne_zero t
  field_simp [hq]

private theorem hasDerivAt_invCubeV (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s / Real.sqrt (s ^ 2 + 1)) (1 / Real.sqrt (t ^ 2 + 1) ^ 3) t := by
  have hdiv := (hasDerivAt_id t).div (hasDerivAt_invCubeQ t) (invCube_sqrt_ne_zero t)
  refine hdiv.congr_deriv ?_
  have hq : Real.sqrt (t ^ 2 + 1) ≠ 0 := invCube_sqrt_ne_zero t
  have hsq : Real.sqrt (t ^ 2 + 1) ^ 2 = t ^ 2 + 1 := invCube_sqrt_sq t
  simp only [id_eq]
  field_simp [hq]
  nlinarith

private theorem fderiv_invCubeL_vel (q₀ v₀ : ℝ) :
    fderiv ℝ (fun u : ℝ ↦ u ^ 2 / 2 - 1 / (2 * q₀ ^ 2)) v₀ =
      v₀ • ContinuousLinearMap.id ℝ ℝ := by
  have hd : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2 - 1 / (2 * q₀ ^ 2)) v₀ v₀ := by
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) ((2 * v₀ ^ (2 - 1)) / 2) v₀ :=
      (hasDerivAt_pow 2 v₀).div_const 2
    refine (h1.sub (hasDerivAt_const v₀ (1 / (2 * q₀ ^ 2)))).congr_deriv ?_
    ring
  ext
  rw [hd.hasFDerivAt.fderiv]
  simp

private theorem fderiv_invCubeL_pos {q₀ : ℝ} (hq₀ : q₀ ≠ 0) (v₀ : ℝ) :
    fderiv ℝ (fun y : ℝ ↦ v₀ ^ 2 / 2 - 1 / (2 * y ^ 2)) q₀ =
      (1 / q₀ ^ 3) • ContinuousLinearMap.id ℝ ℝ := by
  have hden : HasDerivAt (fun y : ℝ ↦ 2 * y ^ 2) (4 * q₀) q₀ := by
    have := (hasDerivAt_pow 2 q₀).const_mul (2 : ℝ)
    refine this.congr_deriv ?_
    ring
  have hinv := (hasDerivAt_const q₀ (1 : ℝ)).div hden (by positivity : 2 * q₀ ^ 2 ≠ 0)
  have hd : HasDerivAt (fun y : ℝ ↦ v₀ ^ 2 / 2 - 1 / (2 * y ^ 2)) (1 / q₀ ^ 3) q₀ := by
    refine ((hasDerivAt_const q₀ (v₀ ^ 2 / 2)).sub hinv).congr_deriv ?_
    field_simp [hq₀]
    ring
  ext
  rw [hd.hasFDerivAt.fderiv]
  simp

private theorem differentiableAt_invCubeL (t : ℝ) :
    DifferentiableAt ℝ (fun z : ℝ × ℝ × ℝ ↦ z.2.2 ^ 2 / 2 - 1 / (2 * z.2.1 ^ 2))
      (t, Real.sqrt (t ^ 2 + 1), t / Real.sqrt (t ^ 2 + 1)) := by
  have hfst : DifferentiableAt ℝ (fun z : ℝ × ℝ × ℝ ↦ z.2.1)
      (t, Real.sqrt (t ^ 2 + 1), t / Real.sqrt (t ^ 2 + 1)) :=
    (hasFDerivAt_fst.comp _ hasFDerivAt_snd).differentiableAt
  have hsnd : DifferentiableAt ℝ (fun z : ℝ × ℝ × ℝ ↦ z.2.2)
      (t, Real.sqrt (t ^ 2 + 1), t / Real.sqrt (t ^ 2 + 1)) :=
    (hasFDerivAt_snd.comp _ hasFDerivAt_snd).differentiableAt
  have hden : (2 : ℝ) * Real.sqrt (t ^ 2 + 1) ^ 2 ≠ 0 := by
    have := invCube_sqrt_ne_zero t
    positivity
  have h1 : DifferentiableAt ℝ (fun z : ℝ × ℝ × ℝ ↦ z.2.2 ^ 2 / (2 : ℝ))
      (t, Real.sqrt (t ^ 2 + 1), t / Real.sqrt (t ^ 2 + 1)) := by
    simpa only [div_eq_mul_inv, Pi.pow_apply] using (hsnd.pow 2).mul_const (2⁻¹ : ℝ)
  have h2 : DifferentiableAt ℝ (fun z : ℝ × ℝ × ℝ ↦ (1 : ℝ) / ((2 : ℝ) * z.2.1 ^ 2))
      (t, Real.sqrt (t ^ 2 + 1), t / Real.sqrt (t ^ 2 + 1)) := by
    simp_rw [one_div]
    exact ((hfst.pow 2).const_mul (2 : ℝ)).inv hden
  exact h1.sub h2

private theorem hasDerivAt_invCubeEL (t : ℝ) :
    HasDerivAt
      (fun s ↦ fderiv ℝ (fun u : ℝ ↦ u ^ 2 / 2 - 1 / (2 * Real.sqrt (s ^ 2 + 1) ^ 2))
        (s / Real.sqrt (s ^ 2 + 1)))
      (fderiv ℝ (fun y : ℝ ↦ (t / Real.sqrt (t ^ 2 + 1)) ^ 2 / 2 - 1 / (2 * y ^ 2))
        (Real.sqrt (t ^ 2 + 1))) t := by
  have hfun : (fun s ↦ fderiv ℝ (fun u : ℝ ↦ u ^ 2 / 2 - 1 / (2 * Real.sqrt (s ^ 2 + 1) ^ 2))
      (s / Real.sqrt (s ^ 2 + 1))) =
      fun s ↦ (s / Real.sqrt (s ^ 2 + 1)) • ContinuousLinearMap.id ℝ ℝ := by
    ext s
    rw [fderiv_invCubeL_vel]
  rw [hfun, fderiv_invCubeL_pos (invCube_sqrt_ne_zero t)]
  exact (hasDerivAt_invCubeV t).smul_const (ContinuousLinearMap.id ℝ ℝ)

private theorem lagrangianEnergy_invCube (t : ℝ) :
    lagrangianEnergy (fun (_ : ℝ) (x : ℝ × ℝ) ↦ x.2 ^ 2 / 2 - 1 / (2 * x.1 ^ 2)) t
      (Real.sqrt (t ^ 2 + 1), t / Real.sqrt (t ^ 2 + 1)) = 1 / 2 := by
  rw [lagrangianEnergy_apply, fderiv_invCubeL_vel]
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  have hq : Real.sqrt (t ^ 2 + 1) ≠ 0 := invCube_sqrt_ne_zero t
  have hsq : Real.sqrt (t ^ 2 + 1) ^ 2 = t ^ 2 + 1 := invCube_sqrt_sq t
  field_simp [hq]
  nlinarith

/-- **Non-vacuity witness (scaling symmetry of the 1D inverse-cube system).** For the autonomous
Lagrangian `L(q, v) = v² / 2 - 1 / (2 q²)` along the Euler–Lagrange solution `q(t) = √(t² + 1)`,
the time-rescaling symmetry `τ(t, q, v) = 2 t`, `η(t, q, v) = q`, `Lam = 0` satisfies the
generalized symmetry condition at every `t ∈ ℝ`, and its conserved generalized Noether invariant
equals `0` everywhere. -/
theorem inverseCube_scaling_conserved :
    let L : ℝ → ℝ × ℝ → ℝ := fun _ x ↦ x.2 ^ 2 / 2 - 1 / (2 * x.1 ^ 2)
    let τ : ℝ × ℝ × ℝ → ℝ := fun z ↦ 2 * z.1
    let η : ℝ × ℝ × ℝ → ℝ := fun z ↦ z.2.1
    let Lam : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 0
    let q : ℝ → ℝ := fun t ↦ Real.sqrt (t ^ 2 + 1)
    let v : ℝ → ℝ := fun t ↦ t / Real.sqrt (t ^ 2 + 1)
    let a : ℝ → ℝ := fun t ↦ 1 / Real.sqrt (t ^ 2 + 1) ^ 3
    (∀ t, HasDerivAt q (v t) t) ∧
    (∀ t, HasDerivAt v (a t) t) ∧
    (∀ t, HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ L t (y, v t)) (q t)) t) ∧
    (∀ t, prolongationVariation L τ η t (q t) (v t) (a t) +
      fderiv ℝ τ (t, q t, v t) (1, v t, a t) * L t (q t, v t) =
      fderiv ℝ Lam (t, q t, v t) (1, v t, a t)) ∧
    (∀ t, generalizedNoetherInvariant L τ η Lam t (q t, v t) = 0) := by
  intro L τ η Lam q v a
  have hτd (z : ℝ × ℝ × ℝ) : HasFDerivAt τ ((2 : ℝ) • fst ℝ ℝ (ℝ × ℝ)) z :=
    hasFDerivAt_fst.const_mul 2
  have hηd (z : ℝ × ℝ × ℝ) : HasFDerivAt η ((fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))) z :=
    hasFDerivAt_fst.comp z hasFDerivAt_snd
  have hLamd (z : ℝ × ℝ × ℝ) : HasFDerivAt Lam (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ) z :=
    hasFDerivAt_const (0 : ℝ) z
  have hsym : ∀ t, prolongationVariation L τ η t (q t) (v t) (a t) +
      fderiv ℝ τ (t, q t, v t) (1, v t, a t) * L t (q t, v t) =
      fderiv ℝ Lam (t, q t, v t) (1, v t, a t) := by
    intro t
    have hL : DifferentiableAt ℝ (fun z : ℝ × ℝ × ℝ ↦ L z.1 (z.2.1, z.2.2)) (t, q t, v t) :=
      differentiableAt_invCubeL t
    rw [prolongationVariation_eq_add hL, (hτd _).fderiv, (hηd _).fderiv, (hLamd _).fderiv]
    have hpos : fderiv ℝ (fun y ↦ L t (y, v t)) (q t) =
        (1 / q t ^ 3) • ContinuousLinearMap.id ℝ ℝ :=
      fderiv_invCubeL_pos (invCube_sqrt_ne_zero t) (v t)
    have hvel : fderiv ℝ (fun u ↦ L t (q t, u)) (v t) = v t • ContinuousLinearMap.id ℝ ℝ :=
      fderiv_invCubeL_vel (q t) (v t)
    have hdt : deriv (fun s : ℝ ↦ L s (q t, v t)) t = 0 := deriv_const t _
    rw [hpos, hvel, hdt]
    simp only [τ, η, L, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      coe_fst', coe_snd', zero_apply, smul_eq_mul, mul_zero, zero_add]
    have hq : q t ≠ 0 := invCube_sqrt_ne_zero t
    field_simp [hq]
    ring
  refine ⟨hasDerivAt_invCubeQ, hasDerivAt_invCubeV, hasDerivAt_invCubeEL, hsym, ?_⟩
  intro t
  have hconst := generalizedNoetherInvariant_eq_of_eulerLagrange
    (L := L) (τ := τ) (η := η) (Lam := Lam) (q := q) (v := v) (a := a)
    isOpen_univ isPreconnected_univ
    (fun s _ ↦ hasDerivAt_invCubeQ s) (fun s _ ↦ hasDerivAt_invCubeV s)
    (fun s _ ↦ hasDerivAt_invCubeEL s) (fun s _ ↦ differentiableAt_invCubeL s)
    (fun s _ ↦ (hτd _).differentiableAt) (fun s _ ↦ (hηd _).differentiableAt)
    (fun s _ ↦ (hLamd _).differentiableAt) (fun s _ ↦ hsym s)
    (Set.mem_univ t) (Set.mem_univ 0)
  have hE0 : lagrangianEnergy L 0 (q 0, v 0) = 1 / 2 := lagrangianEnergy_invCube 0
  have hvel0 : fderiv ℝ (fun u ↦ L 0 (q 0, u)) (v 0) = v 0 • ContinuousLinearMap.id ℝ ℝ :=
    fderiv_invCubeL_vel (q 0) (v 0)
  rw [hconst, generalizedNoetherInvariant_apply, hE0, hvel0]
  simp [τ, η, Lam, v]

/-- **Sharpness witness (wrong time-scaling exponent).** For the same inverse-cube system along
`q(t) = √(t² + 1)`, changing the time generator from `τ(t, q, v) = 2 t` to `τ(t, q, v) = t` while
keeping `η(t, q, v) = q` and `Lam = 0` violates the generalized symmetry condition with defect
`1 / 2 ≠ 0`, and the corresponding invariant has constant nonzero derivative `-1 / 2`. -/
theorem inverseCube_wrong_scaling_not_conserved :
    let L : ℝ → ℝ × ℝ → ℝ := fun _ x ↦ x.2 ^ 2 / 2 - 1 / (2 * x.1 ^ 2)
    let τ : ℝ × ℝ × ℝ → ℝ := fun z ↦ z.1
    let η : ℝ × ℝ × ℝ → ℝ := fun z ↦ z.2.1
    let Lam : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 0
    let q : ℝ → ℝ := fun t ↦ Real.sqrt (t ^ 2 + 1)
    let v : ℝ → ℝ := fun t ↦ t / Real.sqrt (t ^ 2 + 1)
    let a : ℝ → ℝ := fun t ↦ 1 / Real.sqrt (t ^ 2 + 1) ^ 3
    (∀ t, prolongationVariation L τ η t (q t) (v t) (a t) +
      fderiv ℝ τ (t, q t, v t) (1, v t, a t) * L t (q t, v t) ≠
      fderiv ℝ Lam (t, q t, v t) (1, v t, a t)) ∧
    (∀ t, HasDerivAt (fun s ↦ generalizedNoetherInvariant L τ η Lam s (q s, v s)) (-1 / 2) t) := by
  intro L τ η Lam q v a
  have hτd (z : ℝ × ℝ × ℝ) : HasFDerivAt τ (fst ℝ ℝ (ℝ × ℝ)) z := hasFDerivAt_fst
  have hηd (z : ℝ × ℝ × ℝ) : HasFDerivAt η ((fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))) z :=
    hasFDerivAt_fst.comp z hasFDerivAt_snd
  have hLamd (z : ℝ × ℝ × ℝ) : HasFDerivAt Lam (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ) z :=
    hasFDerivAt_const (0 : ℝ) z
  have hdefect : ∀ t, prolongationVariation L τ η t (q t) (v t) (a t) +
      fderiv ℝ τ (t, q t, v t) (1, v t, a t) * L t (q t, v t) = 1 / 2 := by
    intro t
    have hL : DifferentiableAt ℝ (fun z : ℝ × ℝ × ℝ ↦ L z.1 (z.2.1, z.2.2)) (t, q t, v t) :=
      differentiableAt_invCubeL t
    rw [prolongationVariation_eq_add hL, (hτd _).fderiv, (hηd _).fderiv]
    have hpos : fderiv ℝ (fun y ↦ L t (y, v t)) (q t) =
        (1 / q t ^ 3) • ContinuousLinearMap.id ℝ ℝ :=
      fderiv_invCubeL_pos (invCube_sqrt_ne_zero t) (v t)
    have hvel : fderiv ℝ (fun u ↦ L t (q t, u)) (v t) = v t • ContinuousLinearMap.id ℝ ℝ :=
      fderiv_invCubeL_vel (q t) (v t)
    have hdt : deriv (fun s : ℝ ↦ L s (q t, v t)) t = 0 := deriv_const t _
    rw [hpos, hvel, hdt]
    simp only [τ, η, L, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      coe_fst', coe_snd', smul_eq_mul, one_mul, sub_self, mul_zero, zero_add, add_zero]
    have hq : q t ≠ 0 := invCube_sqrt_ne_zero t
    have hsq : q t ^ 2 = t ^ 2 + 1 := invCube_sqrt_sq t
    dsimp only [q, v] at hq hsq ⊢
    field_simp [hq]
    nlinarith
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [hdefect t, (hLamd _).fderiv]
    simp
  · have hγ : HasDerivAt (fun s ↦ (s, q s, v s)) (1, v t, a t) t :=
      (hasDerivAt_id t).prodMk ((hasDerivAt_invCubeQ t).prodMk (hasDerivAt_invCubeV t))
    have hd := hasDerivAt_generalizedNoetherInvariant_eq_of_hasDerivAt
      (L := L) (τ := τ) (η := η) (Lam := Lam) (q := q) (v := v)
      (hasDerivAt_invCubeQ t) (hasDerivAt_invCubeV t).differentiableAt (hasDerivAt_invCubeEL t)
      (differentiableAt_invCubeL t) ((hτd _).comp_hasDerivAt t hγ)
      ((hηd _).comp_hasDerivAt t hγ) ((hLamd _).comp_hasDerivAt t hγ)
    refine hd.congr_deriv ?_
    have hdef := hdefect t
    rw [prolongationVariation_apply, (hτd _).fderiv, (hηd _).fderiv] at hdef
    simp only [ContinuousLinearMap.comp_apply, coe_fst', coe_snd', zero_apply] at hdef ⊢
    linarith

end VariationalCalculus
